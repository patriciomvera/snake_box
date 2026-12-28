import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb5563234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121e3c272)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee5d5254)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x159eac292)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xd55a3246)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x141852)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x108e0a264)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1548f8)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x11f88e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13165b27a)) (leaf 0x1be36c4f85f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x168eca592)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x12789e)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14968b288)) (leaf 0x1de3ac658ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11d80a)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12964b276)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf5de4258)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1616bb296)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xdc5b1360)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x142e7e284)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10de14426)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18ff1862e)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xcd593242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1376674cc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x102dfe260)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1736df2a0)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe75c7250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x15069928c)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1378be)) (leaf 0x1ea3746a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1ba36c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb956b236)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x125643484)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf1ddc256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x15deb4566)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd8daa248)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1428d4)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10ae0e41a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x15687c)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x120890)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1346614c0)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xffdf825e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14f86e)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe45c1380)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14ce9228a)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1368bc)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 2 5 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11e88c)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12d653278)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12e8ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x164ec2582)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdf5b736c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x145e84506)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x110e1a432)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x63e)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xd159b244)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a66d280)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603262)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1528f4)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x148860)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11de34270)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19224444809) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 51 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(finish h)⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11b806)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a844)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12b8a6)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14a864)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x124818)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13de744e6)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x109e0c416)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x1558fa)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xc758730c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13365f4bc)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14e8ec)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe35bf24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14585a)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x114e22442)) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b869) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 25 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xc05792f0)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13c8c8)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf85e925a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1626bd578)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12681c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x144e82502)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10fe18268)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x2b9)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xcf597242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1386694d0)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x103e00260)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x176ee65ca)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x129822)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x152e9e28e)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11be3026e)) (leaf 0x1be35c63897)) (.fork (leaf 0x18624c41803) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 20 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xbc5712e0)) (leaf 0x31c3385709e11e2284300e)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf3de0258)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x15eeb656a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xdb5af24a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10ce12422)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15787e)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xcb58f240)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13666527e)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1308b0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1706d929e)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe65c5250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14685c)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x117e2826c)) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3583b) (leaf 0x1da3ac568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 3 4 (by decide))⟩,(low h 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 26 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 54 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xc3d802fe)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12f65727a)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xfbdf025c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x165ec4586)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe05b9370)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1448d8)) (leaf 0x1de3b4758cb))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x13583a)) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd219c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x123816)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13b66f280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106e06262)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1538f6)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12a8a4)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1576a7290)) (leaf 0x1121ef))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11fe38270)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623445883) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 47 6 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb6565234)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122e3e272)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xeedd63aa)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15aeae292)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd5da4346)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13d673282)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10960b414)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x181efc2a8)) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc6d8623e)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x132e5e27c)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x12f8ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1696cb594)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe2dbe24e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x149e8c288)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x114621440)) (leaf 0x1b6354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xbf57723a)) (leaf 0x11318f)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a64d276)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf75e725a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x161ebc576)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xdcdb2362)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1438d6)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x134838)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x2b5)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xce595242)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x137e684ce)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1035ff260)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1518f2)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe7dc8250)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14785e)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11ae2e26e)) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0x1ba36c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 20 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(start h 2 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xba56d236)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x126645274)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12c828)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xd219422825) (leaf 0x15e6b5568)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd9dac248)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x14167b284)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10c611266)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1887092ac)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xca58d240)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x134e624c2)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1005f93f0)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x16f6d729e)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1288a0)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14d69328a)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11762726c)) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 54 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc357f23c)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13d84a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfb5ef25c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3584)) (leaf 0x2023fc778bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xdfdb836e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x146685508)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11161b434)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0xf61cc2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd259d338)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13ae6e280)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04406)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x17aeee2a4)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1566a5290)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x11ee36270)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19226444809) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 9 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb8569236)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124e42274)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xf0dda256)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x15d6b3294)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd7da8248)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13ee76282)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x10a60d418)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1857032aa)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xc8589310)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x133e604be)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x16c6d129c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe3dc037e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14c69128a)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x115623444)) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 2 3 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 11 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc157b2f4)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x12c651278)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf95eb25a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14c8e8)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdedb624c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x145683504)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x110619430)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x2bd)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x122894)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1408d0)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x131832)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1776e75cc)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe95cb252)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x153ea028e)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13224444809) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 20 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 51 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 16 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xbd5732e4)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x128649276)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf4de2258)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14b8e6)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xdbdb035e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10d613424)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x18bf102ae)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x121812)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x136e664ca)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1508f0)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe6dc6250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x14f69728c)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x118e2a26c)) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 3 6 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc4d82302)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xfc5f13e0)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1686c929a)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xe0dba372)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x148e8a288)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33857) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd45a1246)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13be70280)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x10760740c)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe619431823) (leaf 0x149862)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1398c2)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb5d64234)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12263d272)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee5d53a8)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15a6ad292)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd5da4246)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1418d2)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10960b264)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc658523e)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e8cc)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12f82e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x1696cb29a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xe25bd24e)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14968b514)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x11462126a)) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 14 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11d88a)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129e4c276)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12d8aa)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x161ebc296)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdcdb224a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x142e7e4fa)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10e615428)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x2b3)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xcdd94242)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x137e6827e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x102dfe3fa)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x173ee02a0)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe75c738c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x150e9a28c)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0x1da3ac668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(start h 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb9d6c236)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x125e44274)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf25dd256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x15e6b5294)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd95ab248)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x140e7a284)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1338b6)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1568fc)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc9d8c240)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x134e6227c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xffdf83ee)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14f8ee)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x128820)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14ce92522)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x116e2626c)) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 2 6 (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc2d7e23c)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12de54278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xfadee25c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1656c3298)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xdfdb824c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x146685286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11161b268)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xea1cc2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xd1d9c244)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13a66d4d8)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x17a6ed2a4)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xeadce252)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1488e0)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11e635270)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 16 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb7d68236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a8c4)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf05d9256)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14a8e4)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x124898)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13e675282)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10a60d264)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x184f022aa)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xc7d8830e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x133e6027c)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x16bed029c)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe35bf37c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14be9028a)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11562326a)) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xc0d7a2f2)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12be50278)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf8dea25a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14c868)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12689c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x145683286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110619268)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x2bb)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x122814)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x140850)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x103e003fe)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1776e72a2)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1298a2)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x15369f28e)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x11c63126e)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18628c41803) (leaf 0x1da3ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xbcd722e2)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf45e1258)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14b866)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xdbdb024a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x141e7c4f6)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10d613266)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1578fe)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xcbd9031e)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xae15429843) (leaf 0x136e6627e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x150870)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe65c5388)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1468dc)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x11862926c)) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 3 5 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xc4581300)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12fe5827a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf03de)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14d86a)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xe0dba24c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x148689288)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1358ba)) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x123896)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13b66f4dc)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x107607262)) (leaf 0x1161bf)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x17def42a6)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xecdd2254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x157ea8290)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x139842)) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 5 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb6d66234)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12363f272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12b826)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x15b6af292)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd65a5348)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13de74282)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c264)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x15587a)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xc758723e)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13365f27c)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xfe5f525e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x14e86c)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe2dbe37a)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x149e8c516)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 1 7 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 6 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xbfd782ee)) (leaf 0x11518f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13c848)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf7de825a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1626bd296)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdd5b324a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x144e82286)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1348b8)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x2b7)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xced96242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13866927e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1035ff3fc)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x176ee62a2)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe7dc838e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1478de)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b62f26e)) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 20 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xbbd702de)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12c8a8)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x15eeb6294)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12589a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x14167b4f4)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10ce12266)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x188f0a2ac)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xcad8e240)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13f8ce)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x130830)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x16fed829e)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe5dc4250)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14d693524)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11762744c)) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 26 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 54 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xc357f2fc)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13d8ca)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xfb5ef3dc)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x165ec4298)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xe05b924c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x144858)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x111e1c436)) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21dc2b837) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xd2d9e33a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106605262)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x153876)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12a824)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x156ea6290)) (leaf 0x3dc3f8780ef1cc3385706e))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11f637270)) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 5 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 51 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 47 5 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb8d6a236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x125643274)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf15db256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd85a9248)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13f677282)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x10ae0e264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x185703604)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x120810)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13466127c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16ced229c)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe45c124e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14c691520)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13683c)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 2 4 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11e80c)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12ce52278)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12e82c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x164ec2298)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xdf5b724c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x145e84286)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110e1a268)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x2bf)) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd0d9a244)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x139e6c280)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1318b2)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x152874)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xe9dcc252)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1546a128e)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1388c0)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 51 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 9 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbdd742e6)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128e4a276)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf55e3258)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x160eba296)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdc5b124a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14267d4f8)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10de14266)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18c7112ae)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x121892)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13766727e)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1025fd3f8)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x172ede2a0)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe6dc638a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14fe9828c)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13783e)) (leaf 0x1ba35462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 3 7 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x11f80e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xfcdf225c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x168eca29a)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x12781e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x148e8a512)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x113e2026a)) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf61cc35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xd4da2246)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x132834)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x154878)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xeddd4254)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1498e2)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12163b272)) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145c25684a89ae7042c1914d7181fe05e26adc4ff0a06356a6b7cca1095a136c2544d6d85520a9464c4d6b8cd219ac64b4d6985e20e8a6b3c46b0e85359617f8d63877e0e5a6b0c6370c761d726adc5f11ab5357e312861d0eb9357613a82771929356e2fa8c9a9ab311bc3a14d57841232526aac3bf1aa701f40b84d5185fe1d4417a830d0e9e1c6c6a44d4f81c2038c64c4d4d878202040b84d4b87820e5a6a4c5930d4619ea6a3c5bf0b86325a6a2c3971a8709c41378c949a830ebc2934d3f8e8634f416b8c950396087a69ec74305ae34ee03680c69a73099c1328c949a6f16f430c4d358496094464c4d3397422ec2674cce9140d34c66748a049a5f33a45014d2d99d22802695cce913fd335e66b89209a53335c48f4d2799ae2472692ccd71235348e66b8918998b33144894d21998a244268fccc5121d3476662890c9a3733144854cc9999223d268cccc911e5345e66488f09a2b33244774d13999223b2688ccd911c9331e66388929a1f331c4484d0d998e223a685ccc71119334e6698872999b33344314d09999a2182667cccf10a9330e6678852997f211465f8cc3106d341e65f88329a0b1cf42cb4d038e82107a680c741083933fe3a0841a99fb1cf42094cfb8e7a104267cc745010633de17380d299eb09b464a4cf383ce08f2678c49f09421d72601cc03192933be64f84430b9210ea676c0d70e8933ae50c81e9143533a64fd8ca313f9339e47b84bb11f133963a280d317a60362671c0450e913386036806699bf19b43378c9697b7087c5ed822699bb1d1c27c87c909ed32e6435886d1977113c3a54cc991d232844754cc5920e2424660c10d0e9132f647b878f11f1332e4918cd182621d2266bc9151952245a66dc8d511a622a43c588aa99b3225c66c8cd5198e233c66d88831126228c66c8cc719a6233c66d88d1116e22e445488ab113e224466b888099b7230445f88790f0621ea66cccd919b6331c44a8cd5110e334443b8ccd10d2332c65e8cc1198a332465d8cb9175e2eb43fc4cb99972201a65dccbb10293326664881e998b33144164cc1998220f265eccbd1099332e665885a99b7225c4534cd9998e335466988bb117a22a445588971146224c4428cd790e621ac3be886c997f32fc4108c9d104532fe65f8824998f2224653888a99ab334c668887499a7334c66a8cc7198632fc4238849108220d441b8831104a31244114cd5999e215a669cccd10c933466688ccf19962162668cccd10cd333e4278ca510a1333642e8c9f10bd332e65e8cc7109532f66608cbd107533066628cc1105533166648cc5103933266648ccb175a2eac3fb4ccb99722012664ccbb1025331e65e8cc3107132f66608cbd105133066628cc1103533166628cc717562ea43fa4cc79972200a662ccbb1021330e65e8cbf104d32f66608cbd103133066608cc317522e9c3f94cc399722002660ccbb101d32fe65e8817197e33045d28ba30fdd330665c87fc997f32ec4054cbd997a32fc5d38ba50fe132fe65c87fe997b203465dc73f101132e639d87fa996f00243e3800a996b00243e2800a996700243e1800a996300243e0800a995f00243db800a995b00243d0800a995700143b68006995300143b58006994f00143b48006994b00143b38006994700043b28002994300043b18002993f00043b08002993b00043af800299371d0439e875899331cfc39d8756992f1cf43a08754992b1cec39f875299271cdc0054c918e6a002a647c7330015323637e800a9917192c0054c898b4a001a643c5a3000d32162d080069907161c0014c818b0a000a63fc583000531f62c0800298f715fc0054c798afa002a63bc4d7000d31d626a800698e7134c0034c7189a2001a637c4cf000d31b6266800698d7132c0034c698992001a633c45b000d319622c800698c7115c0034c618872000a62fc4370005317621a800698b710cc0034c598862001a62bc42f000d3156216800698a710ac0034c518852001a627c3fd000531361fd800298970fe40014c4987ee000a623c00707ea0012622c00707e60012621c00707e20012620c00707de001261fc00707da001261ec00307d6000261dc00307d2000261cc00307ce000261bc00307ca000261ac00307c60002619c3c9001130c61ba8008985f0bbc0044c2d83f60012615c1f9000930a60fb8004984f07d40024c2583e60012611c1f1000930860f78004983f07b40024c1d83d6001260dc1c5000130660e18000982f07040004c15837e0002609c1bd000130460dd8008981f04640024c0d822e0012605c115000930260898004980f04440024c05821e0012601c0f70001300607a800097ff02640024bfd812e00125fdc09500092fe6049800497ef02440024bf5811e00125f9c08d00092fc6045800497df02240024bed810e00125f5c06500012fa6031800097cf01840004be580be00025f1c05d00012f8602d800097bf015c0024bdd80aa00125edc05300092f66028800497af013c0024bd5809a00125e9c04b00092f460248004979f00a40004bcd804e00025e5c02500012f260028023000d2f1e0028021000d2f16002801f000d2f0e002801d000d2f06002801b000d2efe0028019000d2ef6000801700052eee000801500052ee6000801300052ede000801100052ed6000800f00052ece000800d0005) (q (ReplayFast.packedGroup 6 0x1d1a77dcca30b1132c665886fe9df319ec3a74ef78d321d4277ac69d0ea13bce34d8750996732cc3954ef18d2e1d4265accb507bd3bbe06587429ddb119c3a14eeb88d21d0a774c54b0e993b9e2a3874c9dcb329c22e4ee399821d042614ee19946071a76fccaf0c993b7618e874e9db7327c0334ed9819e1d0a76bc0c70e853b5606487429da703343a14ed1995607f2767c3210e9d3b3618d874e9d970c7c3a74ec9864a1d42763c32d0ea13b1619587509d870ca43a84ec199620dda75fc1490e913af665280589d7704ec3a34eb999821d042604eb7994212a275ac67d0e9d3ace33f874e9d6313c43a34eaf89f21d1a756c4f30e8d3aae340874e9d5332d43984ea7996e1ce2752c54d0e993a8e293874a9d4319dc3a74e9f81aa1d1274ec0d30e893a6e0cd874c9d33123c3a24e97993e10ea74ac4910e893a4e24687449d2315243a64e438a8a1d32747ccb707c133363a786ed1c02379a68bcd17199a237446f88d511a6336c7478ccd11ba336c46988d511be126c46088c5115e225c7214e8f8e8603a445f88c5115e225c7214ccd999a3a3c7488ccd112e390c45888991a1638c465c8d09198638fc683882f0ee620c2748cccd115622bc44b8e429d1f22a445788971c853a363a883c50ea2042c7034e8b816602bc64a4e898e86155c2268d669d0f04ac3a44e858c261f8430c4e8385f23252740c0d90e8939fe5ef8c989cfb1b343f186c69c7f38fc4214d979b2e2dd273dcd9716e5333666688ca997332e44374e319c6221f273cc6f10d9939de04181b302e139d65a886f516a539ce535825314d939c655b85f7157139be72282eb09160352736c21f184a0882735ccab193139a64f08e4513bd399e4da8993133539963a180c70f0e0312731c5550a8d39860f3832c9cbf042c1954e5d844e1dc41114e5b83ae0a0272cc3c500f605c272bc17702e20cac5f88df29cab35b4729c25905920a22728c7090e0a1d72727cd5f0c3139362f985ef0eb9392e3a781d7075a0c72724c4db09c6325a723c72d082939167228e4703721d22723c5730e8939160d7874c997f13942738c9699b31d3c17a834f0639344619387509c0f0db47034d0f993a0ffa663c74b0a5e1f542954cc98b92171464b4cc58e8a33b43c080dc99af29ac12b8a6c997b185c3f286129c83390465e8cd7198a34644828cc9198e225c687889f1a22336c4594cc79a22336c66388b7119a33644734cbd999624b2720c941127e39044978cbd1261390668c89011a4234a4667cccb1255346668c8ccf199a23347208cc71171333e4718ccd119222fc46088e111aa1e344694ccd9c8222d444b8e439a1a226a720cd0d1a1e2282686cd0d1c82390c6668ccf1c7e32fa721ccb910e13906718887e9c7f1d244208047107d32b64f68cad13dd38f65138cab145138ee51a85b5146d334e57282e915cd38e671c8cd30e9e2d1c3778b489c731d1c5a383631691334e5a3835f1691365e6cb8b711c022dba6cbcd970e9d38de5c88cb5172533565cc8cb71735331e68788a5198e38c466a88829a1f343c71b8cb919a538de7188880997321ac4368cb900e21d0a665cccb0e9a13a44914e358e961c34719c4b90a4d38c643c808510f538be46988d5094e129464d4e2d84b6072c1444e2b8802119a714cca71931389e0f08213038d388665182071c41389621f8443088a1d0c1d682cb039e0a02711c6e10d9138860e681c69c3f14b43a54e1d88020ffa70dc5cd088210ea70cccc1010a05c270bc74b0e1e14a270ac74f0cfa1f7c33f4e138a4a1d2a708c17702e201ec64c818302fa1d6a707c07b193138364d289a70a7a1d2a67ac26919e9382e14b8c21053538263a28ce319ed381e0f383229c0b196432d8c969c0713d43a34cd199a213843a64e018e3a1d2a6ffc495193537ee1138bdb0e9e0c8418e8c2b1bf537f66a78031019137ee6058c989bf30d341a8875a9bef11b43a14df581421d126f9c331066632626f8c0a3014e32526f7c30b061232526f6c2e9048d37ae69a82209bd30eb417a83a29bcf19e43a74de58dc61b74372874f03ae087a6f1cb2b0d4e2cb26f0c6070c12326a6efc11d0e99367e12e8d9e9bbb17643094ddb934a062c4d34d858bb236126ecc5a7192d375e5bb83c716f137562ad85469ba718142ff8c9a9ba316a433686c89b9f06442a54dcd8d521ab43ae4dcb8cca198c64b4dc992ba25ca6e3c497093236926e2c0db0e89368e1788da29b870db41214dc1895e12a26dfcb5b19622d726decab705562ae26ddcb2b165a1ac43598c9a9b731d140d980dc9b6f03743a24db584ba0e726d9c7450efe035a6d8ca8f154136be5788caf15e536a65bd8da89b5b1ecc1cf4dab85ea0e626cacd95170936a66ca8b829b4f1a8434f875c9b4b1c8c38f875c9b470eb41d04da18e4615c439c4d9f875a0e6a6cec4b51935366e14287a7050d366659583351659365e5b783b316e136565bf8cb31701364e31686411b1d364628e851b192d363e2d586169b1b119c3a14d8b89be1b32637c6610d9d319e6338c6f193536264d28181134d35f63a1855b1af9361e19487ad065536162eb8c969b0709143d582409b0316ac3654d7f8e8e156c26f8d7a9afb1d0c31684669af71d1c20586e309e535e610281ff192935de3a7831d0642302c1988c989aaf083c6ab4d759942) (ReplayFast.packedGroup 6 0x36a468b4ffb930e266a7fcc4431d2d3fde21f8e969d371d343ca8e9a9feb102424a8df69fe71d3c36d864f1f793a663a2849308a63a627f8c4551d2d3fbe3a1863308163fb63a1844d0ac63bb27f5c3c5021639da7f4c745016a06b474e4c659d46319470f4fe78e86124c2238d669f7b1d3c7d98fbc9fcb0f041cb4fe3814a02a464a4fe197f62fdc7694fdf86220c641d04fdd86a600d410f4fdb82e61e440ba4fd9814a02a47cd4fd78daa1b3a7eac1d5054a0a227e9ce430fae3ba27e8c4031a1d3f3e3a7875d1b4e1b9c75a4fcd85c202841634fcb89ba136464b4fc9880a343a7e3c3070cce1d427e2c2210f4a08927e1c7430aae124c223862d1acd3f063a184490926359a7dfc7430c4e1124249855b1acd3ef63a78eab1d66164425b8c9a9f773acc6438de69f73187c3158da69f6f194c32a8c969f6b155426f854e97b32f645ee8ed29f671a8c3528c9a997732ec3a14fb19c8a06ac7744faf82ee1e140bc4fad89be1b743684e8385ee3a0a7d5c1a9036a1d6a7d4c1cb1dc13e9e0b18ee69f4b05a40b38c949f4700b47c94fa19c8a06ac7214f9f8ade15447744f9d823a048c7214f9b860a0c0c64a4f998f263aea7cbc14b029e32627cac0b505c20b1a7c9c1d706ba087a7c8c2fd1f1f0eb41d14e019c020ecc3a74f8d81fe06140b94f8b8cba197c64b4f899b7a2b0276cc7431db21dec76a4f87961a2c7a65ccb0115ba32e27c2cabb15953e0e7988aac9f032a545564f7f952a2a9a7beca71150d38ee71d8a5a9e4f291c52d4e3d948e2982656ccad1c793cae4d589be9e5f26ac4e24f259e4a265a695c983132d349e4c1899c9a27344c4b94ccb9996253a696c935129d39a666589489e6724d44a44f359e623cd45544f319e623ccc54b4f3199d63cc45444ceb99d639a45394ceb9c7633ac52e4e3b9c7634b46938d2b142138ee71d8a489a5b3cb46968f2f13ad3cb67948f2d13813ca67948f2b13593ca67928f2913313c967928f2713093c966898f2512e9344e68d8d1312bd346e6658d1b1295338664f8bb91a723382665cd23199624da731c12f0e9a048409a8e630e8d37f65e18bc10e8602846fe4f7b85d219127bccc9f014601b40b080669eef175421f8c9f0a32115421d4f758c92109a7b9c6fb08493dc639484c69edf1cbc3234f6d8e5e15da7b5c72f0a19365e39784c49c6f1cbc2114e398e5a166a686c72d0a15346668c8d0c9c6334644628e311c72236a691cd191a4638dc4634dbf9b7e365a79bcf371b2d3cee6df8f3a9ed33cdc79d4f6796522ce27b2cb2716713d8e5948b369ec32c9c59b4f5f960e2c627aecb07162d3d6e56a8cc29eb32ad45634f5795662b1a7aacab515893d4e5598ac49ea32a3c5514f4f94ce29f27a6ca6914fd3d2e68a8a5299d3272c6744f49939a33a27a3c9a3136d3d164bd898e9e8725f44c84e419c8225aa7a0ce4112d134364628d229a333464686889c9a3322644584d33971234ca68bcb871a6534865c48b8c9a532e1c5c64f3f9e7e254a667cf3f12a1390679f8e4112a9349669289389e7f3cfc6678d291a42345c68c89029e7f349449e4f3d9a4a24ea699cb8b1a6536565be8d949b2f2db46cb4f3b96d6365a73dcb691cf53ce65b38e7a9b7f2d146df4f37968636fa71fcb411c7d334e59f8e3e9a0f2cf46834cc395c6330a684cae11a1136be56f8daf19a62baa6d7cdaf15ed3cd65498f33950a3cc65378e6994b233ae71d8a449a2b285c68a4d1d942a347268fca131a3d38f65078d269c7734ac71d8e3d141a33ac50e4e3d9c7a28aa71dce3b147133a64ee8ce89a63276c6984d2f93b234ba656c9d51a5934ae7978d2b195a274c73489e2995b32b44f84f2f937a3cb64d48f2b932a3ca64c08f2792e23c964ad8d13928e346e66589329a4723647184ccb9c72332c6918d1b11f6235c6894ccb9996249271cc8c31c6f22644564d0b9062342a66ac82f1a1534ce6998cd51c6e2e5a66accd5173d34ce6998e391c6e2e5271cccd5173936fe6df8b591c722d3a6dfcdbf16c538fe71f8b571c722d3271fcdbf16c1341e6838b551c722d2a683cdbf16bd330e6618cd315dd330e6d78afa9a1334246698aec9a1336bc57c4cb99972334c5744cb99b5e2bd268acd15197233ac5124cb99c7a28ca68ace3b1481347668e8d1519d6288a68ace3d1461347671d8a3e9a3f347c68e8ceb1441347671e8a2e9a3f38ec51e4d279a4e347c6758a1e9a3f38f45164d279c7628ea674cce91a4e39a44f54d27995a27e2698cd311a4e39a44f44d27995a27da697cd2f1a4e39a44f34d27995a27d2696cd2d1a4e39a44f24d27995a27ca692cd251a4e345c47f8d1e9a4b332c4944e319c62349468e8d1511f938c666589269a17342c7188cb91a12330c6838e3e9e4712f43a54f21881a00dc3a14f1f8cbe12c428b8eb69a8b0f046a24e618ea20ef47304e279946389a712c2751c493c7664f809b00fa019a78dc5450e99386e64f8e1a9e3309741d68d9f0f3e0e8270ecc9d1c3937066508dc09e2f327c04080669e2b328c0e682f3038d3c4e64f806d04be019a6d0cc9f087532de65b8da09e2339142ba4f0f84e6352a786c51119dd3c2e3a184690f9e3562784c74d0f2e066a783c74b0a5e1f442964f0587421e7c1cd4db39b663712781c3230ea13c06295874a9dff14bc3a54efd89f6))) (q (q (ReplayFast.packedGroup 6 0x2562891c0eb09361d12890c7431ace1f246fb511f8bbe17846f34c7598ea326a83ecbc7178a23544698e1f01d61d0c8408744a0b31d3c5848b0f164a3d9c7b48d9520b236a479c907d19a5447638a8ea8a237381465cc58f1df53e167c28cb8a23316c465f51179d2239140ba4dd98b5a376288ac12f0e91444e313861aa2231d4419981031a21443e8848c970b62184a886c125024e3252777ceef0e85442e25c86dd1bcd3fe66a38ff89d8b30a464c4c23933626ba83cc747081641e2802c74311564012801ccd3212e400a781cf0318463b12884c5cf0ba6325a883c5b10b9e1852882c2652207072c0ff903aa20300ac10f4de984ba0f046f450ff84861ea4120506f8b8e41ba87ec4011a1d43ee2e390f98c4e185287bc2d90c5a342a87ac0ad21e143ce4d2908d134d42d611187a3044135ae6b590b49cb70b643138e5aa15b42b425d8746a1e301fc76d50ef8136027464a50c1866a0cec3a88c990d624302876c2d30eb543ae16c8618a1d32b045998ad116463424873d0971625439604190d8a1c715643748ea8a1c315446d350df8f460a1286ec3370d4e1d4286dce9d0f0e3a7a791c74f1e463a8286cc29b0f520a6286bc2890ef60a0a865cc37186a432c3a650d585b21852863d0c70e9d434e3a28083053543462ab844d1dd932ee0388cbaa19f414c866cca5193132be657875aa19715547e58ee6a193144c3878700a18f3be43e98eaaa18b32941568c98a187041c78150c1994a326a85fc59f1df542f63868700a17701143a250b98c5a185271ace350e9535f63a1840b1af942de32890b58e4a1c02859c0831d3d38d62898e34a163072c64a50af99da2fbc74e50ad81fa3c8c3a750ab806a0d5c10f4bf59dae2fd476a50a982c6352a825c25901560b7c82550a785ce020c14b4dff892637fa852c62d0c2d428e0e88226a1430394073875aa13f096c0f28fa89e5330b464c4d258e8e12e436e8eac9e2702047894dab875a36aa802cd191a46413445f4ccd8e9e16346664d0b843a1ec4112505b9952326a73ace7520b6342c53d8a8d14ea40127ffcfff128a1d243a38931204234944a689609ffb39d47fe4f379cea3cda7add05b1eb532e6685905b1971341e73a8d069b5f416c6d74f3d9ffe3cf2656d00b1959347e8058d1ea0bb3ffc82e8f29138934768058d1c9e97402c7a54ccf9ffe333a84ecfff1a49332e82e8fff19953cfe7ff8f3e9e6341748058fff1e622a9a71dd05d1ffe402c71d4f259ffe41747924f35a0ba402c7ff8f3499d741747ff900b19d62a1a734d05d1ffe39a2796cfff20ba3cb284dd05d1ffe3ca44df4d139ffe41746894d1b9ffe417468d4d239ffe41746914d199ffe417468c4f459e823d127a1cf411e853e0e7ff900b20ba3e0a7b4ce751ed136fe73a8dbe9e7739d479d4e3f9cea38fa669ce7519a53d7e6858f5e9ebb342c7ae4d09a0b63422661d05b15ae330a84ccd0b1605425e6858b04a12b04a40968c94a127042c0bb50919cce25fc4c3508f8da61b643ae508d8a7614dc64d508b8c6a3aa2777ced30ede3bba844c7471dfa1f4c70150878f323afa842c25100620892841c207041a3252840c8d50936234a718ca911b7a38c282bc6511f663aca7c5cf8b20ae325a83fc12f0e9941f65998b351bc62c74590507b8e8e100483cc5631d5941de82e8fff128a344a83ac6270c2941ce126824f0eb541c669a81df048d41be3118614a0db39cc53c506b92ae40842828746a0d3342c82d8b0b0e9e295c5268a5f14f62a3454e8aaf15822b446848b05162640cc5878b031b5e2b3455e8aab15322a2c833ce7314e940ce73a8b2520663d9c79d8cd320cb365479c8da920b1418e35383390ea14186174823ca0bf1b6c3674e418aaa1d2a82bc74f0e1633562c78de69e833ffc7a08cd51286339c82b8e4099ab333c7204ce7a04224ba685cafd1f8e2bfa7ffc8f71ffe23dc47c8d0b19ce1d2a685c0fd0e8d3ffe3a78f2311f139d673a87511ffe1d2282ed05d1a163c8466a505d8e8e335401c8d0aa0b72b6c16c8ad8a0b32e3c69950579a4a3cfa82ac75103ce0d9c7814e079c0e1d42829c6b70d6a326a828c36f06d21b2a6e1c1e71b853f566cd8fd51931413e174863d053d413646a80e911a5412e16582c6a093195c3804ff58e8612542048ff5208f1f347755045892e12643ae4ff59fea1d0a6c6c7430ac6102c6c6504386be1d3a820c12d0e9140fe3a68563023a1d1a81ec74b0ac612b4632503b83c63b82806c077201940165458a9f155e401281cc255193140de1df83a2a06b01d4806503396662cd46cc8b1b164140c64ab815b12b140be3a881010666361a816c9451e6540ae1ac83b1196938c654c8cdb95562af268ccd1919b638c2814ca75204f292c52f502592ae14044ac5023823a1d1a6cdc06f0552366a810c95702a6256280fcab7055e2ae2688c7511a221eac762501d961e2c8280dc74501063a7280ccd291a2d378655b8de11571405e37186c8a02b085c1088c94a027057c0b08c94a023269429b89a6a00b3d647c48f5b15a23d7468490049c3f235446980f101e63262638cc711c3d403e5578ac0a01b01a476d500b941207645054c5b9d5a316c75750098dae1b843ae50079c921b22802cf61160a3ff4801cb1320032c8c5994fff96a20dbc5a94ffd9ed2334c6ca8f391a52) (ReplayFast.packedGroup 6 0x1ebc10e5255993234d40e48224a4a71b7436652518db6195c3644c0998123eba616cc2d249f303c64c524d85ca3a3a925c35d04393d0e92289791e85399e4d08e6698e3359c3e58d5898ef31dc6384c678a463a247768c5918cd49261ed8ee6a48f048c3a4524592da46744b750919326267c8485243875a098c1cc524184d60f049024dab87ae098c6d55205a40a0e5a91fc0ed1d3d48d61b19234a47b00cc12890b49797075c89b8bcb043d48ee8738b22a4730bd46cfc3c11b3d48de790821ea2030b5c8804c2392fe308a91ac35d24671d3c3518eaa99b31d3c0eb8cd8a4633cac656522f8e9e075c9174f219e4200e43a34f798102097c7bc522f875a3b3a916c0391dd948ae6038c0f1f5d48a60eb82269f0b3dfc7c252278e9e1a8c8635225853a1e1414f5223934a06144d35221831225fc4d38c23930e308a90fc74d035a02d474d521d992e442477d521b878239da68dc8970e8a22fc8408d1a9a47225c6919004a43326244cd9038a33b05948ce874ca42f32ec6b34db5878236d290ac6232427332430a51c78106471a908d09914c5483e1d682f51b561e741d050a1a14236ca906c5a90b5e325a905cc952413020414b52078e9e1b6c75552058f760e72901c50f0a22325a691cd231a32420446052018ab63a428ffd14705be478a861c7511f36079c86151fd8a76111c70951fb89ca3ada82dc2ad0c0e416a8fcc1e7078a429a8fbcd2f135e270a8fac25b192947c631391f0a3e703e476e4bf985022fe414451f1889a178a697d1af1a5d32b68d78cac9a6346bc6984f49a35e3d22674d1af19d138ee8d78e3a99d746bc67551ef8e0641128f6c62d0c3547ae25b8dfea0b7416c64c508da11a3eba5eec74b089a2f728f4c62d0c292f9e5f38be902e1479e085832ea3cb0a7c5f98296a3c70b2412c82c6a3c3196c8a051dfa1ba418c64c51dda11a1d2a8edc9570a0e2562808d0110e9540e64d8897f1a55433e83190ce98eb316c63a8eaea1832cac59686b32181335e5358a6d19ae40e28ecc70b216d42b6856874aa3af1d2c22185191d4547562a9855d0eb9474e0c581769fbb0b643118fdca3a332ac64d50cfa1ba433a602c1ad02ea30140b851cfa13a25344b0897712fe261a8e6cd1f1e65472e2f78edea3931d3c66c834f1817302c76751c7835a05c26e0c65f1b814716098874c9d0301e474051c3977a2edc6a151c18b6645fa8dfccc11add46f61238777048546ee28b8519192d46e61b68045047941be2d5906ea36b46d43a851b7a2da0cfc36651b586da35ca8d9c35f06c61d3c36e8746a36304bc3a451818e8646043e48fc0a35f27448b589ce9e7f3cfc4a2894ca35b2a0c1308a80a1832cac8608b2ca3571d2c3868ea2a3531d3c25c8595234f3a843f48de6a34b12742518c9aa347195c3a74c21983a30841434c27985a309c1434d3b8e8632547f18d3aa3431d1c2aa8d249ae71d441df8d729ccb1d0c16b80351cc9467e3a78ef90fba3aca8cec5150e95466e02282e3047946660a8814d0eb5465e36787d90d8d381e3a88e0706da079c3dc8ec8a32b0b240eb8bda97bb1d2c38785630a2e45425e9cbd317ba3afa8c9c9b3134e147c4b78977212146464988d2d0e8e25844b1902112863cca87cccc921f1463e2c5918d99923bea8c5cabd157e39c45528f7ea30b1d1c2039184a31332ec6ac51878072343a8c2cc552111387661b8e1ca307101c77551818e8611242498df69c7f2cbc71f517f8ba218f43094e1d9c9238728bec751077a3f1c70350078dba401a8bdc71119653d1e7a38993133d45e689b83ad1e0945de3a7870d1bcd45d62d986c8a2e71d2c3868c64a2e32edc5de8cf503c20b7c14b4d1585d2078414b4f5f81563b9a68fc8bf112e346284bc74f1b4e1d743888ef89caf395c3a84f5b9eb6425a661ccc3212d3d766618f5c9a5f34bc68f4ccf999e259279fcf3f12cd425e84b8f5ea017425c58a4daf9b5e2aec5674d1d9a3a402c68a8a54a2df347452850999a3a293a6d7cdaf213134265698d08a28f02dc8a3516d86e61d228b5d16b0e9615ac0d38742a2d71d1c2b3874a9ff3145426f85551f4d45265dd9148987330e47fc5057a0ae1d3a7c5cf8b0e9d45a616f82e922b13fc62de84431fe1459e2e390c8a2970b648a5511b9876446a81fc557207d45962b784971d253f9628985151fc93e7e7cf874ca2c714442218e969cbf1d441df8e5e9a9335243a74ce197663382882c3032209427e1048301213d45862e98ff0a1830cf48605087a10e1d22815c2d52055457e179826903ca38827e9cfd30e9930ae3a88c1f18560c928aec50f095a136475b4d0583b234128adc1d90e7a1662835d06b12b134b679e8d2ca2b3189c30c51578b6616c464b4dc58e8a37143c48e9ea2ab0d641aa875aa2a71d3c3858fbaa2a312b4751514f85fe1d428a5c627229545365688d08a2971d0c0158ed2a2933e6c81d5147817232528a2c40b1e42087a8a1c747080234928a0c4b11d6d446e61b85bf0b3e446a89fc6311dbd44f638c8ea8a277058c81b513987b6184a89bc2fb05fa325289acf8f1f220bec64a510ba2161d3a899c2e3058d34de3138d36a26302b40588c94a25f3d6c7ae512d9bc61d42895cd1b1a26372481089429b6f011c3a44e818e8a3a043bb8db6a2532af4893d099159a36ba892c95702ba)) (q (ReplayFast.packedGroup 6 0x4c849024e9d83663a7299ad2470e8d4cce63d8f10a443058c1ed9204a5a344347b78747006a45b4968922106ba0b5c97d52218e8e00d43a8874f0c9e482c36685b523660b5c10f52d19486443499689b91262427479f927312fe262c7ff92712122271c69890991e863d1c6748f4b0e8e3dbc01a8ac916ca264c59d8a571ce6298c7a78a79245a3d449688a431262427479f8f4324e625fc4c58f47221a4cb44dc8ce91e96295c7398f4f1ffe49c484889c71a6242645318a79245a3d443a487791326261c4cd87471ede00d45648b650e962cec2da86c30d7a4bd496f922106ba0b5c97d52d1a4d6401497c9219138634bc814927525a20d74986533181064cbe0d990daa4431d443a792d10e3649d491990291a5e270c4d789a5134e43cc910818521994cb63a3811d0e913dee3678615191746cc9854f6f8e961d1c3a18557089a49ac3138d671dda16cc2d886190072316467d9203082e3dbc64592470a9d322e6458c9308f23dea98cc7470e9a00d41ae92fb0c5218543a3835d078216d472e9309045a48240939137263144363a68747023a1d2298cc125024e4c64886532ba1ca4bdc6165329934a269c8798189030a39aa966cb2320663d9c5878b0b1bc64b32993c9a5134e06240c28d3497cb2f9476b5325a0162c8a991c2df04024ad2990c2c1056e4c1c10f92359e423bb2681cdb71a05319e313871b089a155c16f8201256a319c7768593059200e491a92faa63f44dc921531d82c636d260cc1ad0782306467c80410476350c8534ecd9d961eec766531b9486295c73992a4a633350c9655285a50a3bb293dc743089a125c2b0927aa5f324c43a38749128a408497c531794be4c0298ace050d9d4c4e31185ab0c294c464e38d30a61f2cac8ef8b2ca61b1854985c2d925f54c2611891691cba1d0a983c03525414c1665f8e050d994c0e4b09270a5f74bec10f520b8d961fac36351a3a3660d748d186cc99eb33d490550a38496428a8a4cd79229141d68ab9074a41309c490451499a86452464a530194ea49d297fc1b319f14bf665491a4a5f708ac10e4cf199e23eca86ad2a121aa087a97ccf331b914bde5f88bff21b143b683990eca5eb0ba4118861905b24b0a876d0ed25853b461258ed0a5e7041473b52bfa57e2cb2978ca6314f248b2977cdc913114bb66e48d2aa5d70964974cd6d1c1d301e6038172a0b72c846d48b2f1a0e39ea80fcab71572407c82d52d196361d443a78b091bc64b42973cd0725cb39ec6d4505b8c12416a971ca7524ea2a62833d06724e94b866d28700a40f165490352df83ba092c1224c19878244c4041826f2596306414b52cfa1ce2d9496752d1954a2a7c9684e0f853e0a6c0ee8e0ea5bb270c69752db993234d476852d9853e479479452d783c20a5a96ac03304a2088a969c08318093c9645487430e8a22fc8408f24a5a32abc7ac8f89225e45347b090e7259f2c8c966cb3319a64192965c1e11dc1417e327905ea593479469a52c78572087a962d02924e94b0e113877504493cb67968caca5833d848739001a0023ff295fc33b067a326295eca9b155636f455e52b9a5721d3a95dc4ab097e47ea95cc71b1fe54ade71b84169ceb39d464a52b584d60b3405582c6a567020c86d52b18aaa1d2a957d19d1f6a1d2a956c6230b56186a955c7190e261d72954cc971efb11548b14e3b9c7639cc7be52a78cc21c9486452a59e4e3df2951c58b217d4a86166821ea53f164c341529da1b61d1294dc263241d38ce3a5871b1c654a664d28189134d4a5e3a684df0a263b9a94ac407092a3c2a7e6c26b059a3f326a5c26b1a954a4e29a875ca52305fc7ed528f9bfe3c2a946c7210eb94a2e3a684df1dcd3eb63278faca5130dac3a45287a33a058c7734c898e9e1c6c2c98c8923e14a1662c8d66a053295c5218e7320514a0e3138eec9c7f3d848738e3e9bc3062464c4c8999123aaa8ecc5c123b1419e52b8a4d14be419a753c6431d4d38fe5918b0f16662c8471f9064a18b2adc55c901f218a3782620c74f1882311425b9056a4671d3c2c99232a503455c93fc63d0c3549f66538c9aa4f73c2c790926598e249946b352799c763df293bc6ab0d5e1d72798c4031dd939d66a18e269e733ce46d45059874a0ea43ad51cf8b7a18f48ac5005912e4012922d245239d44ae92288972255375e6eb9058a067375c81951ada35a375c73a50699bae46b48345077a48a225c83b4ffd9bae3ff27bed1ad1ef9417644b924520b93d468d68f509b6346b46d84ccb912e332a8d7d1ad112e49148d78f309c77225c9228e3a9e4b225c9228f249e6b46b49228897235e3cd2734c8971cd13cb644b92451e59426e44b92452135344e44b92451a25346644b8d189b9349146e44f45a48a3d127a0d2451e8225ec4c84f83a35a491444b91af1f0536566eb8d949b53375c6d45275a35a2a2a939d24512f149c69228976a45b46b4546526fa4de48b4113526f8c66103c77652678aae3a249338f0aa4db0e843ce8398a45b0b64916526b8c4e1852934c0791d3d499e790926585b2087a767c5570c4e319a619c74f074a0e846198ece99d749148d6889714ae33aa832cdd71e764192791d0ad1df21fac79152638dba137c36452618e1a1d2a92fd245112e39a46e48ce71a253cbe7978d2ea4bb3a343a4525ba3661b2292cc21f24af) (ReplayFast.packedGroup 6 0x43c2714cb2b165a36ec19e833b1c513dbe65591a4a5a31d1c9688f6f26320b3401a916d25f6491c8d153198e8e3dbc01a92d10ea219848b693190b6a1b3c8d9930ca6331d2c9689319265a1d1c7b780350a26401498490051ce6295c90f87510e964b4498c8661265a26e45648f6f0a261c3c498909d1e7e49cc4bf898b1326267c5218aa50e8e45b48d991a30d9e44643a48fff1e1a475c3bc8fb125ea3ba48c992b3138e120c6988d1f21324bc47a15309a5f6088c9848629046a3b9c3a380350e923ec477490d50c324acc6189118a6634cc43a24c3189023c32802ca431262427479f927312fe262c3a59319265a26e452b8e73243e2b243a38f6f006a264c5528557200a46449389091138e34c484c8a6314f248b47a182d725f54ace95987449e87290c498909d1e7e3d0c939898b1e8e33a47a58a571ce63d3c7a8919124e2261c4cd8b1b0ea21d1c59d835d18620d843a78b091bc61d2497c83711a5640e44e18d2f205249d454f8aaf1eb23e24897914d1ec2439c5918b3319a636fc6ca90191b5239ec6838b2f16422c3c89392bd263632b47958d891bb643b290fd21f0e964b4498c932d0e8e144c9238ee6a43f4b443a886610e8e3dbc01a916d243e4c643a585590aa24b443a8866106fa0e3c1c687471ede00d428983c10e1e1c048b692f51e020d7411192fb21aa08b431485b30b62429c8f282970c321d1469a80850c7203ec7868da51dba1b4c9824f01948624c484e8f3f1e8649cc4bf898b1e8e1d443a592d126324cb44dc8ce91e96295c7398f4f1ede3c04802919124e242444e38d312132298c53c922d1ea2264c4c3899b15922c6c5528b3b0e9e2c246f18d490a42269c4d789c31a5e40a493a8a9f155e3d647c4912f229a3d848738b231666334c6df8d951a4234cc6d48e7b1a0e2cbc5908b0f224e4af498d8cad1e564be46954d498e9e1d1c97a874b0ab21544330838f0e1e144c38087230e3e0f048b68d490c3a423c6d38c6f1d9e38526a4c74f0e8e4bd43a5866107220e3c01a870f0a260f048b686150b6616c47678d491c2e322c3a78513078246cc62093051d2e1d240428c631fb63e347058c9b25ee4332645c2d725f5487e2da921f19161b3a767c5130e8e12c48ab8e97010a0a5c11682d725853c063a585130e8e155c9238ee69edf4b443a893190e8e3dbc3a5870f0cc2144c3a1844d0aae3c047518743089a155c10086271d9e3bb401c82c91f26087c8d98c88a3e314cc77251698066492a895c9a5134e37860c28de0a6331d1c98c912b0e9a0f6c0b183c122d23a6c0d58748a2d30f6c13580b7017244d298cd2d122564c643a1916923e21d1c1ae874d0782058c99a90fb266a2c2c5218931213a3cfc7a1927312fe262c7a389bb19d23d2c52b8e731e9e4b443a8866122564c644548d23232249c484889c71a6242645318a79245a3d444c9898713361d0c313874b089a47c43a3835d0e1e2c6c59d91590c2a18fc31c85b50b6616c496a927b23761c0438f90e525f2383a87dc745010606b40ba8e9b015a02c487d91370b6a4b5460c80f91dba3b2c1c0932a9c1f189c30a85b5078245a45648aa51a5640e44e18d2f205249d454f8aaf1eb23e24897914d21ce2c8c7b38b3319a636fc6ca90191b5239ec6838b2f16422c3c89392bd263632b4795825d1c1d43963a18b2b165a1ac435586b31bfe1d742b48d669c1f26944d39327030a4b0c13d8e0ea66b44ac98c87430c4e1d1c99a92d10ea2198489593190e86189c3a5874706ba1c3c8b691590c2a18fc31c85b50b6616c493d91bb20921c7c84792470d994cd63a293350b6a18528f8d2d10e8645a4313874722560d741e0838d071e0df490f92d523e24b443a18627243e1d2c3a3912b06ba1d44330870f22da4cd43a291590c2a18fc31c927b0b6616c48dd90490e3e423c92386cca3e33b7407d8d6d1c1d487e2da8614a25744ac968874b0e8e1d341ed93230e8611340b1921f0e8a09ac10082df0e9e0f04387916d0c4e47c43a6816307b60ae474d81ab0e9147c6961822d23ca489469a8ca923e2491c8d151f1a5f63c846fb8dff0b26181c8f8512b8e8e44ac01a92d10ea219848b690e50b6a1b3c8d9930b0c2943963a3912b006a4b448b690e505ae44aa872c21f248e468a895ca43137624c484e8f3f24e625fc4c588a91a4646449389091138e34c484c874325a2264c3a58aa50e8e45b452b8e7314c629e4916912b266a16d487d512b948624c484e8f3f1e8649cc4c58f4719d23d2c52b8e731e9e3d444548d23232249c44c3899b0e86189c56487510e9e378c58486610e1e2c6c3a38b3b0e8a22fc8ac8615210244ac31f86390b6616c469590392376270c8248d2f0e3e40a493a8a9f155e3d647c4912f229a3d848738b231666334c6df8d951a4234cc6d48e7b1a0e2cbc5908b0f224e4af498d8cad1e5626944d38535211e491c366533587820974853933504f6439299ac22d25854b463a392d1266a00d4166910d06ba4bea8b1c14102e144369689335059a1d1c01a826b221a0f043a5916d05be080497d92c3236608b414b808522c61d443a7864f0d9e44643665335a21a4b443a393350e961d0c226855704d60f0499b87430ea245b43a7864f24161b348d9874b0e36193c22685570c4e16cc2d8932124063b9c6638c671d454cde1ae8627250e)))) (q (q (ReplayFast.packedGroup 6 0x385e53c922c9d9f0bc41de839a9de308449654f319e623322699c20b1f994c5e52b8e73262d36566ca8d32a6673e0c55e4ef58aae153a7b6c44d0e85365e4c9905c9a6f34c47a44f2b957a3422899c0a122654bd68b78a62a65f2afc6844f1d82d23c7268bce8b226541667ae8dc4a1ab44bc86a5289a5124162979c3c102ce4bca6b2c1691ac934a66948d169fbb3f743a14dc59a124b02904c3c12411469646a91a511a542863de83989867080489951939a323cca86dca7924e537d66ae8d629ea301f476d4d1d823a1d3282cd05906da1d228c7cab1158139ee5978e7aa18705a46aa4d618c7a18626aac1b31aa938364d289a71c1a14d46b04d3da20a34f464a4df1a26237c43a291cf0e852ed65dc8bb5218530f62d38c3d231d4aee332850f25753d267a48d1c99d333a468e4f4b9e923d2a690cce91e9536566ca8d209a533654694522da45a3d42867d22d153d49ce9168a9c999f333c9394f3f9e7e49ca698c9c91a6149c64b19270a3ff08048ff51fd8ce21d2c33991fd219d3e9e8ce8fa6a52b4a543a14f319e621d0a85dc2e90c7a42ec1204e1d986a3872968c2a9078a096416f807b03ce0a8261ccc351871345631e8d14a4d315a49344cb5879a32d2791cf230e9d31c66388742a36f46cc8db4d879b0e1d428b2d1650e8934066db8d00a64336dc3a0841899ff36dc67f4c2d97fe30b262cd0e71bad32b601780e3029e00ec75e4d1f9a3e32b27a1cdcb1e8540a689790689d9b3b343a750598e961d241b283710ef21d4482c86610c9e1d3c33186651f8e40a462c931326424b443a3916d1bea372c86d8c9d2366464c6a48cb51866428462c8c3125a142863a280a105c642828c9c75120b219843a487472052316498993210c9e4b443bc8df50f6a372c64e811b0e9e3f1c8c981691b3d464e7e39015259632526fac5111efa37d48c950db997e48343655193986a464a7b7c8d511a63dbc70f5059a2da4b443a8902918b239f482c90db0a221d2a86dd16d25a21d448148c591cfa139c82c87490ef24c4c99090db262602846188744a1b71d2c8c9cc391efa02143a282e31d39416627284e71e8549de93b8b2c9fd31d0c31990d10806480a990cc5920521d44968916d0e921de43a3874b26261d0c319855721a2100c99086631b96480c7fb8f7d010a1d141718fe9248e3b9a990d2471cf93b860ed8ee0a0eb45ac0cf8ee698b31d1c3a88c590c9e1d3c1ae9075264200d497d8629059a1852990d0750e920d941b887790e8e31643a886610e96193c3a78fc720524b443a1926b0e86155c226835d040249bc118824d24ce189c86893210c3600e431e92fb258e1d1415a8db324da03bc82c50758e921de43a38c590ea21d2c327874f06ba198c332902925a216d43619075006a4c1c72e92fb046218a42d991572326480c61c87451f42436a83ac74718b21d4433092d120523f1c327874f0d861d2c3a18557250e41d43a5874306ba11342ab860f2642490a83ac6650e861d2c2ab864f1f8e41d46e285111dcd420e0b3816921053dee08f811b1929426e84d8cac98b31d2c3a38c59006a3dec16692fb04024b0c11891b30e921de481492d122da1b3c36691191efa3c343a28085265d3dee3a38c59006a3dec97a874aa237446c65f4f7ba2da3dea97ac747006a1d243bc85b525ea3cac3a281b325653cae814875125a21d1c7be863d2232186416c8f2a98b345b462c86c7248e1d1a937d26f0e8531663a58c591a6d4afe95f8b2aa4d318d489e51238e8a448c9344c598e8640a42ab844d0ea21d1c3078eed0072491c1648f2a9a6f1d0c81492d124d6473c69b874b0c7616cc2d887430c4e1d1c8b6855721a23a24901803918b233ec20b8d971eda3bd499984e5197e3c342f485eb1de14cce2a78c7b1e213bd62d985b12406155c31d8ef51e1a4464999854e9deb17a477a4c6f82e22fc40bb4d498236357286dc08521b549be93782229a5f264c90c4ef58bd63bd26e2c7430e961d3c1ae926b239e189c8ab85b525ea3a248688f0d00720eb404282231dba08d407d8dc5224634d282ed05d1a5d43468688742a3cb1d3c36d85951bcd3c0631e8618a1db0eb469c926c9bb744dc1cc4f739ee615e2963c2c3258d362670c85ec9e5745b436393090b6a087a814c74d0e9204743a350399a6a32640ed8244986318f49565293934a269c7069292a1ab4534960cb1b0ea21d3c5848de3258140067b090009e8748349518c96a5e344dc9364d279b92349a83ac66520e9347e4bf909aa32718f430c4c6b98d637fa940c6272501487e8738b0f16462c845998b2f19a639ea984d1b306ba46dc996c64f0e9d40160ff92ca99b7336c6845315a62a482a7ffcfff24e146468c89270a4eb29dc93a53158db61394273920d262936a60f48cf4a6470f6c99152c983ce4b2280cc8d501da234a82dcd95161e416c80c52fd91aa234c97e8e1e9cf736fc6838d951cf634846d48d32a5a34b441b68748996b0d6c1d482cf034a32d298cc11f226d4b463a892d1263219847e3864f0e921d3c802919d1b3d40163a39005248e09ac7d0932ca00b0b7c1e08237042e084408d8cf4a65b1d1c965811f028a046c64a81691a994b46968874722da491c73e4ee381c6053c75e4ef19de231ac771530d9b9639f28d1c26b24094c6698992d0a5ff4bfc3a250f180da) (q (ReplayFast.packedGroup 6 0x44ca7e7c5111d2d38ce36e86c89827264c84d5277a4ee2caa74ec74500fa3a72818c95712b21d248188c129cef03fc73b533f84c20a9486b534f9ada435a88ec62522394ce610193389d8f0efc1cd4df39be6077c76351ed9bb247b26e3c6f11b8d4ce699c934f0e861d2c287933f26721d2c289919d1c660f5c920533f8c4e3fb420092030b6243e27a1cd471e854d3e09581331a864c2c9a7933f1c660d3c72e824b04a23344095812f02664ce48ce82f50e9615547488e451f9e04bc99c8cd10e9614446638e3326721d2c17a83d71fc9331e2aa8cc69f9f3f3c73a534f825604cc6a18cd1025e4ce4719934f26160bd4748874b0a1e144490a83d71fc949fe2de927ea69f15543a54c0b98163b7299cc74b0aaa4ce260fc241183e08f2719c4df0e9e38cc36e8fc7269e1d14022874f0e961c6c25c85551bce163c9479203193a06cc6f7807d02423ab483d8c4b26ad4a3e3a7874b0e363f1c25c82ff0ea215546328121251d4d5e3a19357253938ce3a786dd1c664d3c3a280450e9e1d2c25c8f07233a14440d981211ae63edc83d92b30e8535ce1b587511ae6042c0f18d5524f5421e07f90869e0f1d3c3a5871b097215541b58c650242316c7838c9b0b263a843f4874b0e36319462d90531cc138ce3a786dd1c664d3c3a280450e9e1d2c38d84b9267e379c2c793551fba143c2889203036649ac83d92b30e853f763a7874b0e3612e47dd8e150aaa31940908c74a4d7455c9358fdd0c294d563a7874b0e3612e46f3858f1f7638549a787450aaa0f5c0908c7518ca480c64e907b0e863a1c9aa4e338e9e1b749a7874f0e961c6c25c85551bce163c2ee85db1c66480c9858e2b0e854d3e3a585550e9e1c6c25c934f23ae454c26e84d90dba3e2a8a9c74b0e9e15549a78e35089612e436e874f0cae454c70a812118e94d3e3a7874b0e3612e42aa934f1f8e4d9426e84d90dba379c2c7920326a6325a9b2c74f269e4d948ea874f0dba17142de85cb0e9615541e08fa70e9e1c6c9a782ff0ea246a425c8d511f8e4cfc6f38e150bba3efc7198e13240632746f780811fb63e3497b91dd1a6a316c1a98e5ca3ab1b743a5855507823e9c17f87510e9e12e46a88fc70e36379c70a858f23aa3a442a79203023a32749478c5b1bde112c0408e1323ba3f6a9a7ce8d0e9e193c26f874f0dba4d3c787874b0aaa4d94943874f0e363a3491384b91bce38542c79203193a475474883d9035604846a2928f18b60414225908d1c254756350869f0ade15c48ea534f8e96155499c4f0f8e9615549b292870e9e1c6c25c85c51e1e0f647488c250ade15c43a786dd0fca1d3c7468e151d52369c31c85b319794d963a7874b097215541eb93651f8e0bfc184830b1aa21d449ac8743089a38cc36e934ea6cb09ac3a585551fca137c8548ee6a51f316c6ce534f8e9e1c6c25c8de7269e163c94784012405489e3a78593244d4d8e0218c94a6c309a4778535f8102383a9a5c24b26954d763a786dd0c9e4d3a787c5c71e1d4d6e1a6824f1cb94d6616f826b26754d5e17482e319794d561668d5d22654d4e2218e32a6a3155425c8eaea69f1d3c25a86a51c294d360da8c18a69707741234f078e9612cc7578c731e0d36763a78fb31d6648cc6ce4df9a0e637e4113534998ea3aca947c7430ab64a3a8d4c74f0dda46a29a3c2df008a020c0d98e8b01bd3eb68ab8faca49b0f0c92651d59abe4752631c7452246318a8f3c3c503ce479a9a2c55b1dcd4d0e2ad854e9827055c64c4d538366354a752c03f04814cf636e86571bcd3076379875ca67f080c26f836b267e1d1402282e7183a4cf41ec874b0aaa3a948ce921b0f2203fc1e0930b01063a7c3a1911717f6189c64c80ed1d113a9699f874505ce011499e83d90e9615541b58c891d4a1d0c722929d00fe304a99fc4df267e4cf41ec874b0aaa3b9c7d3851324713f3e1e080811a9a445c07f92f7193148566ec8cbd242a12147e4533f89be4cf43df874b03b215541ec874f0e3612e499f8e8d0a22143c1eb8e910ade15c48ab8cbd0c72193c3a790c70d423f3a9a0c17d20e54cfe26f8ee6a67b1d2c0ec933d1f8e0bd43a7871b09721b746f34c1582d2050c0a38d4ca67b1d2c99e8fe5182a09c493d533d8aaa4ce299dcfe3059a0b1a99cc12f2515476628991d898cf18f47424cc78c7a3b9c65e850f22ad45462879150a553351c954527b826649ea99bd02d221b339c981530b8e8a01140d992b2982704ac609508782ae421a62ec4071e163174844532b8e9e12d43528eb49d97455c30d4fcf8e9e3f3c375874f1f9e1c546f34c5995362c2495e8aab224e2b0c8a68f5d18b141563a883bd20a933c634f86a119e130661dc924c9c1f0efc0858170a1270efc8494c258aaa480c773502d9a5a40b49384bb58ea20ef45da4c1d983a30941244e818e8a038474051598ea204041998d109827304c11e52b38e8a0b9c959521f954a4af47c491271a12487a8eac69f0d42186431c863f1b4e47548ac50e5807e094487f4fbf8e86156c7df92951f6545c63a2804507824bfc04191711d1549ee0958c94a2b31bac75450fb85be0b1a609cc130266325299ac5130aaa3b9a644c5571dcd43364d78d30a61b32fc986532da3660d7499686ce9a073f1c36352b7a56e340a631c0ed19313cc63a186331e61322e8a68e711581) (ReplayFast.packedGroup 6 0x4a8e2df92a2a54f17049534c25a2da1bda6d6cdad072d4dee9bd874c9e3b099c78e500d84e205ac051900c989709bc6254f7d8b863df261ecc3718792f461648fa2a5932f0c5df90309e2b2f245e29030a6df1d3428985571dcd3e3e01a8f98a73304743a44cb989ce32fc2728cc91971300e72281709fef17647fb51d59f8647547f94cb78c7e1bcc65b4bcfa36635ca7ebc6f11fad48966b69224a5c339449704c1b98362f3c6014d11848e2f5411e53a180664e827cccf990e8d3ef63a786510e1a3ef2854c34f17b541665849058a7474e8c15f82c52152344485485b30b624e8c9cc87450b5616d47c786c326de0afc33087511e2a337c15e82b90156451c3a1874b1eee0f14964536fa6de1d2a7c7c6110b6616c47c78bd10b6216cc61285b5057e16ac9d190a91de20f1c307939b0b6616c49cc874518c20af415c8d910156448424c8497228e32848ab91ab1eee1d2a8d5d2c90e461c7c8048cd1235530963a180ab0e9a137c612874a97a31c048dd874a9a230eb49364d838e9a137c61252c98ea24444964810903ce3f146c18d1117a24b628d5c1370d993bc60e68ef09f1f16cc2d88f8f0b6616c49d18d9102c6380415f82c507820e8a7c7c74301561d3426f8c250e9542a69cd85b30b624e8c3a790a91f1e46ac3a14d918e9a137c6c893449f1f02ac3a684df184a1d2a8d5c74b097246ec2b191aaa1530afc16290a90e9a137c612874aa73302d43a684df184a1d2a630c5b10b661b0463093990d824e8c2d885b3057e0b143a590a91ebd31863a280b50e9a30943a54f5f984a1d329ccc5b10b664e648dd874aa7331ae436086bf27464e6c15f860f0c220b1415e93990d824e8c9cd82bf0c1e18442da8f5f0aaa1d2a7afcee71ebe153c89084731d2e455c6508c61228d4e663a680ab0e8644840b193992746058c15f82c507823e3a9ccc74f2732380481b87510de647ba9ccc70127320f1c6e091571b424584042829703ce371c3a84dc18e9e37042578c6aa3df1bc48f74c6b9d663eec63553a38b6216cc9d180b9016e3e6c98e80ab0e8602d43a2860f2736448424a8493016e02e49ce875120ae4e94741874f0e1a1d2a9d2d3a50dba44dc3a753a59f8e334436653a38e9a137c612874aa73f0c3c8a250579f8e44dc6f7874f0dba415c9cf86cca74309447e2531d816e02e489b86b901561d0c307939b224202d43a28495092602dc05c939d1f8e1d3c7cd87511f664db43a551ef8e0e47ba9cecfc72736183c162939d0e9a02ac05c80b7016a3e6c89b87450ea21d0c890874f263a12e43a5531d8e9e1b7424a84931f663acc700931ca73f13ac2768eeca73b16c42d984df273a30943a5539d9f8e4e6c3078611058a02ac05c80b7016a06543a191211f3644dc3a28493092a1d443a78fb30dba4e742a084731d2e455c2578eb31c0236d29cec4df01561d0c2d885b32686480c3a54c6183c23ea29cdd39b0e9a16cc2d884df184a1d2a62fcd35230541665528f891c6241629cdd39b228e328405587430c22455c62f8c611fee1d2a8c1c2450ef2091a9cdc0b50e8a02ac05b80b9057e0ae49cd80ab0e8611343a5539ba736328c65d860f1f8e305c1408e01061244143a8913723054e6e0e58ef0a3071d3c3a186dd27321d2c21f84470ac612e47248eb30d9a39e43508fb30de641148c14d9d8dba36729ccc56d1d514e5e3a693959f96309267fccbf192e48347e44f739e223dcc67f5393988e4e3a9c8c1d905014e3e3a28dff1936114c74a538d82421d1a9c5c7470ac634929c4c74505c601148575387829a056466e538599323e5c0ad8cdc9fa316bc65f8fd0a70704bc3a453818b7a30c29bfc74d0aae480c7735367a6ce1d429bec24b044a08742da8205236635cc9b4537b9d221f6c7214d739ae61b2a9bcc7931d7d4dde1548284a6eb1b7401a8746a3730db40228fb723714dce32b9262a6e31d3c25c870d1f754dbe3a68513219630928b9c74b0a261d2c25c855522e53c760368f1c9c6b32ec71a536d89721c347595229869e48a278ac1e31e294dae1359220a6d31d447cd936783be46d280bc4df202d42365588f59225e3d847b48d951e72334c6a2cb331646439c8a68f0f9b7a2b027c6cbbd176e350c1e082969bdb0ba46f687790489410e37790429f7f3804386926c9e173c2c6ac8eeb19760b641404d518bf6180c3ae516984a245a28d4c58d217d47563a1862d1fe949ae935874707b21d343a58555252d37ce3a88df319314d4e90a92dca6cb056c75f4f8b9976390475150bd8a2642f2740c1b31d01454e65d8280a3931d3c0eb91c89dbb32540e78edca67f171c0ea933ea4df3974937504f854a07748275177897245da86fcbf721bd475e0378eeea4d704843a451f3a3e61d3a7eec281043e32ec91a535581fe3842878d0ef023e43c464a4e6197f237ea85bc70d0ba242da63bcc6518ee326a732d16b0aaa155c73287469d430f0485352b3a2da338c11e8fb78f5e08fa6c0cd811ae71fb43644f07877a3e6c7825357839635e49654c4b8612389a5fecbfd17de0a6a909d1572425437e5ff90df20f54cde79e8749128a253499b50a58b5642925f9cbed17e60a0a6b3c743089a189c6b3507b97fe2fdc141525399a2494a947cfc9192d481e903874ea42b348c79e894d260634ba73acb3320cb334c8324cc78596))) (q (q (ReplayFast.packedGroup 6 0x482a7a8d0131ea133763a386dd19b950fe17f93eca87b295c7398f4ea8732f0c0ee93ac980b074c64c4e75a1ce39d2750c09f035a058c750808307820b9c0ee8c05285250e464c543b8076037aa1cc0e3007a037a679c2df19e550de664861aa86b42449885433823a1d22a18c31706324a82a17c2011f9950b61ce87bf0735358e7d28d62a7d74c4c2e485c527d550ae8728c9898330dc460c542980f62fc40ba54279f1a3e9290ec59f2439505e1ae84df0e8d3d367a68a5714c55096a1288ab1a46464497c9416a5af32546a192d6a84b1d1c8ce81630e9650943a44f8d85ce020c0f08f8ca84b048c64454239a463ccaa10c3cd07a61d6aa0fc04505c64a72a0ec2631b45506e0b18ee8a22716f48895419929a4c0a9f3d3e70e9d505e69792dd02c626e298ec5b31c3945f63648d7322f94ff65e38bc927f93b465e48bc31da13b5676a8e6d263934fe3a3811b023e34fa9a6c3d3269950565528a9115322ac47878f5d1c6234248738f63243d504e39285c10e014a0e9418742a34f469c3a74cd58e9e194c66a4ef78ea23bcc3f68ef6976b1d441b68bb49e330ef41788f18a823455c65091051929503e31793e4a81b35e48758fa2a817267c4d94f05877a09747825409a28638147195407a7ca18642e99156a17342e43f390a4a80b16ac9f24f0784ba3c1a709c6db1c25500e0b193ec97e32fc45ff829aa18f091411f916d218d49f68ed927ca8031764380522584b248929ffcd7923054d2e16f934aa7fb0b7c62f53fb8c4e4fe622684709c6b01ec71a53f785ce4aca9faccbd0c4e16cc6648618a38f0f048e353f38b56417a6c5c6dd1b153b466b681d11da14fc62e393f09d273a4c74a808518054fc631386189d57188430c50c78b6a080c90553c58aa24f127d4c1e11f513a8e2ad874b240612e421f8ea29c274dd48d98e1297d732fc3a7864f0dba12e493186cd22ea3acc8ab86892406478281ec50f207941b652b916f14c63d348368db124e62abc7ac912f1ec22b048a690e716462ccc6698dbf1a524b946838b2f16422c3c8938abd17d62aaa791cf23218e3aac8d98f98a7df156c26f854e9c27495c9f451dda3ba384a9f6c3bf1b5946f60f191bca0e3455c901905ca4b73f1c1a0925a9d4b34d41b68ea520e13a3e1b88e8ea7d732fc9f05199a70e46643ad815d19b938de71b8d00a763092c9d853e9a3664dd410f53e79d561f5475a4beb94962faa9f2c6170fce18529f1c4b909f937663168dd8a6fb07449be53e18b561b6c6b953df981a4e129eec63d20ba443a9edcd3527a9365e4bf8d96a7b3139c88753d788be31ca785cf211e154f560e892c29d4f1c9c2b886f31d4d47ae3a7871b246647ac70a4ff38e9e124c24a90450e223fca5f5d31715312f2e0eb87bb17962fac5f182809cab075c72a52eb85be4baa62fc20118bd4d0e26f93429edf488c7b753d3a44639ac87953d18dda12e483c523f8e8a00ec91f53a98dc64ea26b4c3ad1ad142e62d590b8979f075c1139229179d4f3e8d9834f0d99302607f8c08a79b0b5c01a8f92a7970eb412e83c107454f2611382d9279149967789264a793088c7908e5d1dd5394e0eb8e52a78f073c9b0505d887e4582797d07712fe34ac691902d1a5e1d2c797905d253243cc6559030a2a345443a54ded83c237b29e2c56f0a9d395e0858e569e3739140d58f1a98e716cc6874c6d98da31cc29853c3a2da43fa9e0d0ad1c9537563a684df1ba93f561d68fd4a6ef01bc9bb53bfa0ce4c6c557921ea77b075c8b453bb8b5649429dcc4b918c14ede082921aa76b1d3426f9334a767264c4cd4ca5a532329273acb231ec639d29d8c1d104494ebe09987489bb3376430b53ad84ba35b4150526fa26e32546a192cb839a4b2a6b4c3bd1ad13db672e8f6d24dd4eae1ed874d0aae480c9244ca5a1e632949118c98a2171d3c327910aa547198c95153a98b56415a9d3c3711d7d3a0e3a684df20ae16c42d98f5ea0af137c6b953a5a74a392482b85b31ae54e9633185b10d9d415e7248dcb0d994ac63a6919d25623b9a93ed02524fa40c29cec5d70bb236147249174a63b2fd473f8fc498d746742898d629b8f1d1c3a784b90dba4d147249348a3af0b2c8eb4edb80d601cc76d4da19e263252631c8d518c6234a6e0cb1b0d162c728f7c26307ae3efa9a2c74f09721b747dd52d9875a0bc476351118ea20efc1789110a0e341c464c4ffda67204843a350eb859243aa86acb0915623d6478790d49a8b2a645588f59225e3d846a28ffc97df2fbc7ed5177a2ee1d3a8d5cc791df936468938bfd9b7a2af274fce4503624dea850d0a10739382e3a283c1010606cc7058e9f17fa3262630c7471f963ab29cdc3c519e9475e3a18d4f23ae3262638c43f18e13bc67908d589c6b2f145df82611ada436291bc203246d485617091e2999f333c4ab8f3f213a24c4497879b12b133ee7908cfa99fb1d0c01b8cfc9bf3080c6fc5267a4ce1d0a65cd11919714a3e6ec928ea6b308049ac4c638936318a62ecc5d0e8d4176689905ca50316f49405265a4ca1d0a689cd1324292ede5db9094a6a7344c9a94c318b7a30c295ac3db25693f4661a8fd09c83390471a536da6da1d3a740ce810e8946a632991a8a3cf0db48f35335a66a1d329adc20326b5421e8438748991332243a6532d86a64cb26f8d1471be1) (ReplayFast.packedGroup 6 0x3d14a1a54779e8234ac7a3909128ed395e72b8750999751bc665527394f649ca867ca7b219d48b653d922c9e9b29e4867516fa2de3d32751d16f14c9426684c8f4c9b2f42645324d31936234c296ec9b125b93cfe79f898a9a573cfc4c64f419e7e3d0283bd0771a5534b683b89889a47348c6964f3d9a463cf268ccd191a59344e6898d969ea32ecc7a8535797764d5a61acc351d4549be6bc926e98bb31743a14c25991a31a46128eb91ee21be2a25c201289549ae9359238a83f507c3a2534d86e24d329f4c6db27d138d62e88e34a59707fc9654d6984ba35a2871c71721c54ac60b192b0a52f4a5c3a64bdf97be1d32823d0470e853b460ee8ed0a54716a49514c37986e3f4299bc749266e04749a1502d8c7a442430d5343a68622ac6918f3d1e7e24bc816898d28ca1d1c4a28f331326424469b92191b9251b44d7899b12fe261a99bd3431156348c99b89b9268622ac6918f3d1e7e51e29a1d3431d4204bc3a45017a212319a8d4c5a70b9e46a2750d3431b26518c52187491d4204b42d583db02c604743a3901727523f1c3a881291be93a86a319343148618b42d5861504c24f9475094630e92290c45f8d190b56464480b93a91f8e3a328c8cf3d1e7e4644a3292f928ce34bc69b5343a8c6290c9a189b928f225146675479a8ca51e29a1d3431ffe155c99b8d19117e33a492e8dd523da143c29f848709163764308928f190634cc80b51ed89be3a42674d3371a3222fc6ea85110aae33a4287848b23d933a626f8e90a687230468c93369a670f5c699525d986a30ec6c153b98e8e15549dc4d939b2649743a6812f0e91364e6c9925d128a333ca318a4326864cdca328ce9242a4972674c9b919d251c49884d8f8c3e363a90ac12f0e914d0e2898d191a46230445f88ab17be027c9a1848b214a0f7410592149b271d243a3811d2569502e7ff8945199e51c292ec945199e49744558d23266e5194a058945199e49744558d23266e51946c9946928c6290c37184df1ba215542898945199e49744558d23266e51943a493d3209a497c46094750cde153c4c99471090e122c7a48cff1a6235ec6ee82cd1bfa1d2433087510216264c26f86e30b56414433087510cae1d3c7e38c231b0d51d626f9474a7a7497445589450e921d1445f925f11aa234c83e84a301e649744a28ccf1156348c99b9465132651c49e98f491a6226bc4cd897f130d364ea338f491a5e34c2a05d2f928ce3d246978d309bbb16ac6ee4d7ba8ba24bc4bf8f33130e37244cd946d135d51a64a28ccf24ba22ac6919337131a51944dd8ce921224c4292ec945199e1d24a318a4324ba144c4c994690e9a26ec674931128e23ffc2b18131023a35ec28f897f134e262ca05525da4ba1d243a3811d256b25146678fff28ca26e46749471262149764a28ccf24ba137c4dd92b528c6290c92e84df0e9a138c26d8d92a56b22fc68c933728ca263467490912621364e6c982e104024ad26c9c5ab0c5a361430a525d928a333c92e89bb1b26518c52185ab20de518c52186e30d9649746e892510d9235cc3a7866f23d21d447e4874d0e9210fc74b80851fa60f14085915f02e204b48094fc9992e3f2410094429b27230468c933728ca26346749091262141bea318a430dc635cc3a8946314861d2483786e30d9649743a692510d921d3c6c9916d1b6e33ca6c9cfc919be327c8af909499e70804679506f84c21b8c365916d20de51d49dd82d70bb2175c6b98d931f8e19bc3a7928f0ea240bc0f38d9b1b6e34d411f525da8c6290c9d485ab202e3f1c92e4c23866244ac61154359e8e50d2a3ccce928e24c42a3bd31119d150d6a1a8ce8a8eb1b8ca39c5ab0d9151c64c69090a8df346479e5467931a26247335463a8c626e46909469128a333aa31d463213a3cfc7a0874b12fe262c7a38f4b21223ffc4a2894d260651b4a334e078216381aa33d467136551b694c92c923b64f4aa35c1d31cb951a67a08f4712fe262aa33c993133d51967a0898d1e8d3ea612d8fa8a8c724bc08e8748a71b4ce49c64bd597aa3262a30c39326be3e6aa2fcc15192951768b5819f1dcd516e31693e4a52f155494b54598e8a0b8c74e4edb9db63262a2bcce322da1d243c98ebea8ab1d247228cc126f1514e08d9014a8a31d3c0eb82631cc13a3e0db82ed1d1d513e90690169d3b1d140228e9c9cf31b5c73c4edd8e8e1d3c1d6811f226e3b72735d07d203239ac717518b9f02462aa1ccbc928714bfe3a2804525fd301e3a78bc101f63b346168c06a89b1d3c8a084b10d1a3aca76aced501f63e627c7d16b215a13bc7c7543b810606cc73b94291a9e50ec64c4fd39c8a06ac7e9536f8e9a139c9b74f27825e1d225efc4df266937a63a4836d021606cc0229378a69f09749a74f6f954a38c2808c037006a3ab266ac74f0e36335284dd231213640447b74bfd95223e045fe526ba4d637a25eacbd517be36ca93ad27514ae3c9a90fd067243d512e1669132a89346740b1874d0e9651243a38555251551260b38169072a0e4c3a494490b6a3ea2a24c11f1929487e98d921e983306d460c4df786da33ca82ac75103c646d2755c6371d5532c634f8cb0a1431c348504d7d8e86111c6be514fa29e4152823d0471bed3e3e7c78746a88f3c746f754458e8e30dc61a86ed080a3182a21d16d1b6e33caa20d16d06d2)) (q (ReplayFast.packedGroup 6 0x14fc287851122ae1b1c64887511ae61d1c36e8b0b128a51fc49791931ce6295c2a089b928de25346e48eb92622290c90890db28ee50f470b93e515922c6c59d851316ca264c8879203090a487499084211eea38e42bd8d051e22310c623906b1b764bbca4951ab8aae47a4287851122ae144c29f87511ae61d1c36e874f075a3f22701ce031c963dcc85691aaa92742344cd8a9928da4b12a48c74f075a0d740eb82c91fa6521c1008c0b1a6a3ca40198228a91f16ec868513b84c60eb489d548da602433aa45c71119654e469f38e012721301e3168c06a8a75164a294c078b5640b2978c3ad25e130a60cb8ee6a5871b6c70286c89be731ec7b94bd58e8a45b4a2b8c1f048203fc5ea545b8b56516a8acd1591be53b1616481d7290e3f4c8ca8ec525852f6e164874f0f6a3f4c928948703ae0d74a288bd125862f6c1c58383226e30a45f08c07193146268c48e5aa91325fc4c34d319326266ca408d309e17098c16481d7075a4f347858f92a90f075c1d68bf8a90b4b146a24d178592080468b51698e9e0d741d681d722d22fe479453c19bb23bae16b806d24a1457e629915f1dd632ec72d4efda5ea3772701cc5518a2380c77e91b3278151b68fb946d184135a64c98d68a8fb292c93954839d165162701cc5518a2380a854c74f05ea0d3c1059450a453075c7e9922921522fe47624d7ba5de35ea8afcc5322bd3ac662a8c511d6151fe4608487117d337e091811d1dcd3fde68f921e9d130b3474453df806a3bc288acf7d1e8539d652b8a4d20ce48b452f90cf155e3d647c48e749c0f1d441e28e06a3ff042c1b693789c131d1c25c8d7ea78f0bec9e3501b8e8a0b849798e8b20354ade62492b69e0b3c1468952739d4649ca6b4c97f1ff635a29fcc63327f13b7e2fc8edea1d33d8487451e99c8a155c6db91e90e8e38242da8c4f0b62137c94591ff0ae215bc88a93df222a38248f487471b6e391462791ff08fe15c42ab928b09be16c47fb8cdf192e32846ba8cc128fe337c3a384df192e35d4256874f0dba3374982936d0d1230929efcff907824f7c7fc85572516520c64f947d05fa367aa41c3c11c0e372c64b8ca122ba3304a3f53df8e9e12e466e91851a02108468693df087e35040cc8fc8a7bf1b7425c84df1c0a325c982915d191a30949e18cc1097e14241258faf18de4f7a866c99313364334698946d290325fc976547f9ff23534a3ec12d24dd44568f487470aae445494551ff8aae4a2c0cb8cf89ad33084782d46d23ed35165488d449c1347a43a38557251606648f485570e8e4a2c26f825d1c8a38242ab91e90e8e46c49454e099c121d1c26f855722861b749318d731f8e381432c87511e0a30d2704c74f075a075c7048477090a3fe46b493cb0ea2496c17d82fd23fe185c16c8e5b197651ec9d48ef124ae4992704c5570e8e4a2c6c38745025a04a4704807f24dd51ee7bc8dd89bfb189c2ab8dfd21a140be6298c5127f1510e01a8f2125054ade62892b6a1a74f9430b82e9090a434a809d3e50c2e0ba49744df59ede37d28f9c2fd23e53a869628ac11ede4534750515f98a2356267dc12319f538de71b84169fa7075c1d6828899f7047464452b7a56e33ea8dcc1e705ce46e274bd1b721fd450632a91409f934a1c6da51e982460474644525183ae0eb4140506f9376065c4dc4d87832e4a2a611c34f2086505c36450518b8e1c02619c263059230ca5ead0af17a94a6e1eb929a9bfb03a49fd4ddd9ce6436a874d0e920c935ee4cd8c2099ff2c747a68aaf1b7a3d545608e75a25e453473a547583ae08a28c5cf8123162b0c6848f5d1ce94ece4dc87490e8e40847ff92ef2766308286bc28921ae0a0c3a18cbb05b2155c7764bef9ada09641504bfb97f62fba92fd07d2061413627286c898e3155c63853d3829e00fc75e4d979496365a9fcc55727f149b61d6926c9ba334d480090729e0b38043868f04a3a70ed48e954699e3a4bcc64a54518e9e0eb41649450a8e348c4a368d1ea42b293471e518ba3162ff2682c5df0b6e3412761c7511d921ef476151f584be47d2850ce01214134ce55292bca45b4a3c9165191859a4642641d19325d949ce939928f94ae297a6eccbb7192933963a2808319c948d61a79229216a0b6491a51ed8e8a010467c51878b66461aa35c24b28d5322e8398222a00301ec1db818702e946b689791ad20022a9464590e6a6d70f049b5525d849a0b6c12352718c520b3430a4cd9a15a12e43a783ad19b1348e6919271128a508a9bcd3790e9130864bf92dd13264bb2613cc2718423b22674cbe11c1d333e700870d073934be684900b1bad519e1eb8d8aa5f30ed41dd9072a53f137c8d04c9b99363ecc94f519180623f126faccc31d43449c96654798e8a22fc8408e689b934c0c6738d18a59b402c9668dd6a44b0b7c5e181dd2449486631c861f0c3534de9768ce720ed42ce3a281b321653cce97a9068a69708049a553db85ae4f6aa32d16d06d61b329a1c14f02964baa7e8cd1f25494ee63a386ed27713dc60ec91a69c57156c7155351a6a21d1a75ccd2b2121500e1ec9402996732cc30085fd193550d69528c58a77310149dc4cf7808a33da794d22f18163ca26bbd2bf1ec63da46ca8f3919a62ccc5918b1b05e235da703ce070ea12f96117822097d32fa45f24d199a3249c44a291929e8b) (ReplayFast.packedGroup 6 0x47a4287851122ae4fd487c8627090a312498590d09ecf39cc58d8751154a2a4486d8aaf1582453487392cd1646449c7b38f6f20ca4b145998b2b165a1ac419d8ca523ee266c4bf8986a0371d149db9170a9132c2c52191e90a8226e4a3f946f128a25346e48eb92622295c9088e73125e464c3a38993235639148ce8513291209ac1e082df285236dc10092df20624bbc4cd946d258a3d34a3b90991c2e2a945578f591f123d743a78b3b16ca14fc288850f0aae367c9e382c903ae406c23b8d7724b614442879156a4b7496c8a293fa9aef1d3c0eb83ad154a39cc7a68aaf1f1208045858f6f1a12439c8ab925b232a35daa44d1e90a2646ac564894528fe24bc8c98747161651bc4a68dc90a8226e4a3b8eb92622290c84c8aa516762d944c98a571ce6484470b948923d2143c2889157089a4fd487c8627090a4c2c71554899b7a3d4c8978e7316361d445528a912912436c4cd8aaf28da3a828d5d1e92356042c29f85110a1e144c8ce8e450aae36dc8ab8eed28824de4a0487469ddb1d3c12e92d8a2a716e416481d722a63bb25ebcbd7043946ae3a891e90a22143c7228db723563b849c48f4325463fa462493f908ee1d1417180a119d94e268f48ee10a7e1d442878511241a35cc28986db0e9e46749c491e91dc214fc3a8850f0a2248346b9944f23561b6c3a7811b1c8a36dc8cd84770c5a38842878c06a337046c3a2919b202a02bca29519b8e8a0b8c8b6811b23362f540f08e8aa71339f47e38d9e99db03a46764e21993a31241d68263233a155c8238471059632ec14081cf192a3f8c78b531984c61d3c2dc85bb2922411c77593189dc3513c8d5875123d2144c288850f233a39142ab8db71dc2193c3a78bdb25023882770d1e90a8251fc4a291ab289e14442878ee11262464c9d992c527124acc94091ab289e3b8449891e90a822514a3f919327664b149c492b30a7e39146db92b7205e32443638c4f2406328c80d52b38ea2378c52b91e90a8226e4a3f946f128a25346e48eb92622290c9088e731e9a51dca1e8e170402408458d8b3b0a262d944c9853f0a22143c8ce8e450aae36dc548826305922a645588f5902364acc84084771e162c248c5931b22ae347c6b986c7115246cc8b68035023e4fa49bc90b5039603fc64a8fe320694ace08d874505c6047c5e58ca32406313c36381e1256540d681a8d34a71347a4a2791ab0a261444287919d1c8a155c6db874f17b64a047104ee1a89e46ac3a891e90a7e143c72285571b6e39e477093891b1638cc36e84b90e36324462792031a8e167c2c78cd50d063884342856f090a11fc95585eca7131d3c10082c902723e4a770c5130a7e1444287919d17b6455c71952ab8bde17cc9554e2182360d741008557023e35245e582fb039a3884770938925aa3db41168c9901fe4de25e5c7451d16516464a4bdb8592098c100874f17b652441ae8f0b1f464c7c5e5922ea89f46ac8f487510a7e14442878747289e3f1c3278dcb0fda313c36591b30dc60804a2892811892313c8178c932225513e3a391e90a22143ca279122a05f155c8178f7318f64fea817c627205d4aae72692ab2012422a891c7470ea247a429f8e79235608042ab8db704c60b248919185228634946c58e330dba34049018f21192231f46408c7f26a210849d88c791a1a3dcc23b848508fe44fc9c281d71bf649a48a24dfb9f8a521c69a51238e8e47a429f91ab0402144428785570e9e448c6fd8c9d189e31243638c2319224a043a787451c060bec17e9483226d37ee8f485110a1e480c9408ca30e9e0eb40eb82c90e8e39146db874505c637ec3a385b1184537ee8a293891bf60bf47458dfca2471d3c0eb91ab059247a4131874704021d4429f855724a232ec89191e90a8246ac131874f0592494465d81d70402155c93384772642087c0619264a4cf328c7228db72035448e9018c9d189e35cc6118de528a22f2c0619137245e49929c2d13f09724cac9f385091f66329c9c2513f9952055c2845269a36646dc9348e4d0bda1c8487f875d04a644fa6fecdfd19d94e263a282e32712448c0509266a2d34be41cd522f88ee5162990c7470ea246cc74151ab8ea247a429f85110a1e516c8ab8d7327ca46cc16c862723564c847e3864f1b96392c917874f193a03e418983151a7245a2990d1ab23d2516c7398a570a8226e4a3f946f128a25346e48eb92622290c908850f0a22455c9f286271522436ca3b943d1c2e0b645648b1b0ea22cec2898b650a7e39146db86c722da4de407f93211c66378c498919327664b1454c908d1612075c9de83ad04ba3dd2990ce451b6e14fc287851122ae1b1c8b69379020a03fca2a874f03ae4ef41d69321193a34e46b68288a643143c288915727ca1d448ce8db7221e480c242859f243a1d1499084211c7234146558c8719323bdc03c83c717f639ba8b4d16905113dd66b68288a35747a4287851122ae14fc3a88d730a2646743a386dd0e9e46ac7e38d9ea35746ac8f4853f0ea2143c28891571ae61d1c36e8b0b128a51fc497919328b639cc52b8541137251bc4a68dc91d724c44521921127ca189c54890db28ee50f470b862105b246cca078ac916362cec2898b651326155c3638c911eea3274624915f0ade49dca449492a2bf1d3c1d68e03071244dc9288eeb1976457c6f98d589eeb))))) (q (q (q (ReplayFast.packedGroup 6 0x46c631e944b1efa1d0c08e91b1090e391c9bd9119197946c67318e730e864cdc52b8f4f148604744dc88ab1e7a40844a2894d260634aca2591b10ea20484925893128464bbc73393112422385c59d91d916ca193c9e68b090b7a39c416b871b117e36d44bf93b304fe4b149448e131e9a48cc7aa90f31326426c98d8a9b15623c3c86a8f5d15924b049a58d0925fa4cca8d8c11d1b6e47fc7228ef4a89722ac79e944b18a231549f189311a4634ac4ac8ead25de399c3a38c5311aa39cc8d88de315221d0c7319337148636dc52b93cd023a3d3c58489b91b624c4490890db253e46c49268b651522512c7398e631486295c4558f3d18a231549f189311a4634ac4ac8ead25de399c3a18747023a26e4988921121b64cdc7a78db1279a2c2462988d51bc636dc4a28e3716764b948ff8e4520354b9658d92e51c8e4ecc5649484a5cb295c7398a43117e4d4c4c992c51a3e2a6495292e4a53f2a946de8aaf1eaa2b040908f5d128a4a7c59d8b1b1ec2264c6bd92c520da3dbc5648d091c8e439c45f8b231a3e2ccc9528cd31efe36fc6d7905aa5cb2ac47ac918a9a0322fc68f4e3782421d1a756c8ab128a508a9f1c6dd27c5512ea258747097215547318eaca13722aca11874325da426a6d0cfe31b413ab63a386dd09be3ab4624cc491c6e33f2a25c7432616512c6de8aa51a022c6c3a18e63204246c46f18a91266e290c4558f3d14ae39cc9e68f4f161236c47a98121167604744dc924b128a24c47ff94231a564bbc73393112422436c5578ac11eba3d844c98d7b258a41b47b78ac91a1250bc87388bf16462ccc6698dbf1a524b946838b2f16422c3c6d78f7f2636347c46a84771de941665b2905927664b12a25c8ab0e8604744a291b10242492c49894231676408479e894d260626e49268b651a022c6c6f18a911cc64cdc5218a571ce63d3c6d889931d724c4490890db279a2c246bd92c504ba36f454c8d451eaa25fc558918b15924bb498d944b117e426a925c6dd1d054f3601a82d703ae4f343d7924a9c8f098ca254d018e8636dc94fc11b287d46c68d88c51253e1d443a18db7176a50fa626cfa126321b1a8d8c7510e8636dc5da91b10dba50fc3a351b19cc61d448d883bd18ee36dc6268d010842391c67e929f176a1d44a1f8742a53f4a7c3a34c4d989a45d2a1fd10523fe51ec7228ef4a36304843a391b117be50fa731ce630ea23ac48b993a90e8d467e652899aa2e7398c3a88eb102464f82758c1210e8e155437684b91d625114731875104ba0f049358ccf234e163490191731f8e467a8b9c3c10dda36b48b98fbca33f333c8cf50d3876a0e8a7dccfb921c6369a731ce630b561b6c1df8c7724c61b2409187469cc750fc2898e62a7c7155426f93e298ef3f1c32b8dac9f771d1c2aa84b918ca4d228cfd19f1f7631da98ccdb722da4de29a4c74f0e8e137c36e84b9268a4d2277ad28d20361d1a774d1e90aae3ba40988ef499071d1c4979025190544ee178913aa41b0b2c7f1821521f5349e6938c20a8a71d1417181b328a62f5293ad27515314fee4a68dc89aa335448bd5243a33a144c92151538b76454a80dc11d02464dea6bdc9931af532966968ce725dd464610082512321352608f8d48a35722fc68c87452102346c725d46f1d7234c48108747125e34b4866541ba33a506a600c5430d8d36763a7864f1b39510e22694429b8725fc4c3529187b63a42a23c133288d493628990b6996714e4659528d89be4dea957d2af251a47a49bd84df02421d1a957c12f25192ef612e8bbd05f64d5a698d2ef1a614a368f48751251a1d1c957811d0e8d4abe091937aa51b0f0412e928d1f6a4abc26f85130a224dec8ab90570dba1d3c0cc9204a51b143c2728ef4991f323c94651e99bea080c1b591e90a2646747228db7078243fc872825d285a092c126824f074e0eac9268e110eb603fc64c807b252149361e8924c9cb3266ca364df5a3d237d4085919d1c8a39649af90930a7e36dc1b691ff1d7e1d1c6068d351b8616d46bc8c1b22fa30048d986dd1c9537d68f48df50a7e143c28891ab233a155c652901b08ee12149fd850f0a2248343a88d730dc61d1c36d9318994b47a42a089b928fe51bc4a2894d1b923ae49888df50a7e1d442878511241a35cc3718747204224c48c9899325de266c6108a5725ea51dc8b786db1616144c8d5825d07822a9459d8b65233a39146db8ac9214a329431682e9090a2a4486993310e8a36f46d882a5115239dc7a98c631a3e40a26fad1e91bea46ac288850f233a155c80d8477090a4fec8f48df50ea25224327854128fe251492d87471262464c5ed92b2a7f7455c9fd8627189250da5edd3b32589496e36e8e829beb1d44a44864f23d251fc4a2946f129a37242a089b928ee3ae49888a4321322c6c8d58aa51676144c5b289930a7e14442878ac922ae38cc52b8747126239cc65292112042464c5488e1721b64bbc6de8aaf13363d4c5608c21229a4b146fa5489a356522492d91e90a261d3c8ce83c123460f4c1e6826b1c8a155c6db8bdb04020b7c80d844d25be50a423b93df27420b64744525b95922c2c3a791e928fe2514a37894d1b9215044dc94771d724c44521909923562a9459d851316ca264c52b8e732422385c6528dbd1ea644bc7b353a186ba4e841108c991aef09341279354994b) (q (ReplayFast.packedGroup 6 0x2a446de8c4d0e9e2c246f193bb14862514a058d931ce6508c7a78db11ea6047462a8ef5137223544c98d311c8a51fc9a98d1f242247fc9628ddd26362c6ca0a4c4da0b22ff49e28e470b8e36f4548826121aa295c28987470e86198465b88ab1e7a3d044988d231a563d1c8108ac91b6e2cec55293cd0b564f84a39894528163f5c58586df2846264c6988fa1189a3d24a1e91ff01fe36c458d8f531b1e4a4c93b83ad1faa4cfc66b8e1f20463bd44dc93b312fe51fc609927925ea377483394149fab0f047ea82d920254f1628993c49b1f18e46c74e47a1aa2ff452b905911563cf44988d231a561d1c8108ac90e8636dc59d8aa51c8e47645218d931ce63d3c738874f1612378c1c88993212250fc86a874317fa39c482c87470a2642f47ce543f952236f49db8db11ea622fc897811d023631544dc943f11aa4c444a28b1b2422344c68f8f6121b64efa85ec6610e9e42f438f870d196e144c242856f2362393c369944c9c874df464c4e71a0b247649e68746a3b3198465b851323b12ff60918746a1ab1d1c6db85130ea243542eb85d9197e3e848ff50d59c8e0e347464f0fa0ea34fa9abc97f1e59416682c91b90e894166957930b0e85335e5df8bc119ad391e624874f0e86391c82c8bdf025204b47bc926ea0b31d3c3a187472036121474293cc9c8f4c2c3a14f2fa3b63cba836c70f20a21c7c6af51d98b563a14a398fd70c72121436f92e10aa2153a62ac477203544368868d22a3a347448184e63a69e07448184f85952236f47c24c499892467473181630e8e15549454e638242398c62a812327c1398e62481670e864cdc5218b3b11563cf44bf8f3f02c626e462a8de320424674731924b126250947ff89452846292c848931121323a8c91691d915224f34a3e8b0920da047c7238d5d1f4a22fc8828b1b258a2a645588f5920b242dc5b2918b2636264c84d5059a20a059c0b1905907264d5a836c74323b24f345848a431892058c4dc88ab1e7a25fc79f919d1cc631549258fff21224c44a128a9128fa292c7519337213248b44a289311676059c6f190211b6e2b2483690b716ca4b1454c8ab11e1e43547ac8f5d229a37a487388bf1bae264c893909b17f941b656493cd1612290c548933716762a94a1f8dbd163641b25fed31b17f947665218c4902c63154731924b284a292c4dc88ab1e7a25fc79f919d1ffe42449888ea30e864cdc84c922d128a24c40b381691af239cc01a8b3b0f3a378c8108db714ae4b1452f8f4d23b242dc7be8e7116ca446c7aa8fa11c86264c8ff947f08ee426c46a931b15362ac456091ad023e0b346ae8fa51fbe2c247ae92c11a124ec40e58abd210a44ac7c151ad9ce239cc7a68a9b15622c6c7aa8ac923594766624816318aa398c92594251486292c4dc88ab1e7a25fc79f8fff21224c447518e730e86059c0b48d79258a3d3499b9099245a25144988b3b0f3a40846db8aa5155e3d647c491d9023e50bc16f93591bee49bc45f92d719462c24042816d02de3d747868993263232fc84d920b263651246998b651b894766624816318aa398c92594250e864b145218a4b137222ac79e897f1e7e3ffc84893111d4639cc7a68aa5155e3e2499b9099245a3d644a289311676378c8108ac9229a264c66193cd161247648738b1b1ec64a2490f8fcd27c53f7e1ae8fdf260d46c6242847f197a3c348ab4e63a6161d0a871c62b21c53f3e228843d1f9d4f8e45f909a98a309746b690d898ab1d44624910502d23dea88ec5590db24472624cc4918aa31449f187471cc6048459d4e639892315473191b12466290c52b88ab1e7a25644a2894d260634ac62893e312623ab49778e670e86512c69892111ce61d1c08e899327664b147a68a4b14be4cdc7a78e171372314c46a8db718ae39c47be85bd249a446c7aa937b1c8a51fc68f931b15362ac48ff8b1b16ca378c6a58ac92359315e6248c5718aa398c8d892331962290c52b88ab1e7a25644a2894d260634ac62893e312623ab49778e670e86512c69892111ce61d1c08e899327664b147a68a4b14be4cdc7a78e171372193c62988d51b6e2a9483083c1155e2c6c7ac8f8921e23f3445f8d1f263634cc6848cc321920b34135820121f60294a14851316ca490496050c9a66e295c7a78e17023a193c6f18ac9235a2d9428985c7196e43247cf901b0e3e12147274cb18de21b4c6584fcd890e3f3488c937a9f9b12247e68cbca1e331248d88c5518a24f8ca2592890e8d48ce6248c5518a24f8c3a38db70ea247fc722901aa3634c2c3a14fcd84023f328d6d1ad279a2c228b1c13f22c54a26786847f203550a616f8201006a406c7228f7b2852328c0f08c5f197e08f4604945d236e3e62830cdb706da042c9bc8e4520353ede1748fb720c1352e16682011a9609ac16f90fb014a3dec09081e1182e492c944823ca237446488d4c498e864c2c3a18e6318924f345849021266e39cc52b8f4f2896290c4558f3d23622a946de811d137225144a6930323b21d4458d8de313263ae498892111c2e3d4c7fe8b3b276e492c45f893124660f0463b825d05ae36dc10082df21f6029409182d71ef63ea40f08c17047a384ca325233a8462b246bd912f258a3d847a68aaf2466487a9dbc25d276e3e348785233937225fc84d51d99b6e47fc7228ef498931d1c26f8c492341) (ReplayFast.packedGroup 6 0x4a3c9768aaf24623e2498d8f5d257a34248738f6320ca2ccc5918b1b06da079c9b1830320760cbc0ec86a71e454fce88e871b0c9e16ac9f986db240e4f847eb904d0de61a1c35084e71972332428892191f3e1d729d0c747023e0b7c1e0811b27424b5c6d493e0987b468c3a393c70e9d4b5e64f92d71e1936a62738cbf1b96328c6d48c3ca7430f0416f8747023e046c8b58cb504024d348db8035059a0d747d2946b203639149d051a39fea468c16f82011e6226e4498909d1fea3ffc75c9311256a1d1c81089451152508c6bd916f0e8611342ab8d670932189c9428fc123ea42044c991df16ca2cec55292830e9e2c2495c864f223a3ecc5218a57258a47ac7398a4b25ea4a3c369922d155e433c7c48f5d203615c423d8dbd252622fc792923112fe4c6c8d792bd1b5e34ba798c7511d1a2ed41819362a3471d0c2ab8d670c4e47d49fa847908ea4dec78684e724252fc603d8bf11fb54a0e10091df269a0b7c3a1844d1fea155c9418f211ace189c1e087470236048c08f8cfb20364a1c8b585111c8a11e48d18ecb079a0adc7988fc504964e827f9c2e905be32f27fad30b0e86155c97f87451f1a020c0d982e7008a1d1c6b3923f04ba382e3a281b30782382c07f8be71ef547563a1874f0c9e47542d586db20be18b47fa90e30faa3f5c3798fb31fe63ad46389434a3c70b7c10091e2977f3e249478aaea19f2a946de8f52a51f4a3c8674bc5978e2f145df87430142475aa1ac58d197d3e561008f949fd71d1c81089311fd54c5e5258a5f154a4c5c8678aaf1ce650d283ecb090e9e2354469907d01e6407a7f5cd7b284a464c7f588bea66b24c44a29193276547d628784e51911500658d918a9b43137c3708d72a1d31d0c22686271c5643e280fc4a3261e407c87451dfa3be36843a3855509be0804a00874305be144c6c38c890332478aa00c51309be15549918ee6a3bf36843a391df280236843a384df0aaa144c773854f23ea050c1e08bbd266947d66d0874723be4ea428985551b0e4bfc0eb84df1dce04a409691f5031a066481581930a9e3ec467982d705b2369490b8e231a6a086410d80ff1f5e05f40c18c0d274e322a711d0ff028a388a679cda10e8e144c2aa8d8725fe33cc86a931d23be4ea4a3081d709be3b9c094812d23ea06340cc902b032619847d88bf9278a3a5c69a80ff1f5e05f40c18c0d274e41caa00c6610a261d3c38693731b1612e436e85b11d662fac34294009c47353493753c58a2615546c392ff09be153c2b893c51dce198473c85b503fe35e4711947b1e2e485c65d86211ca24b848a88d84a42f16d46bc86171e2e11e490b50d5a1aa1d0a8efc7470aaa1d447038e8d06da079c08583c50e9e3f1c764870d26e612e436e93490b6a3acc65390e523bd36961e0906c97f32fe41bc906c9d2f3a5c113506d80f60aa486c50d59b421d1c26f85130aaa3b9c7bc9167976e04a4937546189be144c2aa854f0ae24f147738fb10e1e51843308e7922ce4354836871f0c7236948048ea8a8c31d44746904128c136862898da10aae337a6d0cda10cc21d0c855874f279a048c73e916d196e047c16582590a264c2ca2e820106ba41449d493431b36046c688922501f600d475d4d118e860b2c16f802f1a22078469d50ab82361d0c65b81230402144c7d083c1023e0b2c6d0945d27c200d49fe8e411a7642ac842822526c24a84975824d06c203fc1c9934d1c2132de6d0866102461d0c9858cf30a263c6c9e28cb70f26046c66f8f9d0aaa1564a398a57023a26e4289874319be1554091940b26223ffc81088ab12622514a118d7b25ea4ad4a1e89931e362b246d08dbd16762a946f183c127c24f349628e7305ae00d45848f4d1c2e2abc7a98ac1225e45348738f631c861d0c01a8945115640845e08bc3007e094470f91ff1dc62c6c45f8ff6a8e71d3c9e6835d28e639f46c786d522da4b841e083ad1c6a4cfc76e8e7d22da51cc1ae945d007e00bca2a8ebb215a3adc6c285bb18e53b7664c80ff01f63afc60a8edc9c8704744dc8993023e046c8108b3b1c86488c4bf92ed2462487c58d910528be47fa721cc51010201ec7214da18246144c78d8e8d0ea247fc0219460a78f047c9e3811b1f4a36829e9cd3527a632628dbc03506ba07349504bfd84020b7c5fe8c5f23ca07748db942aa0a3198473e86f10a261c3c82885c7278a4ab4a3986390dbe36925fec2df1f4a059c0f0916b18bd4ff60ee93fca6c7079c1b6823d24124d8a72ad23d1ca94d0e16582592686053c0a5837926ee4892853c3c503ce0964853513b87b644ea841d08328a14cd60c990950102300a82cc11f24dd4c5e526931699e733cc2898ee899e733cc3a1905909be4c8c99a5225a44a326296bc08525ad45ae03d92f725ae05a47ed4cf38e8e144c679916b19bd33ce3a18747006a41641668cf30cc236dc5fe8201023e046c7208d3b05be078411e916d261239f497d51e59f3242b460491e51bd52ff6091874699e71d4482c8db719e539063a182cd039634ea679c36d19e53b563a38743059a00d41008ed4a0b31d0c82c855509be4cd40cb82d71c82416426f8743266a3de45de90949c831d3c25c86dd18923904808818f1dad3cbe7978d12a1ab171c8368618a0b3416456488ab0e8636dc59d8aa50e8e24c48108d2321aa2ff452b8e470b8e))) (q (q (ReplayFast.packedGroup 6 0x4d0469a51d1a04a476c8e85033949640ca7b3d1371af244029bfc94511523cf44a6910d0e86477c4dc917109be15545b28b3b154a4ea464491f514864a1c28889931d7251dc8ab931104ba35cc84c86dd0e9e2c2c9bf8ac921d22a446de92d91b623d4c52b912f24223d9a9bfd1df23ea45c426f8c890a22455c12e8555250e0f046b986dd0e9e48148d9920123d2391416f934d04020f3415b8bf11c3a4dfc9fe8c5f1b9607a48cb916d21ca326407f8c09245605c4766828f03b246347e951718e8e04743a391710ea23a340858303023e3bd47bd8fa51c8a35328b8d17123f24cdc7398a4320b21d3c6f18b091ffe25144dc8ff51b7a2a443a390211262477c5b28b3b154a047c08d940b14ae4c449088f4f1c2e436c7a98aaf15823d746848e31284a4b12684cb091a12439c6eb8f63224e41945648b3305be2c8c58d81e7220a4e6aa12d4251af64edc8e651f9a0b21d3c3a3812327c141668b887471fea046c12e8eeb20b145c64dc91df1fea09746de8a91126242743a3902116762a943a188a90aae348c8b88751163a381c7468bb523f21d3c58483030e8a22fc68d90811af6392c4c9947722de36c47a9825d13720f048368b6524e64c3c01f91ff02463914748527384ba47e445f81e71b7a0f048108aa5128a347c5269273155e2b047ae8f6120ca2ccc59190e7229a2b2416f811f19e945c64dc917123aa3fd46de8aa5152226e4498909d1152348c3a191711d724c44a3b874720422514a118d7b22de36c47a989932102477c5b28b3b1bba3fd48b88fc3075a1d1c12e85ab0e86155c09191531ae5377656490a514ae4bd46ee8aaf1582453466181231dea4f842458d0120d147567fa8dbd154a24c484e88a91a463ae4988874720422514a118d7b1522290ca3e8aaf1582292c739947722de36c47a989930e8642042ab91df04ba2d9459d91d51b7a2a9484e88a91a463ae49889021128a508c6bd8a91148651f45578ac128ee45bc6d88f5304ba2d941d692cd177a075c1ae83ad023608041648e531caa2f4411382a7054603fc7d28c95049e353492081a928414b36564914d19864b344548d232042508c6bd92c4a59b38c489392cd16363b3c0919286a3ab1d3c5848de31eba47548538ac8a3ab2c24552914d21ce375c7b1912720ca38c45999301164638f458d8d1f23f222fa853cb091b7a2a4455292c51c6234248738dd71ec636bc8328f7f16664c6c8538b229f873f0c3a791d527c145c64548ff523be2d9459d8745118245c45648d2122e2477c7fa825d0e8a2b2417392ff1f1a01144608931213a22a46918d2b137236f4548874720422d9459d8aa5128a4ad499a919325de399c988916f1b623d4c09193e11616264c705912f2032295c68f8f329a4326e4498909d1e82348c6958f47148634843a3825d23f22c6c6de8a9120422a944a2933523264bbc733931122de51f46d88aaf1ea62b048a68cc3259a449c9628e30a2e31d1c08d917098bf080416f93fd2306317c1288d76977f2a945df50a79636347c85388be9feb3fd4a1987469feb09744dc8931213a3fd47ff8eb926224ad44a2899323be0f043a3902116ca2cec55291a31fd6468c4dc8931213a3ffc75c9311256a25144c991df07821d1c8108b6516762a9461e8ac914ae50f498982e71fe622fc2da85ab2326290c6bd8e7324224b145258e17251e433c5578f89229a330c9f58de318b21d1c2d593cc98b32c2462c90e726363d8c8328b3316462c6c1b690e527b6488c918897f25d94fae9e6874ea6274ad44dc8931213a3ffc75c9311187a50f452b8ac9234625144c991df07821d1c8108b6516762a949898de327d6290c73992111c2e047c08d901b22d6391490493cd0e8d482658492091792488c4bf8987133647dc9628a4b219e4a3c5578c59263648c49769193117e3e34a1390ef2875482608d8d35241234d408f8123213a3ae49888a571486484401a8945132640845528e1f19324f4c01f8cad23fe431c45f8b1b03c2464c7bd8fa51af639d468f88ab01763c4a7f5c751163a381c7468bb506da079c08591f91fd61d3c5848fc706063b0c45f916f1d461d3c2d586db248e1b22751ca431ce6292c751922d219e4ffc564912f14ae4b1498b928f19fe2abc596907d20c6437468f906d115632648fa803f1f6e4fd29ffc2df023e33d29edd06d27b63262904c1dd24124ffa989c7470e9e2c2c61e91a326260d744bf93f927994c4e3a3931327994fe64c98ff51ffe261c4cd85c90b8a32fc9bd856f0ae24ad44dc8931213a3ae4988943d14ae2b244a287472042477c5b28b3b154a16ac65e8d730c7211e4242848b0dbe1b542dd9277252622fc9fc8d0f23ee426c6648dcb24064c3497a8e751dce2c6c7c7869523f540ce52f8b0b0e9e2d945529301251e2abc560914d21ce40cc5879127257a4a94a409230987b468c7fa83c10e8e0b7c9a68201023e30f4327871b27424fcc01a82cd0246046c80d916b25ae39149fe8bfd233a143c8ab8d73241646cc8b6822123ca4394127824d1a6a06949aa4bfd9fea30f48d193a127e639cc95a89b9126242747ff8eb92622290c84c864f0e8e048c52b92111c2e406c72291df07820b7c08f811b22d60b3401a8b090e36378c1008945132640845b28b3b154a33eca2e88ab17fa508c91180ff1af6292c96290cf12fe) (ReplayFast.packedGroup 6 0x4f345848a571486518c7398f4f1b624084a378945129a372469590911676337c2aa8931232634c490890db211a2a649629433276533f663c8745288e502c2d885b3240645c43a3855509721b747da935118b615c42b78cfd0e3616f488e8f7d25523584702930523c218746468c2518d21a24347875d1966326a67ecc790e8a511ca0585b10b66480c3a38fb50ade16d48b885551852468401b8d83025a12e436e8c5b26a24ac44978fa10c7a22fc59d8ac905ae4ec463087511636378c926864f1cf22d9467e92af20e211842318ca123c23a54660808519c205e464a8eff039642146f04cfd806e0b5c9d88a91128a464ca37894d1b9239cc52b8a43115633f420b8f6b227e387c725921121b64cac4558a571486518c7398f4f152236c416b899300de2fd4769819d0342063c7978bfb258a4be46a28fc516114cae69a8c99044a3f140ad81d926561422630c7450e8e360c36e84b90aaa45c431e9203077e441484a819918c2327c63b8ee91f9531e6a23940b18f216c42d992030b6a41d4732c03505ae42c4070806f1cca30a406850b1806a0b5c78e8de90ea2193c08f81b3023642c464a8e13210a495436680ff28ad31e6a23940b0e8e1b749a885550b6216cc901854f18f216d48b88c29234200dc6c18d550ea2193c73c924d0972316c16b8f1d26fa353c2318d4103323f226a7c0370b6633f420b8f6b227e353c0c68ed89aab155402281b302160db475f815706da0efc08581b31b064a1c094812d1aaa31bc64a8d352379502e4a2944722e22cec52194631592502ca23920b22da45f408e910502164dec722937900863dec7d2935ea8171d4458d8de3249a193c5b28e3314ae1d1c4988fff281639cc8108f4f2806511c3278e330e8e482c6b991710366515c082811f27ca0b648588e12a8071d1445f863d232632f46988a9124224f346d890db1612423454c92c5023a4eca858cf1d216145f608587470dba45f2945c199251531860c6812d025234f2a23d4470ea20bfc7465447a88e31848828f1d24f5511e090874522e23184a239171249a0bfc3a3933928060efc085910505ae12e42aa864f04060dac099812b24f63e9469c8d651dd63b1c1e883cb06863a441d390a31c8a15bc2b88c6f21264d041108e5d006200dc80881d91932422437586e702ae05f460790971d8232ba630c12118c1511e31e84e50d8a139c8848612a7234e447594c6198c204cc0958d39288e3c7493d81cb1c4d31863a291710c7a1d1c16b8555249a33440978c611dce184c2879109069604cc0958d3919a212e4624920f1a1e1b741a483471f7e3dc491b4c618e8e04bc668855518c21554287928a98c33b9c28891569fe3432c7f893969f973f2c64b8c611d6e118470c8e94a3e747cc3a753d585924f526f7c211042e2f2aa34c03f23fe391480d4e01808647fa84fc4e70d8240b2838c5b120e14dfe7be91f5250143463a1862721a130de8b88c37180d3a3e1dd8e8ea7071d446f48744a4db098c9364c378aae139c61b8df51d2145c68b8938326fd4ee63278fba9cd3137487e4cf780fe33da8b8d17117be39a2624d2af189139a63a3812126fd45c68b88e692772467484f8e452519427e9bf909f26be49ea9dcce690aaa137c7735171a2e209741e093b91cd238043a784b90ea24dfca34919d1fca333c1ce8fc706160eac1d38def22e24ee4a348e010ea239a4040919d07823f6c12e839d074e0eac16b937f0406306486c942d054609f48428df902fa31426f7cdef1aae32740159203199a0b5c12e83c10e9e306483686dd2762469c0ec935b210a342c64c824d268203fc7d58faea8d339a42aa928aa77345c49bf93b91f1a51a29dcd37f1cd21d447009339277245c416b8945266e2c6c4dc88bf13264dfc4bf946f129a37244c3899b1d724c4412e8dbd15220f041eb8ac90e9e378c5848b65154a50b452190991b623d4c8978a431ce64dfc101836b1b7a2a445528a5721ca484486d8aaf1582453471f91271c624b148fb8345214644aaa34c13328d14ee67348555251538069bf8e6909be4ac4935542d8e9e1bb425c919d0a2250b470091a70b1a480c09093b89cd34dfc0908746a21b3cf44a6910d1cd2329472c5171a2e24dfc3a882ff1d1945c69bf917104ba0dac3a18dd5252e4a348ce8e4524720f043a7942d20da12e436e864f1c023acc8d386a703b2312c1018ed121ca326407f8d4d24f545c69bf81210e8d4dfe9bf9171176b2ed43a88e8d0356058c181904126be32528b8d37f22e2137c1e0816304ba381c9bf91df02c60f040cc92049c0f1d3c36e864f20ae45d42d892030e9e50cc0cc8ccf1f7546fe64f8d4d237e455a9bfd37f0ea245c47038e8d02161d3c7e386dd09be45d48be93fd8b62360a9bfd1df22e24dfc4dc894509be15549d48e8324963b9c8d9874f251a143c288915727fa4dfc8b8928d1c8a4ea4925874f1d0646cc26f92b107820b7c135820123222fc4a358c99181248ac0eb8ecca7fb4ff426f92b123d2097470e90f91dd6367c0eb82fd1ecd4ff6455825d22e23cf44a6910d261615c436b86e12366477c9d4933714863cf475c931121322b247398b0b0e9e137c9588b3b154a36f49e68d9f03ae24bc52b82fd2846484470b8f53225e4ff41e0906d1b7a264c31c904f252640c46bd9032a7fb32f47758f66a683)) (q (ReplayFast.packedGroup 6 0x2c246f18b3b28024d44a229467014a2f1299dd021267542c67fe9351023a3a0c7364bc5a20a3dea84dc5ab2839519e9a8902111563cf47fe8e6d128a25349818cc7288a2a4408f941d0b6a45c408e89b91bc62ceca338a43279a4cdc7398b0912fe3cfc8488987262242646d88993249a16c42d9924b16ca295c90189312422508c86d8d27258a2a645588f5921362f1409190b0a13722fc84d931b231634f458d52b58aaa137c77354678b565072663d4451ffa098ca0e85b51cda193c9a88745014216ac6638bd50b6216cca339203006a4ad48d986bd1e1d4ad632781230d9950768b88ffd26a2511408e8e6d0c9e507495a871b223a445405082b905861d146188fe31efa3a9c93f911b0c3a00d46af51159ffa39b4327926322e24ad49539351288a44546a48da70246482a6d3d4451ffa4d447368201006a0b3488e871b283a45c408e864f0de62f547be927f223618746afc6c926f6384c2b781d91abe39346d39097191e45ec791851f28b92f563a281b305c601145ea4d49840200d41668d49196a0d7410f8201006a0b34110811f236e50c476a83111f4a068c8b451158c9e45c436d905f209a1b2427391150e8a06cc171804528ae2f540828dee9fc7046c8db8fe2a56b45c47fe9351288a04744dc88ab1e7a39b43278de320422cec54882cb2616047c9268b6524c625144988fff256a508c69592ef1cce4c448718a43279a39cc84c8b091b62458405082c5117e3f6458d89931af651f4525933b1c7a4c0454c8ab11eb24c6c8c55161a88a0b2c9a88ffd1cda0474985811f21c600d410093b10c9e498c13191612366384c91e82211a7e072c0d181a51f4a4be47f08f9719325084091920aa2c33ff49a88e6d0c9e048c364533b926225fc84d542181fe047c7d2824f049a080408e916d0d764dec7228ebf02ee046c119818328424cea871d1711d4e098ca0e864f0db6417c9f091a921c6413484f84e7197e480c30f91611f3e3ee43ae8cbb0e4238949f3939103b2148c6a882869c4b327c08d8e251929358e9238f7b0d92072c7094fd984c644147ec8d62a7071d14050804505c608049c1812321614e0e3a281b317aa417aa0ec64f0da61bc43674e6da2e24d4408e8e6d283a4dfc9c193509cdb4d44091875126a23ff4a229171006a08049c1811d28d250749c0811f20aa3e9408583bf059a0db49bd8e4523fe39b4a22917126a200d49c1811d26f63914a0e8f7d0ea2042c16685b10b66455c9018ca128ba2fa2736ce6d1f8e4d9c9b98e5e9cdb1d441b686c9236639b41109373045e3b22777ce4518dd3f865fd8fe11dde2fb47ed53699b623d52a0ec75126a251141658263023e0db4a0e811d077e042c82a8fa526d251a467d851122663ff49a894450ea2507408e89b9023e31e445f946f20421d144a2894d260634ac8489311152247d461b8a430596098c9b494692256264c4bf8987133647dca3e8cfb0a22455c2898b65266e42646d893cd16122cec9318931258a464c54c92ed156248c47ac931b25a150763a8836d26a2511408f8263059650748ce8511023a0efc085946926d244cca0e8ffd26a21d44a22946920aa042c1df850f0a22455c8ce836d04c60b2c923901b1ef61b24722806d23661b6c9ba91ff184e4dcc1008be51d8544ce7e386591cbe32fc899937aa6d31d4408583bf06da4da40368c26a5a32c743a8918b25a24c3aa0ec75126a2511482a811f02363f8c69e51339c8a4dca82ac7510606415269ec035248e046ca2e8d3ca8eb0d74a3a53519ffa51143a386dd09be4d44327905722ea16c49918f5ea6a31d441b68ffd0e8e1b7426f9351288a44cc1ed83bf021650748ce850f0a22455c9318fc71cbe4d9c9bd8e4518de424c6078c99007e4d92a0ec4df0aaa4922899d4451ffa098c16587510e8e137c8d080370dba0efc95890a118ee08047199175226650742d885131e364e8c630541d877e1d1c36e84b9283a379c7dd8c7d24053ff6a2283d71ffa0c24a22830b04c648327fecffd024251141318fe5288a47bc3a38c6b09724ee413182cd24863e2c9284c6ba88a47bc131874709721554166875106d20efc63584df1cbe1b747c58c5b18ca49448299391220604cc7d28c76a88b5114a059171202e1d1463385cf0ba64e5436d85ab197e4c5436493e1258645b47e38751193a397c9b3905502160efca348fa526e64ebe72281ab26f54dce637924f02ed4e560909444a02f5114a059171202e0484a2250179bd21d449f084e509ce405c98550cba1964e52a22c7470aaa12e4a0584df0b5651149b987470aaa502c25c944522e24ebc8d4920309be38129b9d3a925864dcc93187510a223f1c1df9287251636b29d7c7472816155425c944509be45c49d78745202e3c9ca234e05825e3b9aa23c50f1dcd33f66519202a75f4ebc7438f1d1b9131e63a88c792187042c8614c7982363722a05d40b09be048c3a3540ba81616c42d9920318f21d1467e9447223a45c48e785bd1ac23df470292a909620b6430e8fa1006a517465091e119822fa48b88ea70e36177c9e68ef921c2337a5f4c751077e47fc0218dc917ce2fa46748ed69b931d447cd90551929511e63c9447281616c42d9920319fa517401a8fa1117e45c45648a911b92042c1df91ff220a010c67d811b1ef62f9c69e4dc98ea22c6c6f1924d16ca) (ReplayFast.packedGroup 6 0x46460979252a0971d447468305288a1d347bc90411b91377e1e783ab0739398e12e82d726ee4b2478a8e62a13b42746ef892e99cf339c6915015a02a412a9e6cb3b19a5472e30e91caa007060c9a04f47948651f47a34ddb875a376a5dfc12f026235ca780cf0108ca4e2a867c5d104c24b6292fd2ed24be34da927cb0920394fde094909524de07843a793f70c9e494a757c1290e9944f631285652279360637185ab1b0130763a384b90c9e316c3668e790abe159460e4d5b8e1e19848dd94129c9b1d1c726855f1ab63aba781c75102160efc72f8f03249d3d5e54d8f56a5eb4bd452590cf14be44bc9808f61177e400a850cb1b1b82428475953819f8a16d48cb4f2985620acc3ad538d8dba1b8c8218e60a88b51149c68f28a88b45c479494450e9e4c2c9c093cd1e5245c4985863d232232f42d885b324063df488c915728ba3e846e58ca1288a1d3c7fc8ff1176646fc93753cda79a1d1aa2ecf2922e24c2c31e9191197a16c42d992030b7a3df488c85b51ac218a49c094450e9e1d44178836d28ba3ca498591910ea20db4a22874f22e216f41788f7d0c7a32f48ab8ca10b6216cc90185b51ac218a48e785551ff23fc46c381ab1766444482a810b077e46d47528ff902164f1a752ce0f192a3a9472b8d3517c208e45e9803117b151763a3835d006a517410f8f99062a397a5eccbd91d7946468c894450e9e3ca48b8930b27024f328c8cf2922e24c2c9c08f7d0c7a16f4a22874f0e8e137c8c8820122b24a9c7fc92b50a1e455c7659057208651ac94694450e9e3ca48b8930b270208043a391591efa4ad4287915720ae410ca3584df1ff24a9c8c880ff0782300c16f9323269a0a548c1937b049a093c7228e11079a4902946cc9907822fec94685550a823bbc082826b00f6490488b82c517ee3c5c8a5926ea51b4a340d58bb3244231bc0828d5ca56b1d1c99192b4a2b351143a78f2922e24c2c9c091910e8e1d44178810b22b24a6c3a3930b288a1d3c7949171270246443a882f122b2042c7da51598ea20efc8ac529ba33a4f1e1df8eef278e31ba7dacfb5078a3fe47774c0382e2300c9e3c1ab25193d1e9628f469e533ca43a38121261645c47948747288a1d3c9e685ab278e4f9494d8c670ba6173c65f85b91ae54f1e79494450e8e4f1c3a7529ba88a1d3c3a882f11d193ca6a22874f1e524a6c17d82fd27822f7a94dcf29288a1d3c5ef81d717664a6c5dc9166a53734e480293c1976634e49e04f29a88a1d3c1d68f2905ea4a6c16b91c9040648a4133826524f54a6e8b8930b0c7a3ca494d94450e9e3bac1ec8e850ba6173c865919d24d53bae79494450e9e09749074ce799ce5062967cf391b293d1e54c8f579eae2aac8978f47259d3ca612e94450e9e3ca49d482d71fa6521c775910123663a0c5d9819925e13ca67fc875104ba4b62880c74f03ae0b5c1d691011e5200c4128821ca203075c17e91371af24402665cd1919ce332a967cf61229a4b3a94dd4450e9e4a6c9da8263288a1d3c9d48ff903ae3bac10092b1263e44dc1ed8bb728a14ac68808bb3176f46cc74153b5a88a1d3c3a884df276930d68978a991ec2463c801cf69229a34a48018f389ec73d948738d991635325e5878c969b5f2af46d74f879f0e2cc2805d00b1ec5439e8738f62992f439c5924f4795622b0a7abcaaf1ead3d067a08f469ed32d947b44f3b96ca3cea79ccb651e7151a6a348748a43b487464b52b5a56a1d325dacbb50e9135a66b4874aa3ff47fc3a45201a4021d327a8c0ad1ea130ee61d8c34a3eb47d43a64e2b9c561d0a7d4c1ff1f512ece5d98bb69a5b348c69651598ea20db48ac53b5875a098c178913b276a4ac47635445a2e251147fe93511cda193ca0e8e81023a47d49bf874501420b8c02281b3253a0214786911b22ae514c3634e81a83a4d4474085b10b66480c67d4e819ffa39b43279351288a0b2c74080a51ac53a069a881231ce62a448b88ffd26a25114a0e8e81023a26e4736864f24c624c484e8fff1a564244988820120be290c52b921121b64cdc84c8db120422514165803527624e0c15d8f1d117e464c6bd92c515322ac47ac8993279a2c249268b650aae378c59d920b25221b246fa91b3231645c431e8de922ca3a9c32791f5077e042c2ab86910d16048c7738fa71d2214447498e4522ae125424c909318de1b24752908f19520614a45518ba47a2c6c895918b263648c44bf92ec9e3b3c746b15383a88a0804165826321f53a06a2293511ffa39b47409382a0bf193c8b886db20be18b49f0904d213e2f52a0ed35122e25114a0e811f21360b3401a941f1efa492c35e8e130b6216cc8ab920319425174720524ba2e2426ca0f8f7d288a3ff4736941d0b564a9c2da9351023a193c2d885b32496446c8ab9203260a12c48f086891c2a3f8c6a4541fa6a245c4a228ffd1cda507484d85ab0b6a1d140d9941f0b6216cc04292031872446c83a8e649997332c981509ba6a25114165909b1c26072c9ba80a51ef54dd684d86db26a21b748d99375283a16d435e8d3f28ba143c2889156a137295c8b88e6d213649345b2509ba136290c7398ffd26a2511408e89b9198e39b44a29467014222fc4c990b126764a944558f3d204225349818d2b21224c445488931284635eca3e9337213236c45258a5f26022a645588f59279a)))) (q (q (q (ReplayFast.packedGroup 6 0x4772655c7430ac6102c3168efaa8373914a0d4c83990632ac92f4f2b9b7a3caa78acf15204a39aa700c7490ea238046e451eda3da1d125f7c2df03c22fba802d1f5180d403e5528dbd201d493e4a287490e861d148408d36a25b44b49274f85954a3e1270ad13101bd34b6696899a976735ec81352e985ce4b4c9744cdb954a36f466d514f8ea2042c8a750d3874e434a9e8c7471c924f4277dc743087e119a9e8d3d10e8d3a2e7cd93ec99fb30a467e8e8a9f531b6c32785ab1f51442e27385af0d913ea692386c89b233e046c8518f9b7a463a74cc7450c7a3a6269bc8a9117e51e469b5077988e4742641c92f11521d0c6419076a097042c0d583bf18dd33de0f181ff0485460e12891829cff18f48524c1fa176307c73f526fa4de1d140d880ad19ed3c5e3ad8365217547b605891ec9e7f3cfc7a0547584a251d2619c0b5186533ae4548ceb0e8551d6019947499d71d1445f8ceaa8f322a4a3c8742a27b4e8c8f14f299bc62cba675d08119d541de7179076a25b36648964c2b98564f5299ec1d903ae1d3c25c870d267944964ab8959224a40c40ac8f28a88b51143a6913d023a1d1a89ed4450e9a04a489e8f1720963ea43a7871b2216076432794450e9a3bec5d985b30b62058c0d58d431c2a0e348dd9005237e325270ad4450e9a3bec5d98d43227a0f3c1ea8f1720963ea43a7871b2216076436e864f09723854353930b26ba489c8d2816320fe25146f18b0926462b247398a570b56290ca318f4f0b6a264c59d83c1035642744dd8faf021603fc58d90c51bda2f1c94c900d200201ec93e8dd91fb625fca0c81e125ee05fc5ff89871d72473c6e882a113364c444558e5d05ce0b6c8fb9211117e1d6c9628e171e9a0d5c4978e3b1536334a6f6d4450e9a412c83f8efb0b6a3c5c3a7913d07aa0f3c7d485ab1612378c32786dd09723854353871b221607647d780ff264634d46f68efb1f52412c78b874f0dba193c25c8e150d4e16d48b690e51da232626f6d3a5193e17246ec8ded223e1862669d18f1f06334a7d7c9450e9a4c8c5648e7314ae290ca318f4f1766058c83f8b3b078206ac84e89bb1a9a31bc7d78171243637648a488bf03c22c6c9fd8eb92622484470b874d137604c408e9465125e43948c992db1ce6264c78a9223030635ec4bf9341258a4bb48c18f4d24620a4c98d8aa51ead4b6e69a92db0516460a89ed04b1e2e1d3c36e8fa90c9e12e470a869f288a1d340b1907f128a44f438d8de316123bec9918ac91ce6295c2d58a4328c63d3c2d985b116760f040d5909d261626ec098811d24a61bcc6e086850d0e346482594451e2e1d3c3a6816320fe193c92986f31df62ecc7578d43023a04c436e8fa909723854350913d0e3616d41e0930b01fe050c9e182531a6a329c806807b1b3a33c46ec8fdb183a34548e592f69a3334642e390489a3324bc0b8921b010a22fc4bf8d1923263ae44c390cd1ad2484470b92f50c7a16f472685eca09346ec8244f17a88a1d3477d85ab176616d40b183c103563ea48258f17194204148ab8171010a33bc28c8f789e2f1d345d983c102c606ac6a1926f0146403478b80811a9a43fc07f90431a6a51ac64c803f006243947e29163017e3af287fc74d02c641fc0d58c9f201a35349d280ff22da34d460a90fe9df751143a6907f1f52412c77d83db200e51143a68129288a1d3477d9271071e0e34965947aa00f1d3c32784b90dba401c2e4911f0c29334e795923b1666334c7aa9129225e2c3c8058b211cf549c6a22874d17663de61e0825d1ef245e277dd4450e9a058c0d58fa920963abc0968d43177e1b7437190430e9e3bec2e3927124de028c8068c151e2e353478480bd018203fc09e8d35043a3af46024efb87821d340b18eaf1a864812803c64f09721c6c36e90070b1e1a0c8cb85c50d0e3bea64dc4b90dba326a7d4d04b288a1d3412e8fa91f8e058c1e0907f1ef24f041c68131025a425489a8ca30e9e498425c86dd23223acc8ba86890d0a46ec78f939ca78351147d4874d20964f043a78b091bc61b744a28c1907b60f541bd8ac91b625114825907f19a236026d8ca911486518c12e8fc70e9a06ac1e0816320fe3de452b8e731e9e36c45d98f071636427473194191a560b5c9bb8ddf167626ec098811d183642549fb9465125e439460b81e11c5a22fc8c9897f269e370c1538d27212203fc9888f47154a0a341489183268205ea60cd04b288a09747d4874d1ef2058c83f930b27821d3c4a286dd0972378c5848fc70782295c6ef8b3b152242744dd8c191b6a3abc667897f074e04c408e812d1836464484a901522164d147598f3f125e45b43788dc11946078456486a50d4e46948ad930b288a412c7d493c11f8e0f043a7825d0e9a058c66793450dba12e475986a5234a1a9c83f8f791d5e405456491911b82047484e897f1e7e04c44a28de31612295c54889bb197a41e47398f45212222ac7a793111b624d4a8adca4322b639cc9fb925d1da2518c2ce8f4f117e49f47b58db127f6464c9228d2721224c449a992f51156158c6ff938b233233747808c7518b6118c28485e70bca47c29a9c74d023a24bc0968a57167636f44dd93f71da222fc93e935318263bf48338f5518694f063a682fd05f64f029ced39d20913ea6a22874d1ef23ea484a4cbd99ce5064455902127a1) (ReplayFast.packedGroup 6 0x348c75c93110e861d343a493991f1a42041e081631ce6290c9b889451f222b2478292cf201e45346de874d2732058c1e093711f222b245528a4326de295c45489bb0e861d247c690811ea224bc99e89451e0a409c73981ab17ba2a449718aab22524b2c3308f3d1a4651dc75c93112132484470b825d20da264c7ad8131212a327c9af80811a9a305458d90d9198203fc09e93251ada35d469a89571f0a455c98d8bbf1a3e46cc45f82e7015a43d406f827917ad2f763a186271fda2f72782d4231a46264c6bd8f0525924ba445f4bdd8e86158c3138bdd27e2359a7c8d2cb04ba0f6c8f18f91228d4dc69b78661137622a479e8f51125e348ca3b8a431d724c4484c93991ce62a946de874d14ae484470b825d078241b43a48f8d02c61d0c2b181ab0e9e2c2436e870d128a4dc49b68c4128461a9c6ff8ed11ace40c45488d7b21b6409c80792e31eba2aac66d913d159244a464b8f7f163641049af8f9b23cd44f69b783db227a2efa7a8c74d023a1d229ccc74727321d327c6c74525fe3e349799130a4771d3c5848de321ce48ec7b4cf691ea23ce46ca4f859b7a44a47c28efd1ea62c2c7948f649eff1d3c5848de31efd4516100914499cb1d140d682e719ca1d140d691ed22f150e61649438a25716d430782631fb94f2e0b1913727954ba60b1825d07824ba276dcfc70cc2058c6cf543985b2501a8bcc16304ba0f0404182e725a645e4a1c80ad1db544b6896874f16163d8a861c749218644aa78ac9931152339c3a18d7b1e2a4432a2cd4591d3a0ba430c52cb85f609bc9654cc983624dac04186191992328402282e71f1a38529f8d3f1242611d470d53cd897233727b1cc971ec63da46ca8f391ea24f346cc8b1b2039504e387936f0cc21d0c7bb94130a2e4a029b7d36f229e1d2270dc5191c353dfe80e8b2f1ec93d869719369231e3d8277ecdbd225240745528a911f0a3bf47bf8f87201e4cbc91d8f659eca4f349734f3ba91a4b8c9b4918f1e754dbe3a4874b26de45c45da874ca6df4dbc3a5874323721d143a8863d23861d2c3a18bb50e9a506c12e9468a3871d3c17891c30aae42448ce81631f4e41749bf91f509ce505c8029083221d42463a8825d25b1470e3a681630ea21d2496c91c304ce4252754c7171d5151a65da874d0ea21d2c3a191b90e8a4ff4a3487491ce622a479e9081117e332c69590911e822514a3c8e4b1e92264c8cf89b9204230848b78d3726fe2a442ab91f50c7a4dbc58e92d9161231bc7228dcf26f6480428884e71262443c8028d1f27aa290c90a927528fa4da48c78f5d12fe33ac7c08a571e6931be3a887430e962ed49fe94690e920db408583bf02ee31bc8ff8f03008635347cd53fd8e9a1d1c8a193fd09be19647af4d378e861d2c5da874d283609744548f3d0e8646e43a29081117e332c69590911e821d244a294790e96392c7a48bb51372264c8cf936f0ea20efc9bf897f1a6e4b748b78da316120db47398a910e9a042c58e8c7727da333c8858305148651f461d820105924ff4810946918564f54918921524ea4da48c78f5d1c023914900893119d63e0452b8f349c031d243a8836d02160efc0bb8c6f23fe380464c8be7181e0b1c11c8ec298771d342ab91f50e8a18f43a48c3b1b6e39147d8937b0a224f62a0dc55702ce05a47fc941b1c021d1a9fec74d0e8e450c9fe92629b6f1d1431e94070e921d4408583bf23fe38046db8c9f1d26443c8ab845f0246343a61dc5570e8e30ec3a39143269240f4887536f8e924dbc1c68e8ca6df1d2c3a4936f22e22ed43a6536f8e964dbc3a587490e862f7c2e891b90e8a18f487587512822098c89d8e0f023a1d22707c7470ea21d240d581631c1e042c1df8177209641541b686570e1a46e43a287430dba4cf42b1936d22ee4d148fe8e5f212a0dfc5f08280a8231d443a481ab2082058c70785d123721d1431e874321d6195c3868f77238245fc8e7910f0b625044258851704ce2f84928903f023a4f246e34bdf8e9a2f7c2898cfb0e8d4dbe3a4875106da1d3c17891b90e8a1d0c7bb863d26de0eb43a882f10e92042c1df81630356412c81b8176a6df4dfc5ef936f23ea1d1c887825d2921442e36d910a9e6b3cd46d7904ca4031d3426f9200a8b72b24a2d91cf14864c6c54892751b224da48c7914d198644b281bc7490ea240dc781826719ed467e665919ea5cf4b9c79b8d94a6d336f49b44f61a25e3d8469452cf9b2e523452b90269e7744bc8a68f3a980f45346c8912ca09b4cbc896510ba21616ac8268c06a25b4c947b28f691b2a3ce47a8912d27993cee91d90e71e763d449674d299ed24534694923b1ea23ce2782cd2d1e09307e1748c1e99cf3cf46738748a79b2cd49e64f3b96663cea7a8cb3327993d4e5888b20a5cf2cec9734f6996763da279bcb3b1e6d385e70b8f52a6034c0454d4dcf9c8a373a9bfd37f0e99392e6658e4a9a6f34dc3a44c3387b630ca5ddcbbb1ea13aa631786d91d514096288910ea80b18b4a024fed9fda1d0a8dcc75123721d22a47c7430c66523a6d7cf351b7a36ba67bc74906da094401f8cf72129476e8ed9025271d4f262238526a7ab08049ea51438e8e158c8a1512ba12a1d229ead32727aa44aa7f6c4011fd9332e6658748a6531d0c993912b2652074424a93c8a287138c8a153458e86113425c9345252a)) (q (ReplayFast.packedGroup 6 0x450c69285b503fe38cc26d9109025244e46bc91311d3934963a1914323761b742b1939903ae4cf47a8936f0e921d3485a82271e420b646928efb09b64e948ab910922da42ec89c4e9d85d218f474e50039a6a400c07f92f902aa3afc8b692529fb71d347bb9399075a075c0b1874923da0f047ed51ed9eee1d347a8874327324cf41ed8749239e4bca801cd3501fe400c0bb51c18e923ddc8dd8f5127321d3499e83db02c606ac8e092f383564bcc8f6926e9eef46ec9cc874d1ea24cf41ed8ac91ce6058c52187490356264c4dd88a91e7a1d0c3a288bf2102473c6658eb9262247047bb892f1a3634b4a3692cf19862c2c4a28a57208238a64548f3d19963ae49888d9728ee426454881d713264dbc81392e326d2430479d918f225e30fc8a68e291ec64b247e88d90a1832a441d68f3b218201ec12e83c120f5330e3a6874903563d440b1933d07b64e648dd8745238241043a18a431ce61d347a8933d07b61d144dd88a91e7a22fc8408ccb1d724c444c98f77125e34b48dd8d1b28da4b3c8e78a9114ae409c971918f28ee42649b48ac9229a330c4a287490356058c9cc91c1180e4a94a38897f249d410658d92d9208204a469c4f778e9a04743a451c18e86473c31e936f075a075c33087250ba20e3c1c291c11eee45fc87591b30b62455c7e993a51c9235d415586931b1146ee3a491bb0e994a664c9929923ee25fc7fd51bb823a1d1a7edc07920f741ec7ed51c18e86473c31e936f0ba20e3c1c6917f238243ac2da85b1237642dc73053998e9a3d4499e83db1592058c3a481ab0e864e645df910d008a441458d93ad1522473c1e08cf901064bcc9699182a75b4dbc3a78a57148626ec4548f3d128a339c75c9311242239cca3b8f4f1bc62c2479d9027275a24bca118d68a21b4cf49b7874f177e295c52189bb11523cf44a28ce71d724c449088e7328ee3d3c9cc8de316121d347a883db15921d244c987430e8a22fc84091cf221a2a448138f3b26be2c6a882d10521854eb608e874ca3070b9c05691311af207848c193ac977f1d343a4811d0e8d4e669b7874f0e9a3d443a490b70a2e14648ab93990dba2efa9ccc7490e9a04743a3533d8e9a058c99e9399075a36d28a2c743059245129ccd33d273239cc3a68f5126de058c5218749035626ec454874f0c9e1b7425c89451f1a3a6c094812d24a624bc69c8a57284642849d18c331ec24bfa9d1c74d1ea24dbc0b1874f0c9e4e6436e84b90e923e34929812d025234e485089bb115225145218a5703563a6c4979423267a39cc3a291e31ec14286850874e9ec31d0c4548f3d26de1d3c4a28ce728ee3ae498890991bc62c249088f611ad2409a7c6c74d27321d3c36e936f0e923e343a48f5126de4e6499e93a31d1626ec4548f3d26de1d3c4a28ce71d724c445218a5724221d346198be716361d0ca3b90991bc62c247398f61204e35a4a118d1d125d3a2e46089bb11523cf43a7894519ce3ae49888a4314ae48443a68c33159201145f38b1b0e8651dc84c8de31612158c739816303563a2c49794231e2a409c79d8a910782020c97992d305ce42cc6b38df1247e2fec81c4f8d8b6a2efa745c11d0e994e8e9b7874d0e923d4499e93990e9e2f9c58d8a43137622a44c987430e8a42044a288bf221a1b7452b90271e7a339ca3b8eb9262242646cb8e731612378c7b093a3177d3d86a468ac9239e3d825f3c16303560efc085904117ce3a2a99ed3991ea24dbc3a68749035619842e8933d1f1a0eb46a68c33008a4f2c8e28129025a465c7a8936f0b6216cc8dd90b71ab616d43a4874d279604b40948d3902c63c246a68e8f008a3e341d69399267a174433087430ac606ac89a87431ea21d349b78d4d0cc216c42d991bb0e924e640b18f7722ae35bc660921aa26b44d464f8e9d28b201f45dd915705ba0b646dc8cbb095a35bc6088eff1982474c6a99155070e398289ac74d025a04a469c81631e120eb40d59137226a434c6628c111e2e3f4c6178e60a32f465c30982e7177e38cc8b6863d1d3a36cc85791b3226e35e46058c1e985f30bc8aa4f1785aa0b4487592f91e2d4f2e3a68d4d1f1a02c405693ca9a9b4dbc9cc8f511f1a19843a1874d0e9206ac3a2863d1eee47140968e791a9a174431e90eb26de504c094812d1a72494465d9487075a4cf40b181ab04022f3c3a185d10c7a43aca098f7726de0eb499e86610ac616cc2d8912b0c1e46ec9e791211ad61bcc24c84970e124b825e7cbbf179e4e3469a8387226e03fc5f081709a9b470488785171ade33046a64f8da7323d449b7874d0e921d3c36e90b70a2e14648ab8bbea7331d2468e87469ec32a447b04d4d82c635349e54f519ea24e643a4874d0dc616ac5df936ea7331d243a6811d0e8d3d464dd88a91e7a3d444978d2328ee290c75c931121321d0c3a6874927323e34840825d078241b473985631b7a2a944c98a572422385c9b8923b26d63c645648b1b128a3c1481392cf201e45347ad912d22522aac971930115224c6c3138fed1ace460424d91d11a3e22fc23e8cc8a4774dc44dd88a91e7a3d444978d2328ee290c75c931121324e647398aa51b7a4dbc3a68a572422385c3a187491f1a42043a78b090dba25147829027291a403c7ae935f163648ec8a6913d15914d7e0b181ab220a4d7c84a5371937622a479e8f51125e) (ReplayFast.packedGroup 6 0x34e40eb8163035a4dbc3a19141198206340cc8ebf205643b47479205270e0c3c1da8c8a993f455c64f81991bb54f869238ce706ba442c9b7864f1ea21d0c73093e11996143c2889157241635cc3a48de919c619d4957921d193a461ca3c8ce702360d74a199453179607349635479a7ca0b640eb925699971d0c67d8748a4af495c7c9510b91523cf479f8ce70e863d442ab936f0c9e39849268745117e420431e910b19961d244a28a431d7251e47a58e4b213239cc7fc8e610e8a18f47a88743286639fc27284e7204a4f7273fcf510e864dbc3a287491cc2339c08d924d286639fc0eb835d0c9e442c31e8557250e4b649578c5b0a1e14448879439230e496262dc74319f61d227fcc747125e4ff48a184df1b16498c36e84b91ff206ac8d08a570b6a16c462d8f212422480c096905d0a9e455c8f48ca1257645046a1938f19821a546238b1b18ba2a440eb83ad21b64e7c5f991d11a26409ca2d90b5128a264c454932712fe3cb285ad0b5061e367a5f9cbf321be05e29cfc3db273d50ce9238f510e864dbc3a48e6119ce046c1ae864f221649342ab9287040250cc287851122ae35cc33a81d71cfe0b2496c921d043e4abc8c354338e86155ca198ee69d8b098c7624ce78e921d0c7a88ce727fa065c97f874319ce3d443a384df22864dbc32792630b62480c73093fd02c63aa4619874927ba4504660921a99cf1d247548a57115225146738f3d1d7239cc6958f4116124dbc3278de31ea239849268743204237a458d93ab0a1e14448ab92631262508c6988f491e9e4ecc92387491d5206cc7a893ab0a1e4dbc3a1919d1f52047c100851122ae37a49578557241635cc5ea9457236604145e58cfd0396461c96353b3959250149f28a430c4e48445488f3b204e04749d9519da48e4dbc7a88e611d521d2432793ab0a1e14448ab874322160b8c100919d036601149058d7322da515c8d9824101fe041491e8d3500f20f045f78bfb268d4eae3a18cfb0e913aa63a487431ea2155c754936f0c9e39843a28ea70c7a4eac9f78e610e861d149d591cf15222b247398a57115225146738f3d1d7234ac7a0874928f222fc8408e4b1e923d3c7a8936f0c9e442c52192110c7a2c246f1924d20422fac8ce850f0a22455ca03910f24c6139c49893af2416344c8138f3b1636042c1df931927ae3a4a5f5c74319f61d229f7c7472286137c73c8d8b24c61b7425c85b118b6480c82e93ef221e2fac8f4856f25764504388938f0d121d748228eb50c42321476f53ab9ce6295c454894519ce3cf475c8d2b1e821d24a3c88bf0e861d148408e4b1e923d3c7a88e6126de193c8858a432422264c5848de3249a155c10093ab0a1e14448ab928124c62a443a3893121b64084689902726d24b8c8c78f5d291a139c8ba91b3247a4ca47c0811d13723cac873897f1b5d52363a18f511cc24dbc32787452216290c52b8749128a51e445f88a92102392c9088e7319ce3cf475c8d2b1e823d247a793ab0a22143c9408a9121b6455c9318747204224c4689902726d22c24971918f1eba52343788ea70aae3aa46f1924d205a18849498a910e8e40844c989311a26409c971811d137225fc7c18f2b1b5e439a7c0c993128a3e049ab931aa75752349b7826305921d0c7a8864f0e924eac9318cfb0e8d4eae3a182010aae16cc2d886c1275630a487d548d840239cc52b88a9128a339c79e8eb91a563d043a49479117e1d0c3a290811c963d247a78f511cc24dbc327910b148648444c98b091bc649342ab8d8b0e8e24c48108d13204e52348a9850f0a22455c940932d18022a4491e932913724da49718d1f231e4c6c7ae8f811e56439c4bf8daea2a73d449b7864f1b161d1c3a18cfb0e91523e3a18557291e454a9cfc2c90e86075c9cf926c98bb1d1c3a1844d26de193c38d93cd18ba31b464d4f3f92fe3cfa68fc9930e8e24c48108d1e9cc33d448b88748a31346243a14d798e9e44dc6bc8e6099072514454892f2846320c3a44e7f8c7a1d0c131826704c234e473f940ca313462482350e7a1ce325c7b44f518e9a1d0c7a89399267a42e4164826307b63e5299ed3990e8618b47a887490e8a18f499e8cab1fde363465d90a50e864dbc16482631db649443a791a927a14cf63a487471db704743a6539984ba1d349b793991db6251445487491ea24dbc99e939923763ddc7ed92991b2e24bca118b0b13763cf4673947714863ae498890990e9a441458d91c10e86158c0eb83db15920f3c1ea8e7302c6295c90892f315222ecc6228c47088e38bc4608fe71bfe114c31082d90c5e3bc47e991250c0a35ec77290270a663cec95f927704a21bcc9c04e2fa6de26ec3a48a430e9a058c739933d07b62b249cc81d723764704454894519ce3ddc8828b1b1e7a51dc75c931121323f6c58592991b2e24bca118a5724224bcc5d98c450e86311c7178a9121b63c547144bb3a3a22ecc86052f38e923d4499e93991eee1d341ed8743239e4bca6cbc11d0e994a66454894519ce26ec52b9299137622a479e894519ce3ae49888a431b2e329c7ed8b0b28ee42643a6936f1eee441458d91c12732075c99e83db159239cc0b1874923da409c8604fdb8e9a47049cc81631fb6400c1878d9ea0071d243a681ab1ea24dbc0b1933d07aa0f3c8dd8f77008a193c80187431a4a1d2408e874c9a4b))) (q (q (ReplayFast.packedGroup 5 0x4bc3a451718e96339c3a49171025e1d32673c74b19ce1d3c7308f510e86155c923874709be4a1c614850f0a22455c3a492492212433c95790fca49349243a18f511cc2339c3a792470e8e30a4289850f0a22443c3a492ff249239cc4548f3d248e24bc6918eb91e7e4dbc7a887472752290c7a587431cc2295c7a784df1852143c28891571ae61b5ca0786131c1a2514a11874919ce1d3c289910f11821d148748a911592264c585906f26223c54813947d26d24b8c897918f229a3d8c6c8931b246225fc641510f8aae137c943863d04ba443c3a492d9255e4c72614c7431ea2491c3a384df0aae30a464492ff0e913226730936f1ea21d0c923874709be155c2a78c8924924a1c82e874923d24c749ee8dcb22ba33048e38f5126de1d0c7309249248e1d1c26f85570a9e1d248f4931d27ba4aec31e939319ce1d3c730936f0e863d442ab92470e8e137c9438eab219e2c6c2a78e4520ba1d248f4931d1b9649249ee915d19820eb495381d704c22fcc2e88a572752290c454892f2356484445f8e731e7a348c75c8f3f1e963d3c4a2908115922c2c8e890c11a26409a755c25d0e86398482e936f248e1d1c7a884df0aae153c3a491e9263a372c2b78ea724923aac73c8d610c5e4b8493b8a572752290c454892f2356484445f93dd22ba33047398f3d1a463ae479f8f4b1e9e251431e9081254e2a44673874f075a075c7228ac9250e2c2c96c8bf316363cec8138d1320ee476a9c9cc3f27254a9e730936f19ce1d3c7a88743248e1d1c26f85571852322492492a7239e3392924ce6126de1d0c7a88557248e1d1c26f92872752339c3a782012492144c287851122ae35cc6d091b30dae075c1d68263059246548a292d91bca428c868918921ae521c7ee945119321884305860d1f8e0bf417d8d0319521d2437993af255e43f4901859f179a4dbc3a18495092e37fc8228dd31b9a1c842f68ef3078238625e6cbcd179549263a18f510aae491c3a384df185249248f15247a48e339c3a7835d1cc23d443a18557250e510ca028cfb0a26143c288915727ca189c16c81d7075a47cc3a49257005a34e46bc92d91cb62f8c95791871d3a443a67dc74319f61d2292bc1d706ba495aa21d36f0e863d442ab928719ce1d3c1ae94430a1e14448ab8d730402075c1d682630592523ca3a8fa31f263b1479080fb1816434486b8ecd226e49446168be10e924ebc6b854438e86322408e87489d8b0d743a185571d8a510c10f4ce799ce1d0c7a8936f0c9e3984926910b27c21d1c9fe8e092286137c6c592630dba12e40b191a10e9245b467185b50b623c840949203025a34e464f87490252) (ReplayFast.packedGroup 3 0x4a1c3a18fe70c16183c9c98e6919453f9e3a19287088e155c7f38e2b0e8a328e9cb8ca31a2d4a1e9438ce702421d22943cce706961d1c673928726721d22943ce610e921d0c3a384df0aae4a1c6738cd91afe45c46ea920123ea4a5c28891e922ae39a46c18ca3205a1d147438d1727ca0b64907936f22e2455c6e5921d03b21d1c26f8ce723420d1c91b520f8e9e483c133927aa05b45c4884936f1b96455c3a1874719ce33646bf84df0aae18f48168ea70ade184c31786211b5642a49a493cd1f5a1c44646875c9a2f098c68b5393a2e21d0c6229392a88b51143a4523599ce080c3a18ca7088e34d491a4e6199ce)) (q (ReplayFast.packedGroup 2 0x193c8a1938b19ba3c8409787490e86137c9438c471d3e01148b88fcf194e339c9b791f524024e5c8ab910923d242fc74390871fce076469a90f7220d302e673874f05ea302a623cc47187e31143a191711d3247a49c74c0b99ce1d3c1a781d7075a302c91a538fa2e21d0c3a2863d271d3f3e2e98fce9fcf) (ReplayFast.packedGroup 1 0x74b288a4a1c730874ca50f1d24943812119cd4a1e3a387430aae4a1c6be8c0b19ce0d2c3a487430e8e137c6738cd926de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000040000000008000000a0a0000090080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000040000000008000000a0a0000090080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000008000000a0a0000090080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 55, 77, 79, 85, 87, 115, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000008000000a0a0000090080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)

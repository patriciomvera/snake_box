import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ca1d432825) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1161a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446788f)) (.fork (leaf 0x20220438861) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c6288d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x10314b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15229c52889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2b7)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1d61ac3182b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744a88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1922a444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f8ee)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xee1bc34867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x13225c4a889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e434839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1151df)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x18628c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1141f5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14e29451883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b897)) (.fork (leaf 0x1a625449883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1101b1) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce19c23827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xea1cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1aa34c62855)) (.fork (leaf 0x11318f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x5b036)) (.fork (leaf 0x1822c457831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43282d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16bed029c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x390360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234466851)) (.fork (leaf 0x15e2444788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1d21a432849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a22c448889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1bc33847) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1111d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x87)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ea1d432835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x150870)) (leaf 0x16e2cc53837)) (.fork (leaf 0xee1a433827) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17a2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16629c51883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631c61883)) (.fork (leaf 0xe618c29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x14224447889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x6a054)) (.fork (leaf 0x1822c4568a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232462889)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728cd)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6785f)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0x20220430841) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16228448889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346288d)) (.fork (leaf 0x102a03) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bb)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1942a835) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16fed829e)) (leaf 0x1722dc53837)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0x129822))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1101b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2844e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x110a1f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc32855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x153876)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1762744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3783f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c631461883)) (.fork (leaf 0xee1cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11718f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x6604c)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16ced229c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1722d454839)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x14624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d239c54869)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c698c7)) (.fork (leaf 0x12e25449883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x14620c11803)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba35469855)) (.fork (leaf 0x11018f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5602c)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19231c62889)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x172ede2a0)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ce1a433847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644a889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1111a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1161bf)) (.fork (leaf 0x10116f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043c871) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a224447889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be2844f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0x101177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10f1a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3446784f)) (.fork (leaf 0x20220438841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0x10716f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b9)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x11e23445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1d61b43584b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1181f5)) (.fork (leaf 0x1762bc5582b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101e9)) (.fork (leaf 0x16629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x13625c49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a631461883)) (.fork (leaf 0xee1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x11518f) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x5d03a)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x15a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16c6d129c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1d21a432829) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc558a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21d439855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x340580a012223846010) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee19c23827) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba35469895)) (.fork (leaf 0x10d18f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1508f0)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644a889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac6786f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1141bf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2022043f871) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235462855)) (.fork (leaf 0x16224447889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e234467851)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10e1a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x10c177) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0x13e2444788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x184f022aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3446784f)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a228448889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10615f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ce1dc37867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x104a07) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b9)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10f1d3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2bd)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b435865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x13623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1706d929e)) (leaf 0x1722dc4b837)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469853)) (.fork (leaf 0x13e23c4580f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc35863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1cc32835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x15629c51883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631c61883)) (.fork (leaf 0xf61cc31833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x6704e)) (.fork (leaf 0x1e22c457831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14f86e)) (leaf 0x1722dc59837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x10d197) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43a869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c718c7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x1f22e45a899)) (.fork (leaf 0x102169) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1141df)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e1f5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e1a1) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16625449883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1528f4)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c62895)) (.fork (leaf 0x11218f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x5702e)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x15a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1736df2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ce1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722844c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3585b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1161a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x118a2f)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e27c4780f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x2022043c841) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224446889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4b81f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x104177) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10c147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1131a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xda19416825)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc388879085f7064c37287410db90be64f48c8113cd0bde4f98b5513c50bce58e8b1f03ff07fc5d742ed94de29c40c442eb92e225ac0c642e7976e246c589895c85c30d8c1af89e116b62eea16ec4f309750b664f882d885b70dac1b6818685970b2c4e282d993ea063216acbaf0f36318c3ca42d3825604b40c542d196922ce426142cf931e264c0c442cd92c62eda165cbb9138205344e242c986c20d740c342c7a0b641aa10bc2171d710af610b8eb68577085c75a42a7842e3aca152c2171d61070e0e18dcc8547070c6e5429f8386372214dc1c31b8d0a660e18dc4839307246df4281839236f213fc1c91b7509d60e48db884e707246db41d983b23682137c1d91b3d09b60ec8d9c84d707646cd426983b23662132c00b1b2109860f78d3a84bf07bc69c425d83de34da12dc1ef1a69095e0e58d1883bf077c684425383be341a0f2c1e519f507c60f28cf8838f33ac0f881c719b9093e0f88cd8847b2e9446b423b974a1bd211ccb5b046f23a455342358e161e62119c79f0dd61dc210ec6b90d762f1a037c06f030d086e76588eb1d99085e75680011d5d07ee4c18987178d07e650b83af073907de0fd8bae83eb2c545898baf00c62eda0f4cbad0ee231043b741dd9a22344c051c5f101462ee20eccd950326365a0e4cdb31b6a05e638b8baf02f107166d18c011b49070e6e0819f1b8506fe31a8bb2821b36046bf8bf91aa903066b4810c8017002c6bd8d69037a002c0f581ef1af603046958d3b1a9a002c0f781cb1af603046be8d611ac635546a48d3903ea34a20decd3f17ee3502060cd691a422fb4691400b83ee03040f78d3d03d634bc0f48d1f03be343c0e181bf038a07240ec81bd001641a48338c9e8017002c65641bd837a32ea0ecc1d9198907260e48cd2838b071467141bf837e33ca0e1c1dd1a0103060f781eb0396077c0f28d511aa6350469d8d2b1a5a348c68d8d0919f607e40e381c319b6337466b8ccb018233220fccceb19ce1a220fbc1ef03d6072c6b28d671aaa07cc6a68d3b1a5a07d668c8d1117ce344a0f9cd551a7e2fcc6a041f183e2331c0c78cc883e3070c66541ef9a62065469941eb839607a468e41cb83d607bc0e581c7038633b46778ce719b6337466b8ccb017e33220f7c1e519f907ae0ef8d0a83d307a40f281dd19fd07a60ef8d0c83cb33d40018cf683bf340c0c88d0483bb06fc0e58cf0837f07140df8ce0838b07240e28cd0839307640e48cc283b307640ee906720ca32720eec00b195507660de8cb8839706fc0e38cde837f07140df8cce838b07240e28cc0839307240e5906520c6326a0e5c00b195107260de8cb6838f06fc0e18ccc837f07140df8cbe838b07140e3906320c232620e3c00b194d07160de8cb4838706fc65e81c3038a417c82e8c94838b002c65141c3837a32c20dfc1bf0386418482f8c968387002c65241bf996606f65d38cae80172e8c6504009801230fc00541b7801230f400541af801230ec00541ad801230e400541ab801230b40054007801230640054005800a2f5c003419f800a2f540034195800a2f4c0034003800a2f44003400180022f3c001419380022f34001419180022f2c001418f80022f24001418d97522e945e1418b974e2e8c5e04189974a2ea45df418797462e9c5de418580162e84004418380162e7c004418180162e6c004417f80162e5c004417d96e6002a0bdcb71001505be596800a82db2cac005416b9652002a0b4cb270015059647f800682bf23f4003415191f6001a0a7c8f9000d053647b8006829723d4003414991e6001a0a3c8f1000d05064778006827f23b4003413d917e000a09dc8bb000504e645a8002826f22ac0054135914a002a099c733000d049e3988006824b1cbc00341238e5a001a090c729000d047e3938006823b1c8c003411b8e42001a08cc6d90005045e36b8002822b1b5400141138da6000a088c6d10005043e30f80068217187400341098c36001a07fc619000d03f630b800681f7184c00340f98c22001a07bc5d7000503d62ea800281e3174400140eb8b9e000a074c5cd000503562e4800681a7171c00340d18b8a001a067c5c3000d03362e08006819716fc00340c98b7a001a063c5bb000d03162dc8006818716dc00340c18aca000a05fc563000502f60038561000902ee003855f000902e6003855d000902de003855b000902d60038559000902ce0038557000902ae0018551000102a6001854f0001029e001854d00010296001854b0001024e00185490001023600185470001022e29680088113144400440878a120022042c4a90011020e184800481030c1c002407f8606001203dc2dd000101e616a800880ef0b4c0044075832a0012039c193000901c60c6800480df053c000406d82960002035c1470001019e06a800480cb034c002406181a2001202ec0cf0009014e0668004809b032c002403d818e001201dc0c3000900e60458000806f0204000403580ea0012019c073000900c60378004805f00f4000402d80760002015c035000100a60198000804f00c40004025805e0002011c02d00010086002802b000d007e0028029000d00760028027000d006e0028025000d00660028023000d005e0028021000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x940148027008201140218023027a03e40198003031e046c58f82f30402301208dcbb5175a2eec57f8431078e08e408d833906e20f2409c81210172290c5d9873f031203a41a34113976e2eb4218811286871aac2f5866f177218ac214430d94d629a40c44239976a0ce41df841f085217ac5dc414786862eda07cc147004604f40148bb5008601145d6803504720dd45db830d063e0d0c59088eb01f21c2c1e68aff079103e65da8043175a2bfc014813d006a008c0208045004a2ed419c8043175a08e419e800301f110567058e2087ff395c1478e5886eb01040228025027a00a45da833900862eb411c833d0006063c57f842b177210a41df873d0241051e0218bad176a2bfc09e8043006a00cc0228041004e00a40118025031e051c1ba43cb88522ee21bacbaf175a08e421b811b07920ffc5d68239086e0f2408d8bb506720cf41b8813906ea03a41e5818887ff2edc1868343092a23ac1e64375882a290c1ba4147804a008c09e80290082010c5d68035008a000c0a3887517650fa662486a6828f2ed419c833d01f305345ad8415028e314c07c83ff13d5051e5ad814713ca290c475830c864b27ac62989e4827b010c5d68bb5008201140018029004a063c1928aff086204f41f4873d024110ce5d9873910d10fa652483e906510ffe1ee818c87d30fcc5dd4329976a2eb45dd8329078e10c45d98bb5175a2bfc0a683e9065e0f94355818d07fe2ed4461890f126510664e48bb887ff04540c443e98c0603c417c41158e22045458a841287cf0f5c19143d391d22c7419343c387a20fa209ccb1302710efe5da89050c5624d433786ab05d5045e2238bc48223045c088435d8dce1b721a2c711154d0c1633d86890cdd0bb64be8344858740640d6901a847321d45d9413d80862eb45da80410066011400180270052008c012818f086a0f0c1f38baf175a2ed4001813d17662eb45d78435086e29245da80030c5208e460282c304020d7458f833b0e7e0c1407c80e905da062448188e512ba259c33d82eb07ca249c20c4305975a18a41ae8a490e7e0c1211ccbad086a10dc5248bb5040a07fc1798179067608e41f280ff15fe0f4c4748326827b2eec57f8329027a05dc100847f09222ecc18483d50e8a0efa09ecbad175e10d45248bb5027a30141008bb3163e0cec1f280ff08660d1a09ecbad086a29245da820503fe2ecc179817906760f9407f843302790f9e5db83e717022eca1f3cbbb15fe0ca408943c3804a01040218bad176a011401483c717762e045d9411397662ebc5d68bb50c520f9407f83c3180a0b0c1008483092a0c243a2886901d6044c0c48a6907fd0f0e5dd8baf040a07fc0bc8177092a0f540c683dd07ce104c5548a6d09ee0c8a1a3c371175a2ed409e811b029a06341e188c3068d10ce4748432827b0f541b88bad176a05340c682f90786104c461813d03121cfc3b544399fca3f9c5658acd03190d163588a58860b23a45ad83448473289c11c8304886f2ebc0bb820505862ecc314874506b910d643a8bb2886719ec1934239840a0bcc0bc82390c0510c643a8bb2885b063446689c888570dc45d68bb50bd6178c18188cd085606340c4879f0e6e1dba215c371176a17ac2f18303119a062436f818c88530e6c6138396884f1cf457844259e8a3d6a1c9c73d1632241c1c9441b9f5a06ac7d74409a072102220bcbb5175a2bfc19c8907126a25ac43a83d5082e06345dc80ff083618cc337441f86e22ed40c682eb119a24d45dc8905083510761eb84bc8273239409c8aac88370d7c1cb4417975a21d41b88bb5060623342f585e3082d10661e4811b1559105e0c4818d0e7e04821e9c37106e60f4c1e683c9031910564cd89a3072d104e1ee83e715590d961b2904288130d94820437f86fe2ee2200cab7156a2f1a1ffc90f15e10fce1e8839487d31354262432d898a304c25d413d827a0cb21f3cbb5029e057c49843e590ea18a433743dd976a04fc0a0893087ab2eb443a874502432eb43b681210ed50dce1b98bb487930f245d643d391be053c1e6caa919222ab21e5cbad0e821b7c3b5414d821605340c6411b82362eb21bacb5b06e90f2609381230ed10f1e194834b17650d161a289e0878b136c11384c0829b2ed40a6815112610f0e2ed80f1031a23744f443bf976a241c1b8893515e20bac08a81390bb606221dec7d90db90ec626d84c0872b2eec2798322828f2d6c17c8147021606321bfc37d18360dfa0a6c10b02990e4e6498af087231db41c6c7a10f4a2f1a1c5cfe5087a3f9a1c4d02d09ce40ba1bac8e913c10dce49f894b12690dc65da8933190624c21b4ca03178d0d9681e81af207d046e08d811d0ed10d164d0834486bb31d4434434b90ea18a43364329944e0ca21a3c1890e7e0446088876a868b267c0c44205840a2eba1a0c96d12de2f1a181c30317690cf63368c570cd50ce651b8a2707350cbe5d6876b18ce1da2196c11503110c8e5dd822706450ca65188a3717720d7c1cc414d829a0632182c8e906090c9e5db895f19062572192cb8117650b2e1658bb88647135c261423985da08e2190c13b03110c7e5db830d183a0d0a186c347176d0c2e1dc8bb686132eb443a874505fd0c1e25f8bba860b28c451b8bb905c20e62181c9030603231c49942ff975a15fc57f876a828f27840a389e685fb) (ReplayFast.packedGroup 6 0x1262280c3ab0a0112860c885df0bb1127e5d7879f093d023e0c88097011d10de5248a15073910d65d687a3094103660c880d90162023a1aec28902ba10dc21a434783260d721a1cab5156e0d1c1a141138c5e044a1e9c3d3176d155e57b8b0915e108ce1198bac8aab36043598d7e898719bc6278674897f2eec2618c2b097d04460888bac81af065406b45538f2a2eba2a8c4c3177512ee25d8bba898b13145dd454f800e22ba2a6c797175d152e3cc8bae8a931dcc5d6437986f22ee2000c001118106be0d78b748a8f0014480452b92ba2eda0dbc1b70a5515160ca86248a87271c5dc454193862ee216fc00105bd14fe4e28bb88a7b000c2e5453b8356296229cc93b176914de49c8bb48a6b259c5db453392c22eda298c19302a50dee1bd8bb886fb0df45dc438187022ee2297c19f0e6912be0c8808e807f063c01f4197833e065a0d6c1ad095d07f60fe8bae83af075c5d641d183a22eb203ec00300f907360e68bac83a7074c5d641d583aa2eb2296c1930db90b5e00382d68a531dbc5d645278ed22eb2292c7711759148e4988bb48a131dac5d644bd92662ed21a4c93717690cfe1a48bb684db0cfc5db425d897a2eea0f2c1910bb106f64348bb28013002429c404b80962ed42c28bac81bf09b406f8d891afe360435940df8a1209746b481bd04ba35a428480df03ca356c6a1825b0956077412981f10992093c66a8bdb19ad06f66aa8d59037a079206fcd3f01be350201acf73006a3dd20e7c1cf17590c461888319030d145607380e5030d144e43985ef0ce10ebe1d78a2307350f962bf83e48a2338143d38e068a1f0f6c0c34235975e1e7c11a450d975e0b5423b87a3031913262648ce884bb09746b94043808640ca285c0432061142612e8d7483bb077468a44ab89563492283cbb911a628cc4e04505926a2ed2281c24518060922280cbb9075e2ed446989c889ff403c58b901080eb058403a8246894b06441b084a489fb395c41a8e5889f73dcc4fb8f7489f31ed410f818d000a062a27ace93065a3a42277ce651cce395c72c8e4b182e390a275cf2112e63c8a273c39717e20e8224ec2eb093a0632101c203175d13764f989ef178d0b764c8899505ba2eea269c2870505132e1d283b307410eee241819d08c90e16489857712650d6e3a0874903110cb65d9889284cb0ee41dd86070d39097e1968bba84af2ebc38a811483e72ebc58a82fc83df059c09c41eb976a032c069893083b30e144fb8bb883971d643ad81888393063c2b541c58eaa1d340c441c3976a241c57c893a81833c841ad8f228017071426581c30392077c6d881d904be095c00581cb03d607bc6c88d7f1b2634fc0f980c11a82360431e8d128183346469680c11a8236046918678818334ec6948d391a9e35840608d7684af095c6a48265021a357212fc265021a097c6b08d790016364a265c4ad1bb507166f78ded099637740e28dde8997077c6d68281054609be2568dd883bf09bc265825d1af2077c12f8d628997363c12e8d731ad236346c08bfb1afd09760ef8d5f1aba07cc0f2c1c71a89077e0e382571a95071e12e84cb09a6077c0f284c9038d134e0ee8d16899712ac69344c9899233942cf8ce689932edc2648ce70b3a3392264cbaf19ce01a467244c79d3e001c75044c19db2001476d44b79dce2ed425b8ee7062e3ba225bcbb712163ba225acfa114923e8a259d0050236401a021c043205e1364816404380862eea258d04b036e4132130d0530012415212fc2571a9e098425581eb1a55095e12f84b103ba095a258c4ab1a5112b66e78bb30eba3742255cd210c12348a254cd7f1b021b1c360818c894f3c6c7978f311e423c8c78a8c251e15129604d808e894706540c544a18af21dca24fc70b0f2d1276466893a893728bc5148bc6892f25d424b449995962ac2221cfe508863f9a24bc977031912460bc8609103a09ea247c90709172be4578448992e62ed2243c2fd031112165d7879508ee03540c6446388c621241a04479937e2ee223bcbaf022a04743ca44639096213c175445389822eea227ca6314ca0622226c76d1759111e02d833e888b1a841df843f8d5a063221ec223044a061a21dc8e913d510de5f48246886b0a240ae824888570894047441f922e24640c4441787da0fac0c343cd976e0d2452443c99302262c0c643c79772271463d89c6877f1a8407d869c871327045dc43758516062a1a3c6c30d8a2f1a1a1cabb156e2ad455c818d0d7a0ce635f8bc686533f9455e8fe6863f283c509818c84732ee40c685df04030b644e3413d8f5e2f1a09cc24317c6091a08dcb01176904563c88bae8227178c33640f98f861efc5e3402380462e245d94045958e2b045e34043a05a40bc1c48b3b177101063cc8c470f2d00d65038a010319009e6028200804b2afc5628bc68047010c5d68bb5008200d402280030052008c012818f027a03e45dd8aff08620f1c013811317762eb411c873d0241044e18f811302421ce45d94113976a0ce45d68bbb08620f1c1a18aff065e063408a8113176a0ce4461890f1265044e0c485e3177210a451f8328804f00940148041008a2ed40218bad004604f407c8bbb078e00d4001818f004e0c7c20b8bb2804f00940148027008201145da8043175a008c09e80f917760f1c57f83390066000c0c78113175e))) (q (ReplayFast.packedGroup 6 0x2bfc08d870917591b7636e8bae8db72ebc12b87150db51c6e70287b51c0d1c667168e348e2f058c120467992e219e2387ce571086396218fcf73063e3dd2384c16308151c1620c810b07111c0e46380008e030c5418781868dff02bc06b4533976e14cc63e82cc8df7163c299439395fe0e4a37ccf4b1ea51bde70287ad1c0d1bd675d82e91d791bce75d85d11d7903f64f580fd13c11ba64698a8a8dc7395c4268e588dbb1c5458a82570db7031c2a541c3976a234c0e146d98a5a062236bcf6b1efd024604884ae890b02dc05980c909091b5602f85f485eb0bd416f46d3976e0bac0c688dd0a691b461d583988d9f142406685248cc319845db46cd98ba1132365cfcd0d933f747f746c78772139a360c8e9162614d20ecc1d903151aee2b184b506ca142c137840904c11ae6199833b09cd1a96418818c8d1b0e7460f83988cfb38d472546618cc231f433e4679976a15f433c467d976e164458c82cc8cf32bfc332c50518ee0d22330cbb70b222c64299465d8bca07921e9c59b07a5196e5da82eb031a233c0e146598bda272a32bc5770311195616c818d11ba27aa329c57d0a0a035422645718ae20722327c6a718a61a82326cbb515f2234c067c4bd019e14e2216cbb905960b642f6842c8c9315ec35686728c8f0b640c688cd0a85191635585fd0d45190e26d825c8c8311b41dd463f9772234c5a383888c7b2ed42bf8b07097918ee30181e48c6b11d4232462b946215fc2f7887b0cd918962c6855301a21a82311c97b12f22f1a310c6ab0bd219c2283cbb9168e141a30fc8710865187607080e3030d186e0c48615039107465d681d117fe075a30cc22d0456175230bc575039118563a7874b0311184e0d081868c2314ac29981410909183e3a1873f031118362bb81c88c17055c0cc85308c031cfc1a345f78bd61aac338450f94be29840c4449d893a2ed20ffcab915760632013cbaf004e07fa1ecc3d90a1d0b0615c82c1178917d602380e3033600fa1e1c3c317750f161e28bba8be712ec2f8c231045e061a2f3cbbb09ae08ac12e45dd82e214c22edc1cd1812073a103c2070416062a2ecc0a106f1175e31b81e48bab0c6c18e81868ba7238c00045d191aa2ed22e7c98117690a9e7de8f99054d17367bb8f888b973d3c7b445c99e9e3d8a2e3cf271e79171677d8f10898f3bec78b44b7898e12da2e1ce5d1ce1158672e8e768abf1324723455d9c62391a27ace311c9912b62568e2084d309a46fe44c19bc637f2152c2691bed09d66f18df684a7086c27a8f288437086c2608f128437086c1298275054a3b0a10dc21b1df9094e2ad82530ac23a222adc5590abe39ca2acc4f90aba397a27cc4c90ab63922264c4c90ab238ca264c4ad0992388a256c299095a383214cc269053237e2134c27304d23792176ca2d03560bb2259c7ad043213e21dec74b14c2064c38886e9077912c644f870285872e345694281971a1f420e3c1c7050107c60e38d6f03e212cc6c34273838e09cc2588d7080870b0c0214565858615922b1c5630ac917067f18ff48b7f3f847fa45bd9fc63fca2ddcfe11fe516e67e18fd28b6f3f0c7e845b59f220af22d9cf711f0916c67b78f848b5f3dc47c145ad9ede3e0a2d5cf451eb916a67a38f5a8b4f3c7479945a59e3e3cca2d1cf1f1e69168614f8f06842f39f410b45979cfe085a2c5ce551cd116167298e688ae73954735456b9c5238f22b4ce2b1c7d002e0058e188547002c70b42819ade09ca0e3c281038e351a140cd431ab50986822826084df411482440df81be3802127c0df1bfd002e06f800b1c05077e1278de681bf15a413782a30502037c0ef8dae8ad3093c6f54567849e37a2130d04704c10d9681d8364808740ac0214565a052010a285d0250a150b0e80182c28ac7400416144ab9ffe12aa25acffd09550af67cf82bc85773e7415d441b9f36106c25a8fa68837106c7d944f59e1e130610d8ef8853f3b2414f429b9d8e0a6a13fcec504fd12de760827484370a9425b84c11d7e086c76744c189823b7225bc4b71dd5085e747821684d73a34135425b9d16096a263ce8704a50a962b082a5098e3a1427a8e94898f131c75145619cde157e72d855d9c8a156e71785599c3e132670484ad9bea0a661348de084e736140f84269896612b414c82731b4e360c13444ad895a374a259cd6d0963350c6ab41dd99ae0772163ccd503b90986163826109624142130c26120b10b1e16384b30962413a259c26120ad0b0e161901709664032161c2c3204112ae25590150966402a255c2c3203d0af615e84b51f550af620d8fb685770aec25a8fa88577106c7da42a7854e12d47d242a788363ec214fc29f054e086c76b42a789823b9214fc4b71de50a6e14d829f04363b5214fc4c11dc50a6e25b8ef084ff09fc14d821b1da50a6e2608ee084ff12dc777427584ea09fc10d8ed084ff130476f4275896e3bb210bc21704ea13d474e4275898e3aaa135c2bd04d613d474d426b898e3aa212dc2bb04b613d474c425b898e3a9a129c2a704a613d474b4253898e3a92127c24f053e037c6d5827e849f12b46eb41f183e20a6c13a826b1b5107c62568dd483bb096c25581dd04a607c412784c8827b27cc4f7813d05b10c2e4888915120e0c2c1cb443b89ee10ea215c191016210aa0a9c193034a05c40a9449991be) (q (ReplayFast.packedGroup 6 0x16e214fc8011f9d0a6e14d86f3053e3c2242ac29b1e091fe614d8f02892b2c5424a8bae85630ac443e8bac800302a400045d9977213942ec46bb9766223435d477f816a1fe206dc0db0efd14fe481853e82e706940b9461f8c3e2eca429c7db0bca175a1c2c38517691d5648987548f0702ac3c146a188961a8223fc47f17711fce3f98bae8ccb19945da44d98a4213645988452847b0ba411e47c18f82381a260c5670981214657f8764909f234c57c84bc909b0b7c0c348479776105c12e48458af614da421c23f02c62eb241fc8d317690aee7c682ba907b107c5db483b94da299c12e4837975e2c5423b48359326180c17c48338eca0632416c991177520a62ca830c8eab164c3aa48278ebe0632000c0a5131e239c0004611975e2edc3b388e30c21200e12e84af0fab0f7c1f081868adb15b40e44783814e024c3ea87828c7b234c31e45b7858e16da2cec35506b22f121c3c299095a10543968df080d30e1c27d8bb8807b01a42ce8bae807700ec01e824488373dec030c8031f16106a02ec05d00ce0912026c04d00c20912412c671188219ca3a3c7a30e8d084e10982d690471f843ef81889043049c0c642d3803e007400b837505a50e1e7b983871ee90d6679083591e45000622788cb00010d567918f2106aa17365db84eb176912267908c251e450d662448359176d0a9e2e682a6903f3c8c48e8bb485cf2edc47482e6846f2c4c11b4317862e2edc4858bb4903b090402982468fcf392c7304749975a15fc3f346cb90021b2a37fcfef0969129e25387d685a70b4c37f437585120dd2387cbbb09e6089c25f44df88d61d22221c4df0e1e063208bcfe51fce110c08b47039cae1c0c72c46a18892062c56586a090373dfc7f78f8d1fba0aec40ac8011f99204e0828103048120462f5818c901f2ee41c08be506f520265588c631555201e43a81571759201643985ef0cd905560aa828902711a86001818c8c6b239c000459f82ae119e1568240856b0ad4120415187560d8c34640cf8a72033c0a8818c843f119c31a42199c0a381c10c821f031510fe355843e80e3090403882448263166c350412f825e04c45e2441d9776135420e406980d2167c5db42c985921b423a1c6390e861654306479b89b60de23b8ca2d146a2f1a39dcbb916720e22392cbb90ee2150227fc4ff0e751aee31481bc83bf1c946f98baf175a377c39681df1bf6383a2dac4ff0d750b1e3cd85b4854f0b1c3cd82a688371e6c20d45678e4a159a25bc6f3096d09fe379827e85371bcc14d45a18de61682127c725049d09a639281de83bb0774392826881bf1c9406f421b8e4a1bcc0ee821a8abf1c940ee855e89f31c940ee84f884a7077439286f304a63cf2152c1dd0e4a0a922adc72503ba156a2acc1dd0e4a156473844ad8e4a077425642998e4a077414c42738e4a0774139410d8e4a077408644c98e4a07742648e4c8ad7002c2b54569801615a22b1c4ff0ac5010e27f80428acb13fc2b244ab89fe12aa25ac4ff096916e616385b88b6f0b1c2db42bb8f360aea15ec79b1f260af2401c2c71f7d20061638fc08ba318bc318818885d317441748bb88067073c01981d48eab189c3aa86168fff0ffc73247f9816e163422247f5975a10d42bc87a30fe91c0e428884d031914fe472870288ff150463b853e82e711fc0b981f68fef2eb42a487f598be11323f9c1fd181608123f5cbb70b362c7429547e99b021acc6bf462d9a7e18b46a047e790f614223f2c1dd0e4a0a6420a84ad0a2237ca2b7c5870ade07223f1c09d0516092239ac4e50e691f5e7868f310fa33c543e7cef51dfd1f06702872d0f822eb23e6cf2d1dea17123e5c903121206220b4c16902da2aba3dec7df17651ede1d0868d061e18723d2c52117762e045d94799920e2bc2151c4e517760d7c113841c80171c9415187a51be21bd43cc800a8f4b093c00546f58e5a3772163cfb914da3eea0eecbb503ba160c16346f38de61bd45dc479b9f2e1d847ca479983be037a323c6471771052e5da8577070a052c282479788fa11923cac5111bbd1e4e5d6804708da1e460b181ce80a30144011803e8f0f2b6456a8ab08ebf1d7c557478582a205044f1478383120c3438982fa8eff016c3bd477d975a06241ad86e50d9d1dee023803e8d3f031c068869e8ef31b9428447778d46031434e47738d5e1ac45e34389977217442f783888ee3313c20c476f831a163c2224611976e2ebc58c859b038a18422fdc6ab0bf61a8a027c023009e00fa3b6c47f08c91c7657c871c8ed721ec2bf833c8ed32ed4580850482d72c240b58ab08ecf2edc58c859b0a551d96282814b09791d8e0a8814113c91d8651b8bb48ebf0524553475d8d6e1ad45e3407380e6062a3abc60710551d361a8818a84672eb43cf86eb046631142a44091815a02423a4c46717891d1e3cf818c8e83181c4f0473b9fbe170435d87379fde3fc41c58fd51fb11cd605087168e673f647f542159c0a085470344df9cae20fc72c41f18a2237cc13a41c789be06da086c1c7021a07c21a0c6b506811cc677f8f148e5f38143de8e068e5b38141078e068d831b045db4661976e25c4330472b827a14ec5e3472785b20c9417c88e10e4d1ca616c83248e4f17f40c647259b4a059c6d14723975e1c2c55781270a951c864fa85fd13cd1c7e7e48fd88e3b) (ReplayFast.packedGroup 6 0x1046208840c815302a45d948c391d2290c285c60716ca0132204c50b081116a62748b47080902a65c080a886c70d8c49e85a889ff24f427f438791fa230c1c3421786c624f410b47e591fa230c3f245b5927a16d22e3c3630b8d16ae1b185aa884b0d8c21241dd918607722afc8c311fa157a27cc8c311fa13e2152c8c30549156e46188fd0ab5156646188fd0ab112b646188fd09590436461810c882b23f420a44c991fa230c264456b91fa15aa005c8fd001638a471f4365927a0d92204c93d0811256e1b18f4092b323f4713495791fa38924a9c3631e85254651885830cd918fe518863e929f2edc521858f0da5103e1868713154d02a60548bbb06de115c22c84d70989034e5db8a430b2a14aa054c40f0152034a207c40f176d13165dd84c5182a09724a6cb670099103e5dd845708a2116424a839507ce058c26b894b16ce103c52d88e912992266314843f0ced1e5e5d7888d0b262262069c45d08b2115c22d84510f2e2eec4a58a5b01a50eee1cc8bf5074104ce38581330d3d0a8e3858abb0d3d034e22d845708a211641dd8baf1776117424a83e702c60a8c26b822712962d9c207825d157a1a7c40481790e221c2c47085310ba20b6c0c781890bc6253c15888750f26073c5da8a3111a6160c11c80d30ce5253e2f18bb51462234c11c857b0cee10fa054c45108ae2eec054800112951a9641786a482b3056429840a9815202ac47f8bb4929b2af4558494b82c6135c202476794861d9a4a3c515072d094e3148a430c8a1dba10dc8fd06c6230c10d85c70912094a4a2c0071789250e5d7859b1632154a49fc5870ae115862b0825a89133c2c2448f0c927b40d45b3903686c73cdc1b18f37132a3ce21b1cbb906c63ce22b4c8fd1c4e15a2277ce5109dd24ee5c08bba854319c4621867481a72ed40f580d3190a14da14ec2a1053a062a2eec1590bb924e65dc88cd120523f670d82291c391ffe7218e4f0ffd184e5dd84d506be097220ecbbb0a3e0d7c20e45cf9e42173c79144bb977623f425d4427902a3f721aecaff084d068e0d1861284930d74124493791c203da49ac5c3096d09261ba818b013e09220a0c14102be2022149ce5705263962499ce2d07fe38d43f3493189ae091a494c1630fc5248e1eb84d70e111f8e15687e2923f238440481650649246e1dc80dd07350e7e1dc80dd073d20f641e853292330dbc1cb491782b6054a48aca270ec20e8214cc8c31ad21fa414c427384e6230e69f81bf1a81053e71b8e4b118504fe09f814f101124362cd8a4312d1242e0518670920b1fe478c4903977228c42f78478920313541eb841d182a1312384c46d0e1103de07b80f513c923fe4878913031108fe0b1823e91fb30bc22948fb8fb21f6c0c4427384e61fa247cc0a30142150247bcc8715e123d658a8a5b15e11d6648f89210cd914b63ac852c8d3f2ab46408aae83e72ebc2c681f305aa0624301869e834b06940d382da91e70ecc1d3839a913f068c0d082da87c72eec1f1870e8de7096c7308e7484d70564202425b8de6096a10bc6f30ae6394410b8e650b4239e42d3826b084a1fe42d68f190b6e3cbc2dd8f43113e16d225bc6f3096d23c6379826a8b2f1bcc2cb48ef8de6085a10dc6f30435094e37982528b831d44446855289ff3f5414f8fdd09fe17047e485b51f8a0ca47f748ed81ce016401f48e589ee08da471cbb316f21dca268c4d1036d1b2e518857f0cd916a677f8f1b094e168c7a185a91eae16b47b585b71efe16ec15d86cb0b69129e78d84a691bb02ac0538baf0b36226238cce6509de13f438c40cf821626e44db80ce91af046c5398a6d080923562c988a48f8b38143e28e06918b2ebc2cd888d08ed230e1ff8e6090431b3c410852491832a9c6468aa8912b225438a882a914f3f947f38acd114d1d367908f2301821d3245fc549188a149245ec0b70176191a32ac7210ca922ee4368877178d20464088bb8917300140c648b78512091a45ac24704860ac4051866c9167180c34e481190220b2a169c09d05a5095e2c9825690fb2ee44f8887c916307fc4708ab08bf30a341438bc4894317e425048af9e420f2479148ad8e2614b242ec85d188217da455c6bd0d8610e2379ce8305623a0206fc6f301be22a46fd40df81be384a454ce051c0e37cc6078df0914f3f943508fe6892b12545898bb6914b18c430b46d186be1b42451c0d1031922861208077048518e65c08bb2847f02841568241182208fa31bc1a301b50f9e1f38bba841b18dc31c818884132edc03183b904d9035e1068209178901762f181e4809b278464489e28077013402e803b01ad227e7ab8fef1ed63f747bf82bb102922766ef84c1175a383c708872d1be209d244dc3b90e0210a244ccbaf038a045244bc8890c521a8a449c4fb1ef521a65d6857910d10da64fd836891232eb43cf86ed0a49222e51f8a490735221638a8b15154d21fe0fa81f690fb2344392486b85b2063447089ea90d3031c3fb4257975e225412b483381fe20ca42ec5eb0d5619ca2c5cb3f035d15ce2c585731cae39647278e43182d03fe33780ff0cd9200e2908bba900313a459b870e8c5b35a4316810c8ef33c847918989176916e63bd8bad031e00fc0c4804b0ef10b1e4018bba857b0b1c2dc427f857a16e212dc25b04fd093e1278e128de7037c70a45b99002)))) (q (q (ReplayFast.packedGroup 6 0x524558484990921512515cd551bbe2eb46b487e9070d289655c88df156117760cc85dc94430a7c7ee4a1f8faa184a50ec9c70b85032e065866c94372b343504a199bbe2eb45d78df30e5a283a50bcf151421134e0b1847309c210120afc3ff1cc1036e316827301b635520a4c15f02910ae615c84d28edf39e447843e98ede10fc1f4493182c624c250ace0f12ad284e2598e0694233cac4ad4a0f84ea1052506c22b045a061a505c7f904b60d8a465ca31119526de2bd89b6941331b45784a0195f2296c6368af084fb304413e49fb91ba3f9a4e7c2bb1ef6273a4f5c5b31efe277e2db89dd8576258a40dcf2f0b5a254c2db8f570b763dac40d49d984862ff412249d79cda085a4e9c4151c6d273e03084fe939326741b149c7882a1572243cf011e2907165d781c5090d27162ae893493873d9c4ddcf2b12b63d4a1a8cf2106a23c8a4d6c7cd12b51b6e36d8826935338147038219032a1eb240dc81b0b69267e7b3841a933b39d412d499786ea092a4c4cd551ad21fa42af497b8b0619ca2adc55b096d209e391882692c716ec40a86c98d9216d246ec4490896062a465c2eb12c5231e2bd8504891f296c6368b13091d21f63cf86ed0a51214e10681890b2a072241eca690a7d10d64698af90869208647488e509ee26ea370c6e10e0e14b22eec22f0bb920063868acd1551084e10985288feb17f417c47b5968a2d045e3464b81ba0ee406d82db072d18d619b82de819f2be45a385070a02179447f80ce8a9316343488699135115060c484cd8c06214a22dc7270e4202dc2864459875a06da228c3ad1789113e27684cd0aa110d63778a8a886317142e3441f918e18d2208c9f508fd0e4620f80d285f72eec1af8900852b395c14a8e5881531c4417d400193862eec000836f0a9100064e18bbb044e10d45d986310c5e114422b845b08ba11640008baf0eda0c342418bb7037e270c5dd80a9175a1d1421884950c86104457d883d089e02cc2f589f509d2267c2a8839112f5113e318862f061a2eb43a28afb107a21f44ce80b30bd627d440885410c96232c4e285088823114422b8bbb09ae10140b3830917690e46524843a8003270c5dd8227000211644e1845708a20e4420888008723270c22c84351766115c00084e90c8602a45d6843108a212542278bad0e8a2bec4cb8b3d168617ac4108b7d0721113e202816706122ed2000c9c31776089c22c843513862ecc31780a9175a1d14318843108ae1144321800108fa10445db8afb089e26b43fa87b515da192c4e389888003116422b89c31766190c5dd80a908a2272421a86310c5e0c340548bad0e8a10c424a8afb11ba2bb43258001138a0cba4e4c4d7080a059c1848bb4938f1b9c19749c58dce174246ec7f511b90e465d68a2b0c960e424e1cb81176527065c08bb2937f290c30386a29377047c55846239e42188c79145798af226de35684c2936b1dcc26149b1975a15fc57f8120935b2eb439e8afb112110d621a8b811765195652186548a1b08d45d7818d0b1a143221ac0a9175a10d443a8bb293530b6417c49a791c20c9224cc499031910d65dd8435044d269621f84c29343234c23c46058fc21812208cbbb09ae10442a8443588b2115c5dd843506de135c262443588b2115c1ca84348a932eec22c845709ae131221ac0a9175a15245d7873d08b2115c3218bbb08a2125421a8a31176910d64d285e30bd6265c1f384d709ee0974202840d02ce056c21a82db031e0c3443482d9134206324d2c0a9175a15245d7873d08b2115c3218bbb08a2125441084d7080a059c17f8bb4932f2eb439e8afb11221fd452d818d11c2265a4d0c8e1159604fc0a08546933727944cccb55178d21a63858acd0d3d20865d6873d15f61fd44d045498a9226645188bb48a93120c5db845108ae116c22e84590eda23a43218bbb01522eb424a85e30bd6266c41e83e709ae13dc12e8405081a0db41b5816702b6061c0c7830d11ca2ac424c811f031a20842bc8add0a9203540638532907b2edc4748bad15f6296c4ce899710d215e4367844d0dce035441e4997977606340ff887d132e2ac24cdc745176526660548bad1336114422b845b08ba11643b68643177612545d98aed134a2eb457d800114b626644cf49a589ae10140b383091769268652d899f878e0b644cecbad15761bb434f811d03d1266e3a28bb293332eb443485790d9e07243fb86e701a206242f18676932f13dc274855093172b2c2a349779be225dc5d740cb819619c24c4c6310ba20b3c2e946058c0a01724c2ca5b0e221a7c53c852c93030ac40de4977854a25da4bec2d90bd60f1a4bdc761144a0e6a2e9c8cb0ba518fe2f7863e8baf178c30185d692f32e045d94977882a1e541c347cd9e1a3c0478a87cc8edf17ec3b741f3975e163434e81f291bb0a8c3dac87d102105260a482cc8f5b1eb43da818c8c232edc308811911b925d64468252853b395c14e8e588eff10fc3bf858d0d3b314c353456d839615b40c44611976e290c5d7859b0d3a03d420f861092e7055c298496792ca19cc06180cd0aa5259606280d10aa5190e5dd835f0c85258e332857b093925860ca818c92bf0b644e54611976e2ebc2cd8a43077e18424aec8250ce6160c0e7493d818a19aa47ecac315922f1a207c40f03110b365db82cd189214d230bc5950c2d) (q (ReplayFast.packedGroup 6 0x2b3443484390d3e2ebc6f98a1910321cb472187ff029e39e473a88f104b60a6c42a8f190b461f5c4a985ab0b5a16dc2dd85b51fde3f7440a82bb1efe3dac7ab8f591e92256c3e684b70b862624249c515092507865da8495176601145048af5023628045c08bbb16fa2de45d681e1094a048c0b184d708060ce2252c1e1176a12545d9804514122bd420f8b7d18da2de41824493894a226a19cc9b7146217dc16c818d11c2233456583250a8e2d5449589b4860b28c42eb81890aea229426183050d5e1a0c54641e1976a12545d980451412046c5008b8117761e945be8b79170e377c13480df12b23554139889d12ae38ec2b48bad056221cc43788571c5a39b40b184d7129638d42018339092a048c57a84dd1fee2eb45dd822712620a3c26b81630482028c40e841903c22eba19ccbbb14020f841ef84d71f8a107c7c390231e1a2edc5188fd509f63fdc1ff82270482207403a8f5f01461d342eb8189031e15d40c38673013615b47a48ef50672085a20cc7110d3e2a84350404597662e1c7c38b8120462ed43d28f0d1bbe09a406f856912b23554139889d12ae38ec2b984fb092a3fdc18b890f1226011420c822911f6208c73688591c5a390c3ff88ef1cf20ffc49988f11cea0a6c12d88551e32168c3eb89530b563d7c2d6849307fe0c5c5188bad0322178c089834312a2207c77a819b1dfe23b478a8a2b1e5615744ad85c31eb212dc2e38a80892706240c981190d3e124c5db8f571eb23d244ad87cd096e170c2ae8a2b077214b2249cf6b1efe0aec13f8a310bee26dc33f4419976e12545d98bb5008a11ec2498be11226243c5d685d70312106409186fd092a2ecc5da8913121e2e045c38b7916fa1e9402285d7031210647fb82b110ae39b40f046fd946217dc4db8b810f4a2eec11384d702c62df46368b7914620b640c6800511c20c945b384bb06be2a2445e819b014628fc35d824104860cb444182af051617e410381ab040a009453e467f9faa07fc52245c78b8a171c7aa452d9776190c541842882471c1c34f81230a5907867868ddf04d2037c2b489591aaa09cc44e89571c7615cc7168e3509de165c73c88f105362edc5d68bbb044e24c414484d702c620743a685a70482028c1478f5f07fe28c427d84b31c8624cc73a825b10aa3c643eb89530b5616b437e84b70b8615745158a1903da078433f897b03a11bf67c38f0d0f9a256c7ac8a811eaa171c77a85c489672d9438987568833244c487818916fa2de451888730bde201428986e10eb215ec48e82d912be2d043b9843f11c22afc2a343439776089c5448a7e8503135c12e40459226243c5c38f871702408c5dd87a516fa31b45bc8f0d1bbe09a406f856912b23554139889d12ae38ec2b98fd509f63fdc5d78281045223ec4118e6d10b2217c7168e430ffe23bc73c83ff1c6a24cc4788e750536096c42a8f190b461f5c4a985ab06862ebc5dd8a3109f6178c08982a112ce207c77a8eff1e2a3cac4ad8f590b5e2a047a98f4906be0f1427b872305b224dc022434383120714388869f0a96031c0938aa31f8a3d7c1a185eb0872063441385cf16ce12ec1af8ef515490d0e1508a9a85032ebc489890f17022eec5be8c6d16f22a7c11385d703121c4434f852d02ce048c1408b8117762df45bc8a3111a626141a18ab5139615ec26186730d860ac4051841909b60902140c23b0dfa0a0435d8b811776135c5d781890e221a7c1138b7d18da2de45d682b110de215c4988241103a07142a5828f0146031c0b6813d0f922a842594aa59e92085a551c34303fe17ac150495f946219b43ac857b12bd2a8654d869c953f244c4878a310a2613340c487110d3e2a6e35886af004a0112547cbbb02c6135c11384070c2621a432342ef85de0b7a07bcfe708722a3c4fa80f68adb1744062856c8857026c2154a39978e28e44f444918d3e2ac45b384909503408c5404199833606640c345598ab212da549cc2b123527ee4fd8fe495232b0c7f34a8d89ba0be2544c36d05b61f542ee46c385b2137443786c30cdd2a1e7308560950b3f9419ccfe715923f9c21c88ab15860ce247bc8f7029d129605884a495070f7c28a4a819eda2a024e5c2d903fe17ac4e54a819efe0aec13f84ff00c23dec468cf5f1ecd1dfe16c81ff11a20632343c0b70efd19fe343867f008a27c417c4a418fa6290229bc537190a148a53fc4d713bb1f5412e47779efe27721c8cbb711d20e422fdc60716ca17ec351877703fe1a7c558870d11c210fa53ec1790d3d1d9e5db89070ecd1a762fe8544888b10fc34e844494f325c42c8896894ef049c5544a75812e1c5e26b87168d9316ec3644a7391fe107c0c44a718faa1312537c8350389299608d8a638faa252a52ec9f50a85296620a84f4939f3d9c7bf89ce94af157c1ff85c294ab0d7c7a440458d5e10fc358870b008a1a7a442cb6511ce29a444248d191c223442a34767976e23a43b34a5383be255a528c89d12ad293e796895a949b3bfc50b48f791ee3982206c40d17fe101a267c3df0c390ade23984cf075a0adc0db4a4b87c21f5438085f4948b10e47e28962948321cc51fcc6d0379017602e8188947b2ebc41e859b038928de0cf874c943b1dcc15048f789fa390a47acaf914b623da251ca1d096d112e7f28fe70872112c22484a291bf2be447a414991be) (ReplayFast.packedGroup 6 0x27cc17c4305855a282418b891b0206135c0b1824083e73bd41b141ab86be136c1e283830b3e13dc4fb87b71492279a043c49517662ed40228bb7175a2e1c5bc8c6d16fa1e942eb830b0246101c0c980ab01262ecc5da87a516fa31b45bc8b87092a01145d6887310ae0c14113808703262fc407180e10c3a0b6c38087b7066e0f7c16f408783e60ee40d58a011412046c0b184d7010e204c18a839a83e721cc11386630cbe21bc15881930156024c0f9811b15f22bd4043894b09ba0034525816309ae24a44988baf08060a3c20c41f394620224504831702c6135c409868d07360b6c52485f50c8a07cc3234407880e064c5f880e301c2187416d87010f6e0cdc1ef82de880f022424a8123080e0ad409a4407892a048c50482b504010c2e47f8a73140228240c788a502362bd40438a3f11061a3c34a84dd05f104d651888bd026a226215ac0a30bde089c143c2ad0e2d080651888bd113215ec490820083570c5c185864b05b6066c5d78549038904d62bd892d040102261af83ab0d19021e439816309ae252c3ea822d012e0ad2022cbb30c522ecc2218ddf04d2037c2b489591aaa09cc44e89571c7615cc5d98bb5008a20f404483391c5a38d42778597175a0ffc247816304522e1c7c38fc51faa13ec7fb84d710b204d45368a6711ae12fc269840d20463bd427b85a11ebe31b43d28e6d0c26021c73c8f490af615d44788823061a1fe472180f7035504d65d98b8117662ed4022883d01120ce424784d7175a058c24a89071412046c20188591bbe09a406f856912b23554139889d12ae38ec2b98e2d1c6a13bc2cb8229146231b45be87a51cda39e4478829b092215ec2ba88231dea390c3fc89331cea096c14380a30bd6178c12181890516046409a4287920e282457a8afd170e3e1c4748a3109f60a8420389f5050d101e2478f5f2046135c7e28fd51fee101c21c882106c62954229449189ae08a4089866d01fe028c121828b14361a7c08c885288872e045dd4305892a00f45f081c4835724cc4e4413594361a7a044c13514ce2eec5368089175a2ecc5da8045170e3e1c247883d1bbe09a406f89591aaa09cc44e89571c763f5427d856902c60ffc26b822709a6235c2068c6d0f4a021c2ba830d0bad021e2478a6714da184c7a48ef514d63f144838a3102261994043830d1e162524452413597662e045da8495008a2ecc0448bad1776241c5048af515fa046c24788e91462058c26b822708062df41828123026a15ec496892b05b2262c0c685eb050e0a8209acb7d18da058c47488050d86130c33680ff01460904121898105160cb409a86a10f0e12440d5430596fa31b44838a0915ea2bf441e8304850f1af422141ab96aa28e2044cbad17662ed40228b871f0e123c7e28ddf04d2037c2b489591aaa09cc44e89571c7615cc7ea84fb1fee0ac4439887910de38b471a84ef0b2e12645368a6709a62eec81184d7044e252c20684bf1262021477a80890116096414385a1178a3d7c72181ab126639ec47887f916fa1e943098e6d1e9239d412d81e106c512665d98b81176a125402289071766282457a811b175a21cc0b1886f10f20ac441e8a311776135c1138241014612642ba8583125a073c0e68c09175e2df43d284dd0bae150c0c4835f078a1c444724499976621cc5da8045091e2eec26b82b1175a058c24a82270482028c40e89071412046c2018af510de21e44748a310ce612640918b7d0f4a1b0c22186a1080e1e1c362899889332ecc5da804518da20f448385d710a5110e35f80fb1335101e2478bbb09ae23a448384070c8e2d9c1af83c4880f28245588aa70236047c24c8402808b2ecc5da8ddf04d2037c2b489591aaa09cc44e89571c7615cc5188fd509f62eb47fb8f0d17022e1c3d28bbb20463e1c0228a6d14b629ac5348ae71f8a12941148e6d10b20ce430988ef08863d2472187ff02c6135c26983ff064624cc73c84071dea13dc7af8e7511e21684043825b0ff215ec2ba836301ee0622252c4a5008a296c7e28ae714d229ac5368bb3170e3e1c5c08bbb176a1e947868ddf04d2037c4ac8d5504e622744ab8e3b14623f5427d8569175a058c26b84d307fe089c2038ef50c863d2404385750312175a043cff7100a044c261866d01fe38b42b680a3087238d40434443808a296c7e28ad915ce29a45358a6d17662e1c7c38b8117762ed43d28f0d176e377c13480df12b23554139889d12ae38ec5188fd509f615a45d684951fee2d94302830d031e15d440284c30cda03fc716856d014610e40b184d709a638d42038ef5097a1d944de818d08863d2440088eb010e08b411582db0e022132043d023097e228404580871ebe16744eb44a5808a296c7e28a6d17662e1c7c38b8120462eec3d28b7d16f23c345db8ddf04d2037c2b489591aaa09cc44e89571c763f5427d8bad1fee0ac4439886f1c5a39b40b184d71296134c71a8407010a3bd41ff82270646190c498881d00ea022c7a48f5f0bf21d340d5821703c323f47f3414f8e020eea022cbb317022eec24a8bb5008a2804504811b03c221647368af5170e408c3d28b7d16f23fdc0a74339946220142ba88fa829f28c42fb8f5f1bbe09a406f856912b23554139889d12ae38ec2b988ef04523f147c38f0d176e3f5427d8bad02c6135c4a583ff08060f7c1f08339016a))) (q (ReplayFast.packedGroup 6 0x116627084588d0f279c63e89e48cff13a459c84c48bf7290c2fd43d3976e290c1e94673968e104232fcbb711d2290c3f545df911a1d2c30a820d116516662cc88a4882317b4208447f93ea177c23f4659816a1a1a325c86f0ce118fe42a8f188c6b28dc45740d984620362316c9f50cb1189e30a86d889ef2d6c27b83b08c2f17ac52e426f9e023bd42b4426184de0982302c70b155118064b2818c8bbb1ea43d58bc68baf28c42ba88048ba7190c61983b08b9f21cc35d45c7821a09d22e1cf190b833cbc20345ab9ebe17222d0c0b1095d0ec61af83b08b2f3bd42b445539be22ebc6ef8bad142215a42e783510aa5057e7168e3509ea057a2c4cf6d1efd15c629980c30cc915b624d853a8ad3131c5088a4f09d63c342e24553935213e449a454987a2135c38745179c5a13e449a83fe8a0f31442a144d393ea27a225bc62f0c0912965098e04825738143d68e06815f02bc0958128893316342a94491831a0b642a2447794d61f6437044639212189c30b429b8b2e0a6a227c8ef0535110e2cb85a086cb23bc2d0426f86ca09ba20cc9530b5510364a98f58880f254c7ab424f849e256206fc0df12b1100e73d88f0879f38444ab4383943e2eea0a4c149176d0d064658bb4866f29045d9433190fa2eb2185c98f0ba50c162278bba85bf24045dd42b7817a22f212dc4f311c908ee3a788d484030f3c0ce846d0ed907ce1f085dc83bf145c15b41d1947e2eca0e4c63f177105ce484874281ef05cc5d740f58fbe2984389860081e7059c11d408b814e024c186408794ae12da022cbb30c520112042c3ab0a0d01d61868a72808b2ecc5da8075092a0214022808717022e1c3d2848f01ea089c7af8bad02c60ab426b8241012e08fc7a48f871c5a3f147ea84fb1cda022a069c9bb1501022e1ff90231e16377c13480df12b238e45d682ad11d2241c27585691fee1d9c1668baf03be25c41a189571dea011c0cd8e35042e0744105844a810f02145d98bb500ea123c24a80f509ae2eb40b18045120e0ccc19d8b8718da1e94273836d010e02340c787d5080a046c5048201175e096c0f94087970e0ccc19d87a509ce0db45be8c6d16f223a44838495010e217c1008baf148624344628a3d128625bc09e8834810f2e1c199833b0f4a139c1b684d702c60ab441e8495044e080412080a3175e166c446863b0389021603a8bb5176612540428b7916fa20f4474890714860b3406984cd010e14ac4b888fb061a1b844a782d90bfa17b423189ed0a8a2d541a0408781a61502042cbb317022eec5da8075008a2eb424a833306762e1c63687a509ce0d7c1b68201175e20f4483859b099a223404281c50ae207cc5044085975e20f4483859b099a22340e481c480eb2ecc0228bad176e021c5368a67177601d45c387a509ae177410084c5001a0b6a03ac08714ce2eec52d8a6d1e1a2edc5d980451faa2eb424a8baf0ea20b7c71682ad09a6252c0b184d70236021477a840d0f4a2b9c1ff8227047e0c8c4988929048201d47a4808b09ee0954126874d0bf20e9c1d9888d01e6163424285c1019a1992079cb8714ce408c52d8fc5092a3fdc0f98f5f01463e1c6ef826901be256471c84fb0ad218ec73680f7042e38d44ab889d0c5a03b4079891b066204a216fcbb3175e1d440438bb5092a2b9c16f8bb30fb6175a16fc30d04b607ca15ace791cea23c450541f3861a2ebc5348797152e2a64385872883932ebc3a8888d0391021e5d9808701e9072649f8baf03e61e5c2c98c510e16072416c892f125a150a12dc5890ae108065f08a4b0bba1c042fa8a89030e18d427341f3975e164c49f81c908ee24bc21641ab812e036209ac255049503d65c08bba810f12545d98bb5008a2edc5d6808704522e045c38c6d16fa1e947368859056a08a45db8bad032218142f187db01ea390c0f98ddf04d2037c2b483ff0b0a23bc4ac8e2d1c72393c7328e7911e20a6c7c38a311e1a2edc27d8bad1fee2fc407180dd01da18b444e8957126639d412d88551e32168c3eb89530b5606ac7a48f570b5e2a047a9895b0f9a12dc2e1855d143204d405a80b905461f545474135840204d450441f383e60c1408d8af9129630bc0b187d510260c5448d41f3976e02247a486051c86377c13480df0ad20ffc2c288ef12b238b471c8e4f1cca39e4478829b0bc63e1c8118f0d09f62eb47fb862d113a255c4998e7504b6215478c85a30fae10944a98f570b5e2a047a9895b0f9a12dc2e1855d14320b7c7a485e31f0e3f5427d8ff704023d7c05a80b9054610e47e281f285bf2804504811b026a058c26b886908050ad615a849517662ed40228bad01c6038418580e3062e23fc0c9861d05b6139c19b83df05bd0c2e5008a6514110ad615a830b055a0e0c24a8c8506090e0e5008a090236058c26b894b0482204c1f080970e02246a15acbb70112408c1148ddf04d2037c4ac8569175a18b444e89571c7615cc477830b1c5a0ab471a84ef1cf223c414d8383176e02247a48f871e1a13ec7fb890f122623fc4118f5f0232390c34f89331cea096c42a8f190b461f5c21289530b5a3d5c7b58f7f057609fc15a8201016a02e433f43839402282408d82b502c6135c4a58403026a204c12083e110d21a340808baf05b6066c0e7430b946217bc3ec88ff14e628242ba88a515ea19dc471867b0d06) (q (ReplayFast.packedGroup 6 0x9ee13e827a8b5716ac7be48a191560782429cbad0c1e1422422cb6707cd130e26180ff11451c1e17487068fcb03bc5d64539975e166c58e82fc86932ed41a4853885bf2eec28f82de8e6b0ab439a44e5809e061a038c27300e1027e272809e870f1f941c38bac85030a045dd48198c5217ac51886ab0f7f15fc43a8676892302ec05980b90921186e0c485930c35093e1278e0501be09a46ef8ddd181a381a116c22d1759033e0678bb889bb1efc26e47c981262282109c21317591a865dc8a310d41141e2838bb8895b0ee452488e9064d057e256815e8e9f12b446546d5816a214a329c653175909be1378bb68b7316e45dd467394fe2eea21acb470869090e0558242872302341c8464b811a245a1aec3d714da2c541ae4637908a2ed22ccc74f0b31173e2e78bb287630ec45dd45d38ba62eea30bc617177111fe23f8bb8882310445dc45498ce62ee220fcb8717650d9e4c7841e81330d9c04c43db87b61f22266ca491031089618a86d4835708940d54319863218da25bc549177510de4c984b6867f264c266426d8ec210da0ecc1d91ee507c60f88a5083ab006c00b8210803b008400e821080df1abc32540398ce20ac44ae4033881600cc0ea402f80f600bc0374031867e00c41364037806e00e44ec45db8bb62eb22cbc59717691d065b2874083d31bb40f44379967a2d0c5e3403b80762ee2038c97711dd00ee26d8227177202841bc837d00e2020401d42ed93f228ec176492d87ae1902306c09b044a09021eacbad15fe15fc1ea435b8396062447f820d0c19090e5d6835b15fe090a48dc3a9074a035a463c92b05d6249c07f41d99eea01a40ec48b1817602dc58a88b080e706745d64033806601ca28ccbad04871b943a441b78a3206da04fc09f0485196e5da82eb120e231c32d434998860d2248bc913039622921c8cbb716260e42392c7251765091e11385f9048d07365d682ad02c6138460481cc8f131e240fecc0903f9240e53683d716261e62480c3ab073d0ad67af82b48133026406c48fd8ece2eca47bcfef1fba205415d88d191a23e02478c4c30cea19bc051876106f11d4e3a98bb291df37c45d78bad1bba1444507434594d62c541a243cd93ce0f344f248e593fa28145e348d7963a243246acb1d1181232e0af899c917b3df4030434d869a17e23f3c3110fcd0aa6154824691431c44313415d855a0dd401d815d027111ae2358bba8e3338d43ff8e510e31014e033805306f5227618b8911085113265198bb482bf09cc2b38dfb142a38dc26488f702bd21f628a842a84672eb439c823290d315fc5838774908b25c44224853816e15ec44c45599c8615620f0c1e11fc91b8604b8466887b28c408943d987b210f210ccef50dc108561ab81ac842338147038219175a14445d782150421210e43984e5013e0ac443a88428297052c0c6484d976e241c589883489c313845d64793975a0ab43c9483f91d2253241acbb711d2290c29544159c5a390c1ff89c482bf09cc2b38dfb142a09d420a815f1c5a13e41ff8560904329241dc86448fef15f43fb46fd976a2c1c37e446b89e60c1a22cc56d00750ace235851905661162233c16308cd207e2bf844c8d8f147c363414782b604e203ac2cf00e901fe0a3807f04d92066475895504d91e261968788900b0b6c3c34801884a16b21a9c37506a617e23f3c637030d0e6630e83988a4b21c43788524879b23ac1e646538ca62ed2137ca1104de0d44060829d12690f0627883c100111f363a3879c8f5b1e8c29440ef81de2e045dd47a9967210b2077cb8701dd18f60bc88c0845b27cc11645b9941a0a022c0cbb5146218f45da420991d623a410440ef97020f5c07744df85b2269c0c642138c5221d409087cc81df0c4c3b38bb515fe1d1432080ef10ea18a4518857f0af22174090818d15da1d92077c767176a1ea426b87e715da2ba410987670e8a2ed457f84d70fce0ac443880ee8427120c18981a508ca0dac57f87450f92089c191830509e20b6c30e841f031e23cc2dc84df055603be2418313034a1194235821f06d6135c32087c9044e0c8c18284f105b6187402f803f11e616042fc82c109be1eb40f780ef04251f9e3b384c48f530dbc3d447cd90ea269201dc3750076062a131c25104c6091a3e4c223122d10f60c3843d122d0dc6518857f06e105161ba81450bf11b2e09c824301461b2a133c26704b204e2108c211031508b64f782d90afa08b23e1c06113863dea3d6cbc50bf20aac12242b588860ad2283c42d05b2141a2dcc36f099a15040c982db0c3a017c2dc4541859e15023c4c1790f1207da3d5c6f5142908b607c844c811f08b404746c786261b1a3d4c4d707ae147c26241bd845206f201dc09d00751e5e71a87e7133907c62608a1503e20f3a2b6c2890ad91e465488fe48f0f0ee44a3476d976a15fc57f88ff097915b60b0813889bb1f0c07c80d101aa13742b6408b8116096a3b3c52117022eea3a1ce6108051ca65588c651559170e3fc85c28c6315ec356866e8baf18c42eb47258c520cda389cc8912051c3e797841889fb24d427e8516808b0004022470791a6252a12bc257175d1bf641f84bc8dc32edc78584eb08611b663a68195115d1b0e5da8a310aea0dc2350c6a1102112462f58490891723fc24546bd85b21ecc26e46a1919a1c92270c2ad0f21) (ReplayFast.packedGroup 6 0x135c0b1841901a62eec11384d70482100c4ce88550536408c4b7896d116e07841b182b51e923d2c140860d06ee0f840a740d392d2235c3488baf143207cc20a84c701a61834380852c82d705ac4838bb482d73c2c7fb8b7d08060a6c4ce88550b46290c5dd822702d62eec11384f30b4905ae47486c10cbe20d450c86910b1e105478084a71e2a106406984db06be13dc41d823715621e140b589e3023e20ca0fec1fd03ed034e4748f5f17723d2427d82f7080e16b431180d2892f290c5dd8227106a1a4441f84ba82a7089c40383ed02a5118624b8bc6850f2eec1138461113e0a020b0c3ed07d614520aacbb31cda1d9c5db8f5f039e2eec43982271c8604ac499803b1aaa09cc2b380df1c761ffc005857305622e1c0b08ff715da2b6c1438bb907ae12f45dd800f09ae055225ec4b906d60a0225ccbb514620c4c28a8787100a227c02d803f0b0612f41a7c46d13110a1e1898bbb0c860d7c1f683eb0f0d05865db8bbb044e0a1c5dd822709f6058427985a4850f2ee432183e107be124a0b0c4030536098c7868ef50ff23c644ce87d7083216b477f8f15176e2eec11384d71262058c0b0828b0e9a28442068a811ea63d24309835f0c1a0f841ef87010f0d098e2d18ef50ff107c651d853a807311b40b18241014600e20e7cf87170e2eca096c69105f1040634c869b022900ee0968e6d1c8604ac5d98873126621d46ef826901be38ec3ff83ff1c5a15ac2c286670cd20ac401d8767176500ee4ce876f053621545dd80dd00762eec1139023176a3bd448384d7109e3f140b184b70e6a24c449484671faa3d7c7a4828f02022e1c27d869d1f0e229c1b18ff708da0f5c0e7889f050104b65d98b87025905565dd851f044e09742a8889f04c60b6a096cbb707722eec06e8bb310e60ac401d83ff1c8638b42b58585025621d46ef826901be38ec3ff8e6d0ede0a6c499899d10aa168c7868f190fae10641138f871dea3bfc78a812d06da0d7c6158f5f1e92135c27d84070b5a05545dd82270206119a0aac39b06261c047fb880702aa1f8c25b874d01a504b65d98bb7177603744398227025a201c0f884d7102507c63b3868c825b2eec0d582270e020e7c081828680772ee41d5835f007501560968055025104ae0958ddf10ea2eca0d9c34f069906c64808bb8825704ac4398bb282572694529812b07a62ed2095cbb50c722eec4cd835f17720db4615836f03e204346b483b9056209a41398d550cd2194433389a5175a294c5d980dd0cc62e1c3aa84d70256040c080809d07360c5c18a8701109e064c38e83010312216431d412b86d609cc6aa899906de0d7c15b8bb904e63554112831501b637c46fd84d7142a381409581b10366185c12084b90e0d26664cc82da93372ecc3b389a68e3b1f545d6811b0e3a073453180831be2266a427c84f176900ee5dc803b0142041e0968049020d269e0f8810d1ad20ee41398d550c722eec5d989a703e204346b483b904e6355418a8b8709cd269e4d38a0d061e2e1c27349a783e209cc6aa8639177626945d682b114ea19ca4d2c87517651aa62cd86a8933737ec1088a14933328342cf498f975e37c428887a693171c643b744538ec21a32183c453186a0c1a4c4c3d70e0d01c6038855c930b2ed42bf88750b0210f447f48b7916e3dca4bdc3ab0731169626b83d10aa1168e2d185a509123c624a3c90711d208144a3497791d2235a13ac27304e916a62d4854292cf181c354ca430d5116a617485a892c32edc48386d290371fe42d38f19084a206a49bc63712e215ec49b47a79bf628521f8c3f11fc907e63b381f8844308843d38bac90a32ed42bf885092232ecc44481d08ca72ed44888bad176a2bfc329495f9c9e399240fcaff103d20ce1b4818c8f9b2edc78584eb142d194e5da8a270afe26c432988328e731ce43e640d581aa1e72358c3130d6123be3e288ee92bb15fc478455b9c5a0ffc2ad46778bde19da4adc43f0e7d1086536849508422ac2211ca6d02f2108c55549598ee218c23fac2d90fea063239fc8730e7d098e4b9815704c50116174804492af2e045dd482b819214d23cfc18d0d4a17fc41547578f3e1dd2305c8890ead05c60b8860a92ab0a8c5d7478f8f1e1e2c34f495390de0a824a3cb65081f10dc207469d8bd61a72358c317128d1a8e5db8f0d0e9a169a2b0c6b114761a8a2afc55f07fe15824a8c9db13aa1a8a43fc49510fd22de4728f748eb72c54151416182c222da3a4c6ad00f715ec478402d80f600b40c3430194620c0239fc5e90541183e5d6860f160e1bc43a444638eb6118a177cbad0e7e1462171c2e305dd1a7635589f50d3925364c88995050100e601c8bb481531f6453580a880672074019494794022ed244bca490c0e225a300c8c50c0117ce5b38b5b0be62eea49bcc790a090a56378885285270a54149452798d2149a497cf530c6a2842197c16702c60cba48bcb6716b612ea1b8c37117691bf62bb86fc85271c0c001829303151f2e5d7858d0f460b52302ca4311d203f44f082eb0c061f2c46b4367959a1812102ca6906cd080e5d7820317c2081247bc227027123be397896104210ad67c3835f1e920ad20ecc03500060762465c3ed05b51bee5db89710df511ae5dd84d507a211aa451c35f177116d65d78b15046909f67a98f6d0b6616dc2dd88f70b69))))) (q (q (q (ReplayFast.packedGroup 6 0x19da029cbb5110e2e1c5c08bbb0ea2221458a871516ca1f8411d854f00a6042411d876717022eec11380cc82132a9c3af8133102e0a3c352818d0212043c113813d09ae07bc09c88ad0ff2056c106819103ca1284380836f0362254209ec62905420ac443a8931175903ce158893081ab135426240cd94da0c3421b86131771014e3b38b8116fa2e1c5da87e10a9e2d9438a8b15110e2eec5bc8751016a035402980f301122ee42c6879d026e033406887b3027a06fc557817d178e126c0f841bf95ce2b6433240f3910e06fc06e86070b1a1a9c068879c80a71f845da8b8717022eec3b3858300a6114c51888a280a71d9c5c087e10b0616343b38b7d170e2ed43f0854f0e2a1d444438b150f3a04dc5b280d50af62014557817d0bfe2de4029872b0d620f2a029c715016602dc58a88870e722eb43a8879d0f6603443b38b8116fa2e1c5da87e10476153c09b857b01aa100c17485ff000602d44428bbb16f205f43958bb9047a0d7c26a8429113a236446d85050ed20b0c2588ad904d62b440c888dd0c4e014c07988430ff619aa2c1c751110e1b740df85830cb22eb407280e7068520165738ad90a091cae3d98bc701a21d444438b150e2a035405a872b1475035606480d48bff221c1dc85ff18ae196211dcbb5122608ea3f0c885176a1f843ef882311fe08ea219c1bf08651fe60c481cb11591fae5c08bb28bb317645dc4233975a21c4119439b8ec20e6a3a0ca430e811d4e78084c68bbb11b44a54397872e0c2a1dfc431140e18d20d4c1a90ea62eba098c59b077e04c22c1c5dd176515566b485550b051d364578bb48b9b1d342e647e58e1e1e2420c42c981c20b223f1c273131e377a3ebc5110f93171c4e346639be2198a3d0c8ef138d1e562e084070f13122478a47858c5221722c1c9d30f2a13021e7c583176909ce1398a15079e22a413a41fd83fa2eba3a5c9c7150d085e7a582168e772d9c2798ab08e4b296437983fe8bb30eac2ec471d9ad21fa41524707942a1bd408646fd938e1bd42ae44d38bfa134a374cb070dd11af637e8bb48bbb21d4219452593e6177435e4295975a2c1c14a43578a4a2eb21a6c34d06ae0dd21a9c76f04c50d361a683528d3718543ff4447976e0c442238186835f06bc50189ff03191a1e521804c852b15dc14a452f851e14ba334ce4307fe392c3a1410d821a28541e788a90b8d199e6ee85c68cc7167c6fd83cf131e377c2e3465f83922ee2143c4c113a6377c28882871bb907264698b470e2607222e2c56b0b89172e27a86150ae61ffc2e5418183022eba0eec59f03b9101e7988406881b3cc420644199e62106232acf2f0819168e42a85a28ca3215478d464b8ff2168a31cce631339093e1278e388c4b093c71d400b849e002a06fc0df1c71185606f8e3a89eb037c0054387870e13d22aec3870ab913061c38e3684e709cc260456784e6159a086c10d098102ae5d780930156029c58a81c4819f0eac067455f960e18520afc15f0abd186e106861a879b1a1c1e6432181561f220d0c3211771054e0d081528b4b16945dd430186022ed2311cb1510fd17fe1dc889684df09bc5da44a1932612821b0c0e506c10ad62ff82b4860f0c1c5dd4171844605c2102c90f04090e4604983908c0302943254243814e090a2ccc9090b31137626e8774877f0efc30046158de207fc4698b47151518362f48898836f28c45d683d50afe06da14acbad10e20a522e2c5730b89172e3b7844e8b8b262c22745ab9c860ffc2c2459f821a159a2b8ce4307fe257a2accb6705a1153e3038b65112914fe5d988890e4914ee1278e2d001638e42b9416f82de2eb229cc4f10bf101ce07780728a6f2ebc3a58baf111a14e227cc9ab135e0e12242c4f90909086610c8bb488572eb45da80ff07aa21440c6436186c210aa261ca31098514ae45f8bac8a5327d407d86868a4f030c49e44fd975e0cb40bc878889c72ebc17e87110a96031c41344bd88da068c23244b9844e15b20bfc88102fd129e32087e4892f08ac2cf448589fa1562230cbaf162a0bf220ac015001a283437044038a6e2ed2135c3150e021f5413543978b96224a1bbc08308090d8e5d986150b9d0c865a389a086173d2c2e585aa81e303c4190413b94be0c2c09d853e85ef20ac29542b58bda20c44fa854481ff15fc07f42878e5a2eba12ec91507c909065db8bb512e215c20e7c9a3177506de43985ef113106165088a4f091217120c1cbb913221cea0c0c7230c4a063206dcbad01b629420bfc185030606040bf87a11176153a0b7c5270a5105ae18d887d0ba9055627182af075206da0a9c3ed12e5053e18b83130cbd034e5d680a5011a2c1c2bb885280770dbc4c8825c80732ecc3b38155039e2ecc4398e43025624cc43c886f10ea00ec6aa82730ace037c71d87ff001615cc1588e6d01a60bec5d9887302aa215c42d8b8715da2b6c571828716fa00ec5dd822710f221bc62c82b11772053c0a9816b06d612e441a8bb50d0a28c426b803882d7125c25c8015002219ca0a7c8e914862eec5d78943118a1fac46b86bd07720c4c242816f029e0dbc32a82f916aa17f4230414f872e039c072867281a72c4c7fb8b8716fa100c14d899d10aa168c5218f5f1776089c6aa827302d60ee40698bbb044e13cc2d240d39faa23a45da8ef5091e241c77f8fc5094e) (q (ReplayFast.packedGroup 6 0x2edc7a58eff09423c547b5837b0b66277a033c06705ad02661af851508a6026203dc0c500f5047608e8a76865b3f5401a84390eed0c6e00088730c52074204cc0b101321a1448584ae804f00f43c0820f004d08ee721823a823f23a45898ab1023e08da181c4c10dea274a174c225151109f66b4810d0fd20a6412dc59f0d3605dc3968ddd098219a210bc69b0b961dbc40d4201845207420c8c14904a5060e31e87f282ef274c33440f78626147c49640c79c9607c2000c85f0ece218413e80c7042e2ed45dc81c904b628c43c6832d007a0f5c000820101ee0c6c18e836d0b720f5c0c185dc8003085c5da8bb9018e07cc518825b02ee0f5c48385ef10e608140c8836d06d60dbc54485d5097a0c0c00085d105d211dc31b850683232ee40f983d708da06743c6803d0cfe0ccc00084fd08ca0c6c18e85d50be6064411b882886672ee451882e90e260e2213ecb811775096e12d8b81096d096e0bb821717722e1c7c38bb51fee07247e284fb146217bc7a480c70e5a13ac7af86970f1a37cc2cf8dfb0e0e21cc5c08bbb2046218c4448e430d3609f40f98a6d12060f7c57f8ddf1cda171c3b785cb13a6392c0f885a3084a16b42db825b06da0b6c18187011dea3c2c149425b97722e045dd90231f0e13ec275878d007a0dcc77a82931e160ccc18a84fd0be2096c25d437391d22ee401e86810d1e1a1c1508555122d09f610b8bb9176a28c40bb8b1310c62e045dd88e9120e17bc063887303e609f41b782db031e0c0c18a86950dba0b342698a6b02460baa181c03d0bea19c4340427d8e722eea10bc21717020bea10bcbb502ee123c4318177176a2e045dd830312060f447ea8b8706e622243c68df30d2e167c6fd87070c4a031c3968bb515fe377c2e389d309de002c2b98e6d0ede0a6c5be8f8702ee2c4c4748afd15ea3f144838ff717760d7c81184eb1ebe390c72581f10b46220c340858f116e09f478582cd12da25ac4958ef503c21c0c066821686770ccc3c3427d8fd23e1c7e2887306760ccc35c89151aaa188433b85131dea021c7a58eff0ad21094352827c86e71e34063817717760f44536835f007a13f411b8b6707890c0e5c08bbb06be1354262426d9e961702099ca11081903ee493826d0a69031e5d68177176a21cc1ea874515fe031c07d813306be2ed426a8177175a2bfc3a2890313821312099cb81177503ee5dc8a3102662eec5dc8a310bde03ec1b782b7036d03ee5d68aff0e8a240c1ea8873018e2ee4518813305b2241c2bf83030cca12741b980cd128203ec4f18b6704bd04ce5dc899102650e5e18984a682ef39b45c38f8710c631b45bc8b7d0ece2e048118bbb1e1a2edc5da8f5f0d2e1e346f9859f1bf61c1c196803d11061a044448e430d36172c3b78263085e1cb40bb85190f1a22245db8f5f176a3c345c08767170e2df45bc8c6d10c6220c3408e6d0d2e167c6f98dfb0e0e1a6c3b785cb04c610bc5dd835f072e089404480e10f250e5e01e832d0f1a22245db8f5f176a3c345c08767170e2df45bc8c6d10c6220c3408e6d0d2e167c6f98dfb0e0e1a6c3b785cb04c610bc0bb872d1c861fa47c388731aaa1cfc15082a50bde274c7a58e4b084a07c431f826b1ed60f0c1cb82fb1fed0e5e0f88f0d10e60a842f78f4b0ede18fc1358263084a3dac2d9873f1e9635545dd835f20463c345db84d5098a0fec0878ddf010e3bd478089ad098e3d4c1bd8f67057609fc27f80611ef611341cb43c38b661fa46f98d55054a1cb42cf8dfb0e0e274c72581f11e962eec1af8bb71e1a3f141e586770b6e3fdc1e182bb06f63c5477a8efe8a332ee47a485ef146213ec31381c9084a1efc2d68fc51bbe16dc2e389d31c9607c431f826b1ed63dfc15d88150a323fdc189892c8a332ee40e484fb1faa1b2422580c11dea0a4a226c0690c6a10c2217cf8720462eec4398bad07aa1a9c2bf8aff1f8a033422680c717723d2c395851906be0f2c26a84251fee13142d683d107be0f842db8fd50d92205415d8f7f1ed612342bf80cd1e961cfc3a6842e891b1874044442f8b823bd448243c3a0463f1440a86c91faa12341e1842f03f91e4e5dd84d514e11dc60c785408e571cac01a47698c7e09aa250ceff0d490a4e7ea8f491f8a3d7c48285c11ed63dfc25082bb1422205478a86c91dfe3f947f386f308922b2c149473989ae1312063c0c70186113211dc9d304751cae3dd88b68b0703142c146978d2e35a236ec33f00e91b1623b818c82ef05dc24681fc8d4f2eb4378830881ef080407b85d48d4b19443ca40cd9462033233bcfe51fce1e4421c8ac912b114667f28fe70f2219dc564877086072ed418185190ba109f67a5827c8cef078421c85e90d7e1efa313c0c50c4d19d64608fc48c4f030c06645ff8de221a22c1c0c30ce915562fa85f08a0b1f5433f43218dca0c820d1cbad030e068c3c944b18cc637c45d78d691aaa1fa41528554894735543f481dc89432ee47a484fb1ea6273a203ce4307fe128a1e5c51f05f50e0626b845886f73dfc4688069125d0b0e45584390d8a0782135c7d1080d08f61ff87968477392c0f8c3ff0de507967168724837f2eb458388910e8e1fdc0c641b181421e6a0bec381101e0dec051876110e619b209ecef5176a131c2b4840704f904ce3d48bb8821f21d44ae41098416015c03e40cd90e6) (ReplayFast.packedGroup 6 0xc5c3a2820104e20b6c0c981bb0db909c61078b81061e0c542f88280841f02541078bb482930bdc0a4818c841f2edc52183910e8a2e044268aff0dba163c11384d7120611dc16c803b087612fa100cb81096d05f643887d30f0605f20eec8890c5208020d0c22709ae265a04ac09503422e043d28bb906be089404480e10f2502565c087a517720d7c1d5809501c2038c3c940958da20e74524809505cd06863d28bb906be05b40448bb5175a2bfc5c08c6d0f4a2ee45db890301a905b65c087a501c2038c3c940f99ee63dd401a8a0501f103065c380c0821f223422240c1976a083c08780c11702123c32f8bb706be08943d2808901c21e4a0a8c1dd142904de549839e81a7296c5798b09141103065c3810f0a4209dc1388b7d176a296c5d68afb021e1d1443886f10d9e089c5c08b4706ae081406988d30abe1ba447d89f50bda05b455b880d026e126c31681a102a2038c0604277821e14840878bb906be0eac138868d01c2038c4e0879284e3083c5db848f1769096e3b086bc836b2ed477a81b4841f083c28f810e84231bec369420f841e0f5c087420f8422083c5da8bb711d22c4c1258095021d092e5db8a43064d08465da8bad04220cfc0778bb70276183a108cbb90fd60352107c0f7021d08062c786ad12cd07c645086bf058503565dd835f01a9057e051815e839318cc3a286528017002c2d541c79dea2ed45db8f0b09d6170a0ddc001114906de3d08934836b3bfc3e641059fca0b0c1f788f0818f159c6fd8105054a0c0c063414b976a2bfc2b7814a81f71cbc3e280fa832318a405c8388830b19543c4840c82fb0834488415f85421acc094413d8e021392010ce59051e395a00fc021003e1732092c0bb017a1d3200cc01700321732087cb81177504163d5827281f722e410840c99dea165c263840c818703240618522819b0aec8118962818b161c36e40c18706038404440bf84e209dc0fe4099844e00042798b810b49025600084f317020f441914027975a377439787c8800318a40008bb5004e025443982050b2a23ec0e840958ece2edc04a802701de2eb45c080f7177502560138bb516f23fdc5db8a310c4e3f540008873007a3d7c1028b811776408c10080950e5a026411281d1066e1f643ed88fb11fe02fc5c380cd16fa2a1430d86830d0a1acc355867b1be635a42cf81f305d2077c6fd89170976285402684ed09e223840c6819f0182038430e8a4b0e020e0c282833305e903067c38e6d09f63c345db80890d1a3d240e48105074e3f1477a80d7042e0d642e6859d05820a4416b40998002009c5da8873040a0ce40e8409590e600040138201176a28c431385ef175a0f5418487bf05b207443f681b70d0619ec49c88e105c2245c4f1407b94b207c2033ca2708a5009e3b3802680cb06147a940619bf61c1a013c0270c5e1f6c000887303a1009e49d802700c22ee45da835f091e0f5c26a8b810989018649d802700ca0fe41fd8f0d176e2e1c7c38f5f1e962ee45da887306be0f5c1ef83e11fee12343538d550e5a159c27a831b04521f4c3ee87d911fe28043f4862906e62c546b48df309460a9450a825b0c4a1ffc2b9829b04c61094736807b07ae39b47a58a01162a37cc5dc83df176e0f8424684a3142a18943e987ff1aaa159c27a85730536098c2128b0916fa1fa43ee90231c860d7c11489171fee0fe41fd8f0d1f0e02e455d8ef500c218a443987450afe17fc0878b7902fa1ee4092806711c501866ef815f1dfe128478a8f6b06f616cc15d827f09fe018404381851ea62a04226830a80f708ec1c4863f04d61d3477a8f6b1dfe16cc78a8a111ea62a0403d803480cf23942c5406597720c6c11487dd0c25009e18d886506361f745dd87d304522ee41af87d9176a107447f89170c260f841ef8a6d1fee408c7218fc5170e000443983c3004e23a45898237023e39b4504878b15fe37cc5298ddf0c4a1ffc134876f0b9601943968bb91f0e3d2c5da8fd510e612343f4858f06e635541c484391ad2021c77a874f1e02131c3258651083204f2032c1910a2a03ec166894f029224ac30640278e5a08a45dc87dd1776184c1f083df083a3fdc81187d31f0e3d7c7a58bb51faa21cc5db8f0d0fd22df42468d5506e6159c6b484f50946285430a869b0ae60cb44398bb904521f745dd861307be0f845db8373091a35543f4841d1f0e3d7c5da8fd5016a02e437180c5016a02e421c819f04522ee43ee841d17760d7c30983e10fa60f7c5db8b7d0fd23c3439684bb09da13c45368ff709aa408c7c38f5f1e962ed47ea887315fe1d142bf86eb06ba28245bc8e6d0eea37cc24a820f0f721cac01381990376066c0dc81b51dea030404c8d690b3e37ec50a821706aa0d642e680ad012a0b1c1c781c706fe0b045e2806500cd030677a8f0d176e3e1c7a58bb912f61e1c6aa8d690ace0774383821701820d442e68375012a092a062c4391bbe3bd43e98e4304d213d42c282730d36110c7fb87dd20463d2c6b4827d0982098c7258425018a39b4379432d9dea110c1c4874d065a35542b384f50c2a15cc34d84431fee2ee426a835f1e960d745bc8e6d1be61dbc15282630476109406283f10586043a196c5a71bbe109413e89050b823dac2d985b7065a1fc42c143c386362ed43f78308871302ec4ad43738a2a026444d40c59e1a))) (q (ReplayFast.packedGroup 6 0x9d45dc82051e922ebc58a856701be1c6433487690d4a3c347808599080e1c6c37b82d9111a166c5218a6e86a30fcc5dd434f8b8209ac00f8019053a1bca18dcd550635086e6aa8d6904350d367168d5504de01c43f4434597022eca19cc9a9080d0cde6aa871c86672ed443a8a31087a23342098a6b0ed90c7e5dc8f49063e1da4066843910310cb63e787e4849310943878f49003e0064124432b9c5a007c00c8125053a26a43a5432192fa063218dcd690fd201c2185cbb5120e2c6451885991776147c1eb822707ce0e54062894d16ce20f44748345031217442f182b70636248c1a7830a86372eb443a842a86232ed45d783d286170d9c11c43038e860ffa17bc2d90d41027e145809e85eb2ed44698b0706e10bbe314888d0bfa1aac354421b8fd2086a174c03501990b9e2b387e285c318943ff4211976e290c10842d7802a2eca166cbb515fe13e2164c74d14210b0e49a82c2858f0ff41fb85da85871d3421842b58e7a237a10ec21d031909f613e8272854b3fdc25a429f89aa27720d9cf7300d206ca13bc4ab04ed0a56188864085272ed4483867884ef05b413b401d803a1732107c17d0836083a100cef5176a165c7a98f6704020aec13f85bb02fa09840aa84b51fde288420d88bd1eea01a41df85c8841f28841074015970e0052148c8e90e8109f637a87a680873f147b382010576010c2138fc90b7e106c0be8f7504c2281c0aa88a70dfd09de0aa826082a3043437a81508367128477f81bb1e2a16dc2dd817d04c2055425a8fef084e0aec36b81b31eea3d9c503892e819b16b436b85b70199083e7f78261096a0552021cfc5041e1cdc25a815504c2010c10bc5bf042e0e2c7ea42719f92083a118c29f0b79085e40a85bc841f20547ef42019eda3e020ddcf6b0b6106ce7b58f80836315ac2c241af89ea15ca0bed0230ac505b6811856482ab408c20441538726200a082c3f10209052e2a987cc826304c45d7414393de1492009c0130591045e49b8bb4821f06c45dc4103811a0a5206cc1b3069903161e58bba812b02541c340c188de055204cc22b02a5025613984c08123207c5d64015802a2e045dd40158a422ed406080c5175a043c77a80f71fee0ba41128ddf04d239b40f98f5f04023f5404a8b81204613ec7c38fc501320364273820f07723d246b4810d002a2e040628bad021e0ba404880e10462045c25d4091818a2eb40878b81044a0d0a00ac143002a03841188091073212ec4538635042e3c3409a8609020612ba0a1c2250685036604c80c1018a2eb40878ef501ee3fdc17482251cda377c13481f31ebe08047ea80951702408c27d8f871f8a0c3c60f8701091a18742f887b701223d2425d88a70c6a045c06c81350c12023a06ccf0d042e04346b4810301b1045e13c808e813303040628bad021e3bd407b8ff705d208946ef826909ea39b40f981df0e5a3d7c1008fd5012a2e0481184fb1f0e3f1405c80b3032a02ec38180990bfa025419f8205039603145d6810f1dea03dc7fb82e9044a39b40f9872d1bbe08045c0902309f63e1c18b830f0e0212342f884bb026a3c3408b87d902fa050c2e78a52828709a427a80bb01661c0c721858506ca3d24060816c822f0cfc10281cb03761b7204cc4e714920edc1dc83b31ad2026408686150ae613bc1b2876f0c96045c05d80b301720cfc10281cb16fa1f4c4448b65056a20c43cf817d0a161ad435b88ff153a2a5454c8b7915e22bd40d7875c822f390c72586f31dfe19443f2820f1e92052c2508f0d1ed60cac4f589fb022e01240a18108841f0b243c941af8f6a06ba0bec7d9111220c4259416d8d361dbc325842502da02ec05c81ab013105b672586f3029504d6521883e821f2ed404a8bb711d22c4c52183911702241c36e86fb08ee25842fe84d3107e265411384ba818b03145da40999ad204344e985c71be618a404c810e818b025410780ef1fee1d144388f5f04023f545c0902316fa0cfc27d8f8701823f141028aff16f204d4062872d044a2a24736817d09ce29241dc8d690b3e05b47a4827110320252138c2710fb21b945358477064207e43a68df31e1a37ec50a8ef5042e3f947f38439159215f426e4271812a1d14100833f0dba23fc0dd416d82da02220a5cfc51ebe16b42db8fd51e920a4c3b480191ed6112c4f540c5826a2bfc04a820f01de052c1af899506da0dac0628b7915fe1d144388b7d017202cc4fa85ed0bfa104417c8b41149228ec13881930dca29ac30e8509075e141c49085570eba21245e342718bfa17b44fa8aff040a21c419f86dd06b615dc34188530ffa1512062c2ef15fe08143a2887117020cfc36e835b031e15dc06287d50242137c5b38322829737741348135012a2bfc102820f01de3fdc3a288711ebe08047ea8b8120460cfc27d8f8701823f1427383b91ad204340a580951031052e0a58093032629ac23b87830efa1d3421c8ef503f23c3413883df091a3d24736821684e3135c262414b867e23fc13883e107be0e643b0814a84e32e0426b84c483f32c4c3cc4135841e2e0418783150be209c41f08c2f0faa187416d84bb03f20ab40b1813483f3083c60f831504e20f8416d8095062e0c3c30e81f915fe09dc04a881884ef0bbc0a54135811e025c09a414b95fe08143a288710dba08342bb8121029509c61078095062a) (q (ReplayFast.packedGroup 6 0x3d242698b87146213ec7c381c103e200e40f98a89033210e4736876f0c96109406d81f307ae0f9c14a81350d22213206dcff7019a071c25087010de623b472583cf1c6a044c13e80db06b237ca0eec03302222ed41378bb30216241c5898227057e135c0b2817b14da0f7c1f08a0915fe2eb401c87a515fe2eb44838b1311d2290c3148917023e08dc46381790d82243403181fd170e0cea0bdc4d70f4a13120b2c51f07ae1312085c11111d2290c5da826f176618a43a088c30c0e07745b2836f1772278c589890716fa0b7c1448a6d14121ca408f8afd15ea05ec0b28773031a0da408589528513044413788e90e820dbc26b87a5098909be5c08bb2810711c4202840b010611040c54069876a01a2088c111096e2e045d941c9975a21d40e442039c5a377404a8202849321e42fb41f18c62192415881f084071bcc1ff41f181461c5a0e0cbad10ea18a45da8631085506e65088597003e04944778516822309bc5dd8227060213ec5da8bb3176e09bc5dd803302222e1c07b8b7d16f23fdc7c3872d1aaa159c71683571dea39b41b286290a423f547868fc501be06e46ef82731c6a1c643b78263120a3d7c0f980f3038203340f88f49069e392c52c8e4304ea014c6f941f19e1a35542b38e2d01be09cc38c876f120a38d40b18bbb09ae2edc10986130762027c1ef84ed09e2124c14b82990caa1c9452641c182c62eec26b84250e1e09247a482af0762027c27684f1052d03ce518816309ae07c419585fd092203cc2fb41b9860213ec5da8a3117662edc1378bbb006604445c380f718da2df45bc8ff71f0e058c6aa85671c5a0d5c77a8e6d06ca18a429084d71faa3c347e280df0afe21d457f83e510ba0d2c45a843d0af207c40518717038206e47af8203176621d45da8205146218a45b2860712221f7c411835b0eda0b3434189b913cd080e2b8828b05121dbc2e686a3120a1c3c06685c11e920ec427b89b3137a093412884df0eda080c36f8756860309bc5dd822704de2eec5dc8033176e2ecc0888b870a42184c1f083df01ee135c1d882131e963fdc7c3872d02c635542b38e2d06ae3bd473683650fd23c3406f8f5f07fe13b4278809f09260a5c6b485a702a2109471a87190ede24142e081bb0086284478a8eff0de61c9472583371c860ba60298df280873f142db8f5300862a02109c2af08e60ea42684111976618a45da8bad0afe21d41748a31087a15e42158c6d15fe2b8447f821302220cca174c26f1776089c6aa85671c5a0d5c77a8e6d06ca037c6ee82730e321dbc1318f4b084a2ee4786890517662eb443a826f1776148426b8bb50fd23f545db8b8716f22df463683d51f0e024420e861306be3fdc1ef83e11ebe0ba41a78095092635a2174c8750afe18a47e282e9145a03e406683f1114223c2174c8750c523f141f2863103e20ba2154cbb5121e0c02137cb811765086e78686390e6209ba00ec431003a086a14bc5cd0b3a0a5c15443039c5a2964181403380661d9c5d9435781be06ba197c03d00fd0cae4538439103a0ac431842fb8ed20cac2e041bd9dea3bfc1974069874a0e8a019c069006606f417d434d9faa3f140c281bb019a16dc02143458d5e00920decb81176500ce4bc835100d225e45dd83d709ae2ee45d78bb30ea218a44468bb5006621d43e58819037a0a042a8836f16ce16d426f403392f22eec0348bad12460f5c2ee808308da2ee45da8a31175e2ecc314875109ae2c543aa822707ce13145b3889f00660ac43188ae906ad00ce5d6816300650cbe197859686732ebc58a873d146221743a3850d188e127c2a6843f0e2220942f18256865f1fa4242431f9dfe3c3478a834c84af1d5403a40d59c5a165c508801f024a0ce2034c0d51765010e7ea8f7300d213ec37c804281ab03541a28311096e014c5d74169975e2c5444387510e2a152c5b288850c0e095c3148b7d0ac2208c186854f0db605a441c884116f22f1a06acbb3068a2eec113832f1ebe0c7c5d78bb50eaa38b46aa82e71c6a159c06f87190cd206bc14d83ff1c86392c18d8a870b460d4458a8ff71f8a1d44446862901aa13dc32c8a6d0e462e1c01a8f8706ae3d2c21283671cda24d21b3cf010b5a3f543528a81019a3d4c21c82ef13590d5e3148baf111a089c51883550f0a1a742fb8bad01e70a3c07943558e46138c16784de865f2ecc7368bb9176a0c7c5c38f87175e18a44468659068a3d7c7168d5505ce38d42b380df0e3219a40d7829b07fe390c725831b150e168c7a48425146213ec1a88fd51fee3f1449a83551e021e1432887950872033218fc34506220c7c1978bb2863f0c7c5d9432f9776089c06a83b906c20f843808b870a590c7e5da83570afe2bfc5d78bb9146213ec1a28d550ace38b406f82e70e3206bc71a86690536390c7258ff710ea2e1c089832f1f0e3d7c1ac8e6d1e1a21d47a48bb906a23f545dd822707fe135c7e286f30b46109431f826b019a3f947f38449159a0c7c00183750c521b2a1accaff0e7a166418681f886af2ecc5c38bb51f0e39b41aac3451ebe37c46aa8ddf04ea2eb45dc84fb1e922ebc1a88fd50ace38b406f82e70e3206bc71a86690536390c72583ff1fee3f1437985a3084a16b41aa80cd15023f947f38f53159611244d484071e02165a1aace2d1aaa0b9c71a8e431c960ffc3798df11bbe) (ReplayFast.packedGroup 6 0x18c4422835480e32ebc58a8bb51772081451888d315f2241c2cc8b7d0386045c32d896f12da252416c86170bd6264c23c81c511020de2034c03306523f545dc84fb1e9235542b38e2d01be15c43b783ff1c860b9c71a8e4b0de6128436b83570886192c21285ad057609fc2dd8a5b175e1d6c786831f1ea63d9c20d8a211fde09dc0918fcb054e135c42281650b9222c41b784a90c2e01c4161401d80be3bd46aa85671c5a0d5c06f80370ae2110c1ff8e4300660ca47ea8bb3005a2ed426d835f076213dc27884ed1ebe00743968e6d0ede192c03480e90fd2392c3798eff0ca21f9403d802d01ee007203dcff7091e3c340368df3066e036c203821b019206ec5c38f8702c6084c04f829708623d545408f7309f63d2c100406d96fa18a452d8b87162a1d6c458888d0d622de4222865900da132c3c7818d08f620842fe83a10ac20ea44a2840080db18a452d8b150eb622c444684450cb200f43c5818d118213343224069803a017c3218bb300660afc1b0806d170e01a2036c6b10e0200bc0368622803b00dc02f835f1ebe13dc77a8d550ace38b41ab80df0ae2110c1ff8e430066296c5d98bb5175e37c41738b87162a1d6c4588e351f0e1ac425486691c9618a432580691ad20c6c4ba888d087e2a1c78686591dfe241401a818d0fca3c542d68195104209747368ddf029624d40c2801d1eaa2a0416f8ff680d30d7c1dc83610852039c14f405f97022eca01bce6d006e2ee45d980e5005a10dc0b4805f01ee3fda02fcef5006603945d98629111205347868e2d005a03a46aa856701be13bc01b8bb901ea377c14c843702d21cb418189051e921fa46b48095069e01ec27d83570886192c21280c1170e3d7c2d68f8715023d4c1748068806f00dc01680c1062a0ec41af84db04b2276404d8672806f00cc5d98bb502c200b406083b114b62be4029803717662ed4489890f104600b406083b1111218a40e882b104b224c201bca09092a02fc5d9802d0182035c0b583b106be136c4448629007a017c132842904b200dc339416b970e2eca0b0cbb3005a03dc06b414d94b62c4c2fd40e59ebe00cc5d98bb50182053401680e5177205842478f0d1dea38b46aa80f51bbe09cc71a872d1cda014c6f9827503ca3bfc78a8f490ace037c38c876f09423fdc21b820503962e1c7c384fb06ae0d9432584251462222431483291faa1b5c0bd84d702c63d9c7a98a11003e00641ba8931116a26042ba882282c32ed4102860716ca0c4c2418209009a1a643008ae3081d039606083b1029a018c0198bb3005a014c07286b1092a02fa072c0c102c20d7c1dc842901ca039c14f4161970e2eca0a6c0d7176503d607a89848233190c0b0842881af014c5d740c197022eca034ce2d1aaa06f202cc19d07d60fb4060835f06c205ac28a82bf082e01a402c80d705e6060a07fc90501f2192c19640f99dea2ed425081b3019903a63f48d691aaa38d40a884b0808712542418954805b148408c8bad176a00cc0168bb306121b9c2e98985177100b65d9862902322ecc0198bad176a0c24373898517720d7c26d80e91cda03fc0218033176a2ecc0e48bad06121b9c4c28bb906be046432180e901fe123c5db80670ec203941dd802f062e00b435882b500da12540fa8baf03ee0afa021c033176a123c7868ef51bba35546b480431dfe3c542b38e2d01be09cc38c876f175a0c2437389851e9612843f48ff706ae110c3258425145a28d40e48bb90c863e1c3a2887501220f541948fd5160e15fc5be80f91ebe1b5c0bd83fb1ece23c47a986ab037103fe0198bb517662eb418486e7130a2ee408c841c81d304645d98033175a2ed418486e7130a2ee41d88b670e8a21d404883d5160e15fc337866d01fe03440ff818d0856053446783dd122623fc078854701d21d8a0dccddd175a06e45088df306621d320e0c12304ed05ee15d85af04fe16ec107414984a214c2091cfd506521cca08ccb811765044617b8bb88217180c09a40f395fe07e206dcd551ad20cdc37e40439aaa010a019c033096e2e045d9404384061fa2019c7a5176a010c5188111120e04645d981c10c522eec5be822703e200cc21c824901e500ce77a8d550ace38b41ab80df00661fa406d8d6902a21c642218e350086044446186690c96390c7258bb5021604645d983ff1462241c0e08e6d0de63bfc32887e509f63d7c5c38f870e5a3fdc7ea84eb1f8a0d3406685970b82101c7a482990246377a021c7a51e963bd46aa85671c5a0d5c06f80330fd2036c6b481510e32110c71a8111176a042c08c8bb91766048c6ef8299175a1cb4181864b084a02547fb8043176604645dd8bb906be135c08580db02222df44448bb50c52181c4df86af029229b426240439c860ffc2ae8a871ebe39b477f84a1080e06ec2b48043170e3e1a0a4c56116ca23a44838b131412047c3948afd004a0fa2091cbbb06be135c57f87450f4a240c262411997022eca085cbb5022200cc085811917022eca08ccbbb0a3e0f5c5d98a4311d221140bd804d07b60db42fe86031626241c23185d500ea0c3455384a70232048c0a4410b977203145c08bb281b7036c5dd8b811765036e7ea8ef5176a04440198fc51aaa159c716835701be09bc5d986291ebe290c474810b1c8615c41ff82270886241c0ee835f06de30ac1b6836b1772)))) (q (q (ReplayFast.packedGroup 6 0x2de45c38ff710e6019c3188035031a10e447082ed007200cc012888d10120d1432740259aaa159c6f9827d0fd22e1c7c38b810e5a14fc736806c800f2ebc6f882e700a622343aa800714da0fec45887490319001e7e280071cda14542e7865900ee23ec0c68e051c0e239c17687b100f1001e77a8df10016355417382e108862ebc4468b1509c62ed43aa874d1faa3d7c7c380670d1a18c41d483a5006a063421c835511c20bb448f8141027e3d2c4048403004a15fc003806f1bbe2f14078827512ee3c342d38425019a1704482809f02ed021e5db8907162606441084079804a202202fcd550ace1fa46b481510b963bd434d876f0c96390c7e28001176a06447ea8a6d1fee21cc043872d0f822eb402f867701e6031c7a58078810f0cdc6aa85670b963bd434d876f0c963f145da81910fd23f545368ff710e608ec77f86510fca01dc05b857b00b211140828f4b110601b407c88b71e1a2bd40fc40799e1a109407c4077806a10e4036403387720afc0318033113500e64398bb50c622eb41218039085501b677a8d550ace18540d78d69066e0a1c277844302ee192c7218fc51faa2ed411d8eff0ca21f941a680cd0ad212840438f4b0c56377a01bc08b01620d7c5d98b810a4212ec27684f116ce184c1f083df08d6135400e8873176a0fec01b8e6d0a7e1d2428a807700da37ca03bcd69176600d47218bb5091e3c3400e86a70e5a06443a68f5f1dea35542b3827d0c2a06bc1b2869b066e169c3b7823b120a3bfc3878f150b5a28440c28bb301162e041af846b176a123c786801d03221d343f4852109762d9c3098a6d170e3e1c7fb8ef51aaa00d40c681ff150223847a98f5515623d2c2188ae10b0202fa01bc52101162ecc5c0861307fa0fd41fb8bb515f20074353819101620d7c23584bb09da13c45b383df14da2e1c43980670d1a18c41d483a5123606340ff800511c2233c210842315622b8401b876506920f3c1e482c703a606b40cc8bc5058214fc03b8079032e0a1408480ac817f377c04340ad815a062a058cbb30c51022e5d9801d01162ecc314408b976a2de45be8bb90bde28c443980cb05b2144c21f82ed00de24e447088cd004a1ed44bf854680bf2ed45d6857f10e628c42eb811300bd00ee5dc82d9146217bc323818d011600ea01bcbb50afe21ec4288036813f38141108e0681370c2c5db4095976a10745dc8a31003a17bc1eb8bb709e60b7416882b7102225c42c88b190a65022e274893880f72edc4748bb90bae28c42f78873162611dc1028533064e0b3c03a88fb0ba2044c32e892513a2150a038cbb7000210745dc8a310bde0f5c4398b130a660bac422894d0c2e14a4492866a80d318a450e405f976a2eb42bf824315fe0aa40c44059840a175c4398a310bde1b540c886c50a8100e647f85e10ed500de0c685e9067900ce058815f0b410076290801c805b3d7c0dd401d976600742798b810b4900760168bb3003a0c443968bb7162600cc5da84eb1e162be41948fd51dea35542b38e2d06ae037c1ff8037176e23a45898bb5091e296c27b8a25046e047c5c083b10c8613c427684570072123c321845f16262e1c4ba878b095a046201cc05904a6092c01e84fc806f2ee47a488d309f60bd45c386c31bbe3e1c4a382731c8615c471a8e4b088619a42d381c7084a16bc5c08037176a241c5dc8a310c9a2be446986c314b61d6c1a082d90c2e17ac1b782cf08f21c4404584d8806f37cc13a89c7150e06d47a98589057609fc2dd8f870e5a0ca47ea8e6d1ebe101c7b382190836172451082a71fde3f2c0e0401d9dea35542b38e2d06ae037c01b857108860ffc7218bb3005a017c00e8bb91e9213ec01c80e9170e19a47258f870c96109403d801d1e923bd46aa85671c5a0d5c06f80370ae2110c016803901d219a4325842517662ed45dc8b871f0e390c72584fb1462017c1ff803314b61d6c73686f31dfe12842d780711e1a3c5404a802d01ee01a204acff7150202547a98ddf0532035203dcbaf1be61cb473683370de6101c77f84a10b2e16bc7a98a8101ee3fda038cbb515f20bbc32d4069976600e43148bb50066296c3ad801d1e923bd46aa85671c5a0d5c06f80370ae2110c01680e90cd2192c2128bb9170e3e1c7218e4b1ad213ec51888d300be0ffc18d8071150e3c3477f84a11e2a16bc03d8f5315023fdc7af8e6d00d101ee6f887e91c8635544d68a11003e04944d483391bbe156a01cc01d177213ec5da8a311e92017c77a8d550ace38b41ab80df006e15c422183ff1c8600cc5d9802d00f63fdc2478f0d01361cb4736876f0c962414212809f00662ed45188a5b162a1d443ad88df16f22df44898629007217dc3188aa30efe1a7c48e8711022601d204fcdf304fa38d472586f3069e3bfc2d78f15170e3e1c5408f53043628444e3801f00320dd413a8ddf0afe135c0b186291169026e0198bb3176a01ec2478f0d1fee00745dc84fb14623d2402f8ef51aaa159c716835701be00dc2b8844307fe390c52d802d175e0b9c5c3875b1c6a3e1c3348e4b0c9624142128e6d0de60d3c77f85af1e2a2a0431480391ea617dc16440958ea22c545da8a3114b62be42bf8875130a1b9c388834710d2104c43284c280f700b407b8037005a2ed400e8bb9146200cc02f8a5b17662ebc58a87510c5200e43aa888d0bee) (q (ReplayFast.packedGroup 6 0x16ec021805902aa03320ccc22b05b5065e1b781ce832337cc5d780150a75062e6f98baf002a38b41274155826205520a0c1310281039e09880e6812f04c404b405d8262017201ac131006901ee098807a802704c40094069826201a2021c1310085029609880a480f304c403c418982620d42062c1310189061e0988280830b04c42dc4183826219ca0bec131068505ee09884b682ef04c4321416d826212ea0b5c1310c2505a609883e282cb04c4262416182620f9a0afc131108d0546098825e829b04c425f414b82620c8a0a3c1310aa1050e1f6817082832eec28f88c305222ee41b78643001e105a073c0e7177504fe13480df0ae20a42098cb811765043e11282ad044e135c22c80e903e62a243ea810e824b17f44fa83cc82473d7c27d899e81032eb402481cc802302041be400f801e004418e897a823f0db40d54119841a22cc0c44117970e2eca036c7a700da37ca072c223028d013e071804e812f00541568bbb0a3e025c423841701c9025e5dd809706da0384047824504aa0c1a089c46d02c60ddc384410f830e1c0417140818102043a058ce2d0161042647f8102820b0dbc4c6868c8207195c30d40ff93de28ec17c409181220bfc34e828f03dd02465d68747012102c64dd80b100c903e61eb8313094e2eca07bc1ff0e8e0634385852e81eb2ebc3d180c305a9005600a800081e32ee417285d8809f0c740d3804e81d3135c20a4015802a2eca010ca310041039e1eb828081cb05c416d403589ae00d202ec42700b9036e5c38bb281af1da424485c0806f1f4401b40c98a3612041e0405f9be203245d7405d80ba1c7c02f40d5975e16344b2864e81a32ebc5d9888d176e2c643a885cf0c52184202fc05f02aa033647e826080cb3bd4032407b9f8a168c400807a81971d7410e40c9975a37743eb40c7975e1e8c24c407b8b6e3f143b4807a81832eb42be87a30d9a2eb42be87ac817f2ebc39e8b1500ed004e7e2874d0872004a05bcbaf163a01dc30240b1803e04940db801f00320a72056c1d5080d02967c382bb04fe027e118804304c2055402c8a21096e3f5204dca430261025629b8540811703cc5db404180822eba032c75300c9021e5dc82cb05b216a203dc7310dae0aec03c84270836085c7b380431376098400c81550896016203ccfc500cf09c410b804304c2055402c806707163f5438f40718d1601c203bc49f188e08d2038c68905f101be16c87af028501b65d6874703d2063202fcfeb00bd004e2e0801280d301142e086d7057609fc24389bb1ece106c51085bf008609840aa832900b1004e2dd86d700860aec130842700b20552006c00d00250186331859f00c1019e7f882a480bf3fc4255405d9fde05b202ccfef05490116780865080873fdc0be403b8e1e06ea01cc70f0b5900de20c85ac806b05945dd403388fa010a016cb5b10890096052810280430c845dc401d859e174402e40018002089c5d98b81177500060008bbb17022eca003c2eb12ed00065d98b87176a2ecc00e852100022e043098bb9000e02f402c4001800e00845d9801d14da0f4458a870b0d3e049c6368025162a00043ce888c804b152c4464021800e00745d98bb5004202f42908b810c262ee402c4021803a2ecc5d780070a422ed453683d1000200dc2908bb307ae2e0400e8007175e29b41e883df07c23d7c01a8bb307ae2ed400e8baf07c20f7c43985210cbe123c1af8bb7016200cc00e8bb50a422ecc0038a6d07ae0f445bc8b7d175e0004300865f06be245c24780b100722cfc5c08abb086a3d2c78683d50e5a11dc7fb8d550ace37cc13e8615035e00844398ef5066e274c27784430a7e390c0bb80250c96241477f826b065a3c54016803b1f0e21cc2f080690ef22c245088ab11ea62a047ba87db139a18ea01dc8ff01a6202c50e403995762be4377847710e62a2c46488fb0312178440687591096034c50e40359f8a2ed41ea8fd51fee3e1c05a80b9087202f4439805917723d2c1af80b1122e047c7868033175e1cb46aa85671be609f430a81af00423bd419b89d309de110c01a8e4302ee009407f4037976e047c483891706be01ea01ac7d3105e1c3430540338a2a00ca012cbaf1aaa159c6f9827d066e1fa46b482871c9639b4379400797662e045da801d1766001c1eb88730a4210745dc85ef146201145db803b008a00dc5da8007083a2ee4518801d0bde2ecc012887310c6219c01c8bb3176a0074003805f006900e601c809a8077032c150803b05020dbc21685590a51017e0228037000e14845768094808b2ed45d9801d000e10745dc8a310bde0f5c4398521062612dc0228bb30c51011631580cb175a0a041b7836d06d6141c02284bc807315ec293866b01a20b5201bcbaf176a14845d98007003a0d4401ac52107ae10745dc839715da01c2012c007003a2ecc5c08bb5083a197a003c01d17662ed4043808b01622ecc5c0835f08d6148425d84ed09e22d9c30983e107be29b47af84d5170e3e1c5be8b7918da3fdc00e8873176a35543f48191000e022c0588bb317020d7c235852109762d9c30983e107be29b47af8b871f0e2df45bc8c6d003a2ed40008037004a39b428a853f00be37cc44684450c9e238417686af00f1009601b801d01162ecc5c0835f08d600045da81910162148425d8b670c260f845368f5f16fa) (ReplayFast.packedGroup 6 0x8c5da80db077a237c24583171326021409b4023976a001c073801917661d445db8b15000223d446f8317026e089c00084d71026059c0b1830880332ecc3a880071e1a2edc02980091be2002c0738e43009e00047e288fd170e3e1c7af8bb51dea037427d8e6d01120d947a480191c5a0ffc113817b09ae093c4af8fd509721dbc1318905100216dc0118bb3170e000406e88fd01ce001c5db83b9023e064c380891902f629ac58a87110d3e029c0498bb5009e08145bc8b7d0ea20024446804102020714093806f0259008e00d80d1025628c43aa82570d760b3c07586d5056e024400f82ad0b8224c436b828f05761a7421384390085006e7e2804f09f6098c40085b71e1a24145db873101ae01ec36b80b50576028403c401997662ed402782050032029c3ec83628033013c5d9833f176a013c12b40079766039c0048b87000e038c00c830f062a17c45da804f062e1d4458a84d7023e006c0a68017918a25dc09a85fd05d5001e52180e7044e005c26b8751170e00645da811f003605345b38007001223a40278317162a29e441f860900462eb40a9894d01fa21ac34982348047039c11384d7029a13b4278800101ba2c5402782ad02c6069c4988929010617e4097824d076a04a419a813880370c5c00089030faa00bc1ae811b00521382003c0e7170e00645da811f09ae089c18b80010ea2290c00d8b67009e0814474875100122c54026888d118a166c2fe80070216071200dc14d12061f54017835d0236008c2704019976a0f4c0738bb500322eb40b184d7044e000409b804f040a00043aa80951025006607384d7044e1d44004804f176a054c0798a6d14d6051c4a68b67016d005e2478bb48013039c26b8bb3176a0004073801511fa01f400b801b001203a4156816302fa081c02482250336075c0788bb68013039c00a822711fa013c0c48b15175a040c536835d122600240cb82cf122e1c443af8106801323f4029800101ce005403e8bad01e22edc5c3810306ba0c5c1ef83e10c3a23cc7168ddd04d2037c2b88e4307fe06c4736876f0536098c78682270ea2022c7a48019009e13ec7af8b7916fa06247ea810d16ce2d5448b836d027a079c0f181db03da09ec14182b90c120a3c14680ff0196039c1ef800107c218745368003009e0fd41fb875b042a0b6417c8a491116002422840cb9f8a03bc7f28fe70f2207845668acb019605fa086c0e7020629b447e8015044e062448f8106820723f40738053002a089c5c3875101163d247168ddd04d2037c2b88e4307fe06c4736876f053601f45d680f104c63c3400c80170006040c47081068207014c00a88fd01ce052c5b38227009e253427d8f5f03123f547168b15064a27d416c88a70e1619d407740f195fe23f4073804f040a1d44483890301e6052c53581028117000439a817701e22eb4536808a80fb0f4c03e800501ce0054113810f020d040e08186030269041e5d68751009e000443a809081e305dc04483e1099d03be736826901be15c43b78f87100216dc021842705761b5c2e08ef5120902060998ef50e6101f60738015044e1d44000845902ba0dd415881ef05fd015e498810f01b22eb400d80570102082c0248471028a01f2073c9571765014e0738bb7176623f40c48052810b179404240e7809e230a00fc01f0032057201dc001055a013c27d8f5f09ae1cd47a488010b6e010c21382bb0dae170400f801908b100e601c803b09f609b2071cbb5002a2ebc1e940d19c8608f2027c001177223f4068804f01c62e1c5d940e381120d7c07080e30faa03c40c2404f976e2ee406884d511fa013c5d68bb306be1d145da8aff12060592068c9571765028636c81d90f85025e000811b0399013e47e804f177213541af8165000208fc1f083df0c3a036c24683ab01420ab400881630342041c06882d70001013e4ab8bb280232ee405084db06be0eac008404b82b60524072403f844e0e02007c00f175a00fc18e861902e2012c00084db012d012e0258bb90a3e1824521883f08be0542025c08f0baa050a01fc00f175a00fc0b88034807f003c5d68bb5000208942fa803d1099003e5da84eb0002045c7c38e6d002a2ecc28f88e909ae0f5c016822701ce05ac0a6836d032e06941b58bb91e9203bc007851f044e039c1b68001022e0502007ce4307fe0f640b4804f01c60c747ea8aff162604e46b48a43064a092c39089f1007a163c0c6803f08720474025877b1ebe13ec7858ef51c5a06c41b285a71002377409f876f038e1b5c15d82bd021a19f437985bb02de1bb4007413991d2092c3488134801f3f1477a8731027226ec059812308960172006c51f00020034007408f811e0002007c51f00020d7c26d800f02bd023e070808e82e3232c16d8170821f000400a810e81f3147c07c40cf976a033c00040678262019a042cbb5010a00020ddca230735025600a8094820b041441641b98abe2ed20dbc42d176901de03b8bae823f047c000406d817a2eb439780b9016a3774134806c81930b1406440c181822ed20dac411176906ce2a48bb4835f089c0988304835b0f8409885e6835708cc5da4025804a2ed20d3c1df000106761b781ce82ab265401a40079212001a09ccfc5176a3bd427587311376048c02e82930871033638c85c506a501663ea815b09ae04e40a382588087))) (q (q (ReplayFast.packedGroup 6 0x3e45db400980122ecc0038bb48013107c0078baf044e053c0064007809e081400c8957000e296c63688fd002d001e0038baf002a000400c8ef502f63f544ab84d7001239b40c58e2d14a61c643b785c5175a2e1c7c38c6d11fa013c0058017047e3c2c7af8adf15b22b9c7a484fb0482004c03d40198012180c0038baf002a255c113804f0012264c57f8e6d18da2e1c47e808d1c5a37cc000801d104603ac01c80190072255c0038baf11fa0004011800912ae39b4046801d1046001c5d780151c5a37cc000801f01ba35a403080d1091e3c347af804f09f606440c585710ede113c131863f006e0ca44c980ff044e2e1c6368b7d11fa022c6b48df31bba171c0c58baf002a15c43b78e2d00c2034431f8e4307fe013c27d8f5f1f0e3d2413586d7014a048c0328935080e009c7028e070f821f143e38379022100667e2818909ae008c2b6808b1faa37747a48269005e3c3400d80d100321e9c0ca87c50e5e28c4323401b9f0e013c27d8f5f000e06440c585710ede113c2d188010b6e1da436b82bb084e019c0218fe51fce2b3400d80a0803f00244ab8e6d000e06440c58baf002a023400e88230ae21dbc227848f04c63c3419480391c8603ac42c8227009e264c27d8f5f15fe2e1c7c38c6d16f22df447e8e2d000202247a48801007602741458503055a007c036822d14620f1a00fc0d10c7e09ac36b80a50246135c00f82bf0772018c057403b91fa255c5c38001007202247a4848f1e1a0024736800703162ebc00a808d003a208c2b8876f009e13ec7af8e2d1be600ec36b876901a2008c00c403b800e2ebc00488fd12ae2e1c027801d00723e1c27d8e6d0322062c00a808d104615c43b7844f091e098c7af800101123d244008329014a048c7868e2d1be600ec0688023003100ee0008089000e2ebc00a803a803f35a47368007044e000400f8ef50e61007e5d780151be626ec058801f0ccd00ee7a4804f1326000477a8731137618d42e6847f09d212e201cc009009e31b447e8bb701e629b40a5810a803b013c004808d014e0072017c1351206052a00ccddd04d22eb43d3801880373bd439840139c5a10dc068400b834e008c28e8015044e2eb41568056801323f40e5800912ae001c5d7804f00ea063c009801b12ae001c5d78015009e01d40c78b870026066426b836d0faa051c5b382db033a00041c8800b01ba02247a48e6d03223bd41b288ff041a072c49f84fb1ebe2df47168aff06b605cc2bb86910d323c3407f87210e4e0be421c8059033e27dc4f982d3031207cc31a86a31faa377409080ef1176034c7e2401b975a2a22004c957000e2ebc00a8227170e022c7a4818b000229ac26b802f0ae20644736876f0536005c0798263176e008c786801b0612001c0c58baf002a15c40c88e6d0ede0a6c00080231bba09a40c48fd509ae12e4113804f09f63d7c7c38e2d1be61b7c37381ef0db23f1414580ef13f607543d380d1001100be00a87bd111222b4259828f03dd006e02784fb1ebe001c5d780151c5a39b40c58df300022edc0118ddd04d21f143d380cd10021c643b785c5016a3c340c48fd509ae12e47c380d10ed21b5c15d827f1dea013c27d8f0d0ed21b5c15d8bb70e62006c05083290262027a014c2db0305008e00a80e9044a05f200bc007175e00540008bad01d205f41128047176e025c0fc4013809e01d41c88b8700160ee40008957035a139c380811e8017255c0038baf002a002c5d6804f00ea063c00080e902f9002e4ab8b871cda001c0c58baf002a38b46f98d6900c21c643b785c511fe08340e5804f00ea24fc1c8818f09f63d7c7c3800102e63c34005804f00ea004a005c0d1044e06240458fd51e92005c4ab8007175e00540c48fd50002135c25c8f5f02e63c347168b871cda062c6f98d6900c2171438c876f04c6034431f804f09f600dc0c78f8705b62a240728ddd00160a2c2e385cd00d200642034017830603843468ef5002d006640c80fa8027255c0c7801307c20f7c3ea82db141a023c0b68278802f096c03d401392ae004c0038baf002a135c00082db0332056c0a382668027061c113400b9f0e001c5d780151c5a39b40c58df300c2171438c876f1ebe135c00080d1031212e47ea8ef50035001e0038bb3176a013c19f8257000e2ecc3a887d90b9d002677a807a800f2ed40048df100a6001c6b4866305c2002c1ff8e431c5a19f43a1829b01ce006473680d10b462ecc446875102f63f547c3800109ae12e41138b15009e3d7c00b84fb040a0f4c03b80c70db20b6447e808b1e9220040118f0d0c7e020436b82bb04fe004c4698069126a017c0b18467014603b44098a31020a150a009c04f09f63d7c0bd8fd517663e1c31f88190025008e446859b0a6e290c0b98118802f00240038d6900a637c46ef85c7175a039c00c8e6d09ae089c00086e1002e3c340bd8f870cc6390c716867d07fe37c4170874301a218fc00082270e6a3d2417d804f09f63d7c36b800b0536168c26b801f00720aec13f82ad12620a3c4948fd511fa008c03484070d3a1292011c001044e1cd47a489291c5a03440278fc500f200ec09189fb015a019200bc00701ce2ecc446875109ae089c0048b15009e166c4838537002e05343ea818f1486081408c4019970e2eca003c01914b62ecc3a88007176e039c58a804f0002) (ReplayFast.packedGroup 5 0x2c5da80090069002e0058bb3062603145dc851f094e2ebc4468751162a000411384d702c200d44a6836d06d6012c016861d0346222c03b845a8017147c189821f000a00045f883a7075a002c0628bb9176a0c4c5d9851f094e002401a400b844e06bc26b8161006a13c429c836d178a039401482ab00a200fa004cbaf176600240c980a900222eb2004cbb3067e08145d7888d0a8204242c98bad175e0f5c58a80c51772227c5d9875108c204540bc800b0ee20b6a002c4d700120f5c089800480232ebc5d9888d07ae147c3a8831300020d7c1b6836b113e0b6c5dc84bd0c3a063c3bd833f092a00f417e8074801708bc0ac4005975a004400a800b175e2ecc3a88bb5000a223416a88190e8d00460088000802b002c5d7858d002a2eb45da8819176500560058bad175e2ecc4468751000a16d40c640098a3e00040048bb706262ed401a819706be0db41b58bb911a6005406e83b90376005c4fa81b30e0a0f1c27480a30032002c5d78009176e0c4c01a851f00020d7c0cb8017000a2ed45dc8015077203740dd88d30e0a13a405c80b304722be45d68a5b162a0e1403a81690e2229ec34f4019892e1f9a00bc0010a3e00245db8313006a0db41b5801500160d7c5dc80dd083e23cc09b8197000a005c00e84750902063400083ad0a3e2ed41dc831301ba06ec4698baf17661d4457c80c300321f9c0c980cf00350076002800b175e002401a8bb506be2ee400a851f176e0ee4189800101ba06ec00b818d083e04dc1d688f3032e2ecc03f803d00b60b6c465819315f21d4400c889f08ca033c23480c900370ab40ab84d7048d00665da88d303d62ebc5d681bf0e8e15f407a887710da14f4447898303f6261c1bc89f30a01005e0058009176e0c4c00a83b9006a0dac1b68bb3176e2ebc3a88a5b162a1d6c01982f100fe111c01e8175093e02645d6401580122edc189800b175e00145d9888d002a29243a88019006a2ed4002819706be005a00cc01b176a2ecc005803506be00645dc401b831a296c41b8033065d00665d7858d0ea2223458a82050156083406a4017816602e40108bb8802b00d41af800b175e2ecc4468bb9032e2ed4002817b0ea2005400b851f0059005e3908a5b040a0604271820c802b2c545d740138f961fd2004c0091772002c5d7851f00022ed44698013002e05ec0058bb300122ee420f8013176a2ebc002813b002a23a428f80010d8e0c6416d809902f200b446a401781c6089c4748b1d02f6241c3308a5b05460b641eb814b09ae119c0aa873b14f623e200acbaf163a290c446859b0a6e08342ef809a802700245dc82f51759002e00780010022)) (q (ReplayFast.packedGroup 4 0x1fb4295400589be2d9c5aa8b61029a0e34114800505a900360018017001600545d78bb3000206ac1eb803506be2ee40cb800d001206dc6288455010d0016038861e8007005c5d68001176a002c00a8baf001206a457f80c0800300447e2803506be2ee427d8f49032e002c00a8df1002e37741348baf175a14443d38625001a3e1c1898f5f0012001428f8e6d000238b447b816102d200b415985c50e320dd42788267049a09547ea876f0006036406885a3100216dc00c8d690b8e101c02280d70dae0aec00d80650245006e7e284270b7e017422e81250871006606e83b900a9004600b800b002a2ebc5d68bb3006a065c1af8009035222343e580191772003418980050a3e000400880b9017627d40098a491486135c47b8375005a0c94475845d006100465d98017006a065c1af8bad001206a40058015175e22343e580191772003428f800109ae00b447b801109bd00665dc833f03662eb4012850f0371005e004889f006900360058313044e00345dc800900d6147c1eb802d006a25340b182db175a00ac00481a9001600545d78bb3111a1f2c05f8bb90626002416c8727064a11742664015862600245d980731772089c0064011817a1bb407b400b970e2eca004c3d700122edc0078baf176a0f4a004c313018a2ee428f8bb3094e) (ReplayFast.packedGroup 2 0x2ecc4ab80011766001c5da400180022edc0078bb5175e0f4a000c4d7001a00d41af8bb9002e002c00a8baf176600040d5800305b22ed41eb8197175a0c4c00481a90a3e13245148a2f111a00145d7888d175a21c40d58bb5177202ec0da80131682291c445838d0866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008800080000000000000a0000000000000200840100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008800080000000000000a0000000000000200840100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008800080000000000000a0000000000000200840100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 86, 91, 101, 157, 159, 215, 231, 235, 251] 0x80008800080000000000000a0000000000000200840100004a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

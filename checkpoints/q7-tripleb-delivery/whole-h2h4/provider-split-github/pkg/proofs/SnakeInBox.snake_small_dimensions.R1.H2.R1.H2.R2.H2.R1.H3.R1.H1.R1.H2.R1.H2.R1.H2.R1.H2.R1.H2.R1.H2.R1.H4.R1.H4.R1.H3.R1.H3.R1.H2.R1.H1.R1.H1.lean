import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467851)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1b62744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x16629c51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19626c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b1360)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xce595242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x116a2b)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622b45588d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe75c738c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc6d8623e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15229c52889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11018f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4246)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b22644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469853)) (.fork (leaf 0xe619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11620c05803)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc357f23c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3545a875)) (.fork (leaf 0x10f18d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xee19c31827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x114a27)) (.fork (leaf 0x1021f43d875) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c336)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeadce252)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a855)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102139) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4781f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22e454889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x85)) (.fork (leaf 0x17627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10115f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc157b2f4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f636c6985b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0d416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122894)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758e3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1298a2)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2844f897) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1141dd)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x102159) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12222408809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4d82302)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe05b9370)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x123896)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61dc39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x121812)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe65c5250)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227448821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5702e)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d432835) (leaf 0x128649276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc05792f0)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1422741081d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de3ac738e3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc838e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f63ac658ab)) (.fork (leaf 0x108177) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744681d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf21dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1141f5)) (.fork (leaf 0x19e27c4888f) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a824)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1b235462895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xcb58f240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844e891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x87)) (.fork (leaf 0x13e2744d81b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12c8a8)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63b47586b)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e88c)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c436851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x115195) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe9dcc252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1b432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722c454889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe3dc037e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb956b236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1c61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f88e)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcd593242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10c153) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xea1cc32835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d80a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x6604c)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e234467891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xbfd782ee)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x1662ac51883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdcdb224a)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1a433847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1161ed)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xced96242)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc8250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1d638c5586b)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc758723e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1da1c43684d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4346)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6d66234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1422644a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f2fc)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43683d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeb5cf252)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x128820)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd9dac248)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c828)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842f859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11e80c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12681c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe95cb252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35469855)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e43b859) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d22a452889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe3dc024e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e478881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf0dda256)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11f80e)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba24c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd45a1246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe65c5388)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1a233c2884f)) (.fork (leaf 0x14e29451883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdbdb024a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1cc32855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbdd742e6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c48851)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122814)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x129822)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1a432863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d22a453889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe35bf24e)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63bc758ab)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1161f5)) (.fork (leaf 0x19e27c4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b924c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0x123816)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61dc39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12a8a4)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844e891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbcd722e2)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e440879)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xee19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x102a03) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d22c454889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19426845)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc59873)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf1ddc256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69853)) (.fork (leaf 0xe619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc658523e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c4f897)) (.fork (leaf 0x10d1a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10d18f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12781e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc33827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee5d5254)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x118629450))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15629c51883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdc5b124a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf5de4258)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15263fa89fe8a8f150c2a2c36d06d2101a2a1c2ef09c114fe1a58351081514ee7598ec289b7136c676453989b633aa29ac4db19d114ce26d8ce68a63136c672449389262ffa297c49317f914b62498bfa8a57124c5fc452989262fda258c4b117e1149e2588bee8a3f12c45f6451d89622faa28dc4b117d112d625a8bd28a3312d45e84515896a2f3a289c4b51799140625a8bca89ff002c5e144fd89962dc227dc4cb16dd13e62658b6c89ef132c5b544f584622d3a25bc4b7167d13ce25b8b3c897b12f459844cd897a2cba251cb21099a128c58944f1899a2c3a277c9f10f4113b64f8868e89d727c42e544e993ea1672091c9f3024502264f78088808327bc02044e7930e171c38b44e5934a138e3db88e689c30f841e744df8cd619b450744dd9a021ee468144db99c2000467144d9831a27e226bc94913f201544ff44d591a62354204405b93fa0c5402d831c89a727dc36a8a950da512fe5a38b49010f17240438a00896b2f1c20f8bc889632f945f3812193f2048434d89fa895b2f545258bd689433004601849582aa27e2249cbf308462fd213bcbb5176629145c540d781ae2e7a005c00b175e2e7c231800b095e132c5d7827716c22dc45c1800b099608c45d7827717622e5c5cc8b8b16fe2dbc2698b5e88c72dd45208b7684ef2e7c5ab8a3716b1002e26a827709962dcc2578b65097e2d5425b8b45092a124c25084ad0962118c0058ec11d7e2b52005c00b15c5118e2318af0896312c457d44ad895a2c22250c4a11631124e2498b28892b12d459b4277899612bc11884b7097a2e1c5c48b7716e22d845b18b5916a22cfc59884d7094612545888b13161a2c0413b8afe89af2c8431c8b1c89ab132c257823117362e745c584d117062dc45b184d3969e2d1c5188b4889a32e2c5ba8a3d16ed13362668afd08222bfa266c4951601132e5b3842116d112be11884bf16a508c626584cd095e128c24a8b23164a2c745888b13161a2c041188afe899b12f459944cb896e2d0225fc4bf097a12d459a44bf896e2d0a25ecb2b00062cb225bcb39082e2cea25ac493095e2c9a249c4a109262c5a250c4ad09422c1a256c4b1095a2be2258c4b1096a3afc75e8ad2896b002c57044b188c62bba257c49309462c52249c4a109262c12250c4ad09422bda256c4ad095e3af475d8ad0895f002c56f44ad88c62bb2251c493092a2c0a249c4a109262bd2250c4a109463aec75c8ace8947002c56e44a188c62baa24ac49315e612542508eb71d6a2b2a250c00b15b112562318ae68927124c24a8eb91d6e2b3224ac00b15b5124e574846393e62b92005c9ef15ad00260048a93001511160048a91001511060048a8f0015109e0048a8d001510960048a830015001e0048a6b001500160028a1f000d108e0028a1d000d10860028a1b000d000e0028a19000d00060008a170005107e0008a150005105e0008a13000510460008a11000510364fa89f11415102e4f989ef141110264f889f5140d101e4f789f31409100e4f1800a8803278400543fb9376002a1fbc9b900150fbe4db800a87bf255400543c79186002a1e0c7cd000d0ece3e5800687631f2400343a98f8e001a1d3c7c5000d0de63e0800686ef1efc00343758f76001a1b9c79b00050dc63cc800286d71e5c00143358f26002a198c6b1000d0cb63578006864b1ab400343238d56001a188c6a9000d0c263538006860f1a9400343038d46001a170c6a1000d0b7e341800285bb1a0400142db8cfe000a16cc67b00050b5e2f4800685ab179c00342d38bca001a168c5e3000d0b0e2f080068563177c00342ab8b72000a154c5b1000d0a9e2d58006854b16a400342a38b4e001a150c5a5000d0a7e2d18006853b160400142998afe000a14bc57d00050a262bd8002850315e4001427d8aee000a13bc575000508c62b98002845f001c2b880048403001c2b7800483ff001c2b6800483fb001c2b5800483f7001c2b4800483cf001c2b3800483c7000c2b2800083c3000c2b1800083bb000c2b0800083a7000c2af800083a3000c2ae8000839f000c2ad8000839b154400441c98a6200220e1c52f001107062968008837b14ac00441b78a5200220c1c52700110606266800882ff1034004416b881600220b1c2e1000904e616f8004826f0b74002413585b20012099c2d7000904c616a8004825f0b4c002412d85560002095c2a9000104a61538000824f0a94000410f8546000207fc2a1000103e614f800081ef0a5c00440f582720012079c137000903c609a800481df04cc00240ed82620012075c12f000903a6096800481cf04ac00240bd8252001205dc127000902ce07c8000814703d400040a181e6000204fc0f1000102760778000813703b400040998146001204bc0a10009025604f800481270274002407381360012037c099000901b604b800480d70254002406981260012033c06f00010196036800080c701ac000406180ce000202fc06500090176031800480b70184002405980be0012028c05d000900d602d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x213e06281bb0f8d21360f98a4d03ed2116730894b1cc5210e08480f503e920c66ab83531ab11f1e20b836d0f8d20ae6438737191120a66d488691b551ce66438739191104ce4fe831502660c5a413c54507ca0f5240fccc70516331240acc95192e321c6448c7b14ce31ca392c72513f50c6618c89fc901727f418e8a2106311e3e160838c8c4b0b045004195832a27e2308c9851302283a2d5c9871316280416084368b070f4c53b83cc809727fc17383ff009515e6160850d086d13fe4328861141d11a615e8469087513ee4bb880d14010f6e1ed83f907ad13d60a5826704b513464fd85db0af1132e2608143092112d635a86bb08110a2e145878f13f512c62ed864e895f0e7c4348a0086870d0c4ff44ad8d7a1afc20444938822160a118c4670b5504ae059812b080d035e4fd86970e661ca2005c4ad1016124c25884b717c612d427d84f5001608c425784cb17862ecc5e28b7509a2035c5bb8bb50c222d2206bcb4f16c6035c5bb8bb50c4a2d6206bcb7116be2dbc5c28b9701ae2eaa27ac4f516fe13fc13b8b9289f713fc13b84fb172e2eb40058bc49017128460644ad9842307c4058c0f095a3042405c4b717be149c29785198942302a25bc519101613e45d684b709f62e62405cbc109f22e9c5cf8bbf176a291c5d944f9896e2e545c984d1097b128c5bd44b7894613d45c044a389f2202c40a84b7097a20142514815897e2d32405c7cb16b920164028b1b0b362c72402c9ff13f22c7402b8b1a9003334c0038cd48fff343c0028d108feb27f468e82f31a3d1fb66f188bd1bc91fae72b84ab1cb117e62fc8a028fd33a8c2228ea489fb3aac0048eac89f713d45c284fd0f9612bc5b044f589f61fa425f84f48fd31f2c5af47e7842607cc041889b14011f6610189fa845b321c1168c888f9b16844b847cb96ae17745ac47c99aa235946b38d571ab2352c53d8d408f8f01f40384191996209b4659418d8b0e186205ec9f9031a02f40c847c5881a1f0e210840a8f7f000417687be8f830ae41c647bf856e0ab23dec935157624ba357c3eb07c21abc30e44739c6e11cc71c47bb8ffe10323d4c5ef0b0e160a3d3c8170b7e16ea391c1210bba1c8c10147a18bda17bc204479b8fa61f641e7479986ce0d84205472793f6045c3934797940625c456089788417082c4fd47958132024c0f8404b93fe14fc205804b0b391e4e50189a5118e25c2368c6d113ed0ac632982b10f23197c206478581860ffc1e8477b836606d4203477993fa0c7402d843f086e04e4077840a8ed704bc20547698f6e21723b2ca3303e91d8e108810503ed1d6e3e887d708111d6624c8419086d1d4e20984390e8b11a4235840a816302c405a84068e6327fc45e83468563194c158864e8e5f14fc18b472d908a2802393c21104111c76101820701ce1c6e109840a8e0b24fc1608314878f23344964335866a0f1c50746fd83e228b40fa44ab895627f237bc46b020e10f2371cd7f1062360236fc6e30dbe283a373c6e10dce283a2d0c8290b4117e67408e830bf2262450046f392f621741fd886b141d1b6e43a887108191b66286838c8da7293c0c946b78b6625c2016c02d13f91ac646588c908111abe2e28a0086830d044ff46ad987a314a10bcc87042e3222355c6610cc619aa354c9a510421ed4353c85d153e215a352c84d14011a8e42e8aa110b51a8623a8a0c8d3727e40cb8a510ac90b6616d82d88d1f189c31c86208d1339ac2138e6c8d07298412a46819c6e38e448089030819188e3db89a50c4519fe45885688cfb25d455a897a8cf70f4453e83cc8cdb35ec6c844259be210946f9462f9d1a19b2170c62f05c223b233cc9ff09820d02339c81b104a0f322f4c5e91d2d19b62f48e948c2b1854500466b93422664507465b8f5e169a326c25714be094a324c9f70ee21922325c8c7134e1a5c47346498d720c42320c9c913421e2c4f4431193ee1b4418886ce8c5f18bc4fb46358d72274c49a42e185c227da2fbc9a50bed18c62f685ba8c5f0cb419186cc8c4716cc42941258992049230ac39114e20e4a2d4c2d30b5117ee4998ac9126111b671b846d1c7117e6740850f1d0517de3db88528bd33a442208e928607208c26a42e185c20c0c36645e78e161c2420445e58ac225c22d9c8230b65178e4e389e88bc327ec40d857913520ddc39583070819177e3278aa30ca1172e3838703081117263b885f10c3116e64ea88c7126d0aae15584088b6f231c27242d985b21b3a2d9c8210811065e0cb89f88b6327ec3978ab30e4d16be20487b311cd16b630c8aa30c2d0b5616a840c8b5710ec538843c8b530e9c20645a790b62b0c42a45a58ac213922d1c8290e0e17e42dd45a1904e10222cec9ff068a29cc1a045918a9a280c4638934868b0d144ff458f8e02280a29bc4410a6d1606146825c8aff10742728a028afb0bac17284068af710dc21f80ef08d2102a1bbc85306ee21622bcc9fb13521c922bbc41f0df21a2c342457594061be44c389728ae727ec089820a8ae31b6436f85568adf107c34586b50d0915b60d8825c8ad71ed4429456990b62ae442c4567934a20344294565832227e22b1c98713160e322b0c8cf11a210222afc9ff0fb225243f7455d86de214c2adc9a51405155e43188670819154e53287168aa3202c40784088a9f27ec1058a53040d) (ReplayFast.packedGroup 6 0x250c6e247a58f4a25046d847a58a6224fc6cd45318a6224ac6c345318a3a248c6ba451d89e624846af44f389ba24546a444dd89ba13cc28e853119ed137626e8d3289e71e8c279880519711e8e3b587eb19451dae3b287e9191d1d9634887cb18f11a4634887a918c51a4629487a718a914a628d8529187d146e250851b1855128628084a1182d0d861b387fd100e0d843e24631904616f420b86fb0bae18c22e6c8c10b991a264a887a4899327743d1429593ba1a42045c2950115010e26480428947128c4b644cd89462e8c266876b1775140625185010eca2e922fcc6890bf1257e4af85f892cf1a244b349db92be259a4eace351c8d273e7198e46939338d472249c59c6639124e1ce0d1c4126fe7068e1e937b373c29c49bb9b4e36f24dccda51b7926de6d38dba933f36946dd49919af6364a4c7cd7d1b2526366a98d68931735546b449899aaa35aa4bdc52d1a791ffe3ff8d3c89b732b426d4979995e136a488ccaf122125de6428c9892eb320c64c4973990a326a4b8cc5b18d9002e0058c4a92df002c624496d97461402251c96d09462df24b6cb79172113f674d84fc8a5f3a6427e45279d363a7a28cce991d3d02be0578c3289e302bc618400b815e002c61a44b789e23062057c96d0a3214bc29380af096e2f824b6c4f1183925a62788c1a89fb3a7427e45e99d1e17a22fcce7f0bf1259e73e85f890ef39ec43b49659cf221da344ce550d11257e72986888ec739443b149599c9e1d8a379ce4d0de5255e72586f292ab38443f6c9531c0514e66f085388a6b377c29a44259bba10943f68dea884b10946fc49539296254c6eb87ed1bcd254e2128df4929737044a1cdad1283365c49fcd83125735c4491cd5b1243351448ac4dd1a5d14b667e852c8fff33fc296452b99f614aa28fccf90a3d1fd667a851c89bb14c43fa87ff19e6137468247ff8ffe344a3fac7f51a41136e66084da9223330c26d4513997e144a40fccbd0a2513de65d84f6900332dc2794531900a14c44008cb5103e3322400c80119ad201664f87eb99161fa663a87cb98be1ea662887a7987614a6613851b8942304a280cbb9099912863b584a10a52146c5ec8bb70a0112862508c048ed72e843b2cb79171912fe58684be8a772c2c25f44fd8a7613f43f48ea889fb13f4758453b8a761d943f48ea68ecb13f475746898d1239a43f58e5e8d131a2473947638ec6399c3f58e5c8ec71a2473846f38de639943f58e5a8de71a2473745398a721fb46f74539884a37f229ac5350fda37b229ac4251bf514ce29987ed1bd114ce2128df68a5b14b429984dd1a1914ce3ff8d1a8a5b1fd4694452b8a5614b426e8d0a8a5b1ffc68c452b8fea349a28fc51f0a561374684452b8ffe345a28fc7f51a49147628e851f09ba341a28fc7ff1a2914763fa8d2289b7136c28e881f19a114764008cde8a2714e4289881f199d144e4008cdc89ef14d427b881f199913de4008cda89e714cc279881f199513ce4008cd889e313c429680af17ba147a278c4a118111336266852b0a3a144c5ed44cd8942301a25fc4f70f9612fc27984cd09e2201218ec6f314050ab600089fd063a016c3b582ac8e3b12d43ad84090b2e1ea20c6c26904ce09b40c689f689f7144428684fa829f1c744fd40fb883e053c08c80fa8c83099c08581f48c4b262c4c38625087d029e20f8415020203ea038c417014e02440384555882e17b43d34445842204143b2876284f7111413d85548bc710443d445a380020adc20982ac8b23107c0a6811b01f515fe00485e28adb105c31844cf881e15fa259c4170b4511be004864088bf152c2c8445b92762514499420393f6116c22f8202884f09a42b643578966109c2378357099d242630d8a9b0c4105d612a8a5904b104ee211846b022a066c083813a82e727dc0b98a4902e90b6616c89f6814b108405247298e5227ea395c72b13f51b5e36b89f6871b0e34500479d80021e72220c441137d1fbe3f789fe91f711142aa45eb884217aa425c84b1401211e4238a0082470484091469d824227d434e48f580020ab2424c849140116d600185b48ff31fe44ff47f78fee27fa3f8c7f113fd1fce3f989fe91bf107c07d438b871628021c7c38f14010e461c88a00872b0e5450043938726280246cc41700e10c5618a89fc805710440154193832627e2189c31313f90b8e00282e2919f108c09d48cb884e133a0c7c18f13f105e60bc89f68d0b05cc4fb416f82de27da0bbc17713ed0a6e20f8684840b08144fd4207840e27ea003c0070535082610489fa867f0cfc4ff48c5863a27f218dc31b13f90c5e18b89fc8d9b1b344fb46d58daa27da367c6cf13ed230e22289e4868f0d1c4ff433d867a27fa451c975140522664bc8a0290e300244f445bb92e2280a2acc97b140514564bb8a0289f325cc50144bd882e16ea231c0090ab100f601e89fc815f14540578bbd176619945da40af90e213e45cf846309f22e7c43880af097a2e445bc84f70f9612fc27984cd100a13c45858a231619118e5c58b8f08c612f2057cb75015e2dda44acda90db636aa0b8c17113ed223e50189a70e021e5a444c2cf0acd2216372855691031edc2b34089810e022243cc41b080d20164028b1e89f313e45d345f98bf23a1a43bc5f91d0921c627c8ba8897f12fc5a547cb8f962d6a42dc9451269))) (q (q (ReplayFast.packedGroup 6 0x25c60058970928314ec50e84bf1281276e42289da8bf321142fc4967908a259a3b1c8450ec52566422895893872b944e149bf95ca26fa29acae30a6914e65718dd10a712c9e5728e08964b2b94705411d823a237a2fdc287084d11fe23f84ab0bf52c8e0b8805902ed2c860a68151080d2c7e2058745057a10e258ec25b1486097258dc15902b6101a58cc6f50dde27ec1428af11486096a58bc217192905be4fb803b04ea05ba1b0cd5706c23562396c89b0e592b864fe803113d52446643822b19111ffe4fe8351006e0c6a289ca1d15c62b9442289fb18e6085c3f68c91118232ac28989110a561ffc69c898d1a9e19b46b2899f1af226f46c689bf1b4227146db89db1b9617a429a8ae11c1618bc70d89651c5e39044ac4b158a9a274c0ba4b1385da0bc42034b1194020214286838a961f280c38089a90b752c362e98856961709a40ba461594020f9430a4b09976a19945d94b0796ea17d45bb4b058a96150a581c15316030a1412d4aff93ee161c3bb86ce95fb0a1c055825895f712fc29d8c250a512be61a68af7869e283257ac53f05960d1a2c2c5930b0a124a579c10b15e529a62868a6895e700ec254817a95e31bbc37a89fb03960a1412e4aef9a8627fc6b28d6715db20c46a58d2b1a691b8661b8a830dc227da575cd611ac620c4695892095d321147188aa313aa259c4ac86ff8bd225943178ae089471e2437f84a295bf12b4496496f8a9a1e5a005c53b12de2ba46118ae715be002a574c4f100152b9e5418c0e95cb37fc4668e008a772f540868bd6897f2b9425f858d0a752b964fb89fd0a7600fc25f4ae39baa0fd46e94ae19d4213f256fc4b7015d175630285d509792b76055828d14a112e60a584b90921011e05c8a3a805b011c016802a93cb066c4f24adb934e231c4be46098c0a18242044ad988121ac434c856e8ca30e9c1ba885c85530a8c154865085431954150864e95af280c4d488ca953719843318a0e8b9f19742e786588e5b171c39646a595361a92022c02d008a00aa56ac4bb092115b62ea856c95a7054c568c28d0c992b3e25484ab13ee12d42fd4acd8cc21dcc3104acb85722292560c9f900a627e4261811f02a21362452c2cd11e90fd645283f513f922964528a00956b16543344ab1806600aa0b1c163136b0e9420549a39d1626d474446698bb6177a333c6690cce283a167c285059d25364d1894c8763214c1d8885d05861032556c5dd0fb12a9e4d48aa58bb6214a530c26914c12a8e7208e4308da388c7154aa185e20bb40e24a61817229840ba89f886cf0d9c1894a998a1623ea534c08514d106b661b81ad18711cf6643873d19112a4e61287c495231294284c50911f513366208c431506303c3e244a38baa1c9213bc4a304ee1332547c2f105da295a546cd61151734d46a54a89986e1b7461c44e78d1a1ddc2734a83986e068c61c4a23944627fa16bc2d713f52a062ab86a70ad21ebc2e8840c94ff175c2044a7790ce174442c4a739c2e38aa538c5190a5d29b663d8a6b98ba3192534c10b03dd299625a86868e7f321c39f8c88860f1cac1838724929b25342bf4a6385f60bdc2034a61817227f41f483cf05e20bb452b41c5838a071c2034a57837206ec20347f393fe1fcc55b854894a309bc09f8256949f36046c44a4b8572101a50eccef058a33c216bc5d310b20b5c395446788ce2872524c85d0586214a523c27304ca2832343c687053529164d485db09a20c1c39548cb8a2a2b2445141ab8356232a520c40d0aae1eac42f4a3d9b4236da167c15304a500be029802e854f0b3c47a429f854e0a7c32843b193fe1eac42e83b10ff128ee1f283ce946f24ec49e8a0e9463386c517ce2f1c8128b60a989f894471edc4a487f8944312bc2054a1f93b625642f489650a3218bc2974a1d88ca283250dc735081928661478a0c942f0f4c53c83ce942b319463d45c18b8212f216ac5db10b20ddc16a865494271eac2064a1180021022505c557081a1eac42e4a0981720f941e94a0784a6295c12c4a058cb22a7c32949f58cba174432a47bb8932132a3a5c5d709791d262e387770c311d1e15b84068d5f0fa432e86ae8e871d0c3a3874913e91d0e3a187490e961d1c3dd8a0e93eb200c20649f3840a293c10349f18b1624224f7c28504bd27b620a8413080d27ae18b8a6f063527a62e2865d0c391db63b686d38d721d9a0b9c9f7033e00e40b9456593f21b4c2b24879883221e24f3c9a713f5050608584a9058215e45428434816f0ad447a402f805e02dc0a0802a93cb041c0bb49e38f1227ea4f0c9fd00661e3a4efc2b911e9277608c88de82df27dc254810b02de29540b8496d8336067c2054955810a0e323c7c9fd058212a418a450f9402143c500854507c21e3a0abc03102ae00aa4a9c2ff0602101a44ec9fd113a0fd4500437386d60dcc47342c5858a27f24a8cd7f1b11252e7098e268a6738146ec8532928736bc6e149418a62367a49fcd851b3d24ae6c28d98924735746b944dd89ba351a490cd311a8d20066988d4c8feb20043fa4915991a3282460cc8d194d20163488c768fdb318463b47eb98c231f2294c52918a512862508c2e8fd3305461747cb894230a23e2cc1518511ea63d38e3b12aa38923d3c7a512aa38a23d2c7a70f4a254c70347a78fda38523d2c7a50a66252c6ed47a58f4a) (ReplayFast.packedGroup 6 0x7cc5c68041070e0e245b9839b0742082c10389b302420bcc501880d130e231c42e88a30ab2138c3dc86f50a9a27fc58e8ba3013e148c4fe8525024a048c0c4817d03162a441a1800715ed2e5e6e5853497131d6c4ff4387808207cc1c38383074a0e6c1d083811406203417989a510ba1edc4ff8ba304da27f41a78b888aa31544204836b10b91f7e40785d70ad107ce04c8093074201045c683a5157a1f7c3ee87db03e52b660a8857580a600aa136c26b04c228320f9c9fb13fa20241c383830712280c0f98a03101226942eb885883e7102426a857503622e440f98ad904d609b413089f7113617cc25a89a50ab221044c1897f0b5a18742c68ba706361c1454e817f10b6002454d4b8d874a280c2ed804293e7280c55e87dd09aa16ea020c3a5008227ca16fc2df140527ce50185db00850b7e4068987031b1bbc56b4043901a26a442c4041870201b404c838901260e941c18b8d172e2e6c020804305be23644fd89f913e60a143bf820b024226cc2c48a17008e031c20385f5140600044d9880d118e21743d788cb107e21044c381f315b209b40c689f70c3a102425a86870f212ea60638406974f163418a4ba387fa15041eb4ba1901a280a4b7c0b901a916264b7849f918e280a16fc9ff13f227ec142854f041604844a485b71405010e5cd89fb00862364531877f13f1010e4ff89f913e60a142a7820b02422d844d984e30b2e1ac2020c38100da026404983a5172e2364501880d134a21743db89ff0082298c3bf89f880830e941c0838907060e1c04c8093171a2e5c5cd8a03134a203442e87b713fe1aa44638ba900322e841d2838107420e6c1c48383070e01b404c8093171a2e5c5cd8a03134a203442e87b713fe1aa42b488d913f602e452180c707ae17d41fe89f913e60a141058119080e0a9c29185250086010425682df02aa12d4204825b13ee09f41318271141a127c5d1831480832e9c21781f10b8e1be420480410f1e27dc3bb8588974f2e9c204804106292ea650b854d0a96156441f8841130e2e440f98ad904da27dc2d684b50b1a24bc25583148eff27ec1428119041516262c3868f0bc501062c484930082189c56c813f12121dfc58c4ba78df207cc1358261141a27f45d2c34f11892e8e02089fd027e096c138826315f223125d0c06d01322e5c2a789fb050a27e25cecaf911892e6e40785d70ad11396463894909c92e664658a02972f06c44fd4b8d8be62e325cac2870a9d2e4e5068467093a10fa5c8c26903e52e3e3758408971b226c404889313a2280a5c4c49d11892e1e1ff83d891b3031446c4ad984ce07ca375c1dd03a21bac56c4b85937a26fa5c1cd2d1a692da65b4882914012e0602b89f896ff037c5cf4b7d80d201ac0f94b7b9b662de65938dc708492dde61b86e7187106be61b81af187127ce4f989fa96e7024c04c81f2812b043c203406f80de02540f94b71804200644fd8287029d2dbe30e8a950c3d2db63c48766910b30dc61c8a8911092dae44e889b14020e2c16089fc96d336a41d28daa94f70a8c20649439aae29ec6ac4533928614ca5b3ce2b16cb383c70b44cd92d2309461684cd13f122ce4598b639136224a5b0c9ff0f6e157a0bcc9f702f228940bb4b5f87c22802300c60116ee09dc5cf8b0901562e2c28044e39292138a179c2f313f92d7609b840a96b707bc03981f496b327ec638882b16af31ec6484a3192b22c9451847c98f922bba5aac19f02f51cb64c3872c96a726a44fd4b5189aa1f6c3ce471b84221c6a5a7c0b916150c1e4fd82a1060e0b523a0c819103a102239ccc8719121ce43a08a0e969b00c418a4815992e20546388c7a9697096c51c82528397072c2dd40bf817e00aa39ec73d0e7e1032350ce371c7211cc350468593ee09bc342453790d214da397c9fd092e1cba59cc4770816240459c4b49930e2d0a5a3cb251c352d164578852968728041f9808507211c963c487249683015433c4b3f8006102a59ec6f5130e25f259dc53f11891cbe4fe82e90e5d2ce6001840c966f27f41608778946b1ed43ce4a2793f6082451a8204832727e40c98a2703291da613a81ee86b70fcc54e418186b628320bfc17f030228321b8c8af0ed10aae0418390853b0a741b882aa966b35046b18d2d12412cce1f2836f142d1816302874a9663269c2dd47918cba1e422b1c2c10ac52a764fe82c1092e0c52329c653153a195a076c1ef01da07ca2cdc9fd0576231202bc0570b3627fa597c5f50c392cb615e8434829327dc0858033029205c22f2ca03134e179251dc5451475211e211840c8d4b28043528846896f14ec61289f913ee304454184b7185a310250fc845143d257e422895e8f4f2b8c57284bf143a14ec3d349bd95c626f2299cae515c614ca4abc84512ad1e9629d8ae515c612fc50e87a51c591096571842492d314ec4b447f5943a1fd228fca1d0a3d1dae29d84bf0ed6329a295ca1d0a5525ee50e897a89e314ec2784b2b8a7612da250c4bf0a761282057c53b015d14c625f8a1d0a7614c46cc44f38a76287425f84f289bb12fc29d8a1d09b9201629d84bf10091d9629d84bf0ec9147625f853b143a14746b947cb897e14ec3e547a38a7612fc3d14b29897e14ec3b58ca08a5314ec25f85288a3714ec25f851a8a0314ec25f850084ef14ec25f82768d2314ec25f869118f9)) (q (ReplayFast.packedGroup 6 0x219c4e185ad125224342c5840d0d2e0a54475406780ae1ed472484890082019c2fa82d5104a122c1e888bd154d019e2f9804180ae1ed416a88251c92107402b879d058a019c3808ab308fa01042078e4880830b0c02086970c9623ac48c8907123e0cb4481832313860b4426940419c9212244fc8acb037e04b424587910ca622f41d48e49091a1224592879108361e0c3268255051609e413385cf121201044fb43a9940229f445883d108361e0a168c511021610d2161c3a70d510a5619683230da9019e3808e4909120f640338ad313f1019e724840f1c92123438081bf09120f6412a82790dde1934145841d05aa209416189c300ae0b443ce8b2500ce27dc0e98ab30e06122c23e8295058a2e9c53e8a0110661aa214ac29511ce23c4325871f07521e4432a89090c3622f4500887b0cf513b645884e9917a0f4214acb811c92241c48f89490da21b3c18882a3021a13a427682950b3d0f6672482d5025a106c3c143ab83ea2d6c078853e85870b54724812d0586106c3c142c39c92123423e848b09120b5403382d1104a107402b879d125224341ec82c50e0206fc4fb8825156622f41dc83ab10a61a8c3288255174e0b0c13c86d1062229ea1ecc91913a21c040df8b2513ee095433d83d104f228041fa879f081e192c4f4879113e21032168c05716921ee45c080571c92122c24087b30679019e724848d09121c040df826705aa0954096841b0f05015e16a8701037e3924244848d0b96104402b89f704ce0954033887880af172c20882d51c92015c033887880af0f647248489091619cc2e585ef0e0e12d42e587011c9212340df848904aa09a42c3840f0e762804133827907b22acc245890900ae197c2ab85fd13a2258c48c83d10d4a0fd4168840d0f5e0ea41d388e90e3e215a2fecab30b960f6438384b50e023924244848d037e095413c826704d2161c20780570e762804484865f0aae122c59c87070b961c04724848d037e122412a826704d609843268ab30e0625dc2fe4b3987a20fd4168840d0f5e1a9a4bbcad313f11cee3808e49091a06fc244825504ce09ac130864d07b2172c55987070e06122c33d89d10bfa2b4c4fc40579c92122c240841d0d2e0c44271890f120e124c32589f900ae25da2d8c557081a1ebc42e43d985aa1c040df8e49091212341dc825504ce27dc38384b50b960b5438081bf15661c0c7248489091a193412a828b04f2099c2c389f91c922b4c16787a1117a20942ed83770caa1e4433086630b610b5638081bf15661c1c3818e490912122c246841908361e0c3268255051609e413389f707b222f416a83d9117a206c59c881b13a21c04724848d037e122420c841b0f060954133826b04c2193455987070e06172c5a185fc85ab0f3c5a485cb096a161c5a886690f42176c2c9865513f2198433182cf0b620b544068a0107c227f22d8c9f71c921a5c18885b1127624f4483873b0afe283a5a8ce4915a627e25a4c8bd10422ce63da8aa687b3392420c841b0f062ce4724848b0832106c3c1848907b227f41f08a01083a19cc1e689d113862acc38381d30f6a2d4441986a696732ce45a1c7011c921234244864d051a27e22f1c1d30bc516662cc859706792ce62e58e49091a122438081bf15661c1c381848b0c9a09541e6867304c209ac13389d10bf92c9e1f38a0c964b09a405c825495ef0f841eb4af3821210d230fc5c50cba187a567c8b90cd12b2e0618ad28bc712d42f14a338b0e18821c9ca01072628cc1ca4a678fb61f742e549778f720cf22fec5fd13ee12d42c387dd092610441458e49091612042ed871d0b0a1664458885310b227fc4fc889305aa1ee4147889b08460d0c4fe8a010a7e2be404183a50a0a2daa4b9c97712e6321c6448c7f18e6299c63842d18c360b4430c49c3940613e455985588b23040c2c849bf973e2c1c13b49bd937a270a29cc5391385147e29c89be89ef13dc28f44f189e23112057c0af188d270e59289c28a5b2c9470e4425884a36bc6e4452b8a5628742968d3e952314ac69d4a458a5634e2212c425164d14d66e685348f0703145d444c7898e27e213cc2790f0627da4f5c1e311a61d6c162879c93cb280c0df8b30932709a452b825892ab125c567494d8a9609a405c815313dd143e4c3850e85ef0bdc1b48aca919728042868954908f14445a147e98a222d223bfc9e513ed1bc613a8af28dd729144fd42f5892e12a425589f70d721ef20abc2f502ad1b8628889928d67078c3754605903a18122a8c7fd0f32201c423452588f22ce2251c4a313f513be45b894c87e30fc4548429b8de21a2c359829a89d727ac4fe44b3837e12543ae82528713021c2754383858a13ba1c0c6e11871091e4b487e883e716fc2ec84b28317232c501400787020e0c00388bd03e6062c12388b9116227fc1ea82f705f6295a0c5c1f3000e22f41c18389012602640368381117222c44ff8a4311b20f54531818b05be1dfc4fc4523972a27ea0f9c00707060e040f94387850e27ea140c7dd0fb61022103c9a50ab107ce45888b913fe22f41eb82e713f9062e08181f08313129424e8a0c82fb26a428a41258dea13e2091c0c7079d027e14085508083162c2064007971a27ec0d88b8d13f6026403680070a9e0a144fc4007971a27ec003828513f1001e1d2801f0702025c03680990706) (ReplayFast.packedGroup 6 0x26c424549379c4638ac49b496592ca18ba50ec4cb13f1211628884368f53280c4068be28a272f145e385128f4f2f1c57446f397762c1c57d4603978e287a29dcbbb160e2f1430187a6897f2f145dd8b070c06211429d8ae515c6287425f87a90de51e965e28bbb160e180c3d24923978a248a3b5cb0717761daa4c8cbc5132119b65e2866c89432c1c2504531978a2c1c5dd86030a6113765838bbb09b920165838bbb10091d965838bbb0ec91f2e58387ca8f472c1c5dd87a296532c1c5dd8b288a532c1c5dd85288a372c1c28d4277960e09da356cbbb0d591a465dd8b070d2125c65dd897080172eec0058c5b18dd25065e28bbb160e180c4a045e9978e17a2317cbc70c5d2fae5e28d7697d32eec62c4be79776315a5f2cbc51af104e6462805b02721c6a5f1ca0313a6042c240847b118e26942ac8511086d2f864ff88b90b2e1fba5cec7b711e128fe1e78a3f07ad286e1ff80c30799259e5938b9c8a3b1ccc50d443b87ea0c52080c10111bd044608888de838310dc0e0843a89e72eec5e28b0709e6248c5e4851c8dff2f1c4b386fe97bf085c638410593ee04140bc80f103e92f766498c5d0fd92f6e5dd8b070f961ab4573852897b3088c50648c1918213da5e9c9f700762f4a5ebc8c7111d2f5638488d50ce52f4e4fb810102e312a40b84bd1820626b25e7c09700ba2d725e6c53f09d50c4e4fe84a906252f2e08589ac979335044a18d42978f3a244d98e8a978b35b45e28d6d102235ba5e2ca0106de35ba5e1cc8110292d065a089fe9783280c4e988c711312efe1158227081505160a289f8977b04044ee4bbb989a06fc6274b1793f631cc63f8b16977302e41f483ce949b0adc21fc43f149a10ea4dfc71b1099140658389bf0f3a2e2c280479d87d21e725dbc32711892ed62a68558946336dc5184b4d968e38ba3e7c7cf0faa1022222c3f3169907de22281f6976724543fa472f93fa102c01b872e807f163401f89f697630b0446241f78e36102c04181f6975f317410b8c6516ad268e2a589a297130ffc05683d08f3b0ffc05683d48e8310243a0879c8fe72e243f94b5f904a206c4068b5f07a903ee08180fa975b2c1c5cf8b090a352eae38d820a97532c1c280496398ce31ec4b14b9b948a353a518cb971461088629f822115f12e5608481f08a032c242804b8d917a176c2d34b758bb6217a55ec935157a24ca55cc5cb0bce29ec4fd48ef87ae290c1ea48ed91da2ae4477472d858a0b043964469857a11a4526843e81cb03840728b6e964f0f745934b718e3607d23cccd570f3235625b5c4f7192232925a8cd570aa235625a4c0f108152d0e5bc8e16957f2afc2dd4b39850e2c8e0d88b1c95ef041c235843495b727dc133810b0c822c8c0bb8b5b01e21d14596840a8e5b1cb45004ad3820210da049c38d01260e5227bc60309ed1fd630187f4903f180c40f49798c0625e226dc60309b513ce30184f289bb180c26e451d8c06147255fcaaf0ab122ce2f988b295670d4c4624a9587e6280253ec879092e1242064c89101920f3a53dc28504a50306060804f005529ae13382d09473176c45c88809453280c4c3880d11451f266a887c8944f042c1338a5700fa07ba505ca0313ae206c2dd49ef8be21dbc3b349e9821211ac21e41b7992a20544158a6a830706dc0c1843c935b14340f749a3960628e416746e5986e1b9461c498f8f56218c35149779aae201c6ac4963842e324249bce3f1c1e252a292ce371c72240c292491f94ee282a483c005081923ae03f80d491d3155c2d885d30ad121ee10881f4906b07d40f88279010e18623cfc0ef087d1cee0478b708e5708541078a0c8e3f099c4fb411793f6084408b8a268e3327fc1a38a2906851b5637c86fb08111b4e4ff84c300aa0cf2350cb5b1086102a341c6ef15b519d6263847b126919ce50188250b75194628888988c3f187c54a89e88c0f19bc33a86808c0732cc13c8cb0815f02bc6128c2c8a4b38dc2928e38898f131c4a489fe8bfb152c05c867a8b9f176c183459f8516097c32681b113c50a862ed82a085930b2447a44cd8c06181c20441a193fe01541ff833c833b06840ce8a0c891b16fc25e448b90a62afc42a40a588161c6c041806f80de2dcc5be80a4891324dc554892c883b152c0a9825e87d727f41f082c100b50f6605c826f07531a0c12b437387d627f2196c2e715ed0c8e4d6887085ab099c52b825485a306c44f742c385160a14395429593a61e242f886d2832317c43b34057904215aa020ce490912122c24689a30e061bbc3838ab30e02317464e8191037e31344b882d5025a39d44128d6f00ae01043ed875b123a36fc4ff8d4313fa34b459288311716383c207841b1c460dcc3c189f90e421c645ba864d04aa2b2c13f8c7119120a3c1358267173e26fc4ba8c0f161225a426684db15f6091c62b897b0fda02bc632898d122a316463d87f518d2324c4908c7f194a248c40a84f7195234d440f8d4b148a35846a78d7715de362c6bc898f1b1e368c4dd8b85169236fc1e8867b07ba28046bf86a1127e27146dc8b97168e38bc72089670bd229c431789650ec638f47158e1716f202c64148db280cf09a405882548083010402b82d5104a1c040df8ab31c921224246841d164a17d412a827904ce27dc3da879d00ce0fd453e8a010f3e103c3548833106a)))) (q (q (q (ReplayFast.packedGroup 6 0xfa451f4c9f8bb62162628c9ff1a8620c46284bd98a8a2f62033ca5700cd149e29384fc956f216455b88569937261c5014c999b6614d2591c28516450f660a583d8992f2a446a74c8f9b6a14d25cec9a51739146628c852e991b1e0c5354b5996b23052645cd2b17dd314e55b8b0c989b09dc3e24c439a9e301e6b28be897ef36544954bd987c228fa580c13f1601289e6d1893f180d26be37489ee86c7317463287eb18990d764d78bc6844331743b28bb317be2ca210fc72b06c60d720a7c221043e2be2047c08f029d25e66438c89045a2f622b6c1e1039e15b22c8c015001a289a14ac7710529105620a81b90b2114ae4bc852a89b7136c295497b92f225ea5f2c4db12f5149e2f485268a3317a428c499197ca26425f5cbe51b1d2fa65f28d8c89e313c45f440af815e2fa240fccab103d2f9e6218be697bb2fac501437986f227fa55cc1bf15712f566298a029633203c5fb461d902618721c3c6f5070d287650e8a0295d32f545014445888a27f2064c54d0191178e0e785e293d707844f54963837e2c624a6c1b1129916f62de8ae88ceb12ac33a42f788260bda0e6c1cd17b920164b18bdc8feb20143fa4a319b4228c2603cdb71b66301a642c6990e4901c603c8070952f2a5c71c472593f6176c3924c839b6e36546d04c7d858e23d263cc699147117062ec85c086cf00e41b348ed91da23c44d9872294d704fc5354b2996521fd2617cc2f1c6d23e647c8e3898ef27643e9892c98eb1f64035820898df324446041cd839a258a1aec35d0e351dae6ca8d9c89ef1dac27b433193f626c434b88ed06621ca2636c69909a12c8e1338b22890727fc3db848298c7362c6ca8d9c98c336546d04c5f8512102232cc3e50a8a285a2f5c5d10bd50ac63c88659056128be4e28a2e98b71ab43f54be185ce1e1248ac1ff17c1201640282171229316645e858298a727044c1855897d71b545144a7192b2255c5384bc5913617cc5e244b7896e2f9a5e9cd6317d5051e4fb826f028e2f4a0e6cc531921070e0e681c31419306e1f083d4951b2a3460d4bbd827a2ef2629c82b18e51f0e62987f48f5b38dc71c868108f211dc3e143798f5a0de44784a1194221e0a3a1cc870e86322210ecb790a5a1e9c7078e168437321c644821d043614fa62bc52d1c5d315601f861898a7309c48a4ae59a5a27f44ff8d4310622fba4bbcd571ab225dc57248f791ee2a6a619c2e713fd2cd660889f713f230945418c3292872fac4a18b3498a3352c61d4c4f8216129c2858436989b2f7410b8c9082e327dc01d817086f30ecc1bc4c4b8846102a624c8d30b96152426a4c479952207a622c05f16b931066208be6987f0d2c2cd4c1998321fd261ec4a915b530ee6b08bea8d0b00ec3424c359406269c2e5879686bb0d743954c338f8a1ab2618cd891b3917ee05585fa85c70d2c1714c2f95a238e2615c6ad18cd239e3dc88e6985306c43204c278d5a1fb25ebcbd7140521de4ab862f90ee18ba491c92116a2248a610cd371a95307e3f68bb2983b358460dcbeb1b112bae5758bea82f327dc133813f02f11cf654f80050e79306663889fb17162e7c6098b09165224544158c5c97bb319c5ee414993ee099c0a44bdd98e22d6463d8bdc982f36745bd4c15994a13da609cb8b173e2c244024c0d89562af2512ca2513f9302e50186ab153625fc2ac4b278362141410a8640953327f44b38b271531259e4fe82e712cd30265468bea944b2314512831a8f471e8c3fa4c078a3e14d44e28b47145f28bc3014ad188ee11e420540a981862b42027c04f0152055a266c4cd0812165c2494683930e1a0a602c0310055300e4188d2a967b231c4e989a516792fbe490892297c3079c2ab85d10cfd121e4fe83e90629049650189870249120e3ad8be081ef094c07b825488f711ec2f8848308f6121c2fa864d13f213041428bee870f06fc377838704a5300626a87968adb172c2b64bfd811e102a5f8c9990ab127960d889e513f5237e08188de95ab25fc5cc47a98b16197c4844485850a27ea14ac70105291206208871c8197032c18a447b88f606c44fd89f909822b8c4ff447b8f5227dc241847b17e227e223dca03101a1ea44fb848108f612142438483098e27e44638ad5098227fc4d285b70f6e23c41848bfc923f22e448f4bff87c22cda5fec9ff117229dc5fe4bf184f21dc45f84bfd93fe1edc45c85b10b16197c2ca89090fe2201c4054bfb8f5e1a9a586c86716192fe60df870104ce0952546cd4313fe27f4696883115192fde2ec848c97eb0fd444d83d097e71d8c37f4bf189822c0c5f7c9ff15c627ea5f6c0c714ad2f8e0d88b0294e317e443b8a7095d7350c4ff8d371a962baa5e3c8bb10e12efe107820a8a9316fc2b6437986f21522082c2790ee2041254fcc87177e322232cca9f0cb12f161408bbb9162224a51cc9b109c522ce210840c8efb042c422461d93a21f4c459443b887618723b9c77d0ee6283a50ec6ef134e2e623d4ca03090211ec08588450f5206fc0d889fb101a2b5a3d4ca03090611ec2408485143a1ea424184f5050a27e250ec9fb147228744ff4bb7976e0f5a583c27912112bee26e8922952f23e447f8a0e8a9327fc2a48a970ff1098e131827f04b52ba6376856c95cb1ff4206425784fe095a571c7b715c529c62f4862f14e12b8e45c8a1f8bb6) (ReplayFast.packedGroup 6 0x20c0f842ab9402141c1d082aa99c32e043344cd5850e0714129441d84d2107227aca5709e9120e4ff89490905159615c8438845b15940ca804d045924c64638cd4806b065401a84d88d231a444984a5594aa063a66fc12109b12b164ff84c300aa2b143694cdd812631141ca4bab975627ea3f2c7b90fca0cf25d8c9fd092e2ec25b2c5dd0a9d1e9e73a852d16ca1e9a66dc2cd0b4533660298415080d335e6d189bb170a27144ed852712ca25647208e2f168e2e5c3b58db899ab27444a487d3091132e64ff88bd0e6228ac1a2480786a6201c4ff4397800e0e5a30dc9090c42186c04383f507192fee0d8814d02062772439c85917f6215a437c86f10e6283a2eac7070ba9327e4148d80855f0abc1644c8d88160af42bd41cd839a3052251cdb516f10d96458856a86bf0844109821f06be0d9420542918242128a106c11f052208320b9c173081531560cd81130329307e4fe838d062a021c62a4bdf81261de25dfc10b0eb12b1653a833e8d232b14497421d97d236846db899f172e14e46c48d9d1b6608722bac4070afa13365908574844727e409f8222879b25a44fc8c25185a32e21c7cc65162e32040db4073813201cc1c7406585820e5a031c06300ca0f3224cc75b099907365d48969185a31046338691039a12625a1c9fb0f121baa594cc7316512a5e54b8e36968322e42e8885e8ed301e43b442e190f20b82513cbe9136e289a0d6c8b1193d069e61b8c3913f206b40d34b3194061c045984a9d93fa0f8454e4afd8e0216ea543ca0313a2206c3c94a0b940626945054a0783762c2a476c1bf16150d6e1ad89fc911f1e0c0e28a7a8dff220450146ad93fe1edc45c87ee8a1312a44fe44a7894e1422332c53d0a8228322b3c287038a281a220c611088114c613481b115f913de62e89fb18e6085c29844dd98ba27ec639821709b912e662e89fb18e6085c60f4499975225a46168c410f8a1ab41b18c5d0eca13dc5ef88c08367126425c41918032006c00e804a81e722f41ff89f480570be4501802b177e20340d940bf821211ac21c402b8056064466a8a8713fa2334501880d177e26942ac8b431afe383c66c870b0e1206fc2f887710f52335c696888f13f6085c639840f083610645c58ba918ba39d4142854b191a303c5498baf017e22e43db84e3123e22044a4830911d902fe5c58ba912d202bc6348c7f192a25c44b9897b1062207c522898b0cda20342608a87178a106420d87830a96054c4d288291b2a103c71187a91612350c6a78d6517d2368437f8db31b3a36246288d3511821fb43798b9f00aa0ffc3c28ac7168203cc35786a7061a275441b843b017e108c33288790ace037a37fc829136e36dc28f86fe99b32efc66a88cd140626943cb4cd793fa1eb434086af00b51aae4a286aa99ab13044fe8497199506465df8191129a27ea669c6e50f592eee34a806e869301341fc83488f3f042407484348ed3042c3b4435592f20d540c0419990122eea097c79f086d03ce0978b4081d303cc074819899a30d04097c12f0679333e09084d08a3b0ddc28e4229851608a2666c72b13f5332650189a50ab132fe3c4870102f932263c88b6e990f19b44cf435988c2388a0a7c34b06a2053a116c1130815088e0ce81948303321c644822d153e088c1ac818098b32a24372840c943309fc50c414f844a053a5fdc7b90e612efe4e98a029687210441f83e1174e1722563c7b90f6e06824eac55717f61032487c5db13f500ae17c802a8367280c37a8987158d01be38d806f081503ee0d980fa85c3101c3bd80fa8323280c463888e82fb1dc40c8412594061c040be402b997e3324501880d13aa23340928217161e31cc5df8b8b175225a40578c5d18d231fc64a840f134a1e5c3858709001625d470784291c6e388c20d89fd058235fc15b88311052365473a8b090a961e0c5358c0f178a2a4c6df8baf103e14ac5a18cbf13fa2efc6648a03101a2754466840f134a1e5c0a9854b056e106c3c18a6b0be21dc43d482c50822014c01585e70b1a28d43da86a9121e2474170855696872d0c3db8c589687350c4c6866d133e2e145a1854b07fe1e141828b4096872e7c37987ed11822a446a78d6517d236846db86ff1b6636746c48c511a5a34d24eac9fd14de130466546ff8a6a2d1c71789d51c821bfc3b18e3d178a38ac6df8b4298b327ac38e45678ace01940318c589997054c2a58490834f069c2054cc993a6280a661c2111985331e54486e50b61159e2ee808d0ace14fc205804d1961331602683409987084c3974bbf929a32fa141c283177d330607781ec997f27ec14a8a02997b22f41ff83068433086457c4cbb881614fc026834888831104507422982421362112c229044a102a65cca93196f2b9c6204cb593b20a0444948cf87fa0f42037c07f00dd06960d288ce9967175c4294cb18f721edc1a14caf8212102a5abcc6516ae3052265c49b09952a4e1238a9317cd12c63c484b0995b158451a4695842232b2343c6950d0d23e647c8e36995b042437e4cab93a6280a563c515158e13e2648cc91103d32164fd89b11909310e5228c428b071e0c2c14ca996e6102a20eca570839329e6b28990994b2e2c5cf8c131612328e5d9882b0441294605c8a509943030c14684b282ef27dc24c89f704ce05da342c68513ed05de0858176947f)) (q (ReplayFast.packedGroup 6 0x1f6c204841f0f050b1617983b5001227dc3e989ff04f627f42548a01111a21fc443860f091a0b14288877d057a2c644fd871b18510b1642488510a2909ee4fe80391029045e08b8a03111a221c37d8792822f280c44387dd0fb61b544d289f2811f045c0c889fb011e012a136c4a90af108d650185cb0bc9087e6398b091716172430c8c9d0eee317426e84f317a6362c5f58da31b3a26ec6dc851f138a180c7208e2f168e072e29a8db31b6a20a46c0892a837b2994500412790ea19fa058cafd140500260588887024e00244fe8883078a06f43c1841f1406175414040b19406231c443888d016226942ac40b1910e2234058895d0f2502c628889fb110e21fc44681270fb6002405887d313fe27f444183c5076a0bcc30780b9018e03140e58235092e087c28889fd0e5a326c5ef421f843e09b415b82e113f109b623d8ccb13f108d630780b916de1984331851113fa0f141da826d0a2225fc11a82b70f062fec4fc4235878a08d455e84ab146e10dc2bf81030c521e0c44487be84db280467982c1010608d46068778846b12d44fc8bfb0f060a9c659421f940227f467980830582125c5d8859b07d6307c29f871b04f2086e08481f4816302c450141bd8f7e1ee408ec9b1154902c600489fd024e220c1e2888701621754140841f0f061efc3dc8aa6816302c4179888710fe223409387d30fba1f6c0048913120a06fc36a85e7193a06f44ae851113f6085c6398c5d0c0225a40578c6918fe32544ff89fd1062350c696897112ea2f944c680c3173e02e41e283cb077e0ed4307821f19b61e0c081811d046a2d6c0fa8211163e14fc10d84ea843f383c5848b8b123a39244898e23128e25144fc8c25079a2f6c1b1421b805216720dec0b90c1e2dbc2ac87810d5502c60938009017221fc3078b6f0cbe197448d89130fa627fc4fe8883078a221c1da82f30162107c302828081631e0c15b8cf50e96269414086870b621b6c1c94009818e03144f684030172030c43f81270c1e2e7c06280c70c02280c4468883078a221c1e583b5134a21e45b7865d0cbe2d2428886811c462e2c4b48b09094202bc00588cd0fa627fc4fe88311a8634b43ed87dd05e6392410d84ab1276383c73a85bb037e299c36a85e713f631cc62e8c9d042e31a44ba8c7f17ca32544c68c47148a353c6b28991016231cc4fd8e751c1e24f449d84ab0cba197c3408b09119a27fc4fe858d0d8e1b2c5d3870502660c5c61c8c0f058a10c42148a011afe212c1a8834f069a31043798c0b0e362ebc25c800903ea30545728aeb04da362c29b8a27037a36a2058c61904f209ec36286c91872303c62086f3175e0d8c25c8c15001215fc5728aeb051627e46128d8b17d6096c4a08da3164236e44dd80ff0a3e231402d89c506960d3c10f860303ea39040848e2f014a2d1c0588a00843739245b7865d0cbe1a047118969015e002c5848b8b119a27fc4fe88311a8634b455e8635096a125464e85d513f230941e689fb18e62f6c1428c6b162e072c402825b12e625ec6238c1504f226345228d350c321f2462886c30b1a1b044c88beb181e30e43fa8ae51b16368c4dd84eb1cea16ec10d86d518ba25046dc8e0f0a3e27143018e411c5e2d1c29a8db51b2a13da058c0b10a692d264668558902b0d4427544038c0225a4057800b017221fc093860f01862c245cf8b8b018a031c50188cd0fa627fc4fe88311a8634b444683c5110e0f2c1da891d1c9227b47118947128a27e461283cd1c1e2f6c6358c6712e6320440a897b131a26941b1ce7516de197c32e86810fa627fc69689fd0fb61f7417985bb0ab2299c36a85e706c6327440f84b9182a29145728aeb1a6a362c3e489911692260c2018a011b0233cc30c82c1144e020c2c6831b0a7e30d62118894969339d454d8c0b07f6360467848a58a7e0d121cbc195006a2d22093c1270f06107c04383c5076a0a044fe85bf19e50d164ff834514560d1a093c3c5076a33e467d87d30b7e223444183c5110e0bcc67e83bf0796221c1e2888d13f202e42df85c7114a23344f2812701fe388c6a18601079a030c5848b9f171630945ed8c6712d202bc6358c81102a002c4b98363103e14ac62e85c50002021c1da82f30c1e1f7425a89fd1a5a20c4522898d1a9e35944c88e0f0832280c73a8c351c9227ec63982170fda230469a8c5119ee27ec4fe835106961c6c4268279046e1ea464e868109722b946c58cff16d2289c6bf850d072d33fe2058423134a275267bccf7118933f63ee89fd0d620adc5018cf5134a20dc2ac4cfb8fa627fa67cc08719e627f267bc675068d229620982f3114a0adc4fe4cf5854e230e4d2885c8f031e044614cf394020b0436c4cf19b56289a677c2790ee209625dfc50d05722efa5f9ce3d1cea2fca1ecc54b07b133b643c87ba966f2cdc4fe4c5f85b6317a09dc211027528866d58b691441196e384877102fa2e9c343861b0c52197c3c886db0cb51ff64ff87ab0fe21ff44624657838a096a0b9c791081a174432b41058ee204140b94ceb8a96011a59bc825103639244068a01160a143450080c71c92031443c82c1092e0bbc1f08093166d33a64fb8771174e1b3a673c03f062d339657c83408b37280415d859b026e0e4a671ca010582232a532c2b507191a4e58289fc8367103c2a582f90365141e3498a6483e3) (ReplayFast.packedGroup 6 0x2804128824d049208fc11b86490f06151415c8c7d118e26944fc87bb126a131c1168a010a1a042c041807303f108b64fc896d056608b41d5c1210755192608089a502420eac5de89f8875727ec3808724854f083c12682490eae1afc3ae86bd13f20a9c318840900021e0c5de8ccf02010a9e4fc86bd0eba1afc3ab820f022228041268249047e08dc5e580870756220c09082490c1a0a9c26843ab846e09245e58083010e25b40028791049218345a182a78b661d2c5de8a10842b042c28689fd058205e41d58a24841f197c402811114021bd428689fd058227dc14a89fb0ee21ae41288249046e031c1f0820f17f627e2107c7830a8a00044d282a701260e4c2f385870c921b3c36d810d0d4e07d440d8211042a083c1ed8ba303120ab2402c111140227f416089f70d72274c128824d047e201401f83e1153a2e9c004831a900b274c4fb87710c1a1ae43b382950c6618a44fc89fd13f6197c088824d04921924367810d13ba2012004c351069628041f082c1118e1a4433a8009134a19443398093065a102c19480bc900b280416080c707c21e0c2a282a7134a169c46386db0ca20e523b6cbfb10960a4446f45eb8ac21b1a23dc49708f61242159c88312da087e1598c7c843b197443385ea83fb08040fe822f13622752088ca03118e04444fc884513ee0a544fd89d317f61e0c00085e7134a1e5a088cc2513f202e45c58ba912d202bc005811101862e7c58483cd18d625cc501884513ee0a5458b8c0f0de631cc402881f0a5627ec3b8860d0f52274c0638dbf1cea09440e881cf03a6161c38e890913fe350c32e802b0d0239244fe8d2d106229144c68d4f1aca264410e860d047e093405c8a0313a621144fb8295039e031c0e981d10e3a27fc4fe89f900561dc42c389090cba198c33089fb023e130c26c8035043e261c37a876d0f161ae450189d3118e2f044cc88dd146e24d210fc9ff098602e4501884513ee0a544fd811f0ee218343d489d3018a092411f823719b206d416683b9104a26941a2834b13aa22cc5d584230a222df465d421d9c46087427b8a02843b317410b87ed1182365469a8829101a22cc4d28c511a96087470789d51afe2a2441f8841043d211642289fc914f00e45aa48458952042c06280c7049a092445f8845056e101c45389f8917f280c40689d31167280c4638206914f280c4e989dd17ae27ea088ca030c1a204c4eb889b1162002444940fd81fa0442446cc2513f22e2c5848bda910f295c59244cd901a2ccc50040b5816a00c4266488393f20654515819690ff1ae44ec869086cb176c4d8836490a32a2445981a690972fec4f348498e022db240ac2e7119d204640d86c6901f125435c89f9050a09723f2c3d10fab22f450f475992921d6c499427384e623ea396c4090f621d02342c9f7027e1a121cbc895000612e208ac397022a102a38fc4d514051b2e1778cca8d930bbc5dc417b8336041c0bd464f85721d62265c5111131124e6ca882904390d4e15f84af07150c1e4fd85cb13520c1a102c5dd0bb6081219dcaf508150c5e25584970d2108ce4a48b9c82cb269442940a3903622bc3ea86c90146274444940a393a2028a0aec28b050a243c32740a3918e1b244fe87d501460514177889d0f6e22bc4a489390956165c2494145918e252449640a38f6e22bc40d86bf028a22bc3db86bf13fa0a243e4889d118e1f544d2881b0a9605744a486bb0fde1fec4fb89f906a6132c24d8317118a1dec07f871f0e5a1b2c0b282330f06028c19d4145926227dc4fc814513ee2c8c08e89fa8d97094c53d86ca8f930b9c5b0449393fa1fbc3fd849306a6339a3dfc1d3039e1e06463894915bd0cee0ca833b032d1c7e061814503a6073c25684b50e3e16023bdc1bf0b751cfe22c84d88e5b2c7458186cb85162b3c4fd46c983a6074430446c7934a081c55785ba8d8b09a452b825c8d872de45fb8db48c0706fc37a86028d830e0c370868913291ade2988a5b0bf51aae2e988671352203462980428d4325244ff467f8c0e2a5a237c94f08dd19f64fe82ef07d511be45f846e8c6b27f41778a9c8c1f1884302c03f13f9180e13a8a688c03011420345d5940616cc3c941f18a1a07c205fc9e914de02fa2e0c2170e7e27ea27dc4fb140516c61f0839489e313c461b80af165630446078a5d1871166e4fe8a0107c2229a1bdca0110220dea082c76f0209107605c841c845b08b44fc458d90122f1224cc4ad093114a62cd89fc8a0f077428344cd802213320e6c529039915fe0f08cac8907073c241453598aa27e2141c28313f5132e17484ca8a2b203c2e044f98f1226ba27bc80d167913ce5018899158613e226ec67d14050bee17987e4836b0b9466d40fb883603ea017c2fb005d01c60da807086bb1e341ae44b9944236a2246c9fd07c22782103c2071405100e0e981e31406269435b401d803a00640d343cb8046007c0d343bf93f61dec5d54363916a251c23742c589561a42028c34700a20cf208bc10b04ce27943504009822e00244fb89fd04db042c136411793fa1f6c3ee8a01001227dc4468887080627f400489f709521f74501888d110e0d8c00481170fb61f7450189f707960b140df85e714ce27ec1338b0113f10d8e26a83bf06c5100e50185bf0812135420f87830952280c1dfc9a5056e1df42ac43638fba))) (q (q (ReplayFast.packedGroup 6 0x21e44f689d30f261d74384870b058a350c4ff8b8b175225a4057800b079a31ac4b988cd16622c5c4fd86c718e62ebc40f852b116614443a78dbf1cea388c72489fd1a5a29144188d4f131a35944c8803f0d5e0f8418d8a011afe20a45f48e0f136e2e145178b47172e31846db403f93fa21e44e987930eba1c2438582c51a8627fc46686c7116614443a78b3113f636fc5848b9f00e6365445e83d7025a101c04e81ef16b607d404382110a7e13ac01f860f0b5a197418d808880e727b443c89d3119a1b1c45985110f261d544fa831b17162ea44b480af173e0f346358b31162e27ec6398baf103e34b452289fd001625cc295870b0e121d3c3ae8dbf134a39d47118e4913fe350c4188d4f131a35944c880731b2a022c4f6887913a61e4c3aa88cd0d8e22cc28889f5063639245c58ba912d202bc0058b9f079a31ac4b988cd16622c5c4fd8c73175e207c2958d4313fa27fc418898d1a5a29146a78d651322085c62e8dbf1cea388c04f8c7317162ea45cf8969079a319463d80af18d62c5c459800b12e639d4414883f1c1e35fc4468512813f36045f48e0f1b0234b44fe8c5d1c46335c6c48c511a6a230444687ec8117022c4148e0f133e2e145178b47172e36dc6d08be91afe210441c809f0c31022e4fe8a010582022c0438619007e13ac18a834b06a210bc5b8408b94020e345e8854480e72e2c5d48969015e002c1e68c6b12e62c5c4fd8c73175e207c2958d4313fa27fc418898d1a5a29146a78d651322085c62e8dbf1c921a4444684ab0fda230469a8c51011627f410d83eb069601ca045ca011afe124a044c9fd1062317428889fb1cea27b471188791c922e2c0968407013a07bc5ad81f5042214fc1d0883f06f60224045837c874334b44fe8c73175225a41e68c6518f602bc6358b17001625cc5008d8105820dfc5128da9181e383c3798512863738dc292842b16b5085600480c710f2274c05c88cd049a0924306823707920ed41e2881b1162282c4088363166222cc4fe875d0e9e1c2438589fb0a2208542c68281196a33cc3f389ff14020f1c348889f010e0b0410d89f9128a12ac06585b10a7e1dfc3308771010a021c43788c30ad21ed42f385e30b0e1a3a162c75b02890ab6084887a842b252463b420f93fe0b9c452419593ee008c00f89d3119a1dfc4b6842d0cea14d40ca89fb01ce13e43204107820e10d20bec6b902f905c64fb810b02e104064c0899b173100264fe800905ce280c4fe800905e6093412489ff018a0bbc58989d3083e1efc0a288c712921ae44fc89f7041e040410a8121023616ba148c4d70681086e4fe82c1118a2ec416241398956125c49a411180b20c6a004ca03001227fc126824902721f443eb89f90222107c3b684088223044450089d3017200244ff81390fae1f442f3850d117208dc306824d13fa27e410d83e1018e2aec16085450f06277c3dc81bd0126021c0b182f5118a032c156865d0efe154435c87f10c5a1d9a0b1c8d509aa16cc3a54139822228044fe82c1001227fc4e983e1118e0bd418a803f0272058c3848701093227ec000878317f627e20b1c60d022202e44fe800913f204e446380c713a6058c50089d303c227f416083e113fe0bd418a803f118a0fac3a6878913f60a445fd8544852327fc45c8a0107c20e5430d8093026e197c32e862d1896154450987f682c7058c10d876682c7093412486b9095a27dc00081630f05078628884f28273044400480c3018e27f44ff860d03ba073c0f0870b13f216cc45c85d70272278c183421582022ef410782908273073c50083e10b661d2c0438bfb0741016e4fe83f300761e3a004c1111402092411b805b001204e43a886b913f227dc5348bcb010e2cbc1fa821482730444004805b0492183411b80c7017227f44e98a0107c2086c09c808717a20e862a28cf2843728043b8826d13ed04e628688490c1e27ec275834b06a201ce38d821b0149002602d89d302222804128824d047e183437a876f13f201cc4fe82c1054e02e41f083a10d720a544fd83ab022228044fe83e1049a09444fc82a705821dbc37a89d3049208fc0438139177a277408686cf19d200fc00484ea8757183c065800909d50e860888a0113fa0f8405c82c113f21dbc37a805b13a60934124860d13ee12a4065808702c604e2153c497098212420b1c101041e2ef41d54139818e28042a289a50f06231c32887c080e704e4306805b0ede12ac0888a0113fa0b0403980cb010e280416084ab0dea274c46381630866269415342b39402140c1d0838a854f280433983e10719058e31284f28273044450084ab0af227f2065c60f087501ce4fe83f30195016e0888a0100e612ac4fe857900e60a9c4fb893b0cc2198c35c89d3046e09240888a01095617240be878b0272184449e8a0f13f218cc31482950ee204340888a0113fa0b044fd84ab0a1a10fc5fd810903d60acc1fa861300b60e341c5871702c620941f78858856727f42558a010c1a031c05c854507c2307a09cc2a713ee0a544fd8073046e09240888a01095627f4160850d0af210fc08482b3109a0f8409c45c993fa0b0414a89fb0dea14342bc843f02120acc42683e102710ace4fe8087010a020c3bc853f07ea0c6401f85c8854f0444500826d13f908b617b8782841f2ef44f34073854e031c10789d30222) (ReplayFast.packedGroup 6 0x2c3bf87f713fe1efc3bf86c7165602bc2568a030dea0b9c5498501104a32ac3c944ad8f4631ac4bd8bc3162e319c3fc8a0313a61bd41738501104a1f3427c85bd09591fe659a86b91406274c27c47f798ba31a44b9897b071e280c1e48295096d0f264fd8c73042e0f22256c8d309591efe3638b2b015e1fdc3bf86c7165602bc00587bf18ba31a44b9897b071e280c14a84b68fef27ec63987c5042e25ec64a8c7f18d231743df473593f631c441583c8842b1cd410a478b857a202a3bfc6c7165602bc00589ff0efe32745f287a30f8a25cc5498c6904ee31745cf87a513fe0b9c4fc814d0f16280c3778a868d8f27fc17386c68f8b31cc4fd800b042e25d23d1c00b18d625ca0bdc4a902f51b1e3d18a0313a6304435c86c712d202bc00587c518d625cc4bd8b17071e13e462e47e78b662c3a3e6c9d3135219ca3e2c6c707991f064e988c7166106de6358c7f036d1e8e3638969015e303c64e8be50ef227e409f8b228d8f1b1c3d18277173e30445018c2509e2002c3d2829513f631cc10b897512f6325463f8c6918ba1efe50189d1118e20423d2cc9d0f4a2f92363cc2509e2002c4ff8277173e157c2808a03104a15343d18c0f04de30443df829513f631cc10b897512f6231c64a8c7f18d21b1c62e47bf815632742fd8be50ef213c461184d70b011e960558779050e109a3d1cc0f027e27e23c5c5010a8a0b7c500477f801a0bac05a89f88ef331c44fd800b12ea25cc4158c5d18d11db64ff84830eb62524358892c8ecf1edc46144dd8a2213723b2c2811271046e09e8119032d029e08d80a68e9b1d943a64757881e133c1848b9c8ea31f4451a46898e8a2b441194405884230ba1d8c68911510a4e12883b0820b0a4c20281048e9b328c594474b83fe079c474473f94020fcc160838c8e7b24ec42d46fd81ea1bf229dc7a50a7638fa39dc02b140101de03b808d06da071c46c44638a42118a392c021003209a438d807f036221322bfc1e30b6615fa38bc03d00761b3a384c5db1162214a128c2510fdd1b7654189f88db331444a18c3a8d2306fc0d88ad713f51a3e090811b023228e44fd4683810a26b2337c8251405198e46987bc89c3004c006854509c1196e61d8bd31792248232ac01d0dca1cf2324ca0107e6338a323ca95037910de15b84368067101c01985748a931c1c2a4463393622dd2316c5db10a901f6500807d0db118961ce8399033918664e886828c27152c592460d935217262e585ba8b8b2d4c3cb45b194aa13622d7c4590fb115e66a189ff08a226346018a44852319d41484573827e02a2240c8d309aa2354240441d851a10722afc3e905ce2e222a8c13f0b0114d64ce8ad48a27152c56544d7918e279224dc0e111d504ce4fe803b09360fa4177813286070e3c623411393f204fc089418b8a22132c181818a898b2c8453d44b190ce2d0224cc9a70dde231c35987cc892730d425c407380e636a2248c7b7168911be25486b913ed11a632186470abd11464c4898b1792353a21dcba90f8910ce1658a9e885b20245b14429985a3102200c4291c6d0e263ee85e285a70b4c1c443f7836209a412c43ef88d21c6a1e4cc7f19290f1e337840c876b112c22884d887571b9442843a193a61d74385870905890df662e82170f45066e226873e8227044c0cd888286f71b1c501408b9a862a446a7898915de19b45f48da113762e144e28db7172e2d1c7178e4112b217e428c862f12ae38f47158e1716f236cc0458d9c863719d41a042a58e7627ea14dc9d31405094615287f8849b176c4588376849320a4527423f903a32ca0d1c1a30dba27da11bc9ff0a7e130c662833a843b14fc1658342842b171410e419582f2067c4fb4105898a118a079ca030e12282a074ca030e162a1a04fc663115a1952045cd35011502764d5878b128e2f1a045cc511b1100260048a02811308442b9407390de36aa01fc34b06a20292004c0c500122334128824d0492183411b80c70172030c43c89ed13a6085401f88251046208440684ad140201cc11987bd08de05143eb82c507be12ac17985e70a1a107c4fc89fd09e61e0c1f082c107ee10040de88c501260e5454d8087026e0222039c2370c1a08fc12482510012031c05c80c3042a00fc43c89ed1c4609340394089820a032a039c9ff101a28044108823095a20944e98e49119a27f417383e107e20b0419683db174622f404489ff101a280441289fd065a22f417383e117460f6c16083f11042208c2568dbf134a274c73a88cd0116203450089fd13fe20c46968d431b022e2c5d48969015e002c1e68c6b12e61d5437a870101e631744fd8c73162e085c2868baf12f60c6c40f898d148a19b46a78d6517d2383c039408b89e61944049808b13f228044fe82c107c20e3438981eb013a12a42558afe813b28044fe82c107c2024c19682e707d614a44628bb7086a102c19480e8811727f4160808b13fa0b040a7821b118a0a5c24e84b11999022e0fa842f02122cea044c5b30bce143464284f3071a024c1ca8087011227f44e988cd085e12a424e84ab0cea04e44fb872b10b6251c3b8817d03ea26144c0829b153608a4307832909d502264fc89fd05820f8417389d3119a196c46281950a7d01ce5cf8cd71b12314469a88c1111a1fb201fc87913a61e4c3ae87090e160b144ff89fd05ce)) (q (ReplayFast.packedGroup 6 0x26264eb8a028c231844501432f865e272a0c5c54d0315207655589888b9317245014499903a280a17ec499140505ee09f817a8237046c4fc40d387ea034a05bc369016d00b617e802c8de7191437940b5801a02d2322c2470c8901de500809300ee292a4e5c3270cea202a4ddca03118e274c37a89a509ee19cc32489fc91cb2c4c16444bb88fa10d21bcc40f09761b2a128c25106f21032471c8e311ca1a9a4d7c28504110c5e17a83170fae1ac24d5c2bf034d12862508c40863f12a418f499d845e30ea4cdc53f15f2020415941938c4a064a4ccc6e71105241e0468baa8cff08bc249467185ce306a303c67f0ce2181a460c0090a851b2e24b86ca8ec323045d945eb8c5a30b448387cb0ec217aa3a1c7431765086610c853e8bb32a2437285d8831f1e8c0c787be890f0bb4243404980921a6a243c03b09520adc243436786ce27f202dc2f300b5265653186008db334dc6a586d882f709bc01d817a9323008c0108798845f079c0fd88d28403080411788d29317006400d8798925b34b44a04907996e091a2ecc907034d0c4e4fe803b07e60b0402d8a75062512464d885d90921246e50189a51451214632d8d88902330b440844e398e6246c4fd43098f6e2524478830909c51d863228ae718551d764fe82e706a221422eaca03118e31e42ea41118eba1d84496405f80be04422f5cc7b1225169650185eb0b4a0b6c2d949898d7a17524becd81180d25de00b801516262f62350cc3b0f7d19f64fe867d0d420faa4bac2ef0d411f9e26a87e6816f0bb405b416987d62d74512416182d205840cb49699b520e8c6d5495d803a334a4a0cd3512810cfe4fd8d2d17360cfc4898d3490f7252443d491b9856246a4abcc2b18b50e7e1cf81a6929f21bc501494585f233b24a1ca890fe925063bf833e927b20c462146a185e60b9c350892c9273002464e447d919a11f425587bc9267125c255846f125d019628680649263033c068884c924320344be47c393f631c43778a6c8cef27ec63982170f85181e30386810cee2a5a3e0cc0715da1f0248ec21716ad246e63d8913842e2daa18fc2c1063d243e36c89fc878b0f146df47358e6a31741c747799a6a1de2438c947135621c2415c82b140124165518a7091f722e455347b38f66208408ec8b9023923ce34b890311e523ae69b880091d30a2c3c4825291bf1e0c46eca190c9920f641e8382854322c43058789054103d607a8cc08647272c4a3832284b3097452d82588593101c2a282c891ab27ec5fe8baa91a725dc4fe883113fd1e663cc89fc919f329c0c787a4919327f4205853f10a30fa4428444585820bc4222437f9b5212e41bf821184222e52460c3ab184d0cfe60387c1031f2f246a54059868629e419f402980b200a40c748bf975617740b2483f9afe20fc6c048a9816a101a3c5c9fd06961e2a18cc9fd06960af418c40d384f2034c2c585ac914b0be42608cca805b056c01643ef84261d141f7488d963a2fb4326487b8eb61222439c2e713f921be4e98bd6848f091c5f38c250875216e061828d04a51bde37b8c8c8b6316c44fc48538d7205bc4fc4851806e13aa425cac1080d17264d385c890931dd4507484598b62dac3ab82170fd520ae1f288ca903f2cac363862d181e2e7c5c582750aa1205e5cf8816903b16cc103481796121f2a408cc4115ce09da335c1c5101d1846308866b113120266138ae70dd9201609f8b228ff3131c26089348fef1d4458b47ed9172122a248c81d09211fae6388c2685c70af417147cd887a29bc21c47c593f631cc10b8c7b192109de13b8be7184a313236ec64518561b7460741b792e206da181c72d0ea225cc58b830289431b1c25047c19ace2fa23dfcd6717d51e966b389908f4735945f54451952211423bfca911aa11dee52284508ef329146a8475799263052278c4f118d1002e278800a815f02bc6344751815e31aa396c0af00151bce37987ea8ddb1bcc3f646458de6319a123cba9048d18b65d4896884ef09dc123449993a2126219dc33b13fd045608a89f88c3323343ab460d8c1a280a2f5c5eb140516f645e862c854f0ba4153435386a628022bfc7cf0e59155655b88728a9323243a8453590261862283c5351405022604489fa899b30fc4fe42eb903613320aec28d02b902d617580b483c7078c283413d8f82280a053c13d014d074e0e9857e8a2b2afc50144db902e152211fc8b1047d02764e6809c896f23343bd448383a2120a256c6ed0a290f362e98858836f25cc0db4303988e136a0dbc30309b505f60be8c11165602bc2aa817d079a2f944bd84ad18222cac05789f7017227e425b8a6b18e206da2aac7c512f62c5c6088b2b015e12dc63544ad993a27dc137824f02e10f360be8c11165602bc25b87a282fb05f461284f082fb002c3bc84ad18ba05f462e85bd17ca327435c8a0313a613e20bec7c517ca25ec64e83c918d6280c4e986f5079a09dc5cf877f0dea05f432289870aaa1204279477f8c9220943c9477998d225cc5f2897b193a0f2414a8a028a031f5c28046e98062054417880c08d8f09dc4b445e39402151432442d186d22c8416845bd98ba1e8c3bc85bd14061ba44e9878902f916f62de87a513f205440a682df1402151432445bd836209a45cf8277152627e46078285027e2c72280c5970bc512b63638b2b015e) (ReplayFast.packedGroup 6 0x19320cfce17033d07c64e884d682f7388c7078d95105218bc0bd41e19c1e3654414899f147a36745c28b9716f61d8a0e7ce370a4a10ac0e3c21303e1070e0418064814b0ab405241a589aa183202dce4100b5067e4b8852d13bd05ee4958b8516f614cc4e78e17126e24120a3c529195d03f65bd84a316d2248c495407d94020db403e40b38c5e360402389cd1b1228f461d898b092502064e9879280f7240c4dc40479b2a18bc6ce872d139900be4dd802f010204fc591402f8102280c02389fb05be269c46380b30dde19cc4fd8a01005e02e42ed808510560ae403d40b3808e0204525802f017227ec16f8a01140609bc2a68b150372196203dca0313521bbc4dd826f027e1b1403d8737058501ee08584fb14ae07e2023c9ff13f601ec02389fc80b725945f940479406231c02389870a6a02cc50e854d104a2ee2023c0810076252450189a7118e1bbc50083f3008e22643398511108e158c1c2850902f6016c18f8cdd0d0a122438280fd19d5011e501854d13a2011c4128a20823b067c024c28d009101ee4ff8a03023a27ec46389a70dde22640598a010ce625244fe83e505e60bbc2b1848900f6051c589411d940627ec37789bb01021534528828b13f631b44ff8a21090616ca059c9870dde269c4904081940602cc4c38081119a26ec4d2891b101a06fc5da80b91615033622985ae816702cc04088cd14060dec412864913f902ce4dd854d01720334059828507ed03364dd811d050a02e42a683f6816728044dd8a0313a202e42a68b3307ca285c4d28081119a0db40968b2111da228c288825713ee27ec4fe82c105ce205445481a50cf602cc25587050bb622f458a88c504e6033442c83a315f106964dd83e50172285c1b68081025a2c84599855f05ce22a433d80b3117a0a7c5a5411d9406274405c89ff140215344fb89fb0d66047208acc75022a08220c4c3fd0a82118a0b5caf904320692097c44513f904362a5854d091103f650189d105fa1acc4a481cf0d761d9206bc6d913f9020650188c7137602e452289f7140602040068013002a105c06b89fd07d203f44fd8285038e223c12e89a30a820994525837b101a20944108a01096a01ec16089750a1e1cfc30a882709e6140c0b586f9038606245d2876c81fb280c37782df135213cc3398a0100f6158a06bc081137602e42a68a06810326ec05c8a4513ee280c52589a5010226ec05c8a45025e0a1421340818a2a203441288231042280425a83e501ae0a140408a01058a107c37c89fd05822c4c58289b2810327fc50b854b0a8214f44fe82c112ea02d4338832f01fa0fe43ae89fd0a82280c4d28515101a28041f28825017202dc10f83210666202c24e80bd0816020404982b303c2291c57840fd8e1a071407e825d13ba09e4132810d133613ac40584ab0e2d035e50189a50a2a203450083e51042208c25a8825149602e44fd86ef0d6614345c784f31302261416289ff142e152c39e89fd05820b9c3f4879d0ce2289c45e892f08be176c14e8297128e035c32984df0cce1b6c20687af17190b1634982c48b5736745a68a3d193104be4dd80b9148a280c2a688ed123628041f28a4b13f604bc4fb89fb0d6626ec05c8a030a9a23b448d8a0114960472097c9ff142e2ccc1b48a1d0a2227f4160881505ce22a438784ab0b562314139812f013603dc4cd49b9939e26e427e8e371c72146423c89f5097d1c3e4fd8a4b137602e459983e5148a2f8417383d1117a0a7c326411d8f6e1ecc08e89c91666120a12bc26504ad1c3620388a9006227fc38287bc8a3b2aa436b429f8bb6280c37789a905860a2c0c6851d0e1e1c3414f4a459406231c4dd8a45140620344d28987176a02e452c82df07ee27ea525ca0310362744463837a948b05340a885e313f926ce3de81e1144d06360c68a0292e713f44b948b5897e149a1cccc37187206bc0d381a9073114ee4d98aac801714ec00543238f1a22d41914a398156160251ac4df081926d64da8246903339244ac436590320d92507c7870f1a283a154cb0910110a7e154829f0d99147628e82c29463165c0ae4a2f98e21bb2515cb83031d0e8e1d1838a9453385c1cb842487330e641ce8a0c92bb2574720499b94020b041f9899a944f12ac5ef46f789521bda4fac39713e9277e27e89de92e725cc29349cb8c5e24ac28f8c8f139528863db811c936b2b9c21444bd897a0e2c1a989b4894309dc57384a0943f21d42ec49c9917229fc31149b9939e2722220c4ff08811d8e70b852d0ec62a8c27e89b88bf336242fc49e3912a1a0451e89e2942728c425f4a11897e1462505c9cf12ca11b471149f596f6256470b8aa293e7385c3b149e99a5a1dea4f3c7b1154d17e63178d9d170a17e44f1c9c5172e13f44f0cb4d13bf149c720897293b728f44e6cb85172e272e4e28b4d139313f472089b98a3225ce4ac84be884b36cc212494b929638fa296c52d139125c62968e3092cb2d1c4e44763968e38c2396cda31b7118be6d089b88bf336846dc45e98e5a25ca297c97112e513f673a89da897f39d44b244bd810e12f2005c4bf09e22cac616843b17ce31945e18c471736301c6d08db7172e2d1c7178c7b16d634d46a58c3b1b1236746d98b791c2e38ac72187630c5e002c4b9897b0ef619b44cf8b85139e17e427e85e91d4113f627e854d0a5d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e44fe8a0313fe0b9c4e882b11afe17d44068b8b0c5a31740578247071e327462381b71b7e153458484c1124e1b2c0a985130c9a2e7c14582850de631c43768d2d011601042688ad70d321e84354883303a50ac62fa854d07c21384064400b88e220a4501880d13fe27f44188d43171618b462e80af181e091c4fb89f90a9a0a5464e81b7131a0e3c62389d11b7e0b9c4d38c651c46383c0058003003a01341a88d95056239246968b9b194e267c1838681139a28f460387a31afe30242028318860f2c343a587b919710ac64ff84c10cf232c43ea400b88e220a450189ff13fa20c46a18b8b0c5a31740578c0f048e27dc2a68295193a06dc4c6838f188e27044e389d11b7e0b9c6328b091c46383c0058e491b2a34b45cd8ca7133e027c4e68a3d180e1e8c6bf8c09080a2e7c5d686f302f5027e2ed88f9070a1dd454b84ff115a010a005c4711052280c40685db171618b462e80af181e091c1c789f713f227fc2a68295193a311c0db89c1138e231c4fe89d11b7e0b9c4d38c6510622c247118d431c1e130448c86cb02a6144c20d8419173e2eb43c186f30c9a05ec1458285013e31c4376800b101a176c17383e10a8e19ec3f28411117a1ed4183400b9afe36540fe8d2d1812022c6c480411b3a0cc465e850716f630941588b771c2e2e040058cd1153d11c64ff89fd140627dc4fc829513a20b9c50082c107c201f406489f713f227fc501854d13fa20c46a18b8b0c5a31740578c0f048e0a5464e81b7131a360433689d1140236541c78c4718ca0b9c2028bad16122e7c379817b125a18bc2ed8dbf134e0fd4724826f003200740ff8d8915d6309411040c98bb615344d385ef0bea03241e88369117a2c8402b864d0f42172c145828518d909be4fc89ff13fa280c4d385db07ea392450083f105ce10145cf8d9505820f8403e88311a862e2c3168c5d015e091c64e81b7131a36fc5848e2304de0dbc1b48b2108e206fc0d88a5f037222343c1828b197a0f42238c07d14020da45908d810cda18bc2868c9d08e238dc71c8473185e11d4041838b0f2a0e6c08188de88e331743798023153e2dac286862d015e091c1c78c471c1e27341248a3d17660dfc517426f93fe27f44188d43171618b462e80af048e06dc4c68a011b2a2e7c28682c1071e311c6df8b091c4627e470783db1746024c1c9852d185e0e641248c250441008e7078023004212e413743f594020b041f0807d05ce101404a841103f2031c14582850a860f441b788bd00ae0c1a1f8c26b07e10c665d68844854b0a94501413193fe0b9c254810b13f2008c010834b057a0c640988a25086a18141fc83fd07ea11c43958834811720a44ff88311a862e6c2b587a30eae36544c68ca71c46383c0454535904615b20bdcb6b122231744228b6b0b821762045c17b0a6a022a2fcc98b0cfd17960df81b113f6269c46387968bbf03ec3c182ce81671afc40e4047808e267405945af801229aa2c6cc5d1876243c4c881a70ced08ae6ca8b69147a267c4fd85db1222388c707817b1afe143404189ad03da06fc348822b139a20e43948e3911b61a9a199c80513f604fc133810b1c46383c5008d810a1a020c4d68d8903da06fc6ce822b0e520b0c34b888d13722efc724417b9c1e36544cf8b851c4628f45cb8b4d139e350c4ff856b176636246ce8b7b02f6385c5f78e2b1546355c117833314e10be640289fb0bb615cc09f8267021636fc4d28a011b0214346c4859103fe392459b82f90c9e1eec4a2888d0082031c145867b117a177c2688cbd0d320a7a2b5c757181107fe6ca8e231b3a1cb40ff45518f52103229ac9110b821492299c2670aa114b662e827718ca146c379884516d606bc4bc4131881604c459640658a8a019211cc23908090c6e4ff82e706a20c6c1f5450f93fe334433a84cc826327fc29f840b02620d12284c54d01510a9e1ff867084f72804246827a817b131c05e409582a621e4153406393fe0ffc50d8063012a068205ec9ff017a14fc1a04445901a081a13dca0105820f84136807d10f1064640688b2824b06442888124849736fc41887a3136e2e144e28444822f09ec08589fd058214342668117086906464fb84a90496093c56d404b83221d14579804a8a072ffc4fe44fb815e17a226fc9fd092e0ba415e834b118900e61a8803889472e5c5bd8b4d1c2e118e4e78aa312e5117e61e89f688a734d451e8d4b172e30ec618819e888b13f42938d95142510de7118e0f1b5236ac5b4882910ea14946c085f883bb077438185e488570f8403e442785f210120ffce0f172e2d345c289cd137207fc292440581860ffc33d42499a6e1dfc467804718a227f2023c18f0c5e273402382491479073e20281ce853f18f42b587a083e70a7c0e881f287471a0404543858c0e27c43d643339c46383c71e894b0f5a14cc4c58351191624aa03dce3700f638e2197c97f17e10c7e1358af885fb19dc40041f393a207cc2c642c5980e1f044c8898b153e2daa152ca67150d0a7e4e889a903e616343818218853b34d43bf818f08da36fc14e403980720c7a0cfc9b716f62e140cf429d9b16078214bcd8b03c10a1e4fd82870362007c01082a514a62352137cc2f13b509966c481e084af2e2c40b421f8376295c4f68436828314340a0421989b6300206bc0d71b1107e62a5815b018e) (ReplayFast.packedGroup 6 0x2bc6078247071e13ec63287c50a5615e46c0866d0a1a31cc63d82171612388c70784c10d96152c07d8427012a10643c18b9f005a285c37681cf06fe31bc4cf892d170a28f45cb8b4d00b638ac70b8b7b1b3a30246c4408b9c92022c35c8d2d1736301c1588c0918de1bb45cf805507fe08e4287831b0149022e3168c5d015e091c1c784fb0a5615e43368c6518f632745b5892d18120ac2039c9f913fe27f400589fb00f6022c72485f31406231c0d88b8b0c5a31740578c0f048e0e3c27d8c650f8a14ac2bc8d810cda28041f0850d05820b9c6398c7b042e27dc4188b091c46350c707881b11622a1c4598d2d1736301c6ca862f01a61dc41b186b901d203cc39e8c25196a0a0421d889f126604445d383eb099a131c0398e371c721eb448088ff11ae1614360874080e702f46378c091b123674396851f138a13f429384bf12b239045a68c9900e60dfc330861a81a718b462e80af048e0e3c27d8c650f8a14ac2bc8d810cda27fc4188d431a5a2e6c6038d950c5e280c40d8e4913f606c450082c107c201f428682e718e631ec10b8c9d16d630246c48d9d0e5a147c069853d0a820f0c1ca8093073203dc4ff88311a8631741238c650c5a02bc1c787c51a5a2e6c6038c7318f627ec10b8b6b181236246ce872d191e24ac5728677184a10ea07bcb4d139e13f429384bf12b2390429285d1024d034e317824718ca31ec64e8b6b181236246ce872d0a3e27fc06980c3170e0da426240d3973e1bb45d98ae51256272c6478e371c722d3423c89031452118a05eca03134a1bb46138b9f07020eac563831c811717cc50188c7050a280416083e100fa152c04a808b0822206c4588a8701d203cc24c85e7196a0a0435481d3113e0fec1d386c080f727fc501854d140227f44fc89d11b2a36fc16083e100fa2e2c3168c5d015e303c123838f09f6319400587c50a5615e46c0866d05ce31cc63d89fb042e27dc5848e231c1e0a1420289d3173e2eb464e86ed02f62ecc4968aeb0c5e36245c28d9d0e5a2e5c5a6808b1c9201ec4e6408b83f20252020ce4900821304365400b93fe27f44188d43171618b462e80af181e091c50189f700160a5464e81b7131a0e3c62388c7134e319404581f3088a1e5c6df8703017a152c7248d2d1736329c6ca80d30f421aa46128885107210ec6bf8845180e302415840d39c1e280c4ff89f70016022c0f98dbf13fa20c46a18b8b0c5a31740578c0f048e0a5464e81b7131a0e3c62380bd1a5a2e6c65388291b2a267c5c2880d03fa152c72488c7088a176c5848e2301a630241838b9f01ee27fc5c58a0313ee002c14a8c9d017a27f404581f3118e11142a58e491a8618b462e80af181e091c1c78c471a5a2e6c41881b7131a329c6ca880d03fa034c6048c651c6e38e423b83ab108a309421d40f7938a13f429384bf12b239045a68b97147a301c6bf883f108220e45b786370085034e6df88291062388c70787a3049603dc15840bd9406002c4d389f913fe27dc463808b0f2e1c0c0f98dbf101a135c2228829171618b462e80af181e091c1c78295193a311c0db89fd05ce31945848e231c1e365469680bd1c9207fc2fa87a102ea1aa43da8c25110a219c41c88370fca10ec6bf80d3108a0e8a0ffcb8b1c1e27e47118b0913fa002c50189f713fe0a5404581f31052269c4638797101a135c05e8e491b2a20c46a1862d18ba02bc6078247193a06dc4c6838f188e34b45cd8ca7133e07f46df844505ce07fc6048307173e0a34061840517c233bc6bf86af0f52301c34089da83ff20a44cf8e231c1e1e8c51e82b1139a03de6bf883f1c6e38e44208903191102f64ff88311a8618b462e80af181e091c64e81b7131a0e3c6238d2d1736329c501849709821b2c0a98513083610640208b9f0f060c1c0ba864d01ee3024135828f049638dc71c8473080211d44b3408b93fe27f44188d43171618b462e80af181e091c50189f713f2002c14a8c9d036e26341c78c47118e0b9c4d38b091c1e28046c082c107c219b46ca807d0116152c7248d2d1736301c31780bd1406231c4d3881b054a0d9438483bd021a17243dc84c70b320e2205ecdbf170a0ac46048307173e015414683ff11de0da43398b21017a309421d40bd9406231c4ff82e7134e31746328e23108a05ec1e58a890dca1f0c4f18721084202f4473820e811727f450082c107c201f450189f70016176c4ff8295193a231c17389a718ba2e2c607824718ca2c240458a011406231c4d389f90be6206c4588a87054a0c8c1b281ad1126156438385c9096a0fec44b889f08221b8404a8997125e116c2e68705146e2a6c16987750c1d022e3c28b9f175a1bcc0bd808b0bde17d41e88a17117a0dbc02b860c811727fc4fe88311a862e2c3168c5d015e091c64e81b7131a36043368d95071e311c496862f1b7e176c50189a7161227e41fa826f1c92006400e81ff1b12022c575430798ba303c1238c6513ee1bcc28d817a8563383c3178b851c4610dc6c48a3d1b3a128a045cc250e99002e4ff89fd1062350c5c5862d18ba02bc6078247140627dc4fc854d052a32740db898d071e311c4e88dbf05ce31947118e0f08e22034414800b1b2a07f41588d7f011619b4724899f170a34b45cd8c07147a2e5c4e68b4d1c6e38e423b8903075626e46ce8d8918122114612843a8117)) (q (ReplayFast.packedGroup 6 0x7846048d8880f70cf42ce82cd06a21e0c1e8867b061635fc604807b04c903de4ff89d10a9a0b9c02a83ff0da62f842ce830b060a115c224843e81a71e0c1dc81b4819306d42c140bd84c20c7a052c069175502664fd8907081501f6232849d035501b600589f913fe130c036804d13fa0d4404a8a0105820f8403e8b21012f10543c18994812b27fc16682e5068501b6501800b140227f40a089f7058214344fc809707c201f404a808307160264036829513f60a140d8854e812b27fc173814113ee0b0428684c30e8a0a544fd8285023e06c405289ed00a602540848727086a148428b844f094a05ac02c40a593fe0b9c160850d098602fc58f840b012a040c02988e4813f34b40204097971618b462e80af001628044fe8141181e091c1c782c113fe20c4584850d1b0227e4261846d1a86383c64e8415036e311c4c6866d05ce0bdc1f0878300fa2c84203841100a636540698b690106024c159838b06de0e6c1d2809700da03dc2078e49017a0d3c69680a5013e14f41e183b7143236fc06f80c9008103de500836f1b0227fc4188d430c5a31740578141181e091c64e81b7131a19b417b841505820f8403e84071b2a014c2088b210f060b9c1c78c47098611b470786cb1c9234b405280f70a7a0f0c1db8dbf0b3a01041a7830714322dfa07bc2c10a1a0fc4326828f04fe2e4a069c9f9001628044ff82f7082a27f416083e100fa101c02987830aea0b9c28684c30e8a025408480bf086a0c3c22b834281932e7c18340bd86820d0c45e83b70f722a9c242864c814b1534326828b050a238c3548ab909a1027e1f888dc812b27fc10e840a80e7206c4d481ac808324b4229402d85721d4a005c9f90016042c13389fd095204fc453802d1406231c4d280730f2e11140df85110c8202540058267140627e44ff89fd118e00b403984450a22042c4d28797037e12a409f88a716b630bc41488311612388c6a18e0f171618b462e80af10de07cc0208c9d100a2c746df828d173e12841c781b70f86311c4c68d2d1736329c03d89b7170a271427e8527097e25647208b4d172e365451e409593f620142d7871b0be214f4098407393f2002c4fe84a913fe00b450182e7118e28041f0807309522804160810b0a1a10d41f08267027e229c17388c7022e28942668825069e23bc0498ba3072a0ca4193840b03921e7c421827f047a2a62039c81b022d00ce09f82e700a6031c558402d93f2002c4ff8a0313a620144fd813f04ce27f42a6802d0bea2c545fc859f037206ec26880330d320252016cd95005a20a4501880d13f227fc4fe800b0a9a274c0398e491062350c5c5862d18ba02bc64e8b090ae62e7c25081b7131a0e3c623880518e2319463d89fb134e042c13384a9027e229c4e089c713a236fc7118e0f1a5a2e6c653899f00f628f44e6809f185e3044376822a812b00043d0407b93fe0b9c4188c070f4635fc60483e116d6133454f4073827e1304365841b08321e0c16a800d006500b64ff89fd1062350c5c5862d18ba02bc4fc8a030016274c64e8b090a9a15cc5cf84a1036e26341c78c4718ca20144fd89a70216099c254813f114e0b9c4e88a011b0214341f0866d0b2203242ed83f51c9200b461287ca805b27fc50189d3100a27ec2ed8d951b02269c6388dbf193a15345418e231c1e31746138845125a18bc0118b85153e2ecc57582f91b122da42d58332801700b450189f913fe27dc46389a5101a2f5400589fb13fa016c0398445065e1e4c03d85f10ee21ae404e873d153624242c385e70d5220bc41b8b6e80f7383c03d8dbf005a20a46ca89ff13fa20c45c5862d18ba02bc6078247071e13ec632800b0f8a14ac2bc8d4318e631ec4fd8217193a2dac64b8ca7133e2e144fc89f700e6016c7248e2318121e8c51e8b97184a2d343d3843b139e2dec27e8d9d0a4e362c25f8ae512b2257433b408b875619da03dcd95005a280c40689f913fe27dc0398793118e0cbc22289fd001627ec02d8e49134a2f544148b8b0c5a31740578c0f048e0e3c27d8c650f8a14ac2bc8c7318f6085c4188d431c1e17cc4588915085a34b466387dd0fb62e6c2f38ca7193a267c5b58c090f4628f428f807b0be622c421687db1136210441c8b6f0ad21f7c31484b510e21cf454d407b9afe36246ce8c990f4e10944958ae50cee309421d407393f227fc4fe89f7001627ec016805b1c92280c4148b8b0c5a31740578c0f048e0e3c27d8c650f8a14ac2bc8c7318f6085c4188e231a86383c2a689d113a636fc64e8b6b192e329c6ca899f170a01cc70789f913fe27f450189d11b7e00b44148831171618b462e80af181e091c1c784fb18ca002c3e2852b0af2350c6398c7b13f6085c4fb89d3193a2dac64b8ca71b2a267c5c2854d00b639241738b091c4610145cf86ed17662bac12487a31c6e38e451e84771202240c5cb83ab169a26e46318c2515f501ce6bf892d147a2e5c4e68b4d1c6e38e423b890112060eac4dc8d9d1b122bac33b8c250875016e0d884c10d96152c01584190bbd00b60398dbf140627e44ff88c7001627ec0d8807b171618b462e80af181e091c1c784fb18ca1f1429585791b0219b44fe8a0107c214341738c7318f6085c4fb88311612350c6ca808b13f227f40058d9500e636fc4ff89fb036201ec50082c107c201f45c5862d18ba) (ReplayFast.packedGroup 6 0x2e2c3168c5d015e303c123838f18ca05ac5c089a5101a176c55386690aaa1e1c3c688e910ca218451b8155118e238449a416b93f631cc3e2821701920442081c2e7020504464ff89fd10622e2c3168c5d015e303c123838f09f614ac2bc8d43192e329c0368a77161227dc005846d125a07846c48aeb198e30941be40e393f227fc00584c3134a01441fe809500da27f44fb807b101a1054173889b0be607cc1d7819907760ef44fd87dd036a06c41428cef011e02461a8834b13f60a140d8811f0e362eac1048517017a213412f80611641023e4ff805909d6014c30284070b5a105c04384d511b215642ee88370aa901466ca89f913fe002c26189fd0d963924036807b105220341738b8b0c5a31740578c0f048e0e3c418846d1a86383c27d8b0900a21ee416682cb00d22a7c0938dbf026205ac4fc80e30a8214f44fe89ff05ce002c62e8e0f08da1054036882900f627dc26186cb012a365402882cb00d22a7c3dc8127020a167440689a50d4e023c55380910c7e18dc6bf86e310762dba048c0e30a8214f44fe89ff05ce002c62e8e0f13f211b420a806d105201ec4fb84c30d9602546ca8051059601a454f87b9024e04142ce814f059a39244068b8b0c5a02bc6078247071e31944188d43052a2a9c64e863f0c6e06dc623898d0cda04447078dbf133e2e14418846d1a5a01045cd8b6b180e31ec51e8c71172e02444b2820d09fa0d644f041118aea2c843028b070b01023e14689ff05ce01a426189fb050e023c08f833b0e8a145c088416b973e1bcc0648c91192e14ac2bc8ca71a5a01040c88d7f107226943534131837e06c452b89fb082226a410c41059b7e2c247248b8b0c5a02bc6078247071e27fc4188d4309f601540298b9f022e1bcc0648d7f1922325c2958579194e34b402040e393f2002c03689fd13fe01ec04a80510f720b2c1738069024e36fc54f8d9509861b2c7248829082a0f4433d83dd07ce35fc0988b9f00aa0a342ce830b061a0c1456c843f00c61d1422180df020a038c233413196122e2c3168c5d015e303c123838f13fe27f4418800b08da350c70784fb0de603246488c970a5615e46538d2d0081049e40688b103e627ec08f81b1050a22fa034c019003608da028c9f9001601b44fe807b012a2c246ca89ff09861b2c7248829082a0b9c5c5862d18ba02bc6078247071e20c42368d431c1e13ec5628051068e0cf45cf834b1702014c3798a9f192214ac2bc80c9192e329c034808d1b7e045c6bf8d2d008101a64ff89fd10622e2c3168c5d015e303c123838f09f627e400584c305ce01441a3834b153e01b403d809516122b145cf86f3192214ac2bc8d430192325c6538d950d963924414846d1c1e03dc4ff89fd05ce01b404a8bf513f2002c261833d17020d1c1a58051134a27dc40685f3116207cc30f815d13f6047c0d881890e362eac67782090bba1ea428b8377017a10344df842300d208da08bc5450ce1023629e8541029e0d2c20a85f3116207cc1e1815d13f606d408f81b1080e2eac1048099011a145c2358111821205aa07bcdbf0cf635fc04f40c9981e2e2c58486f313ee2dac6378c9d0dda0a54639409593f227fc00584c313fa1b2c724806d00f620a420a8b8b0c5a31740578c0f048e0e3c418846d1a86383c49c80c30f0606dc6238b9f036a0bdc4c68b09060e0f146ca8d7f0cda34b4020407b93fa002c4ff89f9082a130c07b807b117a034c04a81110016103c72489ff13fa27442a682e713f2014c4f684e11afe26940644111822e002c04a840f1c92104c4ff89fd13f2105403d80d31062350c5c5862d18ba02bc607824713a632740db898d071e311c03680f716122e7c1838c97194e27446df854d05ce11b41a8834b153e34b46048d35053a063c57281e1176636243768d7f022231c208bc45700b102564ff800b13fa27e420a807b01a622f44188d43171618b462e80af181e091c4e98c9d036e26341c78c4700da03dc5848b9f060e325c65386f3175a27446df854d101a0b9c261846d0d96392404a89f913fe002c26189fd0d96392420a807b01a622f407b89d10a9a0b9c02989a50192040c6bf4095812a27fc26186cb1c9220c46a1862d18ba02bc12389d3193a06dc4c6838f188e325c65389d11b7e1534173846d06a20d2c54f8d2d181234d414e818f15ca07845d98d890dda35fc63882f70221025604a80590f722a9c4fd8c73042e06c4262880909c22ecc6bf8aeb058a0992088c4e103621312081c2f709c2101a064c06d101a29dc4ff89fd1062350c5c5862d18ba02bc607824713a632740db898d071e311c5848b9f060e325c65386f313a236fc2a689f7001611b416281e11b122bac6638c25044101ee4ff89fd1062350c5c5862d18ba02bc60782470016274c64e81b7131a0e3c62389f900da03dc5848b9f060e325c65386f313a236fc2a6841505ce11b403d8413081e1e0c724867b1afe0b140f08c091b1101ee4ff89fd1062350c5c5862d18ba02bc60782470016274c64e81b7131a0e3c62389f900da03dc5848b9f060e325c65386f313a236fc2a6841505ce130c23686cb1c9201ec4fc89ff0016130c4fe86cb1c9210542a689d1019220c46a18b8b0c5a31740578c0f048e274c64e81b7131a0e3c623806d01ee2c245cf8307192e329c3798dbf08da014c2a28d7f058a))) (q (q (ReplayFast.packedGroup 6 0x27e400589fd000e042c2548267027e27fc019804b00520b9c261804d051e09fc03189f9001627f44ff800704ce04fc08584a9114e01b4019804b00522034026828518e231745c58b09051a2e7c2508c6518f618b4057838f03e636fc6ca88290366392417381411afe20c42368d431c1e0a5464e81b7188e2634336806906962a7c5b58d2d008101a600589fd028235fc4ff88311a862e2c3168c5d015e27e4584828d173e128464e81b7131a19b41c78c47050a31c46328c7b1b7e01b44148e49021604fc2548267114e130c2368e0f068e0b2c54f8b6b1a5a0102031c45f02f21414285818519c901864fd811f02760a1411b8021014a26fa026cb1d00120a54092825e8097295c10f81b50a222094348402993fe274c2a6803305ce04fc13384150952042c58a825b04c603143c180d3051e27b416682b703820d146278af8800f27f400589ff171618b462e80af181e091c1c7883100da11b46a189f91c1e13ec406807b000e2334209840f1c922c2409880290a8214f4025834b029e06040268dbf00c222f41ff8b9f0de603246488c970a5615e4653805113f6047c142820b199208242888517017a0ab45be853e80c327e44ff800b00da27f403d89f70052012c0268d950a7a0d2c2a08181029e001c2098131082a1e0c2078a85119a20a417384c308da383c62e8105067a1ee422a844f00c227fc0a7834d069e04c420a8783101a0a544d489c30d4e144429b8a19017a07d4426825d02122c8403a823680c326bc4fd40519b2a20a440685db1386010c41c8d7f1a5a0102026c34b06a22034261889b0be622c41de812711260bec5c080530119012e014853d0a8201b44fe800b13fe01ec4fc8007082604c42078e49082a1e0c4068b8b0c5a31740578c0f048e0e3c6328831098611b46a18e0f09f6012c6df8051117a0ffc1fc8b9f009a26a404f404d93f61f1410b811f050a14ac2bc80c9192e329c02687b90596113c45f820900fa1caa026c9fb023e103c5428413119a20a440689ff1062130c2368d4300b2014c02689ed00c621a417183bf0132332403085110421018e0318d7f0f8e17742b440639b2a3924696804080a327e4005806d13fa27fc03d8007082604c401484c305ce012c6ca84150f06103c414846d1c1e31740348341068a10cc082404b901a27fc17388b103e60ef44fd8069068a047c14287b9059622fa014c06d13fa002c4ff807b13f227dc0038413081e392420a8783119a20a440682e7098611b47078c5d00520d441a58a9f00a20a540f985db1352270c288808f173e01541ff828d0da602a45f08bf50f7205441858305154e1a9c031804b0c7e20dc07280de811f36fc6ca8b09171618b40578c0f048e0e3c4ff88311a8613ec37980c91922325c2958579194e03dc45e8043107235fc696804080a3130c4fd8091050a0622014c0070016115c00589f913fe130c03689fd05ce01ec4fb8007082604c42078e49082a1e0c4668b8b0c5a31740578c0f048e0e3c63281a10e6201645cf8b8100a627b420b802913fe130c02c8b810e620d1c4068783113617cc1d783bb0712057467789a5011d00a66df84e11afe00a440682950bb626a455389c3008619a40ba879712fe218441b882f05161e1c3c68279096616b451b892f0b0e0dac0d2402993f631cc3e280e2800f27e4005806d13fa01ec40689ff0986014445e83f907fa001c3dc82cd05960c84553813113f6047c14288bf00fa00a429e872b16ca0592014c9f913fe002c00382cd00da2034165805107fe22f43dc8aa713fa01ec09889fb050a047c45f809709860c8462e8b8b181e091c632862d015e0e3c3e28c73173e02543658e4905ce00a46df84e11afe038a04bcb21012d038e0368c5d042e032440689a5022100a61d7802909d5001e6078b8b18ba27fc02883ff16122e7c37983fd1b2a27e4005806d13fa01ec414862d015e091c1c788311a8613ec0718dbf020614f41db83ad02d60d2c0c080c91922325c2958579194e05ec6bf850d017e14fc00381c282f7383c26186cb1c9220c42368d2d008105ae03689fd001627fc03d89f900a20ffc08183b7036a04c40718dbf098626945cf88bd1b2a02543658e491052203420a82e7171618b462e80af181e091c1c78c65106211b46a18e0f09f601640298407013e27ec3e282170a5615e40648c97194e231c2228d2d008235fc3e388390bba155204fcb09173e2e2c3168c5d015e303c123838f13ee0a5464e8c47060e176c6df89ff10622e2c31680af048e0e3c27d852b0af2350c64b8ca71b2a20a44068859032220e46bf809e820701b403d85e5181e2e2c62e89ff00a20ffc5848b9f0de618b40578247071e27f4081835106962a7c648800b0192038c6df89f9098626941fe88bd012a1b2c724806d101a05ac4ff89fd10622e2c3168c5d015e303c123838f09f601441ff8b09173e1bcc081835106962a7c648852b0af2350c00580c9192e329c0718dbf13f2130c4d283fd07f222f404a86cb1c9201b44fb807b101a11b414a85db193a05d442c826104d602f4233814f0a0a14dc28b8c710dda2ecc5758d37031e06440f0883912a105ae4fd8c7301220bdc6bf8110820701b403d85e513fe002c4fe89f9082a025407184c300b2014c0818d7f1b7e269402883ff173e22f43658e4900da27dc03d880d05ce) (ReplayFast.packedGroup 6 0x16c02384b9104a0f0c51e8dbf172e067c6ce87b7134a01146c488bf14922eb4045800518b20bf2030c8c71292272435a813880a3280414283e100d205044fb85010582143403689a90b9601444668a85082619cc3068b2119e6208c02484b5097501460368a01028227dc28085cb0bb626a41428069082a2c4c45c83e10582143405f805100220da447a81bd055e01dc1c987b9010e102c55388550a6a000c2d9848103c61b6a028ca010a1a02fc036814113ee14042e585db13520f8403482c11642009c0238825156e06942f684bc808f280428680bf07c20b040498cf300922c7a016c01b13fa01a401189f9082a2c4c50083e1028227dc0038501058214344fd806d1352172c01688cd150a104c339860d004e024c41184b508fa051c21a402d804627f4500814113f6006c4fc837900d2105458983e113ee001c28082c100da172c2ed88b914021edc46389c90aba1ad44d9401b93f227f401183791c9236046968b8b0c5a317427d80af140205046078247071e25ec64e8c470ef619b40348415162636541f08007058214342368b091c1e153404789d1173e36fc1838d3512821dfc00d811f050a06c402d841305ee0da447a81bd00a235046a5804706b2112410481df0871006e0348415162628041f0814113ee140416089fb0bb627442a688b9140214342fb87b7104a018404983cf00360424016878280b71e0c2624051882a01a4500814113ee0b0428680bf00a1009e20a878316422c4c3004023800e27e4013808313f6008c4d2805b100a16bc1d0858880b727e404189fb004602544024023800e2524463808313f6009c4fe89f913ee008c45c87b7134a203418484b10112094402d848881131f444a488c711721edc4d2880d0b6e0c242588793088a0b743ad87a10b7e175c520885f0cbe20bc5b740239a5a2e2c3168c5d09f602bc04183c912f6303c1238c650f8a1dec6398c7b13ee001c013861d1b7e252446389fb042e388c4fe89f90a9a271c4e089d3193a0a140d88b6b1a6a1dfc46780a51c92365445c87b7134a203441485b7061212c44cf85f70ece048454088d30bba2194430820b0006197c2ca858b01121b7c109840b0b6a008c4018c0709fe35fc3718775107616b2052c1b105de177c0a98099856e106423d40958a9616ba045cc5d1876243c4c88201011502462108c588107009c571800680c70c2463c875b04a1009e7118b091a5a27f400389f91c1e2e2c500850d05820f840138e49118e252403189fb134a16dc1848233010636543168c5d09f602bc1e4897b13f6085c6398d810a9a27444e98dbf193a023c4028c47173e303c3bd86ed060e19b45d98d3512822004487862f1b122e146ce872d172e2d344dc40838122020c4d28949118e2804286850109120bcc3e889c905b60b7423e867307d6024c294840b0d122bca041c9f7021612a421a8477010502464d28949118e28041f082c104da27dc280848905e61f444e482db05ba0242041c9f70362099c0ca81f680c7001c4a489fd14020f841608a210f6600a445c87b71046165c24187d70f921fec4aa8ab2804f27f45008069000e27e431a808305de09ec4fb8a0105820f8424b86350a1a01a44d38095119a21e4013809905de28041f0854d00c6275c05283ce80c701a443c89490a2607e414580628133152c4a480990be21c0459887710ce6307c43e88c0813301a443c851303f20a2c031409585de125c50083e1058214340528bde810727ec04188cd10f2104401380bd13a6026445c89a5119a01643db82c105de0f8424b88c50a962c144a483d1104a2ba430c832b0129020e177849714020f84160850d17be140c412808311720e2c1d28766817b0a140fc40a5904a288204fc8f70f2102664d280590bfe206c457837101e61f3c2bf820707f60e9c449889f0d81025e2b884fe812b1d6c14940918ce626ca02fc1bf03621712024c1e500bd01164fd811f0362280428680bf082a26941f080c305820a3459c804903ca075c1c5838d0a4620942a285dd10ae011425788d4809306c428680bf0582071c0248b1e80bf075458e404980be0122047ca010a9a14244e88151029a25dc046c069080d01ee248823480eb0bdc425406d917220844f3406994020b0421540639172133c2ed8acf0d32165c311405194022c4c02883e111722744280854d135201843dc87ab0f6202dc2e58783164219341e7828b050a209437582d7156a1032030c5db135222e456488fb10aa20944b585b30726024c0f184af167e1b6a02cc70b104616ea025cc5d13f631cc10b804a809b013405440518a9a2744284804d82a22f62025c2a9176500a646387b318f22722003c0071405002e3958a0d0a2e0812003c9f9001627f4003806d021612a4133813f13fe00cc0258029036639245848415028235fc2618b8b0c5a31740578061117a0ffc1fc83fd01a62e7c250806300d231741c78c65101a27fc41884c31a860134553829505160a1413f87b9193a09543348c71036e311c29e8b8118f6263402c866d069e0d541a781f31b7e176c021883108da383c14a8c9d04aa2dac29e866500a2119c0a785050a6e23340c1406993f6201408f8285164e16bc29e822280c704fc085845f02f21414285819c80c327fc00589fd000e042c25489f904ce04fc453803300960b9c030806d101a)) (q (ReplayFast.packedGroup 6 0x365464388c712361be40df81df13f627e40f28c0f087618c45848c73101a261c4d28bb513fa0b9c41887771b7e171c353888509c625047078a3d170a2e5c0e38b7b1b3a30744758a8b0fea350c5cf89490a021fb43ad885b19422f7431d862b08fe27ac06540bf817e269440687770b8e07f410a81b313aa17d43d0858b0f6a070c2d641e5900a27e20efc1df140507863fa80d683bf0774500813b918e246c37c89ff0df61d6c40689a50f6e25242e384830d5a2f740e987ed0d4e04ec313882d16dd07764fc89f714020b7c40289fa83b720144fd41d99c1e071a0ebcb4d12ca075206bcd4101ad07560c2818f116903f66a080fd13fd071e4f98a0b030a14640e384be83a31eb40e7ca3d138a2e5c0c28b4d039b063c50841c99406231c4e389a10ab1071e0c7819108da388c53941c386e61f920d9c215036507063bb87a8831334b40b241839b0230720bfc6a102ba00945cb8b4d031e05fc6ce8b85138a060c28c81891c7a0134539404b9402218c02586a483671ddc05f8550835736540bf41a590d62dda0cfca0303a207720cec62d136a27e20cac9f90d8e20420c8ce431031063e7208818831b34dc3bf41899c9221da0c2ce4909f9060e724895e8303329c317417f8f4a18ba0bdc66d0c5d05e6653899e82eb19145e1416b98562f0a0b2c65b0f7d058e32d8d8a82bb30ec6c5400b8d46002a047c9d3011d051e0d28a02827718e414f413185762392093c46f062d049626f8cc2823b137c397411193a6142202cc059140504162228a02820726945014101865e280a053c0a713f9011e29e804681ef121c4fe40e5802225da071c54d0995034e29589e8808301044fc40cd8012027a064c101140502fe377873309cd028617682f1111d01de17b81b100ee131204dc0c509c100b64fc84c305ee0f8417382c10952011c01980bf17460f3c1ed80c5005a1e0c4f6809b014208ec1188222817f280c412836d0a8a06344f6851115a502de5bb886d18b1029e178848c811b280417b84150119029614282e707c204fc019878f038a05b458e409f904a206c582407593f22804034841513f20a1403a40958b0e1d22045c4a113f102262c585b480a327e43168c25136a1b7464e805116b102060408a02810727dc4fc8a83184a304464e8805183101f650189d309f218c435e86bf0fcd01de20a822c80c3191463d4051993a07344028c0e809b2dec64f802680970e9c1ba86a680930a345908252808f0f8c13884a6808b231c1844041827e0472016c2f7014e1e0a013c93f0d8500963b5872c800f001c5014023917a0ffc149401b8f2223f404f400b8b4e14ec353400793f2001c4fe802300360de4005880d0059002e00d8007117227e4011800b004a27ec14281b111021774066400b800e006c4fc804b171618b462e84fb1a5a32745f28007003627e44fe802306f218746df80af008a011c4fd8c730792085c4028c47181e1dec1238c6518f62dac69a877f119e01240068015082e031424089fb03620a1408f8829101a22e46ca83791c9211b470788811292009c22287670bba1744244866b02ea20e42a782830fb2080c17981390a8214f46bf821306be11841f78b5100fa010400583491a8101264fc8023000e27f400d8379008a011c2808048809727dc4028ae313f501264fd81b1050a047c45c83791102231c4a480270bba122458e87d90fa22c8422380611499011e40688b90a02136c03689a90bb631244c785cb096a102455b89210f7a078c4328861130620bc41b893b0aae1e44507858b0c2e13bc4244045971618b462e84fb1a5a32745f28007003627e44fe802306f218746df8e4908da02bc2a688b9101a00944fd8c730792085c08f8285100a06c46238c0f0ef6091c6328c7b16d634d43bf88cf008e01144fc800713fa008c00d841513f6004415b82ed002a2e2c3168c5d09f634b464e8be5015e0f24623877b042e31cc4028c0f048e319463d8b6b1a6a1dfc46781b1050a047c40688b906f218746df8e4908da02dc02682f705921ee45cf8bad1a8222fc025898b0db22fbc5158296808b35fc4a081e11b1222043b380270bba221458a854f0186084c5d68044808f27ec0d88285023e10543c180271629011617e858c804f22042ee854f0fb2076c0eb84470f99009600d8ae3000d006e4fc800713fa008c00d89d3140205044fb829513f606c435c8285023e0f8403482c10a1a10545898027150a104c4f6847d1642231418a8435004a042434d83b518ea082462281df0715009e00389f913fa008c00d8379140205044fb850107c217c403484151626009c412802d93a60e843c940278d72274c50082c10a1a33cc5ef8a27010e0bd433185e702c5006e00388b913fa01a44fc802314021054589801b005a047c14281b100a2009c2098b2100b6150429e80450f6e03342ee855c808b06c458e826100d227b45428a0107c20b04286839319e601240ec84350412112c28b84d902fe00942754027804627f4500814113f2001c00d8069082a2c4c1f089f70a020b04286802700020da40308bde804f280428689fd004602fc5c5862d18ba02bc0a08c0f048e0e3c64e8c471b0234b4016821718ca27e4003801b00a231cc63d8b6b128234d40d88285023e0de472484fb12f61dec3368069082a2c4c45c8d9513ee11b47078b21004e) (ReplayFast.packedGroup 6 0x18e4ff87b71292120c4d886b100c627fa03ac5f5117a27f417385db07c20ce4195833713f2289415a8783083e1a3c3118a310b6101860128d9d172e071c5a68b7b139e2da40c28525039900d601a8a4a80b727f41f081c8809b147436640359a5a27e463989fb003632745c5862d13fa36fc1f08a03118e0b0401a883105ce365402d80610a9a150429e8a4306f620341b7882110462d7c6c082a7096a2e7c584808b0fee0c0c623877b00ee350c02689fd1406231c01a80610a9a0dec406807513f501365cd8e23180e060461285eb151630740128d9d172e26f405f8b7b009a36a45b48ae507321fd44028c0e80ef27f44a4832b02722312030c05b003627f401a8d9505ce20c450188c707c236fc69689fb13f20a146398c9d171618b45f0809b173e2c2404587f70606311c3bd809506d202945908c0f175a0184489877900ee3094053801b13f2280c4fe803500b60f845f0809506de27ec1b480a5184a32745c5862d16122e7c04587f7188e34b46398c0f00c2244c3bc83030ef636544188dbf0bea1e0c20f80c1003602541b48783083e031c2fa8a0300b60dbc03b8631134a231c2728309046622e43b3871d0d3a0f0405085490d3e13241c140c19a862a2c350818101ae30740ae8d8115ca250c06040a787a229ec05381bf1a86246c5458d810d42067460e80d7971600946ce8b97137a07645bd8167009903064d281c113aa19742e381c10aae1aa40d9407793fa00d4173801b013627e403b89fa812b280c00d89fd07c200d4318805b0eee0b9c16088c713f627e4142832d100a0254060832b09ca029c27588c502aa181425582d90eb1030664e801b171627f41f0803517c22c245cf808b0c5a1fdc6238d95060634b43bd89fb13f2016c4028c0f175a31cc6df8831142e17d419688bd00c2244c3bc8095184a03045848d95140626944638d2d171620a44068a77198e02840bc87f5061223ac0b28ae5147a058c5cb8d9d137a0642060cd81033a250417383db1746350c5458c1d004a36745cb89bd03b22dec026896903bd029e2728339066e337a050c9a5101a07045404095803627ec4fc803513fa0b9c04d807680b727ec4fc880513ed00d600d89fd0582280c4d288c707c227fc4a480350a9a0dec406836f1042208c02d810d096a21ec3eb81390cfa1be40c5838d01261a240f5843480b727ec4fc880513ed01261f581690d12041a01ac01b13f627e450181f3014e1ddc4ff87b71292231c4fe8631117200d406180e500920dbc1b6855d06f62c84234864319aa0e1c35680c10eb6242c30282d90add01264fe801b01ca030c1f089f913f602541e981c501b6213c0244035940627e44ff88b90c62120c00d89fb0f6e25244d288c7006a0da41b6805b036227ea02dc05b014227ec08f8b21050a035c02d40a1883e048201ac9f903e6280c09d8d81003632745c5862d13f6029c60782471a5a1fdc6238d41161231cc5cf8061067e244c61286311b7e27f4707803505da36540b080a100d22c82050c9fb023e27f455082850142035e20f811a806b27e40f98a030276360400d8c9d171618b44fd80a7181e091c69687f7188e35045848c73173e018419f89131b7e383c4fe83e1012a309404d8d9502c206c46ca89f9140604ec6c0801b193a2e2c316824706061fdc623877b1a822e6c5848c73173e01844fd8913151606ac5c28c2513fe22e431884830eee27f416088c707c20a1408f89ed006a05540a68b21026200042d186d5081211844d9868b0ade082463a8723138e27040d385f718261fd44b080d70aa600946ce85c301f900d64f689fb023e0a144fe811b083e223c09885a308ba118401a811482c32e2c316824706061fdc623877b1a822e6c54581ab170a27fc50189a5118e31cc4fd8e23061205846d48dab16d20e5c44a8875079608bc29287f502d905866a08a8b13fe31cc4fd8b8b147a2e5c0e3818f16f60f2c0b0416d97de05fa0b0c1e11b3904864ff85b30eb6070a07ecb9701fa071a08dc9ff1172120c4a4875b0c461ab42ee8b8104061362053c9fd07c20a1409f80a7024227fc45c811a82431e3c090816d06d2195a090c9ff13fa029c0f288b90c62120c254813f0f6e252416088c707c20a14512878f079e05b42fa825b12c6071400084b5081215dc343812102c22e043f887fd02e507ce4fd89f9100a27da0b3cae51b5236ac5b48a1f0fe9046e09f828513fa2a843e480a1163a2e040b3811a83cb030c072856683bf2b944fe8b8b0fea30dc61c81af03520fc450641dd970a2e5c0eb41d5817e27cc7118a0b08da07520c7cc7313f627f45c581c7169a2dec4e78d9d030a146425f818f1c6e38e423b890112060eac1b087f503b9035e4ff8c1d01ae3564100874283bb2fbc0ae41c985ce2e9a0e1c309052506ce3bb86310f4228cc204419d82f6321c4a08da91b562da41cf84e283232dec0ec4173900e05ca091cb7b0a7202fe62b89cf030a149c25f8b67032102561788122809723ac428401b9496280c4fe81df05ce077450088c7130e20344d28bb500361acc05f401b93f62694500880d130e231c0ee87770b8e18c40f2891b03922f5437c804b033a1ed45ee84b50f42161c04a8909159a228400d87910d1a0c4436b893b064a11020cecd7f140220a464e8b8b184a067431683030fee311c0ee8d2d0ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x24b4545817b183a36743968c99024500e64ab89130fd61d5a01ac99113162a7a012ca3d004a20a40c1402d82ba00946ce81ca8007001c52580030ede27f450184f713a61bd446389a51402100c33980b309e60b041f0800912ea26144c08563079e0f54043802d13ee1cf401a809d0be227bc54d824f0196183c0d9867509d615dc1948228806b000c50189d30dea02cc46389a500b227f427b8a0107c2194433982c112ea13cc2b1809313fe049c1f5868903d610d2016ca03000613dc50089fd118e269437a89d30ce60f84059800912ea0f3c32882c101260e5402c8403095200d446389d3005a1e0201ac9ff00fa09044fd811302d1009e51e81dc8037350461081888007292c01a801b13fa26c401380c31406231c377800313ee1acc01c854d06f619cc41182a710f627fa01cc027006a27e44fe8a03118e1bbc16f89b10072023c3394039803600d4013800313f227f41f08be113fe252450188c713ee0b7c061879b011e1222001c03505be280c37788c7004e030c4d8801b13fa0f8416084a9008e00e42a6854101c60dec44c84030ce60e540498823130a260415389ff129227e4146813f005a16e40a28049116e22ac02089fd09520b0450188c700061a240858434808301144fc813f008215ec57b844d08b2064c205404589ca2e7463c80450baa317c1ef827d05321fcc30887730c360ecc1e3404993fe1edc4a48a03118e0dec4118a230fde2e0414485a506ce066c2bd4039804e15cc4fc402d85e60122013c0351362006c4fe83e114060b7c46386ef0c620b04013854d01c622642018673071a26144c0808700ae01dc00d89fd07c20b9c01a89b11406231c37780270a9a19cc52183d507f2383c16f82c101c6024c1ca853d0a8236546c08b8b0c5a2e7c584808b0ea217a46df8c9d095200e461789f9184a04fc541825702d60144623852b08a201345c5801b006a27f41f08a03058201dc17380270a9a1bbc4d888c701c619cc2548b9f1612309412b89f91506014464e808b0c5a1d440b58c470bd214ac22882df012600e4617838d010e0e542018d95106236046df81fb0cbe00b44638048805b350c01680830d6606ca026c493190e2e144968a3d172e075c71186f715ee11642058625073a0d5c026405793ee1acc25a81b30e7a2a6c4a3835c809b2864441402d9c1e0634603817b170a308460e80251b3a2e5c0eb81d51c462dec57b8396804f006c4fe807705ce00d450186ef118e0b7c4d883e100ae22f445688bb07ae19ec1b786730bea031c50e80c9138200b44fb877713f20134013808d13f9009e03087b50d52009c48b892511e2192c0e983c10f2216a4597859b076220f2013c057115a22ec4fe807705ce006c45e867b006a0f841eb836f143a280c37780c91362231c33989c1005a36fc70782df1b0236545848b9f171618b40458751181e05d42f48c9d188e14ac45c857913ee2ddc5d68051125a05ec5c2809b06d227e45908c250eee031c20388310582009c6528c710e260a1408c88830dce1b5c26984ab00b5018602b88ad117627f403b82e7003622f433d803507c20f5c1b78a1d14061bbc06489b1118e19cc4e0802d1b7e383c16f8d811b2a2c245cf8b8b0c5a022c3a88c0f02ea17a464e8c470a5622e42bc89f716ee2eb4028892d02f62e1404d836913f22c846128777018e101c20f88310c62102425a8587004e32946388713050a04644cc86d6809b27dc3bb865f0b161b7c3108711009900b601a801b13fa01dc17383e100ae383c45c8d9505be36045c5862d173e2c2404587510bd236fc64e8039005a388c4fc8c251506095c0b58051188e24b4295857902f62e140528dbf006a006c4fe807700ae383c16f8d811b2a00b4612825717162e7c584808b0c5a1d444fc8a8302d617a464e8c470a5622e42bc8d4300a224b40bd8b851c4620c40f38061183a34b45454057803600d450186310dde231c2ed89b100ae01d44fb86b3171e02541b78673143a03242b489c7138227dc2c38631096a1ddc389871515fe1b5c0d9893b0669025601a8a030c62176c4d8801b13fa01dc02b807513ee2e3c35987a113f214045c58c0f175a161c3bb8e0f1b2a0b9c16082df16122e7c1f08dbf193a2e8c04a8035140618c42ed89b113fa01dc02b807513ee2e3c4fc841105be023204ace23012a014428683f10726024c1cc409596122e2c316808b0ea2303c0ba85e9188e14ac2bc8d431b0224b40bd8b8513fa20c41608d810a1a186c32e8061183a34b454540279a86308460e8025172e071c572802680eb383c01a85db1362280c00d89fd00ee015c6ca82e705be36043188b8b0c5a2e7c584808b0ea217a41f08dbf193a00e40168e2300ea27e461280331506095c2a2816b00a2107c62384090f4214ac228892d012a05ec24987ad014d01d600d803500ee00b471189fd07c20b9c01c8e0f1b2a0b7c6c08a03171618b45cf8b0901161d442f48dbf193a285c2fa80751a8627e46128a8304ae05ac0288c470a561144496817b170a029470780350bb626c450189fd00ee015c6ca883105be36043188dbf03ce02540308b8f01423072053cb85039d029624981d08143020c610402d805a27f204ac65f0b26194a03ac9fd07c2285c19688c700e901de01a89ff0036176c45c848313fa280c31889b100ae00a45c7814113ed) (ReplayFast.packedGroup 6 0x9d40a180ad093625b4378401d929a001a00cc019003e0084037400f93fa001c00e854d1406274c0308013001e005c4438b2113f1018600e8a0313a6001c2a68061003a019c50189d3000e0fa405c854d00ee06c454789fb14760f4445e80730c9a301414580dd19c101de00e8a0313a6001c2a68b4f13f101860308a8f169e27e2030ca0100c2019c501801d13a6001c1f480b90a9a2ee41e888bd014601cc406801d186e06c43488a5713f6256c09680f9014227dc44283cd00ed028e5a789f88143057c3be407781663162030ca03101a00744e989c71382001c1f480b904d2153412a83a9037e2a3c34889fb0a0e05c44ad8061009501ce0a889f880cf00744e88a0280bf2744501401d803a27e2026c4d7140500760268a03003a028c0018a8313ee017c5018813150627dc03180210e4a0eac03b89fa80bf17644098914809b017c501801d00c6028c001826914020214019804d140202e40318269082e019c5018707150d019e4fd81b101820f0c168404d80ce13542088545009a295c06040679402000c031806713fa12ac097807480cf000c03187bd13fa27fc05a807480bf280c4638a030146018c0018269150627dc05c805713f626a400e86b50d76168461c86e5186e068c05285bb078606fc060855700e5010e50181bf03621e5c4d489fa803b028c021806713fe27f400e800313fe0b9c1f483cb00fe14fc06784ea803b018c4668a030146000c05a807500be09a4426880d150627dc3728c39186e068c2ab82e707d202e40d481af003a22cc28881ef086210bc405878b069a0eac11289bf0f5e19944fd80a10c6501d61348a01014e178a033ca030146000c033880d104a19244fe40678146000c0318a8313ee019c4fd87250bb2280c4d287b711722922033c043140626a425b8066808701d44ff8a8313ee018c05180031406010c4fd8725034e09a405c8057003a231c3de8689095610fc15e89fc80eb018c051800304d2280c03a804313f6031454189f70e4a231c05c80570006069c04f80b70a2222ca05bca8313ee17642e88a03000624bc3fc82f3134a030c05b8a76818b203441280c0813f12ac04f89fc8187069c1e58c37140202141f282bf16220d4c6228554808701d403389ff0146000c03182690186176c50189a9150627dc3728c39186e068c2ab8043118e02da061ca01018202141b68369006622a44fe40b7940620345ea855912fe02da033ca031352028c0018269150627dc3728c39186e068c45c85db0186018c50080c10a1a209403340c3901a247a060ca01010a143430a882b16e626aa05fc6b9092a02c2048ca03118e1e4c0cf870710f501d650188c700e9019e54189f700ce0ddc04840b7987202dc61b4075940606c44fd89a9037e028c00180b9150627dc3728c39186e068c0d481af00be13cc33985bb1402144404283e511960e4409a81a707560aac1cd866514120bac03a87ab13fd02f640d8a0281770d9430440b7915a22ec37340b38bb60dda058c2691471028e051854b000e280c40d88250d9227f2053c0850065029650189a90149028e2a58007129a028c4fd40a58b76023c47640a39406231c4f2813d169d019e54189f7034e176435585d314022adc04283e506a500d662e8034802b003400a806680fb27ec40d85db00f9028645c8c3309d9012e2ed81ad09d2216201acc1d006a012a04fc2e70f15026e5318a1a81330fb41394095805204243e6408f940626a4058404793f200bc1348085135200cc084850d0d0607b402380f5012a06fc0dd8227118e023c01782690d0606fc4fc89a900a605440cb85db0585023e52b8565025602644418245048628ec4e8808f13f902660df89a90bb60b0a04ac0e7017607b2047c08501da295c33987970c8d018e0178008808f03ac023405b93fa34b4418817d1319015e0d8880e80a30ef45a7404d94020ae4415404781e207b2019c1b917a100a607786fc800f001c004c029001227e40284029940600a42fa800313fa00244ff87b70be222e42a5809f154e27ec0d882cf13f100a600189fd00520de44fc40298052000c01989fd05de00244ff89f9008e27ec25682151172018a014c00313fa00a41bc89f8805327e4525803313fa000c2a582ef1402026c1f0800913fe1edc45c81030a1a252450188c70c62120c014812113f6107c5f180bd05c215140f481bc8067280c27b8a0114061bd400189fd019a0202004c009140626944fe800305d2125c4638a4b13f222942a5841b083201343c180570eee0b0402d809f09c2151c28a8033017a243449489fb0d9e1c4c50e4009811e280c37a800313fa0204004809e8127152c202408f940613dc500408d98421a846018164804f321c013404b9842012c6018c1c805f00bc4fc408b805e27e2043c9fd07d200ec1738bcc8107274445885f3085901f616b85e080f7199c51a40779352093203ac6db0b7901860d280b680b3280c40d80a300f5015e0018051098227f41748a01140620344c389a502a60b7c5cc84f70a9627ec0df82cf018e031453e40519406280416f84f703b604ec4fb4047800603ec0a980468067000c4fe80330a962512026c0030a9627f4177849702a627dc0bb814909ea0b540c380c514f900d64c88201006a1d82024c0351765011e2a580bd111e000c04c89fc808b2dac32a80388083)) (q (ReplayFast.packedGroup 6 0x27f44fc800713f6152c0278513006a0074364400d800e002450080ab0a96004413489fb037e163c0408259001a01ea043c00704d206e40ac82548103001c0df858f01d50056003854d0536123c00a895280f7001c004854b140202ac0088007010a15142038a0901b20232009c0070026005c0dc80ea809f001c027841c80e301c40728a0080e301c4072800880e3001c2a580b90cde02f42a189fc8023001c008801705fe28ea00ec007003a007c001402b93f200ac00389ff00e2020435b402b805601ec00386b70c160072040c00705821cec0b74071800e27fc00185fb016a053403d80710e8d01ee0038003078614c2015c00713fe01ec0018081005605ba040c8cb000d01ee003807100c601ec4ff86b70bf609a40d8800902aa053459080870afa1ffc003849f13fe22cc2888bbb0f160d2c16386750e3101ee003854d131214c201cc889140500965458b9b1b2a00e4012405d940235fc4a080748087010c50040259b2a0092024c9ff1a860112012c0250bf228f2022c9fd1a5a24f201ccc5d00722a2c00d804900b9008662e8a15008a008201bc1b10a9a2c0c01b402798ba00e40104005801236544148026800727f44fc8009000600140b740759052320a039cd95008d01a605281d480cf105445440439afe010a02ec6a10049011e0bc8181105225f2018c9fb18e62472004c0031402002413483e501720214286803313fa0b04324807500d22c4c018838b0cde2b8406a805d026e2f3c05181b113f6011c51089fe807f000c13481b1050a00dc3de8155163900de001854d169d007624f801d13fe276400380bd00e62a1c074807b0ab6023c0df828109ba27ec34a803701d201ec1408082806f280406783e513ee1ae443989fd006e086c05680d1007d00de4fe82e9000e0d6c1f981251261007600e89d9000e27f40738037150e163c4fd81bf017a09a45dd8511116500763e989d9000e27f400e89f7115e02f4449889d057a00143db855b00cd00763e989d9000e00744fe8853019100de003803701660fa405d8081000a02ea040ca01010a0204054803700ba022c17884ea8177001c0b789f8816709a400340ad8e0a21fa045c0e7140202144fe8bd10bc5005600980148013022c0044075805e01d2054c26912dd011e00180471405026629e8098806700bc019407b80f603ca046c1bb11b1006e046801a811300bc392406587d20214032408185361ae406281b113f5012e0178c5d015e13c440f8c22806b012c2a5804b0a9a02044ff866f006a03bc4fc813d011102562808094814f04f4048851313f1020604089f8812b030c30640818cde04f401a804b0a9a19bc1db810f025204b407785130102022602680910a6627da040c53d0a82001c2a68345009a22cc2888094809700d4077866f000e27e402580810cde04f2040cb0b000e27f406d855e8097012c4a489fe8097012c337813c809727fc4fc8007006a03e409680ef01522c2c0aa81bf13fa0fa405d800713f200d456e89f713fa0fa40778b0b037e03c41b48a0102520044000866f0f2627fc0df80b301021f4c1e888bd131e02b405380e301961c7402580d703c621843f187e10aae1e4436f8088817702ec21f803501c604a4077866f093e2a1c3db83d111e6008a078c9f9000e03bc33780f10cde038c2c78b9881e31a445854035800e038c0878129025a19bc51089ff093e00d42a683b70a8214f45da804d0a2227e404a8344806b001c07880ef006a06fc58589f8806b03ec3378369140228846a189ff000e2e7c36380f1005e3174057800f193a20a46bf8d9501de2a1c7078dbf01ee27dc6078277071e06dc6238579190e2e1401a83f7050a27e201acc71142a309462680391a5a00d204ac02f13fa02541a5814f119201fc5c84035805e32744148d9517360b1451e8b97151600d40e340fb8cde04b40948a2113fe27e42608ccb092e27f207aca2d0b3d03c6337813c806b00d405240ef8172001a075cb1b0c25014e0298156805f00bc00440e7805e0022002c005140503964068a0281c726a450140838106280a06ec111140501b60368a028017002c50140db83e2280a06bc8fb1405033e3018a02819b1d9c50140cb89b6280a064c1451405031e4618a02818b32fc50140c39892280a060ca67140502ee23f8a02816f2c5450140b39592280a056c97f1405029e4c18a02813b1c0c50140978e0e280a043c813140502064e38a0280f723445014043983a029201ec9fd13fe1e2c1a582910271001604089d3118e00141d089a50f2d001640689f9000e27f41f489ff0eba00bc040894f13f61c9446389d310e6040402186b90e7a09a44d2809d0f2602b426e8bd50e9e1d5434a8bbb0a7e021c002878b013e13ac33a803d014e1b44188840d012e01ec15186a7158e2812040c80d0102001c38089fb129a27e2056ca03118e1d7c3cb40a78ba2219c2aa40a59b2a20a460b40a381da32a2050cb0b13f101f62e789fa80ef1cac4264073805e0022037c9fd07d2047200fc01f00de27ec5018703017501be00f81bf0c16268c4fc4067962212bc42e406194061584103401f803e26945014021951600d200fca031116224446385ba803b0074003814b14060f644fd854b01722fe4543401d93f2280c00e89fb0e0226a400f82a111621e2403e401f93fa001c1f4803b0266) (ReplayFast.packedGroup 5 0x16c1f482e71062383c3ae89f9016e05bc05a8c25032a285439a8c47173601cc00f88bd116223bc6df8b85002a35fc024800500ea127c082803d172e14443b481d5181e005c0524005800e388c4ff89fd1062350c02d8d2d001220a46ca8049008200145b58911185d007e00389fb0b1e32740178c5d00022e7c36380af184a065439a8c4718e228544fe89f902de003413481bf017202dc4ff88311a86016c69680091052176c6ca8097013a01c4071848b10b22194430801f000e0034004800113f6176c071807110b221a424587b913fe27f44188d4300b634b42c78c9d005e31745cf86c7015e30940ca8735188e2e6c03981bf13f22d3c2a080b502de09a405c80b7009e383c17383e9001e31c420a803d00ca01e46bf884d0092053c03a84eb068a147c01d83bd181e36fc6268b97004e01a200fce23093e04143da8bd5105e20e425a8d7f0e7a283c438873916d601046df80c10c12066200bcc4d004100560038269010a00cc2a2400d93f2001c00689fb000202e4134854b01ea0c0400a8a0107ca13b43348b8102ae27f200ac00713f602e44fe805315c627fa006c007000227ec05c82690a9603d403880e3001a007400f88b100fa06fc58589f8801b27e400389fb00e204f42a58153110e00d45304001800e00bc00b8a01010a0024000842300e209a44fd80e3001a144407681b9009a036c00a89271232024c2fe89ff0f6e008a006c00713f601c409e849f002e002405580e31732270c2a6805f010e003200bc9f900e227ec09e800700e200a402a8017005204fc01c89f680ab0134058403d800e27ec0338035036900e64fd8071014d00a600380ab0a9a0a6c02f80dd140e2c8400889fc802f001c05589ff0052153414d805f01ba281c00b8b20805300f44ff8039000e00bc000810900e209a44fd804d093e02c44e1814d02aa144433a80ed005227f421e8079086a03fc4544039800e00f44fd89ff0002176c02a81bf016201640a6807914c62c840d0810f007222c43ce89fc80b3001c017810900e209a40f78511116501560388792807b27ec038813c800327f4003805513f201c402c854d02de00044ff83ff05ce013424f88c9017e00f202ac00701c200bc03f800113fe27e402a828d00e201642a680ab04d20ffc06f806b009a213202cc05913f9005e4fd8017006a026a02cc007000227fc05580590abd013e027800680b3001c00e807101b60282027c50b094a0262008c00713f600d41768bb8800327e44fe800701560a3402780110dd201ec00389fb00020bb401a8a3f00be016203dc003132501b60368094809f001c00889fb00e21534048816e8023))) (q (q (ReplayFast.packedGroup 4 0x1dec044875d185e2eec3c5809f093a00fc6a18b9b00e62e140eb8b9700ea01146bf8085022e0fe40084015800220140018001129a001a008c077000100366df800580be001c000801d036227e44d18009010602f43e989fd0fba00143ed814705e600345008d7f0002001c01781b100c2144434a801107d200aa008c001000e383c4ff8d431b2a20a400e8089005e31740d88c9d173e24543638525015e0f24623804500ea00440038001011201ba008c01113f2388c02882368023001c4ff8d4300b6321c28f802f18ba32740eb8c25193206546ce8031151900360038001003a27fc38f8147001a02246398d4300b634b44188d95005e31740078c9d07e60c4c5d882c113ee303c00487ff118a12d45958c2f0272383c05783c900c200ac6128c4710722e7c4588195189a2e6c0638031184e19dc012804711c22a2c00d8ae50a3e388c01681d6801b001c000834b06a200bc0d882691776144410340058002001c00e802f036209a42ad88b30a22006434a89f9047e2d3c3dc83bd041d00064fc8007000a27fc05c82690002153402f829b016e281c0dc89fd000e0044454400180e200043c94005801a002457189fa8003003400489fb15c6001c006800913f6163c64e81bf017200bc62e8001173e1b1c057826918e227fc6a189fd1a5a) (ReplayFast.packedGroup 3 0x2e846ca8d7f036202e4025852f193a15342a580911c1e22cc1e480890a22311c069869500ba321c3cc8b97170a010c0ea401b969e27e200cc9f7100a27e200bc02f18b900560058d40802327fc005c9f9000e00044a689fd000e02e40038001002200544fb8269036202dc02b800700020a140d88269023e0b9c0048ba100c6000c24f81050a2202243ae82ad0a7e1d145dd878b0596027c09c82e3007e23842578cb900150046000800d000e0014696817d05ce20c40048ba100c6317400a8c0f165602bc711855b0006127c64e8c25001e09a40d88285016a10a401b825d16160e3c2ac814d0a7a15046238e0f0a22)) (q (ReplayFast.packedGroup 2 0x2e40d88269001e32744fc8c25100a00dc40f842913ee01b40184005800e002c0088001117200140048ba1001a09a437f8483019a27e42eb8839006e0182002c0050002001c00681b10172004c2a5861302b6123c51d400d8002006400080070362006c00b80150022001c0178001001a34b45458a011052) (ReplayFast.packedGroup 1 0x140018007000225344fc4005800e0004002894d13f100160038001002e00440048ba1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080100000004000a000000000040020084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080100000004000a000000000040020084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080100000004000a000000000040020084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 101, 114, 157, 159, 174, 204, 215, 228, 231, 235] 0x8900080100000004000a000000000040020084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

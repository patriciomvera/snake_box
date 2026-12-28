import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf55e3258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xbe15c27847)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10d613266)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb035e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x104169) (leaf 0x14267d284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xda1341680d)) (.fork (leaf 0x19623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1025fd260)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13f8ce)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe6dc6250)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1478de)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x79072)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f65727a)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e88d)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x111e1c436)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba372)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14968b288)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda19416825)) (.fork (leaf 0x11018f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10760740c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd4da2246)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b66f280)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11fe38270)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeddd4254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0x1021f43a86d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13c8c8)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x20238440861)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10fe18268)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x145e84286)) (leaf 0x1de3b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x131832)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd159b244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13866927e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11be3026e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe9dcc252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12620c09803)) (.fork (leaf 0x19224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f725e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x120890)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13365f4bc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec4f89b)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe3dc037e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14d69328a)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16228448889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd85a9248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13ee76282)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13a844)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1626bd578)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc778df)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf75e725a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde1ac2784b)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10e615266)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdcdb2362)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1438d6)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1035ff260)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13766727e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8c7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1378be)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148860)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x640a813024043084)) (.fork (leaf 0x18624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x10215d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc4f897)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x10a16d) (leaf 0x1458da)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a224447889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b414)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd65a5348)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x11b806)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121e3c272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12b826)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1616bb296)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 44 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d653278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e440879)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615429813) (leaf 0x110e1a432)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb836e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144858)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda17426845) (leaf 0x105e04406)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a66d280)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb355f2bc)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11de34270)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12a824)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15b6af292)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x11e23445883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1346614c0)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c5b8a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1288a0)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d41c835)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1338b6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1428d4)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x125643484)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12c8a8)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1656c3298)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1021e43b875) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbf57723a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10de14266)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdc5b1360)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x142e7e284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2744688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe260)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e6627e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x118e2a26c)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe75c738c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x153ea028e)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x610a212422843084)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc6d8623e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13065927a)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2d44e895)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe25bd24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x149e8c288)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x108e0a264)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd5da4246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6565234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1398c2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xee5d53a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x15eeb656a)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0x1021f43685d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e8ac)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc357f23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c651278)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc33863)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110619430)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x146685286)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x140850)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb255d2b8)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x138840)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xeadce252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15a6ad292)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18620c21803)) (.fork (leaf 0x19226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3945a8a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14685c)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a22c448889) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ae0e41a)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd95ab248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13f6774ec)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124e42274)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf25dd256)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14c8e8)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf85e925a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc2a853)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x134838)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdd5b3364)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x145683286)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744888d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x103e00260)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x122894)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x137e6827e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8d3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11ae2e26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1298a2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf625e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc8589310)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132e5e27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c5b897)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14ce9228a)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c416)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x124898)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb8569236)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122e3e272)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf05d9256)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x161ebc576)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 32 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf025c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13d84a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc4087f)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11161b434)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b9370)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x148e8a288)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14227c1081f)) (.fork (leaf 0x15e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x106e06262)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11ee36270)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xecdd2254)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4294)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0x19623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1308b0)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x121812)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x134e624c2)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de3ac578ab)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11762726c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe65c5250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x150e9a28c)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x20230440841)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ce12266)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdb5af24a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x165ec4586)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x106a0b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xde19c27847)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10d613424)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xdc5b124a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1025fd3f8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcdd94242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13666527e)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2ec5b8b3)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe75c7250)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x15369f28e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfcdf225c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc658523e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12fe5827a)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1358ba)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14968b514)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1328b4)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd55a3246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x139842)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d5254)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1021f43a85d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12be50278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc32863)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x110619268)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x145e84506)) (leaf 0x1f63b4758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd1d9c244)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11c63126e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1498e2)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x15226444809) (leaf 0x152874))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f73ec)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x133e6027c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da394568a5)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe45c124e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14d693524)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd8daa248)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13f677282)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0xb9d6c236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13a8c4)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc256)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14c868)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10613f) (leaf 0xf7de825a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba16c2a853)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10e615428)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b324a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x144e82286)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744888d) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x122814)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1376674cc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac668cb)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11a62d26e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x129822)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1488e0)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x18628c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfe5f525e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x10915d) (leaf 0x13e84c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c4f897)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14c69128a)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x124818)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb7d68236)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12263d272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12b8a6)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x161ebc296)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xfb5ef3dc)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12de54278)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023f44087d)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1448d8)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x15e27c4788b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x106605262)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a66d4d8)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11a804)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e635270)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14a864)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15222414809)) (.fork (leaf 0x13623445883) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x130830)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x134e6227c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x116e2626c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe5dc4250)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15069928c)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc1c837)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10c611266)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12589a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x14167b284)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf3de0258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x165ec4298)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021e43a859) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10de14426)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb224a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x142e7e4fa)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba1540e815)) (.fork (leaf 0x19a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xced96242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x136e664ca)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8c5)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13783e)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe7dc8250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1546a128e)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x130e5a27a)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3544e895)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x10616d) (leaf 0x149e8c516)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16224447889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10960b264)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4346)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x105163) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb6d66234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12163b272)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14b866)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfadee25c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12ce52278)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023c440871)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x110e1a268)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x146685508)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x105e04262)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1408d0)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1388c0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeb5cf252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15aeae292)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1922a444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xffdf83ee)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13466127c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de39c578a7)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x128820)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1468dc)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee1cc1b833)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x133836)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd9dac248)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x142854)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125643274)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c828)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x164ec2298)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc2b853)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1348b8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x145683504)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xee15c1b817)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x103e003fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd0d9a244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e684ce)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe95cb252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11620c05803)) (.fork (leaf 0x15224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf63ea)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13365f27c)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14227c4e89b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc024e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14ce92522)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd7da8248)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13e675282)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12363f272)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf0dda256)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1626bd296)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150870))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfbdf03de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13d8ca)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2b44e88d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x111e1c268)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x148e8a512)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7a0d416825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x107607262)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd45a1246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13ae6e4da)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xed5d3254)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x15e6b5294)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x15623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x101dfc260)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x121892)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13f84e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac5d8ab)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762744c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5388)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14785e)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xea1942a845)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ce12422)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdbdb024a)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x141e7c4f6)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf4de2258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14d86a)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac61a983ce81eb03d4158877e82c3058462442bd82c2311a15cc7870f0a20b215ac33f10350ace1eb887307990a6614c8500856303f408186ce8547193c26084da81eb03d407b86ce8533228c2814297902a193c2bb80ed902a165c076859481e303c440a42958662206a149c4bd090503c607880ef0b250a3e29a812e851b0c1c40f428587d60a0e0b483d28503174c294427987d60f4a0b0cc4302c2311213bc4fb115e13f2137c64f09821362134c5770f51098e0bc81d08287050c40b42618cbe096e0b881d284b30c1440f410789b222bc26b40d781ae041c09740fb81f6207212ac26f1035094640a864f0aee0942129c68b0da1094640a84510f7e1652124c2e905ca04b2122c13d102d090e1ff8818847f1ca411f4241854e0aa409340fb81f61c1411fc72b025d08ee40b85b3116e16b211cc8790be108de1fe83cc846b1b9c374812884670f34118c2a50546049a07dc81d0e0203ec382422d84ea09ec096422b98ca31d20dec1bd15dd089e0de8aec844706f45754221837a2ba210fc1bd15cd05be0b78a02843b05bc500421b82de27fa10cc16f13f9085e0b789fa82ef05dc4fa421382ee27ca108c17713e1083e0bb89ee841b05dc4f6417f82fe275a105c17f13a908260bf89d2840305fc4e841ff82fe273a0fac00b138d07ce0da897483e306d44b941eb836a25c20f4c1b512dd079604d8952833306644a141df833225020cdc19b126906de0cd893282fb24940db817d122d07760db891283ab0a7c09341c78a8e16c20e2c5130a2a20b20e1c6930f121da20e0cb01160608c440d41bd95c6000457241b38276205a0c8c8150b36227c2cc418992962534033c49500ce207203dc07b103105fe4e5814f139905de4f489eb01d7154c40b80eb103105d64ec886313b5046e5028a070227044c08d88150ade205a0b7c9f702aa27e205dc9b9136e216c4c7409f8176268a005c00b1366268c0b6800b030206d44d9809f12ca25d44c3800b036a026c4d9809f136a266c4ce898f130625cc0de896282db25e442c897a813f268c4ad884d12b9002e0e0809f036a25dc0c08969036625640cc894902ea05bc0bb817f031205b40058c7318e22362005c00b11cd05b60b688f48313062447f417f82fe24320bbc177123905be0b7892c82eb064449d409f836a060404d81990336262c4c6897b12ea25944b3895d12aa250c49a81c302fa05d448a89171222241404f8902838724942788920838306d40c0809b133e26844c781b9130e25d44b381bd92a6252c424894c8373263c4bc885312f506de0db89010266240a0dbc175120906d64b5815112d9060604d81b312ad026e0da81b7030205f40ba89271252248448a89171222241404d8902836f066c49b41b5833225120d9c1b30336064449c41b38332251a0cdc92f000624c20ccc93d026a24fa0c8c16f030224aa0b7c17702de246a0bbc17f02ee242a0bfc18902fe23f20c4c189032231c463788d68323002c472418982da23ca0c0c16f02fa24620b7c17702de24220bbc17f02ee23ea0bfc17f030231bc63688d48303002c471417f82da23c20bec16f02ea241a0b7c17702de23e20bbc17702fa31b463588d282fb002c470417782da23ba0bac16f11ee05d40bb8c6918ce233a0bbc00b11b905d60b688ea82df05bc0ba8c6b18d223420bac00b11bd05be476816d902223a2005c80d11b50026004889d001505ae004889b0015058600488990015057600488970015055e00488910015001e004887d00150016002883d000d0556002883b000d05460028839000d000e0028837000d000600088350005053e0008833000504d60008831000504ce000882f000504be409880f105104b6408880d104d04a640788131049049e406881110450466402800a822f200c00541158ffa002a083c6b7000d040e35a800681ff1acc00340fd8d62001a07dc6af000d03e6356800681ef1a9c00340f58d4a001a079c67b000503c62b3800681df158c00340ed8abe001a074c559000d039e2ab800681c3149400140d98a46000a06bc4b7000d0356258800681a712ac00340d18952001a067c4790005033623a8006819711cc00340c988e2001a063c46f000d031623580068173119c00340b788ca001a052c463000d028e2208002814310f4001409f8876000a04dc4390005026600384370009025e00384350009024e00384330009024600384310009023e003842f00090236003842d0009022e001842b0001022600184270001021e00184250001021600184230001020e001842100010206209800880ff1044004407d880e0022038c3c5001101be1a5800880db0d24004406b84720012034c2370009019611a800480c308cc002405f843a000202dc21b0001016610c800080af085c000405581fe0012028c0fd0009013e07c8004809b03dc002404b81ea0012024c0cf0001011e06580008083031c000403f8126001201dc091000900e60478004806f0234002403581120012018c087000900be0428004805b020c002402b80a20012014c04f0009009e0268004804b012c0024023808e0012010c0270001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e00080130005003600080110005) (ReplayFast.packedGroup 6 0x7fe4de81b682370da408d8217041a27744dd81fe8237046c5044369934a0d264be8990831324440c4422b921e06220f9c22b03e60e6c62d41f383e6318a115c22b06920e6c62c434983e63182174c2e9183a0e7c60942e985d2309a17ec2fd18360e7c60842fd85d23092113c22718320e7c607422785d2308a111c22307422f1a111c2c517a1088611083a1178908861628bce8437086c11081c1161908861d38b1a84370e9459442198432086c0e08b0a84370e9c58c4219874a2c9a108c211043207045844219874e2c5a108c3a51649083e107821103822c1a108c3a71629083e1d28b22837b06f4107831315a5083e1d48ae08403089c100831315a108061d48ade83d3088c0f48313159d07a61d48adc83bf08840ef83131599077e1d48ada83bb077410d809d13c208420eec11b141906de0db8219041e08044ef41b78236282a0c4c1e9073206240ef81b703ba0eb2027c04f103108ce41083f904650a6e5cc8b9b05360bf218dc8170b6e0e5a175c3210635063e0d580db06d2063a0b3c14f05d504d609a8166868b2064071834886871e143c3834506850ca62628328852704d414944139372143c4db441189b6229c270412383a621ac0eb4121902a048442f812287ab0f54410409582a20252207c5ad102d10361ea8820879b0f34410440b8b5e205a204c59d10290aee15d881c880f0004342415d82ba1f52202c0050d7105ae0b58416861f0c3c40f430d861a207a185c30b103d100e0a884ba87ff1c1c40e43f38e0620721f7c00308ed0fb60ab875c85870b0c40e42c18582207202ec13500b904060aa8100878f05741e343e182422052029c00300a5047608e8814824b049440a43db829e14a20d0c1a11031068e0d18818833f067c40c4215800e08520d2c1a510310f5e2cc881487a7165440a43cf82d62002138c2711035099e133881a8013002440543bd879e2082104c135090507ae004841e833720542b687bf0b3105b63e2836f0ec90276104809d138226dc28789b8813b0ef40f589a302da07ac4d183bd013a066c4ca897d03d20e640c481df036e0eb40ee890f107e24420b6c98f132605b40cd409d92f202744bd411f83f6076a057c11f102902ae05780ab024d0f46326849309b90a8e22882a2878b28ec2dd8a3c838f205c2db81c68477205c11d832b0b7204ba135c81b04ce09ac112802902590f0e3e583c18f52232c3d143ad875a248a0f5c1eb13550e761ce8c38877f0e7461b43bd83d626b20c4c189129d0e661cc895e87771f1c3d443b5903201e4101819c876730543e68c1687632d5413e8b5687232e643968b9a865f170c0af812f000a04b2189cac903ca2b1a182ca9d150229e217ec73510590ace40f830510a20c3a0a0c141102d09b61858885060907f640f8313065e0c3a0fac3af02120e420f8c5730af204a20f2c1fd103106e60f381d2836b0acc41041818222074a0bfc0c501961b3a0bbc2fd0e5a20720bac26d103505be2c38589025104ce099844281bf160c2be8128813f037c29d881481372d541438b56801705d41d8816f02ee06644f3817f03e20794005809b030206d44e389b7139225e40dc809f12f626e4267894c813f254c4b3809f12f626e4272895c813f25d44b189731312266c04f89ae83cb07944c181f50176265a0f8c1f5017607c44cd89b1001627221d8c11b142105d65128a230762284c0ba8a14876306644f18213043a082e08d8a0e8333082c1d881eb136206640f8899c876327140f589ab1346270c4dc885d136d07ae0cc8999132e06e40cdc17d12fd06660be81e5130905f60f583b1076606640cd83ad02f90ece0c4895087630e644b043ad90360eb4490845d123d0eb640b8921008a247a1d4cad5000e2b5a1d3cb0f000a2c421d2c81b163a207c1278b1e87432efc15a8bc0873f302c3e08c0c873b30d41b78c32873731540b58c5683e731740048c5e83e307944c481f3073206044b241e583e20e6c0c481e487370e644b1419d833a20621ccc95b00f6257209ec9b71372148428d812e8277205c09d804d02790e5e2a385ae8647040c097431b86460c6418d84dc87271ee43d3438b81d601ec0ce4389897a12fc09443878f6e1e9a1c1c769118e1daa1c0c6ff10390cae40b832b01d216b21bfc819009e0dee039812c85372e645cd82e70e7a20720eac29b03a9069e0d3881886f31e9445e87aa86e70f4c410406585ae019416d43718b2e20521b7c3ed10410db627f80d306d714240974369909606321b3c81501b60514092418f8356036c0c7416782ce01721b2c36106be049a1b1c81b056a09c21a8c6df0dca04ba1a6c81d0e0a231c38340d389fe034c27d434b8e0220721a4c1ab0349013e0ce81a3009e0d1e0d6812c868b147428f882c86871e2c3c387850f1204bc28b851910590cfe5f9878d17e90ce639c873f025d0cb63db86bb0f490cae2d488168653122426c4327809a04b2192cc3b080230f209fc865027d0c6e247881c862f09ac40d43099482295a183ca8d03622a3a070c7091039033e06780e102510bae298852885c71b6c17140d181a2035428042e9983e0574610426383f2098a173cb9905d62e6a171c50d0eb90986327826085b30a2c1e942d5903e0c244458304859f15b43d342cb96e62e12162cbc902ae2f2a15ecc3f05790afe40f829d0609)) (q (ReplayFast.packedGroup 6 0x57e3a48751103a0a24187415b947628f40ad815f02590dae283836a893b061c028818a856320841f382b0808b011440d43f3898613721ecc3e907b105b6346816c8767055409740e1903a03841f9422b876613dc5e98b6316e22d742524199845628a440b8815142a05340cc8a31148910ee1d9849c883b13dc21d42278766089a162c4f705890da6115841c862712bc1894211895e08420c4c22b03120da45564219895e0862214c4af0851077611581dc8a5308ac0cc411b831208ac08d409d845602720e0c189045612bc0e042e3845606241714349845606241a441df831208ac25781df16d9087e0c4822b043d0e5e1158189072d149e0c4822b06d22a9a10bc22b0312085a106c22b031208320ffc22b031207fa05dc22b031202ea211c00b0845105e1d9841685d30ecc174441b8766106a17ec3b305f90e861d983a0887f2f4c21f443d97a610f2110c4f70441088e27b8bb3044514965e98bd48a472f4c5eb44c5898a131c09444098c9a1022012c0af004a049225fc4bf0b0604ca290c3071535147e048845906d914763138625025d102633485810c8d0bde40a840911660dc2177c2ef05ee20aa141c82107fa0a0a136c26d103d143e4dc850f136d146e4bc84c312f505f640e8b7905ce05f228cc1f903b1145e32b83d28a2b0624115820d0612085c1e28a288a272d0440d8b6116c614461d88b4909fb2cac59944f596ba2d7c1d88b2b0751078e05381e3024510863db87aa801708ac21084fd144e13e427a800a89fb077400544f9829a284a115c9d9013e276a0c4c18908a608aa27bcbb70ea22ed227ac199013913ce1e28a1489e31cfc1c044eb845e0cc416f44e98a12113424884e7914a136a272c50b0a1a20b2070c8a701c11346285865309c103e636980f90da1133e40f824b05670cc415944a596de2e0c5c884a4899709fc09643d987f60f62264c5b7025d12f65f48bf6897728ec0ac8a3c836f0f14514820e82fb2df45c68b9c817705f405d81b6897328ec2e28a3c829b28ec0a68a3c896f2e6417d8b9a896b28ec2e18a3c89670fa41ec433997320ce45cd44b18f7e1e92126c6970f6e03ba123c24d048e049a257caf10d322bca256c6970edd129621c845508762eb421e8221094912ae29b878b0ec512a61ed8128894f2e445d044a588822f5c24e84a397be127e5f58bf882ef05dc096449d882e0e840b0841904160af410e430b903e0c2c443828c893329ac5404495800204a2227c487041103be3b280ef0ed9075e0e8886903ad033622786d3019a0dc2063c7b70d2e1b4406386d88923113428484de89071edc23444818a0e126c280439587d60ef20fac39503e90d2e40e86970fc60d2a23fc4510f8a1b4223ec74908a2124c32b84d8837315b42c281b9102911ee06580c709b511e6283848d09b911a623384688343068443281a283cf05e40f344778f621eaa142c82107fa0a1223ac82106de05a41b94133888e04ca239c8190356038c23244718afe15ec094446f80f601e427d41db83f2076a236c5750ae204a20d6c819035a01cc0d0446b891e141c26e44698eda1dac3498537025d03f63b580fd0ec9079e05381e688cf1e243c5812e88cb20640d2884f034d04fe40b813f04890a16142882088c705140a4824888c30d741ad812688bf05140a4812c83cf07e40f3810503b5115e264820888ab2e845d182e7171a2ddc5be441f96f62e3a20acb7b17150eb65ac8b6c838307045a243a9965e2d121d2cb2f16950c4e18983a4874f2a4c553439f95262ab2171c2e314f90e765338a7c8737299c5414217842e295a08dc11b14650e6650c8a32843f046c516420f943228b20efc1df07522d6a0efc1c1074e2d1a0e0c1c103be083c10f8af88383070459841df872e077c20a8abe872f0da41d68aa886d30d241cf8a9486930b8c1cd8a7e85c70b8c1cc8a6885c7085c1cb8a58842f083410b8a42841b046c1068a2e823707fc08d8a1a82af1d140ab82e2865f17040ad832e850315ec0a7854d0a660a020bec17d083d06de0be89a7036e0da44df41ff82fa07fc1a489a885d30ba41ce441b85d2106a20bc417083511265f78bfc88872fc45fd444197de2fea21fcbd917c910f65ec8be288772ec41114439972e2e9a21bcb95174d10d65cb8ba488672e545d2443196e62e1a217cb75170910b65a88b6488572d4c5b3442984362cea0decab30379109e55a81bc884b2a2c550442394be29ca005c00b149d10860058a4c883f269c0ff417d883e05f44c0441f92fa26520f9cc4d03e5087662581f284273134628420b9896314204ec09d146d077604e8a34801702740058a388333077450e409d883e082c10e8213013a06644f2441f83ba288220ec1dd143d07ce62781f282c331040b0439d98620e7220dcc2f07390efe61683be883330ac1df42e998120ba220bcc0705d10bf660282fc8743300c17e42279802089a111cbbd044508865dd8220858b2ee416283a117850b161628bcc87532d0c1d3c1c11659086e57f821a84332bf410c421195f608421d2caf7041d070610f83a5074e2bd40e08b04874f0e9c58943a5874a2c820decac503790806561820083d32b040f44313957a077a10fc415043e0ea455d831315950ea61d48ad8882b2a941d6ca91073f29ec1cdca65073329541cbca3f042f28ac106c11b142d) (ReplayFast.packedGroup 6 0xe5e1cb8312893f110429d849f087514ae41080ad087d0f5e2db853507ad10be5bf8b8d0aba10bc5ce43db8a56150c1ed43218fc6120a188c29d0642029c18844578942115a1d6c6970f6e1f8c3b241c18382077c1d685e587622caa2f1c68b078d1786239837e8bbf112c2848410847712240f840ed902a11443df80ec838f071c40b812f08b208ea11bc29d046d17761b584108bb71a5c1c045d9902a1e2c29a857f01d206422e1ca270b86205a2e6c0c509b90196032804e8b87087c2e1434b89260d2a2e3c7490d2e1b4217acb9905ea2e6a2e1c30909e605ca27acb4110362cd45a484f480131d5400445c18d2a16ba07dc0e101f513c624784f08a3717042e1812e837f2a340df8a8e89170dac2458459081f22ac28241b5853a06d205bc0b70192103a1cac82105220e52277c151025d13b62a784df08a602ba195c4ed06d613bc19542f197320bc45cd442f85ce2dda20cc41905790c962e3881e8543124c23e85cd015d062e1508325085d05ce0b9851b031508ae1508325045514560b9851b0a2910ee192843a875b0a841d641898a3605cc0c44431854210c2165c2a10595046e28d811a8383146c0b981c085c7146c0b982e28693146c0b98348843f146c10f43978a3605cc1cb45278a3605cc29342178a3605cc10b40bb8a3602ea184c1730611108e0b98422801705cc0058a5f14e905861928160857b0c9415e45d785422dba2eac17314b917460b98a5a8b9f0a845b845cd8e92114c26c434b8e920d2a146c28d10ae0c3a2e5c337016209622e4c5470f1615fa2e3c333057d077e0b982a10a362d040ef45c5860e29da003c007105516fe3dc85770f4916f60b9851b043e0c2427c8216873f0e7c0f4403b807600a42a0433b867607aa192c32510310c16543830482ff137445084e0819705fc06588cb0dad06fe0df81bb025916ee0b8843e82171614085881682e729440b98a528a43206453c8a850a410f9e41083e705220ef22dcc821053a0ff42c942b190420a4415845b596aa1b7c5ab45939042164c1e64571973a15c2144c289050916ce29d8bea859f1efc16745b18b020f0a2d7c7890ed916b61d38312880f1e2420342dd85ba213c16f40f781ee040c27b45ab83f602c40eb45a987d206322d1c3fd0769083628d89a30a1e08320ffc51b03fd15a65368a810ad10b661fe82d88b4315445a6459d903a1d2424983808b371aec35e81288b33019c0c3407780ee0b5a2cbc7b70ed9165614e82828b27224c1b942af855e0b7a2c7c5d30baa04a22c6c353087d07fe28781fe8b171f2c3d345838d8e1b2426c43db8b0e0f6a2bfc77f11921e022adc09f01ba1d920c0c1e102e2060218ac3150ab50ece17a8739076515f60f48a97155515ee2e183ee8aeb0154096452382e2148a2b9c047033915c60d08bdc895f058c0ec41e9895e07a2189c4af062508062578200884f12bc21341bd895e06f20e0c4af0381077e25781de87c714dc1b543b3876604b2026c04d009604920e8c1f903a10f761ee83e3006d128e16f803105ad076e0f081da885f2ccc5a7857108562dc42178b8108662e4422e8ba10882154c251843a8ae32d3c289456f87222e222b5ca3b0b9628f22b4c307152d05ae1f2816a81372d545ab809b099503ee40e852d01f5038640e872901c106be233869d0f0506a60d781a91055159e5aa835116ad1596161889f08d512be55c81ef156d0276257809d098e28c204ec09d1491131e51d8a3d145221bc51342a196d60a845b443b98772206a099c4c70265158e29c86970ec90256064812e80c71d9c462876a806f052c0a3882a806b1224104402d825a0d1c0318035006e00b404a4319903e0a2419883188ac328541cc8815148a291c0a68a27041d0c6640f823d0631076e0b181da8abf1304323455d973a2e7c1c88b8908290a86150881e81c31a54070455b863e20aa18cc319061d0b0e247850709bd0b0640e82c110960b0a291c1d310aa076221fc82107d21522212c425150a29e221ec3650799035626d80d509b10756006801303aa08a419882d6883b107421f4223844610fa108c223087907a60f4821083bb077452444af813a292a21fc523087d086e2918be084330864257821b1679156610c8b388aa3086459b4221975e088228fc0b30aa10ee63e583b9102d07be0f7865f1029102626084088917023c28f41b98b0206e222bc5d50916115a22dc6bd08b5155e1b7837287330da41cc40f98f7e03e22aac6970f6e1b422a9cbad04410cae40b87cb0655154605a8126897f14cc1ed445b88b612fa292c7890d3a1df2149c489052502b61aa8357024d02a605480ad024d11fe34b847e88bb107421e418b841a085c184814d144d0116022845d102d00b6016802f03150b165ce81a18a4a2eac16240398342206201bc037007e062a01ac0350072062a2a7c4dd113e137a264c5b909910f3e3ee83ce8a971b34595454990420ef4447840c8a8b04340878126849f093c40d454180d604b228bc81508a2145a29fc3a10947148c251434783560d1a1eac82107f605a41ea453d88ce1e0228ec81b02ea220418b4075951a1474547405d80ea017229dc52317bd14b6247812e89ef1e0c45b877c880f1d9c459876c878f1a7c20340718f1a0f1a037c06f00e220aa07fc6970f6e1b6406380ff025d12964108179046d))) (q (q (ReplayFast.packedGroup 6 0x11c2157c817020a19620dbc369102e28a451881b6855b0ab415744bb8986096224bc1ff06d228c42ff842e87d311443e2859e877b20841f4834f07790ed63a485f4800f001c5cc42098e920ca20adc4970411054e51d8a3d02b620541e288170976054a1a4c81901c60ed2184c149007a04fa0c4c1ff06d228c42ff820f061218045318349031217141cf46458e92114426b427588e609d432244cb88a20dc2143c2870995074e11a81d28ccf05a440c447f8d2a101a13ac27508fd14d63dc85348ccb0b2c219466382d200e232fc5310ec9196e071812c8cb300dc0a045358a6a1e2c1c1464b840a0cea18bc317103d11fe1128270862f0c5c41043f58e9211fa18bc3f506c2092c1af851f057d09f613e83168ac71f8c2b143f584960cc414e84cf057e0c3c26687510c9e177c2b2829d0c960fd41b787b9051f119c3b585c1051d177632785dc8ac71f142b140c18662010c03c8203015603022afc64f0abd054e0a9812c861b02ac18641b7836e13e42ff46538896104406482f68c970fa41a983f582e20ef2034c5350f161da2030c06100d205d20e2c7850f0e071219dc3f50675103620688188c8f01840348362836f0e642ff81b7096519161bf803d04f61472320c4510f7e166c368437786ee2f9a11cc7e30a6612fc249864d01d608e40d2422b952e08020c5cb4d08560b2c5998b49045618d40c58b5516ae055437283388c6b2d3421582cb1666062c5a484b7013608aa317c44d0a12136a2cec8cd0b3918b65b0843085f3073405a83d6800f2e6c17c80068c07207c30a82bf06ba147a2fec1e10bf9100e40d8b410762180a1c3c48f080507ce2cd838682c305840f9418186c20d7c28f818083d3023c0f4462986d605fa207c7c30f0a1db2110c1f9081d05f60be82208c1f15645a644a98c1e159a238c4710951090e121861a8c23187c30c45f5891e1cac38543cd86de15220bdc81907fa05ec2fa421d86de0ef2105c20b0439019610180790666019203bc3fd00ed09e61458278816f205c05b861086fb0e5444a861a86ef0df41bb83cc8c4f22541de460b8176083a154cb610b450a9e15382a90a3e182a30ac29d0c29186e14882788a33041428c443b9852174421a845d088210ec5fc8beb0a76154c5d08b9316fa0a741428b768c2b0fe41e645cf820a0db22dac10d0c29109e59585ce84ff289c40b8a15102a17ec2e785b504fe109a300ca6314d60e6c30045d597262e822e7c3a50bae2d041d4442782a20d242d643d5869e0fa41ea431394c60d242d685c506250cbe1978a3a857f207c19882be880704bc11f8402852b0a5440f415f82be207a1edc5d307b508662138218837b06f410c4429884e10a2109c1bd085105860b082128417058410544318b9e10c22e8c5cf1705168e2e78b8083bb07742ea409d813a1752100cab1040112ce52385d08803100440c443d82d212ca1f3c3e710410f5e21e8820863b0c7440f41ed83da20821d1c3d710290d2e2d1881885b30b64410416b874605aa146c34b1039032e146881e818b0314065442f8c3620620bec42f02f915a62b488188a8b05e42a2462588b213fa18ec291063a0c2a06cc543025e119c0e180d90afd150e3c585430afd0fb61a183ed057118661a18467091e05fa1e7c74d079d149e614861883b704140ed43138a4e0c4a310cb4d16c1187e32886490571187654b839e8c3729e42b4461997262e842a982230b72075a14dc23f08ce0a6c097448b813e061a0f4c091091506260c481e88b571edc34b8764895f0fa405683bc881f0784257440d87fa17821b6c1e102e20762120c49b0805064e0b185aa821f0dac207836c81bb0784410817907d20374087882102f202cc05a80ad081a064c1de81d9021a09020ebcbe717b60cfc24f41d38b36178c094410f83ae074c0c9810d021e09042c9461786120e6a30ac10f048110160bc85aa85e31c94391877a85371a7434a8404800f0bc4003829a833306642e845618ac217422ebcb5f0bad161e3db85870b3617da2a2c545023d184e40b8a29029a077a2a0c54105bd0e261b5838909bd184622c850480a705240294295849e0a52307c15501350e9e1d383128c1b1edc2c54495892a147a305c54503a518264c78a15102a268c28781728b2720840bc85928c0f086c5f54311866208f418843e7815a0f9a1d3c5f1074d17362e684d88c0b285440a8817145205342fc4603969217ea300c819060e2a5a2ddc5bb104106d641083f9036904e65148139144d17f60b8835d06b617f206fc0df078116a640f80ab06490ece5578200852b0a5415f42fb85f60eca0b5c31f02d5037606e85a88a83128c01585408bff29142e8432f865e28f22fec51f03a501de15280768bf72d742eb41c5838a119a2fcc20f06110ace40f829d0566207a127c24f103d17de3d388bf0f5510863db8421117e1e9a0b2c81902ca17d607283b480bb02ac02e45f3861229b22f8c309073917be124837a877f2e645cd84b707650af61df82bc89670ff425945ed84be2caa2f5cb3516910ece39f83b28bd32d742eb8b7c8bcf075428f45b78912166a13fcb5504fe2d5a27ac4f50bad157634b85968a37156c0574151947628f40ad81510a350dee16f82db044a0dea1f8caab03d10f7e11482d68543193415041ed87e20f7c1b9416b83da05aa259c0ad0965) (ReplayFast.packedGroup 6 0x15fc2a681f2810b021439280d2810b06bc0978085082222842354085903a0fac21081f302fe1aec0428067091503a605980b51042205c2c083650785034e3938500806b1ba401a40a38a1a1d4c28040258d3a04bc1b5802502b5020e02283b90b4e06ca000c0d3000218ec31f8083065a163a043c76d116a1da2041c0d3000218ec31f80870106072c40d87cb039e0ee402281b3008e207c0598247066215d2043c7a30146020e043808281b32ccc32940d390420d841af851f103d02861718307073d00c640b81410062117a000c81f016a02cc0008365104100063db8000804b1c6c38a8500800313340e685d3004a207c05380a1081202cc05a882108c20364326817f090e123400087a50782166c1ed84bf0a661dd40e18769025e1b1c31740018162073c0e584cd0c6e05bc2c380010772147c0698047115606cc02284fe81b3141c28483210f6e0024284850701b21f7c24140d98a12141c23380e90a12141c233881d103e1a74241836f0fb2208427282910f8e03641b940e986d614dc3b587690fb213943e385f70afe03a4360815c80131fa433587c90011036620087828143207c05980b50ba607343fb87f9104211843db81fd0f2e02842838509068609dc40e829101b21a743c184010aae120a06cc3430afe0dac29b80e90ed61da43ec84e50d820572050c7b703fa207c41087f90fee18e432180b1014e19342e981cd0396133406c845707a210443a180a104ca03cc094881907fa08e206cc7b703fa1e5c40f80b3016a208423086390c8602c405380250c9a174c266881d052206143a8847907e6136c243844d01b207ca0c2c30f030a0ad402b85010a3e12840a7859a830b207c40e8291016200940e681cb099a0c3c15a850109fe01ec25080a3049206740d383c9030a0aea13bc7e30b820f8c1c142658fc61704249876d01de0ae408780a508ce188c120424981d6011c25f849483fb190c01285f70b160ee43e3881b102e207c41087f90fee18e405880a70c9a174c0e781cb099a199c0bf8067090e124c40e80d3052222ac0fe84ff008a15d40d9824505fe0cd4023851f0002015c23683dd0575034e05881cf039613342808505056a01142ba40258ba6073c0e584cd049e016c1c680250f8217dc1dc881f0162147c02382490c721fdc3fc87cb0f8e034a124c38d049e17dc1dc84090f4a06cc31b804504921c6439082768493093c1e3816f0942113a012c05b049e174c0e781cb099a07241c6881f014e02c428f8303008e009432186390fee1fe4210860d07721f1c0694025808e01040a7838d049e16fc09288150812205c0a280af004a0a8440e8249049e16243db87a484932084127864d0f6e108423b845310361e941dc87c90c6e06cc02282650492128424384fb0a0a041c26887530a0e14243a78658849304a41e388190e3211bc1fe824881a706cc02280d311561414333c5070ccd034e27f80d30ccf142427287d90905196641687d908d1194e2018b7c8ba7174c410835506ae147c40f464582fe18ac27f46278f961722163c81b06622e6425b822d00b20b1c164855f8092147a116c81b047a08b2297c52f08c9145e2bb855e8043016c010812684a71d24129446d902a11b43e285390a2d0336066812e8bf3205c0a4865887a711441e942418a0e1cac120443d853a10f22e9c1cd087d16f6198830e89df28a440b898f0a1e16f21a5c3b90a39039640c80e50695118e40b846302810926145824905c111f623e8657092622bc3224141902e05044218142897312e4277815283c705c40f141d18aee15b408981d1102d14a640f824b057d03f629c87b901f91456410862706e5025620880d501291036333840c89c717e436c44af87fa0dea24ec1ff093905ce28a8173102911c618388188877130424787490a0e114432784e2870f025c0468093070d0fc621d882083bb077451d809d0a522854509886d147909d613a881a8473174c11c406580ca206209fc13f102d0216042847087b3194c40a421782d20f620cfc21707e103360668814826712bc410408b8116067a041c0830265013e00e804e8c37186c410437d86fa208213cc2791041185630a88208bc71b9c2f143d587aa208222bc6e908ad05de0bb8b988b8b17140db465b803200540a9401b803e006c0a943938ada0e4a2b9c1e5033911de3e3847689db13740f784ec82b712140ad4049809215ca2e1c7d70fba20b22bac26703660164023851e893b170c24e422d845a09c2297c141004615d2138c81b04aa210c13843538f720a3a17cc0b305f1055e397875302ad07d61a981f4852f20543df8451052d067e40a81f10f7e14ba018c03f0062067a080c1ab028a04020bbcb9b096e05da0d7c09701221f2c0d74659807a0912297c52f0a2d17e645086d4832304b422f8159032104ce35e816f02650c3640f8337061904fe09f8141007a196a011c141004606ca2b0c64d09b61374226848d08cd06de0db85608beb208414e8592896315dc25842d78026003411883fd05ad0d8e40d82b506c6210c12a44e18822138426d80670ea20aea2e5c5cb103d0de63db83788b8b17fc1e28560893b289c40b881514260f142fc449782e20fac24e43c78d1a0f1a1f8c49707e1167e5cf81a0875f0354264404f802a00c4027432780560c9a184c81702120ebc18444718a9a)) (q (ReplayFast.packedGroup 6 0x2a201ac467025e1a4c2cb402d81c605140a0402b846e2082012c05100aa0492011cb410ab22d3421585130596168c5c8843908ba11045d085530a762fac5fc83a105d2082c15e822717ee2fa45ee81a1173a03645c64001903e20640008821039a08da00cc3d3102900163c5877c8003208440f8001039a0724002802b0082056c32781c9039e174c0008035000a008c05980b501620d9407481cd0396133400c80250f120564233866b0cc200b42354041902a063c40c402d8e860102015c1c9039e174c0008035000a02cc05a80b106ca03a40e681cb099a207400c802500c206ec01581c9099a07340e785d3000200d407480b3016a001440e81cb01620d9400c802500c206ec025802c805706341e48344804b008c00f80170706027c01283c9068900960c683471031008e3e087b906cd00660aa80910a12006431b862b07b220641a280db03560f240c64019821e07a402280a50276177420883b906ce18c431987c10f51001607480b3016a11841b28bff099a006440e8023103229e40128509000a18ac2268410800b133407480b1000a023c000898f0a1e268c00e83910ba60cfc5f38bdb021e07a405280b9145213bc2ee8a3d142a2ea40e140259032008c0028019103a174c01280eb005a06c40308057025e039c3db8382804b206453c8023000a007400c881d016a02cc1b28bff08c200ac097843b01d202c440c8a79003220740118005016602d4230836517fe0074015812f091e126c1b584cd004a05fc31586510c66028c0048610804b0004074898f0162143c4d18609006a20540a68a150ba60cfc5f3857f0f9628a40124057891e0902016c1cd03961192015c00101d2263c058850f134620742e9833f17ce00d43c585350afe205450a86090f960534514802587222f6c5d481c280470064015812d0006207405980b508c202c41b280e9006a174c0e781cd039613340348023004a0ff440c4025834a068c075804700f6147c0108059005a069c3c08467091e0092020c61f057211ac08a83ce804b12043aa804080472064001881d08c20d940d8806101a605740cb816f004600942a1805682bb206414e847481a7000c030855c80af015c097406990320064015812d0006207405980b508c20d942e9840100d206c4030829d08ea1572034c7e9080204b400180b1016603a401a81cf039a072c26681a5034603ac023807b0a3e008402c802d0afe119c24781a7008101863c4878b08ce015e1b5849b070d01063c4878b06d6028c30f817e805b206c01e8174805700d40e580150819006600081cd03920fac00c8015003a00b440c4019816602d423081cd0486073c0e58019000a14940f5812c803300041f58a6301d2263c0ff8369013a29bc058850f1346046c2e28521016602d423083650846109401a85d3039e07340e584cd039200ac00c817702ba1f2c40d84ef01361804100821901a6015c1278021047a0c0402080471656061c041855100ce021421880610f6e2ea45958a2916820a4419f850f17fe2f9c4d18bdb052e20640a6806917522d0419f850f17fe268c5ed8451142a06245998b490bf60fc2034c5c703fa1a640348a1503122ccc5a485fb07e107f640d8463058101861b5810f0c5605fa02bc15d077200ac00c8177052200041f580e900ae206401a8297029a02cc05a84610ba603a405889a302ba1f2c2778a29005600640bb8001067e143c1b28bff17ce263c5ed815b0a6a2ea450a81c314f1015e1b5805700c2206453c85d301d202c44d180b3016a11843e584ef14520cfc287836517fe2f9c4c7803500022f6c3278815142a2ea40a681c283d703ac0b7406186d603a4266817f09c21354226812f08d6056a02bc0b1039a13340e4805700c2191c28f80450082166432241c3860e298c21181ff06d20274537842502361714290860104020864069839d073e1564042843107e20e5c27a415d816602d423083eb06ca174c0e1878b0afe039c3db838302b9070e1b580e90002174c0e684cd039206cc0bf8067030e027c0ad86fd0b5506ce3188633078106161278420805702cc05a8461000207341218365016203a401a81cf039613340e4812d0006061428f802100b200ac075881b007a05d40d381590f0100ae0e484cd039607340e78001006a03a405880b3016a11841b28243030a147c02c80210006008c0d38159004a15fc2a1854d025e206c0a0848100560d8a0bac3b90f960914193817482b302c407484cd08ce0564247815a834f18dc31c83c0830b000c1f5814f0082011c0c38067004a1e2c233836b02b218ac0bf415989361e2c1b5848101461d5430f817e804b008c00187830afe1a7c40d8185028205240ac88150c9e1ee42bb82f70f521764222863f0c72009409441858cd217242d2810e80470ee43e5802282df1a743c481af0f060ee4011415d839a20741f582d91031056e40e8821039a0fac16c881881e70edc0f540e9814e207a069c81b1682026c216408590362d0404d8620806b00d440f80b5016611844104035903e205c3e585c90b0200040e684cd039202d405980a7016219a40f480e90c7e18cc3fb87f910420d9404288170cd21f2c2e484a101a60dac0d78243006a2072069c4a103d21f2c2e4850101a6128438b824305262072069c1af025e12140bf4085810a205c3e585810686) (ReplayFast.packedGroup 6 0x29c424e8a6d060a29e42b482010ba6001415a882100020a7405a80b306ca073440c83fd06e60dbc40b87cb099a002c2128219030a16c431987b70046043c32d80e9022e2072011cbff039a000441083fd06e60dbc61485d301ca0cfc5f38bdb000a0ad45c481cf039213340d987b71682207c5d482b3019e043c05080e90aa22de431a402188a2193c1fa82090b350036410881f014e174c05980b506ca0a740e6881907fa0dcc1b7800d0f9613340d987b7021e03a413c881c802702a41a182a2801b20840008005056a206401180770026205400683fd0ba6073c0e681cb099a207c053829d05f20dcc16e87b90c9e0dbc010881500961d4440e846b07b20a3a010c30f049e061411e83b907ea0084172881c8047004c5098815001a28a441080411346000440c83fd14f2174c072833f17ce2f6c00282b5039e07340e58059044a207c5d480a7053a011417c851f131e13bc09387b905922ffc023850f02a62e64232814100aa064429c81c280272084009829d103d004e0e781cb103200b4410800107fa001415a81cd024e004c09684af044a01ac011805b04e1008e41080230002208440c83fd000a0ad40e581cd024e073c0168013025a0dcc257807d05da04ac01381cb104204ac00282b5039e0ee440f851f030a011c1878141010200da013c0e7008e0f94157402386c2039a009c819039e072c2fc8309029200f41dc8143008e004c0e68001104220641fe837306de174c00282b5099a08a402d81b30f6e0acc187810f01d2012c40e40138a3e207a006c001104220641fe81cb0256001415a81cf039a07240118011001a004c114805f00b6045406984a306e601f42bb8271102a01ac016812d08be00c401d802707c2065410a807f00dd008e51481dd104201044d180bb036e29c4290800b084a008c5958429000220641fe8a79185203942e98bdb000a0ad45c481cf039615dc40a8605005a15a4100855101b204ec0238361009205045ff807308be052404282f5086210cc08b8b770b462e445d0821103ae2ea42a9413b8a3e207a08bc3fd022d008e09d85770046207a09dc577102904ae1db833a8143263c28780a0824f2064039802f0345010640c800101a2010208bc28b0bdd008e51481dd033229c42908a15039e072c40c802d029a29e405380b1131e18244d1850f0ad2080405081cd0002208440c83fd053a0dcc1b780b3016a0d945ff80a70ba6039419f8be717b6001415a8b89039e07240e58ba90632033c5bb80a7131e07fc1b4809d001602c428789a30236171453884250a4210a41638022822b08a402f82dc821f1a4c2d740219032128c40b852f027e011c09580e30a82008413940e98e921a5c235862f01de04ba072c0e501d103e6009800d10420d6c11940e9839a2084073835d0c2a207a073c51f103d0396072835b1041039640f81cd0c2903662158b411699034e093823107bd034619e807904520b5a05cc1ff041d02be3498789010d028e51885fe80a3206c00e801f00a1024622880f881072a1454d403f8f7e132a017c02f007e0b6a030c24b0309015e2b584b880a30cc4116404d94c60c1c1cb400590420014026881f05f20ff440c404d90420a7440f40059042001414e881e809720841fe82ad05b10016002881d039a012c002881d07d62082025c2d91031001641081cd009a001426680510ee6207c053804a80a30dbc2e9855c809b0dcc1fe881880971d240d9846b0171011600081cb00ad0096012804d08c9001640f804b104201440e781cd0396133405a80b30162118405180af0772206c19880d10122020c0758047000a00841b58575008a0182041c091039a208414e80d106e60dbc057881b099a072c2e98051009602c405980b508c2028c40b81cf01060184284850706d6119c00280e700c502460e685d31042025c04c829d01a20dcc1b780910069034641083fd103102be41080af07fa2062057c04b00a202cc41080b508c21e0c3bd80eb039607341b280af00f60672057c4cd0f161e241b580b10a0218dc31c83c081471f2c27b877b10321e2c3c483fd06d60e2c14c404b904201442e981cd099a207c05a80b3014e02c41b280a310420a742008373015e012c08b85b080971d242d886330fee19a41b7846b00961572057c61b1039028e40f80b5104201440598365039a0a74200837306de174c05186370c7202bc1e087710ab902be30d881c8147207c05183311035028e0e481cf0ba60004028881f014e208414e80b501660d940e6840106e60dbc2668b89016211845f38ba9015e028a067cb2b015f1edc40d823d06320c3c0af881d04ba097c2ae85ab0b821e2c04f836b054602ba051c9a310420a74200837306de028c31987f70ff2033c3b88343030a05fc0af80d10171033e2ae861b1039028e5a0881b0f6e2cac5ff8401014615dc2df845100d2145c196824f0d7a1dc40af876b019e09ba051c98f03fe0da404e850f0236171453884ef14da0c14005842508521edc514881718520cfc5ed8815142a053421782010aa209e440e8b770aba17043a4818b0f16028c0c440b98c5e119a054c55d0c362072051c36b0ac101a63dc826880c302c400081cd099a0184281804700f6179a030c4ff0a0601ec2b9405783aa157a028c82100a20a7440f4051894a2062025c467038a1892020c1cd01ca)))) (q (q (q (ReplayFast.packedGroup 6 0x46408b41898982193c2ef4107931e143c5318a130176041a0a2c3fd0049041e2be8470819b10440ea854e80af17ec066801f012e015c189403197122cac5a0881b03122e645cd84b700621cfc254857d036503b635d825280132054410854900920d541ab851f052a00240f7864f028900263a4881508a2041c244848f03e220543df80ed001107ae16982cd06e5077e04e800a83bb1d24247850709d9030e06181a883af02c419b82d483ab07bc2cc41c7902e1f2c2b687490aca13240e388a30636102c1b5854d0a9e072e24481ca839f03dc36741cb88b6074a0dfca63084e17ec00f80970395035615480d5003e005c0df857c801b263c0064185931e268c0c241cd857e02cc21e41cb82a2057208cc98f02310696410881f0f9616ec1aa83570a3e069415f41bd8c5a050c1d884fc834b093c167417d82fa06765f381bc801b268c287800c8133298c253819d17322e6c25b8b8d0e7e0cbc5be815d0131061628781de82ab20641838a7914c6263c0aa85ac829320640a4818509e602ea0adc7b90ada1ea20a5c0b3016a0f9a0a4c15b1031051e5c681a4805b028401641458796048a01bc149028a052c0a38036838b12a40d941b78b662ffc0db41c3802e0efc0c440a3814602920cbcbff0741036617e819701b106f62d9833f037906ce3078b33027e2d2422e85fb088201cc0d941bd888206da051c4f9014506ee25382cb0aa610d42d9841d034e06da06cc1950415025604a84f901b1062621984a708ba06220dbc19917f206dc10541a58ae206920d9c1990aa606cc10541b7874206520d9c53f032906c65ee81a48357086c22141a78a76110a0d2c53b17d9068e5c98ba283432e4421b419d97222e8a005c00b084906666148416832f30a420d4195985210620c8c27f103500be017881880a3014440d40bb815202ea0b7c16f103502a605280a8807f00fc40a40d981b217fa0c7c7cb0b021ea20c6c2cb086901761fb805c8317004c29440739712062a01cc81f063e0c3a017c073005e00e20c5c45501a62e4209fcb89086e10cc5c882e716ee0502069c13f01a50146112805081332cd42014037895e0bbc01b4031951e00c4546401f803e007404d408d811a023c2b34097812e02642b34017802a005c04d41898aa630a424f41858c2e056a0afc81b1032004c0ed815e808f011c5be4177811e024c2344175847a004c15f41278802049a0b9c24b03e905be30780d482832ccc0a040878b06021a0afc8150a7209420a0c0c5028104ae40a8539025501e640c807907fa198a043c343010d04b60098aa280f7289c40b807b043e04b20a9c07b144e205c4d1898f0a1e087c0a9415d903229e418383a681ab0aa428880d482b70c1c2be40cd8806109a004c815001203320accb350749055628780b682a7268c209812c8137026c40d4143827e033a016c0a5005a285203dca2700f5050606a813f96822d2209dc4c10ac904d641083fd0be904b62f984f3015104ae40a87c50031029605285ff0966131c05c412786de0dca08dc693080d04664d1850f043d045e2f884f9016d0456082822081e71f14256403788be0bb4179803681d702f429040e7903229e41838a810455025604a85ff0966131c305407b80f628c4259802d142a182a072c81d0d2e1f8c2ce828c80fb002c05e84250a4201f206cc07b023503565b185a281a72d8c2e840cf96c610c2065c55901b103162ac8b4e817f154406c409d813a29ba05ec09d14e1002e04e800a817705cc1cd40b782e60e72054c17314d902960ff8398814307fc1b4409581760e62048c0f90c06208202cc059103901161258044811708dc4104089876e192a042c58d1041020e1a78216801f0a7c00740818d76178a03fc089011501f61d981bc80f702ec1b44077903229e4183808280df078412d406b902a013c14b8091025d017e3a4809480bb081c1a080f280b71ecc1dd40598fc6176a02ac44d018a135a027c45101a9012e11a83b48093208414e8372808f175c5a083a8807b08140954011807a0294281400f8022003c02e403d89ce137a018c1b1103100263a48090800b00c400481ef1032001401e40419682206c06c842d0bca154201ec82102d200ac40f40059036206441080d1104220641fe807902d207ec00281a30a8a0a9409a818306e5002640f80310c66208414e881b067a20641fe807902d21944324861b005616e41b9881d06de010401e8259019603e402c80bf017a1d4417081a3033a013c133825500121cb40d580eb07720a1c2bf82f107d90116127837880832074127823d0e921edc34b8555018e03bc269823f070100ee40f803b104100f640c83fd00f216a412c80bf009100ee11b835f06c20e342d4403190422064202881e805b205c51383c50145009e1d78370804b206c198827480471d441854013903e00140e6802b1031003624e839c800b001415a8821103e0a742e9800d102e1f2c05a80b306ca06141878751014e073440c83fd06e60dbc011806902321fdc0094023801a205c3e5881f016219a42c084cd104220641fe804500f602dc0e6829d06e60dbc00282b50ba602d40598365030a0c3c3a8850f014e073c0e481cb0046055401287c10f52043c319832b025e1374235847900ce125c40e4023942a003451381dd103e029c4c781ff06d202c44d1811b0b8a) (ReplayFast.packedGroup 6 0x16e440e836f07ca2f6c2ae85c10d2e1d242ad803704221e2c1b580e9054607bc50a803f030a2ffc0be400d902e20641fe829d01a205ec03c804300ca0304055830900520a542fb834b048e003c0c18282800b207c01187cb00c2004c15f40019656263c0508a6303be027403b842910320c1c53c833f17ce207c011800900ce20745bb83910002268c00e850f01ce2a045d480bf0596005c0338b771656263c0508a6303be027403b84290012000400e80e7017e0b2c011881d175229e4540839110320c1c3db881f0c4e003402b857d1666050421a8b41169200640118067103a000431380091032130433481e90d2e1edc002881e80332ffc0c7852700422df450a820d037d005e40b8a29029a015c08c857d02ba2ccc0a08427086a2df429385d517fe154c0b9831704462f6c50a84410b66184c5fc841f003100360118001098219a40f4862700ce2ddc595898f0142298c0ef809d00ee10a4004801d01ce02fc165881d175229e454089a307221a5c40c83070f6e207c006861d16822ccc0a08b49086a005c5be8527000a2ffa00bca270a1e29e440c898f09ea17ec00f809702a2071c50a804c800b0a74141802b0b720dbc1c2838f0ab6077401a400180ce20741c88b771656263c0508a6303be027403b842910320c1c53c881f0046002401d8bff1682000402b8203076602fc2d082cb002e1d243db87cb0b02189c0c7860d0fee1fe435e84c1000a11ac3178619053615fc361854d0652074a00bca29014629ac540857d01aa2ccc21a8b491752149c5be85fb003e005c20640018046206440f8009102e1f2c0308000804316043e587490f6e114432780210a6215340b383e901ea18f402f40018b9616d4000403b80762062033c819103e0a441424057825a076a01fc109070a049200cc2c500320362013c1b3011a2ddc40e8b89036605040e1400183c2000408f40238012009c082881f00460434088881702161edc07c851f052a162a018c81d0e921a5c3db80c70db208fc081852d0701008e004881f03c2009c08682a702222ffc0828817021618345a08b2b131e298c0168a6b102e206c12785cb0a1e2a8c4d18a27023205245998b490142077c109809d0a420ecc05f85a1037a2ea419f8be7103203745ed8289103a2ddc0a0802317322e6c25b83910e7e0712011c697060e143c1278ba910361edc5958a63131e10d42938b7d06620a0c0c884bb06de008a013c81f0012009c2fe81b4804f009c40e8697103e1edc004881901ba00c4077836f0b2900c64c78a630012078440f8523003a206411088170a1e2a8c4d18a2702320524050809d060a0ecc595802716ee050403780dd03be084c05f82cb103a1a5c26187b700622a8c4c780a114c6027400481e1103e148c00e830507662cac0138b770442205c28789a3144e04640a4814116660c1c0ef8213017e0b2c40e87490d2e0db40f2806f016a02cc261839103d210d411f8a79001a16b42138b7d0baa2ea42a9803f05560a9c1ff814f039500c614e802b050606041b78bff0eca16bc0748591142a02ec5ed833f17ce2ea4018403f903a1d2434b813317b611740ce8bff030208741c0848f0069009e40f82891031007628789a3131e29ac04a815280332f7400e40098012205400c881d07ea093c048881a80471d2422882c30199006600483eb05161452004c0090982002440f881504a214c4010881d0522006440d801300450066004881504a214c4010881d07d6027c2bb864f007e114426d84d90192019c035818703920a52004c815039e0fd400484c3052900260e788151752207c595898f0142298c0ef809d142614842148aa3076602fc19f8be700122ddc16580271346143c08380bb028202145ff801903de197432a80b1024602cc05a80ed039e1d2440a8451103e00640f78aa3131e0284531809d142614841d98b2b03be10a405f800916ee0b2c013850f134602ec0838141010a197432a80b1024602d40598bff16822ccc5a482c317521f141c8843500ae044c0ec81f91031015e02b8b7d0baa03dc2a980ad01a503de21a85d50aa6088c0ce843f17b503b6018852b17b5034e1118bdb0339015e509881500ae17ec51483a30acd02c65ff874908a22ea43e286970d9e206c19f8be7102e02c401881a517b5006640a84510f8a03b43a484d904760062042c1cf0e92205422882c3103e1f1434b83f50f4200640d68085079a03361a9865f0b6e1242058c817038e06bc0ab86dd0fca1fa441640198e921a5c40a87c508a2136400c84890a621902013c815039e207c1fa824f01620c92004cb2b131e0284531809d1426148455183b3102a073c5a085a10e9211445d4881f0f8a1a5c367881b07ea093c0ef8429017e0cfc5f383eb03ae0e5430d89a30802143c161810701762ccc0de8b4900121d2422882b1035a14d426c847b0dfa00d2004cbff001207bc0138749102a114416187c50ada0e8c07b84c906d6066c04f80cc804f205c514812300ae052c0698bdb0a6a00c41a881eb05a209c2004c749102a114440f82c30f8a1a5c36780ed09b2009c23d86fd102e00241a941ad86be0d841c781ac839f20741f5881d05b22062013c8150ada20543e28451004e1a4c0e7401d97ce0cfc25e4015802a00720d6c51f04c1007640c801d035a21942f041bb828206ea08bc98f1346)) (q (ReplayFast.packedGroup 6 0x2f6c017400597b600a422e84a70092154c5f381a706ea00c4002820b0136012c0ca401990360064410801b000100260d580310416065401d8607036200245f340199036000418c8821103a205c00c860d0b0a1edc3e58393102a078440c800110360ff434b8815103e004414e825d04be11d428d4019803e205c00c81a51035008e40f802300a5007e41088170032000440d8819103e0c6440e8535049e0afc00883fd053a130c3a884750aca11fc09784c906d6112c22c86c507dd006600588151032207c06e800110360c64410881d1032207c40a80590f2607840b1881b102e00041fe8055053a00442ab8751021e00642a585ed0d2e1b1412e855d049a0b0c2ad846706d6047422c857a8033207c005881b1032000412782bf016a02cc5ed8ba907620c1c4c780a114c6027403b8a79005a12641158aa30afa285440a81931346055401a81df0432032c5bb8019009a20741c8802708ba056402385d50aa6007a02cc00110360c6440c881f102a013440e8821102e1f2c40d800107fa015414e801108ea1d441e087b701021a5c12680df04ba1614087855b06d61224276404d8016205440c804d01ba207a029c1cd103d01364108bdb1752002c40d800106322ddc5c48819060e263c0508a63013a01dc53c802d093208ac0ef8219154615f40658817003200a422e8a27142a02e440a881f103a093c15f80b3016a02642a9801e806709ec01980528023207c14e801080932f6c0c680488017208400580010036206a005c00100160c6440d404988ba0122025c5e9028e00ea01ec7cb02b500be0d8803c804300842b7802e8093129c2a98044803f05e409a801f0055002e40e847d0016205c40c81151029007e022846117cd002e410800b1031004600f881e80170154005804b103d002e02a800b103e2054202804d002101165ed833f0089004640e881f02f21f2c00083fd053a01241b785c900b200443a5801f1035016638c87210e3e0a640d7836a8023207424980e1069a03ec1b5870d0e260042005c81d08fa002a025c29d07fa20742c9804b0cae1f2c00085350fc60e4c07e8353049e0dac175830f0662206a00fc23d0b79002e40f804d102a015414e840510360cc4000823d026a28541878751061e2ea400083b1067e2f6c5c48be7103a124c5bb8aa300b2017c049850705860ce4005854b075a183412e809f0b0a13b2005c98f0142029405e850f1346007c00583b3043202fc332845d088200c41058195007616cc2a984a705522d042d0405f8642207202cc81d0926124202ac0010986207c14e826d0662206a026c0011036207c0bc823d0121012e32b85de808b11040db403f8c0e11240188161032a0cfc01d403d832a00ee5fc8196806b2cd4062403197fe0662017c0cf034100a616581a0804f18b421a4021819e10d200fc0a9060900760e0881a803705d440f4019968205ba00bc0950059004e4c789a30a1e02da000c00102e22082007c8150a620942002c0e3000900064108001103e16e440c4001903e007440f829d0002004c0af8019102e024c047800f0982006c1ac8547002d007604588188037057c40b88bf0fee1fe400e4019903e206400d8018803b1edc326860d0502166c243808702fd006e1488284803320642dc881d0002004c3f184c10c9a207424987490aba0f4402c85cd01ad005e3cc80188027206c009881f0a5202d4059881906ca00aa009c81f1032004c000801d002e2072009c81905122ea4009833f0f6e2f9c5a0881b17fe2a8c0008b2b131e028440e8b7701ca0a3424987490fc60aac02c8331103216e420283fd17b6158c05781770aba268c50a813d003e029403d8817144e02f4005830504260ecc05f82cb004e067c32d801b096a0bec1bd40138002206c1be87b700262074072828d09261d2434b87e305560164198822f07f2024416f824f0e7e03bc07f400f801e206a009c34f0c29003e00080130316003a009c021102a004c23e8000804702d415f4021903e004c0008819004216e434b87e30e92124c3db8081015e1d94255853307121134223804b090500864c780a11546004c0008819103e101423e8a15014a01f459580eb076602fc53c89a30a1e02a4540813517b60ff4024836f053a0cc45d48b890e9216ac3db855d0a6e007c40b8045057e024425d830f016602d45f384e9056e0f5c19f810f00ea0ce45bb8bff0afa06ea00fc6970e92000424981050a32098c0f784c308d60154233401d800211f440a40198906049c29e4017902a1efc228865700fe04d416c836f025614e407e806303a215e40b680f1098604a424386288027207c40c82891039003e0af88170f6e063a006c33110320ff401780d100860d240b2807901820c34036826b075606a2004c3d517b5001606d81008003206c004881d0e921a5c000881907f61edc40f8023000a0a74041847509d603bc2ae800d001e004c14a400f8e921a5c3db80c70646138a006c4f110390016002824f01220002002c0090002207c14e80048013207c1be8000800b207434b87b7077a14541b780ef00621572000c81b0f6e207c01180091656263c0508a6303be027440c8a7900ee0c1c214800117120a741988005102e28a40a68057007a028c28784c1076629ac05f8a810afa2ccc0628143027e003408b85ad084e01cc14282830056) (ReplayFast.packedGroup 4 0x1600283910baa154c111802d053a16e41bb8044800b000c3fb87f90002002c40e881f02d6263c0508a63013a01dc0ef8819060e29e44d1850f002e1264115821900822ddc5a080191036009c0b781690d2e0cfc5c483fd011200b414e85b9005600542ab83ab081e001c00240238982207c0b487b7102a193c00fc3fd053a16e42ab811b01d1006e001881d0e92006c2bb864f09621144034813b03120a8c02d82090b361f24233850b0a1a14c4011401b96ee0004005800310360ec45a0881914f2006440e8027029a015c531802902ba17ac2f48307131e028404e80771346143c00b8499045605bc0ef82190082183c01085b114522ea419f8a15003a107c0d185530446007c5c484150b3e006a011c5c301e5007e19f8391003d000e40c801903f2173c40a881f0002206c11e8819003207e440e874907fa0afc011829d00a2130c23a840d0aca000a012c81b103201740b58024805f04dc28e400380060d4a016c81b047a20640b481448053263c1068119142a00f45144025808608f440c820302d20ff403c805108e600941bf83ab018600ca004cba90aa6088c004402794c6263c28789a3002e1264183857d0c3a015c5098012803f0b1400d400d903e0ccc14e881902d2206c11e80890072003200dc03f03562f9c01883d502c2))) (q (q (ReplayFast.packedGroup 3 0x8c40c8003103a130440f81690f6e0014327801e800b006c40c800b1036207440f801900ae2ea44c780a114c6027403b81df060e29e44d1850f002e1264115821900822d04013860f16ee05bc00083b102d2285400985ad0bd600842f4800516ee0004005881b07622d0440c8a790032207440f802700ae0c1c5318a15002616b42f585e9131e028404e80771346143c00b8499045605bc0ef82190082183c010814d175208f419f80070722175400482c5083e00740088a290272095c01740078032206410281f7000205ac40d8169103a0ff4198829d002216e40f68557006e097412b825f02420c542ae813100e1) (ReplayFast.packedGroup 2 0xc7440d400380020a74267881a8003208440f829d0002206c29480b3016a0d9425288188003000c00083191035000e4108003103600640028043103a1d24000881f001a0cdc11e8081000e0064002881f004a0002003c815001e0a5c2bb864f08a213141ec8209009e07cc14d83b904f900160018819103a)) (q (ReplayFast.packedGroup 1 0x20540f3881880131f2c40b400580120004053829507ea0012004c0010622206a003c0030f6e00040f180a702e2205c0dc82950b150016000881d014e) (ReplayFast.packedGroup 0 0x208440f80070006000405382950f6e17dc0048001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a40400600000400000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a40400600000400000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a40400600000400000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 182, 205, 206, 218, 226, 229, 231, 235, 242] 0x408a40400600000400000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0x10615d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x10aa13) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239452865)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124818)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10c16f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11a804)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x123816)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4581300)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdfdb836e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c63867)) (.fork (leaf 0x1ea1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x10d1ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a23346284d)) (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1181d3)) (.fork (leaf 0xda19431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239454869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11e80c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12681c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd7da8248)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xda1a432845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x106a0b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd45a1246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x202384688a1)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xc217c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd259d338)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc357f2fc)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b736c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1d436865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3945a875)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd5da4346)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10213d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdcdb224a)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c15d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1111f7)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c31827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61d439863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124898)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbd5732e4)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462855)) (.fork (leaf 0x1ca1d432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10a16d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3542e8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c336)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1121ef)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba56d236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a2334648c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x117195) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436831) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd5da4246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d88d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb155b2b4)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x104a07) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b869) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3a472865)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f87d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd4da2246)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba24c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63ac6d8cb)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb355f2bc)) (leaf 0x1131ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469853)) (.fork (leaf 0x103163) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc3d802fe)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdfdb824c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcb58f240)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1141df)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239462865)) (.fork (leaf 0xee1d439863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd65a5348)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10613d) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3945686d)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114e1318568848b091451e44518a6a291a227c7d11049113617282df03d90ba617782e8888f08cc36887010d9511061228a9f047d10b61db83b303fd10a60fb8a38884f1e2439987be884b1e6c3d18a528847291c57d89de884310bc29e441f8cde28ca20ec89908390d9646688c514a50d8e1b1836503d9107644d822a882319cc51942e985d207b2206c55f0a61102e421884703dd100e298840186c20d7c0f643ff86b20d5c0f643f1866e0cf40ff43ed9d963b6a168c2d11a590fae1688d2a87cf0b4469443df85a2349a1eec2d11a4909c61388c3e879f09c461e43c984e230ea1d7c27118710e7e1388c36850b0a14618439b850a30ba1ccc28518590e5e1428c2a872b0a146144287850e304a1c9c28718210e2e1438c0e87130a1c606437b850e302a1b8c00b18050dae1488baa86d30a445d4436785222e9a19ac29117490c461418b8885130a245bc430f85122dda145c28b16d50a561458b6884fb2d6c14a827d16990c2e14a8b4882cf28ac0b340b1945e02c2049ca2b01250b6e35786b114a50b663ec896512610b5e0358a3880b7016c0f642d5845e1834426860485a734fc6a082cb85962902168cd210002348a167c77d0efe1e043c1822b106e20ec52942cd83e628e20c0ca2f0dd20602163ca3900da290215ec08d010d0ade51b872515961c8a159c34d07660adc1d5429997022e0c146c61714750a1e603823318110a166128c270dd10a0660a8a8f182d09ee6208c4304ef06cc51c42719866097461a411197e62fc45e28a89178d04365ed81108017002c5f68bdb04de002c147829117da04345cd8bab177a002c148828317da04345f78bd317aa2f145e38bb917520a645cc426f975e2a145d8410d97b62e4453c8b9280170acc0868291175a0a3c5cf828d171e0a245bf827704e209ec140828504de002c76c8ed7161d002e0058b1c84df09bc5954285850a2cd2140c281168509ee13d8b5284e309c45b14277850e2dc2086c291051e0a0c144828b17822f0c5d88bab17362e745c98b8b16f22dac15e827d04ee2d2c5a68b471676043459c42bd96b62d5c34042b385220a3c1418bd717b22f145e38297177a2eac5ce829997122e0453a8b82852f2f1c5e28baf15022ec214ac295166e08b459c429584ee2cea148cba104b62e8a147c283051a2e32141c28f05220a0c13e827716ba2d7c5ab8b4b169a2d1c59d810b16710a461458b6c851f0a245bd428d851a0a2c1438b6e851b0a245be428b96ca000c5b3428996e608bc5ba428784e20a0c5b0427184f609c45a8427b850209ec5a04281850a0a045994285850a0a1c76b8ed516190a1e0058b1a850b09bc594428384e209f45a7427184f609c459f427b850209ec598428185020a0c76a8ed316150a0e0058b18850309bc593427d84e209dc59e427184f609c4597427b84f609f47698ed1161109f60058b1684f709bc592427784e22cb413b827b1d9e3b34582427b80162c4a13bc26f164109c613882771da23b3c583427780162c52138cb2304df28bc58f400b94562c42004c0091592002a135c009158e002a131c009158a002a130c0091586002a12fc0091576002a003c0091546002a002c00514c6001a12ec00514c2001a12dc00514be001a001c00514ba001a000c00114b6000a119c00114b2000a117c00114ae000a116c00114aa000a115ca31145a293a0ffca2f145629320f7ca2d1462292a0f6ca2b145e29220f5c00b145200220f2ca090015077e4ec800a8397275c00541c993aa002a0e3c9d30015070e4e8800a837f23d400541bd91e6002a0cbc801000d06563ff800683271ff400341918ff6001a0c7c7f9000d06363fb800683171fd400341898fe2001a0c3c7ef000d05fe3e3800282e31f14001416f8f86000a0b6c6fd000d05a637d800682cb1bdc003415f8dea001a0acc6f1000d055e377800682ab1bb400341538dd6001a0a8c6c90005053e3638002829b18e4003414b8c6a001a0a4c633000d04f63188006827718bc00341398c5a001a09bc603000504ce2ff8006826317f400341298bf6001a091c5f9000d04862fb8006823f17d4003411d8be6001a08dc5f1000d04662f78006822f17b400341138b8a000a087c5c1000504362df8002821716f40014107800e16ec0024101800e16e400240fb800e16dc00240f9800e16d400240f7800e16cc00240f5800e16c400240e1800616bc00040d9800616b400040cb800616ac00040c7800616a400040c58006169c00040c38006169400040c18012168400540bf8012167400540bd8012166c00540bb8012166400540b98012165c00540b58b220022057c5890011028e28d8008813b0b3c002409b8532000204cc2970001025e14a8000810b0a2c0044083832e001203fc195000901f60c9800480f706440024079831e001203bc18d000901d60c5800480e70624002407182b2000202dc157000101660aa800080af054c000405582a20002029c0c1000900ce05e8004806302e4002402f80fe0012016c079000900ae0398004805300cc000402780620002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28da2e1c825147d16ee4148a3e86670ccc5204329865229022cac9df148d14ce3aa8a3a888314cc523438b848228f2121c24314790d9e2208a3c851708bc302400980121652027c9bb0a5e24b2026c04f009a28fc2f08a36819b0e2c0668bfb17fa2fcc5f88111051603345fd8bf117e61a9a145ca33025e2f6c5f08bcb051609be5d78655176103362dd836717b609bc1b38bdb0b8616ec066828b179a2ecc19a858905320c3c14a85a306162d145348b468b870d9c5ed85bb14662f1c5e580cd051509be5e28bcb04de0a2a066cbaf019a2ec201bcde3006e37920e9c1d3146d170617982f903d910e621c81ec8b7f229c4568a528b47168c5ac436786ce2f922cbc5971d4516f62cb8ea08b770d9c5f3429985322e122c4c589172916e651d86130a0116de4138a3e8a0328ec3c0875889ef140427b8a508b6b39fc4e28e808b67365419f8d968b63096c30988af0c7516be6648785199516b66f1889d1bc916ae68387b51a0916a666b8cc91542332a18cc319147d169e51f831d14ce0c622d2c2af06f907ee0fd8a38874713fc0cf84ca86e320342e9882486d31c0438381ee865f28f41268510847b28f4126823d062308a411381ec852f28fc08f813110450a461978a40851f08b42e442878746373a142ca3b0eba2b8c3ac407180e2026c0f642838dca1dfc3ba4281909a21240f74271876a0ec4528410d9b2a0d246cb400b8502169413882850512308c14383690622002c141828f0522300c5f88c05175e0a5c0868bb1175e2fcc5f88b811706039c32b8a32821b2e245ce810d17622fcc5c98676821b2eac5cc8ba9177e2f4c0868be886230c445dc837102222f3a1b4c37102220da45e98beb001630122d2c27b18990a066308c5f0b4a313c1408c508b4b0a2460f839b079e0e4e13d8c4a85130e4c2d2836717d60a241b48bd48b4b30041b38be517b62ffc5f98a8b17e10d9e1448bd1179e0a5c145c27d17690a2613e8311177509f61b385a50b4e0a2414585a304f9169e14c8b868b4b16245cb45a3948228e45ab806f16a9168668980071a29167e6a680051a9d16766ad88131ab9166e70984ab1c2916662cc8e77137a39d22ccca3f0b3239d44df8e768b3328dc73a84ef1ced165e74f852f1d39164e75d826b1d790dae76180091d890da61888bbf06d616241478b9a86230da42c982990621164e2c48b9885332e045c18299012228ca13dcc4104f628f43848c428b231b6c3aa458f82ee08040fd458b9472081403084288b132e443158b928adf2fc45f986c10d7608aa0fbc34d05420e120f9ca3f1016234c2e8882480eb28e40f9807503ed15ae51f88d3147e176c40288248ad30b04179829a8acf000417382a305351596307875e8ac71d6c51d45618db61d6a25dce57097639622aec9b3134d155631f85cf0b91153e31e863f03dd055e51d89e30ead054e51d815702a61d5a2a6c93115e224ca2a4c7531475029e05381fe8a6f14dc5234547920624140f7453d84ee1c1451e452f93da28ea28dc6a10455136626784d914a114663388a32894b129425381fe89a3033c06881ec8937112c22481ec892b134426d8a50890720d441f822a88eb1af435f8a5288d3259c4b1896112ca08ac35b86b914a50cb672b89691cb1061e45588af0455061651e827302ff066c220416f869e120a04ec7350e62294a01ec7330e72294a01dca39148212cc27f847b065207cc04e807503fd00e640281ee806f2294450822a805b2a440fc402792d625c45294025804e00940b7802d08c628e40138037007a00ec51f8039146e00940b78185146611a44da802d000608b45208331065a142c165817f08ea125448481ef0c1628ea0bfca33147e234c0c38ae50dce14645198a3f11a624244af849b02fe08aa28cc1ef0c0e08ac4048827031a20920c3ca33030e182c51d4187946628fc469817f0456061c28bc90b121207ba28ac807104912d61968a40883731f4649417f88ce12d4519416f806e28cc01c8a3708d200ec51f88d3136a00f4001822d02fe290420d840f0c86061424a880902dd1276217849c82df230c09b816f03dd05fe5198a3708d228fc46989b50c8619b4404869f104e2094575822a82df28fc0b7817f1049144e3f681ee8a2308f451e450f947207f45498428827304e409e86968a1b3a241308e8a8a0f2a7411e44f3947a09b423644f1886a14ea275cde307723792272c34f0a6d13266dc8dca897b387c12f8e2089633aa425844b9887e14c225bcab50a7111fe21a853288eb11fc23a895a896b04f425144b3948213fc1964187830e126c4ad447788ee3aca258c4771d6112be4b1896114a512ae20d8a408953190c46144a38c8619b2250c809104912762a2853a893728fc0c881951045061e51f81870312208a24cca390912121c0fc44978efe1dea23fc47f146d125651b87010d9a1c7a23ac475146d06160c28a32892718f430244838a8a14d223fc16902ca1c7223ec6d704550616469846908cd02de0c080b70a1e06120c7c38115520e0a0a5c14b031d11ee51c84ff085111e64518a5288ef3ab41318eae88eb054c0aa871c88e71a4456d869288cf119c51944718c8e19aa236ca3d044208ea0fec1fd147111a63d08a3a88cf19ac56d8668831f063c115423f847e28f211dc23b1479118e5208331155a0cb2198c3311481) (ReplayFast.packedGroup 6 0x107a391c6f50e051c8646488d7095d1c7e49986f5023e04a42f0471d8dca1de2108c22104211c3e51b81d5151a076a386c2ad07660e120a3c7dd125505160a3814514a11c2e51984690dea175431647098ba60a3a382ca330c221a7c20f44978dca125a381c93512661f64380c6d904550646499819112591bfe46388d1095d1bf636c86068df723f447f81ee8df31f4c30046f78c421e04123c77b15ca1dda108c0d5048d082e105821108591bd64b286f392ce08aa378c091051b0a34519402d947200b42144439886e10e20cec2a10535034e01f80d3033a17a224ec49d148d015602b80550a610896112822303d91b3651f80430d991bbe152829a8ddb0804102842c8dd705e42f746df888a110c0f641d183a22a540e946dd840208140ff46cd947e0abc274831485fb206c40f892c848f09b4126819b048d0bee17d82fd03d91b2e1fb88d5147d1b262758dee8d8f20d419f8a3e8ad3396c2b446c59c76392a1efce2f1c160f7a326cde91bed192e1cb8dd88c8336fc6ec463d9b7e374a31dcd9b1b6118e61698d848bbb35bc6c245a19ade362a2cec5a10b3916ae6678ce48b47333c675459f872a32e22cccca51971165e6528cbe857b0af4649406980d231ba2c9cc5518dd161e0348c6887bb31546344397872e19346e04397861e192c6d9430f861e16ac6ce430f85a6167c6c342d385a60c3c1cb83dd1a6d0b4e1698d70861f161c187864119f9161e2c2863d19cd16161cf863b19a10e7e1ca863919750e561ca85dd194d0e5615e85a319290af613d839f18fd09ee034839518d5087e117801307fe0af2034c37b04f6315a01ac00f001a08b4034844d0069021e11780cf011a087c04344278f36001c213439b94421cfa0c1c587030502562c2809484fb09f41cd429984fa2f8414c859917f10dee13e837b0b262f8a286c50d0b2d1976286865c8caf195c32e46c39caa399a360ce531ccd1afe72a8e648d7b394c73246bb9c6a391235cce351c851ade70183ea8d6337846f946af9bc237c2346cddf1be11a2e6dc8dcc8d0336446d346759b26369a339cd931b5119c61e48d7a85a333c4168466f99e60b42336ccc719b519ae6628cda8cd3331c66e4663993632c2330cc9d1965002e0058c8a879f002c644439b97c20dea13ec39b04fa2eda1cdcbb317990dae75a836a87273ad475c40cd819a31ca185c0cd18e1002e066800b18e90a261858c58819b19841c983cf073603341448c208cc30c2c62e465f8616316a1b5ceb706d511de75584768b2f3a6c2cb465d9d32165a2dece970b79196674a85bc8a1b39cc28646579ce214322c4ce6f0b11166e73685888ad339ac2b443eb9c220faa1f3ce0f07cd12f670684bd0b36386225ec4bd1c4919366d7864b9b3216ae6c1859f85a635b21e4cd3d07910ebe69d83ae873334e41cc459d9a6a0e5a169c3dd0b3a167c69982d31a85167e2cf8d508b3b16746af42d19a060b421c4cd0107110cd667f83348b4333ec18743dd8c820f742d08cf90b5634222d0c5a11a2d1906671863d999a18ee65b86399946177664885a398f60e7e633839584f6314a1bdcbf7053109ee2cc827b073e0e5460c8bf506f509ee13d8c448b332f7c2c9cbb317910a565a3829487db2d1414a436b87da0dac2c98ec086d70dac76443ed87da16642c98ebe8b330dac763450d8a1a3a1c2cc8e7c8a1b143474845898b123a142cc8e7a8b13143474745698ad23a0c2cc8e788ad3143474643eb87d6166c70e43eb897a38a21f3c3e70b36386a1f3c4bd1c4d0f7e1ef859b1c2d0f7e25e8e2287930f241ef82d31a950f7e2cf8d58879316746b343af875e0f241698d488793167c6ab43af8b3a35921ccc399075e0b4c6a343af8b3e35521ccc59d1ac50e5e1cb839905a635121ccc59f1aa50e5e2ce8d6085a30b441cb85ab1a210e5e2d08d1e87130fac1c485ab1a1d0e262d08d1c866b0f9c19a85ab1a190cd62d08d1a861f0f7c18785ab1a150c3e2d08d1886170c2c1e480cd183a0e62185c27b18910a6614c83af072e0e2460d429984f6311a14ac3350b120a6418782950616168a2aac6df147514ee2ee804d1465100e523855b080510ce000856882b708cc219816102b513c6523854509e105be523834f0a8a05bc54f853a88eb08b42aa446992c2258c23a84688c6f08bc0468351010d18d611981ab02f6056a249c22f092518ce4d689c1134d18c60298031074d18be1d68a77074d18b6519866d15a61042120ca3d0a222a64120461b94761d7456a875a8a6b291c29d8a9f0a6914e629c8a468a6314c452346198a76291a30bc7591475181e3ab8a3a8c0b1d7451d4603800e1efa300c0010f91098613089da8b1b098c505426b84d61632084c109146517fe3358a328bfb19a451945fb8cda28ca2fcc25b0c7502c631580b08537000414d45f7800618022fac25f11ed17ce4168a3e8be320ac51f45ef8466056a215c25f085517b612e86fe8bd708bc0434103820628ca082c10514650c5618a8a3e8bd308b401a41f983f228e2189c313147d0b7600282dc8a3b098428e41f583ea28e20edc1db146d07560ea8a368103000c04041d183a228da0ebc1d7146d07660ec8a368bcf08cc3654293800e0a4a195c32b14810c7618e8a3e86370c6c51f4317862e28fa2f0c71d146d17263928a368b8f208c51f45c58e3e))) (q (ReplayFast.packedGroup 6 0x1be640286f889eb1ed43bc4193947e1f7c4d885f30eb2064c11544cd899a13d248dca4704421032451c34b01aa103c451451b8d3e146a34ac1d300f60752096c69515ae1a62095c12b025a2942452ca370db626fc2e247ff946e1b6c4d985c488ff291c2a2847e80df01bc52046459466191420f47f9808606940e947c182220dec4528bda8b6b1f4c02743fb947e0c4c558831a87db16d41fd87ff1b4a36dc6cf87f885130fb46328a39146e3144412828918da32023ddc5b507f61ffc3e046b78b6a1eea32fc3fb0d6d0f7e3ff83fb07bd15a62da8568897b0fec25e459d87da197a169c7db0b390a561f687db052a0b4c6c543998fb60e621d7c7db075d19c63ed867086170fb4185491587da0a22034c29507da01a2066c3ed01990e5e14a87db07da0e5c6e94639852a0fb43ed86388b3f0fb414a859e873f0fb414a839e861f0a541f687db061e36c22c3c29507da161a2c2c29507da161467242bd87da0a5415e427b87da0a5413d437b87da0a541bd411187da0a54088439587da0a541ca8cbe8cc7002c331466180161982325c3ed0fb60a5432546578b6a195a286c5b50a1919762da865c8b1316d42c4459b8b6a166a35dc7ff0d751ae63ff86b887cf0fec1f343eb87f638141f5478f8ffe38c23c5c7ff1c651d060d581af03d9091651e8243150e09120dbc1b7037207b21e1c78f0f1608aa1deca3b0e820cf63c0828485db0ef41e18a50808f28fc19e804706350b9e17382ed03d91a9e5f986a717e120de6dd84eb106d244e47d86f5126524463ea8936921f28f40d888f784da090a47ac7a10b8923ce14a83ed18ca0af2478c6cb07d2230a477c339067629422e5c5e30b960a3a0beca3904da05f40fd48ed9b0229046d18da511d716cc6c488e39ad235ca46dcd9f1b4216cc6b485dc91af1dcc57487708e931d2451d41cb8f0218843ba41c7838e072c4ae457b8af6160c5238a1314792356207834b074923362558328879f1f54496400b87da0f3c46a8c63105e233400548d58616002a417c825189d1ffe715890d1c590fb660a8555182d0a563ff82950a760fb23ffca370ffe0a544178a330bbe0fb23ffca3f07da014414a47db8fb61ffc51f43fb9c12381c1fd83f71465233614480cc917b1944312828a916b28f406482731001063651f85d306e206342db44fb834e13ec265410594660344126803f02091a4e12985610a65017e0d28692804b017c01285e8893b291c2ad849c915f0fbc1fc8a508f6f28f406487b68e1b209c38681fe915b18ac31483a6915712ac47283ac857f0afc1d9862e8f971f2c3f48600914b2fcc0978bf08317062c4ae48a387ca0f62450c6d90fa624b244ec2c9081e0eb244cc6510ca607ba44bc1ef0a2e1b9c2234693807e17a2094c11b02521a4a449c6cb07ca230a08cc69702321a420caca3f04561c0c3ec81950be5224652389f70ff5223e51986a10bae1d4c446cad10bf51e1e310878691131a8c3528a528ea71d4c519487b90f62b4437e48818d3e188434b405d804a01742f444fd89fa132a249c625092521f651987a10bb6119a37eca3b0efe1bf243dca3b0efe1b642b1487394661a8c3ce841090db0a9442e486b8b6e06342e148658bbe176c2f481a5146d218e51e87a90f4208fc0cd8a3682bf14cc0af861690bb0b0c14d4859854e0a8449689b1147d0fde46d83f7147d215e02185e888e704c409185fc814318a42394089814202220c5c18b12a9211e35586a914a51fe66da87c19b92376c3e047cd8ff217ca1a0c34103fd1f1e51e826d0f8d1bc63e68600831f1bc40c7483f9c9a397210bcc77042e31e241dca3b0f02184c13e454b8a9609aa41bcdc30533375c6f6427d9476181c56f8616822309f40888298839307245294835811e1b722b0c24d0ac228ea417c3ed009a0a52416cd9f105735cc6c4482998ee1cbc63c4827811e0edc0c7482598ee082463c43c59bc60f146f24823946e07fc36e80450e1d208651b86d50e5e172240fce3d1c99206e6508ca8902b09cc11f41879bc6061c6f248138fbe26c43af480385ee0bc40f6426984d208fa400ca3d049a066c11f47ff9a5e1f8469843fb9c0e0fec70447fd84a2092c52847fb960616523e0c6b10d921adc6ff86b907ce1f023f9c77d0fe51fe656785f08fef1b644b3892a8e3b1dfc38e45618db628da0a1c24d146e094c2b08a3a82832fcc5f88141028607fa3fac1650ac5140e13a850300111fce3c18a528fe3376c6f74089811217aa3f7cdef1bfd1f6e69782b11a611f2651e82730f8f06c411d42c5858a0a6a3e2c11f022e1a4a3e1c6d303dd04862e281210b911f0635e8e330f761efe71f87bd9c9e39821e6c3cd03fd1eee32b859b08ee19641c984b106d51ede3db8a3c8f73047409886928f6f09340c247b18f0208aa3d5c7810bf11e8e13a8a508f330bdc17883108f2732a465e478d8e6e17823c3c7810eed1e1630988768edb28cc51f85d70b6e1c9c0988ad10a311d9e305828a8ebf24b40b289348ebb28f411d8a9707151d6e3e887548b9b17341474759947e26c43abc7df0eab170c09185f28ea7175c35085188e7f26c447c87228e7b135c1d14739947e176c4dd85c289eb13d42654735946623642ed8731946618543d085fe8e5728f4125826706cd1c9e09881230bf5052629981490ac51c96519869f0c1e) (q (ReplayFast.packedGroup 6 0x24d254ccabd0a6d0dee1bd86a6952f18a444a4a938a162a462078a7e951f2bdc4d346358dbe18d2546c95b15e62572545c33519a633a2544c9d11c7920de41b89d094d3233c534415f8a02057a029c37d00a60e12534c61510ed0cd652d833485a7296c169438994b60e22337ca5b0cdd0b4652d82d08c73296c31c430f94b60c3a4dec9bd14d228fa361ce47097a393c36186b7150b0cb47304a83947a09b411d40dd81ba019c2f44835870a0e041548834950315042a18a4a84d7150c13547c7947a15dc3e34033875a00cc1d24a7f87c20d2c1ec4a7d80d62192422cafb1185165652389e3108a165240dcd8f11d9141e48285e689eb335c2d485af103508fe11f850709e91f1e51e890f14fe1f1a53ccc770e6e31e22e4ccd5193e16620b4c12102d2172226fc4df137a28fa4bcc95515fa255a25fce571cb225e425f410d9b2a365c0868340901722640f7880b118529de002822a94eb24546368c81192e327c6544a73947a06cc2794a6f9b2a120c6cb4a6d94821414036832894d313bc4d98a3694cf28cc5018acb0e09298e5088a4694c3291c2a2853894bf093451b89eb0d2529764f787830ee9296e67b803b19e903360668c6518d929666d683531b5512fe72b84bf1cb1096612c8a4094af1b6c3ef892b92562bf4496414793d61e043bf86f5028e08aa52ac6ad0d6608aa527c62902310ae615c829a949b24bc57789329497081c1018a50949339846ed8e4f1bde28744ba4a4598a2164c51b8c811906209463183dc948728f406a824d0a0f28f4283823e82bf057c1154a358fa20a04300489f8f6a09b43bb4479913e11e2518c091082128b63148a2108d212bc470812c94431eb4351869a940f0b1c1664475818e11d22f2c5e50651280e51986110d3e1462500ce5d0b1108561068215085911d61b48474907b367c2d98a408fb728f42888a83048519b64f2858c8cd319b43348cc9199633045508cb48f5315242a28534827b17ec09e85fe83cb24b40f289308f1712ac1d282c114811aee5ed826f02211ae66ca8d970b6620f451f41318262047434c465f8cbe1aea1f5c3eb0d750e661f586b8866b0cd41cc430b86163212066c0cd190d1aee3c586ba897b1e2c72043c9897a37a46fe43af875e1f6c1e48d7c8f4b0ebc6bc478f875e35da25ec4bd0f1d0f9e70083e68a17038c50142598a1628e201dc03b14761ea412c8a32807728dc3d28a3a805f00bc01d49dd81ee28024e3c015140d27163f489c6914b03644e244398b8207b421c8980912f236451047fb81b21fea302c6051475158626e88a484a7093412985610b9121ee12682530ac21712436c87b147510c6218886c90c71e5c43142a7854228fc15389b10be521661528858842315e4108437186e228fa10fc00d043d1306070889686af110c1ab44bf898212fa21bc437069a0a942194983930628f202fc0d100bd187e3a286090c3e0a2a3c8c57d0a5e277429b42778e9209dc3c8823a8127024404947e3856228b43f145938b3a164a517c7b50f5e0d9a44ec34b113928ae25784690f3a107a514c811101e07ba513c9b510d528963ef89b10b85288e2ea86f4944318543ef89eb10ed287e3ef8a3e943b37fc1f34a1b921a241c2204a15835e282e03585e8941313b41354a078dbe2172448c891148d281651f89b50bb6170a448c84513c61d1c4484a0381ca07b2500c6f50db224ba4ffca370b9e1ffa2f3c6d30bcd27de4b287eb12b11fee06388430fda2712367c7fb148d1816367877f0c0927b644b81ee8a9310ec21e81ec8a6728ec2a485328d2728ec3d286db0a921a4a4f3c41507b1225e06580c50e86225a4efc0d701b607b24edc7df0e71276632f86b893af0d0c4e48a5093ab09ec15e841b104a318a037c06f1471274e6f689d18f1e37ec25e49cf98ee086463c49cd9466107c565851890e309cc51c486f90de21c4496416982d208aa4e5c021003e050451986a68fdf1fbc1f349c99b2a19346cb49c78df61f3c30049c58a8e1f5430043439b2e36541a18a40868f0d0c1a38a508c9b0d1c52043df8c9a0f7a4dfca5109f2081c2144039901600e24dbc06d147114e65238441156e14e24b8ca39036225c22bec57d143a28f23e0ca3703b629ac0ec47678e8a189c3b3464f8f82193c5d8811117b61a9c0648bc506f51f065198bc70caa2ec43e049ad8c8e182c3a289849343068c0d281ec932b1b6c4d9892c8a932ba42a4498d996a16bc65e8cd291eb28dc2ed88f4931328cc5e387c08f7f166c3c587be930f39842cd458f8b1e28e2429c85110a607ba4c2c8530c4e0a2a1abc35705420b7c42e491393c2244a2d4ccd90b5232d465e4983848629fc11d44b58dea2572148ca4105222aac25a498185820d34377492994661e84494497d81b617a24bbc1ed09a217a2494ca3311a6176c2fd43c399920f0c66545a5946e09340ea4317947e0c645528316843b1b2c46988cf0b4a28fa10dc21b043a294225fc4bf03fe25dc49449758f1638fa317c2c90c5d25c627f82cc92df18ac1d34953954a0e02156c2ad1291253636588cb07011f862aa892a874f0ea455583a685630ac43f08a3e92930e14539837e89671064520428d80da12ca017ca411472019427f84b5005e11ea048c091051924e64978ae1126924a6001822a924b1fb43004921850608aa3bcc7cb0455) (ReplayFast.packedGroup 6 0x37d464f85af1b9e39a45ed86bb0d4e29145678ca916aa2f1402583f506252d566b58c51122a03342d48ad3195a19a467082d10ce2360451f8a410b661a041468ced07121e3c6c68da315961a2c7498a47147a28dc4ea859719a633a419a882d15aa37246ed86b10d9228741f5866113a22c345a882d30b56166465a855f04420d3c54c4b538afa291a33acd6b19c228ec2d78c51122a03345698c9f195a291c51e8b55044232d46608cd719da0e243c78a9f065a38dc6fa8e930b5219a41688671147e391c6e78a371cd229046c08b530b66363433a8da315961a2c3dd8ad5105a0cd4674898d19522b3c522837b178a1edc51c4b559d26291c6708a3716a62d545238a3b146e1854467857d15ee21c25aaca330f6e28e245ec19b0096093445e898290e328f432188c310e219fc3ae8a39019219140cd8adc96a735ac6288915019a16a45698c9f195a19a416886711b0228fc52085b30d0228ec1968e371bea16bc7238dcf1cd21aec5228acf195215f41468ced07121e3c6c68da315961a2c3dd8ad5105a0cd46748cd3166a165a2f3c7430bcd2d466b58a3f148236042d98afe863328fc27482270452113418c835f08762c5218cc2270622277c18c4b4f88022c525a6ca4701c603942a48ab2969725b44444b1f8c862c7c4614b49821e17fa08fc11f0bfd2d1e51c8c65104a0e7a5a2c6bb06f61edc5e24b3598a228dc51c8c65104a2cd220bca37049a105a5a1ca3d09a20cba5a0ca3d01aa0cba59fcd891675105e51b804b082d0d2e1a58271075918c63188aa8967b33b41c4460d99022b3a189c313062902a61b080a8866f183419b49c78802271c0f64b3b9b3e2b5259cc04b0b492cde12e8a5486270c8418942db85b61bd259ac3dd08350c6651f82e506312cce026804b0b8522f60f481d4866f1d1445e42dd866e0b72054c0a907492cc637289670db21dfc2f64b2f883632aa596c41b0b3116f66ca8d970d7220e452944b18b7a12c2595cd751b112ca62cc8350964f367c592cad51b852c8e46d8ad496431f7c54e4b1f8cfe107a2c2ccb5178a28cc5ed8b170d4e16142d585af19412b1e6558ac68ff31fe451b4ac7996a263465e8ac6814f0eb41d482bb014d2c7667483349637106c6558cbc96330b041d24b17978a28cc5ed86a70b3d0c6e18d8a3e962b0b0414d4b138672292a535c82d15a90c6e18e8a6b06351ef635e89750f7a1ada588c5d70b6d2c3e72b89691cb12c366e28dd709d637b2581ca5304c6292a2f3c6e70bcd1bae3ef89b11605088e11186ea961727ac39f4b098daa186a52dca5b03d90fa61ae83e901aa0f62583c7df136227ac4964ad995b20c3c31d8b058b6635a2581c6d9126d2bfe2ee863a95fb1f4449247e98e861d140f747dd8fba24da2c8ca3b13d61642042c23b010a1442316c5d50d4218b2378c7e90de12bee51e80df0f9110361ae840c95e71ed44c14af1947627ac576c6db0a6529a651c84ff1481065e4f587dd032e29a208fc11f083d20b66c08a41147e35ac2d9882c95d70c442984ae78eb21cfa570c5df11b21f7c2e14197832e24d21e0c3c503fe378c1e08de491b736045208d751b12236a56fc25b0db92b7601d82428a771f7429d46cf84b608aa1fbcabb07ee107a193c74713ea1b3a0e9c9cd0a32177c0e94265864e28f2124ca3d049209941214ab595b218ea4aac95503dd29d632485d10bfd124e3238766864f0924133824284d31d1424941c9947a092413441bf837e072218cca3f008617a4193831894b7100421946598cb212c252ccaf7119e210431cc64311ca230a137cab504de2f145198bdb0d4e18e24c4c26f13111b0e55a8a748cc3198436149d5956a09bc4ea43ed94b219841f648f3956a09bc47947bb8cc21eea35bc6610d6d18ee52c863a852b2ad41378a5b05291a2e52c868a89932964264406984de01a21cbca5904de2ad452d839695b309bc55a86388b3f09bc55a859e873f09bc55a839e8b0f09bc2c3458584de2ad42c242bd84de2ad415e411184de044220dcab508350e5655a826f0729198e55a866280172ad40058c9b1965192e52c8ab504de296c32544778cc211da258c66109612b5652c8db495a72ad464c4acf956a325a565ca591b6d255628b86e712a92b262eb85d10456145c0c5453f948e14fc2a886188f631dfc3d84035808600d21fbc3f7062924be0b085ee861f2ad452c826f1b020c3a3f0c555125e2bfc3f04ac799aa32842cc4ac5937a07522e6c5e30b99168e2d18334957b28dc0258abc95872abc189429d947e07fc1f8829d06352af651b8161082f13a40e9417393662a3a004c417001101f603f807d03b505760b9815d0bdd198675289fd1d4d16a655a8c990cc10a3666185a8842b0a34520420b841608541384abb883e2b3420847f582da1fd20d0c1a114711bae0b086ea956b32343a48c8e9567291c2a2835508812ac6523835d0abe2a6223fca470aea0d5423f46c79b2a1b1c6cb4a99948e2a642984aad9cba375c544ce4d1bda2a22555cdef154529ee4ba8e4e8a77259449a43518b560b4a055c53b00a228da043c0ab06a2021a1efc63d07bd0eae1d58a7b07592aa6216834f070d2a9e0f788530c0109ee1378bdb0d4e09ea1bdc26f06f626222e4ccab197a1722272c55f09c92a963c78d8c954728743df4aa1900e20340f74a9d9362)))) (q (q (ReplayFast.packedGroup 6 0x27bc19b8af7141a283c51580ed11ca28fc45a88f1148223143db862911ca28fc0258a3d049a27ec0cd825914e20c4c4de84e9151e27ac3fd81130f6a1eb434784af05be2a3449a831b0dd21d84433833f03fa1634104826106c9044e46b86910dce044c0f74a2b8afa291a4f7c0ed146629624cec5450a71263e7238e37065a1ef24c4caa115fa07ba4b9c41d112d106e20d859692db28ac51948db91ca226445a48b785be2c5245acaf711850a6614c83e683b3076453281d685130a24567482d9b422b521f4c57907d11eee51b824d03462af23b1c5af19a51aee51c8c65104a0c3a35ac51b0a9e14622c1c82d16490e964318466864f22ac46140ed81da290218ccbf317e22cdc0a040ed81da141451c40a9883202a201ac0db006903b650b8a37074a28f412680ed01aa28ec18c8749064e28f42bc8747148d0c9e1208a38863328dc1d28a3d049a03b406a83191476160c51c819b048220040f88a430f6a1bdc1938a4101a720243cc83e91196034c33a868793d62b9a1d2ca17074915ee3d887630ec2062a0b2c6f70e3a08aa0abc9b10fbe1b4c49b41539476278c0a9895d02ca05b40ab4327948e278c19343a591f203b451c831904b216ac5088a471182283c506857b147a28ec4c786b50d0e28ec5068a0f1182263c35a8a11148e15ec4048a3d1466185446c8a3704b21aec1d283d701ca19d452043a58f761d241ae8a37033628cc01d8863145e07a438785df0a3222d4372871d092e27f44f7862b111225b44ad82cb074a103c52048b58bbe146c520886b0f32010c33a46bb9476283450788c1131e1ad419b8a11148e0d7445b857b147a066c4048a330c2a236454c89fd0d76291c51e80e301ca152453046bb8eba14443da82730076220453a8abb0bfe1aec372895d12e62d2a3ddca3b1466236430a85ff14821e6453e86748d77146c56487cb0dce07ba30bc03b0c2d1ad6519861511b21f7c4f58897126a25842348abb0a321e742eb85bf16151ace12e810c8d0f088455841a191122aea076ca1706321a1c51e8a11148e03b4110855f0afa0c644658a3b146e068451c8a7304da19544c18243146600ec30a8abb0bfe175c33b834f15311a1e12c85aa8cef2c2c0a6889681db0c6412c80ed0b5726c447c8a8e81e32d3c16940ed946e28f4343824d131e06846288915019a16a45698c9f195a19a467082d1196a330451d85af19ae33b41c483af1422291c2be8e93063220244658df51b9e39a45208d8101da195419783670e921ed46328c6d1472209445a81e919022f6c35d8b35159e190c37b8ac70b322f1c67485ab066a0b4c3d28d7511b6363440d8ad50ce62b2c6e4868b1bb61ac43648a1d07d619844e88b0d15b22fcc5f886770d66125c5858a550e1e1f5c59940ed9b02290451b8a3d0d0e09344ce898f0342314448a80cd0b522b4c64f8cad0cd233841688cb5198228ec2d78cd719da0e241d78a11148e15f47498a0f141a0c6440488cb1bea373c73488c30d6a0c6446588091b0228dc343898f0342314448a80cd0b522b4c64f8cad0cd233841688cb5198228ec2d78cd719da0e241d78a11148e15f47498df51c8e373c7348a39116a1aec5228acf1952263467483350f4a363433988ed15961a2c59a85990b560b4c46d8ad5146e28f412687df112e0cb4599834f15721eec71b870f0a8a07a41b380f101da0e1a35acbc7131229145678ca9131a33a419a87a51b1a19cc4768acb0d1628e441288b517b6237c6328b350b3216ac16988db15aa37246ed86b10d9228741f5866113a22c3456c8bf317e2272c35a87df13d612bc599878b0dd62c7c36e4b598f1627aa58fc00514a91e2e38781db0aaa24b2347ca3d13060d9c06883108d0f28cc3218dcf1476327c18c8ce114223a4c523857d133a2d645198615146e068440488cb04b228e41348a3d04e6230c5198b1f0cfe1a3c343888f0076218c28c87db16b604542e8874900020d7c3c586f7092e07bc4fe822b0dce062a5adca3d030a1f6c11389de96b3314448a80cd0b522b4c656866905a232d466085af19ae33b41c483af178a0dec5228acf1952263467483350f4a36046c6867311da2b2c3458a41146637d451b8e6917b6275435385990b560b4c46d8ad51b92376c35886c9143a0fac33089d1161a28e44128c6515b12d5e374895c8f131e242fc49d5978a28cc6288a3717b61a9c4ea47018e0215325aaca47044215e454c46cd8db2153235bc4bd1c9d0c6650b831887d3103c17083e88633284451b8a3d0632290435b8a3f05c2103c523857907c229fc36680e30cea2d4e2a48ab28d6f291c51e8a3f063229041708579081e391c71b832d0d6e037c53f46b79ad6314448a80cd0b522b4c64f8cad0cd2338416886711b0228fc52085b30d02291c51e82e10af2103c1f48bc506f629145678ca9051a33b41c4878f1b1a368c565868b147628cc1ae8e930b5e373c51b8e6917b61a9c4ea859719a633a419a882d15aa37246ed86b10d920e6435e86b71cc2393c4ba83e7161a2d4416985ab0b320f8465a831b0abe0884272832506de0eb25a7cb2d0b5521c611084e48ceb08a411383110a922d3a18cca37147e19d42748a41063228cc02583f506250c6651b8a3b148e19d45208b5316aa233c30a8a3d15ee21c418c819b14712d565a98a3b147e290451b867509d2) (q (ReplayFast.packedGroup 6 0x338451b8a39104a314432785930c1a32d448a80cd195e330427a8b3d11ee2cd42e48b1d0f4a17b46ba881b001619a41d78d8f0ce6145c51d85af193e31944258e93148e21046e78a691cd228f40cd8df5065a27ac52085b31b0221cc6c484e507da376c71b86b10d92017c50e8a3307d6198430a89d1161a18ec13788b9112200ec45281510a65224651e803511221f6a02fca71146e13a451e87bb117a08a4226805e91ef29a451c80270a0a290245eca37117a28f2327ca3d0222193c1398bda91d32ce451b48a595f22d24140489b8b7a001c4eb4675943e170a02fc05f0ce922461138229089a19d2178c2f11629220651e822901ae1d7243fc10d04b629ba43bcca9131921ce5208d810b662cfa2f6ccb50bd901466e18050907b195401d816681cf039c21545a38b5e168a41ac2cb10fe0eb2400cded07cd1fee51e850b09e51fbe4dc896112691f5e58683e68f531e946c646b38d6629ba3c2c49b14b51dc644d87848ecf12bc52989b912611d86308889b10ed0a5e51985d7052e146237dc1ef0df60e4e369892c86d70e4c1b5464f947a0dec327880117890c6e472831a8dc7263458e46d997e629545f846cd957e110235ac2e113cd1a2e01a8357062119de08883dc8ce3368c249465386ba194a337ca3d033623da329c55b0a6117b651d8c9f0b5e2ca2262c4c50bd9191e6b486348c8b37b472789d1097918fe6ee8dee8c6b1684416862d9b021772302cddd155517b652080270a0a28e22f3ca891cb90d9e4d083668b5b1b642f645a987ea20d22cac227002618d22c2c80501c228d22bdc0c701b227121d7c66f075d0b4616883ae8acf19bc338447785a219c21c9c4770725145e565868a89cb2b2c6e444939596371a185c30b15a503360668ad2871333bc1c4447599062b3a0e9c1d314650f5e35a8a32874b0b84549436396a6291a19bc7a9148d0cd63168a3285a729d451942b589ca291a14dc0c308e909a607d89dc8447031c4524211909a0cda0d2c8ff0bcd062e305826882cf2aec519414f8aaa059a01ac1a5006905065f98bf1163e0502076c0ed04561bd416c814f151903b64b386e31519034e15a829a804f285c01340519bba1fba013c0ed146e28e4028802701a6088c51e826d049a066c108818b06cd088e5088a4681a703b406988911475062e32a815281a703b451b8a3d004e09340288a390336062c06941f193621f7c496418b8c5227ec32986550ca2145c517857d1312090437387490ee1034e02880ed146e009c51c8a3d0336054c2bc8a3b16821d2412680d5145e1bdc40081f101a629020a9c8cb0227239445a402781da044c51e8a39004e09b45198a37033603b411081530caa08ec2bc8a5882a703b451c8051004e096451e822104da28cc46c8a37033629642bc824509e628ec01d80e301ca1854447872515762c2c2a4822306c6062c0a989071561054e5198a3b0c2a296416989f30e8e054a169c55f16a9062e30a88d9083a146c3eb8ab313c621da089ca4713e6241c5238a3b0e8e1652013c0ed066a03b40288a3311b228f451c81130af2009c51d8615031609cc06f886305a50cd64488a3a862717c457a85c685a728cc2498a750a2d062e5198a37121a28ec30a8909121628f446c819b0a9e09a44478517045a174452084670076062c48589090a9e1ed447282d28317091411383110f320d8c58a4027947a044c0288a371472066c07682591476009c12c8a3d01be28dc0cd857904e608ec5198a3b10c61d24460818a804f28cc30a8a3d0af227ec46c862904d2009c32a863f13121b9c3a181cb11ae0a0c3da8ac90749009e519861504d218a44fd88d9147a223c01387b50af60b9c4c4822d0ba229042338519007619dc12287990ce9009e51988d9111e1854134862913f6235c16986e70dca23a44708aa113122bf42e8846710e61ad43d38026831728cc51d861513f623643b38abb0bfe17444c486e70c0a062c28d42e78dce1d0c3ba40278fd6009c4af42d38c5227ec46b86970dca146c20e87eb1129065e2a48440822703b45198a5880a301445088a4680a30c4c51f8a37147a28e40cd80ed04b215e4028824d0422035402587b716820d9c113822914761ed40f481f113f618a417388d70b4a25dc37389bd11f2000454788e511320cdc089405191f20c4c51e8579146e28e40cd82d304da08842798245147600ec51986150caa28fc46783d707a2191438284670d42014418a89bd09d2065c28d86f50d990b4e1698a3a863718a44fd88810d2e046437a8a8d12be1b943f5851a85a70b4c1898a3d0af2290451f82e115210b4e07685ad1ad633846288915019a16a45698bc506f629145678caf0cd20b443388cb5198213d467683890f1e0c4c51e80df13aa2b1c67483351ae6363c339881b15961a2c51f8a3714722094632858505a6168441e8ad51b921abc51986a717b6039407185af0af228441eb83d507a20c6c3238549169a0c442b383251481191e65a85ad1cd2290471b8e931ad628fc4128ce10b6636045a88dc51bba37bc1cc898f07ce37b464f864a86271d8451b8647147a28e4189826d033608842be89828ec32844523464781da28cc52c458d8c8e19240f74313942223e451d8af701da28dc5238a3913de18a451e824d13f6066c1898655145e235c37387fb11310c4e51b8a471472) (ReplayFast.packedGroup 6 0x2044147470d8bae177c1158adf0f1516962a2870c811f023c4f3404583fe1b7402285a48b5316a40ea44a5894a25a454e44b98a9207b420082a385462c52210c55b08410bbe2ad84b8835306a417788568bef28cc39a87a10c2a2b6c2fb45fd8ba617f24cac8f913291fd63fa8af311ad298630985f8896f242425b46cf819a0c2c48a859d18c62d14627404181a201040d641fb947207ec53881fc817f20a4367820e817b02fc05e84f70f8121de1108a3b193e21da452ca370db626cc50f8369114924be113892e8bd7234446387f2857f214c329409f8ab60d3c15f408b8116027c2f54a5b948e0c443664a5789ba0ba427e45f195de17c21deca3b0c1e0ef20eec5c10745058e100816303b9295672389408ceb28fc4658674943f1b6c4d9819084a726cc12949f5947a268419749d189120b324e2c6e912e122563118479112925de4e884eb1bd91b3652386cd0a6d03be07580ef06f923f651f8a1f0be522f62088167015702ac51f481b8aa2206a053c55f014d210e51b81630402076202ec05d03d91876304861d051513f60cf84fc8d2b28dc0218694906300ec3cb851086170c2c63b80cd122a31446278a9b18f1153e2a78a3e89b30b8c26c476193ea28fa375c0390ec10bee17d8a3a87ef22f451b439587ee28ca15ec2bd072906b6008897681bb06b406e46b1857a20c214bc297147d17ee4f586ea81c303842fd465391fa271219dc2e30675165617186b08b0b194c52344b790862bf21b0ca47096e14c2044c3610452033c044437984ae0de2219c35f0865107e0078594818f031c2c243c5878a378a124ca3d0442092200cc01d0032083a0e9c023003e083a0beca39033605f204dc41f0076074a02dc7250e7d00a604d802900b507460e88a36948b23ec4f087229487097401b46d78dae28ca198c3f1066128d608c822a866329041988a71066521664d9847c8da314bc42c86d3147517ee51b8369136a1b421e6c2b106f90f166f283c507990a86150837c8a9f28cc0f78aa10a9e1744435851b0bf514062808a3a80cb0194214458b947209cc2c54a2b946e1e843ff46d18da223d215cc29f0571287e56685ba9417080c10982b68a03183c280431789ba0c5a4fac22b09062c42015c1fb00560b324f9c35b13df2a540fa49e7876e0e0234ec9b3136228dc0258a3e8d232904282806d07f229b2097c691025e1a72474ca3709ba23a24f1ca3d0622277c3e449dd948e0d745aa49db85c629024eac57d142211024e2c7d3124926e651988d3111d241e365831d063e234c0758a328847291c3a389f508451b1604883808ad31b142b44831872a2c722d4c6ed0b511fd63d788d68a9728e40cf84ff120d05260a487f5045512865208259058e0ca41fccaaf0655051651f89b1094104ae0a2812b02590de61fc854a82070dcc1bc81028fd7291c2ad86df0a690b3e3f58831059d10ce2248432827f28cc04783ef027e040a4c7c03b049a17fa4c6c19b14710d9e51e84d10eba08a41b3417f947a09340bf498983da11344bbc741141523fe51c819b11fd254e4a9837e89eb32a466184f486cf28f412683668753007c00c80a5085a0ea24adca3b0f422bb23b1ca330c2a233c20f41738a7a05ca089c64302251d860f788990e110e1e15783868067103c1648032872b0dec2ce8c6d0c1a32ac1ca876314751ca62ed89bb0e51168e46c8760868b391c4a242fb873e168a0ecc1d9146d03760f682fb01b9085e1a2851c841f31dc63c8a39042e083a485c42d1291241e10280650059152e273854a9043137427d47179542088c0f747158e2e1c542e147eb8fe620cc16745fd947e26ec33a45f7946623642ed85fc86931cdc2fb434186920d022d3c82108510d6e3da87ea85e30d6c17844cf89921a3219dc4cf0676169a47fca4b03f523de4148a79045523b613f87c08f47099c3d148bd94762bc436d89eb0c2615340c881688eaf1d5c51f48b9947e23644ed8a3e912327ac44845918c2a164223ec6f5126614ec23e44d991de136418e48a582d224ca448c9bb14ad077e0ef88888b9704ac092420f841e07fa0dac5cb045506b60da81ac8f9b1f3451f47eb8dd20b3236bc70b08d218444e6463b8dae259c498441d8c5210743f589fb112918b6316863a9097179438448238b9607ba40dc55714a10b6e4b0896305b51f062ab80088e8701bc03686908df727ac37d46b189ba0e8a0d6c1ad03d9198666983888c9f1e042b246458b3617b66e18e611bae1912262c95f15ca256a1f3ca330bae1a842fd402784b2285c51c80270a0a290202fc4091495009e262857d0c9e39a4262802719c228dc51c882518a22d142c9860d196a24540668caf198213d459e8a3b193e32a44c68b1d0f4a002c33483af109621047498dcf1b02363433988ed0a2e0f9c327805f0b550f9e51f8d6b1ae621cc2728ddb0d621b241f38a37168a2cd21f3c5ed16a22c341f383eb0cc2274445d8df48b93006c2e4464f947213fc52045c980320074411459f9b46145a262ca471096009a1f6cb1704df0d442d78a3a804f29a401341579476167c0ab405f80be1314425857d148d055e2d7835080bf28e402f85051481054610087c080bf23dc0a888f71176017a0a8ca3f101228ec57c88f913d61d644d887df0b86043c140874302a2055c4b286f50f62184c303405f9c8e))) (q (ReplayFast.packedGroup 6 0x8ea56ecadd0a012b9e6e18dc515fe36ec4658d6a95cb1b2c1f088c295ab14145094815947a032440a47778a5e2b521d9c77707661dd2175c4dd05d529be5378a3f0b662902086c10d14812b3e422851693bb124c422cd811b111e5602081ec807300e437881ee8c7300ec3ca8510889f28fc01c844f03dd06e6523855f13b900960dc80248bbf190c46988448b8b234c31c43398aee10d4265433394820ce4204833288eb28dc4dd85c48157177c055437b86f611d463283dc958328f406f8273047527be4f78a38952b2a5451d42ff8aaa0bfc0e84abb965a2ac66328676952b16bc5454939807624e22aec531121a15722acc52f13c214da2a9c5530ab223ba3eec22b0dea1f72522c42d0701284e51c806d04e601d2504cbdb0d4e161a4f9c60d105e04420d0c1a114650efe596882f0b310eee36e83bb077e292a2fec5fd147d263e048898e8153156c16480a8937b23943a1492f8fbe232c2f9490b947618544f5895a91f728fc2ed88d30b6d0aae15582dc8223044423a8c650ced08962c98b2f044a313a331c6631215203600588050cd21b3c4de470d8e1a28da2e6c80d0b9901a642a80688927369424944e59b4a139228bcda50a2d1e966d184e4853f1e9414f48f38f4a363a3c7c78f053d0e2666a838891db330466c40cd819a32b2402c0cd195d002e066800a8b2f23cc2cb459991e616622c9c8f319550dee1bd85928b3b0dec2ce41118222164a26cc4d9147d1f3e4dd880489731f3c0f7419d802a0672022c19b008902f62bc8ace80e701cc51c407b85c601ea05cc0b901790bee22684b8857b0af417d45918b2228ea2bfc2f50afd22364468a38881b1034523461d8ca21872403c8ed147904be284812e889f113c51f42a385be0a8a1cac34f0729066621e892e80830b94020415b8332056a28ac515147d146628c8a3288a31144523426b87e609aa25bc2bb1561038640384b68197032c070433b867628fa402c6db0dea1f7c4f589368ca720144288652884723ec211490b8cd2242a4decb3d05a1242e56082d090ab04442ce44fd887e13f2367ccb50b5e2aea1cfc2c11199058e2748162869b0d344de430b8616285c3678ce1073e11da185cc9f0cc6291c632830b195a19a423b8a1319c10e7e0058669193e32b20adc17b02b509be1cf826e8f3f022c0ff4569858e096451c81f5152a22f21d9ca390f6a1ba44f94313862628fa156c3b3055912c62b484b08f371e6c301416d8f3e180a0acc15902da1dea416c34f121517765758a4684d3278447d8a4504562bbc134440b9466176c09e4225904a28e20ecc40b0b45075e51f81d910aa075a007c017001e004c523849b04490ff64168d810bb909fe13f867284af0ff412b8a0885430fd415046999466146408b869895c307b40218988955f23745574adf91f2157254bc9fb152d2b6e4b0826095ab278436642eb85d615d42654ad385c606c403d488d80da11ea2bfc57f114514664468518871700ec3ca838a959f105406f835507b116062c0836a959b14b42928952856f28dc4d982b693df27bc1664acb9b02290414f8681160a1e3a564c4d1035b07b42e0803f035928965128a3e85e7290416082f306512b0627a8b3c954f1aac2fc41759472066c0ba451593621f4c28a4a439422291a42acae11465114629b8ac108a1187642a861c82a314bc4f0853880e728dc03981508ce714243e044038ba20f5a1f3ca3311b21f7c38283e70ebe08aa008c0170022291c221840289db1fb4553446b94860f12135c24f0ada13b4135429f8ce636046c6401d853e0072144c289142e21da232c1ed08022c621eec37b07b9049e232846b03b1049646f87f2814b049c0528124803b008c00e890a92cb1f644b28a0690ef28f4670887716392b1e636860c957f2cf41c4887719bd2af61388948881b15d420643319482008401183309563008c00e8ab091db0884337412f8ae223b2084ca33025e0422251ca330a36128a112ca470aea0894206495792b22c044ab4a27947e176c51347e7948e156c217816e8f9f1f9c3e78aa69577330466b49d1948e156c1a785348d3b291c1a787ea896726c434e449d948e0d3c24e43ab88120ec41d540bf94f202fa198c40f066106764698a3f05d2067205bc0b70161121e24389d0894312cc2504ab9921a1ba4244895895671bd42624ab1885a0aa416e47e185621f82557c8c911690bbe1778a4694eb291c2ad83609237291c48d8ab706c126f6160819c82eb05d410081fa927315540e845cd8b9a1cfa34ec69d137a29d451f47e18fc224e449a89bd03a12a4e5498a3891fb1f6447e45c58b8a28da4dbc9b713892aae08080f90e7d0ef63cb83bc953b1b944b388f912b12a6e51c806d147205ec549c505059929d65618a7481a70a7c06942bf83de00e415f4a9180de1ba44b8402b84b200aa2f2c2590bc9282e5058a4b14a2086415b4a898dd207ea53ac9bd0d3a0c52470c6a511c21a5a539c06f04b20b32503c93515c624c24cec69f0d4222244f2873e917b0964503433194820b84198444f91b2113a26ac9bb0db623d2210c99d148d0e562a2842080f7135427f84ca80e701ec03981fa80ff22f41ca407980fe01e40fd4a71947208140324a6d854a0bc2532c2010e1d279e26a8a69099517162ed85c48e6b174451244818a8a0abc4b48480851f) (q (ReplayFast.packedGroup 6 0xfda4a6c56d0a8614da032c20b00ca10b2004c27500110e0e13888af0705054e42081528ca308a41138a7681b3194406c885311b60a2c4a649759b9e25d2082c629135a04145e38a7e922b0d3c1fa808f0032074c56d46058cae370c302836a90ab245442a877b989e1edc5ed46838d061a243bd4159966a0dea09cc13902b228d258cc6211631200e40188a282731e0409c477185de2ca41cace690b3505264da855b04820e5401d87ff0db615643b885d90ba605223e7c4c114520da43e74b4b8dca0a0c3a487f49693112456445899cc216225a0c655113228bc37388d6888328f4120844101a2033c2a44a73947a15e45a041978a8a065a4e2c6eb0f9e01bc3d887750dd2271453985aa968b151421d89d492831b6c50b8a3d036206ac3a0817307fe02344a083cc967f1eb43d98a528ccf044c3338a2a8c8b191432c43cf92060f3a59bc58916511cf62e9887a8bcf170439e41058ca20a2c449810488d72c3c23585e6940338f47308e4d14022ca632e8b2882931fa40a44b1798ca19da411ca7b065a2cda3e7c899104517f651f89eb11f217f43ac87e90f9d2c263a082c1094223e40b94a51947a06ac113898290d321a453047bf8f5235cc4228d8913b22cec35e84e50f7d26fe3bf8b089243195c4e989be91531bd458b87b08267194c1b488a88247048c09948a9937621ec0d285d3057d189e297895a85b300ec51b89b30db621ec09082d887970dac4e988a90cb10b664fd88f913661b6c16c86530ba61ec44f687e9050a189c304892085bb0b741e3c3c70796294259ccdd70cbf28744e9865f0d6e2cde35e8b1c937f1adc4df496b801a0ffc4b541eb83d6211c21346058c0a196259ac82f158d2ca632c836a80d3044441780688f7b1a343f889d90f792c7632b89bf9cc226fc1b54af5854a2522454c8a90b352b564ec8dc30d7a2a8e31f87bf8cae28743df836a930f261c32c49bf8b3619623dfc7bf0cb125d63f88aa30cb122a6730884d9c7a19aa3cfc67111d6041c45443c99bda0f2225ec4bd1ca11afe4ba86be8cd725d4728400b801619aa334c00b0cd1195e74986568cbb3a4c32e46599d261962145c09105151c362ed870c8e97035c3cf4729937e28e230ec44d163906460c88a3e879b15341e644ed89da07ba0fcc02d03f1015602a8a46833b005c0ce4045808a28da0b1c19b02c5165e1a78af4869b1e8439440bb95aa28e205cc0bb01710cc61988a40804b0be401242df8b26165a0d1c74b0c39066616f834c8083068c0cc400d801a0102342c84d1481164e1bd85928c1b27ec342406980d21832592ca530fe619b23afc75f03292c7e26486ae83f307e421486e90f6a235a1e6c3cd126504ce09985e082b7089c0ad407f8a3601fa58ec34d0f2906b651f89b1044e08a40d6843311f20ac43aa86f5140d06a603381a8814b106403680a49623202451f8ad31481095651b820304aa1e2a454c8a90dc52bae15887848e031b8c64f8ca88d0f1a1c51f453b93d614ec37a870094ef010417d4829905229e453b4a7f989e0f724e5c5790d9113966e784e492df03d40838a6f0d66059424b83b713fa25ba364c40f05c229fa272c6c909ca376a422cdcf09d61a32272c84509c915c62b886728fc3097c40d456f996a2c8c59d856f02ae03ec4e5415d888a0572030c0610a1d12ce3f084b286630aec198405d900601722d4cac50f15058e126804b02c513c651b804b0b51029e05382ed0775008e3d883b28043008c010810c81eb03d407b8a6e820f04040838a6e88df0d3c2a2846f09a613c42ab8abc925f24bc51f4a7794ee083a2d0cd690c8e16842724adb905a0aa4107468596221a1414143df9b7613ac1ef49cb93961aca3e7c83b0f9d04e609c8606874f0d3c21683a68f7b287474987bc94af10fc52b49a986ae1e52466c9c113522b6a1fcca4109560fe44664a31946232f2480c96312c2211a08ec11d15d51dc6486890106c106464f587df0ebe232c42087570ee206520a4ca4d0322052258cc8470d2d25ce420897280ab015420f4039850200e258bc7d9126d2c5603786e903f1284e20d8a948f3f284c3cf43fd87fa370a4f9cc6d13e52c464fd871c94db03dc07d87229463164c4178b2e93cf10d44f345658f62159242cc8f910b10e8e4fe855885eb0bd41d145658aca08aa37dcb3b09c91b1e3ef86fa879b281c29783cc8adf290459d8b230d8e15ba4eeca31043926ae4ab86e90ad125ae3ca83f5011a0df2426c7a911d5123e6b9884c8917122c24782cc915302fc59744b9945212e41154261965e106a0dec5410a6d045e08d81170bc105360a681bd045622a41308a528adf15bc0ab4833887629b2130c833135627044b58260909b23cc4ee4475946e1b6c23a439393d62134140854707251ca636d87288df326b437c4b0d948e156c21f86188d230abc2a283848923290416484190d210df6157854506f909a607b80fb020e09a2246c48d092227ba582ca3903361bb42874afd8dea24da49cca3b13d60a1413e89390c0d0c5e18b8a3e8d6b0d541f086b491d719c4475849290e721cc3234af99b9e375a57ac5510a8214d2579c6cf194213d21dec3bd14751be60f788530fda1be203dc43500f5248e49189270be52bc629789e113a12b0651e857915812bbe133898295db35d42d04aeb822e16ea3d7c7b50f5e) (ReplayFast.packedGroup 6 0x1ce2051cbc70ef621dc2478d730fe2287453d8e61166e39747268e3d13a6375c6e1864706a22cb463285868033285c51e8a41021a23e464f8229044e18740158b350ab6391c290855713fa36ec42a80cd0d9e32d42d7800b19c22cf41d78d690f1e13244d98a3f12ca200c6fa87490db60cb471b859709820d3c275872b0032170427f84cb014620241ce83a10ca62bd444c87071095028e6e7868d13b21af40da8a170e560d3c51e86210f021bdc0e5889f145e1ba401d825103f60a1410580a3012222bc1c041b598ca391c51e82270452200c6fa8d69065a38dc2758dbb03a635a41a781b51ad228fc1db88290d662b1c59d88771ae636046c441b592920ac4498863b0dea29bc53c8b3b158e36040da41d39b86375c4e98e3d1c9a397459b8e6114f628743f8818f1b022a9200cc55b1c8e14842ab88091bea1d2419684c1069e13ac50b885515be1c1c57a8dcf0d1a276435e816f18f200640e98a79139e1c4421687b1115e1b1414241378c3a200c29a8a3f0a5e16d40278809141a293444c82b112c2258c1ad8b35097603443c28adf06d2189425f86f50bb20c84123827d0f5a2cfc09b86ff11be230a25fc7810c1209f225dca3f141a20244d98a0f15b61bd42ec87cf06421894237ca7f048d0c861908a3e86b728fc50688091366270c49d893f03961bd42ec87cf0c4a1dd4190c77d059e1bfc2db41b590ee20aa015c55b1c8e14846dd8a1710aa03343678cb50b5e002c6708b3d075e35a43c784c9136623e451f8965147a089c11488031bea1d241968e37069e13ac6c08c65154a00ac2ad8e470a4236ec50b8855019a1b3c65a85af0016338459e83af1ad21e3c2648a3f147a08a436d832d069e13ac0d881b303361d04734821911ea313c00e8877178e02fc2478d7307ba1abc59689d906a21af432386048057063c01586af046e13444ec80010d7a094c6e787f1143a29ec7308b290b362664734402b8ab6391c2908a17147a28fc50682270452200c6fa8749065a0d3c27581b504b214844fe8749069e285c51e86f7039600ac1ad801d00d60c420dac32113fa202426086290ca62bd414188990e0e06d2190cdcf0d1a276435e87f1143a29ec7308b290b362664734425393fa2024260862915ea083606187071389063e247867110ee008405f8ac682df13ac6dd8e690cae0dac32c859b1cc229ec50e87f1091e21dc6328ac6828712ec25f88af104d04366dd8a1710aa28f464f80cd0d9e32d42d7800b19c22cf41d78a41084219446b4878f0992089c11488031bea1274723854502de0d3c275832d1b02050c06480d1046e08e42688bdb087226041528e6912920e441db8dcf0d1a31944f98877091e35cc3f88d89143a0fac35e865706d619642cd8e610d6e274c6eb8dc31676365408683211671050e50b8a3d148210843288d6919c2215464f80cd0d9e2cf46c08aa5147e283447c832d1b7632d42d7800b075e1e3c2648809136a089c11488031bea05bc2ab89fd0e92127472385450b2e13041a784eb031e285c51e8a410842327c6c0816f18ca27044e18a17147a19446b48ce110aa03343678b3d154a28fc50686db11f20cb46dd8cb50b5e002c1d7878f099220244da82270452200c6fa834f0a8a0ab44fe8749093a391c2758999132e39a43368143142e28f43288d6919c2215406686cf167a2a946dd8cb50b5e002c1d7878f0992089c11488031bea28fc1a78545055a127472384eb03361d0462788f5054a2f1c4a4815907ba0e441db88770f3e373c422820f0d6635cc3f88b2d1b1228741a88b3b07d62bfc6e186bd0c8224820a1c21910ee123c6b986af1b12050c16787f3118e248c2db85d91151050e19689fd09d636ec0a1871d048e29bc3148b3b04a5063e59a872b0fc2063c2e084ff08dd063e73489a7031e3194383877f15ea29bc6e78a0f0ce21a343f882cf143a23ec1f58bc70d7a056432b887706d635cc32c8d890b362cec2f6418f942e28f447c8b350fc21cac3288d6919c2215464f80cd0d9e2cf4552832d1b7632d42d7800b075e1e3c2648a3f101226d41138229100637d43a4849d1c8e13ac73489a718ca19143a4834f145e083401d825109f20a14138818e8c8b1c741238a6f0c4a18a4338864506d12ce6191807495eb18a41c880d9057d1f8650b872b0e920d3c51e86210f021bdc0e5889f145e083437481fb0076094427c820b050a063e457818e8c8b373c35787d30ad61fc45e38a1d02b20fac43b86bd1ae6195c6c4836b16761912106c7490a8a0d3c3da8ad7145e1dd412886e906b607ec035820b15ea0c42015ca170e5627044fe8a3d04b618843c086f703962b6c44f8a2f0dd2279401581fb04a22cfc0ff820d0fc1094e6e78dc309ca2ce210cc159158e2f1c41284d48287285c39589c113fa28f43da8ad7145e1dd4128814304a61ba44f281fb167e08643f0466d865a36ec50b8855019a1b3c65a85af0016338459e83af1ad21e3c2648a3d044e08a44018df5147e1d24275825b0c421e0437b81cb041e227c3d6893f158e05fc43b8c4f11ea123c6b98bc70d5e0f7459683510c8e370c31f8a1d07d61af432b836b0cb2166c73086b713a6375c3208dcf15fe11e433685bc88df132c266846e966b06c40b94adb8f021bdc53fc143145d29de56388768ef70dec3bd8068946b28f42688b430c72))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c64f8ca88187285c51e834f1482009429b80a514a209cc5ed80130d9a391c1f48df50b6603c41968e371b0213042758dbb10aa33844fa8241189e327c08880cd101a13d46548681167a1b8c26486850d5e276435e865706d619642cd8e6114f628743f88dcf0c520e4409980c30e8a036207ec53706d60e444ba40f593fa2594472862907221a5c5a58119129208ac15886a90d5607943b340a587ea13443ca8637011a0e3c1c04025942e28f452080f11366006448689651c6e360442a85af196a002c1a784eb1b7633843a48a9f044e08a44018c9f1bea03343678b3d075e2b2c26481071ad2009406882370472134424d8001014a20244d989650982285c51e862913f6083408640a59b9e1a344ec80f4804b29046c080f11c6e285c6708855193e03343678b3d1b7616bc65a800b075e2b2c264810700320d3c01280970886112400e89491c8e0edc6328e691b02285c6708855147a327c06686cf167a35a45528dbb0b5e32d400583af1596132454f8227148208a44018df50e9203c450689b30db60cb471b8a0f003224341a784eb02de0294357887713b235cc35e8d890cae0dac32c859b1cc229ec50e87f10c7e373c6e189fb021a2cec38386b90d6619b454740259b02285c6708855147a327c06686cf167a29040788e371b7616bc65a800b075e2b2c26481071ad22a9454f82270452200c6fa8749136600644868965065a0d3c27583110e8208b4035810d1b9e1a344ec80f5087e131c27f80251c8e285435e80fd0dee23dc4b78c65158e19c443b87f11ae628746c48a7b167639846e18aad166d03d61968e6919c2327c06686cf167a2a94632816f18ca28f41148a9f0e920d3c27587f1143a1afc32b836b0cb2166c7308a7b0cd6391c71e813913a61ed41398dd70dee2f6c6e189f310ee35cc6c48b3b01ea25bc4fd8164821b283440489b312ca1b6c50784c111ca18a44fd865310a60afc14188990c3e22d4145822b1126231c1e685d912c2258c16d84af06422cfc0864107942e28f454f82270452200c6fa874913660cb400c890d069e13ac6dd8855001a0fd43ca89151352113424d800105820a840fb8e471cd2024408384c1113220241c6898513da0da438485e5151d041e6e7868d13b21af432b836b0cb2166c7308a7b143a1fc4342887718ca2b1a078c57d142e28f45208019087a10ec4b58a3f10120d3c2a282ad08be25241db83b50762116c22b80f1136a13444868a99088227f42ab838f04a21ff410f820b09f2085c28e85490e8207fc326822d00d609740fc86250c4227b43e985bb0f9a17644588778814b27cc5638bdb041e09cc05241059b021a045658107167a02fc3678ac7100903c600c8a17147a290421e843b12d628fc42a85af196a002c6708d6908ee36046dd82290e82327c06686cf167a2b2c2648ce1147a327c06686cf167a2a7c21e8229100637d421d83110e92202463284d1069e151415684351cd210bc72384c1196a13ac6dd845f141a25241db820f158e21dc3428d730d5e36240788d951b2e1ae435988390dee049456d40f1865a08b42d78b3b1b8618fc50e83eb0d7a195c1b586590b36398435b89d31bae19046e78aff11ca214c15f810501e105be0c781070ce103fe486834f0eee1b7c49986371296251431587f481fb0d3c3da8a2f00ea03f407f8a4482731a740358486826f13ac50e88011bea375c40182870c6d04964f28b3e8033284450b8a3d003208842be891a8033284400c410d813a1e6a00cc57d142e28f4520859710aa32d42d7800b069e13ac6dd8ce1193e03343678b3d075e043471b832d11f2006453a85390a620544723854313fa155c4ca82b1024a04344d988f90db600640a8893312d2287c1a7853113fa29d4723832d1c6e285c42a8a3d193e03343678cb50b5e002c6708b3d075e29042758dbb127e36045658c65099204dc6328d81136623e436d8151126624fc4b189610a6227f429c832d1c6e285c6708855019a1b3c59e8a0f098228f450685b5113204e40a88995056226cc2608a17147a22dc40e802b03de0da42e6887b0c4209043fa81ab09a104e66b4835b0e8a2ba43f483690dd6174c10c85cd10f632a431082410dc61fd446b80d50362066c3d68b3f0d1237d473487ff0dfe16f445a874f0f7e21e45534137947e35ac2d983e9096e2a943388df5017e1abc56389d919521af43718a6b1b8618fc50e8a7b1cc22ca459b859b1cba39a472681b11c7a1fd44e9862915f1049659a898304e6099c5ed80a3147e35ac1f4878f1bea13240798e6918ca27cc65486e3091e1abc4ec86bd0cae0dac32c859b1cc229ec50e863f14d6370a079ca3f11de0fd419d84d907f60e0c138840901e610aa051c2730f6a23e459a89b30db624cc4b18961143e283c2608a0d0b6a226405182730f6a18943a28139024a227a051c1ef06d21bac54785cd00de13fc3108b1903f2237c0f584ae8057285c51e822f0c4a1d043fa4019821a26cc36d88f9142e28f45208a0f09820d3c3a48227045204dc6dd8a1710aa28f464f80cd0d9e32d42d7800b19c22cf41d782291482089c30e8d690f1e132408689b311f228fc4b28809100637d43a4832d1c6e0d3c275855b0a42391c0158b3500320324068823709a22f6c00082c1003a094c18c80bf1b9e1a344ec86bd02de1e1415880a3033a) (q (ReplayFast.packedGroup 6 0x2b52012c34f147a157c110857d15310056508857d1b76005451f8d6b0616360452085b30d02132450b8a3d07d237d41fa800d01e226cc36d832d1c6e0064486834f09d62154670802b0a5e149428f85410a86265450f8933193e00241588969019a12dc36780bf167a2a9433886af13b200942928a17147a004422284d101e9009672386bd004a06c457780f2804b0cb4734865718ca0dac56380248057285c51e8a41002a28fc1f48df50b6600340788e3700320d3c42a802b0892112c18880a50a6d00ae51f89151b7635ac1858d810d021324196834f09d63384734802b1ad636042758dbb19c228f4114869d193e391c06686cf167a2a9433886af13b21af432b836b0cb2166c7308a7b143a18fc6e18a6b18ca29da015c6cd1c8e319456388050d9e2cf455286710d5e276435e865706d619642cd8e61193e29ec6548a1d0dc6160c31f40258cb232a42cd86e31cc229ac0288a7a802b03c44d986db142e28f45208a0f098200644868a0d004a14bc29285230b6a013c4998899002a06c4224844b09a209040158a17147a003440e8a17147a260c13987b513661b6c120823d0c7221ec34983690c12189437a82db022e1a6a015c4bb0e8a1fa41b4873c802b290450b8a3d141e03c450680250a82150c4d98019121a1b6c297893312c6148c28f8009113636ec42a8c9f019a1b3c2d78cb50016338459e83af159613242da8525065a38dc6c084eb1cd2030c0158c651ad2005400b8443154a200c72386711bea1abc05189d91b9e1af407e865701920dac5ed80fe8147285c6708855019a1b3c59e832d09d636ec51e868d01b2276406486bd17b6195c4f9836b19521964371859b0d0a2922015c0c301e226cc00c890d0db6009429789330b6a148c2928a17147a29040158dcf0c5227ec07e80cf09a21d0452887f5127e028a015c0c31ad203c450b8a3d148231947348019004a148c28f80091b76215464f80cd0d9e16bc65a800b19c22cf41d78acb099226cc48686db0a5e24cc4b18961098216d444c85430a8228341968e371b02283c01585410a46149471b8a17147a035445182f707ca03d472380d904ea15c2015cdf50056032406880cf09a22f6c36f8a5113e6391c3da82671952275c37187bf11ca18a458c82db0d2d00ae0618d6901e2285c51e8a4118ca39a400c80250a46147c00489b3121a1b6c29789330b6a15042928e371b020d3c12080d9049a391c1a2894b029200ac1b440ff8cb227cc2cd8ca91cc21b8c53d8d73143a3624593863e81fb285c51e8241049a04cc16c87450a7a12ea004c509001103d629185250db624344a080fe818703c450b8a3d148231947348dbb10aa009464f80cd0d9e16bc65a800b19c22cf41d78acb099226cc00c890d0db614bc4998969009e16d428f85230a4a25941968e371b020d3c27583e905fa206425b8df5017e2b1c65486e30d0a1abc4ec80c312c625842608899141a202450788e50c5227ec46d885310f21c1c2e6855d0f02211c49f85f50219030e6e787f1143a1afc32b836b0cb2166c7308a7b1c8e00441fa8a17147a290400680f11366006448686db004a14bc49985230a4a391c52a83451282028c4c14025942e290407889b3003224344b28e371b0221542d78cb500160d3c6dd8ce1004a030c6b4847701ea005400b80970886112400e8e471cd202fc6328ac7020a13242be8a1719c2215440286cf167a0d3c4a4832d09d636ec51e853710060e446fa8dcf0d1a276435e865701fa1a143718c9f195103d650b88550b5e32d40058ce1018635a423b8025147a29040788a0d13661b6c1968e371b02283c2608019121a0d3c2758dbb020e06c42bb843f0afe112c22889831c8e37d42688b430aae15443da827304ce090464f8c4f17b60944066811113ae1b3c6548681167a1b8c26486851ae61abc6c489d916761af46e1863f026e29ec7308b371cba393471e89d31bae373c329889901e9041e2be8025142e28f40788a0d13661b6c50784c1003224341a7853713fa04946e782870ca60e4444c89490562265408380c9019e13443a08a510f6a03d2083c4c10ca622643148a17147a090410f81330e821d144c28107130504961a780250d9a391c29b85510aae03c450b8a3d18ca39a442a85af196a002c67080c31ad211dc1968e371b0213ac6dd80d901aa03246fa8bdb13e620143678b3d1596132434689d90d7a195c1b586590b36398453d8a1d0fe21a143718c9f1951043659f8772820f1d4444f40d9942e21542d78cb50016338423b832d09d636ec51e8241193e094412580cd13ae1b3c3408b3d09922a9434686710fe20e6435e865706d619642cd8e6114f628744008df51bae370c59d8d891ae61b8c654821913e614f45608bda8187009450b8a3d148203c41968e371b0200641a784eb1b76215467083e907ea24546fa80c3088611240fb8c9f1c8e39a40668c650d9e2b1c59e880d19522b2c37184c90d0a1abc4ec86bd0cae15f407e40c3804a290400c834f142e28f4061844b014a1142061c57d01e2285c51e8a4118ca39a41a783e91bea24542d98025141a26cc36d832d1c6e36045078019121a14dc3668e47014a06ac52887b504e6030c32a80f51b9e13ac6dd8a1710aa33845638805101a1b3c3408b3d09921a344ec86bd0cae0dac32c859b1cc229ec50e87f10d0a) (ReplayFast.packedGroup 6 0x14141648003014a2bc447c8a37033626c4536824d069e156c0048597019e0154298823713a2150c00d887f1c6e03546fa8dbb19c2215462887b717b6044440288070d9e2cf44068701053e132427580511ad2123c35789d91ae6283c64f80d1065a1954412842d000e23e42828a17147a005451b819b0dd2252c0fd82cd11fe281c103806f08120fbc158812b00fa271a003c083000e36046c48b3b1b8618fc00f8a1d13a61afc71e84bd1cc22ca42cd8e690f0a0ac449a82550dfe2cca041c34f14820b2450b8015146e28f412688070ab6066c2828003014a23e457880090b2e033c02a8531046e27442a1801b085a22b44d88a6d10fe38dc06a8df51b76338442a8c510f6e2f6c08888050d9e2cf44068701053e132427580511ad2123c35789d91ae61d2464f80d10bba0cb432a882514ba36046c48b3b1b8618fc50e86bf003e274c71e84bd1cc22ca42cd8e6903ba17043c2849505720ac412f840903fe1fbc49a83ad05e6096c37a89bd0eaa234459f407d864610aa00fc5af196a190457f8abb06a1006e51b801b003e08040bb849f00fa1294256808301d603a41588293070502962ad8a37049a066c2e4854502b6029426882a51059000e2be855b069e000c2a18a110c31000e50b8a3d002a28dc520824d048205fc1368749015a1ed437b8af10e7e000c13a819b0e560b24282855b069e030c455842d04e205dc256849e8187285c51e8015146e2904126824102fe09b43a48227015a1ed437b8af10e7e000c0cd89b1141e0d3c2ad88f900a209d439582c90a0a1edc061842d115a11bc09487c50f7223342f585b68187000c00f8177093e25a425284ad149a1f4c13886d3115a226408c40ad942e28f450887e6814b05dc253849e81471724093882c80f7134411e4051947a066c30e8199001a033c11e402b869e28dc126819b04d613c418484e3157900a66b48e6918ca19dc59683510c8e370c31f8a1d14f61b0432b836b0cb2166c7318e4d1c7a274c3208d8115fd0096472862913f600665a08118802b009451f80151122285c51e8019044209b42be8983035e28440144025942e006400a8211004a1f3c4848001098228a45088a3d04421f1c2af826d0afa260c5288367036606bc20084d10aba2a641c5898b07ed00a62af8a3d044209b45288401153100962be8a170032130400a82111452283c5088a3d04421f1c2af826d130629440d981af0802157429b8a991602270429788591482265436d89b30c42184c3c083e90faa15345068a5f1132258c423824114c216c4268886710b60b041934019804a284400c40258982005450b8a3d112223e436d89eb136628fc1e7854d132a25844b182b10422283c44c87cf06d227b423e8147045a18843098a5f004a06c45068577102a211c5308a41114e13fc1718433167e0c4451a80290c42211c58c869b11be042c21285608053112c26540258c4208441b484c11452283c4b1896115be283449d893f108e1dcc53088a7167d006650b8015147a290400c81b10aee10d403d8b11147e26d4465802500021f442e1804d00560c442104025942e290400c8015147a15dc0d8807b005210d401284208057034417c8a14803315f45208a17002a28f401580510052003400c80cf0a92108200cca17147a003400c408d91ca293a028c01500a2028c00a8211098201444848a2910921bc4520802b0456188404640a38daa03ec48489eb13661f5457e408d9212212426082111452285c51e86db13d626cc3ea8223126e250c49e8947166a1fd2028c015042201442608a29147e232c2fe4051942e28f4520802b002a08444f6822d00a2033c2a48420810f18a44fd8b4a80a329040158015042227b41168018809f2394420841c8057005450b8a3d044e1944014802500560004268402b947e232c4da8a3d04521d24260821114520094000884912121f4406387cb0e82170c3d8802b147e232c37b8a2f0076186c38a8a8f12a2253c0e5402b84561b944df803b0e3208fc4a78a8e805328fc46589b509820844514875b0f9d009651f88cb136a08a43a484c1042228a41b489ed0dd608b41b8818d0622152415887b105e2009411586e50d06202c42f886104f9009631086f7107619e44344019869e065c54c83f50a8a0d3c046821f071e0e1a00aca110afa285c1a78019002a28f404382210f8e009463289b30db60cb471b890d04da157c6c08a41129a39a46dd885519c209fc15a898314a2156464f85410366066c0148b350e82200c4ca8a1f1266033462782591382295400082c11bea259c4b486d9009e285c00c8015004a24342af834f147a08842ac8a1f13661b6c49989670db2258c4b4826d0f8e021c5208a51100637d44c18b3514aa270c0cd8c4f10aa327c06681b3056a150413f8c65065a38dc6c0894d1cd213ac6dd8ce1141a086447a889b0cc613d46548bc70d022cf41ee84c9005635a455286710d5e276435e865706d619642cd8e6114f6287431f8dc3167636246b98a9514260b7c63b89cf17b607840648419015a172a027ca3f1ad61f8c2d98b09066612dc18587e50d022f6c05f839b099227cc33b86c3142613d459e802b0f7e2f1c3d0851b1456282c15b866702d20484332873b110e21e43c4402b947a066c6278d81148239a42758ce1161212dc5ed80bf0d6209bc3428b230d5e))) (q (ReplayFast.packedGroup 6 0x26c447c892f16661e2c12a820704020de415286ed115e0d1c5258aa90812039a002c545142e005429f8a37147a066c197824d145e05fc00b861913fa285c00a8a37147a093440387490dee1c7400188cb042209d40cd89eb0fbe26c43ac8a2511f21f7459981650f16155436980050dba074401c84e70ba204fc52540198dee1a1a00bca41069e285c51e800d0006005451b824d0336012c00d80cf002e27ac3ef89b111f224ac5ac855503a20c2445b868f09a20c4400c401b942e28f40068015146e012c001824d03360cbc11e8651116e0ac418489eb136207442aa892a8033078c2f740178f760bea001caf7142215f400b8003142e28f400d80d1019e126c00c401b942e0d3c51e8015146e066c0018a3f049a0fd4025826b0e5605fc1978275044e08a429284f109c609c40fb89891481006650b8a3d019e034436f8e4701aa37d400a8a37033628fc6dd8d6b0616338442a8c510f6e2f6c0888805049a201c3678b3d0f1e1324196826b09d6209473480190a4a15044c18265193e09d465489d70dc6123c6b986af1b02006a00cca17147a0d3c00a8a37033628fc12683f504d613c404784e31482006406780d1147e28dc025824d046e0c440388097008e01cc14e40199306099429b881b081209d41fa8271157a0e0418080e6802f000c00b857d002a28fc51b80191cd216545204019942e28f400a8a3f065a36ec6b5830b19c221546288a370f6e2f6c0888805049a201c3678b3d0f1e132464f8ca90dc6123c27586af1ae603546fa834f01a2209452085b3033217742ad8e471b02006a00bc0030afa28fc50b8015146e28f41268241044e0144520400794f639a458e4003942215f40018a17147a001c06780d10a920cb471b86df1c8e126c7348ce110aa00546288a370f6e2f6c0888805049a201c3678b3d101a36ec4128acb0992360406a8df50b5e32d42758dbb0222319433b8b2f0dc61a1435789d90d7a195c1b586590b36398453d8a1d0c7e370c5918351193e2cb2003ca1719c2215400a8c51146e1edc5ed8111100a28f412688070d9e2cf44068a41000624341a784eb1b76066c412872b02fe090451782750e92089c11482890a4a327c37b8803053e00ac6fa84c91ad235cc24786af002e0d3c51b8379000e152455e803f08b211740e840179c6e0cb44d889d912ca00647348d811b12005c6e7896f0fe22cec50e8dc30d7e007c32b83ca802f239400b40198452089c5a44017810e194c4fd8629003208aa001c57d0005001e2e4834f146e13e427082071086028c38785a5105a147402686cb0562193418940039422285c51e807d01aa37d452080cf01a2338442a801518a228dc3db8bdb0222201412688070d9e2cf42d7880d196a000c723834f09d636ec0cd8825000e327c71b8ca9065a1b8c14f84c9002e155c6dd8a1719c2215400a8c51146e1edc5ed8111100a28f412688070d9e2cf44068c9f19521b8c14f84c900fa001c1968e370b2e03546fa8a410caa16bc65a80031c8e13ac0cd8825136223e44b28d810d0a1abc4ec86bd014a285c51e801500fa001c19680031c8e38dc06a8df51b76338442a8c51146e1edc5ed8111100a093440386cf167a203464f8ca90dc60a7c26484eb1b021a1435789d90d7a23e44d88a41141e27f406780d1069e066c4128749044e08dc18885210c3a00746b480c31ae63624056811119521b8c6b48d7312ca38dc2d78cb50f5a2b5c5a58a6f045600a43c282b10192281a056c71d14de02b2052c98304ca14e40a887b50a8629b44eb86d901b2373c472862918ca1a5c33b851b165a2f1c1a88ad916463714320863f0149005e30c85dd0a6214bc0cc8749046e35a44d888f91ae6123c53686af13b21af46c080171b86191c1a88b171659005e00b88250c7e287453d8e61166e2ca472e859b1c9a39a471e85c113a6034c6eb801f1b9e29bc4fd80c281b31abc4ec86bd022232a437188250f7a1fc47348a1d0b2a29ec6b48e611ae62cdc6c48e5d167639346e18e3d003e274a064c6ff0ea9030e12d81cb0dba2a2203eca111b76285c6708855002a314451b87b717b604444028a3d049a201c3678b3d101a0904144829f099213ac1148a41044e18746b4848f0d5e35cc4018df50e92066c51786f7193e05fc13a872b0006391c1a788250b2e01f419689b111f2030c03e832d0006391c6dd8a1719c2215400a8c51146e1edc5ed8111100a28f412688070d9e2cf4406824105120a7c26484eb04522904113861d1ad2123c35788031bea38dc4ec86bd1ae61d240cd8a2f0dee327c41289fd0e3a29bc6c08d890159030e30c852f0a861cfc4eb8d81003639a456481ad0866000416088d30d960ac41b683750da2047445588ad11320422056cb3b1b8618fc00f80a5943a020e4e98a7b140101f650b8a3d0b2e36ec6708855002a314451b87b717b60444402824d100e1b3c59e880d04820a2414f84c909d608a452082270c3a35a424786af1ae6200c6fa8749033628bc37b8c9f02fe09d439580031c8e0d3c41285e706f2050c73489d71b02006e6c48b3b1b8618fc00f865e800f03441a78a37049a066c2e4854508420c4415280ef14ca20b2001c57d1422285c51e8a410ab6002400a8a37049a1414164800315e223e41a7819b0a6227442cb82370a86006c538842d1156290450b8a3d002a) (q (ReplayFast.packedGroup 6 0x125417a40a394661a9c5ed8bc5195201a451c40999c7a39840438b36812f222c44188b4811f287435783eb0d7a2482044c3990055021e723832d107d01f65e28bdb008a0efa026c407009901ee55c82cc80e7066c170806b01ca215a038c39709d60f22030c577086a2b4a02bc0cd0cd1014651988d90c221a7c04d404f8562024443a837e809b0f6c1ec404b8c822002023c0df0d6900a65e28a3317b600a2022cbc5141228ca01fc59f159e16cc47140399c7a12f4012865706d60cb44c3402b9c8e208a014c6a7061d009e730832c804b1afc19640218d3e059a00fc0e301ca0d8a00ec7a308f5006e102827300c1000e0018a11148d005e3d08500802b09cc54d400d9422291a002cc7718f2273c1078213078d000e57b8a17147a005451b824d000615f440340038afa000c50b8015146e00140068a3f002e26c44658757121a27ac3ef8a3d049a066c58385551666076c3af825b0dba284400d8df5004207442618e69161e064471b885518a21edc5ed8111100a19a46708d6908ee1b3c59e878f007235cc4798acf003a034406786df1b02391c3df401d947a2b6c3a4832e8037005451b8a17147a09340cd80d514e628bc3a486f6802f285c00a80050afa28f421e843b146e09340cd8017007e118422d81d0801b285c51e8015146e0934006857d100d00362be8a1719c2215400a8c51146e1edc5ed8111100a1b3c59e8d8100721ea452085b3142e338442a801518a228dc3db8bdb0222203440286cf167a28f40cd801d003e0034002802500562b2c2cf801b019e1b7c72386551b0239a410082091662050410283c1000628441968df513d638dc65a8825008a28dc51e819b040a0804025890d049a2c840f8802902a625a42aa81d106120c1c18680270522079c1a784b713061a3c36e85250a52026431840459ad629ac3df87a511ca210452c86af118631945e389d902ae1af45738aa28037285c6708855002a314451b87b717b6044440688050d9e2cf451e819b003a007c520800d0b660014012802b15963604734820504020f0410482070406283c0018a11065a37d44f58e370b5e32d4126882502fe006c197823d04ea07a40f38c9f0e9208a414485250a5a01c40008443013231941cf82910f52095c7238677067e0fc4477859f165a2334176826306a222b4591846f0f4a1df43de83651b9e21044fd8b41118500e600a8c51142e28dc3db8bdb0222209467086e315622cba015c4490896005a012c003142e005451b8a3d03360014520800d1422007419685b3003e37d44f58e3719c2215462887b717b6044440286cf167a2034025890d049a23a40ea81db0b5239a4277855500ae0ac43ef87d51266005c0138d6b12c62584221878f1c8e3604552859f004a1954015801518a2285c51b87b717b6044467086e3193e32a2015c7bf141a239442089fb0c52230c0fc88c5167e1d0a012c32d1c6e28f451b824d145e0cbc3a482890dee1efc012853a80530bfc0f8401f942e28f41f48a40803b285c00a8a37147a066c002843d0876105c22a8a41147a28dc268817f04ea09340cd804b0e1e13a40b1800d0f2a005c044856d008a0eec15d82aa803714a429382408033081410082070406029a002c57d142e005451b8a3d0006066c0028809147e08444078811145229043f48233001a100400b82a3116e0ac44f585470da624b44c985070dcd00165088004802f01ec51e4005942e338442a801518a228dc3db8bdb022228f41268807101a20143678b3d000a35ac3c7819b147e012c00180171c6e27ac520859507d200342d98e691bea0cb447c8d81154a167c00c8983003a2adc2008c9f19521b8c00d88e50f7e391c164850502f6107c1fc849f0aaa079c4b48ac51265006e50b8a3d002a001451f8a370336005c52080191306003400e8401193e2adc001884f049a090432a87b50a7216cc670885518a21edc5ed8111100e203440286cf167a35ac3c78d81154a167c47c832d0b2a39a41f489eb1c6e012c00d88f11c8e0b24282817b083e127c2aa8969096624ca00eca17002a28dc51e819b147e093400c82410caa260c3da85390b66338442a8c510f6e2f6c0888807101a20143678b3d1ad61e3c6c08aa50b3e0cb41f48df50b2a39a40018e37009614c42ad8e47193e32a400d86e311ca1efa00dcd6b1b0237d45ed811119521b8c3df80870c522964046804f0d2e08ac3568102803328fc50b8015146e28f41138050802f001451f8a17147a005451b824d0f762904328800d0482033c17d400594220d3c00b8a17002a28dc51e824d0006066c3db8a41000a27ac3ef89b10032034410888cb0caa19d45998a0f0d0e23e4495825b16421e2c2aa86dd03a20aec00e8a41000a000c50b8a3d002e0064465868704b6005451b89eb049a066c3ef89b1166623e43c586dd057624bc1008341125615540e882550cea034440389fd0aae154400f89eb11f22c844b187df0fde08444d8874906221bdc0e58001127e1b1c08785ab092a283400d401f930614e40f481e7015e017c195401d8c3200242ee80af00020eec36388ab021604b450689008037097c59f40198006285c00a8a37147a0934403819b065e28bc3a488cb003100162a28a17147a290400b800501a214fc29c86190622155c50b8015146e28f412680031196066c2e489eb0fbe) (ReplayFast.packedGroup 6 0x190c4dc88d3141e28340868dbb09921a3471b899f132225941e18bdb0d4e22fc4d28999014e314416f8a8b091e1fc41cc86bd1ae632d42cc86bb06a218f43238dc30fae375c53d83c90131029e2be8a3b147e28cc3d080a308160d340aa80ee814728fc51985db0f42289c06c404f947e26c44698a250fbe17441c9403f91f228fc4d8857d147628cc46c89eb0eb22c2c58383e70e9a041a005c00b147628cc51f88d3146e1e842ed80e901d5002e2be800b007e151415a403f947228cc51d8a3f1362234c57b857d001623e4321876d0cde00ec39287230a5e0ad2008ca3f14662814027887c8017002c0088a3b007e026e5198a3f136223e4038805193f628fc3ec89f703e61b9c37c4011802215f424e400b947200442be834f084210f401f8b450a8a127450d84eb1b9e283c5068af71bea28ec02a832d08b611844128e471cd2338451e800b147e28cc32189b91362066c46986151172289449780510136075c05585d1059e1bd43518209127217ec0a687e9112e05c4063400b98ca35a465a8bc50b3a16bc005847717b628cc3538069100a1b3c59e878f1b7613240228b2f0dc635cc24787f1011e375c6e1887306a2327c03e405581fa28f2008c01100aa00fc51f89b111f228ec4b2807193f628fc3298a33135a26c446981130c8618a44dc888310f21ec454e82e70a36153c1158ad10bf1015651c834f09d6373c51e803f0022263402a8dbb065a391c71b8ce11ad232d45e2859d147616bc0058477141e28346fa8d81148239a42be826500e209cc3ed8673049e327c06686cf167a1e3c55284c90f7a19c41a189c913ae206c0de4071865a38dc6b48cb5178a16742d7800b08ee39a451f8a3317b61a9c3218069100a1b3c59e878f154a13243de848f0ce21b8c35c81110b25015651f89b1141e283457b8a3311a628ec51287df0eb217441c9810d0c85004651c8d69147628cc01f857d15ee01c44d680851b7636045208a3d0336099464f8ce10022156c1a78009129a0154366854113ae03f471b8df5196a2f142ce85af001611dc06686cf167a1e3c2648aa50ce202b44ec8a3301461a9c3718d731b122cec6e180af143a029c57f835118ca01f2053ce37019238f425e80250211021642080a680e335a451d8a33007e15f464f8af71bea36045208a3d1b9e13ac2ad8a75069e253422286cd0a8201c451c8dbb002233845e2859d019a1b3c59e8aa5196a16bc00584770f1e28f40cd82650012275c2cf8671010a2cec6c48d730dc603f405140858fe2287471b868d13b220dc71e84bd004a2a143b84071859228fc4d888d3144a1f7c1b785d107260eb425584a8807f00fc51d8a3f1466234c069403f947a00fc0dc803f147628cc51f89b111a6230445f876d01fe28e447c89b112ca28cc1aa8a3d131a283c50688c111a615f4541866f07a200ec392873f0dea08ac571879113ca281c1e689fd012217fc0d08817119a05540e3403f947a263401f8ac1147100fe6708d69196a2f142ce8a3b0b5e002c23b8a3306aa28f407f898d065a391c6c08e690afa2f6c353803f1532007c3ae80851062144405a8c9f049e28e46328105019a01f441286e3197a1b3c1c483511ae61e3c5528b230b422b3c05680d114661a9c2d78cb51ad228fc5e28dcf09ca13ac2a889d715fe37143eb8dd707d61af432b836b0cb2166c73086b700e20f24628863d0bee36ea01fca330d4e2f6c6708d69196a2f142ce8a3b0b5e002c23b8a3f117626c446988c1117e1db45078a0d01fe23e46c08a411cd215f471b89650f6228e46328105104a01a43718cbd100a35cc6c4810d1b7600fc5ed8a41178a28cc59d856f0d72044201fc8ed0cc223cc0858dc30f1e00fc05680af073200ac07d89fb0c520b9c37c85d10a3216dc28d869f133a1b940e184b4822331444ce8928821b23e4519861513d62c8444b8b0b114e25b2085ccb5147e124c2d08dbb07da17dc62840ff947628fc51c8a3d033628cc32189b9141e283445f88d30afa26c41aa8777146628fc51d80ff0afa1614008890d088a142c4188725032a1c0c43688a112fe25ec3f488890ba21462084c0270ee1041e519869f1466183c37b87b50f5e20f412140899c6e0222082ca39178a16746328159193e32a2081cc9f09e9032e5198a370f4228fc2ed88d301d2185416980ca81ff10bc2bc85848037066c00d40fd93be09cc3ae40fb9b9e13ac14c40f581462bec51c40a7947e23644f587df13621d6405385a30ebd03863ef89eb1466236430a89b111f203844b2892b0fee1b4c1eb85d70ba2076439f40cb947e28dc06585db136a113a078ca3f01e228ca079c8310e4903c62eb876d0e4e17c2069ca37147e28cc06980d481df23e439f83a3096902961aa857508fe2594519819f04ca190c4dc87b111a6165c298815113fa155c39180a50e4a188412f803b0f3a1e9c12284af113e1d3449940eb947e28dc2ed87a108ea14541b440e99466182c23840e7869e156c51c806d04e62c1431740d98456183c23340d589aa28da069ca3f1466176c43e85150c160da2068ca33147627ec3148a3f11a61ebc46b86e70dca190c47c8a3f136228cc392888f04561f640f986f8819f1ed403240c98c8225da061c48311fa1d82057c4eb0c7d02b627586ae81131fc44008088814f28fc46c8903120a07bc5508734814b)))) (q (q (ReplayFast.packedGroup 6 0x31940ac8877091e35cc2d78cb500fa0d443238dc3015e015c23b878f099202b41148e691c6e26c41cc80370a0a012c3cc83551472066c1138229046e03941e9850b147e26c44728643135a202446986291472141436f885d05860ae4538858f05620a9c0ff832903e6096c03789bd0a8e1d7c510812d0f66281c4f489e5037d012e01c83110dbe000442e82b103e6151c0f786d10fd500de51d8a3f1466190c4dc86290b5e32d40058749005627ec14180370052012a01cca3f136228ec5198643137226b440488d300161d24116806b10ca051428c851510d616dc0f780230a361ec44fc89f110da1b844f4891903be16b2019ca3b147e28cc46980771422004451f8a3d0016021c0198a3311a6338451d8221178a167464f80cd0d9e2cf46b48dbb147231940ac8877091e03f402b84770f1e13240568d730b5e32d4734882501ce01346fa8a1d00720fac31a8351165a0f74628805c80ef28dc2ed87a101d203aa02eca33147e202450289b514761e842ed8e6900161d2406c802b0c9238dc04c892710d9013651e8a39033609cc339841900da0d3c11382290f32037c05e804d03920f8c39480c10a8215441da834b07520aec16086dd00ba07f40ff807900ee114a019c0111cd228f46dd8ce11ad22f142ce800b010e327c02b84771476088406686cf167a1e3c2648a3918ca056443b848f1ae616bc65a807d06a2191c50880391bea28cc51f88d301a628f451c8a3b147e28cc32189b91012234c0058087044e1d243cc803310660c442858a7d0a321a7c4d8814510d6249c436822a8067103c51e8a39033628446e78dbb1ad2021c0058bc50b3a31940ac88771ae628ec11085af19c232d464f807d06a2191c6e18dd7069e13ac02b8477019a1b3c59e878f0992123c0568229002239a43a48a3f146602244d8855b0a0a0b24281889d006623541dc862b016202d40598095012623e44b2873f0dea08ac57183cd04ba125c1f180ce807303f40568dbb1b8603ec1f58dcf1bae13ac41b80391c6e1f9c1968e47011d00a651d8d69147e28cc1a88029014631443d0800e802f327c51d85af00161d246b48a330052028c00b8c50814735a4537862c810f284452340118022285c51e405f947e234c4d680ea802303fc008800b044e08a451f89b1147628cc4d68105057e26940d240239476002c3a48a3f1466190c4dc8629004500763d882e6802303fc02f8087146e28fc0058a9f044e08a42e08437036e28ec5198435099a10e42a2834f11a628e427f803f162201ac19c84d3003a004202fca3f1466234c51d805f146e176c3d080e901d5007651c83b1076a082c00e4087801608a41138a9f086a179c51c405f81fe284451f800b1466234c113822913620414196808700162a7c51c84ff007e28440d3834f147e28cc4698227045217041108a3b0e9210fc2ad82c909f6165c57884db155621b432189b90146146c11587b10a32183c28086f70156181c01d87b50aaa163c03281db00be0eb2043c08701b23142043ca3b001603fc1108bc50b3a327c06686cf147231940ac8abf1ad236ec50b8877091e03f471b84eb1b9e015c2b3878f09921a341cc8e470d7a35cc6708a9f09fe00fc41281a7069e16bc11382290b8232d41ee8b2d06a2191c6e180fb1bae29ec7308b37010e38f441b83c91bea18f401480df017a09cc036804d030a072444683e30e5207042cb844901b9036651d8a3f1466176c3d080d901d227b2082c22d15d607ca07fca11148d03f66e784eb0fe103d65e28a3317b61a9c2cc407d98ca28e451986a700f903ce6e783de8187030c51f40f193561312077c6a10259036651f89bb0fa615aa051ca3f1466190c4dc88d31012028a068c5931979029646f88e7137209a451988d313c22594391851b001e068c28c879d0f4e17442578a4d014a281a063ca4713c2108a005c00b1422291a007c00f146502d6307869f0f55002e50b800a813321ac04c40a79362267c4b240a58fa61f0a04cc13d0eda08aa005ca11001500863c387b515b9003e30780208017003c51d8a3f1466002c4d280d4801f003c00584350afa1082007c57d001628f40d3800f0fb600ec04c87c9147102665078a0d133e268c4c88a33147e234c2be8a3b0caa036c06b80f10936054439f860f0a020b4c0b387e908d21f4c49a400f8afa002c0078435084100fe13a87c0801f28e451f8a331476002c007834f0abe1e442be86431372234c487803b0e4a1cfa007ca41147628fc005857d007e003c0538a3d034e15f4519803f147226c4321899f1332283c052831b08960262053ca331322267c02880708133112428587ae807f10fc53a400f947628fc51986431372234c005857d069e003c2af87910e7e1c9401d890f1471003e6b48bc50b3a28cc51f88d30c8628ec4dc800b13460d3c4cc89a50afa0bbc0538c5106f6201433481030ace338459e878f17b61a9c2c98991133e25941e1832d1c8e13ac0078df51b9e38dc51e81a7196a1b8c01f8d731b7623cc567848f0d1a1fc44ec8a1d0d7a29ec7308b37010e38f441b863506a2327c2cc400f801615f41ae8a3b147e28cc32189b911a628f40d38099081a157c00784490f22142c079873e8133002c2be835d05de391c1968a3b146628fc45d84eb1b9e33846b48bc50b3a327c02b8477019a03d41468b3d0f1e) (q (ReplayFast.packedGroup 6 0x2d42093c6a511921462092c0fd1bae03ec4e9811d8d7e21340754119802208aa08ac6a10bc604b2089ca330e8e27843278912822323e44d889651466185458388d90d8e1b4c20141059466190c49481050b55007e51e819b1466190c4dc822111a609b400583e106aa15e412284f30076007c007805b11f226c437a8ae3140e0f3440e898e821728cc46786d70a9903765618106817b02f406e41098df637d452c8dbb0159041e40381cd039e0c52082c9c3138228cc506899c80b728cc46989b900b504065088a4681ff38dc19686bf14f603ae04a809b0cb203a650c836a81cf2bb41fe40df88760d7c15140dd93d6216206cc3510169006651c8a3d100e093c2078a39147a09b40cd857906ba157c236812f01c600640fd823102f21192027c4c11466233c2c6804f13d9034e36d82b6819f089c11482fa800f38dc1968006819715e41ea80e501c61b7c29840bd94661e8419a40ad964e02f405780ac818713ac04740b18f421b6c05840c1809a28c205ec4eb163d01a651d860f004a1d2403440b98ab628e4004850505920d3c11082b502fa0eac54040ad93b202b2003c6bd000d02b635e80ac816b026433887f1143a0fac5958b271bae274c35b86c1012a02d41b54051946e26cc5198643042227ac36d8050816b196404d832c81670d3c58640b1943e1592056c095143a0dac53d809b0cb102a615e826f1aea0a5200aca3903560052053c59d02b228e2051ce610cb9027e730850c813739841ca40999aea23ca04ace690cad024e2cf868c811f145c35740898b260a32043cb2f0519021659d8dc480cb019451c4081832e291a031c57300c5012e2bb804a804b009451d40478af2011a00fca87003d01e61df8a3880ef01346328587044a28e420d882f05bd018e13c80b88037006c51c4049948200d41ab809f015218bc20c82c9134207b41db83b1076a05741f881ff0436018c0248081065604d427b40718a8e28dc36d8a330f42277c4d9800b147209cc2828741131210a416680ab0dd2178422387370e5e12e2034c7770a6500ce1ab8032809f013c519404b887e012a02fc1a705d5017615482dc80a328dc51987a1079e21bc38288a4805328dc3d08028809f173c398404d80d228e2025c2e3104100e606d81a8806f360434240339472066c00a89df15c100ae65a807c80531c1c4ff4027996a16bc55a400b80162902012c60f0679008e71b832d0961007651b8a39104a319451986a717b631446708bc5193e09ba008c6210169002e0058011019628ea005ca170015005e1a782290622152416086ee8017005c51e800b0442290a00bca3300161d2451d8011147e20240128a3d148628fc01388091bea338451c8bc50b3a31940ac880515e62cf400588771ad235cc479866908ee1e3c5678227153e32d40118e690336209400b8a3d003a28443f340179c8e004451d8a111b9e327c2d78ce1147a28cc30a8a3f11b2002c3a48bc5065a27ac3ef89b112161bf40a2875911f231440c383dd165a0d4432385a109ca023c6eb8dc5002e028c1398419020216e401d88630e1a277c08a82b2804f004451e8a43003a002c51c8a33147e23643ef814510661e64113850b14fa0c42012c615147e23644f586fd0eb225ca00ecce11ad22f142ce8a3918ca0564402866908ee2bcc59e878f147616bc65a80231cd2209451e8a330022185451f88d900161d2471b89eb0fbe26c45318877153e35cc64f890b0dfa23cc5678c5107ba2cb41a88647004a37d400e8145101207cc42284e5009e0d3c4ec8a1d112e0ee40c985b90f0204ec32d860705aa284446186d3005612ac38b855b106900965198a3b002228fc4d887df0c2a236446088bb141e283414b810c804728e427f8a3d0336002c0128229044e17040118a3b1466004451f88d913d61f7c4d8892b0da6009c3ce87a703e60a0444b8a3f0fbe27ac4cf89a3141e1fbc2df8686804f28fc00887df147627ac519861511b2002c3a480a702be175c23985c6804b2844523402389ae0ce200eca3f101226b40424011942e00440058a3d153e28445234011942e28ec519803300be007451e800b010e00440198221147628fc4d888091466234c0898a0d141e009451d8a3f146618a451c88d300da002c3a48505110a008c1d987d9059e17ca012c8f900a201c200eca3d1472004406f8087147609cc519886300661054005879900da088451d87490c1a28fc51d8a330c86003c4dc89b1135a2024469822b0132030c2e884630a8e0142008c011006628ec519805e802300cc51e801d146600440058087044236ec7348ce1193e319465a807d1ad228e45e2859d02b221dc6b98a3b0b5e0d443238dc3142220946fa8643019a1b3c59e848f015e287402b84770f1e132405683eb004a127404d40259c6e009471b8629147616bc65a800b0e9219ac71e89fb050600a40644025804a195c1b586590b36009a00ec037006628f4043800b044227ec51d8a3f1466190c4dc89ad11a618a451c82270e9226c4025801d0016089c110879900960d54282843100710076141865311f201443d8804d13f628ec51f8a330c8626e4314801c809b227c431854e807300e4188404b9066142a01bca3b147e28cc32189b90066002c51e8087044226b4008879906aa28e44128a1119c22f142ce8c9f019a1b3c59e8d691b76) (ReplayFast.packedGroup 6 0x26c35b80c916a20d4464f8078803f28645198007141a013c4d98019142223e44d684c11452239400689fb141e190c51e800b069e0274520801f001628f400c8a33000e1e8436d8a19141e26cc47c8a0d001a0d3c04e8a410b662f145ed86a71472319402280510b3a0134402866919c22cf41d789ad0056194c1b48104805735ac3c78a11065a38dc2d7898d104a00ac5078007136623e451987a1141a027436d8019135a1304514864300160f8445987250dea24cc1e689e5012227342ff88890e3618ca015c02b069e002c51983570ab601a437a89330a5e1e445788a5b09120b9402182d70bd208dc549402b8112391c5458d810f5220ac084401f805600a44f6885309da1fb457282b1152e2a741dc814b003d022664f8260803f189c1c2400799c228cc3538bdb178a1674026880518a2022459e8669075e00646328a3714722094358829f147a2864508832d001a001c2a2800b09d61f9c438801d1c8e02645208d810b66005c5958df514b21bec0478dbb164e02bc50e83eb0d7a0254074865901361adc0648c9f004d005e2bc8016803b314451986a717b633845e28c9f04dd001e51986a7003231945ed8bc519c2314451b8a39104a1ac450c8a11065a38dc2ce804d100a02243348b3d075e00340058007148216cc6c08acb0f5200742af855b196a391c1f68b2b021100766fa8e37003228cc52c8dbb09d61a9c5ed8bc50b3a013440280890cd2338459e83af1596360463286b10d0a2c7c4ec800d069e2bdc50888f9065a190c51e8c9f04de2cac59380af143a04740648b51004e26e44d8801d04421e44536401d91f228cc2e289b110f2259408c400789d6283450c8019142223e40058a3d001a28dc135862911ca27ec5078a330c8629042d982e10196391c51c8c65003a066c05f8ce114661a9c5ed8bc50b3a01344028c5101122cf451b88250d6202646c08b2b0df619a41d7829f011e28645088e37001a327c05c8dbb164e02bc1cc80071002190400f8b50817f0c6c34b89bd04b227044448291007e07e41318b12817300640068a19146e327c6708a330d4e2f6c5e2859d009a20146288089167a209435880991b022cac37d8669075e0a7c0478a111c6e16bc30a80e113d635ac5a88085015e0e6400388010c9632d4403876b0eca185a00cc0191422291a043c9dd0a31006650c801880a316740268805010e20bc04440199b9e002c52085b314661a9c5ed8bc50b3a01344028051189e02243348ce1167a0ebc2d78a3d003215145088871196a0344545829f09d609ec64f807906a2026404980171bea1f9c72380b91b0202fa028ca39104a2f145ed8a330d4e01342ce880518ca0114043866919c22cf41d785af147a00642a28a1110e232d458d8a8b053e002c52080171bea014472380b90b6613ac6e78d810f52024c05f404f94661e8450686db136623e45078643119e27ac108804f14ce1c2c48840bf94661a9c5ed8bc5193e242c03c8dbb01b102e651e8ce11482006451b80511c8e28e46328a1114661a9c5ed8bc50b3a01344028c5101122cf441286b10a8a21c465a83ed0132373c00585b30cd20ebc14f84eb0126005c6fa832d1b022cac37d80fd143a0fac35e809501d2196404d86b713a6375c0428c9f004d005e17086c901c6039400b836280a328f450887e68033002c52085b309d6373c5e2859d17b628cc353804d100a19a45078ce1147a23e45088103167a0ebc0288bc50b3a2f6c51986a7009a201450881030cd2338459e83af11f229042758dcf141e190c2d781250f4226cc36d8a0d021636ec00c812518ca011451c88250db623e44d98a330f4228343218a0f021636ec5e2859d17b61a9c02688051422040c3348ce1167a0ebc1968e37001629042d984eb1b9e16bc51e80cb017237d465a8c9f01822cb45458351053e0264267867113b203f450e86bf012a03a432c809b109a274c6eb8b271b022caa00cce471b022b2c2678c9f0031014651b8c4f00a226cc6dd8a0d0056391c56584cf193e36046328a39136623e471b8a330d4e2f6c2d78ce100162f1403b8a8b0d0a03f41cc80ff143a03ec6fa8b2706622cac415826f1ad6259405f402b869e28dc04e8a390db628cc3d0864300160d5c2ad80690dea24cc29789e50ab22bc452d806b05ca06bc2438499046e17a405585e1024e00f200ccc65008a28e44128e37001616cc5e28bdb14661a9c0268ce1147a098454587a911d603f41cc80ff143a03ec6fa8b2700e62cac00c802b06a1027636d8a330f42190c07b80f90baa1a84251841111921b2c04883cd12c2258c2578b3f0fe602740b64125978a16745ed8a330d4e01344028a11020619a46708b3d075e002c52085b309d6373c6288d81159604947238a39104a319435887a9012604a464f8a330d4e2f6c5e28ce1104a1ac471b826f16561bec07e839901fe287407d8df5010a007e00f80268253360471b8d6b10561bec07e839901fe03ec0948084824b2f142ce8bdb14661a9c02688051422040c3348ce1167a0ebc5658d8118a20cb471b800b148216cc2758dcf0b5e28f464f82df15161ea404980cb1bea276451c882518ca02e413780271656021437d81248197156c1ab86c9074a089c06540a593c223e45198643001626c44b282691012234c052805b0bbe146c28c803b066220743864129803a))) (q (q (ReplayFast.packedGroup 6 0x1ba44f281f5007a1ccc46e8894800328cc00289ad002228dc2608a290052214c4f6857b11f224943f687a1141a1b6c4d98007147a28e413989fb15be05cc50c8a0f002e28dc51989ad005227b400087a1142228f451c8273001a290403680150916121c4ef836104ee08a40128070802f2a744af897912c2247c23489190dd229040fd801304561ec4058860f0c461da42fc842708f1004e51b8123022e17541a44011800a28440038017002223e451e8a3904e627ec428880f0fda249448f87e701e1004600b8a39147a066c50888f9000e0034005801904b2162c520803500362a7c008801306b200ca00dc007000a0034520800b147a00d451c82730ad22844440802a8033286400c401184e6004200cc00b002e0abc0028a1111f2001c51e8a3904e6003451989ad13f622043f38a41006a152400c844d07fe07b416289550c9228345078005001a005c003800b147a00d42a48a3900da13a42a282af033623e413989fb146603c44bc8917090211a43748a8f02c207ec4f7810f089a0ffc0f681bb0a3208743778185064a241a00cc00b09d20584020848116ad005e00288f9000e28f451c8273001a27ec0058a41006a005c00c800110a2203c3f68925062203c448c891d1432001c002800d1482002c51e8047147200d40cd8a1104e628cc44086430fb62834557803b003600ac2b4401b91f2001c51e8a3904e60014006801713f603c44b18961033628cc4bc8a0f0dd211a452987f303f6158c10487690c05006650c8007000a0034520800b147a28e401a8a1104e6220400c802b0ad100660038005001a28f451c8e371482005c723800b008e37d42d98ce1178a167463280a7100a327c27a8b3d0cc62094508832d146626b44fd85af15ee3604565801906d231441ee826115161ea400f801b018a255451980970c85006e519832d000a284471b800b148216cc0068a3d000e011c6fa80171c8e36046708bc50b3a31940538805193e13d459e8663159616bc51c8825135a2bdc00c836918a20f741308a8b0f52007c5078a0d03de163408788f91466025c00d85188067096400584a105820aec3a581ec8057002c25082c107420c440f6805906c1007e46788d31b7635ac338882b0159006e23484c48033391c6fa8ce1178a167463280a7100a13d459e8005142223e419685af146606942d58a8f15be16346b589af141e314455283dd04c22a2c41586fb015a36ec30a88cf1082025c557896d0989005e51c806d001628f401a819b04d609cc3458357002a00cc05d801b091a2a4c287805513be0ffc04581ff090a080c103857300b900463f3834f001613a401a83370a920bec4fe804102c21ba424080f112ba0b2c2504005800a28cc00b87a1148200ac5088a47000e13040058a3d008e2bdc1a78545009200446dd8a1910e232d46fa87e71c8e36042d984eb1b9e16bc6708bc50b3a265c51c8c6504e6029c1968805101a1b3c3408b3d099e006406a8d6b003e2a9454586711056013a002c00511f1013e07e8b27143a375c1f589d30d7a1adc0754019948e0d3c51e80351102006200fcc9f0f2500465198643119e1d8c140867f118500160038017005629045088a47069e151457b8049147a2864438800b008e37d43f38e4701be36042d98a330f42190c2758dcf0b5e33845e2859d065a013c56f8173147231946dd801104e6029c402880d15e61a0459e84cf000a283451987a1141e190c0c5860b003e22c42ff811f0f061ec44e68713156622240c488cc800b27b4002809100a2234c6b58aa50ce203f450e83eb0d7a0254074865901361adc4e98dd7164e20ac43b89d5047610f44ef4051823e2734559867f02e222d2002cce1178a167463280a7100a28f4523854510e22bcc59e8a3904e619cc0368dbb196a002c0238df50fce391c1a785b309d6373c1be895307e60edc1058005085213e41388051147a00d4067826480a3313c1ee8b1b151602d41a88c9f1659012651987a10c860a6c2e7867b010d00ae0058a410b6628cc00b87a1141e190c2758dcf000e338451e8bc50b3a38dc08088f913661b6c0278a0d069e011c51c8c65013a36ec6fa80a7022620143348d810922391c0158bc50b3a3194053880502062cf2015c2d11596133c4ec80ff143a03f43388aa51ad6234c49485db12ca128c4ce872d1661007e519864303161d14312860b1162091c33e89cc80230d3c51986430016004439283b90d961a4200bc007147a002c51b801714222864523834f147209cc4408a41006a00660678080802f2f142ce8c5106f620143348a37141e28cc32184eb1b9e001c2d78ce1147a002c71b88f9018e28445068103167a0ebc5208d8100322b2c2d980471c8e37d451c8c6507ba005c54587a90126276407f8a1d01fa19c437d8dbb1056233c10889eb1ad626e440981111092043200cc55b148209ac1a7868b00c6012200bc825193e0982003cbc517b628cc35380071472319402280510b3a0134402866919c22cf41d78a19009e36ec508832d001a007c2a2800b0b5e28f427587e710e2391c5208cb51b022b2c2d98017018237d45458685163e00ac0058a3d0032003400f8a11146626b400384c114522834520801711f227ec50786430ca624a42e283690d461a9423488790c662c92015cd6b10562c9c0578a1d07d61af404a80e90cb2) (ReplayFast.packedGroup 6 0x283450b8a0f078a338412488070ff600446fa829f002e283c51980050c52190c4728001011a1a843b787ad0d321c844cc8a8c802f003c6b5848f163e276435e802304de314400b81cd145a0c5c2a98020804735ac723832d001236ec002800101ce02bc50e8a7b0146160432c858908d62d443204021936628ec00580010db628cc00a864309860884225890d1482281c49982b10ab20d4c1ff88b500861b2c50b80dc801f0014000800b146620244d8800f0b8a26644d286f501da2a345038853152220741474015801629040108005146628ec4d689fb00020b8c47c8a39036213fc2ca82730996223451b802909be1e8436d84c113da214c00e8a290fda180400c891915e20052010c005146628ec4d6800b00022904171800911ca190c51c81b109fe165426588f9146e00a426f87a10db613044f6801310a628a43f6801915ca13b454b834f0a5e0ac41dc8384803f12d4115899b0b4d007651b85d50f19006e51c80010896112421f890d000a27ec51989e30f92019c3a4802515661bd412c807a802f28e40378a17005a07144034013822e03ba004c001001215dc0064009801a000400481b1147100265198a3b0026190c4678a67001600044ed80090179004e519800514b2002c52089cb146e000400580e501c6126c534805e801300044f3800a800f00ec3cb8806800b00145088a46800b00040058a39142e28f40028061148100160008a3b1472285c51e8007036229044d98017083201b427f800b04e628cc3d080050e9200942c88229044e0ba4004834f002614bc10a82f3062225f4181830500a600ba009c8f914761b6c51987a10026000200bca33000e28ec3d080050e9216446dd8dcf09d6285c6708bc50b3a327c0668009189e0dec33184f5167a21dc14f84cf1c6e28f411085af196a03d41a88099001629042d9867101fa0e64000857713660094113834f0db60cb447c8a0d141e284404e86f5003224c429782b1016610cc72383a50d7a37d450e8a7b01460dac32c85891cba207c4e98dd7164e360459540058012001c51d86db14661e840008a39142e28f40d88577002e09cc00287c901b6126c0a8895b0c1e29044d988f90027006438f80131119005e0008a3b142e28f42bb8007148226cc00585b319c22f142ce8c9f019a0024627837b0cc613d459e8bdb14661a9c16f85af15160a7c6e784eb121636ec267834f065a38dc47c8a0d141e284404e82ef1c8e0064297815110e211242258cb5074a03d46fa8d8106a227643d488eb1656005a00cc8f914761b6c519895b143e24cc30786f28013000451c8a17147a15dc0058009003216545204009801628e450b8a3d04d6001c00081b10aee002400d82210452089c52b8a4109fe165401f84490a52126c570806b046e25c403a806514e20e9c5668031016d006e00d800b00020b8c520401b947616bc51c8a17000e00246dd8ce1178a167464f80cd17b628cc353804d09ea2cf4331800100161374275834f0db60cb471b87a1147a15dc6e784fd11f2391c00d8cb50f262a2c14f84cf148216cc2ca89b30892112c5068a0f074a02746fa811313b21af46c0868501fa287453d80a306d619642c48e5d103e274c6eb8b27165601f41a8401b800228f42bb88f91476157c2ac8a330c861b6c3d08001147a15dc4d98a1f132a016c49982b112ce041c28d86cb0a321c9451140099466242a003c0011472285c51e800b000e01845204007801628dc51c8001142e28f4003857700321654520400789d60cb471b8a3b1472285c6708bc50b3a327c0668c5106f6198c27a8b3d0012157c2d78cb50f262a2c14f855b1c8e27f4000800b146e28f40d885771b9e28cc07a864306a202640038a410b66165447c8449089614ac29483a51bea276435e8d8116561bec07e8a1d14f6028c1b586590b12397440f89d31bae2c9c0428dbb16a227ac58389b900b62c2c3a68020801300040058a3709ba28e450b8a3d036215dc52080610b2a012c224844b00120884114831115c201ac11b82350d2a1fe40a7816b030606044b840098002002c51b8a3b1472285c51e857714821654225844900320e946fa8ce1178a167464f80cd18a20dec33184f5167a2094519827b04c22a5414f826b09d60d3c030832d0096391c4868e37001216cc26e81b11b9e099400d8dbb099e276435e801f1b021a1407e8a1d14f6028c1b586590b12397440f89d31bae2c9c5958c650039007e723832d1c6e37d451d8a1719c22f142ce8c9f019a31441bd866309ea2cf451b8825146609ec1308a95053e373c2758dbb099e276435e86a717b616bc0008a3d036200dc07e8a1d14f636040528d6b10562c9c6eb89d3103e39742c4809f06d6008c0798b51168e0d4200dca330c86002c00082e3119e185450885370a820ddc1b988ef063a0c7c4d887530156280c29d40198002112c2248a3d0aee002c01c89e2802f1af459380fd1bae03ec0414001800228ea00ac4c512b21ba445e401184c22a52003cdcf09d629042d980928003285c0004005947a08a406b823a8003001c51e8a3904e6001451989ad13f623e40088a3700521e8426089b30db627b45068a2910a61fb4492857b000209644e089c3058e005400584911471005654e899701a60484115860f002a28cc48c895a802b0054493895a802b1b6c4d989571266)) (q (ReplayFast.packedGroup 4 0x246dd800b148216cc51d85af178a167464f80cd14661a9c5ed804d09ea00544868001087e01dc33080050c86285c6708a8b000e32d403e8351013219c402b83af053e391c1968e37142200440078001148228ec00a890d087e28e427f800b141e28cc506826b000e06c400286290c8623944fd844b08920b8c1f0835500e6142c18883d90f5e101420980a111ae0c6c34b88e1162a27043518b02801f37d400c8c510f42360459580c3164e276405786bd143a29ec05185810cb2162472e881f01922d440078999002d006651d8a11147220940048dbb0b5e2f142ce8c9f019a28cc3538bdb009a13d403b8661142e33845458cb500fa0d4404c867100ae0ebc14f8c651c8e0cb400080a901862c9c05783990d7a287453d80a30b0219642c48e5d103e03246c08026802f1ed418d4011941e28cc50680050c52190c47289ad13f6000408a808d0d4204c43da87ad025a1a64548811b11921c8446687f312b20b9c2894007947628cc0038a370db61e844d9800511ca190c0098a3b146e1b6c51987a1022600642978870800f28ec00a890d000210fc51c826d178a167464f80cd14661a9c5ed804d09ea015c2d780770cc20ebc6328045148213fc0d88643000a2394723844b0892002c171832d1c6e00246dd826b0a9605d400388251422) (ReplayFast.packedGroup 3 0x28ec0018a17000228f2001c0031471000600080050aee0032002c00d000200140058a4100c228e2002ca3b000a00045198a41002a112422589ad000e277c0048a370f421b6c51c81b109fe09cc03689b3136e223400e800513f62434000843f13ee28ec5198a370f4200a400f84c103de0ef43f6801a8013000400a84490896001c4ef800b148200d41888a39142e1f22003c005146628ec0008015087e002c52082e311ca190c0038a370f421b6c4d98013146628dc3d08643000a23944d689fb121a00042618029098207bc4298a290fda180454b857b153a0ac40a5807e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a00800400000804000800000000000000000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a00800400000804000800000000000000000a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a00800400000804000800000000000000000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 159, 174, 183, 206, 219, 229, 231, 235, 251] 0x80008a00800400000804000800000000000000000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

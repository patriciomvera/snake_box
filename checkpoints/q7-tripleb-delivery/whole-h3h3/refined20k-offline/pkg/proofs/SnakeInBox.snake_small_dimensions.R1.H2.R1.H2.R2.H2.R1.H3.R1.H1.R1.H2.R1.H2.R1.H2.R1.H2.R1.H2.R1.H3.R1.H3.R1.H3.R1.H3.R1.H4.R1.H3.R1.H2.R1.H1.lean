import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdb5af24a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1288a0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb215c2a853)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc157b2f4)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdd5b3364)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19426845)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122894)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x124898)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x15629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xeedd63aa)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1942a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe6dc6250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12781e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x20238440861)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6a054)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xed5d3254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394568a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b724c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be35c678c7)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd95ab248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10f195) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe65c5250)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee1cc2b853)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12a8a4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1be36c4f89b)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12689c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbe15c27847)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd159b244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x129822)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa25449815) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120890)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd85a9248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12b8a6)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc05792f0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcf597242)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe25bd24e)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xee5d5254)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde1ac2784b)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xea5cd252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f80e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe05b9370)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc2a853)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x87)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12a824)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11e80c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12681c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1942a845)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x610a212422843084)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12b826)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c4f897)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc638a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12789e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeddd4254)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe9dcc252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3545a895)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b23542c855)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xecdd2254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f636c5d89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdedb624c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee19c2b847)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd8daa248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122814)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c738c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de39c578a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdfdb836e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe618c29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1a233c2884f)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c668cb)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf25dd256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ee4f48835097620e22d1c9e506c201cc06545a185ea0bcc26b453f900214fa2cfc2d305b2136a2cece3b1c95146e28d8ce28b37146c67045998a36337a2cbc51b19b909ee13d8c0c8b2b09ec605458184f630222bfc27b180d15f613d8c048a1b14345ff457b8a1a2ff22bcc50d17f515de2868bf88aeb14345fb450f8a1e2f822b9c50f17bd15c62878bdc8adf143c5ed456d8a1e2f622b5c52316f115a62918b768acf148c5ba45658a462dca2b1c27916ad147628e8b468ac314745a2451f8a3e2ce2294c51f166d144e59485290a262c6a2afc529162d150e4ef854284d32784134425193ba0942127c24f0ee227aa2aec899158622722a7c8170a7f231444b453d8cf22a0c33b4435886a14e630886768a6f17742ef89fa8a631dac496879a8a5f138c299880d0a4d149607989e68a4333c43c48cf28a3733640008cda8a331bb437786f10de613743fe87ff13f501464f380ef00a203d228ac07300d514461578059056d143e5ea84e717ad14365f9861d17e9142e5f18a3717c909ee60084ed1805038e5d480db1755002e0058bbb17522eac13d800b0a2e148c5dd80e316d22de45c5800b177a2e845ca427b96fa28b45bf40e397562ea45af8a2516c1002e29780e30a462dec28b8b6d0a422d7428e8b4d04f6143428785110a2a142c0058e491c8e2b72005c00b15d5142e2858af88a2b146458145118a2a2c42287c511164114362868b3084f7146c59f40e38a46145c13c851d0a3e2e3c5c88b7d16fe2de45b48b6b16be2d845ac8b471672038c289850f16322c6c58a8b0904f62c1a071cb2916462c9407185248a5f2e945ca45298a522c1426f8b068a53143c58445258b72279a291cb6f09d22dc228bc2790a422d6a13cc5230a4a145c289850f16562cb45928b1916362c545848279160d149628f8b3a8a4714745a445218a42147c28d8b3c8a4314745a5451f9666000c59a451d9682138c5a1451b8a1a145c597450d8a22143458f45118a2a144458745158a32145458045198a32146c7238e4515b5146e0058ae88a33142c57b45178a1a144c58e450d8a22143458645118a2a144457f45158a2a145c7228e4315b1145e0058ae68a2b142c57a45138a1a143c585450d8a22143457e45118a22144c7218e4115ad144e0058ae48a23142c579450f8a1a2bec28785111c7e38f4569451180162b82287c50b15dd1436286850f1c8238fc56a450f80162b8a286caf10a172784576400b93ba2b7a004c00914f2002a284c00914ee002a27bc00914ea002a279c00914e6002a277c00914d2002a003c009149a002a002c0051416001a276c0051412001a274c005140e001a001c005140a001a000c0011406000a273c0011402000a271c00113fe000a26fc00113fa000a26ec9e313be27da26dc9e113ba27d226cc9df13c627ca26bc9dd13c227c226ac00b13b60022269c00b13b20022268c00b13ae0022267c00b13aa0022266c9cf0015132e4db800a899326d400544c79362002a262c8d90015130e46b800a89831e6400344bf8f2e001a25ec795000d12ee3c9800689731e4400344b78f1e001a25ac78d000d12c63c58006895b1d6c00144a58eae000a243c755000511863a9800a88a71d4400544458e9e002a220c62d000d10f63158006887718a400344398c4e001a21bc621000d109630f8006880b17e400143b38bee000a1d6c5f500050e062f9800286ff17bc001437d8ade001a1bdc56b000d0dd62b4800686bf159c003435b8ac6001a196c561000d0ca62af80068623157400343078a4a000a181c52300050c06290800285ff147c00142fd8a3a000a161c51b00050a8e28c8006853f145c003429d8a2a001a14cc50f000d0a5e2868006852b142c003429389be000a13ec4dd000509ee26c800284f3135c0014277800e13540024275800e134c0024273800e13440024271800e133c002426f800e1334002426d800e132c002425b80061324000423d8006131c00042378006131400042358006130c0004233800613040004231800612fc000422f801212f4005422b801212ec00541cd801212e400541c9896200220e3c4a50011066621e800882ef10ec0044163887200220b0c4370011057e1c0800882bb0df4004415b84fa00120acc27b0009055e13c800482ab09dc002415384ea00120a8c2730009050e1388004826b09bc002412784da0012092c2350001048e1198000824308c4000411f845e000208ec22b0011042e0b1800482130584002410782be0012082c15d000903660ad8004818f056400240c582ae0012061c155000903060a980048173054400240b7824e0002054c1250001029e0918000814b047400040a381520012050c0a70009027e0528004813b028c002409b8142001204cc09f0009025e04e8004810b026c002408181320012034c0970009019e034800080cb019c000406380c6000202fc05f0009017602e800480b7016c002405980b2001202bc0570009015602a800480a7014c002405180a20012027c04f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27ea4ebc9e5019628a406449d58e861c4a4e7c00105da255a4e6c58b0e25272e3d58896938b0adc50782b28dab10ac1fc436786ce17c42ae43f98802296c1fc460593d6092c24483b48ba3217c42d89fa8b6f17444f745418a8215a64f280d3141e033a2b1c9eb049611f41da45238daa27ba28bc61b0cdd143e0a087ce8a1b050410b817a8a1718043028217006205ea13dc9eb0716102c1da427989be138207cc80d10121362071c9e70a4a288c07c40d7868e0d0c4fc40b391362b1444b400b8a16271413d850d0a3a2fc428785690ac6002c13c85170a462f445df8bd316fa2e5406b8b7d177e2d3c05989e481af2d5c5b580e316fe2df45e08bbf16be2d8406b85b713cd038e5bc8b6716ee2e345d080e3176d158e2b18b87172a2e722b4cb950ad22e845dc800b17a527160b78c1a8a1730b461589c50a1630724e2c51d17da15ec2ca857382de306228ec573138a159c5dc851d0ad22e8a4e2cbcf0ace2ecc5d48bab179a2f045188bbe8acf14745ce8b948a3f144c5c1451d8a26158c5c445138ace27144e5851d0a3e26f428949cb932a2d524e2c97916c926f65918507164926de6668007199d26d667e800519fd26ce68487ab1a15122e24589e71b3a0ddc6cd448b9b3623546ce441f9bce107c6f444858916382c2428e08891727ac2458e0b09023822245c48b13dd26c671585091c5915ae71980091c6915a62b18b8d0ad625e428b8b688ac715a44d889950ac526c64bc8b66932b2d3c4f2807f16a105be6078c1102de27b24c4c1f503c601dc4f249858be213643d38896870b27ac1c285e892fb186c39e86e6842332441088c928c7f27bc31f85f112d525e65af809516c125d66978d3f1a8234d469b8d2914be34922f9c61b0e7a17ca4b1c9ef12e625d440e863e92bf137427484da92af097c1468238907b1db441e49458de21bbc2ea47f58fea27ea47fc7d50fbe13ec3f984dd0fde27ea3f9c7ed0fe6137225fc9eb097e12e448048f38ce6109415184dc906720cc4f444258cde109433948e985d60b8426d48db8e96185433748d99aee35e439a887b13d1235e0d88178917f27bc4b58ac712e5120624088bd890a27aa234c46913dd22ee4f3858b11731d0c2e14143866a050c19d4485930a12144f744cd83e207cc0fb84db05ba13344fc48b7836a06dc26b4511856e14444f583bd076a056408284da916b27b420a816b07f522be50f81e4915305a409c819b030122560f9813903cd22462d884db00720352266c40705be0ada262c9eb081a0e341da4461898a118426689fa91070e8c1d084d690db102420989f890cf27a43b788ab1016260441a486593d220e455b883a8653279c2e383290b85214e2cf82b0906b20d44f4485188fa0e2c237483191fe27aa417c1f509b520b603e80ca904b252433748239ba624c46ea48218b7e0cdc3fec87710fa13723f3c89f152e22823eec87710e621f426e868d13f51f3e0f08a1903c9103e20789ec8c4704ec311429185220ffa3e6c9ed080229741fd47c593d60f4409d83ba8d6b0bbc35a47c39182232c4fd4655893e19522d2c5a507f51f064e1881f0b1e225a2f8c81f0be11efe3d184d88f5b20743d1889889173824705848b131227a23ccc73f0d561c623cbcc4718b91e5664881f919251e4e46688a28f232a042e640f781ee279a3c7c6310e391e364f6839708521d5a3c5c83d13d1187e1c5861e8c431e1c4a486208ee727b41cb842b0ead1dc630a86de8eb7247c55d89228eb318042fd4435886610d23abc3f913d91d566fb84f31bf11d4e30884dc8ea30e2c236474f8f3e227a39acd77069635e2399c0f913cd1cbe26e87691079119e17784668e530bbc23440f393ce2884079455b92de2ac44ba4095812a156c4f347259aa2358a386cda509de369a37bce150ded1c261cb84628e0b298c23546fd8716119237cc77b09b9193e3278e1e8def193c70e4321864227a236dc92b125227ea36bc99d132627ea36ac46d148e118a2e5c5c914fe172a369c6ef0dd11b4648e8ad112411ad623e84668cf3120c336c1b908d119ae34f85fa8ccb120c234464193561902190c31f14a60c8232fc67f0d0627ea32ecdd307a63752245ce090916382a32dc7df15061f7232ac1b908dd193e70c84f71c35192630d891a8c871d2c32146478d6a1acc26c46458bae25aa321c9a10c83186c36f463f8d621abc26c45f98f3e17e2316c8cd113518ae3378aa30ce118a63f287e713f5189e3c0891a8c4b1dfc3ea46238772294c1dd461f93de06e430f46218fae2afc3ea45c18b8227a230fc47f08d517e640b88c5114117de321864f0a7917d63a187168be71aac4d086de8be3207426c45ef8d5627ba2f6c46713dd0a16142828109ad17ae26e85d50ef21f722f4c9eb076a0ef408283cf09b516e614485b8885b10ac216866e8bcf261c4b645e58c2e19ba2f1c349068a136a2efc009137a25144ce89d28bbb1f6455d87dc8bb327bc4b98acb12dd175e47588ed09b117563f487e309b9174e1cb85d1893a118a2dfc85d0b7d171645688a513f5170625d88390b7f218426e45b9850e135a2dac61711da17ea2d6c679153e19ca1d2c38b074a27ac4c885ac8b6715044f280d30b6303ec07e84da8b5f127c23145ad8eda24b448045ab9006201c26c45a988c6169e17c82f709ad16961c888e913d5) (ReplayFast.packedGroup 6 0x35b253ecd591ad129ee69c8d4a94f3345c69345799a2e34aa2b2c5650af129de64a8ca693bf325465549c98eaa32024d8cc6d190126566368c868afb15f462e416f82de30e24bccc211871257e0b78c3291ff308461948e3910226c464b48818eaa265464147558eaa25e463747558afa23fc62f457d8aea15f4624457582de15d461a451589c6004c2d0851482df12140b78c22805b003c00684df00960a1401642eb85d61fc43fb82e112bd19ae34581a913bd15b631d87430b0e1c4a2afc63911c2139c30b86030cd512ae4e4888084a712ac12945138a262ebc2af88e3178d1216289856d0eaa2ec220fc41f090926d620f89b48e1b1c344da4a759b9e3772539cdd11bb529be6e78dda94d736dc6e24a699b6e370a533cd8d0b31298e6ba8d8494af35cc6c24a539aea360a526cd731b0528de6a88d649463354c6b14a2f9a62350a516cd331a8528ae6998d44944b1484690451b9962146a511ccb30a3528866478ca0943f32346504a1d991e328a4facc6518f127766338c7a8017002c62a49bd8016314a289c9bd0a262e124decb81173515ae711856a8b2b38842b5457b9c46389a2b9ce211c4d147628e8c3c8ac3147461d400b8a3a002c61f451f8ac2309228ec9bd0ae616542bd851f0a3a2fba4dec561185126de2b08c268ad738942b5464f9c2e193a242ce07090926d670284849367380c4fa441f9bca107a386cde3083d166e6f0859a8b3336642cc45979b2e165a245cd950e1a122c6cf470d8e1a36a2290ccef0a41160667685808aff33ac2bf457999d215e228dccbf0a3515de65e85768adf32ec2b74565997215924d8cc7f132b31ac4bccc5b11ff31142becc310aeb05bc60f456d978a157a0b7c8e302de15f42ba8be7178615b20b7c16f1825238e5d6875597022e5a294cb150a51167658985288ad716742b589b11c6115ae2b58e388b3b16743aa89b11c5d1d562b58e36883f1d546fa841f1bd91d563aa8dfc8b37166c6f9841f1bd5166e3aa8dfa8b3316642458da28b331c346d645978b2e122c6d045978e1a36aa290c5970b32148467d4599936a341a2cbc9b31a2516062c085970a4233e22cbc9b51a0916064d98d108aff15fc2c0852119ed16064da8d028aff26cc68745798af215fc2908cf48aff26d468045799366343228dc51b0af227746654579936e335a2bbc59b0aee27746644577936e33522b7c5990ade2774663456f936e334a2b2c5970aca27746624565936e33422b0c5610b02147c5f585788ac305bc60b455f8abe15fc2bb856f17d1157e0b78c148a5315944bc89950ac214a42af89bc87230e4447189ea91ab37bc4a58df08d4b239c30186a504591fd66c98d910fea36441b18d928feb22c44f4437791aa0ddc4f347f38dda1bc437986ef11fe1dec26e84fb0fb21fcc3fa47dd90f61f722d4c9ef093616a24ecc9ef093e16a2094c4e702e20524094475d9aee35e446c89d88a5b00043d387810eb9149e271852d0a4d14d627185350a4d01ae271807100d5255e3a189cc91af00044ab48af89c602b4046806a904b270c4e647598092141c412475183e604e445788948d6b27bc23e87508c471ad44f745af8076235a1e8c4e70eb10e264f583d10c4508e60008241071208e2145c28b0a9d0bee4f782fb0b5d14c600285308b6b139c2da45d38ba627ba508c68b03522f045df85db13be04444f243f987f227b2507c33b14ae0cf2505c58f0d4214ba504c09d00d20ce2503c33f14460ce24f9c899152a22824dcc17d146605fa079c0f301ed02ae27480aa88d711ac4f7446388c627ba236c46d13dd0c6e18d89e892a700043ae490189e6254a3cdc90113d513de27b89b88a1300143cd44af8a1212ba067c0cf13c920ee41d89e8906f20dc4f445df9196177a4e9c001047120e641c89e8876b0ed44f544ef89ce04a218cc31913d10c7618e89e8863f0c7c4f44323864627a21c1c4ef070518be276862e93a3138c03540c981922792069c0d313c9032e06589e4819b03344f240d181a227922fdc4df005909fe002827e877b0ef44f543b9877227aa1dbc3b713d50eee1dd89ea887f13cc21f406180060182200c40113d90fee1fd89ec87ff0ffc4f643fd87fa27b2116c4e70bf5001e003822c8807100c4f64903920627aa482c90513d5241e48389ea92e714244e8496f92de27ba4b8c97313dd002600489d292d725ac4f748fd91fa27aa4b6c97113dd17364b689ee81e303c44f340ef81de279a232c46513dd17262e489e68b8f138c29345c38b9a279a2b8c5c313cd159e2e389e689670024259451f8ae2159c5e48bcb17822efc5ca89e50206279c5d48baf1732147c5be858d16fd159e2b38ba913e627945ca8b990a3e2df40588b7e940b1c54553871894070a3414784d6940327bc4d086ab117d27fe44b8ac11139272e4f6840107fe271c4e547a198821a14621438f871e135a07ac0f513cd138626f87a10a0613824fec67d0a7127de02e84da937b26f459345678ace2eca242c4851c1d27d62428e0c93e7159c5da4995932a2d4a4bcc97916c5133601d805f05610ade0fa81f309b6091c26682b693e304f408581e493c734d416d8d368deb324437a8c9293c335dc4318d7882a30abc0a882b093bf1a4c0d884dd000a136a4eeccc30e8e33024edcc9d1922292c64947eb9a6a1fac69b49d990e6))) (q (q (ReplayFast.packedGroup 6 0x16065a68580944b2d3451245618b3a158228fc59d0a3d05be294859d02dd14762ce851c9393167429489c891031674294888097fb14a42ce895e97f714a42ce88e3194d2fe62ce85290af915d62ce85290ae912162ce85290909144e2ce85290a251d562ce85290eaa321a4fac00b13e9277600589dc8e1b2354386441f91aa107a4dac8d51369166e46a859a94d72f245354a69979229a22cbc7f50b2d16663fa8d8f0b312fde5e48db297eb2f246da4bf393ca03f401b80d297e305342774bef8b0a207c44b4bed84c60cd202bc17b00ae0602408c9e909b220443b1883497d71374576877b124114964f3837301ea1494047804b09ad2fa635386a90e7a186c24384d9162209f428b4b6181a228340674ab38f022d82409c837156620e2408c811102613624b7c9a1130225ba565c03d042e2b2a5f3cd3505d634da5f2c50512921f521aacc91041e324a1a7c34f06aa27e25f1c9e900fa122418c466d93de127c3364be19342186c3734aa58d561e6439f8aa50e252f7e1fd8a6d07f92f761b1889e97b70b5416b89f897b301f403f883497af22ac44c4bd593ca033450c80d097a727b420a816907fd2f4603b81f503cd2f3609f8bcc979f279401e836110592e362448b8c979b00f420d81849797193c4d986f7178d2aa63708aa90dbd26f603e89e4801716744de800b170230ba005c56100152f264f68daf072236c22cecbe302822f92294c59d008214a25e3ce290ad52f162c285530b8d2f0e3d08c1c977b00c42068bbb827e05ea5dcc9e90a7621f44194bb786c627ca590c3211642136a5dac0950ab20ce25d9c37711920cfa12ec25d068a281a5d8cbc102062efa25bc4b712452ebe3b288308b1316142c484d8975b012c5d3c0310bf52e962e482950ae112e625e84b9106d24fe3c38926881f24fc20789ea84c309844e94ba3806a17ea5d0c78109b112de25b891a973f11c42374b9d881a0fea5cdc10909b52e6633e860f0a792d166a68d611ade2d125cbc40d13d525be46e896e972715643754b918cfa13725c7cdd71bb219746e38dc88ebf1d7c4a94b8d80fa2db25c5cc910dfe324a5c4c5530dbd144e5ca8512970f01e45634b858b3a00fc2944b839a3234a202ac0cf00aa032a190c9e900f20d241904b819882068c6214b7b9aee0d646bc4b7989fa137221ec611124610f433b42978a2e186c14b4b7798821a4c6214b7598d231c221dc60f0cee10ec3744b738f120cfa5b8c60f0dce10ec33b4b6f865a13725b6c13f03bd2dae23f846e96d303dc0a185b096cf03f44f34b6586221ba23fecc910e06324a1becd770ffa35e2188c35b062220e21afc37d06be20e2089c11309b52d8e09f83ba86eb1e2c1ba883496c31d8c4a94b5f810e02aa55cc7d915721f6a5aecc410d16310a5adc5b101990a5e14b8676968b298c54a8a671b1629a42cb8b4496a31bb45a84b598a0a279a42bc6ef10ad2d5e5e08bbf16ab044408b84da96a708b426c4b518de627ea5a7cd6f1afd2d36672824d19cd2d2e27184d6969310a42014b478baa13743bcc7790fbd2d165378db516822d0e6df8dcb1bad2d06386859b0c9e26cc2b986f70b292cfe37884dc967b31c46424ae595ca27b259dc53b107d2a2e4f388d113ce15642828570887320c421c890689cb139413c44418c1e1bbc3734437888210dc373472f8b862a2c2b345c193d217042df853b0e5d2ce64f6840d0f992cde2aa85c6917b186c2ac89ab0dbd123624688bc966b27a429d8afa95ef27ac5768af696172c2c19a4b338e4e1e3a598c94b07f90936127824d13d12cbe4a584330fa90e9e1d383af08d92cb620a803d055d2cae26c8b1104f1215e30986e684cf099c42b83349653066c1754b278e4e18c438f4b2592960ff2591c17d146a060a590c9e904920d141914b1f929610a43ea411b93de127c2914119823604644fc4b1d8c7a1c4a58dc9ef093e19e2240c98113de12040dc846896331c4c5528718962f252428b4b15882a04fc58a816d02f52c5620a813f04822c340bd4b1384361c62588c63b0c721362587c63d07f52c360b584d696170254049857096131f543ec84b111e52c1e31b863509b12c16098814b09dd2c0e0b284ee96030ac452882b495ff27a4299899115f52bf631a83d095f727a43b78a928da7184c3694af989ba17543bd87de95ef27ac48389050ed6182426e4af5914e22cc36d4af391be238426c4af18eca254a2a6c54d0de22bbe3748aa10dc92b9e46f8ae695db24b449784dc95d71d942964ae9833e00ec4dc4ae78ece14b2572c3fb147e100a1c7c38d071d20b64f2821710592b8e11f89d295c3098c4e94adf93de120c0de84688cf319e44f74add93de127c2318adb838206fc26b4ad993ca085c03880ca95af00d455f473b8e761c8438c4ad58336067c2f1422384461c62569c39f073a135a565c41b027e28ee0bc8a3b02f52b260c18ac78336067c26d4ac180fa0c6a55fc24b08360aba55ec217157704c40bd45a591ba169420589ea956f00cc0b985fa9563160c2e34aad80fa27a2473c8e511ce1362551c77f12a50d8e458836313d112b645888ab13ca105401e82b0890f121c256891a952b35fc6c087351ad635546ad4a9393d222ac41a4a918c621c9c38d4a8f8c7616443894a89841e0772542c9e501a6286c0664a8188160a0c1ff4a7f9ab2) (ReplayFast.packedGroup 6 0x285e20a8bdb19011cce4f380f5142e1cca042c069010a078a66cc9e500ee15a266bc7a70f5233425fbcd7b09172fdc6c4848a99ab33443894cd3813a028c0f140998132027c0f14b918d022e42668c6a90d4e1362667c021003e00644178b5e999b008400f8b5713c9332e10d8aaf8e2e2abc38a42e99a6a0ba469b42e59a6e0b9469a4a5f9a6a297c69b4cc98c621cf438d4cc7901e0bbc4f44cc393da10546614cc585de27a23dfc7a50f7d330e31e83fe998327bc2328a6508d532fe46685050fb11de646287789427279c46685708dcb060c50981808dc71b9454e86e296c32d844f2415782ae136a65ec1df0136079265dcc7d0dea32e66428c989967024c52581ee890b27945ca848496872fd45a14cb1806e32ae0cf8184994f27ac4c1890696bf16c45af482f83e620ba651c9e5007a085c0644ca1890611ba553c611129219c45538674993f19f43078676992f205440c84d8992b20642ab85c685e70bcc11f828104c1323e01982ae991b270c26c86470b1e1c4a4edcc9f13b631f46424c8785de127c42845cb8b96279a5ebc80b17ad0e661cc8ae08c672e2c3fe84dc89c318cc2704c83826206124c2c985112d32061598a4f056130662eb8c18856f102c15b4c7f80b201740644c79835606bc4fc4c6f811e2742636c0ad015e135a096c3d909b624cc0964c6b86ba27e2266c1510999319e02f84da899b133426d4c5f9afe375c6c58dcb0b2e31765fa8dbe98b7024c52a472d8e4e1cb44b9c16b181124ee395893b12e530ce04a8a54955b22ac5568456983f293c18f4a2988662a02052c0a513c9259e2c8858f09b109264f48249143503c603e807f152503be0778a2901e1115e1b188ab063d093e2c88c32814b04c412780a512ce271c610424f82d602944e385d712ce163c39e8c1f0e32086c60440a5814a139c223844f08b6115c2c6858b0b22163c4f384d9049e1e0a4d1c9a312ed31563c48a068f071e9c4a9877f0f06281a127c59109ce163c26c89e5049a286c3b389eb026e093a22bc45713c9295619d8a550671314e3d38b40943727a41918a1b0639115e4e384e718a617c461480a5088e115c22e845b12ba317462a8987130227ac09b87cf18b6271c39e8b1898b705ac206821709de0eec02b80c318b53176223845b08ae029462a898113d604dc20683b498b7055426d4b738f0a2dca62ac9e906c201f418f4c53938e1aac6104135826a281a619c235046230ca54fc36311312a6654c89ea923f249454f891e9893024c19d40a593ca271c0528c1f02d600f420a8abc862327a41888526988f30244f2407f80fe2792604c41518110ade5808039056d30ce3938b070e2930ae351898712ed2a663cd8a99120d30a635589a112ed308e001835309b5307e39e8c2a981300f40bd48538506214a052c0a513d2202c27384470b22163c26c85d71811093e127827a98132b9c29689eb049e04dc13d463780722f52310c363106904be04a80930be5029e1b980a6825b000c26e40a798120cd404a85f2814b139c4e3844708ae11744de8415014e0fc4097858d01a2178c09680a5186504be05383f1082a26f44e384a70952111c22b845d025e029c20a89bd07e2271c25384a9088e11744f280390c4104be4f284e70bc604b40978c290c6e308c60f803d02c605fa288c9eb04961442619cc1f09dd03163c28952814b02942f18c29018a0eea618c98312ed18de3938636825f27ac0978562984b153c46289858f522612310cc33188a1a8c60a8a04814f10544de89c7094e12a4223845708ba30c41fb80a68b27231431040d18b262d9c068412d825a13bc06181e0814f139c62386a3014e30cc3518c250b262d9c06840a7983e178c27780c5182e0eec053858d1851311e4f28c45826230fe10b81de987b0d845964c3b826e0ed261cc7a315e103464f2803906c2034261ac6a30e4e2812619c1ab035e035a612c73d0e32309460a40a78d46029c3968a04986305ac1ff40a7814e029402b81810182178a10fc21f03bd30b63a38c2b8d562c6231bc9690be218dc38a4baf93d613644738bae98531a8c4c188dd134225da611c6a318462812613c59316ce034a612c03713c9308e2738c1f13061cb427788dd134227944bb85f10ada2a3c2f180d713ce1d1c06180c101fe001a610c73d151d307e09585e29837237460cc99f12ed2d9e2c58b6713c9305e39e8a90982b1c9c396817c8b1b16442f84051981e01440a184da816302c42c689e69827349469d8d3d0fd6345453c4c118b0a2cda607c9e701f6022407a4c0d819602640664c0b9882310c0d481b18362136a604c373180f024c19a4c0582f6031c0be4c0383be03640f14c018a0a159a5ffc0ff020227e25f1c15b09b52c9e3a18b268dfb27bc23e86fc970b27ac20586048c8b27bc4d0864495bf27bc5c283a315be220a5c2c9ef090611ac23681bb0b412b7e2d08ade890b144c2428bb117510ad61568a5b05690c664f48b8506312f264f4807d17c612245c2ca6106352d164f482ef09060c6a5a0c8cd0b16225a4afc36306ee22822fac58b0be9235627684dc8b3b1c6c54b871c8afb167461789e5170a2e544af8797178615f23fac8d50fea2f246a08d4f1a762d12533c8d5168126de3fa8a6689171fd424548e38b3a26da2b2cb4d0ac915fe5a6857e8a53167429488e31955)) (q (ReplayFast.packedGroup 6 0x318c4ee4c599916276a107c7470e31082e107820b09b5315e62b86ad18b137764f6841515c9376e1c88b0e9bb31ab45104a3980760ac21dcc3bd14720ee26bdc05b09b5122e6bd848a9ba300ec16c8c809b9f00ec4294dc998ba372a6e2c7a70f5213626e1c9ef071627bc24f8622991f0d846474dbf86c236fa586c16d161929de53b85649b8327ac125847d077936fe01c82b8953327ac4968a989b6f1dec3ed4a27867a289c19f4db58bc60bbc1924db388fe07925e8c13f17a136c61c5847f16c52f4610b8bd097930d845e44daf96fa279c5d58bb10ae92dfe26c8c9712a504a609b8128890b12145becb7d01622dfa394c49f0e5136b645580f913e536ae5e68d2c8dfb11f41c586fd149211b25b1c9eb081a2d8a6d4c49f05de120c2f68a710cf1369e04883349b4b1a7c35084d89b470e2c5104da18b3e08145ed483393d220cc56288369b3f27a4455878a9b3b10541fe4d9b80fe01f441b4d99828204fc41848bd8e9622f25e4c9e904962f226c6c0891b1923561a9887711a9365e01b805302f1301e4f280fd1ad112862508c069b2b1a8c50248e99a6a23a469b4d938ade32646544d9189c234da6c7c0b106c615726c6c359141d122e2458dbc94c30cd45308336813f027c26d4d8b93ca2f54069836317b134162f1825d0676022426d4b4d85920b14159457782660ed2191c31b013a0c8a2b7cb4d0add146e5a68a1d1916146c64e8a25195a28bc2bb8725179a29346968cdd1a7e29bc6a78d0514cd15965a685649b132d342bb4a23969a288a6c2cb4d0a352d6e4f28c0516b5360e4f489871069235646a84da9afb102c4f64d7584ae274a6b9c323063e09145c344af919a2c2223cc479095d35b62d385ec9ad3279401b8a848d4b18543524d6586ee2ecc04b81569ac718e44ab4d5993da0e5c1ff49a3902e268a6a9c40d07fd2d0e46480b2812f0cfc04b83349463346469789751456353c5188d5f149a35bc66e8d7f14de165c5a18a668bcf27bc40585e69aa327bc4e1881712d52f1e0de82f9011e01aa531cd5b1ae2298c66e8a6f0e1a193c5e386f71366166c6eb8dcb18ba165c6bf8a951a8727846b34b75993a276c37a8b7499c712240ef4391872227b2566c4fd19c526be4d7849d123920a64148acd1a8510ee21d8a8d16e133ae3d48cea9a971cf466884d90c2a1ba26a4c5050e8610926a3cd350fee34da545c9ed082a2c3a47eca8b0e96279a415c47b095d20a6415882911f935163d485030fa9350e4158829106134e648d8acd123934ce455879f0fcd34c634b873d182e2a5c5994d2b89fa1fdc3eb4b498e96186c375412d9ba6375449a812c8f1b27b45a48a3d0f19349e391873113f5348e27e86810ce534861b188ab1659347e4e18233046216446124cd9800a1372593c9c30d462c9a05fc09919b102f605e80bf055d34764f5827b081604141de4d178aaa15c2689c6ab1a11333e03b8cce9a2303ec03b80c89853270c6144d0f918a1d3a686c1f703e227e265bc73d196b086c38d4c6b93ca03ec66c4c4f86d231aa5f8c61904592d3665b821b196914765a6851d148630da28ec51d189d290e6208c43148630ba178cd491a8e0bc440789e8825b374c0968dd48c1727ac305876f0bc323f456688308bb7176c2f084dc873706d41cd8bf09a1701f410b81df148b29140ee4d098e7a18f43894d0791560d8c22b81530635096612c89d28f4b1e942724b49872e2d22669c16d12dd24164f28361007a275a275cc6d09d5187e4f5879b156a24122c1c61f13dd06862c1858709b106760d0819d13f102ae26d882f00f6021604c8cd3010a02aa682cd5f1bae35bc6e58d7f0b2e3172681cc1d12f2312c6268b811a0330bc47f483993d222c441c4cff934e0022674c9ad0936246a5fac50517e929f62458d7b1afa27846b38a7c98a301f40ef4c2b85e2202c4f44bf58e96145a594c8171192225a525cc910416324a510c9ef08fe330250eca21143a32446498c89149631f2451c8ab1016228a585c9c70e2d29ae30581410c122ca40bf4a69893e2c2a4dbc9b714d516662cc8a6a8aff1664534456f8ade15fa2b0c561189d2d3628e8c5094d72fd4535458197ea3702290c581169a14846914c118b02347a5e6c5811a391a3639a89e906fa1a44346875c975b09bc6744261802a09825afc02116bd2c16400853318212bae4058c2a945328a44f64ac193d212245604ab3842e2f324b7c0af17591e763ce8ab2894725bc4f742678946099a558c6a10a662ac20b2c16516092ade46f8aea95032a044f6451585122ada275c00d0a290ba602482e885e70e7417944e18fe223a43fb88d487b713ac270412d87b604b21c6c38d05da090c46b4813902627a267ec69b0a5615242e345478d42151c2958ab095cf2024573454380fe150a128c24d04a125e6471897899f70bb41a04cdf8d36337a67cc98712d905860b089f899ef1a8c2e64cf593de220c2324c2b938630aa679c88313a533c64f685b919df102c1fd45979b16165a676c5050cdd33a667489ea883b1074257426195a60982675c503161133a657686090f35339e301822c99cb12dc26e4ce38d0219d2670c393072a135a66fc5331929285601e89e4816302c44f240f593ce03d450a80f699bb26dc53442e9815e059c5d342e585ca0ba44fc4cdb8aea2fe43cb8b81185d) (ReplayFast.packedGroup 6 0x9544e94bfb84361c52041c99710b101be041806e8acb2fec2b242a793561cf460342a5854a0a9a715c9a51c553a7e39e86970e250b7616e882e8adf16fc5768e9f09b914a6294856e8ea311f42d08a4881571d4424180aa9d472ffc5424b6d88fe2db2750c79713293a7e3be8e9d8eda14226a6c9ab0ab21d2c603c61b1551283660385e282ff0604506817e9a07340c6304d3d9a7a353274dc6dd14153a6637a8c9882af055c19f482b84ca20aa743c7971d0e310a51ac9eb077a28d41db4e97914a23044504e9598f2136a558c55315613a1e60e8e869d2700142ed4b239646060c0a0883081df03bc4f34e379c6e279a077c093044e03ba6a3c27704e209d45f549cd8e7e2732673c5811b951a6634c8ce691af34d469b8d4711ad3a463c08be4982712442f64a5f9a9a297c609434d944e025c1a64df99bf21e5464c4e8f88ba111c0ef4e8d81621c4a745c03109ad3a266bb8d7906a20d5c4fc4df1807a37c2743c79716fa28446204cad995a36226d9c13f1b652fb624d84d70b4e2fb20abc09700be055a625cc4b18c13a165bb863284c30a141304e7185f239c2233c48308cd3a0e3358c429b4f0be46d34e118836384273bc5331ced09862d3826109ad34ee69d8d4c8a4f15242934e819156259c2ae4e7f925624a44f387430a0a159c1948e7d8a6e2bb254fca9f055d0b2616282c913890b7616e8d0c9cf706ec0de84d69cf30ddc3f34e778d362f1273ac69b0a5d39ce6bb8d791c460d5c1a88c789ce3023c19a4e6f8c2624bc30486ef0c5d0bc66968a2b0e4a34546b38d1905e234a46bb8d790fea21f469a8d919a5a28ac3928d151ace34641788d2916f636443fa4e6d94962e2c5194a67838a074c2344a339ace2f9c6118d3f149a353c66e8d5f14de35bc53341e183c228cc0f14e6b8f2e31ca134c78904d139a60a1882e9ccf1d0c6764e658f2e26c2731cdf919321e5c1aa8c0a91ab35dc6bc8b7b10fa2352730c7890fad397e69d8d4d1ab5397636b8976887b0a5c21e4e5b95da248272cce19000a18ca72bcc411886302c2748e1a93bb307428f851d18c612146818c6118ee31646568d89179a34b44ee8a1d1b0a289451787251ace146c3fa8b7b1c4234a46058d190eaa364a654cd6719122dd46568d89179a321464c8a2d1a5a32a469f856f1a9e346451b8d290fe937e66398df894cf317c5334e558ade31cc6548df998fa32ec6428df89ca726044bb4e51995215ba4e8c79718e63212037c06f13a1393e12f83349c9b00ec16c82b29c97097c4e94e49892211d4234482b812e167a10cc219105533964f5847f027e106c67083b4887b10f46724e4793d6106c7024e458f120cd25ccc73d1731390e6e989311ba9390627e867299cf18646734e3f811203d228ac049015e145271ec1a109b209e62808278822704340894e3b8c2624d448e46f78dee135a71cc00112cd38de04980ee843b08741b4882a8f4b13d43d24c3b93d611fc61d4e3589b215562aa8ab09c671d0c4ea8aab0e2d381670289ea9c6311d42354b658de22d9253dca7914f524263b689089c5f03bc4f34e2d8b6203ca715c74500111dde09b84ee8ebf1ddc3af4e298c2a08b21dcc3b913d51fc63bd87f10fad385e5508e169c4f30bc71342a7854e26e2713cbfd1c3d3896281827895471d9c5514e2396f6136c710cd7706a635e25b7cb7112fa12dc5b786de9c3f1e5c5e18b7c91a7234c0044e1784e209d470b4c239aee35e45bd8c2306f9379e13782731c2d05160a28de6954f1d9c3c089528d171a2c5534e1d89f2137270dc68b0d2613721cdc13107353866648820b1925385e57689250eb61dec30984dc9c2b324464c429d826213ba14ac295053a19ca518c13f14610d7e25d835f09b92e7e2498b9e9c1700bc7054e139aee0d446bc485590aa19026f0c5530da5336e25a892098f71e244e949b39266137246bc7f109b91fbe37886ef16a21fbc26e46f78b4e235a0b0c9b30ded057615782b302ba0582632c7870fad11de238847713f1315e3bf865a946312344c083b485e30bc46f08a3094c737845314b7d98ae2df466d451b85e2378428d47f585e237843fa457d96fa315c2be4a679bc2299a53dc2f114f514a65be8c570a5128de1788a368e4b0bc4392416f96fa05ba4e4cb7d18ae2722440cb7d18ae22025fecb7d17f92fee5be8c5717f52fe65be8c5717f115d65be85748a272df4289479798ae1e5a3aacc5716fa1d524facc5713e9002e62b800b18ca31ea327cde10c9d1bde6f086f69a9b0bc46a64c6398ae318a630cc5718c1353e1788d4e9c2304fc23f83be8f231e442e44e0f8a021f52706c9ef08e212442364e0b808617ea524c9ef08da29242324e098d5a281259fc6ef167d381e09984ee9c0b04fc23f83b4979737844da8bca880b1e5463e4381820e079217ec9e913d61dbc1c084d901f20bf457d4381870210144184e039b4a2cca6fec9ef0a4606ec2d34dfb849a27126fccc9b18d226c2027c04f05a10d361a684da9bef260403e89e893bf277c2b74df5919a34ca6f9c03d1be533de4f7898319ed37ce0998df1883605ea671c13719c537be4f388cd180137b60ad810b09b50286050805d02ad37ae2a98dc4895f0ca42574de98ede367a6f3c12b09dd379620d82ac99f327bc4058cf89bc7297c6924de19c2226b470949dd98ae)))) (q (q (ReplayFast.packedGroup 6 0xfb44418c6d1b7226e460284df0a2a2e9c283868b1466380432381d094cf279c5e389dd082a252c1fd88b502da169c26b89d30f120a944c083e893bb105453683fb116a05b42d3839909ad25d6058858b18d6279a3fac41514da0fec45a816d1d6d1b3e34b8b3f0d9d1ef62fe822c8f77149c70d46e5930230a234cc785162116560de8cc103b607540bd42a58a4626b430d8d38832b148c08d89ad0e7a145c30d82970a062bcc6688b6e80eb0a940ca839100ea264461445738446301228dc5730b2913b630d8eac832f14542d34195859627b415284ed032e0654617419793da105403a82a507da279401e8a6d1cee1eac6908991187a1ea43d38da50abe37141888c1d172a12144bc85330976358462588ff074a282c1658d151bbe38042768d870592065c6928d5510460e2c6dc8dc70722252c37a8ab10dba279c5d58ca51bce2ec446b89dc832f29b44a58196875b385c6a34197832e3ab41d6869889db01d434b8e0113da0a9441189910f56377c1658c1d0abe1cf430d89e5172a30f4690848516ca25e40cb8ca509da36bc5588dc489db31f460e851f0a3a002c37a8a1f1a2a193c3d58c3d1aaa361c20a89c5007a0e2c6dc8a6d1b8e0fb46268c77191232746568bcd074a32ec7288b4d1a4a36421d2cc730f2e14341d28d60854b01d4152899107d1121e308891c85c31a5c39e871c854b0a9416589ed0f5610541fd816d116a06e44ec42a5859627b43d58ddd0e7a01d434b8415161e0fec0b688b512963adc2d385230abe186c28b89ad090e2aa4373827d09b21afc17f871c832f1e9c6c48dc480eb2d2c1c8819700e909fe2768bea83a3270c20a89e5007a1434690855d0b1e259c58885b4832f2604614407593da2d2c16582e1032a27b45a583ed082a0b845748b8105963ae45f48b4d1a4a0e2c6dc8391183a147c28e8c6918ea377c4a5818f0c3626e401a8883090a25e46258c71194a361c03a4195893e06e41f683a3082a065c0c78195137200d444185a7012219b40f781d114ce1b9203acd1518fa32245ba8cad179a307428f851d001628745128c85082a26e401a8e011046371c28d8d5509062b7c03a89ad19d21d6c3c487bb126234dc6548a4b1c32178c6da82a504fd146e6968a2b0e4a0bc47288e6d19310b8616589ed1d722d2c5f48b4d1a4a0e2c6dc83911bbe252c28d81b91b5235543ca8c1d0a3e30bc61b8e011046371c30d84851a8e23fc6268ca51b0e0b8228dc2cb13da3ae45a58be9169a0fb41c5839118d2377c4a58d871a2a307428f851d18ea31f46448c2f186e121447f8c4d16ea31c46428df918c22f340058a1d144a34946968a2b1ace38046dc88231b8e146c696861b0e7a38044118dc7082a34546528e511a3225d46948a370fea34dc3de87bb0ce22484674892f15be2f9c01a81a91371146e6aa82f1194a3942170cd15183a147c28e8c6918ea31c464589db195a2f340058a1d144a359c28d8d351a6e0bc41708e849bd7279c6f58a12969b10544a584330f922d3401a888309c61cf428b86391b89369e24f8da697d33ae44a5861b1d59146e60e851f0a3a31a463a8c711916276c6568bcd1a5a002c50e8a25145e1c943fa851b1a522dec7108d191816398a332c2ef0cc92d2e5a588dd130230a25a5c2cb13da1eac6ee841507f605b445a8b0f1d72252c2d38523023626b45f4873d0a2e186c14b827d1a722dbc3c48af313a62d2a75cc9ed0f560b2c20a8a6d07f605b445a8b0f0f521e9c2d38eb70732270c32384d712ae279c5e389e49347270c4c089a29d6f126c6fe85a89d6b0a5426e4bc18dd22a342204689997639422edcbc10bb62efa343c6870d1227ea1e1c3c70786118a759c51311fd3ac669f8c629d0b395c731ce510f2e3aa26fccdf91cc632643cb80051d093abe241807d03c53a5623a8bfe9c63123c718435186b20d4474a4eab812a0d2c52a4a7f86960cea53eca7f14f939de2af8e768d4b163c4b38b110d490fa646e8c28859727b41f483df1d5638120c6c2cb0669062e4628d32826b023c07b40a193ce05f4602819d0316063424880e30b62028409a4ead93561e1c69c4061808e0182755c9ed07be0fc41f789c715ce2794690803d0aba14342c8858f12ce334457986190c7208b2754cc6918e226546fc4e83842e076c6044e7795ce259a216cba70a0e10b26d0cd711afd06b662081ad18851596634888114ee10142b24a879156367c41dca871075021e0438e2e9b13259c66f42e3844a001e0d2800685bb343417182dc9b0b36841018bda9ae73a0c6204d619882386c6214d5f82220322511c9e906c235ca275c013002a13aa290ca230a41353e6c28520944b288c512464f9b0a28922bdc64f0af515ce3278572946f353c51b4caf9a9e3582631cd4f1abd15862b08c628a3b14746314c61995e3622626cc4d18c135964648d648ea31d444f74e499c9227ba233c46713dd2a9e46f8aa69547200c55146fd8dfa27ba6d4cda913dd1ca639489ee905320a44f54b278b162c9a5d6c27317592d7e00f8b5e9bdb203473b469991c21a62107c0b1041d36c66d889ea978f02b45e34afd8d4e238430c8afc87af028c6f643d587aa0f5c2d84ea786521752752c6a90aae1cf432044f589f2159a0efc1bd00e2077a272c4f509c93a4e03888ae980f2f045df8e9316ad119623f846484ab) (q (ReplayFast.packedGroup 6 0x5a46ce4de7837606f45014a138e320c045094daf8e4e369438a441191561efc44f421d882208726c8c1b908fe04a46b6c49f1ad9362645587bf1cf135964f5813d0f9e042c1dd4ce982e206ec0a5877693471aac47389a280d707cc674406393ca31b426b806b00c6300c2d885689a8f279c1b98e3699e305c426b4ce9827a1f3a66dc38b08051e76475879c99b325b456885cc997727bc46e8a00988f3264630420b8dfe33641054c1383b6073c2f64aa188ea304a490cb111d3d20c64928aa1124106560ca89ec86ff0dfc4184bbf997a136a51fcd6b1a3632ea0cac415032a279451f803d031e26e2536c9ef138633e24edc9e5172a36ba4e4cb95177e2df24a6cd3f146d167653b86f50ac90fb62b289c907d9128e3f58d1487db1bd453b430791fe248a0cac94d032a128c353830710120ab21ccc38b167106564f68399129a1cf4251880d10122c4428b880b13de203c1568503032a2c441c883ed17e205044a889e4832b391c0ca8af307e216745f8821b0282311a0cac9ef032a391a4a8c217181110de1c58cf0885b1b7c373832d086d0e662518cdb19d210b44f686a71a2e1ab4407873d12a210a453683ef11b603e426f8503073219bc30e89db09ae2f1c4f2442d885a10a44f64d178c7603e2216ccdb19d2271c39e8951094620244068b111d1a236c4f689c7101e0fc41f78a8f0732279407c8bc709ce185421684d699ff1ff41aa8d728fdf1fb43f748db8e7a279c2c5850511b637ac25742f18e7a086c1788a970e3533a667484a319b6203c24d852314da27b2674c80b0945336e251880b13dd2eee25287d4946321dc41949a98aae2162491cc6918fa313459e8df88e9b16fc34885d08013231c4d4874d001112de10b8bba894727b45e089ef0d56128c4f5840d138628c221bc923096e10dc26e4a3193de1aac25189eb134228044b6839114612d665ac8a12997734a472f4ca99c4639cc01b817898d718cc0018e188af7279c5d48e868ad715ec2b54c49811203da61cc49f0b4e11ba5f4c5d718512f0603a89eb071610347024b6f8d5a1a8c23146938d2619c223cc5d508f12d964f387430f3e279c2c588cd197e14147534aa38e7a1a5c5514b538aa615c2468c78711a22f925a6c6f513bd1e4e282832887d71d0c31c8b110342345a1a8cb0d07f50a863c48845067d03c61a9835080eb01d44f680f113ca0a841f58d33119a279c5e382e911050f862c5879285430b2c4f6807513ca03c410b81691a6623344f38bc71bba0f841504b4b927224a448344af93ce1d0c46684ae968f0c2c2374b3b982234b255dc03713712a9e1ae8d0c915f0704457447989fa1f6a110c22108f12a8e30786ef17812a7e2d38c6e8def220c37b47bb8c52196a25dc86116750f762ea8b4709fa2ae2078c9ed01e2186c4f2821700ea252c39e84bb07220e841d183eb07da0f7455b8d331a8e23344f38c6d178e220c26f80310bf63344286817d0a0e299c338858f0f7512ee03a8d33119a27944f6894b01e2279c5e382cb0caa085c20a84bb07e60a82546c73d0c7613fc28b4a6796222d4a4b7c96f14672f1c26b44bb8e7a0fec587816d02d612ea3fac9c1119e33fa23dc47b1d29142e54686e881e327b403a82cb1156279469988cd13ce2f1c10b87f513da01d416589e51a6623344f38427084229b4078858f0b2202c424d873d14da26040af86ad1bfa05b4018861b156e2bcc58884d90eb208b45d383e10a1903c632a88cd13ce02c43b780f10b1e164424d861b156e2bcc5888cd109b21054519822d1bfa05b42854a33842e3304718847b17fe00f406947f58aba270c3fa49dd8062275a4edc16b05391fd620a87f507e60a823e5caf3187213621d2c39107162eb41d241959622065232ac98107d1165630d82970cee1a1c26e44bb8b4e2c5c3e582a4873705ac1cd42a18b720a8455d443189060bbc32a43a599b613721b4c49f18910c4615e8d6482af0af4160815682bf12344c08cc0814329dc68d407593da02841f989e502be00f403a841505962af41f983eb0b720c444e18b41178e279a188c03d082a1652156cb11055a1362178c21b05c10b264628d1f0f82239c55184d8817b07042e940a193da279401e8075082a2cb44e28d2106ba0da43f38377118a23344f389dd07420e8c1f68c6d059210c428a88830b4e023c05080bd01e90b2603a89ed13ba29b45538823071636e46e383ed183a279469087e7119a2eac289897913ce2ec446284150592349461e8d5502be26446c3803d1bbe3454165851f0a3a002c6178e770abe23fc54f8c4d138631dc7008a1d1466137c26c8da50a660c4425d83a51ac2322c4ed8a25194a32b45e682f11ca23a6460e8755172928ce4f38bc7110527764f689e500ea34843f388cd0596299a156c5030e7a145a09ac9e7015a04d20e8cc0509b507263b380c482bf279416589ed082a087401e807503a20fac14483f3157a26e42dc816300e206f42d38bc713ce162c4668b4117ba270c65182ad08c6392408e815f039227e20e8cc1d172a12144bc851f0a3a002c6348c75143a279410b803d00ea27b46ef84151a2a0b2c61e8d211aaa361c3f381d113ca27b420a82c883a3349446288cd13ce2eac6d78bb1178e2df46268ea918e6322c4ed8a2518c22f346968a2b0e4a27746e38823154e299c1d083a30716) (ReplayFast.packedGroup 6 0x29c44f2858b164e1a8c4ab8a050e862c741118d630ada17c40ab88cf0e7627a412683630622103c1b189e7138e29c4227845b13ca162c59386a312ae28143a18b1d0446358c2b685f102ae230c395873b031609346248af506c6108c1ef845b13ce271c4f2858b164e1a8c3a18b1d13d21ce422384a709520c840528b210ae604ec018817f09ae06940398c7e8ae71a8c2c58743164e15ca590c363164e162c3518743163a2c8401b84b695eb27ac4c18b4b1cb9103e5b4840d13d623744f58af5081d31fe06b84569893116c4f389c713ca162c59386a30e862c742b687390bae237427189eb064202944ac84d68623105401e8cc31ba20ac4602831082af225c4ff889d0f560d8c20a803d19860ac460a8c0502ad2b5636d840e94472b545114bf394063a325d9c153024e2eca5f7c43305062f4a5b4c63d07fd1e764f5840d0aef15dc4f544099306239c4bb42c98112023c5f7418b938e062c3d5840913d22794351845b088e113c01e8b6909ce02943ce8bf306c61cf41644bf393d2202c4e38e770ab92da64f287ab13d2202c5a089e7178e16e255bcb6913cd28d64f380fb18910b2616489e510162d044f380fb151e0274059822306ee01a4064409d93ca03ec40580b10b1e259c5b088e70ece02743c1479d93d604cc13d440983161eac4f2845b088e11744e38361081201e41a48324881302942dc80730636202c5a084eb13cd062e4f28409031630f2204ca711c8e271c4f4880b13ca348473b855c8317271c3cf8c7f1682279c4f2873908b6111c227845d14e2062c12d823d08121e740b6879f1682279c4f280af1c16286c55b8a3488132fcc2758c1b09ae286c0528d891da1062e4e3879f18fe2d044f389e50d461ce422d8447089e11742758b0d0812286c690818b17ae3a0473c80b109ce18e419d84d700622e9c17880dd15092fce22d84471d760d8418d832317e5306e22e84eb06922fba51ac9eb146a10341da81050bc5102639c845d13ca13ac58686a3094e12a44e38349068e029463684d70062382c2f18c1b0b1e281476e821b08123a8a60dc9e50d462c4460d4c7f93ca1a8c39c845b088e117425384a9138e202c40e881f13d2286c3a08b1106920d1c4f380a509d631b458684d70062382c2f18c1b8e7a2a4438d821b150a30142048bfe89d7023c2754bf380e62fbe05284d68e8323345f788328403260c3a041fd96be07f410089f88e83205c60d440f994e103c1ff45df8e82177a39cc73913d22fcc03e89e497e71ce44f4845b088e2fcc11f89e897e70c6c1b089e490672c444ab47458162279410b8c0317e6136a39cced7048219544f5409f93ca085c60181e1194631fc04f452f8e721d142e842138d46281476e8c15099a084c588852f0a660254419835910960ce276ec6a3140a30d410d8c0484271cf438941e58426079276dc42b17a53b6630b8a669daf111c32a84c49dab085c417808502721f3a262c9eb027e1312769c2451b69228e3cf88a29d83301410d8a04945328a44f74a4990163b044f747fb938e270c52447f98436241228cc7fb0ff2146260fc9e506c23032034c09d00d20cea18ec9e9183e0c72645cc7119162dd2768c01f003202242f1833a89db2524276409b8146026c18e4e9984960c923aac48511c630dc6258c730eaa3a642024ecf983a2df45ca4ecd84c61282765cdd71797166c5e545cd93de270c40585cc9d931a842e34ec788120ff25a6c881169938fe4f380fb1c7d3b160388c3e9d53279c5d58bb117f904561c78114979726d45e58161138e146a57fc9e9101a2bfa578c78115e135464f7899f1aa13a1e615834514352ef619d83770fa9256610b8bbc886f10dc4f6495592aa25643ad4cf193ca01f410b890493bf157445085658f4e259a294cb9513ca279c5d58bb10ac90e0609c83810309101624288e3186e312c47f87971d5231a44408529080a277a65dc6ad163128061418a008c17182c4f547fb96a21fec28c4a29893a17b2500ca291d0e32ec1c88a00997732ec2198cf09d8701ac0424c3f827e30fa760c80f1016385a75fc1370f9d3af645587bf13e528a665d838b02d228a2037c06f09ad3aee400818a97e3175c5f8406f9cf631b40374e9591da08b22fdc0af0bf52a2603b8a88953327ac3b68a98997727ac74a8e8719753ae60dc8c7c8cab202c32a4ead8e4a29320a3c82f028d3a562198e9514e22f4a753c40705ae271274ac4331b390876253821c9b0b0b4c16c8d849d1b334c26b4e878506271c2198d9c9b0b08246c244b390022324208437989320de42594e85972219ea0e4c8df0391087e10d821e9cfb39ec232460b9322182a739ce7b0eed179e4f786a31386179a305c9eb127a182a736c9ef0d4622de4c38cd88253159c1948df8810b20bc04284da822b135c45b8128821f043c08a84da843f291410f4e35820a07720fdc1fb17b5354e4668dc50165337e2c78cde99e305a46a9483b9b8a14fa2e0c8c90b1627fa2d5c5c10b7e20ea15dc5ab1c6905ce0b98cf0841b1c9c10f4209841a082426d4147828e07ba0b2c1bb02c9021e4f382bb010e167a731c7370e350e0e080838284d7377c2cd42539316367a128c25104a609aa724c5590b7e1df44d588589c631ab438e408580ee021224bc49713f1385e0dc849f0bd9196669386589bf324a44958e7c9b3b))) (q (q (ReplayFast.packedGroup 6 0x3142036c41501ea2794058821306c601b44f4809d0e72117407a89e50b16279c188806d13d213ac58680f108b6113c12e8213110e062c12686a3088e129c2548a71138e03fc2d8826901ae1cf40d38a9102fe04ec207409d80fa2d82036c0f50426222c442888706c6162c4f389e50b1e02c42c880f1014e062c12686a30e72116c223845d14e2271c4c38251007a0fac07a89e5042622ac01e888b110a221c1b1858b13ce163c058859101e2029c0c5824d0d46116c223844f14e2271c036816d0512054425685fb013a03ec09785b101c20374204826904ce21f41e0409d93ca00f45ea406d84260d8c07a858b13ce27942c880f106221ce422d8447089e117453882c909c228240368b0d09ae04c427384ef013a0e22270c0f50e72162c4f389e5014a2f1c26b43eb906e01fc29d8c6f16c20b2458680fb025e0a2420484ad0bf6138407080dd04ce196a1e0c4e10cb50e261e083ba8593162c4f389e501621ce422d845d18de2d8426b80fb0149084e07a858b13ce163c05880f10622062c126873908b61174109880b130e09446c1878b00fe31bc164873908b603d4058845d0b16279c109880b031609341288d8300fe31bc58689870f1603c42238a7107120fac73b87c487d70d640a984db0512382a1c4c0f513ca00c4188845b0162162c4f382131016062c12682511b0603c4223844f14e2281c0938269042e16ca164c4d709ce02946e28e791b1909a62c589e70b1e16443e288e70f061a92128c80b01ea162c4f389e50b1e02c42c880f10622062c12686a30e72116c227845d14e2271c275825d062a0c3c1848b6101f616c4052838909ae239c018873d0f06032c5888cb4842703d42c589e713ca163c07883110e72116c22e89e909d6084c39c845d01ea27942c589e7062227a42758b0d01e2116c227825d01621a8c4e380310e7a2a4410b815684270b2426b8c1b09ce283c2c68dc51cf1055e4f28c0507d503d635189c702ae0d8c4e388cf01ea279c35189c7140a086c4f2803d13ae30d40ec8c0882af157440e881f16221cf438940f5919a1a8c4e38a051ac61d0c2b689e5043617c44ef8985163a2d044ff83630f5600f476e8c15099a03d429680791abe37ba07ac6a30ada358c2f88ab113d103c618880a703160934351873908b6113c25384a9138e15cc4f4880b130e2794310855d06c622ac20a803d1292281407886a3138e1884502857313ca27a4405803d082a1ce422e8a7102d230540c781890e5a279c07a867118da381c4f540f184261a8c502821b049a279401e841513d2261c40589d700fe20dc46786a3140a09344f2803d13d2202c76e8c1501e2281c093826902ae0942109c9e70e8623342828b4118a62c743d58edd182a0ac4109868b05d63982467c63d1d3d1cb646689ca81eb117439c857313d2202c4e386210aba10544f2803d02d2145433889eb05920d8c3518a71178e135c0528e070266303407d872d0f32088c07a874706ee038c0c889ca8ce319544f446218ae627a44c3880b0b22163c5f445738316092c207c9c714e2062c053840f13ce09344f5855f0a5a15062c8858f07bd14b64f2803d0316091420a873908ba13ac58686a3138e281476e821b0ff201e40d2440f93ca252412686a30b162c9c6b1874312ae15b44668505140a2c7411183670be20f7c4ff88970a8e1eac20a824b007a302466182b113d630540a087f1130623740c78e1b0f3625dc486867087d716c454243df8bae13642f8852c86af049c503432180f22d82188c8c5102e1a8c4e38311102e271c4f2803d082a1a8c68f818b049a1ce410089eb048e092c4f489871832138c2c78b0d02ad0c464f3895718a614141f5412f93d61f1412385b0814f029c0c586a3138e04bc4f4824b040227aa0d2c5b10e72029426d8c6d1ad1055e3518a05043630d44c38df31dba31b42d885410c422d6a097c0a7102e27943518739138e261c4cf820112ee27ac47688eb12ce281461a821b025e279c0ab84e3161a37cc5f941578d46205c4c3899f12ee23ac476896716223a7a097cb051065029e4e38a710952129c227845b031627940d2831102ae261c405824d014e04bc52a83210b22163c5f44321930e202c3518283140a30d474f803d082a086c31e8cc3182a3014190415790161a8c4f3858b164e1d0c4ab856d0506281458e822302ae0ddc4c3880b049a105401e8cc3182a30141ab8987101602545058be886af295419a8321857a12b43c580f186ae03c2188c1a508b6113c0c5830914aa0254505830f101627943518739138e04bc2f989e70122162c5938d63161a3af420a803d14aa022c7608852834b279439c845b089e11744f481a506e613ac7688af4834b27a44f2818b049a1a8c22d8447089e29c44e389e70b162c9c6b1874312ae15b45028b1d044617c40ab8377034a1eac5db8ad5014a280c2718b110bae254c3c48a611b4e15ca0d2c18b13d2293c4f389c70d46358c2b685f1034a27cc227845b031629c44f2858b164e255c5028743163a088c0ab88c3119e1cac39d89e9049a1ce418887bf09c6103c1ef8c491642062c12686a30e72116c4e3898312ee1b5c5a5832107620294745817a964327ac19080a512b2135a57ac0a517e52b564f4834900d20c7a2b9c0950c85103e5b4840d13d6237456a41a5889e116c0c589e7138e) (ReplayFast.packedGroup 6 0x232439f858b0b91268e60689f716010f561ea8bfe931b185439e8b3f0a1526160b4895092cb26b430d8aa88c83325c062443b8c8215444d5861b08760a5c26e8aed0efa249a12ec49b05de09721d9c5d50cb50dfe1d9837e80ab015418f49618f561e7c4aec415007a05424adc9c30b2208cc1188c24829f18740a786de92a716e418848cf832a10023dcc9ad093634e23b4c7690f7122e639e878e914727b421583970801179628289490bc9221e46688a2864327942d8832109b522164e18b411ac617c243fc28915ad219e2f889ee892f085c5c644918922125a41cc1bf0382280a232c46513dd0abe41c824d055d214601a8c04900f09d41398bb10bb6279a3fac391071627ac4c0880b18511f1663689e48f83014442845618ac2310428e851f183a290462143a5872e0e92202cb4d08090afe1198ed8810f0afc04347839b2227ba2d5c5ab13d11d565fc87548ee708cc5f8412f97f204ba3abce7d13dd11e613784788e9335b44f746e590161b923a2ceb713dd01ee03d89e88e73270c5eb472d9db627b20fac6b303e91c1646f8af0818b237c062470385063a9a358ce1713dd1a9655089ee8ce30e7c67446658c72345a1b2cd9d13d908861b282208c4b1d243fa40bd817a27ba310c66513dd18165a589ea8c03251c71545fd9bd227a22adc9ef0e0a118a17ac55b13dd0b7e17a82de84a3207c12845f997de27b2285c50b0dcd082e381820a836f06dc74945e9851e334a2aac8070aa9176600e801918151746011801f1815173601e8abc8b6b39a40f745b3950e27a22c3ce4517c90fae1dd83eb030115ce4f5813f083618122b8c9ed0eae28f420145458bfa187a2a1c9eb11ba260c57b452d9282240218dc31b13d113861268bd889971ab44d6896108c513160b98772898725042e844c1931626344fd44bd974a137225ac6170ce912ae66c89ee88bb1eac6be8ae488b71eac6ee4457960e36ba227c23b1ae9111e20a803d06c2214c1418c05187a08fc586440f93d612244f58243098910264f384ff0b0e22e21f7c6a3130625c21f5c05717350eae4f4824b15810c6e11f831a87530504685413b875604ec1d48a1b06462f8a1e0c6151c52192c33b4389882a32021c0c58b119a02ca131c71715561c4a03dc07b06920c7a11cc26304710d5e0588bce820715c408185ce86a726042e6433993da05c41d183f8862327b4205838b15c90b9e67984d685bf01cc45742dd896a12f43eb42c9938e100a13dc48d090625c2134c0170022169c24f833484cf0ddc44d425998961e8468140c58eca0312128c6b11789084e3c48787067108164f7869d134217620fac6351d29069646e89ea8317252469c4163847609620abc9eb09b6091c2f4412f8eaa3942070c3551815037e0a080dd93d6090413d40d3918a189205fcae309ad02966e28b4081471a8c618409f86c6157204cc9eb0496347202ac0550bc501b64f283610066275a028ca7100a227ac2068e0500da092c4f4406d80da01444f5844708ba027c03680511b6229c44f5840d1c0a055439c844708ba27946b2807709b601c45868739003202940518a7100a227ac2068e05049a271c14489e5005e04fc2068217096e061402f80530c620262051c4d700e2279204fcc3f13c9026640585fb095a279c5ec895d12ad018e0f981f505ba0b7c17384da80a3026439c89e500a201b4223845d014a01dc622405180a227945e385b880a301445e38b0c80a3279404c873918da027c4f2803d082a11740368447042e0e0404c8a7109be17ec1ff809900da028c67889e91016271c4f2803d082a018c10b845d088e02fc26d815106c615742c7898108b6113c0288bd9049a1d9c16586471622259c30085b480a3202c2ae858f0b16279410b80d301be038406e89a300a1027e5e384d680c701b44f2821701321ce422d844708ba006400e80a500c631b40b682891c150266051841500da111c22e89e7025e0fbc04c801d0076279432a89e919020d8403e809e8133271c25484a708ba111c03680a3082a279c09783f107de055c2c589e5007a02640a8836113d2202c2ae409993ca00f410b838109b6026403b81e119462a94104820506ba26e40b189f882af279c09783ef07e2028c20a806d088e11741b1815702a20ac44f2809f042e01dc1c084da82af00f44f2412f938e04bc20a8a71138e1eac35580d6825f1aac4668b410f82207441940f5882a006400d8dce81af2da44ab40a38f3e01b4223845d138e035c4f2821701ea01b44e380d713ca116c223844f08ba01f4051858b13ce04bc03689e500fa085c058858b13ce11742238c03141904be22b8e79025e01f422b85f8825f281c76887450caa049c50d40a388ba111c03689c701ae279410b807d18063abc22d8899155a341c05181a51682279a07ac9e910ce26044558bd70ede01fc6cf89f30fce0dd42c8858f03c23a3c61f84c313ce239c2a181410f36151426084cb0956268c43f80a306a61d1206bc9c7103a207c4b480d71066279a06bc0d7049a202c4f4806d08b6111c22e89e5042e01f47578e871806026c0d240d7902e202c4f4895b12ca01b439c845b088e113c22e80d713ce279410b807d013a2f1c6228c031b322c3426b8c6d082e24f40188157141a0d5c74340f1978e2fca06bc969103e20744e38832814f2aec26d409d842e)) (q (ReplayFast.packedGroup 6 0x10541fd40658b161cf43568a8f1ac627940928065015e31b43ba8001192e0aec2e08d8f181a27a2092c7190436358c28285d1188204943cf8dc51bda105460f89e8824b049406982c3106504964668505197e1f542588e5704ba02cc4f440eb850e0a2473d40e993da0a341478e7a81cb27b42148034816b003c00b8e7a809700944f6842b006a27b414489ed050e39ea016c02d004a27b473d894b050e00d64f6841507fd00b64a5802513da00b414489ec805b10541ff4025804a04944f6816d13ca00c420a8166805703e403a402993d61dac4968902804b04940128ba90a26340c4f28031039630744bc8c69037231c465289ed18fa39440b68c85005a248c64c80051716176c2ba8b94804b072c092845108be1ab4014802b004a03a40728ca51ca2121401a8125005200944f684150056059a01ac02d037222f40a1402d9a0631a40dc8c7118fa081c64281c31c2900a622f8451024a072c01489ed02da00d4374802d01da03ac466804b0f3e161a014c1250022003401a8029005a2c344f64029824a072c0148035016a114422f8c1d1292141446689ed0dd2105407680eb00920acc61787f1090a340c47f8c510f2e17445ae8e5705d631940a14029824a00a437489ec839f068c33d41cb93da30745d585131a0631444f2812502da072c61788ff0f2e17645bb80b7039e25420e5c9e513ce1454092ce7b074227b205bcc69037231c46528c7d190a394472c8c98816b049473d848513da05b405b87ab08a2117c22a8d0318a2329472889e5006206e40e5803113da05b43d580af175202d420a8c1d12f20ff40b3817d18de248a0e5cba70a0e072c0b68031082a059a0e5c1cb042e081c4f3812702a62ecc5da88ba840f31f460e89791a0631a44918c7111fe3214617827f193102d660e80b51391072e0b687ab183a25e449188ff185e01245d141678396073c0bd40b7816e0e5c4f640b7824a02dc5d485131a0639ec6288c1d040e3294728833f08be11444f38ba90a26340c4f281b902ce00c435688bd053e0dac20a89ec86d731f41b88c69137231c45638c8506aa326219fcc2f11fe15ec5ca427f99220d540e28ac8816f0dac6288207016e2eac0928e7b08a2117c1c889ed071627ac144894909da0eb413f829f824e054c19f427f8a26307472b879711fe30bc17489e4816f049473d80b704fe049400689ed17e6279213fc1251cf6003439e861b08a2117c1c886ad11a22524282827f024a39ec14489ec84ff162c46689ed197e2f941c58b0d0f1231544f58a69066a025c0a9809501ca173c5778e0b053e0dec13f84da86e3073c0e58a3a86d7340c2424211986e312a103c125040e144c5d58ba91cf603a407686e913d9081e0928377049a1ab46818c51037a39ec65284df1ca21cf44f282170062081c4f281251cf606e40de89ed161a0c1a103c9e713da2c3430d820717ca25242828781034208dc31c85e5126a19ec0d181828343279c0d08b5309b1081e0dc89ed071627ac10b8455072230741b8836b1bce081c0e7817b1942105c481420793da31f460e89791a0631a44918c7111fe32146178c9908663244649821107fa081c4364ca19752279c497892d0bb63282183c217183a25e428a8c09185e073c18343e387c605ea650cb9516f9320607c8d3298ff32946564c6f831e3402481c90313d531460dc8ca51ca9307e4f2803d06c2307c2664c49850e274a59bc391072e247a4d1c289191d25c64c188dd12e10546066815113450b0e40c8b3700fe0b0c464821b13ca040c2b445e18bc227aa618c7430f1d2dfe4f488010f151dd607280e917d91d863ba876116fd29866448c9c8d2b29844f4468f9882310c347869513f51cde3188e848e3f1cdc38f4c25910610c260dc9e905de120c18e4c0d847e2cb25fcc24d03292fc645688a50cbd2fbe576892697c727b4219828306c92f265768830825304a44f34b9389363282384c70913dd13d64f38aed1bf213d2571c25f15c525c64d6849f12e12ca64f3873f1bd51f7e2ad846313d2203c699419f93862ca20c0c03b033e05f206cc0d9020e060225ec9e70ab21cfc25e429985321f7a54dc4dd167e154437544bd8b9223241bd84bc83db07b47574117822e0322483c73f17251ef64f7849d0ab5183630687bc8c8313643df8640863727a403e84830635240e4838a9b12051cbe39789e6976f03040c24b9b827e37c25c6c9e90bc60c72257c505095d2d6e4a58400937b1c9c4de8ce28223044403c80c8969b0d8401e8abe8c5b1e7c3164b4b807632aa590ccef13d92c064a5857095ef0a0c5454af59a923ad2578c09501262b5e4f387430b162d6256ac415050637422b3c3290ace0a7c26e4a23944605f2560c7ab16812aee5458956833710540cd89b8955b372c5398eca95570d8c4ef4aa9806a2144266817c9543271c2c58b18894b1294629432180420c82543c0b1112d293e09b80171cf611fc65e4a41979227a251ecce109ae169c50dc2411c95283e39e8cd4941303e4740470989361c2249ac4d9028204fc53388e113d51ba60b6828917451b86373832d0dbd132e37484cb0dc11ffe4f6840b19b51a064f788dd19ed164e27c86810b59121e49a84868a5b1ffc348852c8097141c025859293ef04246bd48598aa2218442c49f393561e1c48e49cb83721f3a2e4c9e70ab2) (ReplayFast.packedGroup 6 0x2872313cc7719122dd230cc9e717562ec40b742ed85da2b8a2efc5b101a9175e63e800b143e287437a8c6918e916560ce817c8aeb1cf43b84541929610ac337443d8c7210f2287c63913a911be5698ae0887b1d0c2f2439f882a0e7a1f5c63d16710f664a48d2313fa13721e9c07d09060e160dd8c44868b092c647432d802a003473d8ec4864f027410b813909b616c42ba40df81be162c4f340df81be27b2124c10b0f9d07d60fa89e8822b27ac5ad811483eb0d141244115924e246c1e983bc81bf037c1ab89e881bf04544f28bc710160cb45e3880b0a2a19542c7859117d2220c4f5848d08162b2c19384e70c3207d406f84d6865b2684355861b0e7a1b8432a89eb08160e2c2c8858f17d225ec4bf848d0bae270c02885df12920cb44b38565064e1d7c74b828915161652196c9490d56186c39e86e113d6096c15f863902820cb421e83d307750c9e4b385410002093461d84d681e703cc1f5415792920ab208ac11511d623b44b34115901604542468c28822b04541c5865513d5045602881b9093e11bc17b82f90b161b944f589e5022a268457589490c361cf402881b9093e11bc4f289eb00d616442c7858b05f2024c35589a10162102c0ab89e500a206e424f846f05f20bdc1938ccf13d6102c4f281b900d630a430d850f003a091c1c283bd07b22552287c61b0e7a0ddc4f289c30d5616c426d803917aa0d8c4af89df0f4e139c15f863909ae143c3ac81e901c5055e5e88aad0a0e38dc07b81e916ce143c0ab862714cd2ab6337862b0c7a173421b4115955a04521dac48308fe27a43b389ea81e705541da404393ce136c2d8804301e52ab628a89e6953b06e45b54a798212319a52fc051138e39b217dc80b05f5227e3d5889e94772b942018b0f12960a5a443c58b1386221a38ec27104da1cf430d873683a3091420a81d08bf317e44f7471b8e362a5c38e4a2d93ca00f415480ca8a8727ac4c188dd0a86137455a8bac8e3f1a5c390871e85330a643ea43dd8f3e0f722a6c6970e7e1532515ca5f1a7528a60288c868e0b1e7c40e87048df3331c2f9cc2b13dd0e1e4f7847f070e06e4514432d929217cc5f089a10c360a5c1968b710df2249a4e5c61b0315272624189a5858601441cb846e926b34ec69e8de314f10c6e18d89e8875727a41b083aa924727a418d8e7a8b0b279c2c2855316b1240e4b38a0e87c727ac00a83e28fb327ac0de8e7b07c70904672402782da009c1f1476b8ed6142443b834b13d11ece2ea85dd129213f457c4545925e15123a7c8cd0e9d1ebe3d787b30fb1234e1d1829c91770a242dc88830539225610b889490e70e3c59c45e793de179c5688a6c9037348c54e8acc8f2f02c43894293852609f42d6478d9aee21cc6bc477585de2e4a321c9ed05061e322fcc3970f790d3e12384da836706cc1a745db98ba2ab22e7c47f0d6116de3a189c1134a16da2e0c4231d8d16de4a388d288d727a42358bc08b5304e44e5431b86c20c6a2c3c5f10c8915f607e8575806e0352235c24d1069117e44a85b088ab191c419444d98da03521cfcb0d07f90e7600e8ed286f730bc3d0821086d7322c656433f9002206c4f4848305850c1e4e3889c858711a453885ec853f27b45f18a710bf10a3e56d85b684ff108421389f884d3389c4d84257963631f20e2c017002227bc1ce85a88387039456d41a19756279c4f28bb10af905963c389491a89028e46e80a2816b0e7c0b240a988fe0e1c2354065945628b46f18d2c809730044f34025804a27b2016cb51009627ea012c02d1752144c6818c51183a02a4016802500ca1ab44f38743138e15b46b189570cd2199c2fc8096815330bc47f857b1729025e4f3858b119a2ca45a08bbb0341019601280eb1bb900b60168bab0a26340c60e8c5100ca2e043cb89da8113327475c8c8880cb00b45d585131a0631444f28bb10af9012e4cc897c805b12146818743016a27945d880250d5a06e46528e5113da07144f686ad005a12146818c51037222f46528e5118fa06f43a180b513ca2ec40128c1d06e6280c5f9858b00020bdc12f8089138e11340258065106602a404b855318162bbc3cb86bf11fe31a46178c71038632e2044c8bd13da2fcc12f82f714060dcc30d8c1d12f22c042b88433084610bc61788ff0f2e248c6208c4316ee06b42a6866b0112025c28b85bd12c907162c582571a06162c0dc87430d5a271c02580650396154c57786bf0389095e13485530396270c1038e3101d205a40e2825703720c1c2d342698d5a06e430d87430c861b7c4d68dfd02da0c1a12bc6bf0a4626b44be42078a0a252431c81251621072e6b185051292049441941c5994a39440dc8c7d18d231c46428c99192207144a841c3842e386401b827e824b23343c08dc50fa902260448a030bd22fcc2d3812504be26b419e842d069e104c6ed412589ae169c72740e992922fd2072c3730126097c13440a984ae35d40a98a06805b279401680a9176227b40b681690c7a012c0728bab0e7a009435688250e8903962898d0318a215f205bc48511fd012e0b48c2f183a1ab44e38d09090a162c5ca8d0311fe2eac70f8c50805b12146818c51009600b45d589e5176215f2032c6ad138e1c62016cd0318a230740258c2f11fe1e5c5bb85d9016e02d4016802500ca03a4072406593da03ac4f68065138e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab446e89ef1232244c0dc84d2838f23744f781c71226246435681b909a5071e4f6842b11ba0f0c48c891311c2243c46f877313de259c0e384430df20bbc39e89e914161b7c35486eb0a6a07e40f041c793de259c56b89c7094e0f241e583c707c2071c46288190cd21aa450285c7043601fc50a89d6838f281c39e81c70dbe1cf4250809306da09fc11281ef0d5207fc375477395e62c44281873d0cdd1b7e35486de8c5f231440c889687bb23141ee43c38786246448988dd13de1ab439e877287870f0c4bd837707920f1c46e89ef072223344f388c51ce207141a843f38dfe18ba1e1c8dd122624644f789ed050e0a243cc83cb07e60f0c17c828705121e6445d497b93da0f2c46e89ef122e2464489839112f61eac1f9828705122c7c2818af309c616e43cc813109dd25ee4f683910852243c46e83c7122e351457984e313de148c17b83508f331ab456d84d28ee706e436f44d598fa39921a8c35113d9134e39e86de86a310541a844d18f560a0c4628298899f0ddc4ff43fb8b161e621dbc3bb14a20eda1ccc0df0d561c4a12cc9bf09a6134426784d50dae028a128ce7b0af5025e40589ef08fe2922044c9e70b160962005c97b185e34c460e851f186e002c62680b6801734c460e851f012e271c12889ef011227b4141897b185e105401e800b152e193c68a8ca512aa205434b8a1d1a9e32b462c839907f60e441d0838b07461dcc31e8e8313720b0c5f989e717523acc7358c4314221e8c5ca477385c21b1c36686bf172a187c05b892d1cd6358440387a317562ea431a877287f727bc0dc89ed082a0fec45a816d13b10e6665282171a62307428f895504a227bc0dc809713da02243278d15138e27ac0ed839907162c342328e4700e2019c51647738bd21dca4bdc089012e271c5f145138a26312c6268a431d6525e618c8c37189a0dec60e8eb292cb1e8c73587a118390dae4fa836a92ab200c4088a1d11da25520b7c31902dd254e6a08c6292773504657491b9a8228da47fcd3f195d0196608806491c7304469748d3979a0192439cc9b18c120b664d8e508ac3158463a48158ac231da005c5610015147628e8c749023147463b48038a3a002a3dbcb7d13291eb65be89b08f472df46394485890a25e23c8c48511c5144e28989788ec31d8426c446f802a11ba1cfc39f13d90a3e14789ee8eab21cc4f6433f867e27ba092c25b02490ab635486a705591b964a989ec8cd3271c5554285850a28f2333c69f131910163aa8404857f096c15f454591c215122e0c5c113d9189e0b588d28c3328a46e14399873227b2054c0a913dd0d4e1a989ee8c1b086c4de43ef87de27ba305c2811435175e4c7893a8af7368c4f744af893e259223cc26d08f10f8e3c889e6858727bc24f81c105f20b0a1f0c2c313dd076e00883e283ab238430641c9801e293a076c8030391022669881db183a147c28e8c77194a1b946a78cad12f609444f786f5011223b404b89ed0c9e34544dd89c1152e07544e380ed119a2eac4f38bb11d9d03b61f084af176203b45be8b94895f00f43cf8bdd1a6627a441640ed975623345d481db183a147c28e8c77194a1b946a78cad11da025c4f6864f1a2a1e7c54b81d5138e09444f786f9036e15ec144816d174e03b430c41db9a62340c24241d583aa025c3278d150f3e02c44e38251119a076c05680af0bae12bc24245d793da23343cf8ca50af6147428f8c1d0e860f6c7488e0283b7233404b89ed0c9e34543cf89bb138202c44e382511752144c2578ba90a26238c28e88cd194a27bc3728c771a9e1bd4656808907c223b20eacbab0a26175c5d5851311c614744f6825113de279c05780ad110607546988d0283ab09444f7849f194a025c4e3864f1a2a1b9463b8d4f0dea32b404486211442276466089e903aa076c30589728baf238c28e8ca518fa175c6a78cad1236189a30cc7430a0a23445f2878914d115ee4f78883119a1b9463b8d4f0dea32b404488ed093e1f7a257cd030e860f6c7488e0287c327bc56b86dd1b46127c4f587df07220e5c30d8e7f0eb50ca61948af484b312bc4f341a18f3e22ac07c83e0812f2e5412c81a104a227bc3278d150d2e15b44e6873f0c7219a4333829f012e33c44f487a307010966652848511c614744f38bab0c322ec412c86e51a9e1a5c656897b16fa305c60e41a1972a1214471851d0c9e34546178c3704b21b946528d4f0d2e32b460b897b183a068447f856d0af633c44f487ad0c721e8c6d647ad8d2e27323d1cded0f7d03163d188150189081646e820484a31a8c12889c3182d09461288d03090909464f68c1d0a3e1474652864f1a2a1b946a78cad12f620444e180b112fe1cf410b8415007a1a8c2b68b1d0e32143c5cd850d0d9a1b2c1288455175e1edc3d6481192fe1cf45e789e91386202c55886a30ada27a44c3858b1ac622ac38c86cb102125fe60e89e717562ec45be8b9486d728741b547af8f5e1d3a4aaccad1a9d0dae1b58d4e8c9f2554652864e92ab255460e851f0a3a1b94681848492ab255428e88e309092556005895518ea2874652864e8633144c471424593d20d84122831892f731dc6398c5892ab34c4634491b9a62340a476cc7d0dea298206ac0fb00f203523b9c0e5146518d62ac89ab169117fe34b82370c6a17fc3b94771848e2712372c00b18ee) (q (ReplayFast.packedGroup 6 0x134250fc5d1180d286e01e836104962d3452c8de489d713ac5f94a11992e2842317c58f0c5d28564d686e0898b03e42624a1199fa13624fec6e109b927de750886a93eb24d46ad414d986e05324e4c9ab10ad26fe5a8850a937b0b7c5f949b38d4627ba2a4c6f10a922bba4d8c5f113060fa2100c6a313860802191c24b08fa0c8a478cb3b11e1265668c86de88cb27ac3ec8464931f39ac75046df91c61b7a484ca6f12111b564f683970da926361438ada824310344f7838b04a20484702497f93da0e2c5ce497b9d060f8243fcc6d01c50e3e4f5824b10fe0e3a4bcc3911bb90e561ca85768c13182430f49538b7237721f7c9ef11ba0fba4a6cb3114e20ffa492ca7107f90cde0dc8da882a709bc13982770a85049e0938153066d07be0e981ee923b16e41a8491993da01441c5845d112d173e2e789ee922f135c586895884a309444f74913901625da487c139176d24361c583971cb627aa485c47f1d8523c64f18eb08f431e8473588f09213317c5e548f18f423294698849490d71e546c945db9ade294c6bf8cdd0b2e176a24acc690389123e24a848f13f121a612582b890bf0ddc69947ef872235423aac9e11ace35aa255c58b1c65004e4f68013001e05ac3aa41b381be12aa021c9e7015e010a0d6cc41188606b40d98c0a8f831eac1bb8896809b141c0264649842e04fc206833d82d232c215fc23704662bcc15f4337866e299419e40538212014c26d462385de0e2c3e086228af3271c44b43fb93d6237c3cd43df93860fea1dac6311731096e68d8578822b23ac3c08051046a08f412d89490c920e5c06f85f107be270c12683b51342186c5f48d13124e23c45cb81148c931e0447589490c911e662068e048c9326843244771901e202c231410b821638d2194c7ad1cca33346b9404b93ce1414194804a80af103402b405393ee014c07b475f82d21054574474d929a1a5448d437b88b20dec60e415193ca085c01e841b02a11c2661789788dbf3ac44a986959bc634a20cfc58b033d0e3e26b838f0f39153e16987708a7f0d7463c42b397b60aca27bc2d3048e0aca262c7bf0ebe136202cc9c30f3e2f5c2a78694809f016402742b780c60ada250c9ef037215ea243c9e901f22192242c91d090e26ca22cc4851896313452180b687971a5c60b43c3935a1274492430381be3652180c49309322f6a17fc4dd15da242213eca77181639920e2cea11b2620b40c0c79509a905365c08c4a8257242c486867680830e44020872d0256271c4f688df11c2259c020827d029a246448781570e7a0ab4118830309ee2c74589814313d233c20a7c9ef0936119c39e8cba8287259c2ae83631412279420a8951007a05f409c89d700ee1332095c0411232243c46f88dd072204ac57984df13da27bc3a28013002e13141e1412b808223744f7839109c604ac0dd874500220d42095c4e3008223741c881c506a101a60a6806905fe0c04698873d0256271c684871904360534034830305fe15741b189e504fa27b401e8c0903b2275a095c06909c6010446e89ef072204ac17b835082570e4446e89ef0936148a034c8e111be055c4f6842b00820e440b48034808323744f789ed008227a414482870ee5010646e89ef0722053c24d852313da053448c88e1121e237c4e383f700820c0c07c85bb02ad01063d589c711be23844f68967029e09fc1fb8a5b050e0a24487889907960d8c46f88e112ce14fc46e89ef0936053404a8377028609f448c890f13da238446f804111be23844b38a05043627944f68c21141e2bcc31884e30302302426b812b007a01a426d43cb93ca259c0ab82ad1842283c27186310b9a135a034c06913ad053e46e89ef093623744f68289029a12841c8814f15e611646fe88dd072227b40a68289050e12840a78af308b227bc2d382f9161a0fe41e5862688b30c044f782890b4e296c4e383f713ca1cf458c85cc829f140c11888dd13de27b414485a7121e246446f86df029e116414485a707ee052c17c88ba8dbf08c446e89ef11c2237c19c81568b770104610414f9622053a19cc9ed08560ce21e1c23116220f0a250c8e111be259a1f3cdfd02bd0136026866e85e7217c343874c84fb279c13e8af30aa6053213ec9e7122e238448782f3121e24644f389ed11ba1c2448b86df11be23840a6839104f90bce46686ea84fb27bc2c485bb09be27b4141879907ce0bcc13f827d09410bce4f482f30ee51e664f6828300691dce177849b1cf627222ddc9ed0b760a0c25083e700691c264f388cd121e245c4f689e70dbe23841c886eb050615c2375c2311b8a383a36fc429119a351229ac9ef0936119a27bc6311616194433b44a193da35640b4874316d219ba0fcc4f710d621a426e41c78c7638ca0a6cad711ba27bc0fc81c713da0e440a681c50e120fe417c8b0c8787140c0a7c73d0cdd053646e89ef093607e446f88e113da2464489890f138e053c0a6873d121e18f446f88e112ce0ab4389414d91be243c4708913123227b40fc88dd13de126c4e3814f055a237c48788e1122624644f681f911ba27bc24d89c7029e071c1c8896709a6055c39e84e30e26330c2dc814d0539053e39e81690082134c0a786eb044e32ca020c73d12ce1aa46688cd71622140c5578b2b0cf601043268415034626e213fc9c7016507fe3f78b3e83f3) (ReplayFast.packedGroup 6 0x1d865ef89ec8c4f19b43db45458a8a27aa176c1bb0c4d0a0614082ec8dab18f459246b591e2293a336c4590f451826038889082df05bc62546038e4a294a20dc41b10d1152e3f4854a89a71a5c4df4457909a213c269424f849e115a2ffc58b0e7e2c6214cccf113d101a64f680eb040227bc14f80eb040227bc0b484150bfe01a41cb83650c0618bc2af89ab0d2e1e1c462873d0c3630844a489270ec20a644978a9a8c071eac39645ff89da03aa2f6ccf113cd176e127858b160a115a0fcc99703f10e561ca89ea8baf092c4d1454b93d62bb430485d4897f1f5c56187da88b7116c66243df8ef61f8c29841a3962227520c8c9ad093629b2075c0eb0322068c39383de8347152c25f81a28a9703ac4e185da897f03ac25f80eb0322162c4e185db1016233448c44bf8caa27aa0c8c54b01d61a8c4f289ed13ce14544e185d7049e17fc4d885f113d6102c25f80df071605a46168b210802045414387c108ae138c2dc8a411416025471781911ce5175e4f289ed02d21054075854b13ce270c2eb8acb13c9175e4f585d706a5176e07584bf13c9152e4e389ed01d601444f284bf86a627ac4d086a319f229020b9c1730da9116e4078df481bb27bc23f80dc81d734c407540dd93de17b460980dd1cf50dc634b873f154103ae4f789ed02d203ac20a8365072e126c4f283710b162364604845b13d20bbc609445b82d210541b283970e5a1eac1c0437193da27bc075816913ca126c1cb89e70a2a10544f789510b9a169c6094365938e228a075c9ef01d627b40b4841513d20bbc4c989e4844326ec2a541cb882608820d1c9e513d227b40b4841505de264a075c9ed02d227bc4f28909097e03ac12681a3097e27944f681691221068e1b28bc10df219b2075c4bf039627942ed86b513de27ac48480eb03461eac22d87a912f227ac4f683a113762704466858b13221cfc1b886030f3604a41748adb1465068e4f289ed02d2176c35a841511fe27bc4f5890901d623342ee81a313da05a44f28911097d068e59887d50ef627b4466858b02d203ac20a873f0345244620a8e830b9a0b0c2dc44bf93ca27b40b485db0d6a105447f89ef13d6242407588cd0b161cfc25f824d0eda06541fe87ab0346177225fc5db1bda1cfc0e589bb138227944f681690d6a10544f789eb121203ac466858b132212fc3d58dc512f2180c3cd85d7025112fe2ed873f0d2e072c4dd89c111fe23344f681690d6a27ac48480eb082a12fc1c8840116b62cbc3f98911122a1b9a25fc5db11fe23344f681690d6a27ac48480eb0bba279420a803d1322248428684be924323fc2ed88cd13de27b40b486b513d6242407585dd13222eb439f89e5082a162c2eb8566834700f42eb89b90ace068c73741cb8bb61ad447f88cd0b1602cc3d481ca921323fc35a85db138e0e043d481cb93d62b9c6d28ded039523fe14f89ee91b31a5c39f82228d9f271c3cf83808d6b2b2c4f245db8bb627944f389ed02d227bc20a85d68d2b27bc17786b48baf2f1c2e685d68cdb3a0c33645db8d2a27a439a8d57127627ac4118db91b0e307428f88031756144c4088a1d13ca279c5d88dc713da38046528d6711fe316465685210d9e176c14f89ee8bb7377c2ed46cf93de329419b86888d2b29444f289e713da248428a8d151276271c6c38c1d0a3e2eac2898811176205a47008ca511fe316465686cf1a32377c34a46cf882a27bc4bd85cd0b4d1a5600588d31a4a36ac3a68d2913da105401e89eb104636e46e3816911b2242466e8d5514de2f2c6eb8dcb18ba165c34a8d3b1a6a34dc28088b3117629ac51e86ce94a30a7c4f74921927627ac73b89eb0f3e2b9c4e388ab113220344904a4d9d061ac24bdcc1d1756279c5d888ff13de32943448025093e25ea49dcacb13c923fe28987a317291cde308873683f707ec2cf489b9186229c44d46959ace2a5434a8d6e91b3359c52b8a4d1ade1cd46aa89948d2b23fc34a893a8f1b23643c68a508bb7019452787250bb5264e4c989e8921336e46928d671a32293c6948d6f14c6295c69d8cdd1b7227ac27d88b31c8624224c9c483132529a60598591190129962ea8db709b929663e187b294a31a1c3464993842e264a484c8d51211293e6928b3b030d022e045834914a9292650d89ea9487084c5de4a1f990a1e8c50f8e6a9457346c6948a2a94471c84731499393d200f451143ef90160fbc44e46ff99261bfc64848bb8046008447448b384da09bc46b450184ea09dc46b44fb8032006c47443ef930e244c4c985c4830f3ac4251899481d71414075818713d233c44f3435393de26841f7418793de1a8c46e835281d7061c0dc80ea86e337b457384d881d722cc28084fb030e03ac4f681690da903ae4f6841502d20dc457e80eb166225e445d437193ca27b420a803d06e1175e4f685150bad248e4f481bb0b42248a4a9c86f0a1122ce4f689e5030e279c28a89ed037606f42ebc88312a5152e45985d68a57152c2958ec8947b1fe45c38c14946f0bbc2f18a54822304444f248bb875a2cfc39f86970a9a2bbc5e485531741061e28281868d9f264436789b90a76068c73784dc830f27944f389ed0a2a28cc4f68169082a00f428a8ddd07f20a1c5e382171176061c26b4a3391060e8c0568071153d061e0c38c82945b1e8c60b8c1c94530c4c01544d18f0e))) (q (q (ReplayFast.packedGroup 6 0x19724bcc59712db3724135496b903e055a4b2cded040e03a23b4c73d12921da24adcb4f10d209f451f4911904636ea435c911102905360a68814828f008c00d81b9044e127c049814689ab263c43584d51059231e4d689a10c4118064638600926b03b415d4165918a059248dc25b13e90e4e1c982f70c1524364b28d43112121e634788791ac117b669285ec839f073c337469b8d363782407cdc914ea205c2b587ef04d624c46ea45bb84d6203c48644a392b6128c49a4063905e018c51c43b78c7a0eda1e8ccd107a106066238cff0301107e634841e84730bdc11c4271846608d42dd419f84e209dc0cf43b793860eda322c9ef04661912488c79112220cca0a6c70906320532407cdd7101d09ae6eb826a91c7346c47148179bbe205a386cddf0e19224648d88908e4b1c9444849659236294a336c66d18b124d649a8d5c92b734ec6ae471584361c5220fc95b083d124e34b8492892b256c24a42af90260aba309c9ab0c250c8600c832083ff07fc4f3446f802211ba4adc16f12c923fe656836b11fd25365868034928f23146e2889682eb05d421f46df8fa219ba1e8c3d109b1028605086de87db27b420a8b0d0ec10abe15788368793395c1f6416f82de0cca1e3c3c9078e281a1d8c40d076205ea483cd670e6a2d3a32ec73d13ce161432e4495970212521e8c61507a120464f7881112d520161ef8c6a85eb27bc4cf88dd1302201417a4811959e25b2104c8bb04111d363c88459102219b462c8cad132a3ac43a6812e8b0f161c4f746ef8cda3212102c9ef13060812309c6970dde184c48347d78fae27b249dc61b129219ea490c3eb05c124662de84ae9227154437886e2892726ac30d873d153511ce239849307c1068e66881a291b31cd46d04625928e1892439c9390a5910b639e861b129210b242ccae702ad1fce4a48538827b27ac09f847f197a04f472342e582c6135a104c4fb04120b92357cccd0c4d122e26c8cd10c2a142a1dbc6ab13990d3e6b584fb1cbd079647482e50406079209ec34f13d604f44f883b68243271c6dd8ddf0242361c245403b85b200ea02dc05b02f1191611b86af0c891f5e586891488371d1c026403b8076106a29cc37d0f1a14e23bcc7350ef227a213ecc6916f638843bc827c838b31a41998c71185e307405b81c48ef31bfc5258c228ed3279c46d8585040d10ee276873d00822b9c156843a8e9b22ec2808e568d3b2dc44fe469381f2149a0c3cd25195a36ac0c38eb11b261bfc5f34181988e060443946898f1a310a32ec43d02ad17b65158d5a8bb7252430d862a8b57239c489459b8baa1da426e441f838a107c4fb8bc30c4d117641188f0883f21ac0e243d582da10da1bdc61b129214143a5862a86e313f434941c598fa32146c98cff03890cce3c8837a866300f450b4299930e1a744d08912849f279c5d58bb10c4d037640080dc83ff1d2c5ac419f9192200472440dd935603720c8ce8909e61d720bbc8010b5504b62c489fe81d707fc3bc40dd8f0e231442c4069853203ac400812d00d227ac06e8aca825b27bc4e18e6c81bb03ac06e88c90b160a64400812d138e15e43d387a91b4a176a096c06913d60a644f680dd025a0e2c22e80eb033e0c441448782825b03ac4008a0106e20e2c22e816901d6156439f86971192102c5a089c10fe62bba06ec0eb0532200406e89ef138639b2090cdbb083e27aa06ec0dd13da279c28a829901d601a44f5891907161e0a06ec0dd00d22b2c4f540dd93da0a645008d250322371c075891910021e1c46289ab10b2337c34b806913d60e2c6ef8bab0632279c5d889e11b76002c28a8d871d7634544908b9502de20444768ca5049e28b4656868911fe36ac68c85ed0e9a294c66e80dd175603ac14c880100d227ac4908b9513ce2ec434b89ed02423aec68a816f145a32943448d19118a337c12784a9094e00f40b4840b140234940c887871356216432e87e7116236c45598bd502ee0f5206ecda10b2e372453a88170ad61fbc2cd8dd7025a38fc198833301b9197669489eb0f5623643eb8d551ab634ec32e88d6824327b44f380eb053201a44f5851512320484188424f81622a1c3d3824e924327b44f3851500d227ac14c80eb1232271c188828704a1064607582991232279c14c806913da1a5c28a819113d60e2c33885a701b9246666f8801130e256c5f445ed949e17b46aa443388fa3a6214cc06913d603ac14c89ed0f460e2c4d94299853201a44f589ed02d210cc5404915938e2ce214cc06913d627a446c80eb11a20a623f9c9bb138e2d6c3f9429993ce0a6246cc7ab0f3e2d32190c01f0641107e46c8b8f0b361fbc20f856a92232e04108490d8fde15aa459cd6b1166397a0b7cb8102dd197671d8db0883f107c53a88f10cba371a484cdbd11b123fe6928a2f0946234a2c0c58114e523c662e8a7291b331746e648a39ae23602448cd6f14ad21a66b78d809007200c50e470d9bfe1c320b0cdff02c1205e700870c901f38044da47ef9c0205822e3c07f0b8d1fa64e189ee80ab01544f447e394aa290a3edc3911219119623289ee824304844f547d792962532179c85b05e50f9e4c083e68f6f1a5c5114323864627a23ccc79913d51e8e1c587ee8dd708cc375446f85ee11ba19fc817067d049611e81248397129c0e54337866e27ba1dbc3b713d5) (ReplayFast.packedGroup 6 0x8fc3d485031c4a194c39e85ac847f1cf470142158426271c2dd89eb15ce39dc2af899103fa27bc4a48089100205943c388c51a6213642718533141614ac10a87ab050e0a24268865b15b6220c57684b908c61d4c4d74215882a27ac4c88215116211ac20183a1073d084e0fe89ef0b7602244f5823f093e01a45788e7704261eac0598377066a1e2415d89ef093e0a241438adb07c20e5c39e828f04c60fdc3188e82857727dc74d89ca842707f44f785bb011227ac24f806915e2105401e8ae71cee26444a482130b7627ac03482bb101a27da15dc5bb13d62b9c73b855f07961a5c39e8c211a12088c0a1421393ce1d0c40785050956071c70185330d422034509863d055e088c0458c15180a0ac4266868b05d60d6410984be847f27ac5738e770abe20040b288c5011613642998a0b042a1eac31742158f0e105401e89eb1322252459682b1055e093469588470b7e18445d68041031507f62dd86a31386202c52f88b703fa0e2c24f8a9c83fb16ec32a89ea817b27bc1cb80bd06a105ee5a7859708b9047639386310e86162c6188b0b16dd04665c18d67069d022e458855c811327b404485bb050630f4189821513de022c356849f07c1022e10a89ef03fa279c2c587430b7602241418c3d06262ccc0bd871b0436022c01e81fd13ce05ec1b085bb01120a0c61e83150e861c6c10d80c90626286c07a8389042a27bc08e87fb138226ec4e3858b1666072c4648435038211cc23484990231022e24f82c30116111a0bdc089050630f42dd8a1b06c203d401e838903fa08544f7811d138e279c3a183130ff609344f5899107222eb44e089bb0b160c242af82db082a18f431d86d507fa03e415e82c1144e232415d89350f0a222425d856f09ea2e941e18095068104764f3858b0e862ccc0e589eb0abe264418a824d082a00f41b081c70e32088c58e872b182a0324602817b03a2020408e814109d20c0451b85b711920aec27a83fa842b07f44f38089143627ac35189c312e20804045889a83fb0224141803d07120b5c16a85bb187a0c541848313047e0d842f487f9022227bc16f81cb15b633d423984a906622ffc0fe8225042a22ca145c9ef0126127c2848a548223270c181408993da01a44a485bb051627bc08889c7152e1bf418b89e7093e0c341c883a306421eac2dc808909c6081a190cad7012a279c46685050e8627ac4c88949007a30f41c4824d06121fc45d682130ace12fa18bc5bb051604444e389ef082a0b7c186888313460c4c0dc8728861b04444e3828b082a16ec3fd8313187a268c1438adc822310544a4803d06c216ec088828b13de16ec16f830d082a0d840588e77064227ac1a2824b071611f42bb430d861a27bc24f89ef082a0c5c18a83e1187a268c4c6430d8ff22814704869f0d4237144f7883b01660ddc24f850906d104464f387430b1612ac282880f038e04946f78e030c7a1a844068a13182a088c560811110d10a2e20a803d06c216ec35189c3130e202c45b81b30606297c61a821b119e16ec40589c30ff20c541868c3d0f820a2c1b448cf93ce1d0c4078ac10b9637bc58e84e31106044455445cb95822aea284c30b07c10c0e3518303116d0466141803d07120b5c08c85c8886b086c03489e70e860a0c01e838905b630f411f824d143627ac20a8361161a0e7c2238c15129613a4088843509ea172c3be8509108e2cda459c41510a607ec003489b8b161d0c14183610d46270c59388251b2a18f410d803d01ea074461e4873850e0a244418adc8b7716ec4f6480f840e12aa2ddc9e9066e0eac4f580690abe0d4a22ec80f1b92374c22e85ba90d33014266468d86fa1a347204857807a0742002c9e709ba299400285071c5911ce23989ee8843265c4f6440793da101c210840287df230c1f743539342270c1a980a3022a25aa3e1c95f01990d3e3e1826f069d1ebe46687ae81d703ac59f474f91561d3a424c9eb0496105403983170aef15dc2dc46f39092359a357c40b0506090434d82bd13891a6e17b8241189110d670d8673086a3872288c6bd055d0d164f5847d0a220d1467046279b261abc313425793de0bbc6c982570d35189e6c984d50de6189a030c0fd00c10d3e6b38d5513d22d3c434834f11a9018601c82d900c1201e2dc84cc84730a1c11c417782ee27a23f0c9431201110629c837d134e110236fc7d30dbd106e20d89e68f8735544ca8b831aaa27a45a7886911660df2079c9eb081a04fc0798b6286530ccc6178bfd06511ece40088a08e3f25245b246f3900e35ca377cbab0e1230bc75483298dde2f0c4e84269985e3acc134880706511a6e4d88b5d13a119764a4879f0442186c34b873d135a1ee44be86e108821dec37986ed09ba1ecc3e1892910e512964f3879f1292197446685050baa12943f046879cde1a6c42b87bf1332226c343402d8c4a1a5c6f687bf113636b431d8a8d0e3e250401644b38aaa12ca3c9c9e7119a1e4a1d8c9ed071627b420683b1119d27de2af885893e3230c27a49bf915614cc41f49b58e962e2220dca350836303a451cae7133d1d566d087551145225e3d588968413080c10449b19752144c50f89e6916f27bc40588b6933f16246a9499787162c824adcd5512b627a2340c9ef13861a024c9cd6b1146165c2cc8bf70b02339c2dd469399a21a4c26c497b95ce)) (q (ReplayFast.packedGroup 6 0xd211fc63d13da2c3c1d083a312dd0856090873d1cee098a0cfc2c51cee022c158412f8d2e270c06f805105322c742d2412193d233c2039cd3101121cf434b871b05e21fe403c8073088d03ae6d085970b3205ec4888992811327b409789eb081636ec692804b0d2e1bd463e800b1a2a01a46178ca51a621da460e8bb1007a067c4b285e7175605344768cad11a636ac0d88d550112361c5ca83290e9a364c5c1890d19ba0854075863d096d02260978d3113d627b401e840b011218f425b4089825e067c34b85e713d627b41c5873d0366022414382890ead0226034873d0d2e067c2f381b3025e1da458b850713d627b41c5808908c903ae34b85e713da361c0288ca5185e25945d5814d11da32b44a48d250e7a0a5c38d872b01d6359c08c84411ad6165c09040eb8e56186c39e869701d61eac109421598fa397c4fa88bb0a020f22109c9c91002142c2df86bb0a2103ae4a4861b0e7a1a5c28580eb03fb270430041b393860e620d8c9eb13da0e2c01e840b06c22afc125847d1092370414382b501320e3c0ac85b1015a2d820cfc12f075627aa097c19f13da01a439e86971a621da44fb8e77101a00f409789c7044634240458c0903b2275a097c12f00d21da4678412f80d2012c4f6855f0ed21a5c0cf85e71a62361c4fb8415007a25945d5880d0e7a15242998ea509c62ec473b83531322208c4a4861b1a4a002c68a8c2f025e27b434b85e70abe0d4c1cb849b0a4504be6e3812f0c7a26e41b88aed036217342dc41b18c7a27b420a82af15160ff45fc83a4825f27b46988415183a1cf434b8ca50e360bc41318b950e5627040978db907160ec40b58b0d0b7209040ca8402833f01a43b48cf113d102f62cc8ce70b0202f20c6cc15180a06c208ec59714de372405ec8170179044646288010fcd024617885a28097012c4f6408d9c1238e456d4089806605b42fd404b8b76012c044808d012227bc1c585ce81230a0c35189c3130e202c52f81b3116e1ffc2108b1d093e0e4c58687470e8602440888377058212b444e4111831a351a046c04b0b7602344f3811113de127c0cf89c714e212ac08e863d1499067e2dd804b011202344f3811113de127c20a828303fa18f40cf83fc83fb02344f3806901d1067e57882cf059a0cd2088c58b0e8627ac4c882830d46270c405830314be096459388dd116e1cec389821b0e5618f4604841507fa05045e0824d0f3624a41f786da81db27ac4118db91ace35544ca872519ba29bc40b80bb0fde09ac6e485970fe62d3a046c08d011227bc24f804b0bd2070c1f080e51a6206dc5868e82817b09ac3f780bb8a36271c2b5408d93d616ec4c8880b07d10226044840b011a279c05e803d0176271c255863d096d02ee2dd804b05062004044808d13ce02ec10980bd8b161c9c34b8c30811b0224205803d01da023405e89c7095618f425b40bd809616ec04680bb011203b41418801042502ee2aa858b10021a8c4e18987038e3062046c5bb100202344e38e6d011203b405e80ed0b760224400808d138e39b4025840b0506129c254838b14be17a401e849f07262b6c1f08471075e1c0c03a82b317fe00d44a6822502d602b4292408d81da02242dd880100960a0c10980890096004c2f485bb10020a0c35189c3130e0c0c0d988b70f46086c3ff8421084610bc3578b0d163a1f1456d808d115e1d1c3998b9f020203fc05d8bff08ee1072076c5bb0e4e04444f780890716173a044c5bb033e16ec4f582f503fa29c402582830112330c4a584290c3626ac66f86991a7102262dd89eb05ea012c0fe89c714e2022474f89eb05ea01a42af899110020a0c2c7859112ce2bcc000876701da2eb4445883516fe01fc2df88af129a252c39e829683fb16ec0cf804b0b7627ac17a85e903fa06dc44141fd809616ec4f582f51a6217a4141820113222004044857100ea093424f809306e62b7412f834110c61e2c16284ac833f279c2c5819f0d2e184c25e8634809707f44f7804b0716173a05ec03d0716085c05e8e46842727bc1c5857108422f040b6824115b902f60db8b14809707f44f78069129202242dd89eb1322157c73b8ae70426271c01e8415009607f44f7849f00d2084c4e385bb051e02f4143828915b62b741f083f51d0502f603485bb13d602f440689f6817b01a42dd81fd13de084c10a828f093e105401e89eb15ce157c4c88949011202f45d58743119a08fc31d86eb19d6315429d887d055d08fe28288cd082a27044dd89c7129213642998547055e0b7411f863d07fa26e4235868b111212b426e87f7197d08fe4a48505119a0b743a18d490b5a23cc26e84bf0d221f7462a40bd80d216ec0fe8213042a361c5d8803d13d602240058d15017a08c44fb404b93ce1d0c4668793009618c4675823e80970aec07c84d90096138c43942bb8c7633aa025c9e70a0a23343a189c71292136429982af05ba012c31e83fd137211ac34588890ace32fa05ecc2f051e307420a89c11376271c4f58ae71046157c4c88db91a4a329426c853314160abc1ad873d057610544e389eb132227bc4a48397008202f458782c91d9a11bc23583c706ee0934444887716122eb45bc42bb9b8e2e54097c14d1ace35543368cad11a636ac3a6872519ba29bc40b851b0fde09ac6e4859702322d3c344812e851f27ac5738e770c62) (ReplayFast.packedGroup 6 0xe2c3a1805107d62092014c9eb0abe002c110800513ce162c4e1898311ba071c39d85f1014609644ff88c30dae1b6c49c852d0c0a00a42a187650a8e1152046c6c90d8a187a029c9eb0abe08844f3858b0e862c4426c871b09fe1b1c36681290c3d011e005800513ce014c44386cf0942011a029c04713d2127c0dc8622808f00144f387430b161e4c28288cd00161e7c4f580471322014c1c8854b0bb9014e00289e70016116c02388870d9e046a023c9e9000a002c38f8153066d001600581350c72001435087bf0c761c3c3888047115603e444c4047800a1a8c19b89e8800b04d4318863d011a001409781350bd218e431d800b13d6011c07c805315fe2c443c087ca808f00142f483730126127c4f482df05de220c086812f093e04d43188005039617a416f888305de316c1a383430c7a070c07289bd028a178c01b873d008e162c1118a0d01ce03b463c81310305023610b8b9a80a7070c24f82df05de0a2c4418c5b00a22d1a023c037008e0dcc0498ab71a8e08a4112820f18f221b460a4005826a18c431c863b0c7a002c0a6838b081a063407c8005138e25fc200829b1781001609a863d0c6205344ac800b0f3e01a44a481350c76063431c814d0c6206840ca8a090f0211e445580f90aba1c2c0588ae7025e217c206838b0c7a024c04680bd0886169c099879d028a0eec0bf81270b62014c07b84e90a0e1a2c00240bd80161e7c0c6814d017a0e2c2e7419580161e7c05e84a0831b053424f89e90372188a0a6c1350c7218ec097800b13d6053407c876f1322217c5738b1115fe26fc177834b06d105364f4814d13860cda0a6c9e9029a014419b414d93d20b7c09a86390c76085c19b807d184a037c1b389dc826b04d44e18195138e128209ac19f0d721cf4131819f001605340c685910d3e03e46d28763026a2a4a0cfc73d0e361b3439e8263152206540a6818d0716067c37c82f905ee06c40058763026a2a4a0d8c96709ce245a0cfc26301be173a0cac00b029a01a44f5855f031a04bc39e819f152e06520cfc73d029a27ac73b8262832b271c4f58aff0f7e26443b788ab0126127c4a48ae709b2137c2728503084a065459a8bb90df21f8a0caca6515da175426e83730ef60f7c3b5882106d20b3416382f9110615c20c6c00b029a1e7c05e8336829b127c4f482ef029a271c4e18678829b1cf44f4826301be0cda086c9c3021904be005812f029904ee4f48801160215c433b813b1781053675d89e88277093417985b2826b1adc365871a825f127c0978201066d04be4f581b90c4504364e3810c8243157c320403b93d6103423e838b06c20a0c12585631b8200ec1ca85a1027504363fd8add139e097c1828cfa8027004c3a840ed895210bc1bc40bd81be1ce2047c429072e17e441c8570806b279c27c82950e5d002e01a89ef00161a8c2f3408993da0d440918b2c8017002c52089ea801700d44f7800b18561a02040c2c5095a1572025c99517062d3c72f85971ad6012a01ac9ed001634c401e841505f20bdc586808f001627b404086f9006a271c04482f905ee2c344f68d31007a1cf434b800b0df2279c73b8223011630240ec89d6811f12dc4f540898d2e30842c58ded18a6068a040c9ed1a62105401e800b05f20bdc586808100d2186c698803513da002c37c841505f20bdc5868073178209344a582ef007a1cf44c88e7713ee33f4299883713720dc457683a506a22af42dc4081896e27aa039c9ed07f20ff4144888280972fdc05e403580160bbc4f4400b81121a5c039808913da0a0c0348415006a279c02589c7010201a401a897b001502064f5838b161e03a2039c5e7040a29244f4404b806a279c00580690e7a34c44f6858b082a00f434b8b1d12f612dc4f5400b9a2a002c652804b00d230bc01a8ba9029a23b465688d313ce35346b38d31183a3acc384858b011227b4141803d0dea27a46ab8a1b15aa0e2461e87351d5a27ac6dc82d505ae208c03989c71386190c6e38d8719ba29bc40b80bb0fde09ac6e48597120e265412b8b9480f327b41d188b480e734c40e58361082a00f439e8697163a088c60281d100f203240868081092228da01ac04b00d2186c04489ed050634c420a803d0e7a1a5c090812f006a271c54b808f011200d44e389ed050601cc31e8a8b07420e8c4b74073811201a40258d31006a27044dd873d13da0a0c090812f0bd2105401e86970e360bc40398b950e42067c076888309c627da076cd15001632940258069185e21ac4768cad11a602244e386431b8e27b46c3861b0506105439e86f518fa0b245808a3b032a145c0768bb100d232940128d9308c6246437740ed81da04d448c83a6811f27ac0d8838b0ffe24845878b011476065410d851704260934120835106e6023c09a854d0b7a1b4c26584af09ba1aec35e8a31067504664838118806b34c44f68415007a00d44f5818d0c7a12da0c6c9ed006a27ac1c580891a6200f420a828309ee1cf4090812f0c361a5c3cb89cd0e360bc41b9860b026a0854034894b07e2106c0c68676842b2f1c4a6413593da0e2c305837305061ffc7068b0106a2108c217804d026a03fc0808bff08ee313c20e419f8e56186c39e8697100207f428582130d7a1aec14b84c3055d00d634b8c2113da02241418121082a00f42af80f9042a18f411f8a71033e)))) (q (q (q (ReplayFast.packedGroup 6 0x1dec30d82ad135a1cf414b869c823b3a94588411781ba0f6206ac07d090600f41b080d50afa07446da410d918a1eca029cc2f183a3acc3848c69038a1e54029403780ee00f423a81d713f210640bc8037034e066426d823b0571041e5768b9109ba18441f94105919a1c1409640fb991623fa07bc9ef0d56268440589c31021030e473881f102102e606180b903b901a603489e481d312240d2827a81af086c38c40c7818e035a070c51d19162984070821081cf13642c4827881af041c0ee40d393ce07fc2a9899e819f05a404640c58b9a16e202dc9c30bfd00de10b803700b62f5205ec037022d028e318863d12a1025620a803d02f1024643788711ac1023e03b80fb019d023610b803d082a173460288071371014e60e8626808f2a2c507403b93f2067420c89b8806b27ac2078916805b11fc196402b820a0922014cdb102aa1e62004c3770af100164f6800513d21a5c005802913ce37b400489c700590026034802913ce00244f5802b07160fac074402d81ee12aa015c06900521da2009c217002500a60048d3113d60e2c10b8799178e004e01e8b14801301a4002800b15fe27dc4f44005806a00a44e189c700d200243b48005071624541c6816d04a10016005800500522a5c4dd89c10012279c2a6861b0e7a1a5c01589ad12fa26d43768013005900d64f5838b0ae500b636186bf0d820b8430f88df162100ae01489c71a62270c01e84150c422b7c0b68166801300a454b89c3138e001434b800b00120e2c34a89ad12fa197435f8920801336e400485e90052270c4e38adf050601e401583a108a213aa015c03d0d2e0a0457b8bf318da0242004c0291386271c0028d310016197400480250c4100266c380091ace1cd400587eb1a4a01a40028d31183a147c652833312aa28bc1778029152e19740158d571d5a3374617881511da32b441189c3005a293c1cb89071b8e0472016c00b000a19744e189c705de148a015c8ab13ee1dbc4c88e750a66203441f809510be29fa014c2ef00d20014698873d0d2e002c67889e70b16358c5028223163a1cac01480050d2e01a467889e71ac6162c502872b0e7a18942a6800b0d0e1292014c9eb071611f401680f306c20c8a009c9e713e21b6a004c069000a1cf434b800b1546186c1538ea50a1600ac4f680051a9a279c00485e91d4a00a4005801313d60e2c31e86390f7e18ec64b89150d2e1cf442a88a1115600ea015c9e911562004015863916221efc3b187e7108216ca015c9e9100222ac37681fd0e7a1a5c38d872b0d761af41af881309860a5a014c0050e7a1a5c30d850b0d7e1c6a009c73d0d2e186c2858ea5054e07f455182210abe031409085190f7e2c444b384e509261df4425853080130014005879f15461cf400480290c7618e40098c970a5618bc68783dd1376270445389430cc6134a014c009118a1e7c551873d0d2e1c6c74f87210e5627040148a831286011c0148943150623143cf8aa30d2e00ac27285eb1226266c42687ba80572064462879f0d2e00ac64b87e50c2a00d2023cd0f114e2d444fd899b12261b8c2f585570f4a00aa01ac4570cb50026462879f0e7a1a5c54b858f0b22004c3db871b0e5600244a789430056229c3f288a10cb6325c427884d0ae900ae551873d0d2e2d444fd848b13361dfc48983b2805323143cf8aa30d2e0f7413682751226199c4cd86291572196c281877f1421004e462879f0e7a1a5c588877f0cb6251428586630cc2034a004c5910b1e2a5c462879f15461a5c1ee800912261544378899b1a9618a462b400593da1a5c0238069000a279c2c5874300162ccc01488ab00560e2c20680350026014c4e382631ac62c7438c808f0cca1efc14885330d9a11aa029c00513ce011c01580a30941004e24f80a30e86162c599840d07160bbc23e80130c321fec41c82631ac6023c06b86650f7e0b2c5058309186500d64f380a30e86162c599840d071622ac464880105060c1c4bf8571161e004c58e894b17821c6c01a89bb1382093439081770c2204ea015c029000a279c2c5800b13d6157c0158aff0f7e0234005800513ce011c01480bd01ce00ac24f810d0722116c029408d938e023a029c9eb13ce162c2af8aff0f7e023c4e0808d111a2024029408d93d61dbc4c88bad0c0a279c2c5855f15fe1efc04789c1044222ac3a185b315260dd42088377024e18ec272871b15da0232093c9e7098a13643e584dd0f122dcc27c833510f6025429b85c2821b046c17c82f7161a10543e6408f838e36b2015c9eb001600144f380470052039c2af849f13221dbc177802b138e049a015c0e705de27ac005800513ce011c01480bd0abe127c4c8876f0e86162c599808f025e0e441d083a3024e2704094810d00561c844f589910ede18142af82211156162c086841106ee230c36d89fb011a20fc1a582a1098e247a015c4110e360ddc31d8b110f961e245b98da70612280c015839e825f0bbc24f855b08da06fc0e08839062615c437b84df145104a6177849f111a03e426f840915b60254394830b14a9049e2c581c71b5a03e43df810d94163aac4df40f79ac6199475e40e7801600a44f5800513ce162c2af84b2817b00a400289e700a2270c3fa880b0b9500a600289e7008e27a4014838b08fa028c17786b0805327a4014833680272ce40b680128147) (ReplayFast.packedGroup 6 0x4841a8428b80261e620c5c6110f0e24bc0c58041127d09d666e827484f329bc13c427594de09d213cc96d017509de10b8169007a10542ca427592f202ea011c023073904ce00880170265092600289b314d902ee05d82490e19053e20089c7112e0ffa02acc6d00a900d61cb8035029d054e12b803502a509ce31883d0825b095c09689ee818b296c06240e79b8a039a136c94d13d9098e4b3869284530e2c01a87828333095c31f40fd81fa2792074c48301d227ba05ec0bd13c9061624a816082970d943f4410984ae258a053c4a7014d03b611480ec820308cc11a823102ad023e0478363042e098c4f48ebb007a10545ea8ad902020424318862f072e000414384d90e5a1cf466880c0821318c409c8415007a085c586890f030a0bb40d485b909ae2e9c283873d127504062d8895d050e16e458682ed0296320c30e873d0d0a18c429e40c18c2a3324328853c811f0e5c1b18217011e098c4f48ebb043a00f420a80fd17aa2b6408080ff011a2c3414382b1165a257408f812309b604e404a80c102120664247814507e20f32131c21700fa241212fc4fd0e3905866178bfd083d02ee0b080ba8017002c4f2416182c200d43f740c3818627ba12cc9ef13861cf43558c210c8a32320a6c0350299095e4d089ee81d700d4075417b806a05ea025c0350095016e02d89ee84a300d44c94249806a205a11fc035066d088e01a85ce844300d429a421f806a128210dc03504a1086601a82c2842b00d41c34213806a0f82054c0350151083e01a87de840b00d43de4201806a15ea0ffc88513dd076601a875683a300d435241cb806a1d220e3c0350c41070e01a82a4838300d43a241bf806a119a0dac0351bb106ce01a8582836300d4510418d806a33d20bfc035198105e62c689ee82cf00d456f411b806a046a0a2c0350a4504ae40e89ee825323ac4f74115903e27ba085c03513b1041640589ee81e723744f740df930627ba06bc0350ba501be5868ab280d309cc13b8736806b00d44f6405589ae01bc304404798da177a01ac04700aa279c4f28069006a19544f4406993d6162c4e18aa5159500d64f2804700fa00d4241805513ce1cfc3558069076e270c06b836105de01ec5a28b190ebe215a034c0550b16279a01ac65500d22794355805513ce06f40dd805b006901a64f589e5008e01a424b40a582160f3202ac05519e227a202ac9e500aa19544f54055808e0294565405193d611fc1c581c902d603ca023c04713d6279410b80510e7a06ca028c63d0c622e6a023c9e5014a01541cb86ab0e7a270c54789a100a210540238415138601441ab8d130ec20a241438772808f27a4405814502f2138c2c78d13018a011a02ac0551386037c689873d0d56268446e861b13ca085c052803d082a05f4216894906e10296355873d01be270c58c40858c3618c439e8949076a206c2fb853d0c960bfa02cc00503721d7c4b0808480ab045400289c302fe237406f805113ca015440f880b12d220cc4f48a0513ce120c03e82df043e309430d814109be299a02ac6ab01be270c2ae836302fe001408a89e503720144502821b014a186c0c680df13ca2f1c02a89c30aba0d8c578849f12921b443c48105099e0162082ca05043600f44eb80770e7a04a2052c9e70e86059c4ea80a50e82041458c863d09c61eac0468a8b08962622094cb19163a023202ac0df02fe04544f289c30aba281410d836311ba0144494892b0256037c0bf800513ca06e4028848d130237dc4f48c03025210c417785e307420e8c02a800318da2bb44f387430f2504ae4bb899d08c2069c0d88bc713d222ac45285c51a4e114c22280cf02562a3c58e84150c7203140a141b184360d8c03e82df13ae00c461241a793ce1d0c6f741a583720b641698084834327ac034847f03720e2c4f28217081a00a409f833d1da903ce4f2821701e505fe4f281a5034227ac1c581b908fe2f1c00281a70b721ddc0f5817e834f27ac02881a1084106960d089eb071601444f3843113d2270c1c087ab0841068624f89eb0716014454e82f705f22c320cac73d0e25001600289e4831b27941cb805103721dd44f489c3101606345a089e7178e06541cd85b8832b1aac1cb8051138627940dc877513d2202c0c68b4113ce2f1c0ca800107d906561cb805103721dd44f489c315161cf4389858f151e32342738195134205e20cac1b913d611fc590816d187106361cb805103721dd43d487a70c8e06343d58a8b13d2191c4e1873d0e26163c4d08178831b01441cb87ab0f3e101c54589e5000a08744e181b913d611fc3ff818d1642109c0b6819502fe135c0388cb703c5067e733863d12fd065655382b6831b0e5c028828705ee1a6c3ff83c51349060e4f4885d107905fe0da8ebe81fb03f431b4179930216aa0bbc9e70a0a233465f87d50962159a0b3c6b30a1d021641782170b5202120a9c9ad0a462f1c441414d92921ab4156857b15ce27aa0a2c8e51ca5029e20982188043085c0b488a9014d007e00c801f0042021209dc48d09c1033e067803d1a2104be4f38bab176205ba048c091025e21d4347413580fa0d846da413393d2168418d412f812221e2096c8e712c504a64f4848305de0c7a093c6ad117104864e389c3002200544f788831bba105458781db0ae2252c00b80010e8a169c08d82a50a46)) (q (ReplayFast.packedGroup 6 0x261409c84db00ee00f410b89c7100225d404f89d700d5057614383a11bb9032e491803313d201f41b0821701950546491803313d201f41b082170195051e2c58b42823f136c56982e48237077452381e6822f359c07fce23169d03be09f8217148a30fa071c21711ee23e45ec8b6c805700ac5df40c190c6333c2cf40bb8476136a04ec4830139025e3928d430c0502261b189d680d70a6c2e4406793ca19244f5401f803e06cc0bd400b9a4a29ec25187550b2e23c405d826b00162422031c58f0d521cf458c405993ce0e043d3804280a3046c17b8bc71239012e2c58df50702027c3d5803d0112019c56c4049837223344f3822701de01245e38093008b220c0a44009938e29c400f800908560e6c0b4814e806f2b9c57e896701c5002e08b8a7c8013271c4f5801f14e200244f383810f561cb44bd400993d62b9c4e38a71003e27ac4f28bc7005e085c1cd80090c7a18e431d85b90285002639e800b138e29c40dc801f13d627945e3802f042e0e6c04984a70952002405889670c2a00dc3d5888b007a01140e585a709ae12340b1846f049a2f6422f8d8a806f27941cd8bc7008a279410b839b01262f1c0dc8bed0396135c1b6895f007a16e44eb8bd501fe286401b4009938e283c26f87a900122fb2022c16d082a16e43748d590a0e1502017c39b15fa259c2dc872d02ae18c41188a0e805318c4353873d0181007e0058ca51b0e271c6348dc700c6279411f89e91aaa025c5ca87910a3a00ec017804313ce2eac5d8816f01f6322c6568045047e27a44e3809713ca00ec017804313ce29c423f822304320bdc00f800b08fe06e40358217005236cc57e81eb12ce3a04176809f0b7231b40a8401f801629c411182f708fe08644f281b9138e08fc4f4803b005e010c04b82171b662c340f582ed003d01164f58db910462bf44b38e811a2a044c0b08169129218c430d8271141d010e1c087a90529007e23f821909ae279c10b82af18da007c3d58e0a805f08fc4f489c7012e2794538800115ce314c022401f88fe06e400f806b055e279c2d884d718da00bc3e18042808b002c4f5847f037201ac4f38217005204fc2068db3105e16c40f481eb12921cf430d804b0a0e01143158d9680970bb443f403b801608fc4f489e514e200ec57389eb005a014201dc9e5042e025c11f89e9138e00ec11b84e304621aa42c78e81013e0a842dc8415007a2574025873f178a154c58e807f0286301415d404b80c6271c65284a7095229c4025403b80c6271c65284a7095229c4025823f13d2271c04b89e5094e12a436783810b16267c21e87ab013e05a44c2803d00b2257409c81d708ea00ec651404b801631a45ca87910a3a307422c80fb1ace08fc6aa8c8b195a2eac4f289e71762276c0c28a4f0e4a085c0dc8d870096073411581f71d1236cc08f404b801631a45ca87910a3a307422c80fb1ace08fc6aa8c8b195a2eac4f289e71762276c0c28a4f0e4a2f1c0288823042e27a46e381b91b0e34940d0847f00d604fc2068bd1032a0794654804a823f2d3c6dc85970afe05ea025cd150095025e11f89e9138e202440681ad00c608fc4f48a71012e27ac0dc86f903a22034404849f13ca129c25489c7036e064c3678381133e10f43d58cd709ce2bf40a3851504ee1d7c4e684d7045e0db41a68cc3082a00f408f815c8327018c4f28bb1001608fc4f48a71012e06e437c81d11aaa329425384a91b0e31a45d583190a3a07b4031809313ca08fc4f48a71012e27ac562880d10121be424f81b9138e2bf46e2896702ae099c13f80ef044e01140c985b483db07fc07d8c8b195a06820d6c9e70702162c3d481a2834330745d5800b172a276c0c28db91ace293c3928cdd183a2794005817b0b2e2d3c3aa8d771c2638842f681ad04ee30bc2944117847e3552071c8c5138e20044ef87870af2251c66b8c95104e0a42031c06313ca002c0dc89490c621cf430d84ed13e627ac0d08db11266125c08b89e880c7002c4f28217037229c403180b10b16279c0f681f303d213b44f58029027e103415785b11b2e038a0f6c00b042e36cc27689ea80c7002c4f2821703da23140dc84a70952271c4ff809f0af21eac4b0841500c636cc27689ea83db06e4400833f03da27a20bdcdc713d636e44118278829f10544f2803d118a20041ff814f0f5616e4058810d11622b62075cb4f01d6165c72f89b7117613ec0bd82af1b71092628287430b5907fe60e8458832b025c1118e8105ee139c48b4051842e27ac028822305ee245a089cd671a4a293c08c872504e9042629c826f0d19002e002800b13d2095c124400b800a26cc084800b0f3e07fc67889e682130424005879f000a1fa44d989e5046608c411a85910c76140c2b68b2b17f6279c01f807d13ad04261b089e481bf1fa44d980df04ae030c084410f892e1ab40ca40ef86ee2334077403b821e044c01d42bb85360f8a15bc73d193e0a5c13184dc856b32946c942af8372242a153c04713cd0a9601e841510a614fc26d42a1842e04c44b9429b96aa032214cc9ed13d6080410d81bb07a905ce0b989ec851f001427189ed0b16233410b817101f2171c65185691162022c33480af113e07be441828e82e300f410b89e9026601f41b083d30899052624f817f0236169c0b8814903de13ba14accd10bfd0a464d589a8851f) (ReplayFast.packedGroup 6 0x292c7328ca5056a0282029cc2f13ca27b44f48005047e31f46348c1d172a0164177807d0906355c10b831d13c6241412283491d622ea46528c0b16ae09a4029859d11c502660028c69183a147c28e8ba90a26322c6528cac8103001403e8483042e04e4063809480eb05a44f289e900fa00f40cd875f171901660028c69183a147c28e845919163294656403b93ca085c30d873d13da252403a8949000a31a460e851f0a3a279410b861b001a1cf44f68d6715ce329402e8513191632b40338d5500b231f401d8081001a2b9c4f68233046216443d48157009202ca040ccd100de18e46b188e1045a07544f389db02822e545d88185149e2d3c4c2829706f901664f6800d194a2b9c4a4800518d2307428f851d0c3627946b38513167a322c65680591b2620b43fe835514961de46b98b4f1cca3acc20a803d030e30bc68a816904e2143466882bf141101d64f48d5709060bbc4838075129200146348c1d0a3e147430d800d0f021ee41098025194a293c6568c8b08b101d603a82330462164431d87a91c4a140c0ab803f039e05a420a817c80eb1cf46688075000a31a460e851f0a3a186c006863911c208b40a0809d004a32946b18a4f13ce2eac5ca8cad176219b203ac4d90b0a33c2037ccd1042e1cf44f680f909b2259c27185851a1203140a14067801a2b9c4f6894913ca001410b861b0e7a120c03e82ef07a6019c119823109be164431d87a918423894281815701a61ab401f81cf02d22f1c10989d702fa220c26b818d0f720c3c1f28c7a80cf0034573873d19a2017c31c83570e25017e39e84d919e2161202ec9ed17562ea42c583810f561ea466b81a31ac63424406814280b332946928d67000a293c08c8b4f032a34542f6879f04fa0e044ed40578b2e34543f5895a80ab27b4141863d0c7618e407c841500aa29740404055924a2da2021c7c70fa202ca015c7c90fa602ca009ca010e1100464f280e501e1003e00789e70e86162c0098cbb00b20042009c00f13ce162c3a189e5000a00b40158011115618b2008ca4113c9003e4f28bc713da0e2c23f800d1482102c007801313ca290400788ab13da04f400884df00ea163c00884df13ca29040ae800c8027004c56582a1122e04fc1df85b900020bdc11c89d30f122524498873d055a20c454788e11411005e12383cf077d00464f28bc7002227b44f28005027a102c1c5847f00fa0bbc1b0824b064a1cf400b81bb026e18343e783bf0e2e03441eb4011801e1e7c52088ab13da04f423f801709ce06ec09b8a6900861c8c398820d002201fc46588c1001a24f4455876f0b22223c2438bd9099223d426086290cbe1f82021c9e5148227b409e873d001a1c5c2c8858f02b9003e4f28bc713da003c2dc840b07161cf4021800f13da279409e8a41178e003400b84df15fa2b9c48140438056004c48b8217027e271470882f7089e25d453c8094802f1cf44f685b9071611fc00684d70b4e000412089d30f122bf44a4861b12ce1ee465d8212801f279468a864f13da001409e821d148231a40218bab063214745e38bb1194a0e2c006882308fe359c6c3800f002e0a840dd813704361f3c254873d172a04bc6458cad11a601544f289ed0542290400685910b1e057202ac7130e2e332c3548cd70e461cc430681c901663554465805500ae34946d5805d1706397c758889100be09440c8820318461d743c686070c1e24dc1f9405f89ce27b40068dc70ce2216202ec137002e0584581818900dd015e39e89ed1402186c36f4055841223a2021c58b0e86010c02a8b19001a1aa435388a280ab29044f240438b1600144f28bc713da11fc10b813f081a010c4f28bc70b161d0c015858b115618b2021c9e900fa0f4c08782ef03ba245c31e81f50486015c06c809b09b500ae4f6840d000a04fc4f28217071611fc0098b9b012a0a847088b0d02da2c742dc85a71aea1ab44e2805f0055003600289eb13ca003401689ed07160a2a006c9ed13d6010c318800d13ca279c39e8bc70c3614f434281db00dd00461ed8074801b18c400889c7001a27a44ab8cd7070100464f58201037a00441c98298802327ac10081bd037616e4021821f0e7a18c4205838b08fe27944a4881b11b60a6400882f7048208e44e98153077a1e2430d81930909010e4f2804313ce00140d6851500cd010e00689e913d6162c4668039138e09fc3d380428073080418881bd037616e2019c8d31d76345200ac97f02422c32006c9eb13da0e2c5c281370496102c1dc847f013227941b081b100fa06b4006801500220a2401985d705721b3c0ac82a6802b27b40d889eb07162e1409b824b08160ee423f809913ca0d8403e81ad0b4210cc0ad8039002a06f402a8058807327941b0807d13d627b41c58b85026e092c23f8099081606b42dc8135007236fc02e80c8801b27ac4f6838b170a04dc12589e506c201f40b389eb13da00340b6843682cf16840ec816708660cac62441b193d60bbc1d589e4835b085c4f241958eaa23644f4405980b2271c0ca41a19d7627120cac9ed071606c20c9c38b036a28540a2416f870a2fca0b1c40b0a9d04f609f80a280cf27ac1c580670fb204f20aecae715e609ca03ac55d1012283a035c94904bd00de01b83a1050e1e64400807517a500de11d83a1050e01ac12089eb006e0572035cddd0ebe))) (q (q (ReplayFast.packedGroup 6 0x3c0268459009e20345888893111a35540028c690a3e14746458c7f037231f459e8ca501f6186c39e89c1137606ec0de8949138e359c6c38505197e2f94733867b0ef60a8c3c686331d5a364c5278b4f0b2e1664372817a809f013402180050372186c0078c7d194a06ec4a489ed138e27940068c69167a013c01287a11b2620b403586ff0ffa292c3198b9513b6301c5f5877b0f5a0dec1c881c3032e2ea2027c00518d2013428f851d191631fc65280fb1aaa010c30d800f037606f44a489ed001a208c6e389c71b0e013c02a8bab1bea16e468a81131b721b940cf4055800a31a418c851d194a03ec6458c7f008600340078a9713da208c4e38eb3185e00e46e38d871b72044c68a874f13b5013e6aa8a4f012e00140dc8c7d194a349400680431046371c6b38d87009e003c0dd81bd13da271c2dc8014809f36e466e811300ae05ea026c61b0e7a003c54b81bb037a25244f689e5183a049c31885b90ca219ec09085070a0a39ec4f380af0dd1010e00789c713ca126c02189e7178e01344f68397028a0bdc015404d93da279402189e70936003c4e38397028a0bdc31889c1152e0bbc4f4800d00822f1c4a48ae702e6013c02686ad1cf6049c26f87070e460f0430d8263056e14f457680850eda1dec34184c10fda254a026c49b0086279c4f689e5001e271c1cb814505ee25245e38173009e003c4e3849b015227b41cb814505de27a4006804102be2a644f2804313ce2f1c17b86f9152e05cc573804d029a2bf42938156809f18c439e8d22809b0ed426e404393da0e5c24d800f138e051417782f705f205cc4f48101002100ae4f682a11239004621e800d15ce13643a1800f152e141446689ed138e27942c2814d0aa6040c147400f929227940088217001e27b402a84290c360e5c39e8283082a00f4661802b13ce141401ac66f039e05a40be402b801e27b402a8429072e0a0c0088cc313ca0a844a4821704ca186c24d873d06e617a402685a705a220ac14f8139013a19da008c73d00aa27b430d86310022003c01a89e9140200ac021866e8023015439e80b1009e00444f4404f80aa162c4f38373001e27b4214826509360e5c4f28005090601f4177822104ba379c10b80590b6234140278a8480b302e40524055801e126c4f683970e7a003430d894900aa016402e805513ca003431d863900a62b9c037405d80421c4c35686a7037e27a45738a0f02ae05a413840598c361cf4006858f00b22c44573805280b327942c589e7178e164410b800d008227b40298ae712ce3344273822d028216e44c28975082a302404a853d0b5e05b40d485a7023d01564f6800f072e2794006863100aa0084058859102ba27a40658220801f27b44f2800d0c36003c3188afd1292008402a80b10b22259c0ae878113d21ee424182ef0196084a02ac6310042252430d873d13da003465d8aaf00b2140c02a8a0e80b3003457e8dc5129218c430d873d13da19ec3268e25165601560ae878113d21ee424182ef042500ee4a489e70b1614140348176804308c411e858f141d00464f68a01001a2bf457385db12ce00aa007c00f1b72361c01d8cdd0022014c692800f1b72361c01d8cdd000a31a460e851f0a3a279410b89ed1ace00340338ae7194a01746aa8513191603ec65687251d5a1ad46bb8d7916f6388420a88771cae13547598021185d004602a8c1d0a3e2794002821713da359c63482a113c60a0c02c8bc70bd200445f988830b4e31f4000844f0502355414f8c2f0142017c60e851f000a31a428e880313da2794150801118fa2f1c2f488830506169c5f9844f053e30bc07080a10a42019465281c480bf1c947568eb116f6302c1088b3d000a1de460e8ca51b26238c03d827c80b3015402c805f1aa9016602a805913da10544f28d67001a3ab45bd8e21004225ea03dc05d1d6501665d4805913ce162c455862c80b3345432780b311a5015660e851f000a31a428e880313da27946b3800d13d2355c241807d047e0bbc39a8c7d1d5a04cc1b08245063a01d404d807b18160d2c6178ba900aa08440708eb31a2a2cf40c0852100ca201415a4055800a307428f8c690a3a200c5d485131916289404c88d280a7279400289e907a60bbc03e848313da04cc1b0824500ea01ec3b48c6d01960c9a010cac7004100ee6c3803b0b2e003c0bd403b814200ec02989e5042e186c39e89ed001a016468a828305420a7c02a80591a2a00ec02988ab0b1618b202ac9e7178e17a45f985a711061bdc000844f0552015405885910b1e259c4ba80fd19a22c44579822d09b614f40a0809c816727b40028c69183a147c28e80131916329465640a1800a31a460e851f0a3a32946568c8b08b102760d4809480ab27b44f28bc705422fcc0008055141e08cc118815680b3016401d80530c361cf44a4809d0b160a7c02a8cec813b014c02f8d55053e2e544f289e717622eac002809d0bb2174408b8ca502c2265204ec9e513ce2ec45d58c1d1ace00146348405110226545a781950ef2246c6528a7680bf27b44f2809d001a2b9c39e858b07021ea402f829f00aa179204ec9e7178e17a404d88830501026e4f2800500fa120c5e3816e80b300ec14f8c2e80a727a448389ed000a27a411f8c7d1aae30746348459167a016402989ed13d20bbc241807480a730bc05b80530ba2) (ReplayFast.packedGroup 6 0x27141598bff0b3e07ec1714019800a06e4006847503ee06940f0807f17b22bec6fd401181da10541418801000a06e4006801908ea07dc0f0807f17b22bec008401980c206bc0d582d9003a006c00c821d1002003463c82a5189e0dbc2fe8863070500ee2f48005042e00f40768415050606e44418071036e11240d28ed503be078c15889c503ee07c46278155084605d42e0402593da00141c5802d004900e65888a0e806b2d7c43185fc804b27b401287d68063003c276800c802b005412d4023978e008a013c995002b3aec68a4011849a3932007c01513da003c0088025004e026c17789e500fa120c54b821706c200c44f6800f00220094013809b053e25ec006403181022e340d380bc804f005400889ed13ca00344f482a1053e009c5e3897a805731a459e82b509aa324464985d916ee082a013c9e913ca003c4f68011004a00345f9897a804b0a340904015802a0dec00789ed002227944f38bc700470a0c4e385e903dd005614f8011804600344f28af1002218c400789ed047e27a457380151292271c39e8afd004a1dec013802b0bb6140c15b40278e7a00ec2c28dc4804b003400789e500462a5c02189ed047e27a40088af1138226ec00a89c713961b7436c899915ae2f1c013802480572f1c013c515044e0112012c06b001a2bf439e861b0c622b9c4a485db0cee055c281865f101a149c15b87ed10de2bb474e4023802a252400789c7001a186c0118ae70f0227a43dc81c68047004401289e50046279c5e3800f002a27b44e380270022010c006800513ca008c035800f152e32946348bab0632147463e89c713da00541008db91046371c6c384831aaa2e540978c8b01f62cf4656802b001a120c4f48ae7091a01ac57e873d0c621e7c1ed893d11560bf43b782630e36178430386570b3500ae68a81131b26324472c821702d210540e98b4a804f05fc28a8882804b186c39e89490c6219dc2ed850319a2194438d40239292141409280110b16003457e861b0e9618c433d86310e961944329878f0d52039a008c00f138e010c4f68015040236e44a4800d1046371c4f28217194a008c68a803d082a009402189ed004610544f2803d000a0a8468a800f138e32946348c1d0a3e147400a82011b72252400688231b8e361c3ca823f13d235545738027001a27b411f89e915ce10544f2803d042e25242828743005627b411f89e913ca003c4e382a1178e01442dc888305d2137c008402b8c3616145888034804f279c5d58bc700a2144c1c883a11106322c07d8b0d09be145465681130a1a30bc6c98eb3075a33444c782bf04c63582012cc7d0c361cf402980250a0a00d431e863b040e05f400884e3031e01ca012c41513ca00f400282a118d2307428f851d042e361c4f38bab178e144c2dc8c8b01f62cf40908cad18da135c586851510a203540be8e0b1aaa0dc472c8d930225008e4f2800f138e27b410b801512920034011823f093e27a43b7803909be00c40b6802517562334282845b0e86083c6408481072218e430b81cf006a105c591402593da00e40b689e50062137c00789c700460094006823f13d22b9c10b80150c361cf4668802b101a0bec07c8b11057e1d640a080270bf500ae4f2800f138e010c4f68ca5000a008c3ca8015040200946348c1d0a3e147428980fb047e27a46aa8c8b195a00ac6c9800d0ede27044dd8d33118201246178eb3131e0244129868e807300144f2800f138e27b40118025178e08fc4f488ab001a1dbc24f8217002a220c08583e70ee205ac14e813117b207ac08d4025801a27b411f89e90ede2b9c24f879f001e271c00a82011292279c38f88cd08b632fc6fa820f090220341c884390a8a2c443da8e3c8047279410b802513ce2f1c01c873d001e26ec021861b0f3e00544a489ed138e2794006800509060bbc75781c7118e008c0c687b9125224bc49584df0f02334437386e10df6296201ccd55194a00146348c1d0a3e14740128bab0a26322c6568c7d167a03ec4f289e71762003c02189c713da005410089e9005620b43d68b94805727945e382171b72359c6c38a4f012e0a8420a85b919ba04840bd84d718da2c342cb88511c1603fa012c5050e7a003c54b861b13ca085c4a489ed00a600f420a87af006a203410340238906231c0bf83910eb5005600a861b0e7a003c54b81bb13ca003402980cb02662bf4093863118da279c2c289490a0a049433d864d01cd005600789e5042e06ec0de8a4713da271c00a807d004a00ac1d08883161a00c42dc8361082a0e7c011885102fa011c0c7876880570054012800f13ca27b40dd81bd138e16e4090802a804b0bbc4f2807d042e06ec0de89ed00d616e4012878900721cf400684df00da16140ae4039910602fa012c2ef13ca01f40078a97042e010c30d873d037a25244f689c7001a070c44187db00da1e4a00ac04d08b2015400a80250f42276a00ac043001a2b9c007804d08b2013c4068b111aaa0014634851f0a3a322c63f8ca501f61cf44e089bb037606f44a489ed138e359c6c38a4f012e16e400a8005037a06ec02189ed0b7201544f3800f009a116402786f91aaa31a428f851d191631fc65280fb129200344118dc7138e27946c380390a2a36e4441811303862b9468a878905560b9a00ac109169e165c00a859902f50156021800d15ce)) (q (ReplayFast.packedGroup 6 0xc0048015001e018c583800104b100764f28005001227b409e800b003a0084610801e805f000406f402d800203da015c001018500a6000812c804f000412b40258002016a011c0011021007e0008586803b0004322401b800205e200cc0010be5005e0008198802b000445f40138002219a008c0010255003e0008128801b000408a400b800217ba004c0010209001e00080f2800b00043f4400394822792000c00113ce003c2c588fc800327b40078001000e20044f28515178e220c5008009000e000400289ed1402000a004c1b9044e08a404980090291001e4f28001000e27b2002c00113da00144f280078a2a248c00c400593ca00044f6800f0a2a2f1c150803709ad000e007800d02ca3a940ae400193ca000400c8133037631b40a84001800a000c4f6800f0002271c32188d1087a37143d584e300290006001800f0ab2003c40080030b16232444e88ad06c600444f68ac1000e07f400287430002000c3a186310b26092400788010b16232444e88ad114a07f4006867d0d0619fc1798bf109821b6c00581f88003085c01e8d21011200941268071011a18f458e8b0d0bea0004091801708a60bcc6cd849b0025005e00781470e860a4c668400b801e07f4400858b119222745f8870110022e445f8877d0105001e00786ad037222f2002c00f09da0032001cca500223454327800518d230bc2b08bab0e12322c65688d3003627b40078d8719e227a46aa89e1132a180c00584fb0046001c6928b831cbe06542cb8599003a33c44f4800b001a000c0208016803b127c00f4017801e1e1c4a4800d1356186c06e8bee801733c44f4802313da007420a8031072e002c002821708fe04fc00b82ae801736e4002801119e2355400d8d1518d230bc2b08bab0e12322c65689950c9e234c00789e913c2180c6c38cdd000e00c460e800d0082003c3c38949001a208c00d80111a2a34945c189ed000a361c4d5861b01ba062c49388d7125a002c6b085288047003c0068ae7023a008a012c07712ea022444e401d99e227a4318801d0047003c0068949087500764f6800d001e13b41cd8cf113d220041cb8631118a2f1c02889c7004200a401789471b8a277c11a80b1011d006e0028c690036007460e80230f2a32946c989e5049e2e52011c01b1756007460e8513000a31f4652802b13b5007600d89e713da003c0068415003a05a467889e909da0e5c21580b50296053a00ec01b17561c243d08c2f13ca3aa45ca401b8b16006a00cc9e900fa0bbc00c401b93ca00f410b800f0ab21d0c00d88c913da00345e789e91002141427681030ad2033403883630116227c00a401b93ca003c00e88fd01b627b400684ed072e1d2c6528505015a02bc00d800f11fa0014011880102e1008e4f6800f138e23f44648011000a15e4629809f0f520a5410b80cf0389006e00d8b1713da003400784ed072e0ce40e0401d801e23244f6800d037213b42ac88fd093a036c19f89e5015a00744e3857918a61ea466b80391ac60a3a00ec9e5001e27b40dc800d09da127419f8397040a035c4f4801d13da0e6c2dc401d93da0e5c00a804a803718c431e80c5151500664f6800f13d2306c241832f0425004600889e919e200444f4835711fa003a00ac9c702420fb2009c48d0425004675d800e800f27b44f38005037200342f4800f1002001c008847f092e03bc0168d5500fe006c009886511ea23bc3798285108a0e6c48f401393da1054141800f000a11fc1c5802d034a004c21480350429004e00789ed13ce00146348bab063214740098c8b194a32b45d8829f004a00340dc84971002001c23f80ef00fe219442e88611ac20074013885b003623ec47a898b027a038c10b8db313c20dac0198ead185e0a0c6c38dc703fa03ac00a80191722041c00182af02c614b42788658803332940028c1d0a5100464f689e7004627b400889e7178e27b44f38007001e20042f480310736098401d813b003100464f38007001e200400282170372003416982d9034a02ac2468011003617f444a80c0807700140dc889513da17a44418007007a10541418801042e10a4136855d034225d461380ba806b09b409181a0803b32940028161172900660dc8bc71106072a008c9ed13ce001c00c800f100200340c1800501da105414181b913ca087401e82170036275c1ae801105a62714126815516fe20d41ba80350146079c5008d0d09e6108c21f88c502221f2470d87c70ce619d4297837f1376277a008c9ed13ce001c0dc80110bd20a0c417801d00f200ec0854035828220a2003c0ed0506001445888ab095a029c07a89e505a60b5c0d28d85007a085c23a847b01122f6c03b8225000e136a00cc9e5001e2004006818313da279c07684150506087401e8035138e29c40088019003a36140f8882f0086003c400800d0bfa1ec442187e680872714158824d02aa0d7462783750846330c2ae843f021a15944a487c9033a386c25a403593da279c2f48035178e220a01ac9ed050622d44f689e70bd206e4085401d800a06e440089e7003622541418415003200445388217007a0874076800d03c2046c2218131036e2fcc00e824d04762dfc26d886316bd007612a801d006a136a00ec9e7050627141598c49044a021a00dc283082a006410b803d043a03b4006807f00ee2f6457d824d0e06) (ReplayFast.packedGroup 3 0x140058c2113ca000c4f5800b000a00240138023001a00040088b11000e085c39e89ed005200ac009848d04e638a430a81410dce1b8429e8a890cd60252004c0070016000c4f58005004e00b401189e9001a004458880090016001461040098056002400940078016000c4f58005000d00264f280271c5209ec1d44007984200ba001c01d14822792000c00113d600b44f4800b004e0014011801913da03a403a800313ca002c0138005000227ac0118011001a006401689ed13d203a403a8b0715fa006c38a8007002e01f41b089d71b8a279401f8e24800700944f3400193ca002c01380051596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008008000088080001000000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008008000088080001000000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008008000088080001000000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 156, 175, 183, 187, 207, 219, 231, 234] 0x48008008000088080001000000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

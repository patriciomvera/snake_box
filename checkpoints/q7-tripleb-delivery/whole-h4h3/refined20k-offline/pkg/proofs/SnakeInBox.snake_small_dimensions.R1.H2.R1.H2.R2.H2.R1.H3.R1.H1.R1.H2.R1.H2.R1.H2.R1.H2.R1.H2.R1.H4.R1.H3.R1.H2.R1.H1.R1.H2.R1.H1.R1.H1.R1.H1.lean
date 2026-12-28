import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb6565234)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x139842)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4246)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6d8623e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13065927a)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4f88f)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1448d8)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1dc39857) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbf57723a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4788b) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdc5b1360)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043c871) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14d693524)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14a864))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba56d236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13e675282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xca58d240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b8a7)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x109151) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x128820)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x149e8c516)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1021e43a869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc357f23c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12be50278)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82502)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd1d9c336)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb255d2b8)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1478de)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf05d9256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb8569236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12263d272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x124898)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1418d2)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x79072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x101147) (leaf 0xfedf63ea)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc8589310)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11462126a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe3dc024e)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x148e8a512)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf85e925a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc157b2f4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x129e4c276)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda1ac2684b)) (.fork (leaf 0x11018f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdd5b3364)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x103e003fe)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x122894)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x137e6827e)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d439865) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf45e1258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbd5732e4)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee1cc1b833)) (.fork (leaf 0x10f18d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af24a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3785f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x101dfc260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x116e2626c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe65c5388)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14c691520)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x5702e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xfbdf03de)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc4d82302)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1a224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13e25c0f817)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x107607262)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x123896)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a66d4d8)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4561234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11e635270)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1546a128e)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b826)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12163b272)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x13623c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10614b) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd65a5348)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xfe5f525e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc758730c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2026a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc05792f0)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128e4a276)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbe15c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19222424809)) (.fork (leaf 0x20220438861) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcf597242)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13766727e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13783e)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12c8a8)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x125643274)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12581a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac568ab)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe5dc4250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10a16f) (leaf 0x14be9028a)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x1021e434859) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12ce52278)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf61cc35863)) (.fork (leaf 0x1a224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110e1a432)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x106605262)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd2d9e33a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb355f2bc)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1388c0)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a824)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x15369f28e)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf15db256)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2444688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd85a9248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x109147) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f27c)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c124e)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x106a0b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11e88c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13c848)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x11718f) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13866927e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21dc39857) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf55e3258)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11d80a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x126e46274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e2444788b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13f84e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14ce92522)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5b036)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10c145) (leaf 0xfcdf225c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11f88e)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc4087f)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12789e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x132834)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd4da2246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e4da)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb5563234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11f637270)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xeddd4254)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1488e0)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31853) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1398c2)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc758723e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x130e5a27a)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3545a895)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689288)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10ea1b)) (.fork (leaf 0xfe1dc39837) (leaf 0x14b866))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbfd782ee)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x128649276)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4780f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdcdb224a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043c861) (leaf 0x150870))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xced96242)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c678c7)) (leaf 0x114197)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x14685c)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c828)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac1782b)) (.fork (leaf 0x19a2b44888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13ee76282)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x102a03) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17a2ec568ab)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1288a0)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x14585a)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1021e43a859) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef25c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12c651278)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x16224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x145683286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x105e04406)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf0dda256)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb8d6a236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13d673282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc3585b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x105147) (leaf 0xff5f725e)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe3dc037e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14968b288)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf8dea25a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a64d276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11318f) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x12689c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xda1341680d)) (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd0d9a244)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x137e684ce)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf4de2258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbdd742e6)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x126645274)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x11518d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdbdb024a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762726c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe6dc6250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14ce9228a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102145) (leaf 0xfc5f13e0)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11f80e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d8ca)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee15c1b817)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13ae6e280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb4d62234)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ee36270)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x148860)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12b8a6)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb7d68236)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121e3c272)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124818)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x141852)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x73066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xfedf625e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc7d8830e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x113e2043e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe35bf37c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc0d7a2f2)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b276)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xa213c2684b)) (.fork (leaf 0x10d18f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x122814)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1376674cc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1378be)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x129822)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x14f69728c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf3de0258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbcd722e2)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x125643484)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x142854)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1308b0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe65c5250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x10c16f) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x1021e42c839) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc4581300)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d653278)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x14224446889) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11161b268)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbe15c0f817)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106e06262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123816)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a66d280)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x11a804)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11de34270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a8a4)) (leaf 0x1161bd)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x153ea028e)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf1ddc256)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x13a844)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd8daa248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2402803004003004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10c147) (leaf 0xffdf825e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f4bc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x114e22442)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe45c1380)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1021e43b869) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e8ac)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc2d7e23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13c8c8)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea5cd252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xf21dc39837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11d88a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13b846)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x19e27c4888f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdc5b124a)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x2022043e879) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13666527e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668c5)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x117e2826c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14d69328a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x5d03a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc658523e)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12fe5827a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb5d64234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11fe38270)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1566a5290)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20e41e584a489a7321c1a48c88899b161c2c282d884b31514423425784b2095c2db44cb907e06740ef417d82fa20e225ec68f0d22215225dc6330ed912e631d8846896f2aa40e48aaa83c7078c41f41df83be20fa25ac6c50e5e1c4221cc6c905b110361a4843883d307a441f4269881a2122131c26904c60b42259c4cb1085125e139849689631fc43ee44af865614bc2a9852a895707a444d81e2894b05dc41c44a38d06238c34344a18d261a34187449f8f8e19fa213c427103a20f224dc6ed09350b8e38d871510a90b8617082e305a1126e378830e892f09b4168406780ce163224ac0e501ce0c22247c83d084a01fc0dc4489884a1022243c409090b0b7416d82d087fb1abc1fe448385760b041844481995232e21f7c3ef161911fe1f78b0a88fb0fbc584447b87de2c1a23cc3ef1609035606a8a1e88ef035450e447581aa286a239c0d5143111c606a8a1686bf0d7c508446f86be283a236c35f141911ae1af8a0a88d30d7c504436186c227ca233c36113e111961b089ee88c70d844f6446186c227aa22fc3dd1321116e1ee898e88b30f744c6445787ba262a224c36912dd0ede1db895e888b0edc4ae43bf877e25421efc3bf129d0d8e4a083df06c624ca220c3df125d10de417853c886b20cc2524433905e125a123c831048d08e64168238822320b40884069905a01a2024c831009108de11b8629108910c631c876c885f20dc04084238676035a1fec72f0e0d0b5e16b82d0812b025416843f9862e131435d84be87eb036c41b43f1963e18ec59043ef9602000458143d98b7216ec2de85bf061e1aac3568854871f05cc41c4033906e035c01980dc871b1ae4421405190820a44028829886cf1f1c3ba436193ce0cac4f4435f940a281c08dc839023620f42a3884686bb27d444489f686b728845118221829e20e206aca13065e2852005c00b139a26f2005c3ef01aa0f744c983db130a0f644ba83b712ca08841ae835f06c20d9c1ad800b196e32d447a400b8016240a1adc35b12210d9e1c6891a86c30d9c494435f86c224e21aec35d129108861c7895681ab0f741ed8369076e0efc4d389a9132a265c4c88981130625dc4b8895f12a203541b1835f126224cc49689210442247a06ac9411276035441b43ef935626e21efc3df123a0c4c48f43df86be24821eec987065a26221edc36907b225ca1b4c3db07ba0da41b1835f1286251449e8931126624b4490821f123d0f761df895287b70edc4b043d987b20efc1c7895487b30edc4b143bf9296000c4a643b792b20c5c4ad438f86ba0da44a3435d86c20d7449b436186ce0d844934367871a0d9c48c438d871a0e3c65a8cb311e50e3e0058900871b0d6c487436986ba0d8c49a435d86c20d74492436186ce0d8448b436786ce0da46598cb111e10da600588fe86cf0d6c486436386ba0d7c491435d86c20d7448a436186c20d8c6588caf11dd0d8e00588fc86c30d6c485435f86ba244c1af8361195a32ac4754361801623e21afc35b120d0d761ae835f195e32b4476435f801623ea1aec90906b720c4482400b905a23da004c009117a002a1acc0091176002a1a4c0091172002a1a3c009116e002a1a2c0091162002a003c0091142002a002c00510ca001a197c00510c6001a196c00510c2001a001c00510be001a000c00110ba000a195c00110b6000a18bc00110b2000a189c00110ae000a187c833105e2142184c831105a213a16cc82f10662132168c82d1062212a167c7d300150aae3e8800a854f1d0400542a58c8e001a151c645000d0a3631f800684c318f4003425f8a9a001a12ec54b000d096e2a4800684b3149c00142578a46000a12ac4e9000d094e273800684a312e4003423d896a001a115c4b3000d08a62588006844f12bc0034225890e000a111c485000508862408002843f11fc001421d800e11f4002421b800e11ec0024219800e11dc002420d800e11d40024209800e11cc0024207800611c40004203800611bc00041fb800611b400041f9800611ac00041ed800611a400041d98006119c00041d58012118c00541d38012118400541cb8012117c00541c388b600220dbc457001106d621b8008836710c400441b1885e00220d4c3dd001105c61ed800882c70f640044153868e00220a3c345001104be12f8004825b0974002412b84b60012094c2590009049e12b8004824b0954002412384a60012090c2510009047e1158000823b08a4000410784460002081c2210001040610f800881ff086c00440fd8432002207dc12f000903e6096800481ef04ac00240f582520012079c127000903c6092800481df048c00240cf82420012053c11f0009026608e8004812f040c000409582020002049c0ff0001024607e8000811f03ec000408d81f20002045c0f70001022604c8004810f025c0024085812a0012038c093000901b6048800480c3023c002405d811a001202dc08b00090166044800480af021c002405580ba0012029c05b0009014602b8004809f0154002404d80a6001201ec051000900ce0278004804f01340024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f945f1871d10850cfe19f8836890f21242128486820b0cac0a481190209131e5df8bc10a5217fa261c0010c66184a25fc317098612fa244c317098e12fa031c317013601ec0314367865613da122c847048a0d9a109c21104250b7e42482df0911165627d857907f10796179887705d9078641f81e1112207922c9c83b0b2a230c2c940db81b6037a208c4111091102620488488827104c42445b58b6a20f22d8c5b1107916462c8883a8b1f163c41d45b38b6620f22d7c5af1079184600386108d57000430946a38eaa2112350c775108d1a7e3b788468d3b1db442346998ee6211a22ac35908a9031e06388348bc7178c41f45df8bbe20fa34bc6db108508b6000822c8d231b7442146638cc62102330c66110810dc61b888448d1f0cac082454f865e153a345c31700c5030e0618834818b031441a40c9819220d2148c29110811a0e189802882f305e441c428f851e21021bcc37910890dbe1b7884486eb0dd4422437386e621121bbc377108904c6197813082eb05d441c405f8006017a295c32b0a5506f60de883c837f06fc41e41bb837620f20e0c1c110790a6614c8840852f0a5c420429385262102340c759108919e63ad88448cb7196c420467386b2209a32fc65f108119763ef88488caf1f8c4244009801220aa329c7db109117962f2883e8c9f163441d464d8fca2122324c7e1109118f63ee884881b3036441b40d781ae20da205c40b109117860f2883e83cf079c41f44ab895620fa2eec317097d11962f0883e88bb177441f4459801211721dfc465077e276c4e989d1106a03b441b43bf88b226ec31e8835135626bc1df89950146265a323c27704fa0b42292c849101e160c29246459072045c0c0817c8c8720dc105803f01ad19061a782d081bb037441b45b78b6e24fa22cc4591389106e20d8c7c8c7f106c63d463d88b2271a2b0c56112d505de0bb897a80ab210401a8055052518ee41e8081041606e231ac83b0992188a314c65d1081188e41d85bd0b2113b662c87c918b50b0e5b882c316e50cb619684c90df613b230fcaa90b822aaa307cbbf0de62f02306c033061118264208291024e0a4a303cae704222b92302cab715722aa45558a9d113a2a52301cb710d2a2dca2ffc6f510a90a5614a8840818320d4061887d018117f63e688468bf72104046c29910d20a52045c08d01160e3a023c047106d17de39387068beb210426487250a9b12842a6830e8be702dc22781ea82f705ec41c40cb906a032c43480c689170f2c09c83a488b7124432d4211906e084441c4449907e07bc0f043dd834e069416843db8aba157c16c4369908a0d2c1d6837086c30c4c245435f90761654467859086bb14cc2c64097812e047c16840e1907a150c2dd85b081ab1aec35b82d8819b20dc1fa887701c102e638588e50e0d002e1ae85f301aa0d7c1db8a0306c2116c224800b06d20f6c1ee89e313ca26ac066899513a2259c05c8834819b25bc4c185f5132a27444bb80cd106d17d64c8897f131e26944da89bd13911126224899f135626ca22dc9ab08b626d44e5800b13c917ce1ad8a2c86bb28fc51e85f306ba28ba2f9c3b713fe11bc23b846786b628aa1dbc4670be611644e583b708b626da2f9c9e108b227144de4459876e26ac4d943bf86c6266a1dbc363089226821b1c4590be617d41db83bf0b6e0d8a2fac56112d917ce0bb897c8b6f20dc49d8047127916b6579800715e900165968005165d162e41b8bf1067e2fba283c58b0a0e211462887b3189d162e4208c4f07823142283cc4f077a314220dc50718f2106c63b45078a0e21222c4cc9906b2326a22fcca10012328a22dc449134a117c0bb83db1301112622d85890ac211222c4c17712fd15864b3883b096625a21adca2106b620fc2b08a2287e30fc442341b9837220f22c3c83b0fde161629c858c8ab720e40c2803b094905de4bb808312f105ce5b58b7f17022dc45b98b65115a2d72053c83902e6029c0bb4559861e154e19683088a9b187c331454b8b7a16ec25045498b2620ea1becc3306fa30d2165c2cb0d2a21022a3c6d7108514f62c5883a8a630b3416383088a532efc5e086f91085149642487db11ce1f8a16bc2d305ad106e20d85251089103e20788488a4f212440687da824b0ba409282ee844308842ac883e8a4b200441d452390820a64028884506f20dc409680f5061114862f78835006e0312023c047107102a642283af069a0dc2052c0a501520b4228fc35706aa0b4228ec4830525146e36c88428a331d4c422451798661e0461a45158dee1bec18745138006065c0b8805e877b0ef43d688408a2320fc10281350955143e393873310a9101e36584fb0e0d0fde41e840707ee06e2286caa903a22aaa21cc6cb0871142e41f85510b0a177a284cc7f08563202283cc7718f21fcc4214505911605e2281ca5b14e1037e06f883684af095c41e45018dc2210a0f0c1e1107d13fe1c1885289f31dbc471877289ef14c429544f598c60d1c63244f3912e0782265c83f03fe132a278cc33186a1e243c5830e89df20dc10580e089d7038441b40db906e21d406d4083810620da274cb95174d0d165fd834517f9138664184e089cf20dc10280da89cb16dc41e44e3908e18cc26c44d389a63232270c4d31915137e3bd877910a91376405880510a913663b8884689af)) (q (ReplayFast.packedGroup 6 0x8dc588485f892a031242ec335106d20ce39a87230e6e2f6c39c847d106521462dc885090b722fc33047e5907a16ec3f248598966030a42bc25d0a9118b642b883689370c3c24d862d0dd1215e10280d690a316fc42a406580ca1a2a427c14d03bd010e02180aa82c7058c429484d8c5a1a22425c79f0f522152419c73d181a20b460d8831985630ea417c6390f8e1a22416c6df0b16134c31f846709c211da288c83f03de1442415c5bd061d197e13d827507b918a631488dd0cbd20a626285dc904f16f426a85b2904b146412e86788bc320fc0ef888f0bc1208e42087a310431894128c65b04a2198a310c8450f46188240fc3af0915207642186250ffe146a1e1c3c30749200e401884284a7193c12985488c4321143be862090031024212883c8feb17ac3e785e68fe708dc42145fd8bfa0f2c33f47c18f821e6c3cb461d8c3a130a3f5c841076200dc14841bd837a222c0df47e9834606843a347e58a8616d23c7c19d0f1d1f8e3e0879d0f2d1f860c082cc82bf0564443815e8fbf18243ac81588fa7117446985e2827f04fc16847d1866a028418f44f989f2211a3e7c5550aa20b623e6c49106c11f2e14988a3052d1f2642184c50ffe1b721b3c55106cd1b7642186250db9188642286790d02188429b830e8f7714dc2c747b58c321aaa3d6c5eb0aae179a2a6c54d1081139627288d10b651e5630b84c28f1f02b43aa4781884a10ac329477d8efa1dfc1874775842207fc2f145059072141425247738aae1e943cc46418c36130a1a6c34d0c8102ae01580ab026e1a0a3b8c10d02b90246048808f08111dbe424842508121db60d181a105a11d9e09a813b08b91d8e0f781f70bc51d6e11982d102160d4c0d0868f82321a3a0aac155111a055a3acc181030a0c223abc0b7066a0c7a3aac1ff03de04d40f54035806a06140ad475390921fb431e4751805a0544341474784fe0a0416847458c621aaa3a1c71d1085189e38e8719108220d41d88037052508de11b862710811c8e5e68bb3172e2e7a36ec8430e32146a36dcc1518511b6660a8c2488f730245f3847a8daf2f0c5ea447988f22ed2366cb9b17691b2e5cd8bae8d6b2ddc5c646ad800a2d82309cb4d16c116b65a68b6687e316b41f8460b955e2b12303caaf159517fe2348a988be32a0c54c45b795062a7a229c45314e10c4e1898a4c8b1328cc52645598626291a29fca33148d141e27a86dd178913d623c86db176111e623c86d9173911e623586d7171d11ae22286cd16f11116002860716c50016002844508d611e458b4005800a2d3a222c4ad088a1b2c56e44ad89521ad456344a988e21ab4558447188d2184c54d446988d217fc542446988a616dc539445386b611c452e435b862611a4524431388c20d6c51a4029801e0034189804104c600a2166c2cd0d361a94163855886b317c41ac87230f6a1ff4413442d8c1612b21efc82509510d0e411853e842f208c3dd4215842e0852025c217009509361a1824c849710b4125423b88a608ea089c453022501ae229806a86c70d8c4e083df0b122762230c36308c2141c4e1441b89ea106a36fc6df08351d066188c408e7f30c461f473d985e30fa39dcc0f18411ce66078c1e8e6f2f7c23f4735977a2f42398cbbb17a11cb65de8bce8e532eec5e74725972a2ea2390cb6d17051c5e5b78b828e1f2dbc5c2470d88ea2d621f7cad107dd1be656983ee8deb2a9c55d46f3954a2aea377caa715791bb653c8a8e8dd729ec548400b801629a2371c00b14cd0d8e371836313391b8e4cc89b088bf324422f4477991e117a237cc911929119e6478c94876f0edc5284441876e293a005c3b70016294a1dfc441146d0ede371846708ee11bc1df83b714011b8e2208a3a8dc3110451c445f9926117a269cc8509a5106e639841a8c7f31bc31f44f5989a13d236fcc4b09e9158662485608b17311c2b0447f97da11fa23ecbeb08f90d165f483450b162fd21a2c34518011b765d686db97321b665c586d796ea1b365af8607800a2d2a23acb1d08e911ce58d847288db2c6423643f1962a11aa002c4790c0e001458983f1164500160028b308c0f2cec59e43ef95c60fba231cae108c5115e56f84568b5b2b6c22244798d9611e42d68ad90c0e2ba22d6c5ad15ed1b2e56186b5955a1ab654b8613950217fe53785b794b211c6522846986b628c2230c9d707bd0d6e2c4835b08e211a44fc89d508c10d6e1ad8a248b1326fc283c999135905de4968176890324ac0bb445f8902117c2c48c9e88bf117c65344818902141c2c48c9c8a0f117c65244f589ea31842838c5689eb13d463545618ac2317c2838c548ac313d4634447f88fe162c5fc447f868a301223ec47d0b162fda23ec345180511ee23d858b17e511ee1a28bfe88eb11d423d83f1165511ee0028b3888eb2cec5a2447388e611d41f88b2888eb001459b447396762d0a236c46d08e60fc45934473800a2cd2236cb3b168111ae235846d07e22c92236c005166511ae59d8b3e87df0fbc235860715e111ae2d68afe88c711fc231860715dd118e2d68afc88af11f422b860715d9115e2d68afa888b11ec222860715d511162d68af88883110423a83bf13fa11b2220c35b14510f7e1ef847308d6118c4fd43df86b6289a0bbc45702ee158422283df088216da29dc53b107514a601c883489ef) (q (ReplayFast.packedGroup 6 0x25e62bb852f0aa214aa3e5c7cb1081190635b8640847323d411c406991c601a22c4c6e10b1125de41b807501b9223e2b8888e92eb1fc4324497382e2214a4b8c57b0c7925be11682d092db1894420496b97b611f244fc8490d661fc42b9889e92d314cc29546378d6218dc4a646738ffa19ca1a8c35106a60b4246bc83b11ae193a447c4c5111d259e19b831e92cb07ec0f6856f095d258e294865a8147028c41a486d906e037443680de92c31cdc39c495f813a04dc450495d86b6114c2818881148121be41b80dd10de13aa4adc7c70ee525665e3895791f22f5c1a24955906e011427341bd837a20f22c0c5810afe0b624a9c9470e121c6442147f98ff219ca4a8c46511b6177a4a7cb7105962dca4a6c61b0d55252e3018840915b2dc44568b728daf1b5c23d4949906e0cec02280de928f1af442144a590a60f1c0c384a48823212420588af08212136397884c928b15743c849438f661e5a4a0c0ed1069200e401883a88631f1c21840c7818e20d246bc8d70a7924fe0958308927b20f4549861f153a2aca230c8351356118249dc7191081143642287ef0cf112de28684b710a524e636186c705b1223e36384db0bb918161d5888e83cf2ae43028a931539077e0f3887f03bd1f6e2b987da89ff30cc61a837d09fd24de55485c5155524d60f78158832f21041d6851c832b06540cb8852926701f4345490b813602741684789870a211c1848789121501563048055061124c647b8c1a8f5f17b43d78672925f17a426f492d89fa13ec16c487d81ae21f406c491f907e13f448f492b81061772408c58310221f9a452c2ef114a0bb2494c12303c9247e0fc81d9123e20fa493c7430e1123364668844924b02041774923810220da490c3b11229247e2f587cf0bbd24762bd87f10fcd233635188cd0cf1246e2c1880f0fcd246637d877d122f000c17e8308922b00dc0ab451d9082099c28e4911908611341f98401108e244441d4913892a033211bc617046e0da44204911906e1ae441f857b0fe21f9c407883d122218ec41c4911823220e2487c7f10c9d243601d83089217000c187408d825204ac04649098c6e1aaa483c83902f221b40bd49058bde094a481c7ab0f31240640687e690d321a441a4653821e056a2f7c5eb0bde0562087c10f0a7621122bac0c50066049418440a3814620da152cb5d16f62df43018b490c2509463318251054a0c3a0cfc575033e20f21e1c80f0ca5031641b80e500ee0372061c0c300c203121d3c3a7078523fe0ab80f102b123f607480eb10a522a60978308911705040ab47db9092203c3ed446186c6118445589ba860b210414788a9052d04063a1833f060a1c4207ec10101fa1292419c32f061d13b6276888a877f22ec5218839145e22041df8a4b14bd13de27684f7180e20ca416c4ed10591cde27b873688f7301c27b847a868b13dc1a246e191761b821f8c86107e1001645d886102ee00145b3446d90c211b2239c86108e51c36430870c888322ec22048fb91760efa189c17711760c4a1dbc8bb076d111645d886102ee1112356c1771176218435645ff917605dc2ff4471917605dc23844f582ee218445d84f488d705dc45d886108d62e322acc17711761562256c8bb02ee12b2254c177117612a45624453917605dc229435b917605dc1ad4461917605dc2304363917605dc1b14469917605dc2348a9e8ddb002c37646eb80161baa23cc8bb10c205dc23c46df89da1b7a20dc4ed0835158627685608b1713b42c5473b980e1cea39ccc070e7111f627b847c88ff13dc5f0847e91f3301c60548f7980e303247ac237108523ce3028a7d150d23c63cd87a110a917162e385c5061d0326423830f0efa18bc26c40c78192219c06348dd8c662192348c69711ba1a42360c6bf0d820b6232ec80f0fda1972477c83701420372476c2ff02520c22475c175112605f2473cb71059a2dca17fc2f705fe214a471c4b310752386135827105a1234e41f814d03fe079a467c1771176290c22948cb8e5e1c4a464c5730af620f40cf81ff03d1231e2768c2d11121d0420d858b118b134c31f84e11171230642387c70d3a18cc45ec3db0f2115d62ba883a879f0f2c1e786e38f461e5a005c8bb0dc6002c4408a408017110400548bb93ea22ec4fa810f13ed22ee422853b13ed13b6276884682ef05dc41a486190c2210a45ccc9708bd22de41f809f040a218a3b8c1810ee1144641f809f0a2122c640787e69157274c07689d0851b0a3434c48a7807e20da257c2d90a8a12ba413c8271079010602088a180561a0a44fc849102219223ddc83b0b761eea44bc83b0b7614dc2a447b38f660ef4422425b8c9e096c2c8407380e60192146c28d0d39224620b841490672e945db883290b7216c33147b790821a4c3db488f874e214a427c83f03fe213a446c7f10b21222e6168741105a222661e8c23184d185630a86aa831f29540c78a56910b046c2da4883907616f426484819076163c465859086c726ac1b14177890200e40bb456b94aa15ac52b488194aa062452b487b977e0c0c5e0487986121d6423bc03102bd119e233847690eb29fc543487381be049424a486981ce20da28acbbf0a2a2f0212ac50104aa146a432c6170d55066e13d827505a106660cc819b05a11ede42084930f6e18a2431c83f03de04d40f14861961e) (ReplayFast.packedGroup 6 0x18fc270414785220a540a389728a13105c20c885288c3265423045078a1222e2276c50909d911ee4f9899512b90d164c689f3132a0d120bbc98d132a27cc4c7847b10c205dc45d850717a9231e28488c6919f27cc4ca88ce89ef142427b482d8a1220b235ac98d0d6900164f98995131e0012392c98d0e4913a64c684e88627265418946ad932a27cc35645ff932a27cc2ff4471932a27cc23844f5931a27cc4ca898f09e915664ca8558895b26544f984ac895326544f984a888a726544f9845286c726541b1450393e6140a234c9f3132a11a2376c9f30dd9002e4f9800b14f22a4223cc98d13e626544c7847889a7142426944e18a121382512c98d1721288e4f98a76944327cc53a4a1f931a2e4a50ec3db0f31286e1ed85de9433151434e4a1786be284a50ac849082e1074209482b908e205c31c86a0881721242098899081500be2dd882a805300bc0144a138b22164c40189a4942300bc05a4a0f821e193a29ec10f0a79058e1ba816303670dc40d9837488d7210419187ea836321144248417082606c41bc444593e626344ca84450d6a215c23548c58a12106c4624a0d821e1a8a505c7a50aae1e4a48ac7a310820f043d289148ea7212435c8752941327cc4ca85591102140a503c5f1140b181c22b4a03806e27fa084c1090611280642487ef12e127fe08589fd8776055a49fc9ad108104be09780fb0611014e0438053127d0ce619c845893f721041dd828e92eb212435c897490af22b45ae45098a12211c63f881b19011426284883c8dd727cc53b86ea83cf2a8c0f3425f84be215a4fcc5c1039e20f24fbc13b107127d6085868e93e729ac0cf8a6c91e720f454a8aa111e527c642482d5084a277642489dd081105165e389c8827f051409f49ef8c2627b630583f093d71b2c36b49e99552073455545e18af620fc056813503de232205bc83f040202dc2f049e78402050c0f7809f089a07aa1adc995106e26f4455835a93cb0b6449c86aa935f109431d499788c226564ca80a3132d15f65448a9d135d067e0cf857d107d267e040899e93c71fcc5b449e185a2277e03f82e88cf321143d1867893bb22cc20749db8aee15e416c49d98aba14aa027c04f00a60a52013c04d004e0a52445c02b11151ece17e86f70f65275e08788d693ab2dc42988b72939f2dfc0b98b7116e626c45a8869b126e273622b8ab31591272e5b888eb16e50c2e051874306161c2207bc0f7061127264ab8c16938f20fc10081ef095607a441d819f0961271615982ad0529270e2f8860b07e223de2d686f4855f011c157867e8c47188c47b49c182160dc21a2c98f068a22ec43081770a0e2f6222bc98f08ad0fc64c783f088c7263c23146f9931e1be21f7c98f07dd11164c784448d5b263c356446b931e11aa42fc0470d0920ce41a88ff10bd1ece419830887831ecc1e08840937f20dc04f80ed01b926ee11f822c93731f1c3cb434d869a0eb41d2468385de0bb419f84b90d1113b6611884712fa30ac2768741182e20b46098517187502d605a803f0d0526de179805d05d112c642486b9096126d641b80450c5922e65cf8bb90e6a258439e86df09a622e4270863f0b1630ec615893112d62f2c391860f175521d655b81e70c3e21d212cc42504b220f22a6c837008a0332249c84109421534249862893671d0c19187090d72210a469c5c5107521fe41f88d310fe213a4d8cb710d4a2dca4d7cab514fa17c21d9c3b30f6621024d6c7190e211b6661b8c390a2e304c36c49a9986630d43c5898a934f1fb448049a5821e0dc24d1c7430e321faa067c83d040206fc06781b8817702ec05f829081eb21141b483ad01ea0de24d0c1f70c9d267e10081b889971f1c423414f907e053c265499d80ea21ba4cdc5450a55266627d83da932715cc458499181020cd417445bf907a20242df85b0931f2b5c0fb8ad4876f0edc5218a4a931b2e245c386bd1085262e6198789186926263e38846930f211429c86250a310c7e18f83250642214a46fc841075a08cc1484041828a0102340c8450d46237c3404985907204e41c7457d8afa20ea4c1c1870306214a4c0c8550b7e1fdc2c848d58f2e23543c8445188a205340f54033906e0cd401944f3945e162452f8a611102290429f41e3907e02b40f7883f09e6078a004c815001125fe40785730fde1f9a47bc25b061d1f6e00083dd033221243ed883c913b2f1c5e4860f17561b2a3f0cc370ac11bd65bd82c305491bbe37a86ef15522aac5508a95113a2a4a39dc7190d721c4a39cc0a30bbd14ee29c853b0a6e1f840ad460d906e0b5c19a81250c191cde39b873a88ff11fc39d446d88fe1ce222bc45708d911062208a62876f0edc532473b91ee1cea4bec8f7183911d61a28bc317b111ce239886108ea2d6a47cc47316ad1fce2398b54868b0d1447c447d97ba11f20fbc1f7106902be496883f015e078c10288368cbb1fcc355434f86ae0d3c422865d108d138e31984e311a21a824bdc6b9123910c62188846846f186c11b4041813a01023c7c44f0f1d20062bd88490afa15b440047dd90921fb43ee47958d6e1e523a8c2730ea12596103896492bf00fc4af408d811a2102475c69b0a621a9441946c98d921ed23c4c3870f11077e0ef883e8d231a44421457191d620e2260c5710982133c2ee46298c5221023e9c7d3107d)))) (q (q (ReplayFast.packedGroup 6 0xa7414744bf899e12fa538c83710f212540844a6f8e3224b4384492790fe249c1484a6d855a0acc2fd4a6b8a7e140a534c33f062a1c42533c039006e196a532cb9f1765298e5df8bc114320c0417c8194949301f4174454f823218ea29bc4e718690a262a1877f0a6e16ec2a7428796e2239c14382890302056a51fc5031511284e09282e9048f12e412349ef8c5e0f6a4e5c5030be126de5df8bc110f6084a3d9cc23108e2114608851710611496227852487af1ad40f9895687a327bc35a42158c160fc430989cb0d69084e37d87b2838717c44f641a98c4a19e207fc1c3131206a407f83d1042608541eb483197562e9441848a9984e2e7c60b8bb312b121ae5648456909b0bcc4db88a88487090c17440cf8102033a418cbb70e6a1c8c4b0896b0e7a24c461588159876162c46248098102190a14bc29710811926121822c8533211c46888150c910a5e14c886b052d1eb61e087968c931e8442388f109be202434c44ad895a0fc2058c0b100fa035a294c47d0e7a24c4418882c8a470d4c1a888e11421139e1c2838706110fae3e386e2873724b41fe43718e86294212bc69b109907ce5d08bb3172e2272046c83507260e241cc839b072e26244238649149220e41e283c9011a1c6446e81f3011a29244c4890283e720ec41b895f03e620dc46e82d501420cd43e88257134e1f241ed4257817e29344c980bb107907ce4d68a510e120cfc3938733014613ec27e892d07b6276c19589a70f32121442287a70f3a07cc41e89930a8a266c42881b1021e0dc420c88fd10da020c12b85bf0bf2143a0f9c845106e0204105842510da15d407480eb021a14241b840bf908a0b5441b87d1064a0c8419a80a112be06c451f898311fa07f40f9815d10da03143b88879021601f44dd82d0817720dc040820b084a21b42ba80bf017a23fa046c83914920f241e28649108e20d41c9838907320e6c1cb8841011a20f441b809d146e0fac1cb8399106a19244208837146e20e4046883d071217ec1e58a49108e262453189891492211c41c83cb0ee621142ab8397073220d43248841106e28dc046883d07920f141c98389067e1c9c399883b0ada17ac4b280bb09ce24b43cc879f0f52138c42885931426043c29a84c906e20dd40d984190f1223f408444e7906e20ec2b685eb01761dcc42285570bf6210438487ad146a1d0c1088291018a14a429188030832105c31a88fd11d621b42738083008e16541b086850c6612ba531c711017213ec27e883b0ada17ac257862b0c66130c34486d50da61a9431143eb8fd6268c01b832706521c2441d899305922114531841107d606c44c18751028d298e20b850914bb260c3a8c1f302b11a3e2f485ed0bde21541a48982859315b427d864107b624b40e3c54512d1042603b886c8177028c04f8a34811b20d41c483990bf6210441c8649073610943a888370102082c05d88351072210452488470c920f141e4883b0ea220dc04e820b07120e642fd8393073626242ab85eb0ee6211408485eb0aae20dc1058081084a0f2c1e483c507260e241cc839b13120cfc397887d02de023406280a3013e28c451a856d0371042638880b90e86028c0e38331059212e4319892d065625e44b28485023604244d742c9855e0334074850901ca148a0e3c837041602042fd83cb07920f1443e80c502de0abc31c808c81771fac4d1803702020c2c38880bb10d9042611681a305a1023641b820b010221f401d8047108a210404e84250bf6023425c81230d0a0c2416480f50832105c42988fd038e21b40e280a314610236422842505d20bac24283eb011a04243474751873211aa04ec03f013a1d4245cc5910b1e07dc45c49038aae240a3aec6250f461d7252dc1fd07e9126624c88448a8314b42a089d88c4306844fa44998ffe18821efc3df09310fae1f58485011e0dc24c9c7f1132502ee05d8a5294b3020443e4a53906e0cfc39780dd092a014c09182ea817702ec47f4a518e5e1c42527c7190e252936406891c949320d41cb8839116e20da3aec5370eb9291e30986b4948b185c4844a41813e20da51fc2d5066a06c418f42a385aa0c8c3ab42618546098426c487f90820c8c14846498c9225c441d4649909220ec3f88649033e18f2324c835072e211c41d88490fe2192441e887f107128f643e883692e321243f889708b0b20ec3ff858494770fc430589f9955227e455541ed83da22ea51cc83f0aae15ec2ef417782ee13d45d5860f0dad119e6118c190db2309c233462b8c56185251bc2d506461f42233cc3d08cd283e1bc83751006283a51ac83f0aae177a519c8fd019928c60cf819d0bbd2636468898c9123048c448435d8ffe0d72218c431108d28b61ed89a68e8b186c3a24a2b8c361d1248bc73d1262245a514c5611189289e4fc8308943321ec18489f3977e0bf45e049a78f461e624cac6b3134d263e26f86a0931b086410d84f892e7143c38949179856305c3f0cc3b184e1f844624515977e2f0443d89170a29224609582ea8c5f186c31986aa89f3211c3be86a109f218bc2a1830e8863205c21846498ae6203c324441f883e22424aec6ad0d691e163c2878710a922ee4238a1905b122e6087815c8c7f1a6c18744e1972e05da122c4b9108e1364468824488cf158420d863f09a6138423346d9908e308c61386d890c3) (q (ReplayFast.packedGroup 6 0xd0e040820b10f90b2641e8425106a26240ce8a41106e267c04087910bb620e405c816f067e18b210cc2c913121e42064c21d0432086c06442c993ee212407f883d107e067441a81ef148207a40ff8838858730ac4638741182e304c28b881481ff211c41d899301fe26243c8425d92d624c446340ff9312211c42080ff106a0b0c2fb8c6d1356122455f8b5d169228bc47d83b7144629f4545846109e6288454381e7159a118c3f9883b16d229ac2db89cf143e1bac37786f90e1a1c3c392861f15662b2422b8b5116ca0b241dd8a5f006e14a419189fb0abe15742b684f70e06172c49686330c56138c34482af0cfe1a9401784350b26129c087825d068610da27bc2c3106a21044c480ff18da26ac2448abf0bee2d745a48a2f11f60edc5118a7d151611842798a21150e079c56684630fe620ec5b48a6b0b6e273c50f86eb0dde1be4386870f0e4a187c5598ac908ae2d445b282c90776297c188831b063a211c01b8529182609c419189fb1072220452189f7109215b45d58c43106e26f445584710c160fc447b8613144a2e945db87350e4611b43a885e3042203143fe84c9098a230c47583db16e61ad42718b9704be13da3fec83b0ada178c2fc83bb1072211c41883db134a130c50b859113161fdc3fe86d312e520c641d856d062e16541a8859b142d1d4641b83bb03ee17bc4ff816b02da02c4470452993ee20ec3ff89ef0f2e0c5c262874f11c2235c0fb8a02859320e44408a43107615b44238a7d1756211460887ff13de13143dd88470a2e15b430f8b49184628bc62182c90f2e12fc41b89bd078211244558a5f16f611c418d8a250c162e941f88bb70c261cd439186b508da07cc29445f7908220d41618323131200dc14e83c10f2d0b0e5a48a2f11f60edc5118a7d151611842798a21150e079c2448abf159a118c3f986eb0dde1be438689ab106a31b441d80ff0c3e262416185f70586210441a83bb14d917de5ae8b69106e26f438788ab08f616dc55989cf1592287c22b872516a21e444de8bd31076187c5a488411846211c53e8bab145e310c41c8a43110211c430583f111ee184c5128ba5176e1cd4391896b08fe17dc1ebcc13106224c46198c35118e1e2c1c38c1711ce0f5a2fbc83b0ada1ffc3e089ef0f2e0b2426287a10e9e02e42fb858f0e662142292c1830ea10b0e5a48a2f11f60edc5118a7d151611842798a21150e079c2448abf159a118c3f986eb0dde1be43868859169228bc47d83b7144629f4545846109e6288454381e709122afc56684630fe61bac37786f90e1a210416187170a4921665ae8b690e1e14965e98b49145e23ec1db8a2314fa2a2c23084f314422a1c0f38489157e2b3423187f3106a26ac636883b0c3e310c41c8a4314d622042db8837137a2acc4558ac908e2115c3058b5107e205cc47b8a1f151d12264208835006e212441d80ff108e26240f78489064614940568859153220ec3ff879713ae1e4254cc8450776297c138826b07ba2a6c3c8448981fe262424485db0f21122624480ff131217343c8448981fe2104423898915321c2405c833f0f2220ec41a81ef148200dc3a18859106e27dc41c89fd02be0814087816d11ae21f436980830986122254cc0ff106a07bc4208037107615b44228709148217dc05c87c10e361d0c399885915312a6e4fb883902be05ac0f549d783de27dc2e689d712292a66428835e952f30cc61a8787055621524e1c37f06f1269642385df0bc60f6c2ce85990975262e4fb88470a461e5c18b82ab09c60f6a44dc047086903fe423883b132603fa431c5450a5625a44d240ff931203fc3c841458a0e2e7c3918c33186a2ecc4b583870f1624c428a8145118d18fe0fb88d6838f15bc0e3436f86ea22cc1b744f798462eac0f986cb08fa13b44988475185621ec3a0898b187620b207fc84901fe20d4288883888932dc45b989b10c7d03fe42084f7109220fc224819d13ee20d401b81ef02be03fc41f88351092226c41c8a4110c513de424883f0892226c0d281a7108220dc27b88e1146e20d227bcac1107629f4424883f033a2a4c44d8c6d175611842798a21150e24f4564845709ed23de5a488f7108113de5a48a2f11f60edc3758a2315161bbc1f7870d0c3e2a8455b8acd08c61fcc5a88b6b0e1e05cc50f8725108e211428b8c111082308c6218bd309ee289453589c28957239c523444993ee12ac41f8849089e112441a40ff82d603fa548c10d02c51bd63c587888957210437a89f7109220fc41a803703de057c52084aa8deb2f4c4fb8c6d169228bc47d83b70dd6288c53e8a8b0dde2b041f7870d1076187c4208c43106e26f41b184f314422a1c0f38acd08c61fcc41a89ab138e22ac23d8a93127a17c4564860b08ae0fc45a885ad02e62dac37a8a1f0e1e2a3e51287250f65271e41f809f138d2a1641c8a43110211c2535ca2f1072290c4408a6a895712ac0b5883893fb07bc4fe42a5944a22b41524449907e02b42244a8396ca29da540c0a1106d28ce519883694ff028c0ee845c94f71c643844a49866a292253ccbbf17820be4180885293fb00dc4fe4581959a118a109c303042512262af855d07b624b42c084890e121d0c0604a5f908200dc43f49e194be288214ec29d05210b5e16b89e093bf0b744ef4a7796f6289253ac037126929ce105842e853b) (ReplayFast.packedGroup 6 0x2382213c83d0ffe0c5c41488e1106e020c08c820b03721634213874b0d4104ce09b813305a112a625483f08bc320f421281be8bbb1e442e4c63707b516ee09b8a108a6f14dc619457d908200dc4c489c507821e5a268c4d11051154e5598a0483c307842be4523908a1e8c31285188a07211c2818849009a203441d87f10c99140e41c88350a2220da27bc72f105d13ce4c487908913291416c44558a0616da217ca7d09510fde38c871087ab0574433815a87a70efc51043b9807218a21c3c4f314410c965be8a24853708442f24297892a21b209ec1ef027a280a0f0c29715650656191829a82c720e45218881088902ce059884481ff0564329863e81670de44438372805302cc01440bb8e2a1c9c3884093832a0c22026c83b03c225c407f8093106a058c4c48847009a078446e82d5084a20dc4c8808101420cd437188450f22250c45e89f710720c5c05d86430fa20d4408e84f705a10c3641b80810432011c159c2e90aea12e419784a10d09066e08e82e8817f0ee420c819a812728bc47d83b70dd6288c53e8a8b0dde2a4c550883b107a187c55b86f9137a0d8c2798a21150e24f4567846308e620d441b88ab01fe028419a88391102211c4c98c6d131201340f081630dc6304c4228c430f221e5c4fb8a4314d60f042f8860708ae23e40498989009a058c41a80ff03c21e5c1e0879113ee211c41d89930dc621141e683c710e202fc41b80a1066a0b5445980ab062e01f41c3886d0972292420e819b11f902fe15980be81272d7430188dd16d21c5c1ed8b7f143e1c9404984c5062e20dc05083350ada187c611884717560d44291803f168e2d445b28b7b144a2e945db87350e4611b41868abf0c160fc430986b503e611f44988c2b0e8213ec2ca882d097e020c61d84f110da30cc61a820d0649024e049883b098a20dc2b688450bb6173410284bf0bba285c50780c50b7616842cf83d281272afc30583f116a62d945bd8a2501261ad44d586ac81272e945d58bb70e6a211c3718c130e4611b441d879111ba0f6c26287970f4e0f044c98c6d0ada308c62181f308fa24c461587410e3213ec38987270e6620b40498c3b142e17a454b432581ca1e22186c62d0bb624aa0fac20503d5066e19281f508a902ae1a98351033602aa15bc13313e906de42280e901d62a4424a416383c20134423883b13121e442af816311ba276a0b1c0ff107607844b88847009a20e421e82d513121e440db8835056e1e0441b8335014202044c8820b01ba190c25c857501d203ac1c3831707d6250c422810d06a2058a15bc04d1312078441d88470f2220f43cb879d0f4e1c6418685d10b9217e4300871311ba1c9c1ed84c5056d0c3607f8835106e028419a883b009a078442389711312113c41e8839087a06dc46e883b0f220f6c26288370f2e1e743d383c10aba27dc38c892d0b2a1c4c2f180830e4e1ccc2f4886d0126215407583490fee260c45c41e1906a20fc0f780ff015a20ec186819f03c220fc22788490bc220e20f0c1e110710c3641a883f01fe20ec1868839116e20da1e9c7890d310e1e43283da851b00bc2ce859905190c36227863d0fe22122156c81b101e0ab215bc98110750ab642482d513b903fe0268847131203fc4a28a7b11ba24b214eca73106d0a5e30f8a9482e330cc61a84f1070e0e142a940ff931205c43c8883713ee03fa0b8c847106e20ec41e8993109220d4288883881ff271c41a40938f2e1f8c3d38850809b0a5c0268335106d013641d884101fe20f40b880930af61e0441a829712e20a7401b8323051e26243c88839055a27dc02642ad93ee00dc2f7816d02d6086419a8836853b211c1e089b8852f210441a8037108e024c07f883d107605c42bd878112e21fc44c4883710721e5c4a2879104160f044fb855f053a0acc15b82ad052e0c2c217429d853a0a3c186804d067e101c38882d9098618cc36a82af0d12096c32282cc809b20dc41e820b010220ec10c804d02da05bc0ad865307ee06ec2c9812501e6289a186c8370416172c2f780b902da0cfc10c429d906e20f410580810616040405d821902de0fda126c343106d086652c883683d32aa45558173839a289a0b8c83f012620ec3f880ff107a20e409a81ff02e620f441f81ff026a06740b841738c7a067c0b8c83503de29040f4409381fe20f44208989109210940b982d5106a00dc1918093077627ec52f829d02e209c41358097036e0c341e983d5049a284c03f88e106a214a441c4093908e21140b98835043203fc41d89890f2227dc4f78839062e210401b884905aa20f421289890b2a1e5c04183c114be09c4135831b11c21dbc04881a1012612240ad45298266188227bc79113ee188441c44b793de1e42244c16b037110de10580d6812f212416a89f10ede068c04b43d787e212dc30542c99092067422789dc82e726243c88b49145e23ec1db86eb144629f454586ef108e03fc424821905922afc1f7870d108220f441a803717a631b454a8c231756310c4fb883914860efc4408a2111e62b3423187f31356118441b89bd14d622ac040820b095215f41f88ac908ae2d440b98b6b11ee287c3878a250e4a2e943d98bb707761cd43918a6d12d62d7423f861307ae20dc41c855f0aba20ec4c487ff0c821e5c4f7892d13b61d3c26280b90c9e0cfc2f7816d10f9))) (q (ReplayFast.packedGroup 6 0x1ad453b8ba1028212dc5dc89570e6a1c8c60b896112d6309c4988c2b0e82222423388c50ac230dc6198c350f16145436b8b970d9520b641c8893072620d401b83750796180c5ae883d1076187c5498a2f11f60edc53e8a8b15422adc00586f3110226ac4cb858913c22a1c49e846308e61c8441b88ab137a11ec2f88a0511f22da45bf84d10732257c409808d0d5e2eac5e98c13102a31b461188470df22afc0e18b5316ca29dc25b8bb70e6a1c8c4b0896b126230ac3a08a430d5a1ad40a08957182e309c44488c50ac230dc6198c350f1614540a0895708ce1b5c5cb86ca8e1b2d1c5a88b6514ee12dc5db87350e4625844b5893118561d0441681ef0df2081404f8771045a12e411f849514e21c34066482d8c062d7441d8a7d110228bc4cb858913c22a1c49e883d0c3e2a4c23d85f1140a2d445b28a770d5e2eac55f81c30ea205044ab846714861382415c9890d6e1aec516481b906e29d4102809f103305b40664189831217ba40ac6b90119204e41e883b10921fc43de88471092160c407865686b720d44d5835a8ae715cc45848118032005c00d8878900f2dfc26847f793da187c41d47e3811a036a2ffc83b0bfe1f8a3dec8390f7a15f435c88490fee20d23fec60316911fde28888368fc7187c4f647bd907220d445b88368f77057c32989a08f67113435c88488f1325b432d478584ea1922334c6690cc51d465ae8603148d1d3e23588348e9709bc51b472b82822722237ca871279070e54981c31079117e237845e8e4b01dc06f4415884a121420a470d867e011c2fe46f987ba07d2228c27f063a0f742284375908a04341ba80f902b51bae4548c3688ef2864531847684ab0b5412a46a588c611ca0cac03703290bf625c86391321095619a862884a30954128850081270bf404941f5813e07d234cc0a112cd1a0e47c8b6880c7068c031463f8fda204231bc7b505b118ae3f6891a8c53109449246218a6614622a7c83d084a06842a7461b8ada00bc2c946138b6e0782060c8970f7607dc47180c08c1724b4303c61b121111ae420826f08d517de2b6802f0b2d17ce329864e8bbb211c4c680c88bab10944ef45bb927a21aa0fac1ef026a07d22c6c3630a7d15fe5bf84b286bb0f742f94325907615dc1ae42f994ee0c944d88613126e27b20e1c83b14fa187c0e1409386060be4049457d872e036a279cb4709e505ae39789ac816702cc4224159906e056447f898302d605b420e80cd092a014c4944579908e205c31c869c8a87107447e45418c8224b229dcbb9179514a64af896e8a0724b414344f5810221b2279c5ad0c0629da0e7c1cf061113b63a283da89c715dc2a044738df211ca1f7c3ef08e5136e37c870c89a70fbc386446f89a611ba268ca1f0e4912de50f8ba48967287c5d144418882288a1dbc3b71445118e567846289132984510442b908e206c215883c88c320ec34584b3111a210a151c44f0545115e4528682816302c441b443d8f8e240a218c6b1145510be4d7883c885b06744f343bf89c6211a0d5c19f03550d4e1a98528817f10f405f41f38afe15141b34049808e0122088c10f022105060f98842825f02240974029828200a206dc04d1312211c28180db085a0efa1f8c03100bf039c0c2803b00bd0e0621783f086ff0dfc1c08494885b13f427d894509110efe06d828700990dbe1b78844850f1c6446541b7906e23f452d8852816703a407588fd036e14241bf80b284af1e1461a41c1892a0fd20b3c1f703de177a06dc0db0a0625c441d40db8a0620d42be8841006e0a1c41c8847009a2624216832309e627dc2ea85d10f2e0f0443f828f01b6210441a8037131201344238503050e15f42168323107213cc2ea85cb10761e5c1e0828f10fe27dc31c84b70ffe1f043d08317098a164432788e10e9614ec329882b0d4220bc0b58167107a206440988070e56068442a85c30381036e42280db108209ac1388989108e20ec52688170862150c18d8097104e1cbc12b83be81b720f405186390e5e0c4441782af106e0b1c06d820b0c8a1252216c63914a21cbc27e84fb0e361e5c2ee882f0cfe0f04216443584e216ea216c2cf008e08f43dc8435085a1ef21aec35d1075109e423854508610a1e41a804d0a060ff441d82870ada20f44208037131215e43cb83c110fe211c25b842710890efe18786a5105d0a1e026850307fa210441a8037131220e42be8287107a1e5c1e0887f04d609c4191828f1076211c526879113ee0efc422831b012d109e1fe884104d609c4423883b149a0c6c04b43bf93121e5c1e0883d10760ff419188470c721774262882909a2109c41b808303ee17bc050820b018605b447580d7067e20ba143c989009a140c41a8841006e15f441d84db182621141fe8797078221fc1358271108e10c42a1861f169228bc47d83b70dd6288c1df8a21151a1bbc53e8a8703ce1be43868a4d18da2d7452188391102183c621879113ee0a1c22780ad03de0f7454d4287957e2b344d5846108c629ac41b89bd0fe616dc455847116d2273c55986070c161c3c50f845707e21c945a888f70c2628945d2872d050e1ad45d08bb917960c6c23684ed012e2a4a276c60f08f22f1c23e84ed08ea2e5c27a428791ce043414344db908e18e431b84db0abe1e4226dc847102e22ec26d8828884f20f418b84270342) (q (ReplayFast.packedGroup 6 0x14240fe88fd01fa120c07c818b02fe0dba07ec05701fa032a045c837013a01141e5837306d2088404582d0813303bc04c836e844320dc24a830900de21ba096c83b0bd60b4c41b812d0146027c48f8534825b20ec2f582d3106e01141d5862b01620f2c2fb812d0bee20ec2f5862b069602c4110829c825b155c0ac829b025a03a407580d10e1a029c12082b902560b1417984210a1104b641b804506960f2c0ac829b01d203ac0688373092a10f412082b9025604b41798379083a108430240a7906e01141e580a68e1b1abc0b5437381f20dcc078817f813205fa14ec837008a192414e45f7867620da29ac5df0aa20354386443d8d5e05aa07cc0f901de05fa169c43d106e18ac2ab8337107617ac1a5804501620b4c14e443d8c560d2c22583cb074a0eb4420843d108d0566316815887eb14d42fb435d840a0d7214dc837008a255414d83f48757155c1d5470d8e321c221d5c62b01620f2c41d85eb0e9e11342f285df106e20d402281390d7a0eac1e5883b0bd61d3c2268837008a179409c86bd0896177c48f870c875721041d685fb12d20aec496800107551c361b380d50e1a24b23a7c62b0696207a386c7190f6a19dc38846bd84221af234cc9eb08cd18ae423895b10890b4e169878487531ae431542bf87520afc2fd42e186460b8434c46ad808a0cec356404180820b4237ec4c50b091a5642888848cd3099c49d87108b7f2084420454b8a6a186a294c54512f11466424857b0961141e42287b1130d02c605888490d7220ec23dc8490af61fc431e43a79846141a0c6c18d0611056614d80d68163155c41a857d107617ac058810704f2099c4208835107a15b41e58837008a0cec14e88f50e321c141ac83a7013e26d404188470a9619b40ac85d301710e9e41b833b107a15b42f585e5042217e43008a3d071e020c08d88470b7e12f214ec83706ca1394108807d147902c62ab83cb106e011419d829d074e049c058844d10760eac2b6883d0afa20d21d5c837067601142f583cb0bca077441a8211147a01f427280a6874f23d40818233074d0a76422855710760a742b6883d0afa20d214ec837008a02c4226883b0bd6177c0ee829d107a211c0e3854086671e7c3cc40b1907623d4058834b108a1ffc29c87a50a3102c6058883b11ea0ccc42383ab02a2052423d8485100111ee41b833b008a155c2f58365042211ec03e8a3d106911ee0a888f5079613942948103074d0eae47a83cb074a0ecc45188410e3220d4334857d107a259438643a790821c6434a4365829a1792199c74f107502c641d88f501620d2c42287ff0a721e9428c40b186660b5441d88f5079620dc022878b108e0d9416a88010bd6053451a8149029a20dc022855706661bf42f28835042228dc058847a86cb0e9c1d283b30756228c1b288350afa1a64050883d0642259422d8993142a104c21081b68f171d3c41d4777874a053451a474f908a1e943ff85390a311ce62bd89948e6b13ec447470d88b61aac53d44e582a2139234ac84105721a54382c85b10811af608d838e8cc317ac2f241fd906e23f442981fd10dd11ee420804511ea0f2c19b866102061ab445f847a8cc3210416887ab02a2258c05a447b90820f2c23d86608d6b22044f046ab89fa24b406a86aa8afb20dc022820b0af91ab635688408cf717e42f245b1908e19ec33b83748b5f16bc2d888db10791ab615c86950cc51a8621088528c27137c3bb445b9082239422d80d48673108419c45fd8bd6276c2ef41c18762122a053c837014e0702093c121024e0ae22e6c83701ca26722bec83706760862294c233069a13960a482d088f7011419b8695057110263d18a1c873329f4543861310750e4e41b80e512ed0e2641b80a1106e082c04083350ae907760ee873886932acc231432787821e5a059c0b306920e5c4c483270f790dd635088d109b10d262be80b2865317040ac43278d6e1aec45e431f8b9a1e420eac7a30f2d072e2ed879083871adc35d83db0f2106c635b86bb02bb0f6c3c8415989ca20f2059c7e3016626243de86b70d760f6c3c840b3871202cc3a781b1108a02cc420881513121ef441e883b0ada204c04686bd1072211c1e488930d5e1adc35d8835006e0e4c1cc83db02ba17ec0e381cb03aa0d2420e8799125a10243cd87a10172059c28781590bd217e40ed85e2836302cc409834b1072205404686bd142a057642083c9078a224c1cc88350fd600dc193832914ba214a059c08d0f7a20ac4228393102a20ec04686bd0362070c41a883907320e4c3de883d0ada204c04686bd0d6e1aec380870507b6059c54080bf07920f144498837066a1f44059886d063e0c8403e8183036e0574023810b0bfa12e429441c3982620e41e5860316ba20f441d861f152628bc47d83b714fa2a2c5508ab700161bcc44089ab132e16244f08a87127a118c2398721106a0e641c9881518da204c04686bd1846224c5e986af175620dc4de88ab12be11ec2f88a0511f22da45bf84d10e1a20e41e5860316ba20f441d861f152628bc47d83b714fa2a2c5508ab700161bcc44089ab132e16244f08a87127a118c2398721106a20dc45589bd08f617c450288f916d22dfc268808d0d5e2eac5e98c1307320e4c40a8c6d0d7a308c4238893006e0dd4416822d047e125440d8abf0386290c5a986ad16ca) (ReplayFast.packedGroup 6 0x20f2054c4430876112c226883f08020fcc1ff800700e606d442388430d72032c384871910820ec441a80370272027404988450fe202a411a803711ea20fc2bd8317126601944718759060217bc48f850b04bd02a63ad82d31079024e47a883510861fc435c83a9107a18ec0bf811912160b44031806511c61a5c05487590126073a065c44b00e623d441a88430fe21ae442381b5089a20fc2bd800707fe0fcc20080a3057220dc48d8207065625ec41e880b107204e431d834102360cfc4bc89ad10820ec401b809d05a2018c03288e30a361c6c38a8301108a032c4978324860308d43ac87ba85cf011c33f42b989fa13ec12fc2d90872130a0e7c12103c906d6226883f0af6211c36289010fe2210a049c30101250106323804080df04e415c406580de01920b5c845075e2704422415990e620da0abc83701ca1c920a9c07d0d1501ce226883f10861ae43f880731236211a039c44b1072210c35c8073106a268c38484b501460ffc1f9840114d20d02039c837106a001c039890b122101ce0a9844b10861ae4226883f106e0e5441a87f1107204e42bd83ff07e6100403988430d72113441f87f11236211a039c83d0c7605fc1058119108e156c0ab8841006e125c18280730612048c095890103c9055e38c816b14d20d020a9c44b10861ae4226883f106a1fc441c83ff07e610043a1830b020212d41a0891b108d001e0038842815315ec2f7864f0b0e194a027c7ef0d8a2402013c83f0bd217e42f140079076013c01388f50d7220d401b844d107e08cc42287ed045e041c081800107fe0fcc200843b0886056438d87150c4e02a441c8139000e15ec49685330fce055c4ec4007908e20e441f857b0fda1ae44ca83a90ef220f43f384dd000e17a43ba883703ca05fc040815300a606f404481b50612214c01d85130ab502a641a8037108a1fb41d8800101510566226883f08961ae400081590d72009c0278233108a1fb447a8501020614cc35188370fda113441f857b0d721f9c37383ff07e610040f28303039e0ea442341cf908e24640bf883882b324b438441578eca211a065c845125a14cc35140a9907e15ec4228a0d07461a8c466850d02ae14cc3c681f7125a177a027c3ff004e040c02783f3089a20fc42087190d7220dc41d87f114d20ba4040883d1236211a027c44b087a2102013c44b0d720ffc1f98401089a20fc41d87f1106a009c38c843d0e1229a40518365108d009e225844d107e1ae441a883b0af61fc400a800100260fa41f984011082125c4d18709108e24b441b891b0152113441f86b9106a00540098841092e20dc41d87f1108e246c41e8081006e0ec4148830b019620e4027802709dd032e226883f116a112c20083ff106a097c41d857b075220f43f686b9002a000400983f301961ae4226883f123a0ea441e83ff07e6100438c883714d202043148159107206f404482e681972104065849703ee268c4dd8709125a20dc2998839010215240bf81cf0379032e41a883d002a004c42084970fd626ec1858837107202040bf81bd0612125406540a98152043c41c863b023627621b2c91b10720d0641b883d0102082c0bf857485cf05fc18440cb80da032a12fc7391075094e129825f061d02c605886a707b10b4e35c857280e301c402b82ee80b3021c02c82ee858b1b8441c8a4314961ad215fca8711e62a8c43a42bd8e5e18e433f42b9875e1dc20d4c1a91089030e41a8841006e030c3ef41e1932e1b8452589e1151211a40f0883a854330ec14ec58b11890a6e42486b90c7909f64718690821320dc072810884ef2a54254425784ae30ca03dc83700f610da110c837137a22ac2ac41fd968e1d420c7c8430d761f220c6c2ed09721f1c26c418b94aa295c41c818f031903ee04180d681df03ec07781ba82ff20f408b863a82eb21242c183c282b3203c215883d010204920a8c8490d8a149a0a4c6850c96130a09fc2ef067e19fa096c3bd075e26e207cc71b0ff1029e09f83b10749022e41d812d0116099c41d8279108220d438c80f90afa20f438485eb0cd215b405386170cda1c12096c8490d7211ea07ec7f1123503e641a80f901161aec35b87cf107620d42f5827704fa15b4053813912a2179c22683dd106e084404f81ef03d503e641e857c814f03e441b804509f6028c3e7892d02b20cac05340f9867620da058c8510d520f62053c07d0c8d022e045884910761ae423d4099899a1e02045c835011620ec2b6857d1079022e41a8837107617ac04580a3013e28d2045c55701f2026441d85eb075618ac1a580b10796022c07c8099107617ac1698837008a1eac053833b106d029e0ac829b01a203f4053408b90820eb42fd83a505760b0422683e5123e177c2f280f509f60844184808b0b9a000441e84af108d03f638c80450796254c17382b905761ab430b892d11420cac24240f9813205440a48484813320ec2f5862b06960f2c0968841075a155c04c80a303ba1dda04cc12d108202c431583ad0bf60b0415d83cb0696155c15f883b0bd620dc02283ab01f204b442080b10c560eb42fd834b0aae0afc41d85eb07560d94108829d057a0b0415d83ad106e01141a583cb06820a8411684e5044203d4284818b013205d207cc3a50886113421d85e5042203e41b9808b092a08b4150829a81f30af441b8045082e))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec3ff88970c6a0ec442084a1075e211431283b30e32198a127c1ef0bb2176c4cd81c70a52043c42283af1115092e41d8519108505860c0810d02c1092641b807305a204dc24a424790821c643c44137907204dc105803f0c8908ee246849d06c1009601288e684731f1c3c8422583f2076410cc7c71179078e53b82f90d362dc20e7c211040a012a0e1c5550f99070620e86a0833304340c083d483172124360897082eb22ac41b415b888229541db88fb145e225452b414f908a0ef43dc4039906a00e4219406180c221020a4c56f10c504be13282e0823f1abc30540fb8502114206dc453039d035e30d883a81531ffc3ae4097815220da048c6af050d01fe13381c080e30ec4193406b8d622912034c6b314990196424865711d218f2025c325107d012604d80648087084407d403384f6010a018c6bf11b90096010801d0315004618e831b107200c4019884900e200c403f8011063600cc4f88845012e2104138831904d61dbc0188a0b10862124212826510720c44183831d078201240188011063600cc4f8884510861abc012831709da1e443e38846804b20e404b884104e209ac008831b006627c442283190ede00c41328843106a20ec35787451092109418888e1004a0cac0488847125a24543e382bd03ee1e44023822513b61dd410c404980920c5c2ea84b9013226243c8404991c200940488847006a1f1c320879103860f6c02480830b2a20ea024c83902320bbc0928a130492093c11d806b009608e406d806900921d6404380c680ff1e5c3e3884680e301fc3e388468093241c024817880d301c403440b7806e055204cc55f07b6157406a894c80ff053c3c8403380220c6c41b80b7108e0c74188883900fe0c6418d80310022025c42082650132211401988370416047c0cc80850102035c02387c705fa005415e8791093e0eec177812513ee1c0409783090eb204340bf815b02ea0a2c1b7411f908e1f1c4a287910abe10e43c0857b1075026608f842b084a211c3e389b9128a1e442af8439013219343a684c2823f20e441b820b0102035c023807f0066047c3e38846823f1e442ae855f0872211c15e8059024a0c240bf897f1075025e008803110720c4418d8319063a20dc040820b01ae011c0228097016e047c41b88470f8e26e44a287910abe10e404c83c30291047e12388390062004441b831d06220c6c05b83190332092c423811f006220dc41c831d0622082c04080d7008a011c13e83190f8e0bf44dc82bd0d0a1944174812503c60a0a125c83700fe082c04080d7008a0adc023827d010a211c3e382fd1372251415e867f0d0a1e44325860d0e021c0c34686930abe130c197817f061e0b64260883a848f21141f5884683c7091c1258284833320dc1058081037a071408d88470f8e0bf4156869c812f0044018831b13e221141f5884680c321143d188430e32035431281a90efe0942008c83906220c7413e883906220c6418e806104ea04740f1803100c20474135884106220c6c04b80110331025e01880970f21078e424842503c509f6404883683c7025c41b80810416264406b8047057a211a0ccc9f703c620d204bc7c7108d004641d88370002020404b84cb0022210c3c886c50aba140a04bc519108501fe27a883680c3066441f883b00c2068403f406185a2068c030407f8a32210a030c519108500c641c831b063a09fc14082b304de210413c828104fe20e4188831b06320c7403088490ede025c21287e9073a0e2c1c8851f108a103c03f868b108e200c47182d7002e006441d883510861b7438c85070c4a1abc2a382ef030a00c448c827c85af2124212840f00fe1a2c212884311c6200c42288390e3218942a386dd0dca01c40928a1306121d641278117120e14140258048856720fc0cc884e84fb194c3404033906e082c019406180c220ec3f488430d7211ea03dc7c7134d018618e8319062220e4030807b108503ce3e38408813310e404c407b906e0204105886d006620ec35c81190af60f640e281b9010a0d3c08280f30612049431f82b7108901861378841050209fc13c883906220c6418e874700fe1a2c41b886d00f6082c0308047106a0e34421883b0af61fc413e83d905661c0c16b8901108d0b5e16b860d05de12e419786fb07c90ace41c883704161cec14381b50df6262415943e589421a1a1ecc42b084a25d2049c52f01250f0e319809905f9025625e850f0945009608f8025012900ce41b8081006503de2798840807b05ec01e80f6875720fc3e785fc845f08bc4dd43a392ae1a621cac34b103d0da64228c1106d10e3e6118c190db2309c61e8a2880db01b402b81ba80bb022402e81ba86d3305c1b443738af61fbc32b4369908e308c28b87e0807b05ec01e838e86cb1f1c3c8432588ca236422e430b8f4600dc4204305876229d214dc7ed05350b2642482d505910c0e37e883a802b1f1c46a4011802a0044242842505d10c0619f83350e150bb630c890885a712e431c82ec83c320dc075833101b9073e0f0886a836b0cfc39782ee812717ac04940cb907a02040de40a984161732049c90f107501ce41b890b05a200fc0664007907620dc421844b0d72032c3848719089a01cc41c8139106a210401b83b10fe2211c0da883f000e0ffc1f984010876110c04e8093108a02a404d875b05a6) (q (ReplayFast.packedGroup 6 0x66424a41018eb203fa065c3c908b100ae366889c801b0034421897b1075003641a800d125a032c09b802b014604040498840814f023405341018fae04c2049c8430fae203c41e88370202024c19388388127001c41b840f090a024c41c4101901e203421583411071033e41e8837010208040678574819700ac00688370fae0cfc19a892d05721c4408088f501960fb416e8843046e1c643208841108a042c24b87ea819720dc19a800d06760ae447a87d702020cfc388892d0c6604dc015883b101e1f643ea880b100a10ac05180cb101e0c9c41c40cb84c201240a9884311c61c643208841108a0eb441c80cb02fe094c4208531006e0a3a129c6890f86094c1714261906e0cd43eb800d125a0004015880f107a028c16888390126210a129c5e90b86164209bc80f107a00ac00687d7125a00043b68839106e028c13e83350126210a015c00d101e20f441b87d70146094c0d081a3125a13f4000876d107209f42be820b00e60cfc19a81010f8e0394388839d0c6626e432e86550d120f04420813700560e22129c83b001a203c41e883701021f5c3ec87d50856028c4968001107218ec06583270f8e046c1b282b90c6626e432e84d90b9609841e08749108a094c16e804902a6019c230810f0b8e0cf2129c845106e20e4105857d05a2092413e8385067e0dbc1c88252871314c4147433d8dea0dba129c10f04a504c646e884281df0b541c4400d8262003442280ef0a6620ea098c55d06c903be407883d106e1f643ea80a31072082c07781a305ba054c247883b0236019c2e5852a81df203440788390146003409c8007108a0cac10381fb0fae1f643ea842b01de03cc4ec88410eca0ec424b86a3074a23d4046884281df20f441c84050806147c2608843012720dc13e809d0999003626a8843014610ac407880d0fae157419587d901de0ebc1a580071086028c215880f101a0cac41e883701021f6400681a305ba054c20a841f11c610640498131027220e2098c839041610bc1a081e102360cf421989d881df20e441e88370f8e03bc16a848504fa027426640ef907a04e441b820b075e02043cc84cb0302045c0778199021a04c42b285670399132e41b820b01020e242ba833f020226b4420809d006e125c26544d58aba0d92266c33f127d132e46f82d08867260c08783d48127024c41d40b783ee043c2b180b681c720f4040820b02fe10cc24a80e30611130641b8335068112d6003847a895f290c0ad800b07a62a34377899714d62a240f3858108e61c842688b7f16d223e41cc886a895320ec329890487d315b42f483e8894310c41cd4391872219fa152c2a514ed09464128250893f20dc03b805910d909be137844b0749123602284d681fb1ae407e446f93a625044e844698f7e1e743cc40dd906e0cd406e4465843a234a143c83712ee01d41434453846a0c22150c93105410c66611873d0631038e01d80e2881f004451b4269881e22d4134438d83f207641c64451906e10041738a3c88830cfc51e4437823626121e6c835013e20da1c5ca7b0d761adc1c54339879a0ce2219c83d00f2016c0df417b82f620e2213c70f0e2e215c5b4438794fa0afa127c997070e29ac127424385a21214121423f847e26ec09481e4880f265c29f4401808a0cdc51e43ff81aa26b2140c58108c60a0455f424f907629f41cc886b049e067455f40cf819e20f2116c26d04590fde300885087e71fbc1e142a985520a4a177caa1156d02265ae86031505016e02d808905dd0fa62fc85e687cb147c03f432f84f20cba1f1c40702b90f2e3e38796878710ac212865682f7045c0c0817a877b043c0aa439d880e097a1c8c23d0d110cbe132832e871b0f6c1b4438b87b60dd21bfc5390ad10dd63d18792838f15740e3406580ca21221b4c7c70f210d461d683cb074908c611889ba869f20d404f8836865f1b8c42041f183e207aa193c83d023210ba0f1cb6514ee078c5b9432594fa16dc18ec99714d50ab64fc82ac854330ac39f82a0863330ac1b442f98d721f72170c0a101461c1a16bc35105a212141198648856f1f1c42342b381aa29ba0e6c1cd0b250ab630f8937107a000c4f4830882fb135437886e882f720e40bd887102f90a2e2b68660850f02140dd428586ea211a141c37f11f90a060ce883b14fa11ba13fc2d90c62279213dc13514e909d639786af07ed093e41e8a930c3e281a032c7ef00c9092e01d80cc82870a044af406f908e028c125844d00de06743aa8834820f0f141e4885280df050c41a883d0bb6092c2268837107621140e38107034e0694037863904ea125c42084fb09fa093a13ac95f0df20004496424f927218da0a1c24b020e069c0d2883d00de205c2ec85d3089a20ec3f28827075e0d2c0a486390f8e093c24b81431081093e083806f107a20dc41d842709fa24b449c883512be1f6a0a4c6470915050e250872f0d11041e125844d106e07d441a406f908620f441b8835107601bc04e8841106a1e54127892c80df050c125844d04ea20dc41a81f5034a069c41e883b03de081442185d90146176c37c851f090a00044968545038e211413d8107023a25944ec814900de204408783e307aa0dbc426818703060cc419e850884f720f42a28837074a25944ec80b300de043c11883d5092a206213ac843107a17642e783af108a) (ReplayFast.packedGroup 6 0xc3c2d28289010a0c9c0c440dd87b605743cc804b067a1e8430080b90cea1c9c06e40c182360cfc05c8223125a276c29989d8805f1ffc2b680c10bba00bc18784c905d50dfe3d2837e87cb02741f2443983c629921fbc847108619040c783f58f8e10221f7c6410f8e071c20481d905650fb62b088c504b631b21efca931396290c2ac43d18bd217e42dc8610864313ec190437f8bd6155c1bf4091925a024201cc5bf0cb6226c1ef8038877b083410e83f481631e5c058866284e309c441b418b82aa08940c5439581aa293a1bdc45507d90d7e41e88170fc900c61f5807b00620f6a199c047023615c2193c1350276012a143ca95050d0c2e4408a3e83e304e40f842f18bae1e42027c57b009d080e101861f0691080e51f820284f309e4225839485c71f1c3cc42b78aae0cca101ca95153a080c1f7402596920092122cb510489009601281e30ad6272a012cb4910822d940f18a77004a272a150c6b112110a1e51f82a084b71ae44c9424588061162101ca7d1395077e1bd8852835f05cc0dd41558f8e2512094c8450ffe188406a4123806e20d2090c847005e16742cc83f70f061a7a06ec4df0509036624b83a481a7059c0aa40d18272135a062c34f014628d2043c83700ea03942754085898a096a036c83b0ada17042c9405381a212540698053051e0166090812903bd014e029812303bd008e41b819f0ea60674036819f0ea620ec0ce883f034220dc03a833f0e5e1ccc39380c500b2068441b8075035e021402d828701b2008c24240598376009c41c805905aa121405c8835114e080a02cc49f05d20164011876d056e211c12287790ef6137c17188f105e101b6183883b107e007c00e80b9010e1abc0488713106a21043a184950a4228c4276873500d9021e41b807504aa021c06e4307814602e4050883485e317b433942eb90761ffc1af8481077a163a10ac6b90fcd04ae5df8bc110f604ac37d86f704290b5e15683d0857b2e7c12e42a1953a0fb214bc6cd00562f3423e846d05410976609802b0d9a255c5e68c1704b909ce006863c84df0ebc0cc425f8f8e0af2103c33f0e5e248c0924203867e09320eac84303621e4441a81d50f2e0c2c1e088430aba211c320892d07b6249c1038203051e04ac09181df0106165441d4207867e0c4438342038e860c1c38441f9879a25520f8c34b05ad077e17588af05e1041616c83db133503f641b82050a99029e21f81f0812720dc19a8296811b11bc22240318c66024c05388450062210c35c865d0d7221041d6834b011a123c137400f801e1db408240318062210a053c0930c661b2410381f9087218742358834812720e42798093107e07fc003814d033a077c41a409389e620e404986411085024e04980311085024e422834b040e07e421c820304be23d400380011082024c3b681a304e6029c4214093908220ec10381f908720034383833f106e0004421883512f603f40498327121513ce0fc8203040e097c41e843909e6246c00687090da6210a279c1f9040e10e441c8633000e00044218865108220dc41a883f040a053404e83dd03bd139635c862e805700ac421431391560c4c2668581050207d455f44dd93aa252a213c8070576109a22cc57f08b20aee42b8b6484a7210415d8252818b028c0628834849716cc35e85ae81cf20dc073824a891319c4331436386c61224521840687db29f441d89cd07da187c54a89ca89ab17bc2f94215855a08521dec1f70779134647a828e899b22044f042c392fa0b0a265c881139503c618280f1124113063f686b912350bd63ac82f505f6260a25bca7d026112ce1e988f2891f04e441c448d889602e2211c045084511c631287190cc50c8639786c70e0d06de19081b688cb14dc39f86df08be21842c58c3b184630aa231ca9d069101b603680c686a30d442448a430b19052e00583d30dde09840a5446180160f4c37788f3029509261248838862709f41894459970212ca219cb81096d109e5c084d0883f2dfc25b441591f2109a201c8f916d510063f9842687df2ad423143ed956a21aa1dbc3b715150f4e1db8a8c80170edc005439d919e16da1ccc8cf0be10e264678a8886c7265c2c4435186c616220c6c18d108d0b5e133835085170a2c41f426384c60b5a1c2c48d10710dce200883685370a6c424434386e6212218ec7fb0f5d0be617c88488403080441f4269909210940d182dd04d10b16358860684ef08342324193957e265c37083b7058a064c1f78581063a09da176c6c305d90cf6225874a863b290c41c8837137a22ac504415b863a0cf42ab8ac11486056c4cb82c503262a341f7858114fa0afa19ec0b516920c743d587990f8e211a18eca4302b60f4c0c982ef0d4a265c535839885df0f4c521815b04ee265c53542b99486056c1e98193157e0fbc2c0831d04ed09c619a8342829716041f740b5816a290c0ad40b5801629f454586ef09b60ae415f402d805a052c13880b48573265c1624295892e237a13ec3630dc109de5468a8903cd098641e8a930c3e0bba129c2350bf5064e0058a8d0ddd05861dd81608323298c0c8819314f1016641b807700b20362098c471026107f60fe8840846f2d745b282a4840317ac51c416b906e082c2284153908208d44488294826f2424496404182d60102098c7f704ed02c63e280b08217))) (q (ReplayFast.packedGroup 6 0xb441b405997562e5c51788fb13560d8c55f814b07a609842c08059168e10042748b5d13c62104301857f176e1cc442383eb182622041ad8a3f0b762d445b28a770e4611b441a8837115626f400a883d0c3e2a4c6368c43148617fc0fe814108fa24c44638c1714fa0d12096c26b025903fe0c8800280b32afc5218bab172e28bc47d89ab06c60f4c1308581029622042038a3f0b7610542748175176e1cc441e884702ca20d401b87c700e201646098b5d0c3e2a4c4228a7d139627b413b872308da2e7c421801518da310c41b89bd066a0284455810901fe2d24301895d02821b2c23e8931118e305c23a8bbf17821bec4d48c23052d000e5df8bc10dee066432985ef1432000c06b40ff972e210c5ae8bab011a0504365847d1262231c60b8475068a2efc5e080170032084a02cc15510861f1c2b6801510921e4432087ff027605744968837098a0fe419a80a101fe020c084875900b207520b2c84702ca155c1b24165972e2d74549883d0c3e28bc47d800b0de626f41a883d304c205945a384db1082180c39084e9108e0fac609883711022f4c00a8c6d175620d44d5835b11560e2454e834913c615fc5db873112c229f44de835107122a7442083eb0c062d1c5e9861f16ba310c4e5855316a22d9453b8b9f04ba07f452184ac82cb059441e88471086048c422834f182628bc47d89bd06a20f4c1308837040a2e5c09a888117a6187c5498b5d002a31b46218bab106a26ac1ad815b1156039c0b08389143229f454e89cb0692154c20a817509d22edc3948bcb12c225ac49888c7182e255c5e38bb3173e09dc52184ac82471f1c038856d0c8206c404287c10396057405d8707098a1ccc091885105d5059641e884714862afc51788fb11022f4c549801518da310c5d58843172e20dc4de835107a6052c13085810b1a28fc2dd841502ea13a45db8731106a26ac45585ff16a608dc5cf872312d611fc0d589bd106e2afc5e9861f1886066c0b241ab908207f41f5825c82cb290c4408a2f16ba20d44d588ab0bfe29f413b8b9f02ca09720cdc7c700e205542b68641036202143e0815d125a02ec2628707106a1ccc01b885105d5062e2f5820d043a152a0bacb5d0d0606b20b4c8410f46157c2ae80d505660ffc0ba86670f69059612380c0825b00dc1dd823310fd00564238015108e04b409d8238827f0b4c09f412d908e15ec09688450fde210c41a83eb108200dc14083c30f8e062c03884e50432131426a818101de211c11287c7128a1b042bd818b001a04b442284e5043220a4041883507d6210401b87ef00e2131426a831713721e843e08215100a096c14083c30356076c28789b3106e0cfc01f816502d217a42a7848505a218ec011819b01f104b64218847025a04ec11c412d908e04b441a81990512211c2bd87f105020f0c0c580ee85130a042bd88470fe20f0c09682390a321ae441b813b001a0d4c3838a7b03b6082c040803f03320cfc42084850aea0ba401b890b0206047449340f981f217ca113c353090903f609a883701fa089c0854281907a211c12d884284ef2d4c5b282a4805b07bc09a802d054609ac1ae416183de00dc0b042478ffa2572115c5e90cf5076e2bd89930fe220f413981da84532aac13b8aa88043008400f84dc803308241068448802f005c00c84dc844f26243d64223896e2d4a10fc83d1526187c02941db849a0cfc38341ad8afe1ff412241898072062442141ab8f8e0f8a032c8490af601920d0c849101e0d0a0c4c8490af60a6a0bac4711081044e5a380f70b5a10ca070c35f00860382088c19f0146076c51a408f8e3e0c72029ca7d095900e64218039108e20d4029808f008e09c441b820b0f8e01c401b86410342068c0cf804702221cbc21e83210d5e0e6c18385c902ba29444b48087092e0ccc3a180f8822320dc10586410342068c44c87c7033e011c126833f01720c1c27d8999125a021c0ae8969013a147c24b83330eda121411f875881f318243ac408f811e210a054c77d0151023e41e80f9108e014c41a8039106e0284023819f107a1f1c038895b006e0c8c0e38641125a20dc017849d05b20c5c2628595066a28dc19e82eb0106166c31688e107961d8c3b38a03011d03e642381c70f8e014c0cf8835010a00e43208071006e24b405c86750e4e1ccc07c809907d2137c14240f9898a165417585a10b3e16e430940df87a60e1c14040c1935620d40b18174811f0f0448a88ff011e04440d58113035900e642087a30c4a1c64331866f10821e8c123821f0c4a1c643b98038810b17b43d080f880a720d41fb8847010a210c0298189108219040604053906a0fdc42088471086088c41a83f7010a211c42181c7045208ac1e8856d044e0dfc42080370ffe011c24e87c70c820f2c3c880d500e20b64496813b098a1cd42ca84d501060604144883710820c8c42e80a1147a014c06f42898f421f1c05d80b9053219d4399898e84471904060418990820ec441b8037038e08a411583d10ada12743e3864101aa0b6449684c50b2a0cf405d870901720bac38d86750e66167c2d0861281bb166c2cb4085908620d41fb884701ba211c41a884307ee021442040dd90821904060c83d106e011c217824d081e0302042c56d106e07d40e38641125a009c3e38071006e177406e856d0ffe1aec2ca84bf09f2) (q (ReplayFast.packedGroup 6 0x107441b80fd04820bec0f2405f908a1ffc42081a90c4a1e8c41e81c70ada021438c83750dc60f3c05888230abe04ec3b0875f0932035431b84cf049501664208719107a15b41c583750dc61e8c31281c7010a174435580b10ed61da42da403d85820fc2002c843000628bc4de8351157e22041ad8a3f0b760054424883d108e20d44d5883711560014022833b0142055c01e884500b221040aa80bf00be10ac20e842106ca20dc19d8045107a15b42af813b01aa23744cc83db072a165439987270106010c4a485e301d623f42f68983068e0f1c34a817880bf00544248003107a211c41b8045067602840ab803d108a01644208155017e1f1c3c88003106e011419d80a102ae00cc00a884905aa157c09d80d511ba0f6c18b859501060dcc452824305d2056410782f5022a0ad40bc4059906e011419d80a102ae099401b83bb06ca04ec0cc848300be114c0ca403d8f8e0fac3ff832f10820c8c01b87910c8201c409d83db0c1213140804005945e23ec1a883d304c22afc2c0814b082a000c456883d0c3e2a4c440801518da310c5d58bd3148617fc5a98403100e00140cd803c800b304c02c815517a61f1c4568881145e310c5d58a7d000a29dc2198bb70e621c8c4b0896b1262231c60b8957028211145a480230cfa007c37f86bb0d6e03543cb83db0cb20d8202ccb47022603dc5db87310e4625844b5893114fa231c0b1872a807b21043d1862502d21c6424487908007000c2ab88470f8e1e42001c8351086016441b8081000604d40498845069e0054424819d0eaa07fc05384250592211c0aa83530f8e00f4422834f03c220dc4248447026a0eec0b0803704f614940c389830a12032442283bb00e60fec11a89c2819315d419f81cb017100f64208023067e110432189bf008e121409f80cf007a0c32049c84707d621043e380151092000c41b807105e20c7c4dc8059010204d40ce81ff084a20d40fa878f013e07840c880a704f6111c049810f130606f40e885931085024e1f588410246210a001c0030aae0da4423404d839a06ea00dca9516ba2eac14389cb16a2078c5b28433176e1c8a008cb4910822d745df8bc113e604ac37b8b7105ad000e421883500062114423801b07d6210401b8323002a212416a8059084a20dc13880ef05fa011c00e81810ffe0fac42087c700221e441c6864100e21a1409d89db052612a4475401b8006211415c8abf145e23ec4de835107a62204521858d147e079c2c0884707d62d242008b5d13c620dc41a88ab1356006c5a884271082145c5e98c11002a31b46218843172e066c0ba8a95070209dc1d34023817213f41ff40038006211c5cb8abf0046210c42083eb18261f1c5ae8603168e28bc47d800b13560d8c1e986ef09a61c842748835002a212416a888100b210946368c43175620dc4de835b04e203bc1058081066a095445580a1071200ec00e88ef061a079c29b80ed041216044db89e30e5215fc5db8bcb08da308c39e829d187630ac01e8931152a0a1c23e8a7d16a22f1c4e58438807b16f419685ab0b52133c460402397a62eac5cb8b5d000621043018abf168e28bc47d800b137a0d441e986ef09a61c842748837106a22ac4d5838903ce16044f1857f176e1cc41ad884707d6304c4b08881002a31b46218a7d06f62d445218a850262078c0fe82bc803f2374537401b957e290c06d4003906a211c00180151092016416a8425003e20dc01b82d50f8e0eec212808105fa028419a812501c6067c00d401f906e15b441a80370f8e0eec04082fd01420cd4092801b812605ac0cc810d0e0604ec0694003957e28bc47d836307a629f415f8581150e056c5e988470f8e220400a884900b210945ae8c6d18862eac5cb883706b6082c040837b082a05d42748bb70e62006c5d58b97157e28bc47d89ab06c60f4c41a8a7d057e16040ad8881150e210c1ad837b082a13a40ba8bb70e6220dc45589bd006e2f4c42383bb16ba00546368c430336304c5218961026209dc5cf8723176625ac49888c7182e255c5e3887b13e61d64001813b06c9006e54a8c230036308c5cb8a2f11f626ac1b183d3106a29f415f858102b62204543835b06f610542748175106e22ac4de8bd30f8e2d7400a8c6d1092310c08d8a430262007c13b8235028a0754609401f98462eac47d836307a60afc2c08b9702ea2edc39889bd106e2f4c3e38b5d188604c413b81450e46304c4b583eb019211fc1618b49055a05944ab401b837206ec011801b003e27cc11a8bcb03aa25ac609847f12621192011c1a306a610941b28881145e26ac1b1883514fa2a1c421835b06f620dc455820b137a05545e98c430abe04ec521824901aa04c40008233009a09dc4cc803d028a008c609407385b60b7441a8133021601ca02cc84700b206ae2ab8364832307bc48a414597562edc3988961172e05144214165811a05020afca93107a2d7413b846f0bfd02b6408884110f627cc50c89b70eb20664349815f07820ee202ccb9716ba2a4c41e861f145e23ec00586f313560d8c1e9826103222d1c26d88410c061c842748059026a20d40f7884707d621144088165002a2124609844f015a22046368c43175620dc4de833511560c4c0fa810913c6093c29b857f16a22edc5b2873114ee2e7c521821f03fa308c14b419182ca00544248059106a) (ReplayFast.packedGroup 6 0x2d444e58167039e100c21389ed1356204451e802901ee058c50c8077005a050429b896b12ae11fc4be873d18562e5c34c40419086010442288470c82029c0e3892c814f029c5a4861f01262d4441a80a702b62d2455f8a2f11f626f41a883d3110220dc455856d109201840f38581080202a45ae89e3084e2d9401388470082211428b8c11000600bc5e98c6d175602143e389ab091a290c393873301b6137c014828512c2199c5b98a77005a25ac498831912ae05045238a7d026102a60208845108e071c0548641125902a602088451092021400188470ada009c24687270e66137c2d840a7908e0104422802f07dd01060208842812728bc4de835114fa2a1c55f8325139901e653e813080c30d4451f8a430b1901060018139106a09bc1d788490876110c30f802f17a628bc47d89bd06a20f4c41b88ab184622046368abf17560e844af804110822d240ad8037172e29f42928a87057e160420084e900c21ca403c8835000601045cb884102b62d2455f8a2f11f626f41a883d314fa0afc2c0840109d22eac09c8849088610ec1d780610e522a1c01b85250c3e00bc5e988371156308c4238c6d067e0cec1988b5d09fe02e44d5839d139a09145db8bcb12d611fc39e8093157e187c1a88a87073a27345a88a8503c5024e5cf8bb3178e255c4be8c2b187628a461b8c27182e01cc609407994860c944e68b51048a2edc5e5896b08fe26ac09885ad054a2e7c5d98bc712ae25f46158741071e1b5c3658163152615f412684250102089c3148b5d0076054c5238309129e0bfa039c1c70a81018601b80fe808320d441b80030742257c424802f108e01044a384850656007a020c02f0e32000c09c883504de212421d84430ada2f4c41b88ab137a308c4238881145e31b455f8bab00821c64001813904de0ebc21d8443116a15b4423833110ee0c0453484fb09fa1adc06a83ef020a151408783d5030a061c0c189830a1207040d9837711da0e0c0c6404180e6028c04d802714f61c2c52186bb0d6e0f6c0ee8a7f02ce073c17785ed1356180423b858101b6180c1f787271826095c03083a1072e10ec22188b5106e04e40228385147a01dc3ac82f50462049c120804107c20bca030cb5d0d0612bc39489610e7a2e5c2bf806080e720d441b80030742257c1d788490876110c45a856d108e04e4084807309f613f43ca82d9020a0cac08783d5030e1d6411882d100fa21b42a1812480e7000c41a8849108e00bc2b683a102120fbc5cb8abf145e23ec4de835107a620dc45589ab0712079c2c0819318261c6409c826f0876110c45a8bd3184622046368bab004e29ec3858a430d761adc393873301b6017c1ed841503ee17b40e784e910f211dc12b87290462258439e807307420e5c22188b5106e04e4022854d08460e1409380e901d601f40c38509008101ce0ba8061976e2f2c4b58931185630ec5148c37184e305c4ab8bc717662e7c1118088805f000c41b8849106a0cf4420833501420b54423802f108a01cc423802f109201844214073907a15f4212820b01021f1c17e830d08a2210c26487190e022072030c845038e000c41b8835067a21043d187190c4a1ffc33c86630ef601cc27e806080e721140e3856d1082023c013807308ba157c03040738c0212f2017c0030272212441a826f00f2210c01784fb109226ac16a8837106a028419a8003089600bc084813904de137413c834b10020ebc19e8841108e22045178abf09fa1e54082892d07ea043c2968c1307aa14540c28a7d0a6e290c0394079907a1094077402f906e20d405083350212000c09c826f09ba212413c82d508960d2c40089ab067a21044408abf108600bc04985e303f6076426281f701aa20440568537148601e43ff86dc8127000c16a844b0696200441b8835067a2104423802f08ba1e541ed402f800620dc41a833d1082112c38c884704f21f1c0508335021204e413784dd05aa0d2c40083af11022afc10880e7148614dc50c80790f4618944118a67051a0bac01784c9015217d203cc837067a28bc6098a7d00e7308c47d800b137a0d441e986ef168e134c41b88ab0712079c2c0840116ba278c4038bab0e52036c5a88841011200b4236873d108e04c40fe814108fa24c46158c3b07da30dc6138c1708ea2e5c365405f8f2a286a029c9bd106e014c13b405b8852032a02cc5570f560b8a029c46f0701000e42381ab000500b65d5802c800b01e402d81bc8007000c002857d106900b63918015176d00a65d58731176e2e5c1224015883e0aec2194005908e210c41e8029108a000c41b8045000a0054424805f024600b441a4029802a000c41e8837000a0cec0fc8045079a18b4424813500fa20d4014884100e6024c02c8c1317a628bc47d89bd06a20f4c130800b0c3e2a4c379888106b628fc54e820308e62d1c20081f5049e2d4420184271356212441b813506760114316807d00522d1c0fa824f16a222ac4de8881145e31b46218a4300a6044c07b8c230289024e41b81f51092081419c80eb06760114316807d026a0b5405580bf0cbe28543ab81b7130602f41da8934805307bc0148a0304c501ce00a8003107a20dc002833b03f201141e6862d0106212421f844f088e20d407580e9040a04d42b684a503a6107420b828300e6251c1728a7b081a174c19440739092)))) (q (q (ReplayFast.packedGroup 6 0x51a00bc4ab0d95004e0178003027220d413783af10920d2c005883d0afa2d7455f8a2f11f626f41a884b30b0220dc1058461152a2f4c4558c23108e22046368bab10822d1c301840113c6201c0138c13007e210441a800b107a15f45a38abf110228bc4de835110921094017883700060e844af822706b60a1c5a8808916ba23ec259858113c629f400d860308c21004403802917a625ac23f88ab152a26ac1cc843b0886211c09c826f0102082c6118c6d175624c46158741002e02041058bab0882081c01d81e9143227b45cb81fd02821b2c4ab8012802f008c05c84e3014614540f08b97173e2ecc5e38957182e0e3c61388890dae28a43658c37002e07f201fcb9714fa15fc5db873112c200d405180e713560d6c50c8399050e006c5a8896b011224c45cf8c2b17661d045e38957182e119c61388890dae28a43658c3703fa28ec29b40358e3220f4040820b1092109405c8a7b12a60c042208207036a0b7c174803f00760c243b6805d023a05bc1d24027908205a403d401786fa0f5a009c6d7071d002e42188470016009c00188350082002c0518013027200dc1d885250032211c0398c13005e2f4c55f8a2f11f626f41a883d3106a20dc45589ab0712079c2c080171826211c005802f157e28bc47d89bd06a20f4c41a8837115626ac1c481e70b02004c0018849008207c45ae861f14fa0e744e686830326105409c83b10f8e09bc27e84fb014615b45e98c23110231b45d586030f2a201c4968999020a138c11584690f32043c28a87a7016e00d439485e5172e290c4b082110c0215fc0478bb704ee2f2c5cf896b176624c45e38c2b12ae1d0460b8467184e222436b83ed0d9630dc4ae8c33186a14dc5498787010e011c04a40179692187c0098a7d073a27340c984150006212402081f116ba1a0c5a8842700522584611888115260f7c0f1802d12d624c461587411486005a013c845038e1904496401990920d2c41b809d02720d4c1058081044e121c205876f03c228540d1841904da041c1a64013805e211c420801307de2112009c8410026180c41a802f001626ac0c98abf145e23ec4de835107a620dc455838903ce16045a3840116ba278c4038041000604e4423826f0c3e2f4c6118c6d17560fbc3ca8c13125a138c28a872912c229f41ce89cd16a20224016896b126230ac3a08b97173e2ecc5e3895708ce1b5c36581fd150a27b2009c02f106a2d1c4208837115628bc4de835113560e2430f884711022afc2be85bb16a229f41ef89ed01ee004c1f78c128027290c41a8837115628bc4de8351005e002c4d58389157e15f42dd8b5111f60f4c0f38581080600b40c98401084e00a45e9896b08fe24c46118c2b0e82010400183af10920d2c2458a7d01460cec02281571526187c4238881175611140a08957182e309c44483ed186e0a7c1f88536801720d4440861f0ada20dc00580931092211c01780410026211400c8b5d157e28bc47d89bd06a20f4c455806103ce1604341815b082a009c28b8c1117a631b45d5808507de1f1c52180b9169226ac393873316a2137c2138b65050a00a4333896116e629dc016896b12620c644ab8141148e29f40984019906e000c1f28317013601f421180b9039e19dc04c40138016000c424804103e22d7455f8a2f11f626f41a883d3106a29f415f858100be2d244f1815b080204e442383b10f8e00bc01b8525106e027430f88ab110231b405c8093067e2d4421380290026006460988470a2e2a4c5ae8b510e661c9c2b68027157e23ec1a883d3057e16044f1861f17a6308c5d580851486137c4d580c102be0a140a0802d0cce11f44ab8b7308fe25f4270873d18560e3a00cc003106e01040058835013a00dc09c83b10a4a017c017884901720cfc0098abf145e23ec4de835107a629f415f85811692220430f809302b610040f88b5d13c62d44213802917a622ac4b08a9316ba2d4455f88fb06a20f4c15f858113c6187c5e98c231756290c4d580c102be0504016847d126230ac3a08016802721241a583b10272082c113840b00b61dbc50a8419002609b411981470699005e5ae861f1846211c6368bab011a05044ab8c1708ce309c44484e107da005c00c8171186d017e017884707de304c017800b0006212402081f1106e1c6438486bb1486180c5ae883502b61c8455f8a2f11f626f41a883d314fa0afc2c088810272187c2b680930d06201c05c87330e4e009c1378bd31156308c4238bab00be26ac0fb85ed011e204412b8b5304ee2864016872912d611b4498873d185630ec5cb86eb07d9002e01788471082002c1f7884480172d1c440861f0ada000c51789bd106a20dc455806100ee00bc420809316a22afc47d835107a6079c2c08b5d0d060224016800b0dde134c3018721084e00a45e9896b08fe010438c87090d76290c05c87330e4e009c6118847027231b45d583ef00be304c4d581f70bda24c403c80ad04ae30ac39f81fd02822e5c1d1408f94fa04c203bc84100ee1c642b6802f108e009c4208845011e18943ff8a7b0f4619e435d86b70172198c20482a70f8a137a03bcabf145e23ec00589bd06a20f4c3778b4709a620d42be82610b02100454988370676000c0228841008215b430f802f17a622ac6118139110231b45d5826f14f6018452186bb0d6e16ec2c683db14fa) (q (ReplayFast.packedGroup 6 0x69c0d289ab12a6005c04e84970019005e4248005000601bc41a844d106e07d40d38845075e06940a48bd31826053413781ef102228645d5883d0c3e28bc47d89bd06a2037c1278b5d0d0629f41db82610dda2a4c3798473082a0d3c05c833f02121374403872912c214dc4558881168e2d44044802d12d6005c0fe8a43043d005e6098c6d0282255c61189168023210404e849707ba1214118400f906e07bc0a6826f05aa0cd4538844d03ea08140f7814301f6003611883dc800b003c0028847108614640068200801f211c0088003001e20d441b80050af60fcc42183a905f21ae42a78007001a005c420809d081e121438487430172210401b83b1027220dc040820b067e081c1748019021215d44198759022e07dc329804c8033210404d890b092e040c1484017800a15ec42182f9031e00c2008c835002e00dc41b8003013a04e4422826f001e02041058847000a15ec42187f100221ae428c83d904e612d42078353044e1c243a180b9067e15d404d82951215005e0018845106a04e413788471082210c008c00f106a00142bd85190d721c641ec800d01de1c22007c843107a001412d88468017210438c8492800b211c002884512b6002a002c84900060d2c00b800b0bd620d441b809d000a0044212820b0102210c00c8003106a212400b8011108620dc040820b06961094002809d001617ac007856d108e002c2f580010035003e007876e8033153c24284870aae0444400876f1462039c000826d047e24b429789d90b26046c0d74011908e002c4ad884300322d2455f89bd04fa000c00b8849106a20dc19e800b107a290c52584cd000a29f454385bb16a2304c0ad83d304c216042008bd3069631b403f8b5d13c62d94213802912c200940c58b510ada2f4c61188470bd62eac4018635172e112453b802d173e25ac5d985570f8e25942f2822b123e03543cc82b70c0202ec0084025906a005c0018849106e0cf4005883d069615b41d688470bd6247c2ab87c712ca28d42f2822b01aa24b43cc84c30c0202ec47a83bf10961e1c1bc40058006005c4248835106e02741a58847004a109410580811086009c2a78485006a212441a8017000620dc04e8019004a210c013854f090a15f4040820b084a0d2c423802f033e15dc0bf803b000209b411f892d091a0cfc002403b906e05fc424809d0a9e12141d682d1121601241a080e7067e0c242468235125a18cc1d087c70bf60b1c344402f909220d400b8003106e027400c80251086009c2a784850696020410584250876110c19e83ad001617ac48f803b1006105c1f3817f037e00fc000826d047e08cc01785510a5e07742c980e702e500be06a82d9125a131438484810e8600ba01fc485106e020410582d11216018c02480e703c2238c03383090902043c11a81c903be0dba01dc003106a212400585eb002e006441b8025013a0d2c013854f090a02041058425075a211c134849705a208fc119822d01ea17ec25c84950f8e031452982af019900d63208035033e15dc0bf892d091a0cfc1038004806b000c00b8849106a20dc00588470c8214e404e854f090a020410584250bd6247c2c283030b260eac47182d90146018c1b380e7092e0b4408d823f035d00160028440805f01440b94027801600942b688470bd6155c3e38965146a0a2c49685a30b4e12ea012c843106a005c0ad801916922afc4de827d0006212441b833d001620f45218a4b099a0f4c1308581080215b448f8a9317a6308c4238c6d1756022c5ae89ab13c6088418585bb16a2109c0148b97004e304c4b08a7d004a00b45cf896b1766155c3e38965051608ac06a80bb0c021e6415b80118f52131c12b8010804f14e42b6891f0bd61ffc32081f3125a0eac3e984c501ba165200dc965125a28d200cc00b00b2211a002c0051219003e3b684850232003c0e2810f00d9005e423884100b2002a009c841108a210c31287ff0e321e8c09482508023256448b400b9086211c00988450a2e304441a800b107a15f45ae8abf145e23ec4de83510966160441b8461152a00bc5e988ab184622046368bab13560d6c14384150d06005c5a48b51084e00a44b08a7d0732006c0f1896b122e255c0a08011178e2ecc5cb8b9e802f211432087ff0a460fd429986bb003d004e0018139106a09bc1d788490696002c41e8425005e20dc009809d006e089c2928019157e28bc47d89bd06a2002c2598581106a20f42be8b5d1102212401788370006004c04e835b050e1a0c230841514fa22ac54a89ab073204e41d780370a4a211c3e3826f0102082c5e98c2318da2eac221843b0742005c00183970876110c09c83af006e149441e8837013a089c2be87c704de02041058425004e028c27e85750f2a0cfc496899913b61e6432884570946011c043843705ea194c4ec40278e32000c21d8443107a02041058425027202e453d83010e661c9c2208207036a1aec35b803b06120bfc1ed800505ee0d1c3478a30802f2d245a8801b172e109c0f1896b00522e7c23f8bb3002e089c2be88370102082c212833f0882081c0da82e90aea011c01d83090972026c17f86850eb60b2c2fd40178172028c07381e1143213fc5e38957122e1cf44be8c13185619041c7892d14861b5c2718131002d00663b78413142a006413682330832028c1d280350792) (ReplayFast.packedGroup 6 0xa400e847912b2305c0138889004a117c0118561186e1b6c5cb8176803b20dc0108449092a1f9410880cc8037000c40b86af0116259427b825f07361cbc31c8a51047a0a8430a817d0da61b5400d830e8027211c001883d102e210c39a86390f8e004c0048003108e00bc19e88368027210403581ed0061003e00e851c8013004c00188430012028c1fe40098012042441b833b001d007641b80e50d5e09d452888410e3a0eec01b80c700ae21b415882a8802720dc004800f01420cdc084400f906e0024072800310861abc39782e1002620dc00188430d5e1cbc170800901ca003c03a84ef008e097c423400f906e000c42186af0e5e0b8400480e5003a20f42b6889f108e097c31c87c702aa13dc023839100620334007884104220d7c166401384ea2944420871d0a42031c4718057002613bc023825f108d004e1fe84fd06421abc528872f107a15b442386390f8e05541c8839b04fe185436986228013210c00180090d5e11ea004c0031086001442380090afa1abc12f872f0c721f1c0aa804709ee0e44018827107fa294427e80130e361e5c44d82cf094e085c0a74009906e211c019883d0ada000c42186af0e5e18e43e38155001200c4420803d0056000c4218031108200dc002884507761f1c31c88170e6a15b419182650522094c47a83090542043400f83db117624b448f80d280570ff405d8a5107360d9438d82a10f2e0a142e586d30daa0aac0154033800620f440b88430d5e0014422825f0e5e18e43e38155008e13dc0be8391006221041dd803711d600cc007c003108600c44208037000a21141dd86af107a205c397863902fa0b8439a856d025a10d419187cb051e0c6c18888f50df2003c150849b07b624b4021804a806729441cd871d09a20a82018c06b012100be424857b02a100b65498a9d107a187c2a98a7d099500ae4288590805324c439f4027926230b2012cc6d0835008e6368860802f173400b401f826a058200dc5eb07790026300800880330d8c1c440178726021c19f82e680271f1c46a4011957e20f430f8a9313da29f44e58a430b19003e41e881701c10016002800f014220da007c011108e282c009800310860b143ff800f000a0fac4208323006e099400b80710f2204ec2af83db0186276c26281f7012e03e200bc7c7108d004e423800310860b14007801100ca00143e3863904be1cbc0ae80390b2a0c54041816a801f210c0088847107a000c007836880230014008800308960192008c8370006019400188470022210c21887c7031e1022008c005000621040088847031218e43e3872f0cfd0046019807f06ae04ba002c00500060c8442382ed01e5001600280030aba12844214005800a1e443e38846800b0014423400d89fa24e409b40058006001441e81c7001a210a007c7350b91001600288371086000c357820b008a21041d880370272099c068817b001e028c04b837100a9003e1fe8002800b210c0018005001a15143e38578800b000c006883d172e2d2442080b512b628bc47d80030d5e26ac1b183d311e6013c4248837085a2afc2c0840109d222ac54a860f027222043978b5d18da145c5e98a43080e0a1c122872d137a014c5cf8bb9179625ac39b800f000a255c4be831904de0e844178a5109c60b34313400f8006062412f4005952a22040158a7d0009003608f83fc8017046c41b809d065620f412c842f090a039c040876d0b2606ec1368233137605ca003c83d1526187c23140059486058c1c08aa9155608a452385c70891000e00588430fe2211c0038003000a053435c8519096a246c1ab8355080a20f40ff8835014a07bc0f5400b90920014003800306aa22d441b88350df20e7c4af40078016211c4ad80068017211c0018005106e002c41a842d0a32210a005c00b000e20f41d48842801721240028837040a0034001814d106a027c0f781f5034a069c00583b101e20c1404e849707ba121400783a48017002c420800700f6157c009400f82da08bc489400d8006001422685191085002e423800d106a002c0068843106a001c0018005029a20f40d084c10022001c421818f001d0046420895b075a04f44fe836b06da104405981a701b1003e32083f4801b210c0028007000611343d98a00800f003441a8007001700141a78755033a146442140078006002c003851910850036421883d0016096c423400b80160014424819d000611341a787551069002e421883d106a003400b800b0022003c38c8359108e17ac2b685570f56259400f80230d6e1aec37f80d50e4e1fd40e18491047619ac33a8665024223d43688a168023000c0028849089a211c3e3800f106e15b44b281f5106e02740458845069e08140738849089a05340eb81a5034e0f742428497069a00041188233045a28541e283c9015e17ec25c80b9067e042418480f5100610644418a3311d6217a005c83d001a20d400788471082062c2b687ab12ca007c00580111105005e422883d106a00340078003031617ac2b683ad07661edc420800b0436220c06b852f0022007c42340118d9e116a007c003106e212419e88411312240a006c843000a000c037883503de0534422826f109211341a7883703ea06940d3800f01720cfc5388011108a000c002814d106a09bc0f7834f10921134037800f01720cfc538883703ea))) (q (ReplayFast.packedGroup 3 0x23d436986d50eda109404085e1037213bc2e2811b10d21364273853d06dd004609c80370332065c27b853107e2114c4fd400f8012001c0018847000a2114017827904be011c1384007800a21140048843108e20f4009801b075e04e40cc883700061abc397827514a20b84420871d006e003c0098bd3000a304c00188430c1e26f413e8009108e20f400d8a2f06a20f4c1308837115626ac00c800707fa01bc0c9835b005a105413a8b4916a2100c2138881002216b415280150e5a25844228a7d157e1abc40b872f0c7205f417087c7075e04e40cc861f0ada2a4c0348b5d04be0e4402384f1148603045d0853b12d6) (q (ReplayFast.packedGroup 2 0x1abc00288450e5e18e43e3827514a20b8400b88410e3a0eec0088009106e210c007800304ea210404e86af108e1cbc1708007041618e43e38017000a2114017834b0bd6022c00d825f0722011c00085770a5e002c4bc4001800609d4420884507fa0eec3578a510f8e18e441b820b005e0e6c00680010c2a) (ReplayFast.packedGroup 1 0x83b106a20e4000883f03de04d40018849108612c452088c88007000428888368003003c41b80070416211c00480031086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080408008400000040005000000000000040009000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080408008400000040005000000000000040009000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080408008400000040005000000000000040009000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 84, 87, 102, 156, 158, 174, 202, 207, 219, 226, 235, 250] 0x400080408008400000040005000000000000040009000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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

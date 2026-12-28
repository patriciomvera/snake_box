import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0xe21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17def42a6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1696cb594)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5d03a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2844f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1736df2a0)) (leaf 0x1722dc4b837)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762744d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba572)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x101163) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16eed629e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe15c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 54 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x165ec4586)) (leaf 0x1622bc48831)) (.fork (leaf 0xc21742a84d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x5)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x104a07) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x109147) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x180efa2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1d62b45588b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x164ec2582)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x176ee62a2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1151d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b617c2d81b) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10e1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x185703604)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x150870)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1686c9590)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x117197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa3144a855)) (.fork (leaf 0x105175) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17aeee2a4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21e434867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a432849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x154878)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x19623445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1646c1580)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x20220438841) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xced96242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x151872)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842e859) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x107131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x184f02602)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1151d1)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x108139) (leaf 0x1d2394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x167ec829a)) (leaf 0x1822c456891)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bb)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1161e9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x179eec2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10616f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1161f7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 52 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 57 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1606b9296)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10a17b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x181efc2a8)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16ced229c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1656c3584)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1776e72a2)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xda1341680d)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x121892))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1726dd2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 55 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x168eca592)) (leaf 0x10e1b1)) (.fork (leaf 0xc217c2d857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1181c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1538f6)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 52 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14e86c)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1646c1298)) (leaf 0x1622bc56891)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x20220438861) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1da2f4588ad) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61bc3686b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x184f022aa)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10e1d1)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16f6d729e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5582b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101e9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x85)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xba16c2981b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10617b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1816fb2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16c6d129c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xbe16c2781f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc558a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 53 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1656c3298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x176ee65ca)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1161ed)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15687c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1508f0)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1151c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x63e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(finish h)⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x102a03) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16b6cf29c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11b806))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1762b45582b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a452889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1766e55c8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844e821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b44682d) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 56 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3b83f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1857032aa)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x128820))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1706d929e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239462865)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1686c929a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10d1c7)) (.fork (leaf 0xe21b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bd)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x108a0f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x120890))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15587a)) (leaf 0x1822e45a839)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14f8ee)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde19c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5588b) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x165ec4298)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d22c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1776e75cc)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043e879) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x172ede2a0)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1696cb29a)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5b036)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17d6f32a6)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0xe21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x25f4632897a82e342140b8908685571e6454242a396be2f5214fc6d90e290a5e5e0821b04e50a563dd8ad481d703ac07a8142851b24cc5e4427d81da050a13bc2771781090e1218bc484e709cc5e0427189ba30e426f426d935a28c450b4269936a04fa133c1710bc9098e13e8bc084bf0ca4191813c80932f1c25484b1009213a40a04237866a08da12ec55f0ac2204212dc1550ee61db212ccb3f1649095e0aa87730f821db2129c27d184e09da127c8bd11862f52125cbc10bf208840da8272849311c42d1424587460e9409e4243825a27044ea8142847b2adc40a4237865a04f2040c081109508d640d8c85102908c608b8119028108be5df85cd013608ca116c3a1073e04f2115cbbf047a305c11c412d978a26f409689c084530dac1b88140844f42ac85d41a7834e3b5a112c1a71da9087e0d38ed2841b069c768420b834e3b3a0bcc1791bc908260bc8de2840f05e46f0420582f2377a101c1791bb9060e0c18dd68403060c6ea41ff8306374a0fec1831ba107ee0c18dce830f061c6dc41f7830e36da0fac1871b6907ce0c38db283e3061c6d841ef801636a20f6c1931aa507a60c98d5083cb064c6a741df832635320eec1851a61062e0c58d2083b7062c68f418d831a344a0cbc18d1a2106066818197030233d20ecc19719e1075e5d9891483ab2ec41754173976a05ca0a9cbb102a5074e1748911178d073e5078c9d1425072659f869b10a9071e5e48b6112622a120e2c09d08a204220e1c9ad146228320e0c39b027906f63c788188377207c3bd87f88373053434989a30d0d06ae77589331dd9069e76580011d9906966dd87831b7900660848019021d067e5c68aca831f34a469581898d3a2ef20c3cdad02aa36ba0c1cdcb1b9a05be3cd879d177e05bc5e4417f9b7630446de417d9bce37a40bdc1a50f7a2eea0bccdd902be376a06cc6e101b22f0207ecd991b2e302c6b640ad81fa360a005c00b1b26360c080800b0322064c6c980ad1a86354c6b2800b032606146c980ad1b2a35e46bd8d6d1ac235440cf8d408203355c6038d58815b360c69c8bfb1a75002e0d380ad032635540c88d47031e34dc0c58d27020205ec0be817f030605e400590b9216e32da005c00b198905e60bc8cd28307061c66e417f830633aa0bec17f19f505ee0bd8d0a8203062468c40ad832606440c2818b031a35a46b58d571ab2354c6a18d451a7234cc6908d13020206040be8cf319ea33bc67180ad19c104066818cfd0201069e0c98191030a35f46bf8d6d033635946a98d45033f34c46948bf51a55066e6b68d57180635620cbc19719be051c670419782fa338a0c9cd4902b6352a0c8c185031e34d20c2c191032606140c0817d1a0a341c67f8cf319ea33bc67180ab19c1064e0c68d148323062c691418f831e06340c48d16831f062c692418d9a1a000c687418b9a36053468e418982f60614684417b82fe05ec67c417f830605fc6744183830e060c66d4187830e062485b90b5196906260058cc2830f05e4668418582f6060467b417b82fe05ec673417f830605fc66c41838306061485a90b3196506160058cc0830705e4667418182f605f4672417b82fe05ec66b417f82fe060485990b1196106060058cbe82ff05e4666417d82f633540be817f215e42b4656417f801632ea0bec179199105ee0bd817d216242bc657417d801632f20bdcccb02f32ed4663400b976232e2004c00918ba002a0bbc00918b6002a0b8c00918b2002a0b4c00918ae002a0b0c009189a002a003c009185a002a002c00517ca001a0afc00517c6001a0adc00517c2001a001c00517be001a000c00117ba000a0aac00117b6000a0a6c00117b2000a0a3c00117ae000a0a1cbb717662f420a0cbb517622f3a09fcbb3176e2f3209ecbb1176a2f2a09dcba5001504e6589800a826f2c440054135961e002a099ca47001504c64a68006825f252c003412d9292001a095c947000d04a64a18006824b2504003411f9202000a08ac8ff0005042e47e800282071ec400340ff8f5a001a07cc7ab000d03d63d4800681e71e8c00340f18f42001a077c6cb000d03b6364800681d71b1c00340e58d8a001a071c6c1000d038635d800681bf1a0400340d58cfe001a067c67d000d032633d8006818b19e400340b78cee001a05ac675000d02ce3398006816319c400340af8cde001a056c641000502ae31f80028153001c31d8004814f001c31c8004814b001c31a80048147001c31980048143000c3188000812f000c3178000811b000c31680008113000c3158000810f000c3148000810b000c313800081070024311800a80ff1864004407d8c22002203bc5e3001101d62f0800880e7177400440718afe0022037c57d001101b62bd800880d711ac004406988ce0022033c46500110196231800880c71184004406188ba002202fc31f0009017618b800480b70c440024059861a001202bc2c30001015615f800880a70aec004405185720022025c2b5001101260c48004808b061400240438306001201cc181000900d60be8004805f04f40004029826e0002013c0b5000900960588004804702a40024021814e001200fc0690009007603280048037017c002401980ba001200bc0250001005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7fe0ff820503563bca102c3571e0107fe1aa8f0e83fb07f40ff81ab1de107fe1ab8efe83fb0d5478641a7834e07f41ba8eba83fb0d6476441f3844a07cc1ba8eb883e70d6476341df843e077c1ba8eb683bf0d6476241db841a076c1ba8eb483b70d6476141d983b2081c0608dc303fd07660be8dee832f065c10281fd03e637020cbc17d1bd9063e0ef8337031e076c0cb81d906b910363c38bbc881700044aa892b12090da65e081a303b905360a6868d0d0d05565e485c906d105160aa84750296051218fc14d063d01e60a6809b00f10b5600082db08e60b520ddc1bb177508ce5df84cd09a608ca00fc3e318720f9200dc01f0036044a204c3e717f20f82203ca0f18f2285a202cbbd10a631ac4284177885605dc29f85eb0c250fee26b8bc887eb21dc5df43f3909e2ef21f8c84d1779001e00388fa87df000448243ed94ce2f1a1f5ca8517910f6e5468bc887b305dc30943d791422f021eac9c317890f4e4df8bc482e705bc0b943d180020b521e7c09f176e1aca1e6c9c117890f2e0018682879312a45e343c782aa05120b0c16108d90f160a6807886970d2c5e143c3828e00aa1e0c4b1178d0efe2538bc6877b12b45e343bb89562f1a1dcc4af178d0ede2708bc8876b137c5e443b389ba2f220e6c1cd177507460e88bba876305543b6423984722efa1a9c35317850d461a88bc2869b0d345e143af94d62f1a1d6c7f917750eae3f98bba875305dc5d343a7914e2f021c3c84b177909ee5318bc684f309e45e0425384f62f020fac2531781079644f8bc08013002430d418d89de13d45e9410182aa086c3b68793177d00f601e8bc2818307d40608da101fa365c6cc8da30ea2360c6c38d71031a355c06c8d5881830e1c0f28d8302020e1c060818d1ae6356c0ef8337031e076c0cb835d03b233b45f58cee820335b46b88101031903066ab80c11ab10e7614d827e87372f044508c8f11490e5e5de869b167e1e0c42541cb83962eea1caca210dbe073a1c9c8b50d361c621c8ce1b104e38721c7c47b02790e3600485f50c3506f640f81bc81e308d4078882302850d761ae8d0083cb07946c5438b85a241e21c4c2d120ed0e1e0f28d8c831f063c6964337866e34f2199c32f06662bfc5654385977e0274154833e87072ef434c837f977a2204427413595da2b4c09a897886f72b5c56d82a286f33e3c4eb8f90800b00140a043759d6207a475743739cfe3a047388e731cca30a472e434f869e2f0a1b4c2ff09c10d9e5e1835317d20d3a1b2ca2d14190d8e06b85fb04fd0d8657f830d15950d7e4e989cf17a90a9e5e382e109d212b213acbbf013a175419f41ef8f821f2409f41e991be2f0415341dd97820a14164419b97820a1413a81938446088409e41918f3220420c3cbc708ee14ec254418589b62f220c1c1470c8d05fe3ea87cd027d05e65de88531902213a086c9a3133e04fa07dc10d17f2044a056ca1119462832005c17f06be05e40c1818b1b92061c0f481dd001606140c881931b52365c6d58d57033602b46ac8d990dee34aa056cd311a8a02b46ab8d971a7203ea056cd531a8235446b38d79015a363a0eec1dd1ac207bc07e8d7483d307bc07e81e91af236440058daa86bf05f46f9417f9c0e38141af8df502fe37da1afc18b1b8a080410481f782fa37c20c5c1f706be07946c8818b03d235ea1afcda703ca362c6c18da51b3230346cb41e5831635dc6ba819b031b06046ae418b830207746b1418183ca0d7c1b0818b031a0d740c04361831e34ba1afc3371a7d0d7667e866d19fd0d6675e80071d7d0d5e77c80051df50d5678389651e110d267e584551f910d1e5e18349068e2f1c8218ae720890d265dd90430aa241121a3d04305d241121a2d09b02ee42720f6d0a3001242920f4c1dd1ace07b419b81911a8507760f48345031e07721a2c3371a8105f66f3817d17821f746f441ab9dda06ac5e483011dd50cfe1198bbe867b09a409f8955141901265e3846f00910cee5de8b3d06731e0442543379a72027c69d43299b2e36643b2875f02850c960a1815b02810c864288bbc863f26a43488686863b042c09f431b977a2cfc42640df902a03c406f8142848f21245de40f1902203c440a424187020ddc0a0423b977e08ec11980950282091c1208bd283830e5c0e04319959a3244569431787ba016c1f143158fea2eea0bdc17b0f8e2f02189c74b02850c4629b853f17a50c3e0b58232861b255c4ae813e861713a42758140818f030c063813c86131234245813c860f2f144e08c9513850c16114834c860709d413f8c2b11550bf64de8bc485df29945e342eb93be27940a142e98a9a2f0a0a7cbc709d6053c256419597820a840ca825285cf162c2c2827281a30264068810e85cb2f2417a84e905c7138460a84da85bf28b451b8bd485bb0bd41fe83de85b32e4c4db86f3141909a64db826885af41ec2ec907c85a71b644db8a0e85a341c48398b4117890b3e40c8c61102d0b3645c88a08597388471b42a396aa0a8a164c275178105a682c816920b50b1e6128274858b0a6c08942c397820a6414b42c188e22f1a016c02d17850afe3dd8ace857b3d847bb42bb9fae05847ec42b7a1020ada15cc17121190ade0b8908a84b71ed43ca825a856b2d6c5a88bd485672a2c5e442b195162f22157c1690a6a13942a98580855b) (ReplayFast.packedGroup 6 0x132e0da81b702790d863eb836089932b5c56d8bd4898f225c4498142898b2eec14281a303950c0646d87d111550a36180828c89873cf41928f3e8947288425144bf978600c41a643ff8cd62c144b943f787ee0ffc5e944bd86560cc409e44bb971e0d4225ccd990ea2365a25bcbc1035e0a6412944b597820a6c05e8278895f288436e8a0e887b28c450c42ef8c062e3c5e041f9978e2cec48582ee8017069421e84b51c1207e4257800a896b076400541f983f237d20d2cdbb096a36ec6de84b7034a2ef225bc151177512d65e3840d1b79089e57f904e831f12d40c78653044d12d65dd8bc3044e00fc0c744b19f76127c7dc44af83160302256c1a3080f1574299428b971a101a0d8c28b090e0e1a033c1af03622b32030c06700c20f8a231cbc1017a118a255cb63165d12a609f817f0dd619940c14101827e1ddc0bf8101027d129e37386eb027d095e09f879704ad12965c68b2e83a72f140e984a38d360bf220bc4a118ce2ef443f841689432ef443f877f064103d61c380f507e5116e5de88c108b50be617c83d0893f28a45e240d580660f0a064c0d501921c4a047c08f00f512762de849b8b4a168a24bcbc1050a068c13b4495903e050a249c90707dd09c65e4816309d609c20cbcbbd11021a640c0cbbd07e231f41f940fd830203f40cb4487850a121c5de4491918207220fcce1b03f238721f4cf8f08063e42175c5d505fe0f7462583e883232f240c28c37076903be04e8108816706443cc80b281c73e3c1758f9081c3038c07083cc81cb03bc07283cc85270a4c15284648433085c10c813c891f0a4c13b446589ce1192244c28905062f4a059c0b3103111ce43e847288f711ec5e44419977e21fc20c44878f022eea23dc2fb05c511e607c832088eb15ac004447391062f5203dc07b078911b676c84271db511ae5e082a1035e09ca234c29b052d01b60368bd287570eac06283ac88cf07bc566446388c62f02232c4e517a5118e142819488c322040a1443988722f2222fce4f1cc911763318aff12f1116e3bd8386887313942ac83b4886f2f041398c1b04f110d634d88c10e2910ce3dd87d703ba2eea148cbc105060a440fa4431977e17540b68384885f2d3c5e24429870e0394190442783a62f1220ecbc30a8200ec1a5441b8b92175c59144198f220fd215ac301139a0f72092c909123e0fba05fc447017e108a06fc97312ee049406f4235846a209441082b486a31f4457f8aca869b0d346188350882f1dfc1f84415978a1a641f980ef07990b3654b8a99028506660d78199177605ec16644139216102a1c7c479071d104617d83d0881f1224243813c8703035c223842285c70b8c5e4434396762c920d9c03103660f0a1a0c341068604f21bbca231789074e0e98bc2841b3fa47df820c86eb3e547d443599ed63dfa1abcf431eb10d5678c8f2c86930d641aa43459cee3a32105ce4b1cc1080e6fd8e1283fb37ec70641fb83b6409421c900c83b706ac21c90108357076c0d584371fd5076e1a48ffa835706ac10684351f8106ae0be84331f5505f60a384311f2d051e0a3842f1f01051e0a384291ed9051e0a384271eb5051e0a383751e89051e0a383571e5d051e0be814703fa082c770417d83563c6a0a3c14703b610747524147828e106c7474147828e106473c4147828e105c7314147828e10547264147828e104c71c4147828e080c7114147828e07ec707414783e205f46fe402b801e00340a3804f04be00aa192c381130a263c1bb832485db2e7c35b421588b60bb2109c57704290826304821282eb18240ba4181830208220cbc1811b0e065c2088d9e83e306040f883451b110e2e207838a88b3406c81844579fe24012112cfb5044911367c58fa088973cec7a744499e763d42103c2071e49069e74d81a6888b39bc74144439cde3a12005c00b1c5d10f60058e2c8413361c0f84181841206046af42099ab635ca100d091087907de847843c8183030470b41d981823852005c0c1001638620c5c1d91bfd030622181f704120804060818b1b8d110e0ec8e02887f0764700443da12607b215cd08305710e2e837838a871341ac1c4440fa082103a1aed03d06b90cde81c833688733fdc1a4c4371fcd08967e38224843f3f1410f42bb9f860aec1a48fd085770aec7ef4437886a10dc7de83491f9910de15d8fda886b3e9c219cf9308633df4217cf6908533d5c213cf4106eb3cac1abc1ab1e2d081e7748206840b3b9c10241ff9dc607fa1aacedf03f906ae105835506ae3b740d58eee86af0d5c77e435586aa3c2a0d3cead034d07ce75581f283bf3a9c0ef43599d46076a105c41d04160d6475083751d650d661ac8ec0883b3a2c20dce750833397c20bce49082b38d4209ce1f0407382c0fdc17d1bf107c66ce819682fb10440be820303f636fc6cd81f082fb05f46f544119b0a0d166ad8d6e831f33bc0c7422799da063a0f6c22703da0d1485041ed83da42a2113c22708220d1484f441183da429a207c40f20ae0d1c826440f82d2418a1aec35d20aa0d1c825435d82d2418219bc33720a60d1c824433782d2417a112c22506923f52112c2bb1fc5087e10f83491fa5087e15d8fe0841b08341a48fce841b0aec7ee4207840e08340d58ef6841b0d5c782420786aa3c4a102c205040e06ac77a420786ae3c0a102c3551e21))) (q (ReplayFast.packedGroup 6 0x204c4b6866303190a8e0e580330326094c2c38599033726d45e2837f084e242c1e4418d8926050a0a5cb3f178904d65e4892b09f904ae5c689b5164a2ef459f8bc48047138c5e184bb178226d400085fb031a12ec04b8b8d01420d845e080d70bf610645df8bc306320ba457f85611776109c08584fd004600cc1988573069e0f0c1a5866d0b0a10b409a812b13122f144858bc708e2053c1928bbd048a21fc3c682f9027622fc15184e680472f0406b85fb08322efc5dd80010336064c16482f9004604ac1228bc480470be408584fd084e0ba40118bbd021626d457f8b8d15ae2b6c0928a5b14ba12841818b2f0642050c5aa887d0cc60b7c4bf4023978e11c40a58bbd05f2042c27e842717860ba45c68a5f08e2053c5e28907167e1a6c219834107060e1c001845d02a2111c17f82a7004506360c6840b051a24a45e484470b920e641ee8099081e2f04198838106ee0bf45de440f8326103c2d18bbd085e1452271cbbd171a15fc5e244a3804a138a1bfc4a3178903d61bf80f4848b2ef45108b3f0d3603241c1414b848a16340a583c88047008c0a045858cda013c4bc42fd978a1a6c17e41df840a077a1a4c205069107ce10281f2834f08140d344fd97922d8c27e42fd978a2cfc17e4581971a26d45e283a78daa0e9a174c2e9178505fe57f817f15a90e3e1c7853b0a6515265de869b0a91146e5e482ff02aa010c1fd43e795fe146a011c3e700460f721a0c5c90bae2caa0e0c1c1027a0d04208457f934209622becbbb00761312273c277058e139a29ec6630a79131e2638bbc8af70f240a8c151177915e63318823102913fe27f8bc480732efc14d823900720cfa27fc4ff048515de14d833e81232efc048829b058a009411c44f9972613e22a8c29b086d09b65c6895904d90ba61748551178e2b745dd4575813a111c1ee4467971a119a2b9c1a10055081674f82f91d39030610280c10ae23842060c0c11c5115c670d8e1d184638222b7cf551ea626945e2456b977a2cf41c34569977a2cfc34d8151116a0e1a2b3c6d9037107963e881e48ac32b4c6468aca83032ef459f81808a932ef459f88c10a910b1e5e082c704ed140e086850288d32d8c59e84a4883311a45e04383870603d607a814287eb2efc5b1841908c20fd22acc17f1021143657f829489fb2f243cc8af907d512d60768712885710ac5e944679342119a129cbc105923014129446796762c92222cadd08cd110e22284431ce239cc7348e5d1852396a181cbbd167a10a20e8c21b096900765e383bd03a2072c00e830a83ff0c0c1eb41df83be07fa0ecc1d91c5108160608e2a81bb081479040db81b6037217cc8c71779005600a82f8861b0284186842707dd0c063698300882b10545de44fb934213ea219c99b09f9105e20b8bbc866b1f4421942b58bae0ad20d9c3350365021e050808682bf2614120898f02bd0cf6286833c8a2314445e0434d869a2f0a209c99f0825075621381d483af109c0eb4203887e080a2aac091021d14e629c8bbe8a9f258c4b0813e8a9b2d84596410182022ef2242cb3f165101be0378bd28907120c242813c89f72e4c27d45498ee60e1a2a2cbbd0d36230419d421f9f62087a2a1c66b10210ec609f817f0f260ec217cc40f05f114fe4cd84fc81bb037409e43b18eee0ec229ec823102d14e614d822a87532d241d444fd967e13f229ac087027d095e23e847f0279021e046808704ad115e06680d3027904460878bef0221089611284568227043c5f88112899f3e6415dc4cf1f5a0aea298c71918be1c6a24ac8230929048e6cc8d97024514be4ac8a39141914b64ac85168a573cf461f8f3e86eb0dd410645298bfa2e6c5e043a79472288450c41e59782079463983a6885f10bc5de45278536043a292c19d034204f228dc17f159514665cd8bc08387070c63a826c8a2f285c63a8a0c89472cfc251451589462f120c6c96107dd00c60db800d066a00c4287411b823604740c6823086e73a041b98e5b1cc914461298c0104e50f0e06983c28a1f04f406383c2830719a43dc864d0305142e22a8a39003114264d085039442283a200cbbf0baa0c3a0e6cbbb050a0732133c40104cd0c165e1853b060905460a8878317750f1604c83c48a0302e405d813c867b13b42858bc902822aa419e44cd899a400227fc69702850ed65e4855f076913f65b28b2e88130a3420443e187c630d41f0414d813a0f8a070cbc501c2053227acbbb0a8213d227dcb3f165d13e65b18b2e87fb000c1fe814089eb00ec0e5430597860c9c18244f3846203ea19ec00302850b6616c833c89df09a459744e783d20fd2206cb61165d05460a8840d178d139626f801909c70c5c0a044e19e523d2478a835489bf045c049810e89bb02741ee43138e920c4a26dc1cb008a073226cc11b023a2f4a0afc15f0285135e5e28b3f03a513465e086df17260e6a0edc4b11fca063c23681a503b508962588224841b3f94258820c835706947f284b1031e11b40d59014857712c415d443f834a10fa1a4c46d069107fe23681fe840b11b4102420788da081a0ecc1a503b1062e0d2818a818306940604147831e11b40d2814683e306940c781f081fb06940c780fc8717089c1c5435d844e0d7222bcfe508ad087e258821e899f3f947f644cd9fca3fba180c8b5060106a60d481ad0279) (q (ReplayFast.packedGroup 6 0xa1c02085230a3e2cfc5c689a109562efc20c4041979215742a9826d12b20b4c2578419177e0e1c0a880410b1a066c0344041977a17244ac8b3f134212745e9812d079a0fe412280f508121172016c02d00820f0a034c3b10791018e00f8b8d1342288406c81ce803f039c5e08063177a2cfc10d8bbf003e2f244d08b8d0955018e1cc801f01ce147428985210a46147c5848069177a2cfc34d849d17820b2414382f9086e012c03f8bc90832018c0378bbf010606fc5b1838700da29643cc83da80d3039c5e080d6806716fc24d401f81ce2f0400f822104362efc06b858f0446165c2ad851d0a261484291851f1786072c0e0803313420d2c24f8bbd0d3601a4140401f8ab6154c0738bc10a3a144c29085230a3e2f0c0e5801f086e0b24025839900c616ec24d401f81ce2f0406b40178082005c08284db003e0c5c1fb8140816302c4389406986960d3c0348bbd024a01ba080c6dd0db22ef45a5810112161452092c465078212cc5a5830702a2099c44283f080c72f0c0928bd306a6018c21141cb850e072a140cbc10502123a106c88110fe11cc4c18142839716a40bb406f86960d3c034806e81d716942d48bd281cf1b7c0738bc3177a1a6c45a8b3f171e15a428e85130a4228844d08179070e05ac2848ac907ae03ac14281ca81d72684510869b116a2cfc289857d01d5072e3f6871482d70a8c07540e7977a15a459f869b116a0e1c5e18b8f0a3a144c29085230a3e28840b587c506761fb41e48435083a039c0ff858f0afd05ae0e584f502d505f62b781451c660814106846d031e06940be8fa883b738cc0a2856f040a076a182c56f1c6605141028227034a3f94258846d031e07ec19b41ab8ade38cc0a2820503550c0e2b78356857b15bc15e41478ade38cc0a28205028d0b2e71982ca801738cc0058e411cb10ae610b82b8856f085c15b42fd8ade3d7216fce331c790b767198e3a856b15bc7af42a792b20a9a0bcc17905690b5e064845c832b04b40ca40eb825a03aa160c87f08c100ae019802a856b0fcc202842f0af50ace510812c82bb05441c340f982ba0f1a039cbc90f1e01cc15980f9048d0a9e5108b970dbe10f2079cb970dbe22aa039c0f302060aca036c3bd00da0f2403983bc85472f0c216841c852705441f64275846e0e3a004c44f001109364d08484845714ac79442178456085c5e4907b16e241f2115c2d7177d085e83d85d720f907c67358372838f040c23c41c3910a09345df40eb90860e4c38a80b701d506561c380eb07e506365e0829b08ae09e20c1c345069100de5e18141006e0c1201fc653007e2eea03cc13d018e08b403c416b807e1c520b2c6dd12b6060a0b0cbc10536035c21b415f8536068c14280bd0bf209fa0a7c3110a65052e2e6838481fb03f40a2cd571ab2036209dc09d0aed04de06e8f3481fb07c407e84b91b0504d65688ca1159d04ae213837e824b1094215402581260092090c5d509b9027e5e088b5073501860ef8e7b1d21007679e815f1e7d001e5c6800707ce1b6400e40258806007a011c5a10b360b2200ecb8d06322bfc2b0800707ce2b2c3eb8023177e009427e89b705d22e345e286910a12288418f8a19013e11545de837f167e15fc26b8b2f079a0e6442f801f07e20fcc201815114ba0be4160801c804b2e340038023177e0f9c4db802508aa2f14284831f013e2ef45c68b3f0afe2cbc2558399056a2f22012cb8d000e0f9c4db8a1914422f12011cb8d000e0f9c4db84bb1782008c06c80d7039e28845e24023971a12ec00383e715fe2b2c3eb89b7178a2f045de857f0832288436c85fb039d001e003809d136a2e34011802501b2073c5108bc4804b2bfc4da84bb012e2e3405083610b02008c0038025026a2f0414d8bbd00c204842bf8bc482432f0414d8b8d052e086c2cd8039067e08e40b781c70a2e115428584a30a4d01862ec8b230b220a5a012cb8d000e26d404e80250bae172c5914025971a0c6404b80a106c212ec5e08aff0ac22eec2c08023000e2ef45e18025043615fc5e24025978204945de829b136a2e3413182f9050a0a1c28b81c308aa142c293813b02ca04ac01289b5171a145c51681c305d20484597886300c10096115802502820b745e28a21026d04ee5c68bc1053604941318285038626d428b8a2d050e0be45de82e904ea08fc442812100c22cfc5e241378d360f32095cb3f178901864da8b8d164a0c840a88060824304845de4125977a0a6c4da8001171a036422b8365042e05ac13a8145178e048659e8121165d001e0118b8d03862efc5de8b8d178604ac25d8aff0ac22f040a58bbb000e0a1409b4007977a2e344da8b2f026a008c18c82e915fe15845dd84bb1782025c05083610a2e28b409b82f9050e001c0308151070e1a6c5e24121977a0dec45f800680c32f1c23889b5171a145c22a8bbd08362f045e2837f03360a9c2848a210d36109c08589070b1a163c2c380d9079a03d40a783bd048a09cc001814105261174049840300c20db40908160800f105c5af8bbd15ae2b6c092837b08e6233c1f9869502861d844178006826f2e345de831905d22bfc2b08bbb09762f0404b80a106c200041518023171a0c6457f8561177612ec0a88bc5136a2e3428b8a2d177a2cbc5af8aff0a121a6c06c838707e2065409d887f1102217442c8473026e) (ReplayFast.packedGroup 6 0x2eec413821081ff03fc5dd40db988e036a0bec5fb02f90976193833883cb09745e040a983ca2f02018c0a9006101ee05c807a86670e8411180c3011d0cc62ea83de8657221411f431788d22ef2126c3170b9a093210cc219065e2f0a10cc219056a2ef210ccbc3171a0cac198841f084225941a883330fae08620cac0b703290c065c78300869f2f241db8c170765086614d821904e50b5617d82d4841b2eec2a0820c868b2f040c9845708d505365c9834480b72e3457b89590ac1006606b844707322efc14d8575029a027400c805b0072050208ec1a30fa62f02087c11d0882043a021cbc900860502178cbc902820c2c178434b9f360aea026c501027a013407d408b81162ef213ec0b704f905b60b682a9047d0d2609f826908150d164d0839486872f144d0837e811717e415a407b811601ea1a0cb3d135a10320e3c429038e050a09acaf902690cf60b78799067d027e5de88c1013d06ce34d8a210e31045e08b81b281cb2ef434980e485e71504256404386160bcc1db4035808600d40a54313862614c219dc6910a610ce629b836f06cd03fe5de877b075a03fc202404b8d36012a19bcb930afd00262e98008864b2cfc5924321979205b41da43199792172428d42f182c60ed20c8cbc902c613ac0c842df822e155212ec8b50dbe0f5a106c25d177502ce5df879901660fd2071c9810419028e05180e2856f2efc15b8bbd171a14fa079c8d50fa203ca15bc017037d083e0018831041d03ce45a80f2829b0e64223814c843b08b41e2414d8b9a05320b3cbbf0b9a08740b342b5978222d426842079e960ad206dcbc107460e9406d82b682230b041f8405f80be0bc41ef40a7808e0c2a046c09d022100c605380a309fd0046042808c801f00440078030834f069c10342b5856a3dca0ecc1d905bd030606082de85bb389c16e43178bae2f245b885d9177d051e096814680f3086403c430d8a9e12a2020c9a10081020e06c808282bf086c0af41d183a22f0200ac0110029068604b830c82a705440a9402b834200aa153c5050a0e08c20a5c2a7178d03565df82a9013a03540a5431591aa22aa188c21b05360d8a181c6d90dba04fa17eca310a590bde5e0829b043610da169cbc10bf6086c0b042cb88aa02b2093cd99024e365a122c4510475023604682448057034c01542c9943628b450b406f971e01ba15bc52505910ace4ac8aca854f0ef462983be854724ac1ff42878db203d405bc0b70e290a06555833c84ef0bf429584e083e73a540f9426d9c4a0b7211dc3a10475024e049840307bd099e7a382fc84bb00ec0e642458db2140a11dc09907b9059e0b3838484170b2c10541ff87120ada00ec355003a0c0a0f2c8d503c9077e59d8b2e83bb3a440ef41cb813a00e20e0cbbf0b9a08ea0dfc959000d06f617b83d08367024c08840bb809a02ec0d9419b8ef610120bfcb3f095505f61cc842d0196108a0b5c8b3177905764878a6e81ef2e342bf406f967e2c92025cbbd16960ce200bc0f70dbe2ef459f80171776230434d80f701b2147428985230a3e05743dd89a114422e340258419165e2efc096806e82bb2ef407b80d90a46147c5e489a102b9033e067871282bb2cfc5c684ab177e10642bf4147977a230422d8415028503de51080f6824b05f40a38f7b06f20dd207bc017177603dc4608bbc81ef005c5de869b167e057400b8bbb0a8a1474289839707922ef429085230a3e26840b5812501ae26842238bbd167e1a6c22d87bb0b1e0e6421182b3082a2e340a181ff0ca203dc21a415d93422e342848bbb08b61eec55d801f082a057209dc13b177d05e65c6850882ef2484249416b967e2e34592415d825a050a05fc399085a02fa092cbc1171e0e6a078c1bd0286197c078410187820ef4217815c81cf2f0406b846a81cb2ef45a5809f8f020e1a00fcbbb1046194418a4017803e2f1c00b89a101ce039436c86dd177a027c485837e81cf2e344d0801f178e148c28f8bbf01ce0364041834281cf005c5c689a11442073a072cb8d134228840e7409f87622ef2041c6df0831005e4d0801f178e119c00f8bc7013e005c2348bbc802f2f2400f8bc71676005c252406f82f203d442c885d0cc6097200bc55b0aa6007c5e3851f0a4601bc04f854501ca0a045e0851d0a26148458f8b650bae111c1cc841101ce0be416482770b1e064c00b81771785005e00b808281cf25645de869b178e2cec1c3817910be159c1bf890b14ba05fa05bc0b70e31039659d8b09171e2cbc5af8b5514421b7c4ac8a190fa2235456a8a2d115622c4264409f9342007c0378bbf013e147c2918bc708322e341a140d583ce042204fc6df003e2f1c28e851314422ef434d88b50ad605e44d08bbd116a1a6c00f8bc7167614840b5408381aa2f0a03fcbc1171e027a037c0d7177a03645e08b8f116a1f441eb406d932e0a9a034cf8f1f220fa41fe80e28093242c49583ee803f007c02489a1171a2c92031c12d04f9012e5c68b2480932cfc5de4041971a25641d3402d825a03940a1402596c62c9a00fc0e71782147428985210a46007c51089a1171a2ef459f869b0082086c2d0858f177e12ac5e4826d12b2073c28b841108aa064c0168a21079a040401280488083147c0738063177a1a6c59f801f171a26845108bc10a3a144c29181dd086e0b2403f804b05f2)))) (q (q (ReplayFast.packedGroup 6 0x6bc19b821b02be0e7412b8bbb05062f0c07d853b015a1154048808d01d202242ab81e701aa03ac153823f077222140914089837e02ec5e3853b016a02cc0d7853301120cb40b38078814f2f24178832105be029c16540ef978a06fc045833681c715940c640b98882119205acb93177e1b7c45a80a0814f0aa405340b38fa20792050c7d10629025e78f8f3104ed0206184848d0172020410e409591261dec123409188aa28e407740098bde0022021c191008502265c789a102fd01ae22a84470a2d017611b853280b3016402e806a80fb26845974077979211c4172406b87be31141f2406582362f2202ac30b02820bd41a740398446132a010cbbf0436006414d84470041009e5e1892b004e00e402a8bc7011626d40d0832f08ee0194013803900aa2f1c23b8b8f0dbe24ac04589b503420cbc0cc8017178901965e081af002e2f1202ac4131789009e01c8055004e2f0404581af05860364035808b0072009c5e081af01420224134805505860a6410d8511177a12dc17c80d916362f14510869b00c901ae4aa80890142140c5e24065832a06ca013c6df12aa009c5e2405580aa2efc4958af7055501565df8b63011202841348055085e2e345974055977e02240508269062e1204044809701420d245df879916c62c144958a91084e25540ed8bc2809308b4124403980720ad45de4039978601245df829b043602542e58101023e0454240808b000200e458f8b6102760c8c04e840109aa134c22b82e3054a145c22a8a390a4e0cc411d806b00aa01dc2658237029d00e65e28049012a2efc2e5829b0436040404e823900020c3c22b811509020cf419f84d500fa0a8c4958b0512e619b4162805502120194156803901220904548812f016a131c119842701160224050890b178e076c152844701d6169410182af04a20bdc00d82550426084203ec45514620f742c6817d17890126080811f022a109c04a8481160a24ac045800116c61e64548812f03862f0c03e811f022a01245e2407d978e076c03e84ed085e16342c1814b178a2cbc0a88bbd0f322c145b18a9109f62e1c5bf80e3177a2c1422a8a31145a02cc5de829b013a05ec09082f909aa0cac20240b382720be4129811d099602cc066821882732ef420281c708e6198c09c897881c70ab405a80e30d360c6a10cc1e90431076e5e3807d06f1070e04a848102022d8c3cc858f178a05f608a84271256242c5e18bc700fa076a080c089012e02841a4409582020b6413180948203022404b80a1069102565e1800112562c141558bbf0436022c04a817b02fa045403e82f9023e109c5df821b053624ac174809d0b9a05bc11c8bc507d60ac42098a2116322f145de8075082a1a6c0e18281020105f608f8115178e01245e24095823e24ac5e186df160a0aac5df8b93178a0e5404a844702f90b6615a8bbc85572d8c155426388ee2f1c2098bc484332f041318c1f04f106362e982a482f72f040c681b504a504760bd811d177507162a0836481fb03f410c8df6809f013c0e2412797860dac093400f897e0d6c00742cd8286125432880c90eca0f2a136c5f908ee14ca106c21b01ee2ef208cca23085a0a2a023c119008d03f607e826d05ba15c40fe415d82860b340ae4045841a011427a42458b920bfc122420b83fa082a071c0e3058108ae1dc8c310775080e5c986df05b1037606e822a83bb39f40ee40c18182394a005c0c1001503f607e820284bf03f421f40df8e5e19ac39880de827b097c09e404b80962ef2194c9a106e50c8e5df809d0a7107960f28bc0837b0c8c0de42a5854a0d5a12ec25d17850b1e14282c682d711441bb412785c20d9a058c439091102be05780b0824705ac0a88404800b048c09380050651076e5e38af706f506ae0d581db20510dee54883eb06f313b41e04377977e027414d81cb09c90c960458b8f064902d605a897284ef09dc133437581b21b7c1394373971a05fa1b2c32f0bee14ca1b1c579190614f2187cbbf0b960c3a163c1a3058d0866704839106c503ee10c80be814f13a42758231088e03ec26f80a6812b259410c850880432efc04a8021047108ae224844b04563cd20fec0fd03f907965cb81e485c70e642ba411b8462046c17a82e286c73844136433b94421b6419d41cb83962efa14ecb6113362cba147c28f053a2f4a0bec17d03b10986193826082072f1c3bf81031122222c26483ae85672bfc159436191a623ac5ea402797261422010c021004e0f8a1a8caff0a850ba65df85cd027502d605a897c84df25641a8426b8f021ff2132c95906a907665de8bc513422cfc0ec406f80de2f12130c53b080d0526174853b15a1005e29d80170a6501be135826f00de09941308363172e26841ca406f934201bc5de40f9829203e208dc11b09e213dc26c4257854206bc05e828904fd05565e4855d0902055209ec257027a08b40dec2db037909262e4824880fb14ec57c807c854f0a9c26c42bf85120f6203ec54b05d20afc5dd4075977a2cfc34d83f280a7014c03a807d17a50bc65e4846f0abe09c417282f10462011e02380fa86af114c1c64351972e0d421aacaf715950ce65b08b2283bf2d944cd81de826b1eec09a41d9978a1b7c51088b50d3606541c9403f807e2f0a084c66d0cd60a6c08440c183b2386c060818b1bee37d46108e1c8423) (q (ReplayFast.packedGroup 6 0x2f1405d801e804b000c0438a21060603fc29a401f816600940328bc51442265c00f8bc101ae000c0328bc500f60bdc1948bbe803f2f1459f88c10f761a6c1e6812d0062007c24a8adf15b2029c5c2835f01462f1434d8b3f025a0f34121809f0229029e59f829d0005028e32880af0192045a04fc8c10ef61fac25a814280cb027c03280248143288436c827d067501960018065178a28843dd8af90d362cfc12d819f13420ca41a1812d12c2153c0eb8303063e246c07082ed079d025e7948096804b02845dd80b3004a000c5e280b305de2cfc05080d5037d00965e289a117822f1459f8003004a2efc106816081432eec0018bc501660b4c1948bbe813f01045e2401d9eca2f1426780a31e520072049cb3f00062e3414e406b873e0b5201bc0c1006d00462fc801080b71b7c0744047808e2ef2021c013014d00ae56f805a8023120407d400381fa000c294811d015217e42fd80b2800f0314067400381da2f0c07e811d177a02845e08b8d178a26844ac869b167e288400182210b3e163c11184d701d62bfc003809f11820e5c3dd81871595001e5e18bbb056e001c0d1854100b9000e07680fd023a2ef40508b8d178a26844ac806b0d362cfc51083cd1792172400882ff012600ac04f80b5028e2f1c001804280572f2407e824517822f0c5dd81bf0056040a008cbc513422ef459f869b023a2884096834312b20044460854902ca051c143831d05ad004657f80ed178603f408e8bbd01422f045c68bc51342256459f869b144204b426b834301d62f245dd82b7037e12040d1811b04a6073c00882f9165e03641f980f505ae216442e8663021611ac2ac404388e2010a050c8b5171e1b7c05040ed977a2f14076811c8237068c0e240b5978a2ef434d80b5028d03ae08f8bbd178a2cfc08e80fd13421a6c5e4821b03b228845c6811b177606040a3888501d602d208fc1d9178104760ec8bc101fa04742fd85f90165047607e8bbf03b22f0410d82e902de2f242188bc513422ef434d8a21167e2e3457f811b17761eec29e814682372f0410d82d301d2073a05dc5290bf602ea08bc761079501fe1cc8301004201fa077c8c101dd007e5e2869b0376007c121411591161242084c4cb0121040e24180fa82030c0c07fc64d086903f65e28b8d13422c9459f8bbc81f70c9c17940ef9046194413540ed967e2e345b2807c81d702742ea816c81d32f0406c855081cb0a841ba40e39782115c150843681bb2d7c23940db833a036a069c68f053d002e7ff800a809f034c02740d593361532060cbc30a760c9c170836b06a502e670480b88177265c17e40b9977637d41c8820a812f025c7b740b595fe1eec1b140b3815a06fa058caff12b22e3456e8294803b133c1a583e9003a0d62056c9ad171a0bf2044c25f01f9000600080f71789020659f8b6300f901ee4d68b8d067101de2d482be80db1b9c0dc405b9706016a033c78115ba0572005c1ab0015019656e813480032f14020800080c310b425e842280b7287c46183a8809b2cfc14e400180c22f0400085f90a52118c0598bba800301845e082a1009a000405e8297177e0ca45e2404d80c22f042318bbb000206bc02d404790fe066a000c061178202f41508bc508c62eec5e48b3f008e092c0d7846b0abe088c05a8bc70f020002023c06117820a84023839f0b420e840324047978a2cfc030846317762f0415080bd12b2019c0308bc1017a25641508bc90b9201b42318bbb08e201dc0268bc90b9201dc2388bc1054201b405e8047035a02040d4819300f6026413c849d0282043c0b180b0809b0a440fa851105120884111804d04e22c245c6856080cf2f1c3c08add03f22e3422280670d2606c40fa406583521442026c047179201940a0804d022e02e423d408197920bec23d80ad09d613ca000cbc1017a0a840d78463177607d417c824b1792157c240846b044602d45e380e50b922b745e180bb068a000423d8089010102d605a8bc281032eec0f78add010102d605d827481671eec15940ad83c2078c1fd406d88a611d2030cbc500da01ba005c3050182062c70881fd05ba393c0f881f3026e081c7c38f9d043e133480b8e6500c23c7479882671ede3e0c7cc82bb1ffa404c816835d03fe002c22181a701ba0af4226822508b20e2c05682b9213102b610081f7015a40cc3008518815b02b42b781451c6608142588fe5031e11b40d2822703f640d40599051068e411a059c16920b902b6056906705a241d2056c21720fe07b484a81712111029e006821c811302245e34095812a2ef2004c563001102462378260811b08ac5e34043979215b40214089921e2ab413d4081875610a407f814280df06fc037808109022e4c2bf8bc481032f1459f8bc900de06fc05981af13420cdc19284f9091a11dc245859f177e2f1c14c8089018e2f0c13f82f9090e0202044c06f037e2f245e2833708ee2f1c59f89a109f62d6c36f88b506861a6c51081b3121e02dc18380ed0266050c3bf81030391020623b8bc7091602ec0c98bc516960202037cb9300de022456e89590a1902260df8bbb016602240ec815f066e2f12044c0f3177d01be36f806f172625645e289a1074d01be5c980b3016a0a645e3806f037e07645e2824d12b2029c0df80b3178e03bc4ac80b517262f1412680e30532027403781d9021e) (ReplayFast.packedGroup 5 0x64118847f005e00a402f82e7011900665df85cd0436013c1168004802f0594181850280172f0c5dd8541007613140a881a3039a0a140228bc5178e2d2c2fc80010442088c02e8153056e05640ab8427042a05d4104829302e602f45e485f90a82068c02e8071046e17245df803b178a2f1c5a58001092e0144107800b00ae061434d8aad0221002e28781d5020e041402c4007865a01aa002c0bd02d5000e5de800301262f12001c003177a03dc5e24003803e2f0c5de800500de2f042fc81af003200744ac82a100f6001c11082370005001e00f8bbd000a01bc5e085f901ce06bc072895902f22f12001c21b177e000c5de8087003e17e423b8bc315ee23045e28a210d36005c023800b084e0b6c1ea80070325007600c8bbd178e23040258bc4803300642e68bbf177a000c1948bc480332ef400c800306522f1200ccbbd000a01bc5e1801f00322f042fc8bbb065a2f045df821b02ce038a00cc01f17762ef4002806f178217e45df821b0032122c24680e280332ef400f800500de2f042fc8bbf043606bc5e185410a6607ac1c24005803e022c0024007800e1a6c51088c10142034c0948131007e16141e1400788160092002c021177a0014001879911822f14510869b13422cfc0968af90f76001c1608180801728844cf8101021900165de82b51786007c002832700062be401087bb177e17345de88c100162f1c0328477178a288434d8b3f1342074c1e6812d002e06dc0da84cb045a026c1f0845113ca0bac1ee828d00e6050c01880a3013e02dc0f480d080172efc10d85cd178a2ef43dd8add01de2efc460869b1696027414d8239012a019a002cbbd056a2ef40028041178900160018af900421eec5df85cd013a086c14d833d0a7a08e40e582e91e5239146b680891cba117c5de88c1072238247bd801f17863a240028bbf0436000c57c87bb0b9a2ef4460805b013a0a6c11c833d0a7a2f14510869b0366268459f83cd012a018a002cdf5017207740588bc71fea14ec5e28f6514421a6c59f89a1012a074c016812d000a130c0348e73048e050c018818302a2056c6c18019012e052c7d28f8309823c5400e81252012002a033cbbd0f02000c460869b1696091c44b8066804300845e28bbd0652000a010cbc500422ef4020cb970dbe2efc2e689a100fe0e52010cbbb12b22efc00f8bc10bf2068c0418179177e2f042e683990082008200fc01f1779008e5e080db0045007e00f87d1003e2e5c001895906a9001e0578007102d028e05280af0599027e00380af102901ee5e08223019a09ca027c29b009d019623e839f037900c636a8312803f2f04032800300f6))) (q (ReplayFast.packedGroup 4 0x3c200bcbc708ee2efc10d85f9074200cc193801d04ba0d9c01a836d051e08ba007c21b08ee0c9c2fc80650996144413681e901e2056c01b80f9001e04f200ac007171a01345e240118042001c5dd87bb171a0994013895904b6005c5e2400b800e002c0df80b1177600845c6815f177e02045e2400b800e2e341a04007800e02b40df4007979200845e1800700222eec00580b1178d002e5e480070aba2f0c1938021090217e429d8091036e06d400581090072031c0aa8319009208b4047849904520d9a005c39f05b60052003cbc9004212042fc8b8d178a02f40058bc5017a26845e48021090217e45e1853b000e068c16383690446088402e812b056d002e5e380b117760b1c1b48bbf03be002a003cbc9178a00045dd802b12b22e344d082c9017a2cfc01085f91786143456c800700361eec4d08b3f12b22bfc5c6852f01be065c00c401b803e06dc0da85230072132c02480430312006c0c080dd00f9007e56c8b3f08322efc03e8b5f16aa11cc1278074803702645e485c9054a12042fc8bbf03960c8c14d81d1004a007c029801b06fa0aba010cb8d00422f12012c09d021d00864d08258803f2f241998054803b10ec2a385e900ed00665df821b05d21cbc0b78350800b2efc2e6821b0396027414d82e9017a2f1c22880050226) (q (ReplayFast.packedGroup 3 0x2eec5e187bb15fe00044ac8007065e067a003c001178602fa002cbc5171a15fa000c001029a2f12000c001000e00845c68bc5134205fc5df8005000e2f145c68b3f053900160df80bd0bf20b1a000c959002a00440058bc70002001c57c8bc3171a2eec3dd814904b6008400e82950ac22b6456f8327024e2f1459f89a102fe2efc002821b0516046450d800d02ee129c5068009010a01b427787370e6a08d2004cbbf064e1eec186813f007a02ac3f2834d047a0b3c1b7837106da07a40b78009038100365e38bbf0b9a086c0028065001e003400980c30742023c04d807907c200dc0c48017084e0f4c4f289e306c2) (ReplayFast.packedGroup 2 0x2ef415a8003178a26840008bc5000a2e342fd8258800b00040048007000a0a14005831101e62efa005c005034609bc004c0070002032c004833504420014142800b0446111c0308bc280132bfc4ac819f0002032c0038005050a002c0048bc2801716840114009885a0cbc1c04007978a2e342bf4005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080408009000000480002000000000000000009000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080408009000000480002000000000000000009000000010000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080408009000000480002000000000000000009000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 84, 87, 157, 175, 178, 204, 207, 219, 226, 235, 243] 0x8080408009000000480002000000000000000009000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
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

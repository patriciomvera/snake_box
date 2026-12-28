import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1a7)) (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c631461883)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d84b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1c629451883)) (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c6388f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4b88f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023846f8d1)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d22c454889)) (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x10ea1b)) (.fork (leaf 0x1a625c49883) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x104151) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b21642b819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215c23817) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc21742a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x14227c4e899)) (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622a452889)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf617c2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61b435863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xda19416825)) (.fork (leaf 0x1422744681d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426811) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437831) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc59833)) (.fork (leaf 0xf21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x85)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x1822844e821)) (.fork (leaf 0xc214427811) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3446784f)) (.fork (leaf 0xce18c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xae15429813) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439853) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x202304588a1)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744d895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xae14c23817) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x19224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822c456831)) (.fork (leaf 0xee15c23817) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1622a453889)) (.fork (leaf 0xe615429813) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1662ac51883)) (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1622b45588d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x1422744c821)) (.fork (leaf 0xe214427849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762b4558a3)) (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16a2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe15c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1101ef)) (.fork (leaf 0x13224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1822844f89d)) (.fork (leaf 0xe21442784d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1141df)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d22a452889)) (.fork (leaf 0x1a616c2b853) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xea1941a825)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426811) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2b44682d)) (.fork (leaf 0xee17c2c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4d897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822c456891)) (.fork (leaf 0xee17c2b817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15229c52889)) (.fork (leaf 0xe615429843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61742d84b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1c629c51883)) (.fork (leaf 0xc214426849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1822844e899)) (.fork (leaf 0xc214427849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xee1642b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10e1b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10d1ef)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x14227c4e891)) (.fork (leaf 0xc21442784d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xde1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x12e25449883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61b43584b) (leaf 0x130830))) (.fork (.fork (leaf 0x10314b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426811) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15a2ac4682d)) (.fork (leaf 0xbe1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x10f195) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x10aa13) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d62ec568ab)) (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432845) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xee15c29817) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109145) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x15226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15623c45883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e22c456891)) (.fork (leaf 0x1ae15c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1c62ac51883)) (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x14227448821)) (.fork (leaf 0x1a214427849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3446788f)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32462845)) (.fork (leaf 0x1ca19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122814))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43685d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1c22844f89d)) (.fork (leaf 0xa213c26811) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1a433827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722c454889)) (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a31461845)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61b43584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21e42c857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xbe1642b817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x1101a1)) (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842e821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe15c23817) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229413b4025807a009c0128b73067e2dcc236821517a22dea28ec9ed04ed085610a8b728a2b091c183450b936e26e45c444fb8afa2fcc2bf44ef922212d2275c9f3114e1e6c3aa44e98b422fe42d144e193d229dc52444df93e209da201c40316ed13264518b7c898f0a7c35844bf867e0c3a25dc65716f912d652d87a10fa5125e1d783a904e1121e2bc8581016616b413f448596e60664309834a89070a5444d882f105111fe0cc859a88f32df444d847796662c6223ac31b048e0c2a239c23b061d11c61878be9061111be24f849b04fd11b61078b7288d72ccc59b845e88b72c745be4459937626d414044538a52197a222c45308aa09c221fc0bd054910b609f814104fd10ae329842988a2113c1384427888210f413844258812103c13f4423a03e40ba1a8c3511cf90fe61a88e7a87ef0d4473c43ed86a239da1f2c3511ce90ae615c8d9287bf0ae46c843dd8572363a1edc2b91b190f6615c8d8a85a70b4c6c243d785a6360a1eac2d31b010f4e1698d7e87a30b4c6be42db85b6359a1d6c2db1ac90e9616d8d6287470b6c6b043a185b6357a1cfc00b1aad0e761908d0087370c8467f4399864233f21cbc32119f50e560d38cde85db0bb4667439385da333217ec2fd19810cce17e8cbe859332c419982c919450df61998c9e86f72db439a40ab96ce02aa1bccb330eca22ea1b0c51302610d7e4f48a77147d0d76225827086b72ddc3088359871e0fea1aac2930ebe277c3aa4353826a2dba1a8ce71000239ca1a6c8d711b2236c46e8281139227345c4434b84162dca1a1cb6f026200cc09b433d953e2a8413b4317886a126c1bf849285bf335c66c80a98ece02a45bc42db9ab60a546ae42d39af235ec0cdcb7303362dea161cd69179635aa160cd951b2e0afe0e78b728573361c14c8d888353351c6a28bc31a35002e0058d411a61002e19e81a90642340c16c8cf5062e33941768cd505820afc16182d305b60ae4005902d20563192005c00b18e50ae615c8c8085b70b6c64542d385a63262161c2c319510afe15f8cb885830b7c66341a986420b640d382ed05fa345c68c8d051a0e34046788cf319ce33846678cc106860b241608ca11946327464881a9191d0d0e6588cab024e2dba19ec32105b2069c6958d2d1a360cd46898d0119e6337c66b8bab19b10cd668d8d051776341a199c333191a0a3c647433385823242190ccf7052e33e216cc1a7062e338a0d3c32106660b6416482c1196632d46568ca11946327464881a7191d0cce17e8cc286430bb46684317862e0bf416f8cc4862f0bb466942fd9976000c65e42ed99920a4c66542df857e0b6465b42bf85860afc65342c385a60b0c64b42d385b60b4c64442db85b60b7c815902918c50b7e0058c7085b70ae463f42d9857e0b2465242bf85860afc64a42c385a60b0c64342d385a60b64814902718c10b660058c6e85a70ae463e42c9857e0b0464942bf85860afc64242c385860b24813902518bd0b260058c6c85870ae463d42c1857e320c16082c32046408462d42c3801631a2160c2b918ed0afe15f82c1204a408c62e42c1801631aa15fcc7905732dac63a400b96ce319a004c0091836002a159c0091832002a14fc009182e002a14ec009182a002a14dc009181a002a003c00917da002a002c0051732001a14cc005172e001a14bc005172a001a001c0051726001a000c0011722000a14ac001171e000a149c001171a000a147c0011716000a140cb6d16d22e1213fcb6b16ce2e0a13bcb6916da2e02138cb6716d62dfa137c00b16c20022131cb5d00150966547800a846325c4003422b9286000a104c78b000d07e63a8800283e71d0400341f18e7a001a0f7c73b000d074e39c8006835f1c2400141ad8e0e000a0d5c705000506a63818002834f1c0400141a5800e1bfc00241a3800e1bf400241a1800e1bec002419f800e1be4002419d800e1bdc0024173800e1bd4002416f80061bcc000416d80061bc4000416b80061bbc000416980061bb4000416780061bac000416580061ba400041638db600220b0c6d70011057636a800882b71b4c00441598da20022097c6af001104b63188008825718bc00441238c4e002208dc5230011044628f8008821f1474004410d874a0012085c3a1000903b61cf800481c30e7400240df8736001206ec3990009036e1cb800481b30e5400240d78726001206ac3610001034e1ae800081a30d6400040cf86aa0022066c3530011032e0d78004819306b400240c783560012059c1a9000902b60d3800481230694002408f83460012046c1a10009022e0cf800481130674002408782de0002042c16b0001020e0b4800080ff059c000407d81c2001203dc0df000901e606e800480ef036c002407581b20012039c0d7000901c606a800480df034c002406d81a20012035c0cf0009017e045800080a3020c000404180fa001201fc07b000900f603b8004807701d4002403780e6001201ac071000900ce0378004806301b4002402f806a0002016c033000100ae0188000805300b4000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24ea22fc45f16f11e4600089448db326b45bb42b385661b623c7ca1116f11e365068b7886c700041b14749941e2de2001c0030e911e2e4d98b768f130a540b8445d88ba2de2230c46116f1118e2318b7888cf119c5bc446588ca2de23c3c293012500e61478038842308445b943a7800a0e9a2cec59d16f516962d28b7a8b47168c5bd45a18b422dea3c2c29903611e0e14e8632841b08345b94081800602023c0c29510510aa61548b74854f0a9c5ba4357800e0d5a156c2ad16e90ff61fe8b768eff0acc5ab4405880a2dda1fdc3fb16ed1df658e8b7c8ef72c5c5be4777963e2df2372cb1b16f9195658c8b7c826704cc5b7413182622dba2dbc65516f90e9614987548013002437243998b6616dc5c342fd874a0e646a781a91aa22dbc6988d351a3e0bf468281051a0d0e661cc8d308eeb295c3d08a408ee30ef41e182708edf2dec34f8b7b03320b623b5c10101fa09c23b4c90f0eca1f5a3b3cb73031a086410a40ab815202aa3b1cb6f0692018409845358a6a09c23b0c0090d861b9209bc13716dd1c263848cae87330e6469c45258a4a3fca3afc5251fe10b7e16f8cda8de71bcc675475796ea030c1a482a48ea70a245e6828c88233b842088ee28ea30a4c220820e8e9f386c46f8e1c8e9b3cc45148f328e97386c4728e1c8e8f0d1c28c81328e8b296c5204743868609fa3a0c3bf14811cfe72b83471ca91cf67148e2b1c3638747078beb1c0d1cee77089bd1dc51ce65158b888e6b232c5ba4733800210d43734731871e1692397c1990b451cb61ba8b788e572dd434f80bb054901a60348b6e8e532b5c560472796f211bc392cb790866138c233472189ce13e426f8a408dc7116437182808e33040c36583108427084c5b94711868e2dcc5b7861d00ce0d2a387cb2d164e2e22386cb33166e2de41ba85788e172df428f8b89164e2c6a2cfc3750cfa15e22bac3710b5a15f2200c617037217921cfc85710ba09da1a3c34716dd096e12e825b04e10e6e2ba8b7c872b070c183433588022dda190c85f10c209da16dc59f16f50b6630e86b085a70a3c38540d595aa2612043c08701aa09c2161c9df13b609da09dcb6f06a62ec409d42b9893a12645c341a79dc21084771411f9486313c51f400b85861c3415c82d305da35dc16d839b072a002c0d382d90642355c6ac8335023e341c6a387b719b1047e66f8cf3073e34146a28ce7023e2dba1cfcd0119de33fc68a8d271a6234f21cac3951a1e0e7c0d48d2287370e7c0d4839b1a4e34fc0058d588e1b0b046d042c39b6a36cc38682c31b491c361768d7307ae0f7c1d6c2c11b3d0bb61d6870d073234fc176839b1a511c366aa83991a7234c21ccc2ed1a4a348c19a82fd8592342a176c2c9072a3442164c3990e1a1c3c17682fd0e120b22387c2df19b91c363798cec8e132dbc655806919591c1e73180071cc91c1674e80051d3d1c0e5b78f670a323d92336cfc315be3f12292c5251fde19b47f645258a4a2df2380d00f056640421ced017001240621cdc3951a2a0e7437982d919e10e561cd870105be0e52380c6f319dd1bfe7488b7b07223a3a152c2a516e91bf629384868df72dcc30986f708de1be60c7821904251bde5b9821d00b211b237acb7d004e137c58b46f399ce031467446f19a8a351c40b88150501083e04f80928417296c38a897c81172dcc105808b041d1bbe38f86ed94b625f2375ca5b0e3e25f2374cb7d1662224458e46e787120ef41b146e392a62612370c00107620dac1b146df93ca1d743aa46dd95aa2b1236dcb790dae314450846d794122de236acf311e6612845178b788da72df458b8c5116390d76223835c855f0abc5ba46d180d601bc14346598cb22df206dc48b01b61242358c38f0b351abe54b8a9904ed1ab603183fa847f08f411f82708d5705fc10c81e88d5308fc049406980d22dca353c5f10a6615e2351c52b0af61a762d685af04fd1a6e07780f304e117ae2f585f5170d1a564e389d105011a2e5bc895b14a6277459786668d132de45078c4b1421199e5058b788cc719a4298865e85570a94155808d0cc30adc13f4651945a28c4140452f96f614bc55f464d830213ea323c5af030215f2321c5af030215fa31fc33f036a11c231ecb7b070e16b431cc5a517a2167a2b2c4370ac918c65388a7d171118be1c384ab091918b640c881b171118ae3ae87d289bf27cc26f462993e22902313c79b13e62902292cfed1fde149459a8b788c0f18443034625929e188e33e845e8c3323ac5c443ff87fe2dda30acdd11bcd182670d82bb1c39181e1c78406827304e45b7460594262de22c6c5290b19147e59f851e8c071d5c27545b194b616c22fbcb73042a2f4423645f396de0cfc09d45e99fae0a747ec45e797ce0c1a250cf3109423cca2f1c3490275176e21b8656826b2dbc5d78134818b03145b745cb9e0a3c622e2cf7105363dca2c8cff90b21170e5b7833f0269170629d86528b631e84521429f853e400a2c8c29f2001156e2ad8b788b1b19a432e45758cba2f94329456f86122f8c1824567932e25fa2b2c6690cad158e33786588ac32dcc10a846d17a22dea2adc46317e611922a7cb730c2e11b22a3cfa90b623eaa292cfed0cfe3fba14fcffd053e3ffa012c02516dd148e45688ab04ed14764f7851c8a4326e4570897e8a3f2d0c5c44027914e) (ReplayFast.packedGroup 6 0x7ce4be81f31309221e5be82470cde16da442cb7912b62cec333488394ce1c7c3b2891b0fa522065b78103067e04da3abcb750d3e06643ab487f96de040c19d813090fb1a44350877a90f32bac5678ac8909719a4425487783ca2f240f5487596f20dcc24d846690271164473881290e71c54169418d96ea0ad40c682ae90e306fc13846258c4a2de2437c50901d6136a436c3390621215642c885504ed21a638b82d290cf14b429582708a8b2a8c5be854516f5219654a839b0d222dea431c1790d5306543c440f1889603c43544853929a1e4233fc90d10b62412114c67f0cd21b92111c223045211ba428c24f02e1213e5988654909b087402587a8855f2dd41568bb5055d212e33f86549093216c56b8aca8a6b14cc29a484796f220d441280a30ab521160c2860106ea167c607857690870da41b140f5808603d40db803890830e341b1458d8b1a2df241fc18103d120ee2ad883503d120de1b68362906b086410e846e8327064c3c448318a861504138482f8c0220b60c2882983c22f540f1482783d6209610c821d04fd208e053845e9043040c28484da903f216c56e8ac08c7318e45bd46a98182026c354472990b61ca240ecb7d165e2a5432a44f989f229a45bc481b878a0f1c138481595362a7413b48138a16238422c48119e7e3d042508f25101f3c1c78847e196f616ac34385a48f973e2c7cf43ed9f023d741f647c99e6e3d223e3cf0d1e4d1f167868f208f873b9c77e439387263b423e0cebb1da11c1e75d8ed68e0b1c1c38247599c4238d239fce211c750f461e88e0a8e6f37d470547019bea38421d0c3a11bcd0b061608dc28dff36a46e146cf858236f2336cda91b790f961e987cb1dd10f4e1c9873f1da50e4e336839307a60f94743466d8dfe3af21c9c66d07261f24726466d8c061f1c71b460387b21f1471143d987a21f0c70643d187a21f046fb43d187421d646f443a187420f646e943a185820f446df42c187420b046d540ef8a322a2a049c29301de027412880928bd30a4c3b686028a372bdc39b40af8a3602ba218c6cf08610b2616487e086670b2469a83330e0235321d0c2c9074219b469b45258bd214923e8c5e90fa11f363e687d0901b3e9c7da480b9f4a3ed2404cfa71f65201e7d28fb2900b3e1c7cb48039f0e3e52400cf5507f11ffe7978f448ffb3cb47a247fb9e5e3d0a3fccf2d1e851fde7828f1a8feb3b7477947f39dbe3bca3f8cedf1de91fbe1ee8ec686a339041a847ed9c860d423f5ce191c591fa670b8e2c8fcf386471747e59bde3802005c00b1bbd1f8e0058ddc8fc334d41d042c98fc20b2468647e19a1234821ced00707390f7e802839c87af401c80543ada00a402a176c2ed1b8d0df61768dc480170bb40058dc885fb0df46d642ed8fc20eb41ef83d705fa0bb46ba47e186fa36c23efc37d1b5d0e76804839c853f3fec14f45259fd614923e8cfe90a491d7e7f3875e8f9f3f943af45e99f8217a23e6cfbf0bd11c267de87088e073eec38446f39f721bca1fccf6307f10fde7b083f68b8b3d7c2e287031ed517162e28f768f973b3c39fc6ff1d710f7674683dc87b73a2c1ed43d59d120f52382ce8507a51bfe1f2873f0e0a3a0c37f8e928e0b1c14750473f9d563ab21a8ce5306a10e8e72883a2872f393c1cb47079c960e4a1f2c7c907ca1c1c724873f1cb11c1e3838e668f9338cc3e3ce1f0f8b38243e1cdf30f8337943accdcf07b336ec1e8c2c11b4d0e866a5833285831c0416083d907a235b46a483a085830b046cc47019a6619b66848d1c85bf327416f442399360b7a1cec423073a1c0480a439d873a4072211c4230cda1c04809466d873a406a2f4c5e91faa19b47e545e98bd23f7a384c7091fa619b47e447098bd23f72379c6f31fa219b47e346f38bd23f6a1fcc3f90e063dba1fcc5c51ef50fde1fb87031ed90fde2e28f7887db0fb43818f6887db17147ba43dd87ba0fb437f8e9a87db1c1475443dd9d563ad21edc3db07ba1bfc74c43dd8e0a3a9a1edceab1d650f561ea83db0dfe3a5a1edc7051d490f567558eb087a70f4c1ea86ff1d290f563828ea287a73aac757435186a20f4c39f8e6087a71c1c73743a387f20e8c39f8e5e87471c1c736439787ee0e5c39f8e5c872f1c1c735439387da0e4c39f8e5a87271c1c734437d86fa0f7417e8d7107a90df61608d9c86670ccc1ed83d3074635ba199c2c11b350b7e1cb86f305be0e4c199837d0e11146628c8b6e85570aac5ba442b96fa1a442154171852a07240c981708e730c640c2828a8dab3cc479986d50e711d5614987590ea91efe149809b01251eee56e8ac28e5b2cc459b8b330e5a1602398cb7b0d221cc2373c0010dcd1c3614a852d02f605c236fcb310e19197614986de8acb2df421b86690aca2fa432e47b98aca2df2354c2930d5119362d7864c8c670a540e3819502e118ae3cc862a89d70a4c275460b863611ca2d9cb7d16622a6c58c429d8c160a742d984150c651ede2488bf90925083e07d8293017e10e4122820e8f631ecc44a83548f5f12545d8848e8f5b1f5461387da8f570c1c5ec830a83630a642d7818f043206040d847a983ca2f1c0f3465796fa19745f48656826b04d409c40e3852e038a32dc65b16f9194e3298b7c8b37166c5bd47a791a62dd23d2c8cf16e91e5e4688b748f2b23345ba4793800e))) (q (q (ReplayFast.packedGroup 6 0x2dec30985a28b7716ec5bd4b178f6a1ecc13b4b1596f20dcc57e4b1182622edc09946a983921aa2584cb4516412c161c887ae95ff12445fa848e95fb2de42338ba908c12bee1b9827e95f32974520413580b604d257bc90f0eca1f4a57ac61316e52bce0ca859a95e305f41424aef96e6016419b821485532dd41568baf05512b960338b6e95c32dcc1088ba104252b3e0bc8acd864e0a12563c7a1158b296c5204abb95ba2b2a55cc03102752ace52e8a5308bd2ac61a4834a89df1c7c2774aaf814a118a556c35300da04c2551ca9b0686036c13f4a9d96ee1cec7754a9b96de04fc05c81369527030c245428994b6290a056c285015a0a220c5c143028a2e1a0bac17503161e22421c435071a210a548c10d04fd2a3e2d683710aed2a2e03c8073050528a60c288dd808e09d60e081e284e709d4139857888bb2de446e845c940b2de40538a290cfa2376601845e9173297428c84bd149120065b9818f043208423efc29905010bf645c8db916e636944a282fd1b823752379ca0510010fb646e8a0507d9108e21186f28b8b28142e2470591721f7a301c8d70e090f5646b83d485bf22e416f86031c750f6e46b83da8fdf235c3f7437d91720df2544c8b905f90b0616f88b905810bb645c82ec87a722e446b82df07a50e4e16f88b911ae0e4a1e8c8b905be0f421ecc8b905be0f621f2c2df1172235c1f28efc8d9f0b7c45c86ce950f0b7c45c86031c6906a645c82df03511f9600587e48f9b108c3e64525884614923e8c4230fa11c2621187088e07108c381480591ba2012401c8dd10050fde50283f687f328147ab83f8950b23747c14a8391ba3e12535c7990f3a09da4aeca6b0efd0dde4ae837716f12a063cc879d067929fe0cb878894f70cec30545d18ba22b7c5614a7984e20d7453ac38d091529ce13f869d06e615ea537c1e3007a07a2534c1c7039609c2530c199055929661868bc1061d29565bc8277146a252c3334a3b912e22445ba833904aa2f041864a398c1238a21c8c39116f51e363c68c470e9128d64f189e504ed28ce3098195069528be0268327105d28ae5bc843308de156a4d4ca57135112b670d82d11c39129625284ad170d0ec61d883b704e128a65bc80a70cfa1172513cb7d11462d143bd4a2590fa1a7c511c8a316e9288618d87aa943f2de4273855a85932de478484a105910a9e5ba869f03320a9a185c33b01d20c2a1d0c2df117236e41d04a1994ae1e7c5204a17881610345c34a1394ee292a15bca5314810a3605082b7051928460c28a1092c719f44b14a11809a18040f642559122225c5ba825506720c3a507c4111daa3adc75f4a0d9dd63bb42088eb70f8127fe14f87cf0b2227fa505c795187a1cd2504cadd1181281e36586d28b7b16f45bd47e395aa2b22005c8b90fc6002c6db894480170df400548dd9efa15147bf48b99ad2061c6b5442396f622e45b942df85be1c8c21148d791ae23745bc4a059eb629b47ac49ffa01a0e72472c0e9067e23924fec1c30c2217924fbcb7b071e27d6308859a93ab010c2f889d1830a078a4e7c1c1135d015e02b802500710b6616c8b7a8b1b2df4348858c939b2abc55682808c3f187c3098ac2839f07340e78ac0907f086441f48b581d222d24e5c94710ea09fa4e4c61f0c262b224e0c38709361eba4dfc06116dd136e27384da936b0e3c282849493672a5459049b196fa27a44d649af808600e24d6cb7d168a1b924d5cb450d4212524d4c7650ccd015601280550071268e30985e492732b5449c49a1930626143918adf03c5267e0e6899b867e15ba4c7cadf12fd26361b68974846325fc118897c92f31c8c01c81c092ef2dcc0328b730c3a06640e5834a9243248418481b492eb0e2c1b14973808e00e24b8c69d09d1025605a8094898f1a1c263496f867e2dba4b6c59b0b460e1c4b4c0c904fd255622c828112aa261246ac8d51309259e20b827e92cb3ebc7d885471f323e724b1c0a7125925867ce8fac845f372c1178dcc92bf2dec0c785af09d1256670d88e91c39254e2fe895292af19c426349538cee0aca199c8b70c710b267888f251e7506a616481a90665253e75f8ed4929306d44a0437992360de24a3cb790146127c2ad49459b9608846e649439e6212c4799494184fe20940248876927f2dec16d8bf70b4524f613880d10af124ee5b780c3026124e656f891c926f02841638752926b1a8434886e4926737c46fc4931808621da496c185050924ae335865e913f26ec44f4929867e0c22415c39f105523f654f88fc924b386c4768e1c8ca33cc43288f32923b06142bf4919809e21da48bcadd158123fe1c6859a91fb252c3c848f38c3e2dca478c3c1077609c2475c24f04a209c2473c243048a09c2472c31f036a0c22470c0590419237673f83771d01235e73f895d1d0122de2d588b6905720ac3c048c591ae2312467c8cf16f52356610898291a7256c06a48d1809209fa467c38d0c7123264648b6e919b0d0430d80089197186c5c348c9867e04c2462c8dd1711230e7948f3e812b02543c340f580ca03d23c5cb7708b20a044b4878a91830e7c56048b99f9a187c7e748b78b522e1a45ac31f0c7d22ce46d8280915f0d045c348a987820eec12d48a59bf2383a44fc71d15ba22664bf8c471301225622c828112aa0352445c75b074922261828bd70615) (ReplayFast.packedGroup 6 0x300e601848c88e70c642394c3f987e1dea5c5c2c91715323623789c1092202e413f4c37847629624d4c9a916f101de22f807708cd065e0cb870c872f30dc1cb4603986e180a1d1cc3707451fb661b87ec86a330dc1a843d3986e0f4a1c9cc3707250f9661b83e4991719f40c28577181e15e2644cb4511221dea61fcc3f0eed321e5bc827f08de0dbc2324c8584e205ec64147df8fbe09fa641c8670d3a13ea1bfc43506c70dfc1b14c818202018401c4c5194b6189c6288a4098ff10a425d4c7d887627845bc42a185460a841a545a78332169a038c49500e2122a63dc6910d421df263cc06512f131de18c886c98eb10cc21d8a4088ef2df44ee847698e72dbc03388c898e3061418c88e7013e0a12126c24d08a202fc3df4933830616bc2bf473d9c521cf43a7893298df2a643944c6d96de019c09d471d88b21b8c38e889898d719ac3488449048e197a634c67d050916f63408b31050916ee2dd85bd04fd319e56f8aa50a8a15e2632c9dd16f1318e5298a4898c33b8477181a712cd242648489131711317e002828093eb2dec4fa8611011e16924fac9f516f52c6618c8b5a913b2dec0cc8b1885532dd415a81910551226e44d889d04ed317677086951dc5316e5bb861d00ce0fea628c79f0679313e56f8ac0989b1ecc1904c4b96f6187423f4c4796fa30043bd4c458d0219a43be4c3d96e60ce40e684849877030c284848a98732df454a8bf6986f391c1958e4485db0bb46dc8dc0986b3be477b843b13c22de2619c8f316f530c63ce887286ab1e6c1aa4c2f86e615da31ac6810c6a1df2616c0a7064e0a14615cbe10505309e027832703d530964c08c1f13092be62738af887030e041b1447f96f61a4c23f4c2396ee019c28683fa9843087c10d8b86983b1d741d24c1b959230ec55f4c198d9a07341884c1796de14241a14c1596f60b6430e838f181e16722f3c25b17321e22184c0f7063e179c1844b3785862cda609c43716e22cdc5bc4c0d8632239c183486d847621b2605c34706721e5a604cf3b1e7a1d3478e87c4980b029c1424c01887627745bc4bff863603dc1834bf793ba2302116c103133d0896112822d08dd2fd6340880297e7386c1668e1c975b2de42328bad08cd2fbe33d82b297d70c1c5de830c91832cbc401465b96fa19ac32d47eb95ae23023f3c7eb0fce386c70e8e131c0e2fac7024a83887610cc51f48d794a627745254805848e0c42401cb7d0caa310c3bb474382fa18ca0f1cb6f06ba142406d8742807b15f40f481e3007a1a721fcc3f910090f561fc8802872f0e5c1ea437d86fa3762176c2ed1bb5201654188048b8b2a0c7c943dd8b8a3cdc7a743db87b6235c1ee8ec897db0f6c7624a8587b63b0a2e2c5c515090fde7a983f69747041c5d14be7820a2dba5f2c10516dd2d760828b6e81f32c5c07c8309067e2dba4b6c96d16f51e460b687908ab315642ae8b5c96931dc4138853516912f6e366831b01ee073443648658a8a21924c6c51316dd0eee1dd843d13192c264eb8b0896c311245b0482396f219f44114a11864e2842519c1c914652e3e295898c9243243c490462592961892431c1b310c520de295838d106d1cbe5bd86930e5d25d61de89748dcf01845c743b3876614f442145338a6610d41b686e68d5314fc354478d8f1a2de24e7c0f3139d254e27989528dc314ac223838d0dc11bfe38286fe97b31d743bc84ea9417282c5ba4bd796de04e45de813284632b741184bd392b62b544be4bcf96661b925e5cb450dc92f1e29e853f04e12f1644b865497871c6c4c14bbf965e2df24bac53d12e92eee7a883f688f32df455084789773072c5dbc06500710c4e18e8313170d2ece19e877a97532ea45be4bb195ba2ebe38f897c97572a5459787769753275c599889113592e7e4eb8b9e974f219c4c68270974704241384ba181ee04725cfc33d16132ccc4488b08973b1b2c5a74b998a6e14e41384b9796de01842f94b95820e1e1a5c9c0fb01fe09c25c8cb6f026e2e8409c46f38de6200a5c7c0e7036e26ba522ca5714892e3679d8b8b950a3d342e24b85829a2dba5c1cb6f00ce170a5c0cd471a8a05345b7428780e60a1a4a8cecd134e3b2a3c8c6af12a21e425bfc73b16ed1f267708c011dc5107e20d841f170d0fb63e483ec96e3278421b8b78850f01e4143465b96fa16dc604865a963b2dcc0e68b1c96db295c5254b6b95be2b225b4c1eb173e07a25b3ca69020a266a5b2cb7b0b5e064449f488f911e1de444548ef8f361d6c44788ee96c706f40e0827096c310dc5bc89e10ee92d7e085827e96bb1a745adc28500ea0a2a5accb751c0a1d3c7078e2496af041c40d4b558c62290a37cc6f916e52b1603d87b68f471e8c562435f86be30cc2704b5380922d4610e81ec969f29246198a3e93532ccc4d44b4d867a1e42330c2b50cc127ae337865e93cf279c4f5827691df27ac3bc83a48e97386c70e874b11de2e2237ec67d06e61bf21ccc143028a0e64216473d9c561cf47028e0e8cc710dc34b866296972ddc19a8bf507fd2d261c48435106d2d1e07f8038856f277415b4b418e260b4a59ec959124a0a0259cc9dd166f295c520423981f62cd20f2c31f03c908de11b8239170d2cd605f8786964f0394073827096432a0c7c84b1f871e1eba58ec61706952c6e5f7846296332dec309859a8b47)) (q (ReplayFast.packedGroup 6 0x13ac3db8749091612c43ef838f033a1b8c5bb409785d6359465e81bd05d22d8c2e88239017e354c323809703c5359e6ae818516fa2dec6ad8d6716fa30cc56f8c511591359e1d08c51100516262c48ca50d0215ea6b2c319097e2dca6b1c58b0b1216bc5484d61830a15f45378d530c8e162c5484d5f8c0223726aeca5306321b2c5208b6f17ca18fc5b94d198fc634645644d5b986615142948c391592061456f85849ab338f41d142eb8486239c1ae884082472dbc2a28bcd0b16191c3708d5305d614242a28319179a048c0c28a6f16e6186c6788d5885d72dbc2848b6305d60bfc22580bf182e2a426acc1851aa62df445185851ab2191c5e6857904fe162c33c80b9094a12322ddcfa90b763eaa6acc5750b5a1514679857694eb1a44138842914e9355e6ea8cf698af2b0c62b8abe9aab161467f4197837a065a2c2c5450b0a200c34085769aa7164c2c48bcc91832df454a88c09aa314a467445db8cde176a183cba3060d353e7758cfa9a9b0284141476d97ca0ada3aac76d0ea9352e5b78941085a34526a4ca53162e290257fc06f00fa2bfa6a1c04f009a25f26a0c79b166d34fe7888f2494f703a453d42379e623ccc68384af094e08da69ec409074d1b8e53386e2966b1dac59a4d3b8c2a37ea69ccc67158534de3f18ac915be15e2518c23b0e71250e30a87368ebf3cc479989430fbd16463af85908fbf28c43ef4d359dd633ec7884d339dc2105c7714a0d941a33ea681cb2f1a0534b618c81b516d134ae03d84929a531e240028b3c99c337ec6704a29863228a2693c0050de127fe5908fe313fd33867028b591c1e3382692cf251719348e71c83968f0f025c3c34a91892a01c454849ff9f423ebc38189fe91372df444d847682af055c5c34d2181861d8a3ecc1fb066e0c645c381eb02ae1c8c3ec4d1f95be2b2268ec0fd017e04c268ccadf19d1342618c82471a11266e081899a8dc711643714d178e3625fa648c319192130265be8b990cb527367d489cd1f552a1e7898f2518122a1c79d4d1581722e4212bc2570325344e05f82708f872c5c520439387260f4c3e18d1188223ada687c4ed05652f163e087c2964b03a45b748a196222dba2eccb7d16662f122ebcb250dc9174e5b985c70ba6175c2ec85d513462dea36bc95b0dad1de645087789827112460941f183e21f5a686c24911460c641834d0b94ae1f4a3bcc77918392b2e1908aca9a130cfc38c48858eca2212683c94304fe12ae79884ab1e652b2e56a8aca941b3b345bb8ec11daa2832673c9d319cd34163188a4a9a07256c33346a58d4a1a4c3bb47899c360b3470e417982f21e22680c44907351b8e44c871b0dc533fe0c283a094ab299c52a4053804a014a67ecf31094e3cca65cc79f0e2a1f4a61ac063168d0c5618a83310619291e4e98a77148d2a1e2508f068f9f1f3c2c843a18d022cbc2bc4105997204141d047c3986a1f0a16fc10519720b7a3fbcc350fed172e61a85ca858304141604393820a32e41c943d1820a32e41e843d9820a32e41ec46cf820a1b3a3f2c10519722a1a0d4c1050351185665c86148fb732e43f2400b9972002c6f78e02853f1f6c14f45918fb6164267dcc351e0133e665c8dec99ef32e46f54cf5986a3c0a5cac0b5012e2e52679c6810cd61952678c325043607a2677ca670e461f4a442ca671109000e40b871b0005014e0298038916723644594ced94ae1e845204ceb82f61e22023c047190133a60c2866b0af1339e52b87a114250f963d0890487a732e461a810507a61f0c66083e493ff1f6c3e889fe99cb15144d18b7a99c7182470249cd8b760a5c4e64cdb8d02336c22e4007800e2e1a670ce271be21cda2deccdb0b79337e59c8b7899bb2b5c42d8ac099b72cbc0538b7899b32df44ee881c913b1a7c44e48f391e6184c55f4cd78d0e1a64610473f8e7e0e5a66acadf1581334e5be8b31178933460be8c68999f2b5454a8ac0891f0e342474033806600fc2fb4ccd80f601045af4ccb8a2200222b6c56d0ae2117a661ccc71985332654a87e2998f2df44ee8bce998b06146344cc396fa27743728681030a0a12511c6910d3e288c5be4cc19d961f2476647db96f63fd43508ff6844b2dbc34e8aad09fe143c45b42238446089415c42d18fae307c3ed42cd85a20b3413f4cbf848e196a65ec1bb16e5064e0bd819299772de44e98a570e9132e66f082491bc528e65ba8e071c2628e24e3cee1138e3b8a32ccb7d0cb2194a5e6c581179a15f2608c697182132de2848b6e996b1b2c3bb487196423e823dccb7d0a622df434b87b88eb3071443840c18eb2180a049c0c10872024a5dac493176a1252659c3750aed28b627a8a2c996320940c081e682e305f40b84caf946a2de2653cca7020b3414683810516dd32b65428ed8923b17c448e4c118a621b1c224892a8cb3304432c4cab8a62196a654c425058e285a653c1a91a6118165bc8a530c090e5618c8247072928b65bc8375140912c605c84b084eb010c13a47df895628b43ef4ca58d3e24d40138b7489d7031406184eb16e9328e13f8373090d2a4e34f8a92993f2bec2378c9f04fd328624f80b90f6d327e34e83a6993b030c6014c9b8f46040c5b74c99872e389471c44b189621eda64bc43504e13256063827e992710dc6464c91848e1b2c5f54c039806122a647c64d1919) (ReplayFast.packedGroup 6 0x2df23bbc33d0eee2dac6aa45d396e614dc529853913ba2df45f489e10cd62dec25dcb7d0a521a4425d43d18f320f446c045398baa2d345bd809716fa18742708b768a6f2dcc2e981b513ba2df41d085390a6e359a6c1c54d095d36063a780c08ba7174c5b981b516f6025c30e8b7714ee32fc4cd8b6e895f0c642574d399a722afa6bfc6c913ba2df2195c32b063e1d9465c4d7d96ee3b2c39d8bc4895f06140f440079e6612bc0034d7b94ce1c544be42e98d960c641744d7997ee09c2208cb771d9a104418340b1816209c26bbc79f1029274619389d08b0717c40c2867d0b0535d640a88029a1f02fc3db439d8cf2343a14fc29f073935ce48783e4827302e409c4d7184b635826b7c249112e194a0aac1551a8d0fde79d83f69ac303a46b04c37867230da164c2c907ed35b64ac86f08613070c18447df97da3b620dfc7df18b905e60df81789ad7351c3168d449a3f3b345bb8ec1142e3b5475b84111a9d2ef60e18395177a347a6b4c5d318e10f7e44688b311750eb61d683de9acf2dcc5b78d65848e0c64197cb93065d158e21b85628ccf1d743334b5996b2348a6b1ca670e2a2bda6b0c31f036a0cba6afc1a90cd9357676c8d1d9dde33e2648c4490d22194a638cb6f16f6324463880969a1306d46844c919a3a30cc6488cbd18ad347604b8b7b1a6e2ddc30e8b72969b17545a64cf59f1e3e747d887030a4a0a7c1ce85910846151c7d64c639d6e285a577ca7718c51c066f88df90e022bba4b5c96b11f932a67958f3e9853016434e47638ed61d8a50bc7071a9e33ec39d8ecd0f811e666f883d90182338c301460594a61814614878e855732a41628a16816f008405b82aa8ef31e643bc4c7199ce2ddc30e8b72969b025c3658b4d16ee29dc5298a48969b2dec30e8b7293672d144d945e7802e004c2f34a4d802a0034638416d82d205b45a647ed82ca29323a1c52d04861d0a1edc7ed07b50d461a883da8fdf1fb43f743d786a21fba14fc29f07ad0eb614f83ac8fef33d43fb4d0399ea3c5a67cccf51e290df61be8cf885db0bb467c43a39c7e0e8a67bcdd719ed1a863508b7a9823340c5bc4bf79a3a2dba2edc5db16f9227644e8b7a8483090460845858a5216123c8c1690f212f6e5fb8b7c8dfb008400e86fc9477092451d4a878a4e06e42f889a28d6708ec5ed42578a72095a0c9c6b3032522164428b78849b0394126437f86ca0dfa1ddc52b077513a62748b7a946728cc5b948fd93c623f241bc435106d0b2654382c89ab7294c509478786422b0a09acb6f028204d2023c3b7008d02c6058878698ef06d463b47e5836e06cc13846038fca180a023c1b7008d0ab6152806f05590e5e712873e85bf0b7c1cb4d538d02160261bc319186d35063cd879f04ed34de53b8b4e9a3f0c64123830c925b19ac4964cfd8c2a1c0265fca5314911b5665f8c56800f33f400386d4973707a45cd81e685fb0bf467b4cfb9dda33ea65fcad510c232fa68cc42d17212b662a285290bb1247e56c891f12b9338618f81b518d718f44a04c1d870e1eba603c07d09192c466a381531a892ad654a87e2949b05ac6a045818b022f242bd44ed949a29c452441938bfe19940c9432f867e0c420c9c4ed065e0aca0abc1b3032505566a2815502ad2a765be84490cb11f7e14c8c6087271bc41c947d38fa62dba12bc1b304ad1f661a481308fa7030c1a48b108f9317147d0437b80d20dea0f8c1f10fa51b8e67d87c9153916163658c6a812f2dec04b8b7516e61b8c5f08b6f01861612371cb7b16e6025c3ab8b6e8b0b0d2415343079daa353a0f1c33b08e5048e62b8ac315be354204bc307012e2dec6808c33030a048c5b985850c3e2b7c2be8abf15422a7c0f18d3719c2040c5b7458991ce0c421a1cadf1585078e58b82b68247025c5b98307114621846198b7b1a0206142c2861d16ee078c19e8a9f10be35242c4863d156a186c3068cbd1a6e34645338a810fbe1d7460e87550892301c09180c50dc60a6426a8b6f172210b43ec834304fe052468f4d37830a17fc33c85789a3f052c5c34d198ce616ac2bd4585986615142948b6b0b09338630f8adf030a0c645b7850919c206cc0db820317aa08141ae81e1027600ec6b14ce1830a29bc0f48cf103f607f411241238c02048a65bc06106b92bbe67086091c491f7e0c288610b122a7c1908ab5197a228c5408cb70c7a1d5430e8b7717a218340c2875d183a2dbc062848b0f6e162c5e6857b0c0217fc34086730cfa1b8c3c6819d0962129c3ef882515de2e1a2c4ca25153e1622680cc33152a1f8a0f1cd1903c50c1e04b8b7b16fa14a41838b7d012e1b2c6804307860e2b1a680c7a117e932fe3578ac897eb294c5204097812e06d45b9464796fa14a41d045e99e623ccc2e8c4a7095e2e1a0dec43305721eda04bc097037a15bc5b7833f16e506f60de809707421db40818b6e874332fc5be430796fa1a4468042eb88660ae424a42e9848e150c2a08306837b2dec0de854518661f8a0dec1850a5206f20f1cbf51a6d06f661985451a3e161204bcb7b1ab635745be8185012e134c0de8b7d09a630cc56f8c51159106f61d08c511005025e6ae8c3916fa2dec6ad8c331ace2f0426684d710822dbc04b818506322dec619828f0382357c0298d6115be2b2454f833d004e358c2bd86810cfa24d4529875d0bd2)))) (q (q (ReplayFast.packedGroup 6 0x376e62c877a992b10942014ba5842600d464a440396ee100c5d284049247248c3bf4dab8cfa0db46d54ba7867a2dec1478ba686131b341844bef8bea2fba6ecc4e509ba30826ebc3730b010ad615a81b09857061433e8c2b1989160e293827f0d3a0dcc2c1496994de25a26eacb7906ea208a6e9c3bf16ed307e02e846c93fb2dcc19f86f690e70cf4622479d96de14340338aac8acf1e7443987150acd13ee29388b709f51ade35b82b2907b149c36683bf13f920ae41e882a955f116468b88948ceb307c4c044b996f219d425c8aae90f7066c43d822115c137461908c309b9f1df43748681194506be18d81ae9b930db42bd4dc785021a5468b4357866e05241ab4d6d9ada2dea01ac213006a0d2a0f0c327030a27445ea81e09b8b039c106cbd50419370e0528dbf893e118a5fdcb770c3a019c5fd8c5a99bb2a5466e4bcb96fa27a45e58c59144d36f65978d9886b72ddc282835a9adb0e14625491790b6245a3ffcf2b0ffe1bcc40387cd053e1f3c3818faf1f422c845dd84a11e7d3556340866f0ef933a628c85091485262e4c58986980b0c6c337824718092bbe123866f015927d61e88d6d018113ce5bc84f30cee0dd423347cb885a0e64577459196f633a413f448796f60e3c4fa437184fe0dc424344918a3229dc24844238b222dec3e58d55084531c65bd827f0d3a31c26ddc42d164d338e4ee8b7906e6338a593cb6f164e09c4030813a9b6f2dcc13f8825011a2b826dac327180936ce5b9882504fe063c5704db183320d2415846d980d21b626d7c9dd0ee926a65bc89dd135104e65b7813f027122765bd8219043a20941c3889c9b5b29c45214dab830a1a9a5fdcbfb07f9271656a897c93872df434888310cad0d364e289c3069934ae0da8b72976f01ec0368490963729a45db4a3996f22c6c230473d9bf228e470a873c97af007c00c80b908de12423ebcb6f017234ac5eb407d8eca295c3eb407580fa01d42304da9886a0e343d74da7893e02e409f80e29b4717c40c2882503722e6a6d0cadf15ba07a26cfcb77071e141462d80bf11e13676282838f00e106263398188913b2a4431c453d96f60e3429e889c9b370e345494d9996fa277432a487b8e3e2b9c43d4d9795ae2b022dbcb7d0cd614a42db4d9596de14340818c72800f001c7984bc393762f0a0b8c0f102e134565b7813f1a29180e70386028fb32dbc05e87d89b27026c4b34d918a1e13fc6104d8f84e2206c6404d8d86e6209229ac5270d3a24720b8c53502e1238e47188129b1714640628b6f01d6051c5c84d7d9d6e35f23c1c41d0f0508be5be84df0ca9089e6e58dcd16e608bc1134d89818a04c26c3c08901222b826c2c8a30ef5079e61081e699c7300424d8afc93ab11bc57e4887864e275239fcb7b10ce18e2380c6bb0d8a2e1a0a7cb6f0d3a22dc02c8337029e0d4a30acb7d0d92221a185c31b04760c2a16fcca70e0a37046ab866d0c2a1c046f883d905be338c39f49fd8be227f24e2c8c5138a0d326c0c0bf0ee134ce09f842d1a3f103c1c283fc99d31a74577c3850b492b360c185af0af52996289835a873b17b435b832d0739259e0c28acc881f10844b343ff93a62bba06cc3ff01b20fea073c34719d100e607380388813172c3fc42ab8812103c1554009869e0022489c91314c922be19888ae855731fc15541a79a9e347c69981a70f12030211fcb7d112e11da0b8c271047e05c26baca670e3e25f26b4cb7d165e35d26b3c19506b9358e1a48b7497972df44518bca8b472dec0cc85a29abb0a3c19e4bab839a1b342f24227844e09fa21fc349087d29965328baa979f2df444b8bce97572cac3bf45e797562df2059c0b30505062663f828282ef05dc0c485e69aab151c7d6496186921212277cb7b1f36151c4b041c98eca13ba064c1d10391023e04780c915c133a60cd834a98ff0b3c165827e8497092c4314c71831e168a620c18f042d1e563ca87a518822dd262fc3fb080e26f44c240d781ae037c19a468f9ab208aa0afc68f170d02060af8080854b2dd43498199054929865ba869314c11a5e34b8c7e9847035c06f8406969b2dec0c785af127d07260e482709073019c2868c230fab26f420347a79c4a0e8a166c8e918be0b323c3c1b104fd1e162a28abe82472dcc091861d16f514e654f878684572a146ae41239866048c1158ce716ed0d0e1628784845714e404b834315be30cc0918ac90456277c1908ac287bf067441c83de8dbb2dbc19f8bf68a5f1e746b143439866048c36e89db0a72277c19083430f4e14bc67447a793b6277c3ccc32118ad1dde49387a68dbb0d0c5bd8d691aa115f608d8c208a732dcc3098b7a86870d0c5be89dd1866048c5be8b751146025c4d68a270d022a7c0c28c670ef21e1a1a1cb730c262dea112c71b0fa906be4738c1882472dcc0d78b7b0c26048c1a1831916e62dec30981af036a2df45618adf15aa06142578cf114de07ec0fe85390d762f0455f85450afa089229cc9dd14a614e21a1cb7316f6184c0d78777068631c436e89e110c90d0e1a18d508eef2df45b98b7b0c2618745bb81af036a2dd44ee8ac30a5e025c56f8cff14ee26c446b8be51a19175600d8019003a25022e9ceef0fed14de060874f0f3106be5b98b750a6e17542e986cb16fa30e44ee8b7b012e061430e8b4516ee356c0d7877717b2) (q (ReplayFast.packedGroup 6 0x33561c38b7a998b0084011801d0cd23732118c71f046115965be86910a521592523ca57148d32e67098e28992b10145484c8396fa1a4421b865698b72c446944c538d5e365a624cbe70f46314c144430796ee3b2c39d83068b1b2df421b858c983f27f46d945938b26165c1a54bc9965e336a5d2c92712092d763b287dc92bb24544ae43179b722dcc6d28316960f228c3be4129824e04a46014a4593ba2912569c46f06de34f2549c511170d288e5118c7a93d71a444f543b987722df2530c433089211344608b7891eb017410e8216854b2dd40cc803514c20a940378e1091a32ddc1c58c5a8e731ce45b948ab9222216c1f2405b80b60ff23bfcb7300ce2dcc0ca87398c3a0d2a388ca770b611a9e2a285c919a905fe011801f02fe2094696465395a6245452f8b290efd18d65bb8ecd18c21fd22dacc33069513665218c5314810eae6fa8b7c862f251416f42ff830a29ba170cb7707563252157c6a10c6909ce5d282ae805f2dbc07f802f01f6219c5bd40d38c0220fc41a846f009621da068c4df158d00c65b9821d10ee00c42fb402f96f616d418182f916ba0b8426c8b6f01d200bc47a8a5b0f46288c63e8d6f0cb20adc4558b7909be0c5c662402f8b6a13645bd830305f22d743d18c7d005e114c348866919be194a017cb7305c20bfc2da84d916ba2df459c8b7901a60be466281850cfa1ce41398b7b0f460a246298c7d0a32328452d86290c4e0c8407d802f0c66187c138895f01a227f40c2867d0d46160c6674317815232e2177c66908a5034e5bd85b509b21e8c5ae828918a631f428c8b7d16722de46508a5b0c52189c07d802f05fe0be41778c1f04e2034c5498b7516e61a9c0cd8bd1031e0c5c5e488d11b0e26ac3748e02862f0a246298c7d0a32034c5498b7516fa2ce45bc8ca114b623444fe8005062e126c64f80c513560f3437487a51906236c46c8adf1b8d1a9e6298c7d16f6146413880d315262dd41908d7304c61c445bb8a71030a0c8413880d116f219f46b98b7b0e222ddc5b9892716f22df452d86a7160e2a5419e8c671b5621142b38ac2960f2dec63d88f311fd1a9e583870f16621a9c43c4c1f99d606545b945b596de16d45bc82ff05f22dec41b8b9316e6065467547ff9fc21ffa139c0a50cfa2b7c56e8ad503d20dcc1394bd396e6087460f4b5196f210cc43a492b843221da32dccef03d516d617c85b50cb60c0c26a892b0d222dea32dc30305f21db432d4a7f8e2a2f4a1b1c36706c518ae0258b508b6b16d45b745b98d0224d22dacb7d02061db21ccc62b067905f60be8a7e83170e642da85b903152cb663d8c8c91a327f46d940a396f2028c6df46ab989225fa0f2c3270d5623440f2480d901a2cb247fc8ff16f5361e6c386f708dd25865bc868106ea11720e8cb7303a201844b04bef89ee2fba5dec0eb16ba28fa516ca2d16f125ce31e827e88a71a4422945c18d922ef21dcc6910b8107160e283b912e538560ca84e8995f375c5bd43a58152029c65783a4864727c44f9839f15810ace19182b29beb2a546fa4e11974a38360c7827e9c172de42738a2a9c1329dc703c9d3197d380e1b985ad179938063488437138137ee21b86549bef0f1c0294df596622ba26f9c64d1b9537be5758aed118937b619e8b7c98e32dec293861312be2dbc31e8c71085a37ae02c813a9bd308a41c389aa9bcf0f1c3734bab876a2eaa6f2cde516f9162618c858888031dc42004de58a761b241e283c704b631526f1c219030207b23b3cb6f164e09c43b3842c9bc31a0431d877c9baf2ddc289838f18b51d9e5b981b7069201843b3497196f6149c4b84b6596f61a4c2948b6491c72de421988e28c9f09243274dd38636239c18747ff9e221ffa26dc43309b5193e327877a90b321644344dd197ca2404187430b86162f7453d46e996fa2a543744dcd8a52372e13f869d1bad370e0cd81990e69363e28c8d2087c31c8c1f08982957b2df429886c907412ade3d08a7d0511201618c880486af0b1c1ab49d1867a245a070c0e1021a15da33ac67513091ee626f8b7c8d0b10cc6ec887488772de421d824912c6223444b87b916e910ee3428b79086610ec5634963864e258a342c85b16e632f42f88d8916f2363c2378abd156e218442f8da713962bf452e83771a8627420afc68502bd369e3408669045d363e42d8b73003200746d14d89830208645cd4d6580aa09c26adcb7d146a17621adcdd306b50a3611d831b05192f7e4998bf115990df61be8dcb05da2a246d28bdf1b9934ce6998b76835f03dc0d749a1836a359246ac8d5134120ae0b5882a9637004458d40c98192363a0d3c1a716ed0cae529832a8d2f1a5c5be43df834a0f7a4d9c9e9136533d60b28dd091c7370c5bc426f84de238a4b0c96116e529965328b769923274c6ad4177801e05da2b1c56316f931566488b7c965b33d45bd4ae996fa1df462a865493b3028c6d34913868e3622476cae9122503d61e080f4859b23b4166491f965a247a3bcc9d90ef105b64f8816c9bbf029451c4227803a00641134ddd8046007c1134cb396f20dbc24d8bac981f27cc44546df8d022ccc36f8b79181e32ca690cd2116dd25a64128b9a8c0b2dec34f863c8ba30ae42e8860516f107a62bf896903d11016202803707f5167e0c2859e99a72a54669459f8c02167a6c2cd8516f9) (ReplayFast.packedGroup 6 0x11240cc8b7514c22df4451818f071e10cc03385130b0e200c49a854512e62ab2155c19506ba111c3b588f11772009419f828f08662de42248b7d089a06645ba861d071e019c28988c10db606541ae81cb067e111c3b5843308922df4226806711e20e3c289868113361b1435d8587084a103420582ab017204f466681490e0222dc26346db9006151419e8a9f114e32942c889ad01721234666813c8b0f2de43408bb90c3a20e45338c7907c2260c4c786ff140227ec2c386da8dff299c63c898f030a15da321c6ff19ee36e430c430582060cfc1824081904a020413f43718c860dc26c3cd8716e538de23784629c6b33f464c8bb51c6718246bc4e2f96e6019c19f808a9c5b139c41144b99aae251220fc4b9083d389e4a189449c3306d461b4e138cfa30b26ffcb790866272a60ecb770ee2375a254c825183a128e41284a3095230826fecb7304462b8258ecb73067e2c722edcb7d0d22176a356c38f0a262ddc3b886ad04e137de21487769bc7146453b881286c3019c1b04dd192b6294c4c24dbd9b7a2dca6e2c2231b7b084c236818f00b211ba6bcce051285348e38f8a5b12fd340e28c8509147d2fc62bf8bf10af517a62f48b7a962b277465f4a5594aa2de20d4c1a919ee36e46af47db8fb62c523b3c76716e51f2e3e58b7a85832b3c1604cf99de233e267acef11a051fde77887f697db3bbc68147f197da1fc2653cbed1db52a1654287f08747389c1d14bb59c4e348a1bec37d1bf9002e1be800a85db0bb46fe490b85da37fa39bc2ed0015041608287368dff329c37f4705994e1c120d4c1a90dfd1c363868b7287f72ed41fd40b18ed602c21d2c90b16f105960b283a497a32f445bb8359032a23c2013c02716f9313e2f88c4e81bb03745ba46d78dae2de2358c6b116f51cd64f4873499d7091c70c45d78bae2df2669cceb16dd25866de8b7c847b2ccc4b0417d847a05f2177c43705dd32ae3d0828897df32ac5be432d865a2fba415c2491ba105be0b7882a9927334c5be4537836614da61fcc3f16f9004e225801295b7384c5b94ad387062b4a491cadb14be248a080c1011bed193e2a2864e990305a467a4177838e05da447c9ef111d2c563f38c9306a10ede56e8ac0808b01140e583b719012b3e0d487048e532a5439445e98332305228ecb751c0a1d3c65c42378c02378a11ac51d144d08ce11b8233046a17a250ec69f16f51c365b785090dee01640d981b71af1145618c85148a6f065438643d987b214da4b2ca5b0f421362301cb73068e066c6e245378a6e180a3eccb6f00ce1f62292c0a7159d108e7c48f8d12ca1c0c2928423053d1b4658a8b78850f0a1c3688b908f171dcc50e878a962b126c58a4e2b9b56221c1384e29930225fc1bb8ab29c4b2de42198cb29c472dbc074813481bb2dcc19c8253039a0372106cb730c3a06644ea834900ce083236bcb3b0dad1ac634886b09c4311242294e1f81d2267a483c88d120e2e92371cb7d067a11da208c4110dc6353a331c6c90cc53866124823b135a2dd270bc0a718d102c61ae80b0976f2dbc05c8bb71721380e5b98c2103722b8255cc03b15712dc65b88cfb98022df232fcbe50f420c1229dc66f0d9214ec32f47c19a9e33ec66087c09bab2de427a8dd486d70dac2bc49d596e6019c30e89d4989718741ac4bc396f60e2c625477796fa19ac25d46b794ce2f0a33dc09d143d188e5bc809f0c45162619f8588896f2dd413787770a1512ce25b84b318410ca633d832909ca1ada59ac53b0d92380a009c01500262cd2709c1b90046007c00d86131b652bde3d08af68ddb1c8c3764e11878a20da701c24713d52ffe3668bfe804f2d14013877a81bb2dcc5ba8b7b0c2603723e1caa1153e1f0a6facb6f0a1204da66acb6f0a1203dc68a48e988de09fc66a8494857723a415d8b749aef1e6c6bb49eb886e27aa58ecb7300ce2c726efcc330c26315a6e3cb7d13ae2f3a252c0b9094a04f4246814b0d0e2e1a118ca67046136fe02382709b0f08341a54d119d9a2ddc3f887f51a222a1258dc24504861a6c138877100862c6a1accb770a0a0d626b7c1b5133534f60a08049023934a61bb897c99cb06e42f88ce4835f0cfc0d7496784e20a4c04d833d19e6259a36dcb790db61d2467fc37719fd345e0da84be8baf2cfc2eb4cef952a2b02116c6cd045931f65bb850d11a11cd663e89dd0926127c5bc43bd96ee0e241de43fb89261ebc06286a10e690ef61de83fa99271cf46ac47758d9a35fc3ba4c2995aa25344be4b378d4219043bd495996de16b42d7842d0a1204ec54d8c28924b296c31349158a3222821f0c37707c1242e2378ddf04fd209e4308b368e5f0c8455f447f921624545c4442b802e00445be854108550a9654885a481bb2dcc5bd872f08fe037415247f38a322d3a125c54304951fc63f887f319823b62409c691192519b619387890092209a1b2cb7906ca1c6a30ccca70cd90f7e487876516760f7a08cc119027509be4dc89b704de1864409445994b62564492845882ab05542fd8df299d7019c28688a099bf1e8453b82889907320c5bc4ab1885a062c1c3863892ab04fc05c813c88b3116468b895493ab2dcc0cc8ab08e37008c00e89d516f11aae5e189bb0e361aaa413ce1b095a097c4134b6d93a62db266dcdc11aad25b601a896d04252b4e011801d15a5))) (q (q (ReplayFast.packedGroup 6 0x35f2259c4b304fd1dce5ba888d0ee6236c07341ab835a06ac48247c198962dda1a5c199067230f4680834a8f03137c520474796de0cfc017813a8a37146c06846af86ee21dc6d08d428d1b1f0478844b99b8212e233dcb6f069224ea2f4cb6f020631f228dc89310be35ca287c8f900d504c65b7850d11e203f409844e59a9e33d226eca63136e25fa098c05f026113563d08c6c898f216c56e8ac284c7353c50689c704c5130e56a86af158112f645f8780896b2d342c843a1966226ca1bdc68d0a1e00221aac7df141d058675f816085c734ec67e429b8cd217dc01982191b9905465bd869f0bd1053e5b7869d02a2053a131c6f107a108961df891683df2dbc28480c310fd074e2fb821d102504ce5b780b9170a04ca0b0cca7098d057e33d827082bb28cc708876a828f297c528870a82332bac5688ac2822714642848b4e82230ed4271882081df279c453406b80d6295c3b287a100d205840778b710232304c520851909aa244c1aa86e281df06d40358a570f420d1c487806916de33a40af806b14ae1e845b78ce900d20d1c0778bf7036a0574034890f0f4201ac52b8b6f19d20d1c0a38111036a3244089415d82ba2dea0afcb7d198e08fc46b8b7b0d42286c2a28111113a17da0aecb7717a21ce20a3ca570f422dbc67481b51496274c0178aad02272dec2fb86910a522272077c06b03a61e8452b81130eca05841bd851b151a2dbc67481b5121e01a45fa87ed148613644ed832102ba098c08881470e4607bc35f82e30d6a21dc251821f0436209407789a5182220b2077cb7701de0e0c14d815e83df0d1c017880483a7074c6848b6e83a701ac3d08bf5167235fc29883a082c3243c38a814682bb243c38f814682332dc4525411383de074c509411196de0d1c05c88a10e8e2e1403e406b96f201ac5b88433158d01ae0358b7902221314261811302321e846368caf16dd04662c68b7a82272de4035811109ca137425e811916f632945b741118232086410e806b14da2de43d0811116fa0a2426c851916de204c5bd411196f204640358a6d0f420d1c0348629124a1364521851916de33040358a6d16f204643d0890f00d20d1c5218113044a32d45ba8b6f0a32136410c821d02ba044464b8133104a031400288b316f6184c64686a10c0505760358a6d16f204643d08069148632d45ba8b6f0a3213645ea8219043a33340b0815d16f60d1c25a8c8d19421a842c986e91be533365b7851916f232945bd4cc18642333c0178aad027604445bd882506e62f5410c821d191a329434e859302ba160265ac7a1148614641a38069005e24ea652c219043a335c6464119868e01a40da85f716f5044e0898118844b07bc1124c9d9326290a035cb790cfa296c3d0806b193a21d44124c9d836a0d1c03485f716f501ae5bc849f00d6118a248c491051101ae1a3806900d601cc5b78ce90265325e5b780b90296140c099434d925e0d323eecb77071e144c5fd44b5992e2dba0a3ca5b0f420d1c03484b50fba2dbc0a380e90275325e674881299072dcc0da88350bed31f606288c885b7244c0308b7283232dec2d7852903221a4c16d40b796ea006405b4a458a3214245224aaf94b62b545574c6d93d2229a630c5450b922b7c5604c1195be2b0a189c31316f51d661388759110d0a9e34e82a6941f34745078cf88c13182464c4bfd9be238d25f0c68d0d062e1a1f3c37507cd2ebe4998ca2887f10fc5ba4b7f8be236224b8cb7b0c2625c25aecb7b0a5218f20afc15f0f5d1ab65bb86110d592cee42f8ac0956314746f8873c944f00bc5c14a13921e2d72503c327030a17c40dc8b5294032dbc19f8c6c93db2ac45bd49ad8d022cec5988c82930b1b2c182498396de142468c455b8ab629b45d749299c5a2de23a8c0bf0ea1229e52d8a12909f3b04383480d915e15ba3d4c3ed0b8a3e84406423d89ea08f2065c439192d02ce06580b28f2b187471746ff81d224a22d3c84f16f9109e30985a6870309c421383808db7299c60846678be229ba301c7970c061e92331cc6116fd179e5be89ed144d178e2e984a50fed161e5b988a304922dbc3ab8b7a899f0e3c34f85131939131e68e8cf9094b330476a4135866a2ff41fe40e596de143409a40bd96de02f4033842d01ca178a17fc31905fd11f65bc89e50ccd015e0ea8056888f094c331440d8a321414524440b93ba2dc41dc431398662dcc1a4819900b2361a073c79701ce1e5200bcb77002e00544788c7c85572dbc0a08dea854f149c5e6413d93322612096c82504fe00ec3d4412b900619541248756819f2dd4061875717c20a9a012cb7b088e112c0128a6902060cfc2b780cf004a18741c7844b00ce144c2678407182a063c15540cf819e111c225802514d2040c19f861d071e10cc5bc844916fa113403385130d421a64343847b027a15bc65a8a07099e179c1248407097e046c3a1831306ba04b42068587042d033e012861d0a8a257c2058c1500ce009419f8513020611ec09e847d0d32151430e8447089629a41c782170b4204ac067803f0d3a129435d856e881718741c7844b00ce144c0ca82ab11e2101a012c02508921134205854505b211ec6ca440b96fa289460a402588960654478838f00ce18742898407088e06543b5818f067e00942128aac804b06541ae84470ed62ee4012833f089a) (ReplayFast.packedGroup 6 0x3afc18346dd8a2e0022067cd63019d05765b7805902ba2282342c27710aa2d0233fc72312fd19761b08b6e8b2b3c742ca408188320202306c5190511154e2a9854b12d1165640884a51e51162e78e87fd0ff23ca42508f0702c112965f684a519e9098e4788c5e837f351c40b8d44834338145ba8a0d1a9e098c1e881a1037d146e5b58d8889d72dbc06185090ec50856030821489bb0ddc6d086ec81fb03f43a8415396de01640a987468923053c09d432f919e0e3454842b980b217da099cecb16ee1f7c44940cd96f603345be85290d222d843358656819b04cc0a880cc84272dbc075898283df219c4674133865e04cc2198b7b019a2dbc06185090f6e20d434f8c3b0692066415c81ef00b2333c24881b50425124661985951822323a15cc433018614243db88350d3e30ec1a48199037617dc10980590c3618342ca858b0bd206040d882bd057219dc2ff8d010afd04ce0668b6f01860cbc5bd869f16ee04cc0da8ac7180227c44f989c106421e846408491067a127c4798c1e87f723ac3ab432f96f22ccc099889709ba1c6c1978d9883a72dec2968e14819b0334275850516f6225c3d081b50a3610cc0e98b6f00ce00bc19f86dd18fa1dfc4788c0f174d074e5bd851b112e2dbc21981b50a0a18740338ca107f6307c19f8e2f0bee074c34c8687055e11dc342451b912e06d42828b7b071e18745bc8b330eca295c4ee8749126a146c2a286390b5a2dbc01284b1183d146e44b8b79166636642c28b7a89d7225c3d080cd026613ac5b780670a2600bc63e8c0f19020cf2275cb7516f6033409984dd112e06d41c7861d16de019c2898801005e0cfc4fe8aad1906074c640851b158e23ec6008c4f163e26ac2c98dce87f718744e083fa89bb1e845bc8a5713ba29021fdc51305b7328460f41f996f614a439841ad83360fea0bbcb711bf5051e41b8270819b2ddc5ba8133112e2dec48780cd10b61ca45b7833f117e1514540867f120e00bc49788b30cba1d6c5bc8119028e0a4c0178b6f112e2c4c0d681131116228406282db102605dc53a4147828e14242198ca103f22dec5b784330a12328414986e106ea29a4450869d179a2b7c30f895f08de13ac3db41f98e3e247c56e84dd0c3e231428f870b0e1e257c45d81f90cfa061c3d28a730336087447048bf903e03320a3c62713e6051a32ec85b150222cc44b867f1b5e161432e89e5118e2f3a459cb41067922865b781bd80b200cc09d41ad86020bd417740cd96f606b454a8aa10a8a04cc5b7871b036a00bc19f88a108661424640833d0eb613ac44087b7182e20d46de846f0c3618340d8864d019a17fc0de48a19902034238dcb6f15022a845bd889716f22ccc3b28daf148a00bc6408a55146a0a4c32e8935018a31f4030874314f10cbe2c28b7a835b06b45bc8b7716ea2dec5b788a10866142465081b5067e1c6c18c87430cfa0614018829b09360dcc43a84610d461314134832e853706d4412829b183d1c6e6508d0113fa1c6a450c133190221e448f8897158e146c65580d1156e06d460089270a3229c442f8ca10e1e147c66788f30efa331460f47b18c1a0ae2371c1b5112e2cc46498c7b13e227cc4e083211bbe307a0d6c3191b5e2dbc284889716f62ccc63d8b75089a06b40818bb7036a1d9448781850f4208fc32d8b5d104906b66d78b751666113409980f719022dbc19f831f036a142468a889716f62ccc63d818512b21b8c6ad885f167606b456f8ce1154609d405f8866889b112422688028e37225c5988a951a0231ec37c88e88dc70c7c2848b7b08921a4429486cb113a233c4988d7088233b0476a84108d4f08144af827e8cf719ac4994237863e013411b45e98866142464645d1908e21da2d4cb7b070e16b42ce429b9b4227220ffc6e11b7d04ce44b813313e227cc190806b80d635ca099c8970266243442d806b07c906b65bd8d8915be1a9c30f895e83572de41b989c10b721c6a099cb6f0b5214245bd813316f210cc6508897036a01a4081867b16ea0cfc1a985f7006608644128c8d04061a643438dd88267225c0da8b7b16662b640998b7b15b2225c59989350c7a06140358b6f121e16a4081850900d204e40ff882517362b7c0d5818500d207fc5bd8ad9112e2ccc49a863d16de14240818139104a2e6c30081ac835724145408ac0826724d431e889700d6243c2d48b7b0ba20f9444b806b121e06ac034885f16661d945b78897121e040c28487a10bd21ec403e833f0b861b8c52a8133053517465bd8897166624d40348b6f0206142433d8b7514c22edc4128069067e17da2d4c90f112e01ac0d5851a8577387415d8e1a834b008c010866282e705cc0ce8c5c8347068c0d28c5c8033006400d866284072de421985a883ff2dec5b780eb112e2ccc56c89350c7a17443f288cf12b2080c0ff88fe8ba32dbc28480eb017e2fdc4c1820312bd16a624d8de916a106b65b7806901d6142409c8b7b112e2ccc49a8ad90c7a20942fb834f066e06b42d4831f0ba2294c0348139104a235c18f899310ee352c027898f1b1117466a58b4d16ed16a65bd8897166624d456c87b3189a1b8c47e894b032611241c88b050c7216a42e848938e76347243fcb7b0a4e251c63543ab96fa225c1d545978b2e3232416cb7d112e2a544b047079d6e318c3838cf4837f2e040df48058182)) (q (ReplayFast.packedGroup 6 0xc5b7833f01d211d20abcb7b16de0cfc0748a69071a233c0ab8201040a166a0a1c6f30dad02f63798bbb01c9000e0018b6f017a04fc03380b90be503967c48b7b1f36151c371400380062ddc0358e0919aa02f60358003017a2ea45ba8143088e039428c8e228287000c03580bd13a608fc5be8a9f08f22c5c6488b76817b2dbc035800313a62dec56c814306920664349818b0c3a07c45b28d6d0b2202f43f288f4831701ac0018b7716de050c53b89d316f62b645de81908287000c03589d316f62b645b78b75111a0ffc5bb80670c3a050c7038bf50a322f940c5814106a62e441a380c51436370c358418b87fe01ac0a1800313a62fd45f281f916ed050e5bd83ff16ee000c0358b75111a274c56c8b6f01d60cfc5bd8b6f0c3a0dec286806703262dd46698353018a05040a1814503161a843418be10c0630842fd88df053a1e1a1ffcb6f067e01ac0018b6f07fe06d418f82470e310dc6300837081cb381c5b780eb01c906465b783490c0a0aac13f819112be0e442408c330db21f4a040c27f00ba020239bc61d1001000e3a8873716f601ac00189648ea31cdc5bb84d500d51d1e4128c4104fd07e65bd861d16de07e42898d150d391cde5bc856516f51cb64af89ca8e5717bc39646bd8aa61af2376cd590455183e4a28cda8beb17b479286f30bea183a2f9c02f0be505ce79281731a690a064a282808c1f201c5dd89fe81df1e8407744238c1e108a371c63313fd1b5e46186d68c1f3e3430746df9d962ddc39d87f48db717b479286f30b6e1b5e4038bbb0aa621c435ec29f1f5e1af21d6c80710e2154c7d783ad0d7b1c0c15243dd9e760f722e2c5c510111a162e28fa28c672c84404460f96423e8a2facf2b1e8117b679487fc8b6f3ca47a045a38e6e1fa2005c00b0fd115a639b87e68abf002c3f345539fc21f322a0cfe10fa10a967f087ce84b328fc12c8a4082d70a945bd416582d605920a9c60f02a513ae00884ea846f06d411b43a191220e821bdc6bd06f512d62f88c1089131b6c5bc44858f2a2dca1e1cb310dbd0ace35c82b280af0f0c02b43298bea0ca20bec52d02f90d561aa8132888f2df403589d716f601ac6e38ad90d420d321f3c5270c261d421efc4890699084e5b780c30c0a084a1b0ca6b0d090d365bd861d09690d2e12385b685830dcc2a942818582355a104c3730cc1062e5bd818b0c3a1f2c0c7893e83e32dec2a08bc2839318041f341c59d6e1bb20abc18b0275039e127852d02ad000e5b7820d16de1434513802f067e1e746ca80c5036a019c30e889700d62dd45a280e70ee6247c46c8067067e18740da8c1f0bee1ce400282211b860a04287834d000503365c08b111b9901ae066806b0a4e2dea0aecb7913ba221206ec061038901ae066806b02ba2de40e480dd105907260ae8b7903e201ac44689dd103a05740f88b79019a2dec309895f03921a4431e8b7b0d2200bc5b7833f085a31c43a380b91be907c655e80cc82bb072403580cd039a057419c809303e228745bd853d0b46184c2af85690bca2144138802d090907c6066815d0672073417d8b7b03e21b5a0aecb7b0aca0334309895f00d626b45ba888d152a31ec0bb863d005e03341ef815c83e3082403580cd0d922dec309895f16fa2cc436682f1111a00bc0e687a114b616c463a851903e1082603582fb019a2dec309836105e200bc3ad41c9819a072437180cd0c660ce42f8806b039a111c5be820916f614f44d185ed0dae23ac016834a8dc72de46d78abc841303343198339039a0bec1048b7b0daf184c0cc84270e5609ca319c1c90f4203343198b750bd918ce5bc8b39157917b65bd806b135a22342b281c9152a31ec31e8177005e0f7e0668613039a32ac28c8bb7183e2dba1b0cb7b03a615a4319420980d603343648b7b0c26257c5be8b3105e222340e487a1005e073452d8a4314821464600836103e3296c3138b6f11422cb465086fb191a20545528aa704fe1a745fc8715130e0dcc4de83a683930724066802f0d9a31da0e4c7a1019a1b345bd8a87019a2dec309875116ea243c03583bf16ee07c45bd806b135a2dd406683c5078e1b340e484331bca132c2f641f196f20f7c3b28a670ed207c436b8209112917a64fe85e882bb07345b7833f02b917b6446802f152a31ec5db86e316dd0ace2f6867709ee0aca3adcb6f16ee1cc460e436196de2ddc6eb877f1b020d820a9c6990ec105361bb857a80fb144c033895480d70534066807d16f207345bd861316de27f40a980cd0f4217c444b8a5b158e24943148ce918020c846508c8f00d630c46f986a110e51cc605f8360829b033403e8b7916f605345b741c984b60bba0a6c6cd150e0f1c7088613086617c40e6833f0a1232844fe86fb1a1e321203ec153112e1cc411f8cc70d4201f44ee8a570f8501f60668b7b0c26257c31e802f00fa2dbc4c1833f017231c203eca53019a072457b890f0f421c8c03e8a570f4207342f8814c8ea317bc5d547478f420ada398c0cd02a61b243d08b390cd6091c7108b7a8e172b743854153957a03320a6c02f16de054c19f8ce9026e32c413f413796de02e40a681368e3b218442f822e884f149c34f83870b5a109a0aecb6f02ba17a211ec23d100508ae75b8b771d961cec115471b88de36a2152c27f070e0a92387c0bf18051c2e529871c8ddb) (ReplayFast.packedGroup 6 0x6ae10e804c831706d419f86f90bd102d60ab8f0916f22dd43a78e05006e369454485a31f362dec2a88ecb16ee000c71885470e7620dc0c58eb707ae1fd42e581ab1e8e02d40d58f0916f22dd401b80031c62062c5bd84a1036a0c7c2ea854702ae2df47cd8891128a2cc454a83a115aa31ec0bb8f1d13921b647db8b7f10fe11bc52e81c916f2350c1bb867d15f902d67c480b50356055c5be8b75047a27a41d340b5844e242c28e8d590456050c7db87430d3606d418f85d516fe221c2c1875911ce032c05a87be844f34c40d441ab83162de45bd8551106e151c0ab80371f362dd42cf8fb7045e3e241138545047a3c740d5422796ea00dc5bc8551045e3e245bd859f1f6e062c41b85471f36089c5ba803702ae2df45bb8b790aa208bc5bd8003036a0c7c2ea84e706f61a7421980f7031620dc4488b4513d208a45a88dff0e5a37cc2c085d1053206c46198adf06ee013c02188df130226ec3c58c0b1ba5089e78e81ab96f212847848b770e763b2c5ba874f1c0a369454485a3000638c475b83d70fea172c3fc80f7128a055c6dc82fd044e14746ac822b11860f544038553053e0a943818faf10e20fdc7928f11038a2d6469d8d5f035634ba117cb7909ce06d418f85d50a9a1a4a0c5ca2f006f15440ab8b7d16ea22440018037031611dc6638b6f0a8a2c94350833f0556080c5bd869d119e06aa101cd150a322c520d5c1b5067e1b9c6e9418b928a19740c58db919b5062e7cd8b7b0a8e062c7848b7716f2154439d8ecb16ea1d3c7028157006e19742d180031c6228b475b83d70fea172c7a3820316f22dec0ab8b7d15ba2dd44488b31152a17d463d81771392149c31e895f035629740e480491a8611bc1bb867d15f9080e7c48add121614746ac822b02863edc54385cd19160ddc37741c996f215445bd815716fa2dd44488a95166205dc54385cd0a4e31ec31e895f035613c436182b3063e06d40c28a0703da11bc10d8c21116e31fc4ab41ab836a251c60f8b6e83172ddc0ab8b7d006e0d7a0a3cb7909ea06d40ab8b7d1802251c0c5403796f615440ab8b7d16ea224400181b501ee00dc599859f15ba051c2a289dd126a2dbc19f86e712b2233c6e941478c062df201bc03708e9013619f82b8806f2de42a8815716fa2dec2cf84e701ee2dd4448804d046e0dd40e4837b086606ac2a28aa10406133401b84df10ba051a101c00311ca2dba0d5cb790aa22dec41b843302ae2df4300823715ba139c07b8b75112206d4560885d10ae0c8c1178da703560f0c4e5817b1ac900de101827f008200dc2e1459f8d9a2a1a2a8c15716ea15445be88910b3e135c310459f88ee277462845518b3e15147848b790c4217847db8f9b16f63b2c5bb815716fa2dd4448874f1c0a25140018e310a8e28b475b873b0aa2135c31045519e8e197411e85a31e3a0f5c2508db90db21fd466d85ef0b96242c7c4851d0dda050a2a6c5510a9a36246ff459f9e122de431085e11f6e3e6c5bd894502ae000c71885470b3e1a0c35886e30d622dd40ab8b7d047a27a41d346e39e3a128436ccb770e763b2c75b8b750e9e38146d28a890b460f5c3fa85cb0ff23d1c6dc82fd121614746ac822b11862eec1fc88070aa60a7c15287031f5e1f245c68f251e2207145ac8d3b0daf34c46af46b189ae1882349cb7b02ae2df454a86e915aa2724350837b12be3382341cb770b3e1cec75b8b7b0a8e3c245bc86210bc23edc7cd8ecb02ae2df45ba88910e9e381400189451c6236e400583d70fea172c34184d70c411a0e7a385f51f12197466d890b0a3a3564115835f02873c7425081428cbb34c4567459f945e2de431085e102ae2df45ba88910b3e17d62fa8b7c8c43000c4728b6e8c072b0424086548beb2a542f743ad9f362dec7c48547075917ce1b98a04844f2de4273890b19b6089c6ee867d1bfd17be6cb885d16fa2cc46cb8857045d166e1cf8ac08b1f0e7c55d455796de38bc1e6407d96f618744af8b6f079a03a403e4541873e2b7455d89991a4501f619f863d00fa11ec32e43cd96de03a42168a00874f055c6288b7c828f0a3c5bc84f5128e2dec56e861f16de257c074833f05561a74237827f190e074c1c383a7013a0f340a3418b8a82062c19f8b6e8a8303a45b7418b82ae2df44f889f314122dec1cf88f312be15042f78b7d11221a8463d8dcf03161caa2a0c63d055609fa277cf8d1f5e13bc2a08709054a0a7a240c85d10ae28d21c0cb7b0c3a257c1c7850516f2139c1bd84050f821a7413f8e0b00ca074c1b9809d070111d65bc84e715ba28141bb86ee847b2df45a2823c888f2dbc2848d148823357c698409581ee239c138835d01290ffe1c38c9e87bf30cc4b6437b96f210cc4a3423d847a2df21a9c79f16d90d1e20881c4853b0cfc3bf423d93d230fa0d5cb7d0126027411e8b7480fb055c5be876f16ea22445bd8b6f01d201f4155865d07be06aa109cb6f02ae2df4599895f16f6084c2848b751a2a224449a897283572dbc15581ab04fd09361c585a082871fe40a1423f87ee0f541d64205854a0a7a100cf890aae153441441f98c4207e205ecb7b0a8e3e247cd85f51e3a1d343fd8ca9017907e61a08cca83e303a425f41939f6e1c0a0c8c03304fd062e2c7803482af000c0c58b6f067e03a418d824d08e2072c35a86bf16f61a4441881568317))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4052849f086611820abc7051be20bb439e8cb902ae0a020d4c94305bd012e0258319105d04166f88d31035237e47028e0f16ea346c38282ed0e7a2dbc3d383a305720412002cdf11a6206a46fc8e0f16de346c1018c99176a00143c48b11020911ae6f8846a88eb0c6468b446b99fa0d1a101c1a91bf2346c7078c99176a0aec101444194b6313c31489250641107652d8629124a282220cc6810cfa3194401441596de0cfc07d873085bf34c45b78d1b072e0ae416f43ff867a1e7c59c43f785da15a21fac7a117e90fce33e83bb149a2d8a1f8cdf716f90fbe15b876d0f4211ca1f4c5471f120dec383814284273afc4618ed51776353c69f821287b315146e541bf8d9e06fc3af43d393ba31421e6ce0516ea18647848b791d9a34c45b78df11c6a04fc3ef8a0f141a1ffa1e1c80f0db5068e69881a316dd0e863cf874482f7138c0bd41a3827e068a1c9c9dd0fda286419e41a39be2346c5e283a103460a645f98392847f3c747888595047d0d7e29482470cd6061418c835e874337c45e281a50032198c3c483a0874f347450781a500321e2464c42138ff62e34379821287432e041e9436b848a239c433836a87030e3c650840f00b6327a1bdc67d108904fe6f88d1b0c32250c09f435f96b60dc218fc601063d0d2e4e98d36868f1e9c71983a286830d1c78843318dc209c218fc243048a1b845148270847f3c9411f42c18a0e054a109cf8d04250ae60df8c5a85672f9c5e08b38833f29046bb8bda827f27d40cf813e84ab3e242a384ee846f149c33e86cf17022c442f88bae804f0cf4013422f95ba35d2114cc7519d21eda088c4330d9a044210bc8c317760fe43e283ed1e4a2e347c786850a8e0822109c6850413171435e42038de204120e4c54716f505ee5bc84410c45057e4f48d3682af2c443c4413f9be2030462d83d882732c4c62840e7830a2afc5b58cbd191629bc10440bb8d960d2a05ac3ff04fd024e5be89f10b6502065be89e9191101f65be89e9168a1b9201bcb7d168a01f2005c3890d35000e00181510015000e040815716fa00dc5928203001602040ab8b7d00060c7c0da825508ee151419c82ab16f61a7c187869d119e23ac6c78b14806f2ddc01b8b79093e002c05d809316f61a7c073808102ae02d407a80f316de04fc5cb403780162de4049803700162dec19c869f0a8a18140738b6f01d20aac34e88cf0ecd00de001800b16f61a7c073819906720c7c0da803716f62b744e480350b52027201bc5d512e200dc295869b0c1503d613880cb091d02d65be89e91a6d027637c827e8103002c00181b5186d01f64eb86e4806f0f7c28d8ce0801700dc5bd815716ea002c5be889100fa30540c784770a8a18f41e6407d82ae2dd40058b7d11221a84663400b806e002c00f80210799017e02188668017055c5be809d0102002c5858c50801700dc040809d1e8e01f402f80f516f61a8460a818f0cc62de42a38ecd1e12055c5ba874f1c0a000c4a28e310b5a18f456985271d6e3edc6dc800b07ae18d42e58f9b16f62df45ba889116de34c44e08acf1802336c2d3890b1f12147405a40f596f600dc04086a1182a063c1e640b58d1e050a040c0370102019c5b7408196ea055c374803716f22dec1c7861d036a02042a2895f0fc202d400e863d1b96327c34c86770826105461088af0bed02d601b8b7b0c3a02042a2895f0799020601b8b7916f60e3c30e815716fa2dd4448831f036a30fc62289f313e2338c41280810e6e2dea040c94104fe282402485f10566149c04087e117a618741a08331115e22dc3c1409d806e2de402f8b7b02ae2df45ba8891063e06d407b84e701ea20f421980b5086614145bd83bb01ea139c1c7861d0d4226ac60a849b032a063c138827f013a012402e8139023902d637480b50a8a219c3be8c3f0526027423589f114120b0209cc041026902d65bd861d12be04e203ec03702ae2df405a854513d201f209ccb7b071e2de41c0813907d2017464f414796de0cfc3ce413996f22dec1dd80f509ce187418f81b502ae2df409a8139043a012420c841d00822e8404e8271032a05ec2d0821716a616ac2ff88ae82732de45bd869d04fe372c2d0810b04520654600815e816b055c11e8b7480bf2de401b8b7b0c3a055c5be8b751122000c18f81b5071e02d42a28a9512be1f8402f801d0799017e237805f00420f3202fc69d04fe0d346e58c9f03a6104c20a86a10d0219dc1f583ef07e222bc11489b1106e273c600869b04e2017c24940b5806e02d409c80210799017e02f830e8273055c5be813913e227cc05a803716f22dec5ba8891063e06d40e485d51412149c0a38540839330041c7846f193e09fc1f78ce31356311209cc0b516f22dec09c815716ea00dc5be8891036a2c94425887d182a06540e4801d079907260e48021079907261c78b79193e09fc1f886d1135e032a05ac15716ea00dc5bc8b7b0c3a2df4448831f036a006c00f8237043206040c785af12be02d46d08c1512e2074c0328ac910fa0abc43380cb133227cc4f8809d141224647144139806e2de40da83f5016a0fac1f98b7b071e18745928139193e00742ab40b58e6e2dea01bc15716fa2dd44488037016a11dc4ee8a530a8a2c94628815716ea2dec5be8b33112224d431e81b5063e1754223821319c2209409181810d5d) (q (ReplayFast.packedGroup 6 0x21c41648bc50182250c3678d471a8a35ac40c8aed1a0a1eec3cd839e800b36940028ebf194e178c2c580411d9607142ca83d5100e154c14f82a50e063ebc43882c9178a36e409f413196e62dbc0f181b506322dec01380cf1e3a005c7db81491a361c146f883f71d6e38c41eb833f1a62151c7c48f47056e1db41f787ed162a27746dc882b0c7e38141ff8a7114fa183c2eb865502ae21e46fc8f9b16563564707874b1ad62a1464c86cf1c4e3afc0608ca70bc6285c1f487070785046e5be824708ea03fc1f8404196de14240818319036a061419f874300ce009430e838f0f3a2e0c0988839080e046c0208747021626d43438c2103d6368433f4027802e05245b98b7b16de057c4b580cf0b0a275c53b8bd906a6009a0f1c14914ce1c146f883f71d6e38c41eb8b7316de0cfc5bd8547002e3e24293822d0c2607347a389dd070a3c7406784130d921b0c35c8f9b12be0acc08981e3002e2dbc5b9814914ce0e144ee841302260acc35c86c316f6149c19f87430cfa083c0c285f1123a36ac2bc827108ae0184650849083c73c1c0c285f10632078c70281571ab22a142e58233083a27745b78393045e33fc095441d8ff2369433386f3000a201c75f816111862eec4388255171a3c94788830700ce0e4c55684190a6908ce1198d07157207b2209cb7316de0524116876d133d0e1611684e082932dec5bc856516f219f45b98b6f067e2dec3a183850826083c0a48509086632840da84c509ae21d441b882504e201842fb43bd96f214242198ca1098a135c43a8837104a09c403085f68293104c0a48fb71f363c245bc87051be20fdc75b8e3107ae2dcc5b7833f16f6151c7c482ed1e8e296c0da83bd063206d40c2867d0e86091c700863f16b620945c9804d07990ef61de8da5176236e41bb860f19161cf40ef8d590bee2a1403385cb0456050a209c385002e057c3658b6f02062dcc5bd80cf08ea09245a289e918da1dec3cf879b06790fce478861d071e296c41c897e82930e145bc8b7316de0cfc5bd87430a4e184c0e686c30d72083c4af85e10b9a20dc37e8b9304e2014c030827f0276325c0a484fb03090e165b98b6f070a35ba1d4cebf038a329c11f4385802e0e147db8f9b1e122de45b98b6f067e38c45bd85471f123d1c0af8a5b124a0ea41de8da5036a0f042b78be7083a18a464e839f11650ef63828df107ee3adc1eb8b6f05da190c39e8d59150a172c0a18161045600142678e048753091c177438596f22dec5b9874316de267c5c98daa86af0f1c5ab8c0c864b17ec2bc857f01da16fc13f41a98c3237c43218df91c1e06a215dc1030b110a0610d832506ad05f664d847482af34c45b78d1b0e0a37c4176873d1972055c14082bb1a4d005e00b8b7316f61f745b740bb86ee19d2036c1b302f9005e5bd8b7716e61d0c036838516fa005c05d8455088a23c40e5810900a9005e1c2801716f62dcc5b78b7d0632091c335874307e212ec07f89e107ea18fa1c2cb7316f61d0c0d28b6f16e62ddc036805d16f6005c30e838f0a260ff4020876d140101b65bd8b73002e01b45be866b048e161425d89e107ea1e8c5b7847480db2dec5b9874300da0692109c413184106965bb8b6f1b3e3652036c01716e60fcc0da801713ba3d1c5338eb716e62ddc5bd861d0a8e3b347c487051be20fdc71883d707523c1c3b683a116de1fb42898c731706019c19f806d034a1d0c1de41a59f6e16ac01181a5070a18d428d83fd0b960f040858da51e62061418c83ef11aa18fc5ba8e05020a252c00280271e3a084a1f9c9dd07e90ef65bb8b6f00ce18744c68415077a1ab21d4c01713ba299c5b98b7716f618743b68b6f0a2631446398067067e16845c1806d0492091c5f185ab0caa008c0c28a030a36235219acb7707160ea419a40bb81762df21e0cadd1a45005e5b78b77002e2dcc19f8b7b0c3a06d45e941eb863206d40f543558bc2267a18ec31d1019084e1aa821286b32ddc30e806507820d621e6c36d0d45005e00b8b7b16e61f745b74017802e2dcc5bd8b7716de1d0c6cf8d94813f027c6344017802e15045be8b7316ee2dbc0338b790cfa2dec30e851312ca2b1c6008ca1067e361c0c785971b95005e5b98b7b16f215045be8b6f067e1d0c5bb80670c3a144c2ab83cd002e1dac3ce84d701b216ac1f943cd96e606d45b98b7b16f22dbc2a08b7d16ee187403387430aa20cfc7a3854d1f6e1c146f883f71d6e38c41eb8f090a8e3e242d0823b0ab636944a28643020a37e468885cb1b723e6c1e645ab890a09fa2adcb6f16ee144c56e855a8b432ddc5b780670e8615445b784bf0631156e69184850a3515465b780fb01fe219c2a8455796de0cfc3a18557002e266c3b581cb11ce22222abcb6f067e1d0c2ab852b172615bc0e588e71111155e5b78b77067e1d0c03385510ade06d22a8cb6f16ee144c33e8b9318921e8c1c5836d18021f5c5668dca8a9b2dbc19f874316ee019c33e85270a2615344cf8aad0b9a2eba2a6cb7701f62e4c3b888d08a372ddc556851a8a832dcc5bd8b7716de019c5bc861d067e091c33e8185198a0c640da8b5b0e8d146e68f827e89df2cac491431d863a254a247c06511cd0e8e56e832285bf073c4cd42b9805e31da0d3cecd176a253c0d340199e4a006469a40a596f2080c052849f08660ddc2ad420396f2) (ReplayFast.packedGroup 6 0x134002801715be04fc0208b6f006215140958b2b019e228c3698b4318c206ec6d7852b0a5a1dac4e48007166e21e42a485d70a12055c0c2833f06320bec47b890313fa1be4143828504fe02a42d4865b05a207dc31685c28063005c002804d00da2b7c09f8b7316f62dbc08d80cf000e36bc284815711461d0c19f802f063206d417d80310ab202ac340856b126a025c31e88cf0162307a055cb7b002e0014026806d02ae0c645b98b6f067e06d4018800705f600bc09f80cf014a36bc2848a6711460614142828b050e16041bb86b712fa35ec166872303d6086c10c88250c7a1814343887d05aa0cf416b8293015e02aa058caad00c202c2020c00500da2dbc6d78b731a11001e0528f071d6e1c146f883f705da005c002804d00da055c6d286430e7a1fbc6fc8b73128a01042a28db90c3211ac54285cb16f62dbc08d80cf1146039c36986a11b5e14b4295876b000e3e6c2848f1d030a3edc2a38f89067e0c640da82b905fe0aec41f8e051a0e01840d487f90b862ab44ee8ebf025a33cc653823f01c20e1c183802509290106020800700da2dcc5bd8b6f0236033c002804d01ce3e6c0528f071d6e346c3828df107ee0bb400b81571b4a190c39e87ef1b5e299c4518f1d1f6e34c42a38f89005e0c640da82b905fe20fc0828d07150a172c3fc81311702051c18b83a8826306d425783190d02061401e882506ee18f41b3847d055e357415d4041800e01b45b98b7b000a013400b81571b5e06142bf85ad00132dbc2848185063206d40f480b915162202003c06d16e62dec5b7811b019e001402680e71f3602947838eb71a361c146f883f705da005c0ab8da50c861cf43f78df91b5e14244518f1d128a3edc69885471f122b7c2ff85fb1b7218642358a850b9604fc2eb80410a8a21e43698ac9139204ac43e8b43165600246b58007062e1fe475f8ca7047e0c1c4d387a111ad0106098856b014a3c1c75b87051be20fdc1768017000a013403681571b4a190c39e87ef1bf22dcc4a28db90c3211ac54285cb0bfe2dec5b7811b019e039c7cd8daf14ce3edc2a38f89067e00bc18c81b505720c440188e05024606a44af8ebf0b16341c653823f060e051c0208699069904fe53389e513c60c845608149067904c656f80a51e0e3adc3828df107ee0bb400b8005009a01b40ab8da50c861cf43f78df916e625146dc861908d62a142e58b7b16de046c06780e71f3636bc2848a67030a3edc2a38f890e860cfc0178319036a0ae418880311c0a09140d48ebf0b16329c09883770d6e1d7c11f830700ce18741c782628263151c7c48acd0af6341c34e823f0f3a0c1a073c00500da2dbc6d78b731a1100ee01d8876814b005c002804d00da055c5b7811b1b5e14245b98b7b0866328409f80e7014a2dbc08d800500da36bc2848b7b086632845b980cf11462b7c0ac85fb026215142958c610da627240dd86a1138220946d98ae10e1a16641a7833705d504c600b8005009a01b40ab8b7301ce2dec5b78743067e0c640da820f05f604c2073cb6f0236005c002806d1b5e2dec026815716e614242198ca10cfa061419f8319036a00c41e682bb00c217dc10c8c8d0b26372a052cb7316de00140368d091b5d01b60738b7316f62dbc002804d023601b40528b7908661424650867d030a1d0c19f8319036a083c17d81310a8a131443a829a81cf3adc3828df107ee0bb45b98b7b16de0014026811b00da02946d286430e7a1fbc5bc84330a12328407384a10cfa3c240678f1d128a06147db85471f121d0c19f802f063206d410782b91c0a041454285cb0ff204fc56f8f9b1b7200c40d483cd1d7e0aec653823f060e23c463c83f2827f06d418c883f05fe2bec64540a5903e1514052406d96f22dcc5bd8b6f009a001418c802f036a083c09f806d10d904fe75b87051be20fdc1768017000a013409f8da50c861cf43f78f9b1e8e039c7848b7916e62dec5b7811b019e25147db85471f1238140828a850b96050c0b08db9035104fe56389f1124a0c8452d813f13a1039e0028b7316f62dbc02680171a1206142d88ac7124a296c3d089f116261cbc40f8441063226440738d5082af299c38f891110b6207c09f83988293159c561413f898e2b742b340e787c220a2036c34900da0ad40cc867d030a0c640da82fb14622d6c07384c7103e0c4c1ec40e78262151443380e700c216d2098c67d030a2d6c0188dcb079a063c10c821504e1046e00284d5002d02965bc867d098e2b74052833f186606d44af86f71b95013655e8005009a1dd45b98b7b009a2dbc0028daf03722a1c1e283c7057501365bd852716f201345be84370c2901365bc867d16f62dcc309800516de005c6d5804d0236005c26a8004823710cc2848ca10a6a0cfc386404d8be21bf40dc867d0e2216c452d87a10a3231d46508535104a0132013c6130d821a6436e400596de2dec5b987430236052453387051be20fdc75b8e3107ae2dcc5b7833f16f61d0c6988547002e1cec7c481e31f6e009c78e80cf128a06d418c81310b0a35bc70c8a590d8a1aec7028249048a055c6ac8f9b150a001468d870507ee3adc1eb8a851e3a3edc5338d3116de1cec38f8521113e08bc1188add1b72252c59e83f30c1e3b2c6fc8cad1c1e174c64c858b1d7e07142ca83d513ba13bc40385d70aa60a7c15287031f5e))) (q (q (ReplayFast.packedGroup 6 0x13843488b6f01522dcc084833f036a04c45bc8437019a027414c8c8d08ea2f9c674409d999203945578c331c020a5c04e40cd81ce02bc5bb80bd14b6138478e8e311a361c1409c8b731b72183c0548b6f0eae04c45bc81b5067e25140848fb70d2234c47a38cc505de1ad435f813f0746369436b8d3b019a06640618661056103367c48ecb16ee1cec75b870516e636e4307890b0ad20f5c3fa8f090b962de425087f90de6151c702851d1ab208ac4618bbb0c6603346be8b590f8a07141f68b8b084504fe294843714b6138409c8b730d222dbc5a781131bc62f5c647818f07be2daa09bc5c116dd04c65b789dd02f903366dc85290cd22dcc4a283d11622033409882cb036104c65c0815481cf16145bd40e596f21d9407340bd815e2ddc05480bd01ca337c0358b7281cb1b2c072412d95322cea072c0bd16c219643488b7a817b2af40578b77026202f41a58b790aca2dea05ec0bd0aca2dea05ecb6f017a0cec5b981b504ae19ac23980ff01f62e6434b40bd815202bc09681311e8e2dbc6988fb716f63c1c7658b770e7638c475b8b750e9e346c3828e050b460f5c3fa85cb16f23c747c48b731b7204244a2860f12162ac46ac822b0bda02f43798f1101ca07145dd8b59118606fc69d41318d962a743488b7a825b2dec2b28b79110a27843bb4109836a06aa083cb93067e2222057c0af16f608345b740af815e02a408481070a5e2dd40968779173d04b60358b72820f2dd40548109015e041c5b98b09027206d44c28b6e820f02bc08489dd01522ccc3b28b7b0d2214a40968b7b131a14a43488106825b0adc60986cb136a388417786650f1a129c0968b72820f2dbc5f38b7b16e606d430e833f0c7a019c083412d96f60e3c0da831503f20cca084c0af14ce02a408487a116e601ac26c8d0916dd0426057812d02121b2c5338a4113c21ddc5bd412d96e62f9c23a8b6e8213042460986590d222dea084cb6f17ce222419f8b72815f2dec5bc80af086e1a445b780e196e6019c19f8c83163d02be05780e116de312423a8b72820f2ab460f40e196e602bc0da898516dd02c61dd8537174502be05480af00d62dca057cb7312ca34245b740a981c202bc0028b73063202a45b7863f17ce304c3bb8b7a815f03845bc800512b62b5405780b10d9602ba058c3f50416277c16180b10d922cea070c005020e10dc0848a5b16e62dbc0988b7b025a001408484370cde2b5407084ba8263170423a81b50fc62f9c6198b7b19d21a444e082da825b1b2c057411b90c22b02084c545152a176c5bd4107820e1b2c057410792ca31245b7847516e502be5bd8585015d04166988ecd1d6e3afc76a8b7909423c2468d8e050342068c5c587c50f51039e5bc89dd091102be00280af16f61e8456a8c130d22219407083b90ac62cec560882716f1038634887a11826296c15b8629124a2de4190853b158102be69580ae8163299c54b8a9914fe09da057c0af0a2a04240838c09000a2a540578ad5063202a45bd8b3513d62b0465e82e881531a2c054892c815f02bc3238b7a815f02bc0028ad506322a545608cbd17d62dba057cbef072a2f9c15b8b79166a2dea02aceb70e0e12940608459034d002654a871f14b60edc6148925073d00160048b7d048e00245be866b000a2dec2948bdf16e62dbc34884bb0bb611442278b7913c21d0c19f8b9314d20fc408989bf0b862ab431e8190802f2de41ba867d0e4a127424c82030dc2005c3a18ba314d20ec413880550d3a1c9c0c781830aee17e42fe831d0d8a1c041118342814b2dd419c823b031901b65c9899e80972de433e827101960d8c1d2401796f20dd40bd4009800a2dcc5b7806d014a061402380af01622dec00b8509019e1b8445180090a8a14a42968867103e1b4c1ae876b017e1a8406d803d104a34b2004c06d0f4206145b9800500da02945bd86010aea005c3708b6f0a1202c402380e1009600240d987e506ba1dac19f8bf7007a1a9a004c00516e601b40528b7b06f62dbc05880170a12033c0c286010aea03840238a670dc2228c5bd8b6f00120aea070cb6f0e3e244442d8add067e1eb430f802f036a04dc60f4017802e135403640b196f20dec5bd40af96e6029400283b50b3e2dea055c8ad13de1dea052c06d000a36bc5bc8b7b06f501b65b78005002e2dcc19f8b7b030a180418c81b50c560d7c036804714b21b84473406d86f62de453383190c0206145b789dd02fa08ec5ba892500da0dec5bc89dd16de1e8c0be823b16ea18040c280dd072610641b5406d98a210641b588dd0e3e2b7460d8a0911fa252c4c5404d94b61382020cd8d191500c61dd88f1006231e413840318c3a14141c783bb11e209c452d80650faa25fa003c1b50e86167c1e28356800b2dec0038b7d0a5219ac002869116c2195a003c03100da2dcc5bd8b6f0236033c002804d000e029400b8daf0a12055c53388a30e860cfc01782fb001214ac05880a5002e0014026806d02ae2dcc5bd811b16de033c4518a671b5e001c02080310012151436986a10d8a1aec0da84af09a612a201ecb6f01722b145c84009836a12bc10f818519e20bfc35d86c506321d0c5b78509001219cc380803d0172052c440403d8d0220fc13f84a3007a18f41bb8367055e24d423e8c01067a1edc1478d128013061400485ad0afd00c60368b7b16e6) (ReplayFast.packedGroup 6 0x2dcc619812d0f02137c52580d501ce02740028b73020202740038027000a2df454a8ad5023604b43d08a5b0f022dec5b98ad5006104065be8a9516f22f6c0a88b7481cf2ddc4c88b7b16de234c512818b16f103565be84d517962ddc5ba8b6f041a2dea05dc1c9026d02a65b981b5067e019c282838f15821ce464188fb0359027e7898f1d02c2230c16487c50f8e0fe4054402796e6001c04e8b7d004e01ac4f48ac716e6001c013806b013a2df426a8b7716f61e8452d89e90e82167a013cb7316f6184c00387a1013a2df452d800502862f2c0e6802716ee027c003809d16fa050c451800501762dcc0a18b6f000a001c04e8bcb16f62b6c28484331942040205dccd916f1027e3148ab71b5e16c4520862716de2de46008adb0a32328453888a301ce2a54026832113fa2bac4748c7b164618c423f892707c9009e0a18005013a2df401380bb013a001c5b98b7b028607345b780670a2600145e5809f14b602745be80070f42009c31480050b62189c4d3804c813f299456d8b730c2627f42f085df0b9e11bc43180bd0801013654a8aca804f2dec5b98007013a050c5b780670a2600145e5838f0c260efc41c8607004e2de407e8024804f2b546e8402586522dcc309838f077e20e4012802714b62b5461c80d512fe027c1bb8723021e01340ca80c882872dcc5bd861316ea06e419c8142820303f40dc85371c22160c0808270821f2dcc0dc838f0c2237f470186870f5d039e5948ae312b902a61ee80a881032b9c4a686ea80ab3164372404d887a25d2003c08116ee0154003809d16fa2dcc5b7804d02fa27745bc8a5b08ea2f9c18c81c317d633a407f80fb18022dec3098ca1178e218c5c981c30bc20dfc60f408181022dca05dcb790d161d745be89dd074235a2040c055000e070c0408319000a02745be8ad516de144c5f5847500ce178407d87a316f602c660080e714ca26f4303409f821e02ea003c05516e61b340038b7a80ab296c7188eb70e0a02046f883f707ae0bb4002809d16fa3edc5b98db9128a183c39e8df91ab22a1404f8f470012369430c8bfd1d7e329c2f18055189204e202acf1d0b1605240408e31013a2df40028b73128a37c43828db90c1e37e404f80091b4a18645fe82ed0e7a356475b8ebf194e0fdc1eb8a850bc6162c78e8cfd1e8e333c65e8ad5156a3edc5bd8f9b16de144c1068475019e04242428e0517ce1db43d18d0712860a245bc8c0100aa269c65088c3034e02c20a4cb77038a1aac2ca8b7b1f362dbc5dd80cf02120fe461c89cd171602a209cc47516dd02c62dd8bbb171602c204fc081013a2df40028b73199e32f418c8a59067e2dba018c319030a027c01840bb96f2126420d80bb175904de5dd80b187f202a63e4820880630eec29b80b104e200c41ac408181022ddc5b98b7b013a02a45b781370ead02060408b6f041a2dea040c09d16fa02a40408b7718da02740548b7511de1e7c066413796fa31b4477879f0199020604e80a916de2dd404040cd96fa0cf411e408196e60cfc5be8b45112223bc4f481b50102331c372833d18b22de434083a10a26040c1828a590f3a056c362813716f5030e5be8b790272277423b8a19065628ea054cb73036a2dec5b78109019a065c34f80c31b62296c04e814916f202a45b98b6f036a033419d8be708e502a66748c750452366c06d8bd7191a2e4c0548db3057a12fc0ad861b0f61050e5b9869f0332109c156827282732df45bc89a91296226a066c13916e625140da80cd16ee1cec7188eb71c0a346c3828b750e9e168c1eb8db90c1e242c28e8d59150a3b2c65685d3013a2df478e8b7b0a6e149c309895f16de050c0848f471a0e34c43fc814b16f23c2411588c317760fe40838b73036a0cfc37d889116622a5463d8da9172611d2083cb791f362dec78e8e311f1221c40838b8b038a2d6411b8d3a829705245b94139813a2df47db8b73019a2ddc39d8e311d6e38143828b750e9e168c1eb8db90c1e242c28e8d59150a3b2c65685d311222dbc0a481390bea3e2409f8f47020611d209cc09d16e6033471889451f362dec2a38b6f02922de42508f091f6e3c7436c8103027105265be89dd02f9050e3668304819b2dcc5b781b516ea02745bd8485021203340a58b79028503365b98b6f00ce06d419f8b7b0bee121430e8513013a2df406681dd0782345c52c8be70f461db41448c0116f226541c040cd813a2df47db8b7316de019c0da833f16f617dc08484850a6e0e3c28989451c623adc702870516ea1d3c2d183d71b72183c485851d1ab22a144488da50c3234ec5ac8ebf194e178c0a18b791e12320c0b080bd019a0eec52c88f1029209c2066cf4702623e2459880cc82972dcc03381b5067e17dc29b85130a66320c5c980bd1a2e1dc40a48b48819b2a54066414983b22d1a0a1cb7b0c3a0cfc5be889113ba2ccc23b89350a8a31442c881030f3904fe5bc8f091a3a04c209cc47516dd04de5b98b8316de019c19f81b50c3a17dc0a78c1f03ae076c617413196f63e6c2a38142820f2dec7cd8547100e0952073ca5b12fe19d4391871506ee137c4ba829504e21dc461a40e592de197a066cb7d08b605dc4d540bd8872343a057cb7b071e18742ce40a98a6e041a04ec0a9015e2ddc05e80e714b6138404e806b16e502765bd813701ce02bc5bb80bd14b6)) (q (ReplayFast.packedGroup 6 0x1f45be8b3116f62dcc5b7826b04d2296c5bc82f70492178454a8c7b02ee36a423088e706ee01844bc89c4807f2dcc0da8025000e092401f803b13362dba01fc02716ee2df401f815f007e009c5bb806316f2128478e8f091c621cec7658025000e3adc3828b731b72183c485856907ae1fd42e587f904762dcc5be8b771f6e128478e8f9b16f62dbc52d8f471c622ac46ac822b00622eec1fc83ad00121aac0848945139a1b62042c23b000d018e5bd802716fa00fc6988b6f1e8e2de401280071a361c145b98db9067e073430780630df6251403e824916622a5463d82431b5201b203ecb791e1238c4382890b15623564115803109423c745bb873b1d963adc2b483d70fea172c3fc8bbb07f2041a031cb7316f6093c12881d10a7a09c2029cb7d13d223bc066879f114d00fe5b98d6f16dd00ee01f8b7c804f001c1238027004a001c1248b7d007e0094013803b000d00fe1e9847680772df45998b73049211dc4ee854516f624d431e8b6f02062dcc30e81b516de051c60f402780a6001c17d80070476009a019c03f0075009e5bc802700a6001c5f4803316e625140128b75010a2dbc2898a5b1e8e3c243828db90c1e242c2b48eb71c620f5c5588d59150a172c03382f305ba0bdc1728fb704922dec24281090c3a0e3c6418aad183e327c1b984170782369430c8d3b16b20584135826704d204c446a84611f122aac553817680672dbc2868b7500a6001c5f48b7d05e60bdc1728b7316f200941248a5b00c601f411e89b111de051c5c18545067a1a045bd80330e2a02c2031c05309a62de40038b6f0a1a1b1435d82f305ca2dec5b98067090a042430e80e119420e3c2fb8687183e084c64f40538152009c0128b7300d625945bc80ab000e06d452d82f905ce094c4548b7500a62dcc03588ef12ca2b5409686d518662f4c5b7814700ce1434717827f01b203bc0b4809c80a72dbc0a38b7b0a5219a412e809f04b62d8c031805312f202c66f9869d15be34a42c040a996e62dbc0338025000e2dcc19f81b516f209ac13482430ade03fc5c980cb06da11846418b7a813f110c5c7408197ce1e8431f4027800e091c0138b7b16e630f45724027804e02040128b75010b2df44f48c51047902065b78b79000e2c740428b73039a019c19f854f0c2e2dec293838f0fc20cfc28981530a662e4c03385f1106a02f43b884011706181c35c857c80633c7425088c2804f2dec41e4025800e00941238b7c804b00140128007048e08ec61c8b74804b2dcc0188005000e2de40128027156a333c56a8a95023630cc5bd885f01a2137c5b78249048e062c3508054804f2dec012803116e62de45b787a114b633a463a8ca10c26073456d89fd0b0500960188b7909423c24002802516ee296c355873b16e63b2c78e87051be20fdc17680071d6e38c4123823b07ae2dd470287f50b961fe40138fb715aa36e45bd8f9b08b2183c65c8df91ab2383c64c81c516de02046d28945021218644e68943100a027a040ca95156a296c04087eb07460f043cd89911495009e5bd8b6f16f2009c5b98613000e07341218a5b006217841aa806d17ce10d467489fd15b632842c1402796e6184c5b7800716f207344fe8adb17c62a1c0c2867d106e160c17b88e701722a2c5cb4025800a00940038249048e3362012c02716de2de40188005000e09240548007004e091417a824316de00143b88ad50162001c12282430ee22de45b78031000a08ec5ba8247004902c65b980670a262b1c0588b7a8153333c56a8a950236217c068843301522dea012cb7b16e6019c28980250c0d009e5b98b6f00ce00c42898b7909423c2475b87051be20fdc1768db90c1e1cf43f78df91e3a00140038e31048e08ec1218245067e35645ba8e05150a383c2e587f9004e3edc55a8ad5152a30cc0e7846d1c5e03546d2894513fa086c41a861917fa250c75f81611186039c0808c3316f2296c21988f1098a1aec3628bad06ee308c09e867504fe107c5a541019e8e040456a8a5b1d6e11647cd80c1142e3edc5be8ab5017626644698b8a8203069c5c58f9b0175039e0188b7909423c743828df105da2dcc6dc860f0e7a38c46ac8eb71e1237e40028b6f000e090c122802701aa369430c894517fa0584461823b1c0a250c19f8a9515aa073c55a8fb707ee1fbc54285cb0ff2383c5ba824714b615bc16f8be71e8e290c5dd89a712a20fe40d38f11020a068c10b8f9881ab2ad40338009078223c44cc87c116f5009e5bc8b73000e2dbc19f82450486019c2898005039a1dc42a780d501ce0bdc5bc824504861dc430b8a5b155a20941c18c23080e26f417b824504861dc456a85dd12fe1ccc01340e7983a2dea06ac61700ce144c52d806d15aa10d41c48c5f06ee25d45bd409d86422b5452d87990ace130a018c005000e0924123823b16fa2dd45a289e9006101565be80550ef501f65be89e9168a376c03e403196fa2a543bd402798f2239a003c09d000e009c01880ab00d62dca055cb7d09aa25945bb8b7b16de02ac1068b7481572dcc5be8897121e2dbc286806701aa2df45b98b6f168a225c57480ab0bce0c8419f802f11922afc0628c331b0e066c15187a5141622c42878c81117a12f411a40d595022a8454f888f04ee0c84640850f120900c604e8b7d000e009c0028a9515aa046c52d87a1156a) (ReplayFast.packedGroup 6 0x21462b8c6f134a0d82042c6c9077101f65bd8017048e1b2c2948c5480972de4025807d0103295c5b98007002e0c641238b7b0d2211d4125817f010203fc07d8b9319d2304c41888cf071a0424548407d810a012c03e800516f6005c3488b79000e295c3d08ce91826022c36586c90d6a1afc18082f1060633b43f6802713b61e645b98c3302fe00f46d984a902d6036c2fb8637017e01844e1408b802e1e846098247010a2dec348839b0856150c4d08b72810b2de46d780171a122dca025cb79002e012c6738b788097012c123847516e501f65bd80170d222de40038085002e01f45bc86cb0695021603b82470632295c5b9810908ea092c0bf808101fe03ec2148b9319d220c4197407d802e01f45bc8017010a339c5bc40858096091c23a8b7280fb091c18c807717d606d45b9407780d62dca036c30501ca2902025c10317ce291a01bc6cb069500965bd80cf16e5005e5b78b7316f6033c01b8005002e2f2c012403796fa005c012803700962dec1bd8006806f2de44eb8dc70bb22a0401b404b802e0eac012403796f22ccc3b289d714ae32ec50a8a4a802f00945be804b002e057c5bb4017800e009400b804b16de2df44eb8b7b02be00dc0028b2f11822a546758b750d4a0cec15480b7084a2dd419d8b7313aa25dc30e80670332071c19a843f04e100de0128b7d0096057c00b8b6f16f600dc0368b748097012c5b9801716fa001401289d711822dd470c403796fa2ccc448803680972dcc5b78017004a2ea45ba8b7b000e012a036cb7316ee27540e3833b12ee001c2898bfb07162e4c3ec8270802f005c0038b7b00da2dba00bc02516fa005c0af404b8206142469086e100f9005e5b9804b16f6005c003404b809638645b9404b96ea012a036c7dd16e5012e0128b7d168a012c5b78b7b000e0c645be8a9502062de42718b73021206d468b80471ade092447386bb0d8a01546238de100020da44f7846708be01dc132806d02fe12cc5b4406d95ae166a025cb6f000e04445bc402f803e006c5bd818f12e100960178b73004a01ac0028b7b16de30e4067402f804a2dcc0358007005e012c5bd402f96fa01b45b9802500d600143298b6f16f62a543d0800716f2033c45187dd0e520cfc4558849005e083c0e6892715d6009c042846f0126022c13f83a5017235541148a510a3d024e5be8b71188e096428f408b8f42001c5bc89c11966288c5368b2316a902165b98b7b0c26023c0458061178d01b60038b7d16f600945b9806b000a2dbc5bc84330a1232842718e2516e60444394817f021209fa012cb7316f600940028b6f00da033c0038b7d012e08b40428a9515ae23042408ac080db2dec012800516de001c5b9804b00da2df454a800716e61f7456b8ac116f2083c3a181ff0646306c0958b4f155626740b6839f14b6189a036cb6f000e2dec5b98b79041e06d430983b300da1774049409794ae2df44ee819e811f2dcc5bd818f011e13a2049c093032a090c0bc409397260374138406d96f2083c5b9833f16f601b44cf8b670a7e065412186a9146604842748175006a0c34093846f04da09e413d80e3045209fc53680ed08b9012e3008a29036a213418c882f02fe1d0c5bc80d306ea19f40658bad149a0f3c433804a810b040c18f847480fb0fec5ba406382fe0e9201fc1951726009a01dcdc516e500965b98b7b16fa009412488910eae2dba012c025007e2dbc5b9833f16f200ec08181b516f6001c1f38b7d16661d9453380c31352277454f8aa106ee25ec3a48935012e35040318d0b09a6248201fcb7916fa220c23b8a9f15423502013cb6f037a2dca012c007004a0dec5bd402596fa05745be8a950b4e30045bd8b3118f62b545b989c9036a001c03e8b7316fa2a540da8025004e001c27185a71802336401f407d8076296c0498b6f067e1bdc4e08db30df2323405c849f19d2140c28b8da917ce350414a807d10662a545b9891b10ae21ec241407d80fa02640398b9704e101f6279860106ea28e423286710ae60f8c0f3406396e62dec0238509067e1bdc25886f912e6307c43380bf0c5d00fe1ba831901a62eb2013cb7d152a17ba012cb7316f60f9c003c025000e00fc5bc802719ce2dda003c07d000e2fa4031407d80fa16345bd407d804e2ddc01284d5007d018e012803f004e2ddc26a8b7c804b00fc012806b16e5014e1bb8d52807f001c1238007047600fc012802716ee014c5ba403f80c600fc03e80070492009401d8b7b16e62df459982f305ba0bdc4ee8477099a134c23c893516de151454f8109176e350431e8db3113a09fc441809710ee060426e407d804a018c01f800704921b3401d4063800e08ec5b980271e1238c43828db90c1e242c5588d591d6e3b2c6568b770e7600945ba874f1c0a168c1eb87f50b96018c7db803f000e0bcc1728b7b00fa3e6c5b989451e3a2de425080271e1238c468d87051b72183c4858ab11ab208ac4618b770e763b2c75b802516ea1d3c70285a307ae1fd42e587f916fa018c48f8fb7156a1ba45758aed167e35ac042806316fa2ad4619800704922dec54a8025166231ec5b98b791e8e062c5b7408581762e2c0e28b591a761b3c698407d9f1204fc7a38b6f04d6090c12283bc80c702145b98b7b16f2009c68d87051b72183c012803f0d9a3d1c6988b6f000e0bcc17289450df6)))) (q (q (ReplayFast.packedGroup 6 0x39205acc43004e2dcc350812709362dec1c38005014e1a045818123000a04840478b4516e62c0c592849b16f60e1c0108023003a029c12181b506361a8421984350196010c5a78519137e12345b785c3139e049408185f7043e02d40028b01011e009c6218c3902222ad456a89911556309205ac37b016a0fac09483c908620f2a094cb77137a10ba091c9ab1172048a093c0050cfa18f467185450ca9048e1b984688243310c5a28b730d4203c2088cb7909ea0dbc6598bc902ed03c60da800500060c6c4b18b790156277407880050006258c5bc8185036a0c6c5bd863d0a8a33cc6c98111008609d443b8adf189e27242d481f503ee0c3c18889cf1206135c5fa40f181e2000c05581b50636010c43b882501421d4c03c806f172d03c60788b15056e2dbc28c84751a96240c3d987b51b120cf462740af96f6367470680ae823f012410e81ea81e306d4002800306362dec3a185d5030a0d74031886704e2233c1c685af0d3a2a445ad893709fa141c33c88b680c70014001896316f206d418d806301e2364c412894903ca15242b5812312bd046e25189aa82232dec433863c80db18f4100806c80333e246568f1d0031043e0028b7b01fa322a084c00311ce259a07ec00301f903fe0018b79125203f64b1836d11cd02765bc836d1251023e5bd8b6f013a023c2938b7a811f023c002839d0139023e07f86a1168a027404780fd16e503fe1a282c081fb2dbc284800501d20c6c5bd8613067e111c07e8c19055604ec1218cb702d5023e5bd8b6f16e60734309808e813b1a845a2810901fe35fc5b9800516de03a419f8a57013904260028b6f06362d1435080ff16e607346d786fe81ff2dbc07f8b72820f000c1218524820b17242e384e8818f031c1414103828a13c408e41018d720cb207fcb7b0a4e18f401780050e862de4074833f041e10b459382ab0e3503f64f6800481f72dec309853f15e503be26f8b4f0e3e2b9c4928a5b013e2054429894d1312261a076c24319a101ae1e383c511ce206c1ae809b047100f66af806a8033253c272803d0de6006403640e7952a1c72072cb790ada061441d40e3997a333a06ec00516f62b044e481bb12be2502013cb0d161e2d1462186a1004e2dec61980dd15ea306a06ecc3316f603743098b7281bb2dec294800500060c6c12387e316d62dcc33d8cf3030a2d6c6704027800a091c5b981b501c603945b981b5000a2c945bd86cb0c8a0bc432486f9004e037454d816a81cb35845b740e3964a0c6c12384bf16dd038665e85d516e5037628c8b1511722de405384370cde38da06dca4f1b5900665dd803100310366152829e810310240404019929e3c7400c400380062dca06ac785096a033205dc4091a3a02ea069cadf15ba09d2066c64d1942323c2dc8ca281870a940e48046817f10240b080bb8de6230c05f40198176067400c40bf977601b65bd8f9b0a8e01b205ec3ff14ae189a00ccf1d1e0e2de446185b700321d7a05dcf0702c2253c7838b79118616dc0b98650817329dc52989d31491014e3c780530f1902de78e84a11a4902c65b780e9140102ae0748b6e8153019c1fe409f9a821d1204eca4918e2146454d409986fa157a04bc2e30c1235e45da409380ca0842045c743066102161238b188103230c3798bbb00d901f6427868c80db21c4319806c80ef3b2c1a0406d807e011c102406b85c60d1a031c44b048a2e5202ccb73038e0a72025cb73159e12e2023cfaf032500fe7db8552807b1fdc2f6403b8d022aac0a6403786e202c201ac13516ed009600784ea802f1f6c36f4005800a2dba003c10916e5001600b8025000a2dec12382ee800b2dec00280070fba2dca002c01700960014365815e800b0014025801716e601ac5bd80250c9619045b9833f049611d45c9838d1b5204a464140058096005c3648005152a2dcc32086450c9218ec0128b7b000e00f426b815f1c0200dc66e8ad700da27240e786b50d7e0cfc047803b074a36a401a403796f6005c012804b007a135c0af8e0116e6192431d800700b2020401b403d8096005c3648005152a2dcc322802516f6001c01e8ad71b2e27240e7833f10ba215c26f8b9d1086023c01a8de2807b012c00b803d0d96057a01ecb7b16e6005c125804b0c96191401280071086011c02c803c806b00fc01a4059804a2dec00b8e0116e6012c324863b000e1e8459c8036808f011c07e8270809700942b28b7a807b2e4c23a40378212018a012c02516f6001c3ee8b72804b00945bc80170cd62dec03b82470b0a191c2298b39089e11445b38b72804b2dcc5bc801700ee1b2c3f68b7b006e1a4435f86b50d9201f400385290cd62f7c002804b004a0cfc31e808b13ba0ffc27782b30c9222442768113183600f46f7827f06f201640c380850275022e5bd8743067e005c3358529000a091c00383f10eee03fc03081cb13c204ec238811304fa2ab4042c14f17e101f65b9804b00ee2de4036c01716f6021452b8ad7048e01b41238449130a21940e7406d8fda01f452b81cd081601b203ec07d073e0afc4ed806c810b2b5c36586c90fda01f41cf89db152e2d3c3c8899d159101f63f68c530e261fb456b8ac318a61e7c16989a5023d01de5bc801716f601dc2c28dae80ef012c42d8b79002e2dec03e8ce700ee1e846768005023e304c12387ed13b6) (q (ReplayFast.packedGroup 6 0x2d145b98c1516f6063c30e8eb7000a0c6c7c48f47071e3b340138f1d0caa33cc0118adf039e06144a280290cc62dbc69880b10a26307c19f8067009634cc255802b03be1582015c73d114a30946d287ef1abe18d41a38cad01763c1c5018f088047011c621800919e600540038b770ee21a845a28b73182a2dec0c780050636008c1db82bf16ee18741c7818516a600a413f869d0aee0dcc06f804116f100a63f98076804700145bd81e1030a00a4433893c80132dcc3508b45000e2ddc5bd838f008e009c5ed8b79001203ec3b88b6f0a261c3a004c047004e001c7668005188600d460085a71be22dcc6dc803d1d6e34c4011802b195a344400480e305fa011c0028027188600d460085a7063600540038b7716f62dcc30e8df1168a2f6c5bc81770d0210e421a8f47071e3b343508051020e09c40168029169e146460182a11c0a22940188ac71c6100c6002868117b62de408384a11e3a3c24204831b074e00c45dd83f900da017a004c015007a0022028c00516f603cc34d88e7032a16f403f82d8807b2dcc0238027188600d45ed8b7902ee10e40038b77000a2dec35083af092e065416c808700fe0c6c2de4035808e009c5ed8b7916f62d140038b77000a1a845b98c15031e2dbc2898c8d028202c2015cdb9000637c41be809906a20f6c718873d19ba0bf2011c37d00961cf46ac8e3119ba36944a2803c802b001c5bb8b450a0a011c5bd838f000a1a84015808f1356122c03880030046020c0068015052609140288b730c3a305404a80a900c633846c981b50216152401a81f7095d02a6170831b01ee2ddc56e82251412073c3d58dd30982081c38f862507fa103c4c04083811e001c5a286a101062dca011c6a116f62d140038b77011e006c01185af015e2dca04ac403080a2d7a041cb7b16ee30540ca818f0c3a14141c7808311e23252047c0070d422dcc5bb8b7b06b2359c60a402b8d9a2d14350800716ee14145bd86110a4e121c1df838f0b4a32542198b79008e1134599868106b627dc01584050b2200142f2855d063601de03b8d4c81072dec5bb838f06b21cfa023c545000e2ddc3508047169a2dca03bc06f180d011e0028047000e2ddc5b7842d01622dca015c08300560d72023cb730a8a1a8431e404196ee294c5b7840d015100fe58583a2803304cc0188bbb00ee02dc1fc87c9101600fc061829e800f00140208b79014e00640038ad7152a2dcc0da808f0636009c5bd8ac110ba215c4358047100606145558a2d12fa272427c8bc90ae215545a9895f145603ba023c019011e001c56b8a950645010600380271871001e0208b73000a001c3738b6e800f1a845b980190082001c5bd8743008e14ac41b88cf16f21a7404a835d0dc221041bb822e812b00140558b150a323452023c00500062dcc5bd874318861a6c473896316f2011c002800311ce2dcc5bd874304e2364c340896316f20a4c3508027011e00640038095016a151440189e3141102d65bd869d0c7a18e413f839112be30cc3dd88fd073d011e4ee810902ce05a46a48138800f2dec0038b6e80832dec020800716dd01065b98019168a02d435080050006258c122867d030a2dec3a181b5164a011c34e80dd005a2dbc19f85f703be010205acb7913ba02d45bc40d992be25ca05ac0050156061400c8b73036a023c5bd8c430d422b7452980e500322b740028b73036a023c18d8b4516f6310c35084d709a2132c06c869d016a18f444e863904fe28441c8829912be23f438589c90c3e0e7c55080f90ea903965248b6f0a320cfc68a869d01ca00145bd854515422a7c31e88cf1a9220946e9802d0bed03961db8cf313922b244358db3132222643008a8e816b135c00281b50636151440f86ff16dd00665b98945036a023c0028003063637c40138b451e3a2dec5a186a11b4a2a241768569024208ec70280e5000a1a845a28b73011e048405a801916022c94121824500bd03965bc8f07187227747c485d5145e061475b80d90d3a0374021827510ee2b7c2ff8219104a341c67083870a8a200c43c89c91b720bf459585a908221cf445281f7068e250c3f789cf150a039426584d709a2233408d40e59e8e13b405f874b072d03761228b7b03de239a06cc9dd01562dbc0898d1480bf1a0402f81b5000a0c6c5bd81851552011c06e88251b05017e0da800506362dec0c28047104a036402f8876808f000c053831b0506127c545806f01ea2e5a00ccc43003230042198c5102ed00660028003008e0614053831b0cfa0a0c5bd837b1d6e04845b981b5016a19b411d8e05048a090c5a28027011e36944a28df10d4201f476580e515120bb465c85690fde1cec00284e71e8e089c45287a7150a00641cb89431b721b5a072c0e5000a000c0c280a7063619f41418b7b0d42151459280d9093e2a2c0378b9701e9039640189dd108e28144a38da1095e152c06e40d9800a19f40da831b16f620944a48877159a010c07e407d800a0c6c5bd8c1515fe063c4a44047800a000c6f88da515120bb4090823b1c0a2dcc0da80b50cda32e45a284a118863c74013808f0ad225147cd8a95187236e417e8f09114a1e9c1ed8ad51582039c7188c990fe2102407284e709ea3d1c75b81c90dae05844a1803101822eec03e83f9016e201c3e4803f008e0362072c005036a2a540bb80a70636) (ReplayFast.packedGroup 6 0x2df205dcc5116f902e646b8b7c816f0adc5be40b58e422df2058c06b0cad02be54f8b7c815327c45be40a596562df2051c9dd16f9026e54a8b7c81332ca45be409595422df2049c005000609146c9409186ce1a8a047c82503d501ae1238051000a01ac5bc8962811b01240f0406b96f614a4123803d16f61a444ee8cbf0a3201ac5bd800516de03a456e8b73067e017c68a861f004e0362035c247007a01ac5bb8b7b0d2202e415b808d120203c45b9408d96de091c00280e908ea2dca035c06b000a2dec294869116e62dbc0588b4d085901ae5bd85290d2218f45b94065800a2dcc02f8a2e80a3000c0024025804a1acc5ba402580ca001c5b780eb0a120cfc22382ab06361b3460c8243048a01ac26d8b7913ba193c028806516de009446b80eb088e0cfc1ae89bf122a11ec6384051904201441b1802f04fd01465b78051164d019601e8b7c804b0194124802516ea02344518b7d0d8e2fba046c06504922f943668a2116e500965b7830b0f6a01945b9802502e20904000852316f901960328b750d662dca032c0650d42001c5be86c7089214c41cd4065947a01943d987b5007a02265d98b7c80cb2dbc1168b7280af015c002803d16fa01945b889dd03862ffc121824510361b345bc84e710de2dba032c057000a070c5ff8243048a206c01e8b7d06122dd400386cd01ee34343bd8ce516e501760208b7280af2dcc020c041007a2df2020c04116ea1acc002404f96ea008c19380a7185501060028057009e010407f405796de277401e8031009e001436681af078a3392027c0051bce2dba020c00516e21344269844919ca00c43598b74807f2df454a8030804f2dbc07482aa8037006c4f989f1004627745bc8c05014e0c6c0058c011c2e3754076823b048a2dd400380231c2e092454a8ad50efa2aac6128999156a163c2998758803700fc00589dd1802375418d802316f2029c33e82831c2e091467180ed13e627c4013800b13ba30046ea8b7900460c6c70b8245014e03b44f989f106ee0db44738a69008238ac56e801b073e2aec4cc8c2480830a3c016833d184a26645644027956601d4013811f008227cc1478057067a0e8a020cb4907462b741cf8545067a2b0c2bc87171332263a01fc0e916dd009e18d8023014e03b433e827f0112009c00a804e801727a45bb80410486002c122803f13ba2de4002831b014e009c011805d0d020054027405d96ee0104005803f014a001c4ee8b79000a0c6c053824913e6008c602801b0ef9013e30b81cd16920194108404193ba2de401180050636385a01fc02313ba2de400280a706360174020802313ba2de4002800b0636385c4ee8b79023e11bc0808b770c2e07340538c01048609141308b1b0ee2118c1c48365009e13c463f82c700de00fc39a405d8cfa0a0a01fc511184200fa027cb79014e2ddc237827f08c20d9424780d68083008c5bb8005063627745bc80a713e6002c00d861713e2301460085331c2e375433e80ed19c61a6c124823b048a239c5ba8771051e015c0328bb9005a001c37a827f1696013c0b782970d2a38a200dc9dd16f20cf433e828f050a14cc473400b93e627745bc8005014e0c6c5bb802318020224005833d0cfa0a3c5bd828505063754671861d071e239c1b6807518ce252413f871700ba38a421083fd0a262dba005c005063627745bc8c01001619f40da802d1b4203f441a8afc801727cc4f8802313ba2de40028b7718022b041cf832100360a345ba800712c62de424f81cf000a029c18d80230492090c6aa80a30506118452e84f709e20b1c167806f15fe0ddc6a181eb043e308402088af02c6124c005856e803727cc4f88005073e047c4ee8b7916ee0234124823b16ea001c00d8d5519c609fa046c9dd16f2008c4b180048113001400d80a48027026c0094087928a2dca041c75301060a0a03cc07915161d4c041c68104921b92031c06316f901de123807716f901fe0538003063236ac33e80ed149a1d6203ec0e916dd01de124823b00c60152038cb2316f901b65be82470e860fc2033cb7d049208ec3698063800e2dd202fc85b057e011a02dc9e916f901662f98b7880a30454064404b9146001c3724047863607c2020c501152500fe2f58b9a807b16145bd403596ee103c02d827e80632df40038d84805b0c6c069401f803e2df2015cb7d13e622b43bd401f800e2c1a00dc0030636029c00d867d0159006e00d8a9500060c6c0538aef000e0924015800316e6007c0e5806500360c6c0538015005208446198ab480571a0422d401f8006239c1228b730636029c33e80b300522dec30e88670499006e001831b014e007c00d81830cfa385c00a80b3005200ac122867d16e615146e48b7b11ce29a430e8092805700ac18d8b7300ca072c1088da118662b22015c8e706da1a8c5bd4029811a022414140278112008c046867d0505008e0018004802b0244063400991ce2bc4138400796e6001c5bd80091bae2dba004c005002a000c011800716ee002420a8b7280132dbc0028003000e2ddc5bd8b7300b205447028008804727744b18b78802b00540038b77004e2d140028c430d420c6c122823b04861dc47028b730012300458189dd007e2de4053867d024e061403e8282802b000c00240099be2310c02380150012001c5bb8771092e36e404c837d0d42))) (q (q (ReplayFast.packedGroup 6 0x1a742c0837712fa00c4011400b8012009c3d0800a804700143de8a408013009c011801b000a0c9c0c2803d00da0104012800901ce240c560806719e600b40498b5b10ce0062013c005004e22d45b74027800a008c00d8185023e06d4193806d16de239402380e914f62dd400380330d7600ac01080a10502009c0c484ff1b221c042fd84ae8057006c0c2806d0492001c372868100ce15140028b6f023e1a7401d802b11ce135c3734033803606d40028b6f008e019c0368095015e35045fa403196e20392015c185000a047c00c801b0122023c5338d42804f008c0508073010601bc5c8401b96f201fc0004019800a2b7c49c808d0d39005e5b7833f004d00060008051000a2de41238962801302bc04a803e800300ac002803101fe06145bc867d0012037c0198e3101ea36e45b98f4701362de401a84a11e3a00140008049000637c4043802b00623c246da8c2d11ce01dc702836501e2006c3c48da505fa1b5c65c88a5002e3e6c1a38097128610240608018801300140008049000600ac1938b79014e00c40c2867d01fa03e400480150d462dea01ac00500020124001802b064e2de40538031006a061433e80fd01f2002400a86a316f500d6002807d064e037c02d8b73006601dc68b8b6e8067240c012401580ea0a0a000c003005600141938b79014e00c40c2867d01fa0a0c4118afd025e13c427b800116e6001419380030cfa029c0c28283058a06d400a400196f2001400181850cfa00ac01880ff014e03e4193800901fa2bf46158b75000e00cc14180751566375401b8b6f0002038c1e08a09073e02546f68d391a822dec4348c33193a33a41c68034806f023c5b9403392c6035c086804d01b23722015ca5b16f219f40c28005006237540218327014e000c079802d038200dc2738929143e04741bb837300f625f45d88c27006600aa01bcb73000a029c193800318562dd40038963049219f41478b6f067e00dc04a80af0f72027a01bcb6f000a010c008800f001a1dec07880d7006e36ea00ac0030cfa06140028327014e00540f685fb16e62dec4578b870c361be2026c963014e0c9c1248c2b00c6015201fcb17004900de0db892a80632de4219800516f2000c4b1823b16ea001c1248cfb0176311a012cb73004a002c5bd8743034900ae00a827e80172b1c5b98025030a002a012cb6f004a2dec0678b72804b2dcc5bd802b004a00145178185064e132400380a1014e2de405b80d314a6028c02e86d30bae29c453e86e50a8a1a04052804f0d3a24e401d8d43184a26e44c8826f0a162b0c0638927197a037443b8d8b044211fc3c9402b804a008c0c28005064e13240038b6f005602dc0698a530146330c02e85d701d61b9406c8083088e0294148811f0d0229f45178185064e1a7449c803b1a8607cc61282cd132212dc2858ac30336249c65e84e90f2e21dc06281fb03fa2452015c0251b4a2a240118df105da15a403c8005005628bc75b8185064e251426480071f122dbc78e8b791e12128433e89631c260a0c702803110be21840708cbd087636e417e87b9016a1cf4452805901b2340c3f7878903121e9c5428d311abe250c1cb80bf1e8e10cc50f88e31c16033424c83251b6e0b142ff88ca806301e4002802500562de42648b6f0062151404a80af00ae00940158031012a15145bc867d000a0c9c5b787b9007e03ac27388e3146e1c5469e8036807f01e4012802b0a8e00140118b790cfa035c67d81851c2638146d28a891be20bb42b48a2f1d6e2dbc7a382270e7a22943f7803f009a12b45f9810080af2be4681809f16f20014193805701d610cc50f8d3d08de0354619895e809f061408f8004809b2de42508f091f363adc7c480051e3a1e9c5428081003608aa01fc0051b4618346504031800a2de462781e10086043a015cb6f013600c402b80db009e001c264803f003e00ac054807101320c840268aeb15da2e24493847f1209013e5b7803100ae030c5bc804f000900c65b98ad50062033c5bd4031800e026c077803f005602a4190402596e6001404e802501c601e45bd8005013a01a4017802501862de46f6803119f619f406b8b6f067e00145b7802714b609fc6748ca0806300c40678b6e80d302745bd8add000a0a3c42c871716e62dbc0348025067e28cc0618b790cfa032c5bc80a7145a38a452d8c9c813b2b7442d800501ee034442d8b7b16e6040c40f854501ee30cc4af8aed012a04640028b6f01d6033c19f82ab088e256413f81d301922dbc284828f10b20d7403489a517ee02e404e827081931ee402c80d314a603242eb8a71020e3412068c0c316f228b4053867d01a2216438b89a5132e2a0c71440d1903e0254068410792122e9202ccb7915f20162081c4c9019e2dba03cca7700b6296c5254067848e019a039c07300f1014e3448052809b01345be40e190b60382004c0030011040618d894880ff01fc00240ed800603b2042c003010903ee0038d8481f3000c52640f795ba2b0a07acdb9004637c41be40038006001200dc01b16f901b64ee8b7c8017002c5be404b80962df2035c06b00d9001e0038b7c81e30e8c5be40ef99de2df2073c58716f903460688b7c81cb01ac3bb40e3924a2df206fcccf16f903760b28b7c81b3193c5be40d799c62df2069c8d716f903264768b7c818f14e45be40c3856e) (ReplayFast.packedGroup 4 0x2dec0338041000a0914022808a801f0014473801304e100365b98005004a0084529800d01d200540e6833f1c3e374c00f804b1a2a005c13f8367003900360068b73000a075401280e9067e15bc2f0800503aa018408b8038801b2dcc0028011001e003419f8b26804300140108001004600941248bdd008e2dca011c01500422dd4003800100461b3401a4021800a00040128e1f16e50076010801d16f61734153401f800a005418d8077061d00565b9802b000200bc002802500562de400081cd0cfa00c43688015000a2dbc00b804704fe097c4ec4015800a00ac5bc867d00621b4400a827f002d0056002800300562de418d8e170062029c33e828301da0054545806f06da1a6c4738b968033006400f404b8a3214245244017802e0012012c7a10049007e0048b7a8033006400f400b8032002a012c0190049012600c804a8087006404440078032001a020c019017a2df201fc01901f500f600c80d8806f00644604035803202ea019c0190dc900c600c8cfa805b0064372402b8032028a011c77b00332dcc00c8b7a8037216c00d401f8002026c5df801e803300645b085290cd61a440584019800a00645b7401b80122dca00cc24700d6072c023400b93f2280c3724009800a28bc0c2811f00360024529800b0cd614a412380850032)) (q (ReplayFast.packedGroup 3 0x265b9800b002a2dd401b8183001200fc0248b7b0a8a1a042d7801b0afe2b7c30f895e801300140058b75002a00dc0c18007036a011c124803d005a2dec34080090b5e2fc401d822e80172dcc0068021002a2dd401b8013000a2dd40108015001e0cfc074800715ba2dec008885d00be092401e80670066010c6ba804114ce1d744fd800b12b2014a009c019004e2dea008c005001e0034010802516ea00545bd8add067e03a40038ac100220014074824908e900460198185000a151456e8d750082256401d400f800a00945bd87430022011c0e5800f000a0044006802100ca28bc02083b6801f1b8400740118042) (ReplayFast.packedGroup 1 0x28001004a02ac11d831b16de2dcc68b400196de0014005801500060c6c5ba800700122de400080a716f619f405680b3005201dc01e81051265))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008002400000040006000000000000020008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008002400000040006000000000000020008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008002400000040006000000000000020008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 101, 157, 158, 174, 202, 205, 219, 230, 235, 250] 0x400084008002400000040006000000000000020008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)

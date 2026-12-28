import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xfcdf225c)) (leaf 0x1e636c698c3)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x137e6827e)) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11562326a)) (leaf 0x18620c21803)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x161ebc296)) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x108e0a264)) (leaf 0x1da3ac6686d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1448d8)) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x126645274)) (leaf 0xb155b2b4)) (.fork (.fork (leaf 0x1f22e45b839) (leaf 0x1538f6)) (leaf 0xeddd4254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 38 6 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩,(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 25 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 33 6 (by decide))⟩,(prev h 0 3 (by decide))⟩,⟨⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩,(inc h 17 5 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x102dfe260)) (leaf 0x1fe37c6d8cf)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13e675282)) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1388c0)) (leaf 0x20230440841)) (.fork (.fork (leaf 0x1d62ec5582b) (leaf 0x16ced229c)) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x10e615266)) (leaf 0x7)) (.fork (.fork (leaf 0x10116f) (leaf 0x153ea028e)) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13065927a)) (leaf 0xb956b236)) (.fork (.fork (leaf 0x1da3746684d) (leaf 0x1578fe)) (leaf 0xf55e3258)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 40 5 (by decide))⟩,(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 31 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩,⟨⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩,(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 26 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 5 (by decide))⟩,(inc h 2 5 (by decide))⟩,⟨⟨(up h 102 [110, 118, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(inc h 19 6 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xffdf825e)) (leaf 0x3e86f0dc1b63486505a)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13ae6e4da)) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x118e2a26c)) (leaf 0xbe15c0f817)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4586)) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ae0e41a)) (leaf 0x1ea3cc728b5)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14685c)) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13c848)) (leaf 0xb5563234)) (.fork (.fork (leaf 0x1aa33462845) (leaf 0x184f022aa)) (leaf 0xf15db256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 22 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 39 5 (by decide))⟩,(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 7 (by decide))⟩,(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 25 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(inc h 1 4 (by decide))⟩,⟨⟨(up h 98 [102, 106, 34] (by decide)),(inc h 60 6 (by decide))⟩,(inc h 18 5 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x105e04262)) (leaf 0x1ea3b4728c5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x142e7e284)) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x12263d272)) (leaf 0x2023fc4087f)) (.fork (.fork (leaf 0x1e62dc59893) (leaf 0x151872)) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11161b434)) (leaf 0x2102202402803004)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292)) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x13466127c)) (leaf 0x11d80a)) (.fork (.fork (leaf 0x1a233c668c9) (leaf 0x2bb)) (leaf 0xf95eb25a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 41 7 (by decide))⟩,(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩,⟨⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 27 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩,(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 37 6 (by decide))⟩,(pinD h 4 0 (by decide))⟩,⟨⟨(up h 104 [103, 102, 100] (by decide)),(start h 5 (by decide))⟩,(inc h 20 7 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xfedf625e)) (leaf 0x1be3746d85b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x140850)) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x11762726c)) (leaf 0x19222424809)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868)) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x109e0c416)) (leaf 0x3e87b0f41e638869072)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14585a)) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x128e4a276)) (leaf 0xb355f2bc)) (.fork (.fork (leaf 0x17e2ec5783f) (leaf 0x1548f8)) (leaf 0x12b826)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 22 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 39 0 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩,(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 25 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 34 4 (by decide))⟩,(prev h 0 7 (by decide))⟩,⟨⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(pinD h 18 0 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x103e00260)) (leaf 0x1e639c718a3)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1428d4)) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11fe38270)) (leaf 0x20238440861)) (.fork (.fork (leaf 0x16e2d459833) (leaf 0x150870)) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x110619268)) (leaf 0x5d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x156ea6290)) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e8cc)) (leaf 0xbc5712e0)) (.fork (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x2b3)) (leaf 0xf75e725a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 41 1 (by decide))⟩,(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩,⟨⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 0 (by decide))⟩,(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 27 4 (by decide))⟩,(filled h 28 (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 47 5 (by decide))⟩,(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(prev h 3 4 (by decide))⟩,⟨⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(start h 1 (by decide))⟩,(inc h 20 3 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1308b0)) (leaf 0x1ba36c6685d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13be704de)) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b62f26e)) (leaf 0x1622bc1882f)) (.fork (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb594)) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10d613266)) (leaf 0x1ee3cc738b7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x150e9a28c)) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x10314b) (leaf 0x12d653278)) (leaf 0x11b806)) (.fork (.fork (leaf 0x1da374688cd) (leaf 0x1568fc)) (leaf 0x12c8a8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 39 7 (by decide))⟩,(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩,⟨⟨(up h 85 [87, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩,(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 26 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 45 7 (by decide))⟩,(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 1 (by decide)),(inc h 35 6 (by decide))⟩,(pinD h 2 0 (by decide))⟩,⟨⟨(up h 102 [104, 110, 118] (by decide)),(pinD h 61 1 (by decide))⟩,(pinD h 19 1 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x106e0640a)) (leaf 0x3e8770ec1d63886506a)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x145e84506)) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x13a8c4)) (leaf 0x1de3ac578ab)) (.fork (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x113e2026a)) (leaf 0x7f0fc1f03c0700c0)) (.fork (.fork (leaf 0x104a07) (leaf 0x15deb4294)) (leaf 0xdedb624c))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13f84e)) (leaf 0xc05792f0)) (.fork (leaf 0x1e636c6a8d3) (leaf 0xfb5ef3dc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 24 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 42 6 (by decide))⟩,(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩,⟨⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩,(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 28 4 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 49 5 (by decide))⟩,(inc h 13 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(prev h 4 5 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12f82e)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13866927e)) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13683c)) (leaf 0x1322240c809)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1626bd296)) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10960b414)) (leaf 0x3e87b0f31c434859072)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14968b288)) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x13b846)) (leaf 0xb255d2b8)) (.fork (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6)) (leaf 0xee5d53a8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 7 (by decide))⟩,(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 7 (by decide))⟩,(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 25 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 43 6 (by decide))⟩,(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(prev h 0 5 (by decide))⟩,⟨⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩,(prev h 17 6 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1035ff260)) (leaf 0x1e6394718c3)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13f677282)) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11ee36270)) (leaf 0x1a233c2884f)) (.fork (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x134838)) (leaf 0x4e01c)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x148860)) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13165b27a)) (leaf 0xba56d236)) (.fork (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x18c7112ae)) (leaf 0x12d82a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 40 7 (by decide))⟩,(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 31 5 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩,⟨⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩,(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 27 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 47 0 (by decide))⟩,(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(inc h 2 7 (by decide))⟩,⟨⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(inc h 62 7 (by decide))⟩,(pinD h 20 0 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1005f93f0)) (leaf 0x1ba36c6a8cd)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b66f4dc)) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1378be)) (leaf 0x14227c1081f)) (.fork (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10ce12266)) (leaf 0x1ea3cc6a875)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14fe9828c)) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12c651278)) (leaf 0xb6565234)) (.fork (.fork (leaf 0x1ce33c638c3) (leaf 0x185703604)) (leaf 0xf25dd256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 22 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩,(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 26 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 45 5 (by decide))⟩,(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 35 4 (by decide))⟩,(inc h 1 6 (by decide))⟩,⟨⟨(up h 99 [97, 103, 115] (by decide)),(prev h 60 7 (by decide))⟩,(inc h 18 7 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x106605262)) (leaf 0x3e8770eb1c43285506a)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x145683286)) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12363f272)) (leaf 0x1be36c4f89b)) (.fork (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e72a2)) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x111e1c436)) (leaf 0x2402803004003004)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x15b6af292)) (leaf 0xdd5b324a))) (.fork (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0x134e6227c)) (leaf 0xbf57723a)) (.fork (.fork (leaf 0x1a233c66851) (leaf 0x2bf)) (leaf 0xfadee25c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 24 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 5 (by decide))⟩,(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [77, 79, 109, 111] (by decide))⟩,⟨⟨(up h 91 [92, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩,(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 27 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 7 (by decide))⟩,(inc h 12 7 (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(inc h 37 7 (by decide))⟩,(inc h 4 3 (by decide))⟩,⟨⟨(up h 104 [103, 102, 40] (by decide)),(start h 7 (by decide))⟩,(inc h 21 3 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xff5f725e)) (leaf 0x3e86f0db1a43284d05a)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a66d280)) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x117e2844e)) (leaf 0x420740c815)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298)) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10a60d418)) (leaf 0x1f23d4798b5)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14ce9228a)) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x129e4c276)) (leaf 0xb4561234)) (.fork (.fork (leaf 0x388690ca18c31061842) (leaf 0x181efc2a8)) (leaf 0xf05d9256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 22 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 39 4 (by decide))⟩,(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 29 5 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩,(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 25 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 44 6 (by decide))⟩,(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 34 6 (by decide))⟩,(inc h 1 2 (by decide))⟩,⟨⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 59 7 (by decide))⟩,(inc h 18 3 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1318b2)) (leaf 0x1e63ac718a3)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x141e7c4f6)) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1398c2)) (leaf 0x2023e440879)) (.fork (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0)) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x110e1a432)) (leaf 0x6a054)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x157ea8290)) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x133e6027c)) (leaf 0xbd5732e4)) (.fork (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x2b7)) (leaf 0xf85e925a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 41 5 (by decide))⟩,(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩,⟨⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩,(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 27 5 (by decide))⟩,(filled h 41 (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩,(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 5 (by decide))⟩,(prev h 3 6 (by decide))⟩,⟨⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(start h 3 (by decide))⟩,(inc h 20 5 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1025fd260)) (leaf 0x1c237c6d8cf)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1418d2)) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11c63126e)) (leaf 0xf61cc1d833)) (.fork (.fork (leaf 0x1d62bc5588b) (leaf 0x14e8ec)) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10de14266)) (leaf 0x5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1478de)) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13d8ca)) (leaf 0xb8569236)) (.fork (.fork (leaf 0x1da374668c5) (leaf 0x188f0a2ac)) (leaf 0xf45e1258)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 40 1 (by decide))⟩,(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩,⟨⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 26 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 46 1 (by decide))⟩,(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(inc h 2 3 (by decide))⟩,⟨⟨(up h 102 [98, 110, 118] (by decide)),(inc h 61 7 (by decide))⟩,(inc h 19 4 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x132834)) (leaf 0x1da3ac728cd)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x146685508)) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x125e44274)) (leaf 0x1ee3cc5b8b3)) (.fork (.fork (leaf 0x1722dc5a839) (leaf 0x17aeee2a4)) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x114621440)) (leaf 0x12620c09803)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294)) (leaf 0xdf5b736c))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x13766727e)) (leaf 0xc157b2f4)) (.fork (leaf 0x1b635469853) (leaf 0xfbdf03de)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 42 7 (by decide))⟩,(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 33 5 (by decide))⟩,(cycle h [89, 91, 121, 123] (by decide))⟩,⟨⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 7 (by decide))⟩,(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 28 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩,(prev h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 38 5 (by decide))⟩,(prev h 4 7 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xfcdf23e2)) (leaf 0x1e636c69893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x137e684ce)) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x115623444)) (leaf 0x12222408809)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x161ebc576)) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10960b264)) (leaf 0x1de3ac678af)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x148e8a288)) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x126e46274)) (leaf 0xb1d5c2b6)) (.fork (.fork (leaf 0x1722d454839) (leaf 0x17def42a6)) (leaf 0xee5d5254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 38 6 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 28 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩,(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 43 5 (by decide))⟩,(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 33 7 (by decide))⟩,(prev h 0 4 (by decide))⟩,⟨⟨(up h 92 [90, 84, 28] (by decide)),(inc h 58 6 (by decide))⟩,(inc h 17 6 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x102dfe3fa)) (leaf 0x1be36c6789f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13ee76282)) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e635270)) (leaf 0xea1942a845)) (.fork (.fork (leaf 0x1622bc5588f) (leaf 0x14f8ee)) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e615428)) (leaf 0x87)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1546a128e)) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0x19e1442784b) (leaf 0x130e5a27a)) (leaf 0xb9d6c236)) (.fork (.fork (leaf 0x1be33c6384f) (leaf 0x18bf102ae)) (leaf 0xf5de4258)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 40 6 (by decide))⟩,(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 31 4 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩,⟨⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 54 1 (by decide))⟩,(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 26 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 46 7 (by decide))⟩,(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 36 6 (by decide))⟩,(inc h 2 6 (by decide))⟩,⟨⟨(up h 103 [99, 111, 39] (by decide)),(inc h 62 6 (by decide))⟩,(inc h 19 7 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xffdf83ee)) (leaf 0x3e86f0dc1b63486509a)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b66f280)) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13783e)) (leaf 0x13e25c0f817)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a)) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x133836)) (leaf 0x1ea3cc6a8b5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1468dc)) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x13c8c8)) (leaf 0xb5d64234)) (.fork (.fork (leaf 0x1ae33c638c3) (leaf 0x1857032aa)) (leaf 0xf1ddc256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 22 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 39 6 (by decide))⟩,(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩,(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(inc h 1 5 (by decide))⟩,⟨⟨(up h 99 [97, 103, 107] (by decide)),(inc h 60 7 (by decide))⟩,(inc h 18 6 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x105e04406)) (leaf 0x1ee39c63867)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1438d6)) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x122e3e272)) (leaf 0x1de33c5788f)) (.fork (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee62a2)) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x111e1c268)) (leaf 0x610a212422843084)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x15aeae292)) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x1346614c0)) (leaf 0x11d88a)) (.fork (.fork (leaf 0x1a233c66891) (leaf 0x2bd)) (leaf 0x12e8ac)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩,⟨⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩,(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 27 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩,(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 37 6 (by decide))⟩,(pinD h 4 1 (by decide))⟩,⟨⟨(up h 104 [103, 102, 72] (by decide)),(start h 6 (by decide))⟩,(pinD h 21 1 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xfedf63ea)) (leaf 0x1be36c4d85b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1408d0)) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x117e2826c)) (leaf 0x7a0b40e80d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c8e8)) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10a60d264)) (leaf 0x3e87b0f41e6388690b2)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14c69128a)) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12964b276)) (leaf 0x11a804)) (.fork (.fork (leaf 0x18e31461883) (leaf 0x1816fb2a8)) (leaf 0x12b8a6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 1 (by decide))⟩,(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 25 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 44 5 (by decide))⟩,(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 34 5 (by decide))⟩,(pinD h 1 0 (by decide))⟩,⟨⟨(up h 97 [98, 99, 65] (by decide)),(inc h 59 6 (by decide))⟩,(pinD h 18 1 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x103e003fe)) (leaf 0x1e63ac718c3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x141e7c284)) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x139842)) (leaf 0x2023c440871)) (.fork (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x110e1a268)) (leaf 0x6604c)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1576a7290)) (leaf 0xdbdb035e))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13365f27c)) (leaf 0xbcd722e2)) (.fork (.fork (leaf 0x378680cf1943184704e) (leaf 0x2b5)) (leaf 0xf7de825a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 41 5 (by decide))⟩,(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩,⟨⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 27 5 (by decide))⟩,(filled h 37 (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 6 (by decide))⟩,(prev h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 4 (by decide))⟩,(prev h 3 5 (by decide))⟩,⟨⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(start h 2 (by decide))⟩,(inc h 20 4 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x101dfc260)) (leaf 0x1ba3546685d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x141852)) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11be3026e)) (leaf 0x7e0ec1b833)) (.fork (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10d613424)) (leaf 0x1ee3cc6b8b7)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14785e)) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12de54278)) (leaf 0xb7d68236)) (.fork (.fork (leaf 0x1da3446684d) (leaf 0x1887092ac)) (leaf 0xf3de0258)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩,⟨⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 26 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(inc h 2 2 (by decide))⟩,⟨⟨(up h 102 [104, 118, 38] (by decide)),(inc h 61 6 (by decide))⟩,(inc h 19 3 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10760740c)) (leaf 0x1e23b4758cd)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x146685286)) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643274)) (leaf 0x1ea3cc5a8b3)) (.fork (.fork (leaf 0x1f22e45b8b5) (leaf 0x17a6ed2a4)) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11462126a)) (leaf 0x11620c05803)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x15e6b5294)) (leaf 0xdf5b724c))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x136e6627e)) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1b635469893) (leaf 0xfbdf025c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 24 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 42 7 (by decide))⟩,(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(cycle h [89, 90, 121, 122] (by decide))⟩,⟨⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 6 (by decide))⟩,(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 49 6 (by decide))⟩,(inc h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 38 4 (by decide))⟩,(prev h 4 6 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfe5f525e)) (leaf 0x1ee35c63857)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1386694d0)) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1368bc)) (leaf 0x15222414809)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578)) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x109e0c264)) (leaf 0x3e87a0f31c434859072)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x149e8c288)) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13b8c6)) (leaf 0xb2d5e2ba)) (.fork (.fork (leaf 0x1822fc5b8af) (leaf 0x154878)) (leaf 0xeedd63aa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 38 7 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 29 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩,(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 25 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 43 7 (by decide))⟩,(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 34 1 (by decide))⟩,(prev h 0 6 (by decide))⟩,⟨⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩,(prev h 17 7 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1035ff3fc)) (leaf 0x1e639c718c3)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13f6774ec)) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f637270)) (leaf 0xb215c2a853)) (.fork (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1348b8)) (leaf 0x5a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1488e0)) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e84c)) (leaf 0xbbd702de)) (.fork (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x18ff1862e)) (leaf 0x12d8aa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 23 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 40 7 (by decide))⟩,(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 31 6 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩,⟨⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩,(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 1 (by decide))⟩,(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(prev h 3 3 (by decide))⟩,⟨⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(prev h 63 7 (by decide))⟩,(pinD h 20 1 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x130830)) (leaf 0x1ba36c6a85d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13be70280)) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11ae2e26e)) (leaf 0x15a29416825)) (.fork (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb29a)) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x10ce12422)) (leaf 0x1ea3545a875)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x15069928c)) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x12ce52278)) (leaf 0xb6d66234)) (.fork (.fork (leaf 0x1da344668c5) (leaf 0x15687c)) (leaf 0x12c828)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 39 7 (by decide))⟩,(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 7 (by decide))⟩,(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 26 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 45 6 (by decide))⟩,(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(inc h 35 5 (by decide))⟩,(inc h 1 7 (by decide))⟩,⟨⟨(up h 102 [104, 98, 118] (by decide)),(pinD h 61 0 (by decide))⟩,(pinD h 19 0 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x106e06262)) (leaf 0x3e8760eb1c43285506a)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x145e84286)) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a844)) (leaf 0x1da3ac568ab)) (.fork (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874)) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1358ba)) (leaf 0x640a813024043084)) (.fork (.fork (leaf 0x102a03) (leaf 0x14a8e4)) (leaf 0x12689c))) (.fork (.fork (.fork (leaf 0x104151) (leaf 0x134e624c2)) (leaf 0xbfd782ee)) (.fork (.fork (leaf 0x1b6354698c3) (leaf 0x63e)) (leaf 0xfb5ef25c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 24 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 42 6 (by decide))⟩,(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(cycle h [85, 86, 117, 118] (by decide))⟩,⟨⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩,(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 49 1 (by decide))⟩,(pinD h 13 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 1 (by decide)),(prev h 37 7 (by decide))⟩,(prev h 4 4 (by decide))⟩,⟨⟨(up h 105 [106, 109, 97] (by decide)),(finish h)⟩,(inc h 21 4 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xff5f73ec)) (leaf 0x3e86e0db1a43284d05a)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13ae6e280)) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11862926c)) (leaf 0xba1540e815)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x165ec4298)) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x10ae0e264)) (leaf 0x1fa3d4798b5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14d69328a)) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12a64d276)) (leaf 0xb4d62234)) (.fork (.fork (leaf 0x1aa334628c3) (leaf 0x1558fa)) (leaf 0xf0dda256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 22 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 39 5 (by decide))⟩,(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩,(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 25 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 44 7 (by decide))⟩,(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 34 7 (by decide))⟩,(inc h 1 3 (by decide))⟩,⟨⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 60 1 (by decide))⟩,(inc h 18 4 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x105603262)) (leaf 0x1e63ac71863)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14267d284)) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x121e3c272)) (leaf 0x2023f44087d)) (.fork (.fork (leaf 0x1e62dc598a3) (leaf 0x173ee02a0)) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11161b268)) (leaf 0x79072)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1498e2)) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x133e604be)) (leaf 0xbdd742e6)) (.fork (.fork (leaf 0x3b86f0d019e3286308e) (leaf 0x2b9)) (leaf 0xf8dea25a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 24 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 41 6 (by decide))⟩,(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩,⟨⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩,(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 27 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩,(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 37 5 (by decide))⟩,(prev h 3 7 (by decide))⟩,⟨⟨(low h 103 [104, 101, 99, 111, 119, 71] (by decide)),(start h 4 (by decide))⟩,(inc h 20 6 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1025fd3f8)) (leaf 0x1be36c6b8cf)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13de74282)) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x138840)) (leaf 0x1722dc1c837)) (.fork (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10de14426)) (leaf 0x85)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x15369f28e)) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12fe5827a)) (leaf 0xb8d6a236)) (.fork (.fork (leaf 0x1da3346284d) (leaf 0x15787e)) (leaf 0xf4de2258)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 40 4 (by decide))⟩,(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩,⟨⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩,(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 26 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 46 5 (by decide))⟩,(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(inc h 2 4 (by decide))⟩,⟨⟨(up h 102 [98, 118, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(inc h 19 5 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1328b4)) (leaf 0x1fa3b4758cd)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x144858)) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x125e44486)) (leaf 0xb0d5a2b2)) (.fork (.fork (leaf 0x1822e45b839) (leaf 0x153876)) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x114e2226a)) (leaf 0x14620c11803)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14b8e6)) (leaf 0xdfdb824c))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1376674cc)) (leaf 0x11e80c)) (.fork (leaf 0x1e636c6b8d3) (leaf 0xfc5f13e0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 33 5 (by decide))⟩,(prev h 0 2 (by decide))⟩,⟨⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 58 0 (by decide))⟩,(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(inc h 13 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 38 5 (by decide))⟩,(pinD h 5 0 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x994012804f009a036c14686d48e3719140ea81cc8e3309bc1288225048d1c5e08d8291022d1c5610782b504211c4e0d982668e23041c136470f8c8a0732386c05104c91c2e086826c8e13190401c470780aa0992382c04d04c91c0e02782648e03014c13246ff81ba09aa37ec63f00351bee06d826a8c9b193406346f981c209aa37bc24504dd1bd6124826e8dcb091c13746a18d4209a2337c641031519fe33f866f07460e6c1cc806f04c919be337837706f60d9437246e18dc20c4a35cc6b90b791bce35c85ba8cdf19bc1c846dd8dba0cfa36cc6d90699183e13580230c1e037a378c465037a119a377c465037e119a310c26b01ba188406f4679892a19e424946ed88de119414f84668dd714240fa850a8dd309b434f86e784da03e4099810c8d5b04d409e86ad041d1986127824d04f119a612182348cf3072405282688c9309a404f86c68c8709a404f80990cdb025404986368c9706740cc86388ce307ec0fb86388dc71b8c338864b0cda1a041e386430c920d9433c836d06ee0dfa324c3770c920e041c98669075119c631983f08dc7100c20086e30ce20fca371c68107861a2434886478c660fba340c6810c8e19bc1c986e30c920e0a323c3a70cde0e3c1c383a507360a541cc466f8dc60ddc1bf46e58cee0da2371c6770cf20dba33bc6770dc61b9433786470dc21982372c6dd06811b8e36c834e8dc30c3c0c483108c9f127c32784a08ce7134432684d28dbf15740a1855a8ceb166c366859c8d731ae42dc81670b6d1ae635c826e8caf175c32b85d88cb3177c32c85e08c9319e41b986490db219d41a946798cf21b7c36e86728dbf1b641a846dd8676099c19e86a704c918ce1f2863304d206841f346db898e02f426246d98692011c1a546d78a06144c28a85090a1613f415284f88dab03cc078863a8ccf040433346d3846e0ae411c461f8226187c08c46d182aa055c31d46cf840a09b2366c15d048209aa356c2030d591ae62db85b90d72095413646cb8b7e05c42e046c9883a10c2363c09904d1194e2d486530b551b1614d80988d8714fc09085408d83149429846518aca19442b346bf8b861afa32ac6550b991afe32a85ca8d7b09b408482a302151aee2c481590b151ae62db81690b711ade0f682b303d519562e386550b911ad60ec81e68d3b1a7412246b3836206bc31c46b1813609a2357c1ff043e0842356c2010c711aae04e82688d53033406486368d4f00fc0c7826c8d4b094c13646a384a6091a350c09d053a026a34fc11f023a18ea34ec227045218e234dc06700d218ea34cc5e70bed198e33184b48d2f198c25946958cc612c2349c663095d192e32583e28d23192c1f0468f8c960f7a346c64b07b91a2e32583da8cdb19b41ea46898cda0f4a343c66d07a11a1633683ce8d0719b41e646438c860eda340c643076919fe32183b28cfb190c1d8467b8c860eba324c64906c119e6324835e8cef19241ae465b8c920d6a339c673068519be33783328cbb19bc19846478c8e0c92332c6470645198618a86610cca0c1a335c6610605199e08286368cc712ac32284ac8c0f018430380628cbf08ac11686388c870eac32183ac8cdb0f240cb83ca8ce30ee414b83ba8c670f9403f83e68c970f5c32583d88cd30d9433486750c920e54319835306c20dc4334839706ee0e02319c38706920a4c1a546698cd218cc32483630cea0d5433883470cde0ce4336865f0cc6199c335865d0cb617d42f982c88cb7196c16b465d8cba0b92335c66b05dd199e33382fc8cc7198c186465f8cbe0c72336c66d065518ce1b283748cd30ddc1c246618cc20bc431f82f28cc3198417a464986ae19241ac46758ce619c41a246738ce619d433486650cc20c5c18c8311060a0c1c18082f50c660bca33ac647064d19ce33783348ce319c4323866d065119c633783368c8f0c7c32383208cdf0cb4320832e8cdb197c334831a8cbf198c32f830a8cc7199c33182fa8ccf19ac33382ec8cd719ac33685f30be20b1a336c65b05a919ae32e82e28cd3197c33283088cbf198c32f82f88cc7199c33182ea8ccf199c33485f10bde0b12334c65b05a5199e32e82e08ccb197c33082f68cbf198c32f82e88cc7198c33285ef0bda0b0a332c65b05a1198e32e82de8cc3197c17386610cc617ac2f482be8cc7196c16646618cba0b6a32fc65f0cc217b42f582c08cc3196c167465f85ba197613082d88cb70974165465980120ac4005465780120abc005465580120ab4005465380120aac005465180120aa4005464f80120a84005464d800a0a24003464b800a0a1c0034649800a0a140034647800a0a0c003464580020a040014643800209fc0014641800209f4001463f800209ec001463d84c6097c13b463b84c2097413a463984be098c139463784ba098413846358396000a319c185000518c60018183000118be0018181000118b6001817f000118ae001817d000118a60bd80088c4f058c0044625818a0012311c0c30009188606080048c3f02fc002461d814e000230dc07b0009186603c80048c2f01dc002461580920012309c0370001184601a80008c1f00cc002460d80620012305c02f0009182601680048c0f00ac002460580320002301c017000118060028015000d17fe0028013000d17f60008011000517ee000800f000517e6000800d0005) (ReplayFast.packedGroup 6 0x19ce2a686728e3b1c7439a46338c6619ec364876908091df63be854b0ca11a16111820c8de7039c27c46bf8af21db234cc1110a651956111818703cd1d3e3a782668e031c04132464b8c9608d236fc4530de21164235468b84ca0ddc34547378e4e11fc39686970d821a3c39884f10e3a140439a85130e6e148c36f852f0caa14dc34c85450d7e153437986730d0a1dec3aa465f8cbe1c3a377c46508ce1bbc0e082788ddb11c4376845308b11ce60fc87388f071bf431b469d834e1a7231ec4650c7a119a307c09f01051c2602187088c431884307863a8f031dec2bd470b84da02bc13681390e151dfe35c820e8d4f1a9c13246158e0a1854381469582820114089461b8102186c041475d8afe1cdc36f86550b02163434286f30d7e1a6234ec26f04b21a72345c7750d1519f635c814302460842370c6790e1d1b6e2e081730b7d1c7638e86da8ca31c7432847338e661b82327c75b0c9d19ae3ad866a8d1f1d6c34747278eb61c9a346c7330d191c7e399871e8cef19dc21d844e8cb31ccc32c867c8cf71ccc32c867a8c671ccc32c86328d171ccc32c868a8d131ccc32c86888ef31de43ad875d0e3a1a5233fc6770cfd1b7e3ae86de8d0b1d7434247358ef21cd2339c71d0ce51df63bc85708ef71de42b946798cf202cc136470784ca01a401087068ccf18dc33380b9022519a60cf86688c7b07140e1863c8e031c04145870c8ec707543b146a78d4e099a371c0cf01a218da329c259032a06da32dc26d0a521b0c32d4739842a083a3b6c75d0b061db439c86530d0a195437986bf0d31191e0d482668cef1ccc33b86470ed21012323c6470dc51de63a2856e8e670ee403a83ba8ebb090c2d146598cb209923adc75b0eba09b238ec2650e3a1ccc13546998baa1a623bbc265013e0074382477180fa1dc23a4c6b9026a1c523b5c76b0e9218ea38bc0b7023a1c5a3bac39b00de0e623b9c191032618e23b8c01d0df91dbe121818703c91db635d858c8cb714ac29a85428d130ddc34446598cb2009c32d476b84da00f408f86bc8ed3105c04384188ecf10fc223476584561d8e0e7870e8ec3035406986368ebf023404786368ebb12dc05984b88e67154439985528eb712dc33c84b88eb31a6c3814757837206ec13c47558af616042c64753831a19ba3a8c19f0c911d3e12b816904d91d360b581710ded1d2e05e820702251cfe0b2873e8e9309b4056811d0e151d1e0a581490c6d1d16117814d04dd1d0e0cd824304691d060b681730ded1cfe0b486e48e7b09ac00f86fe8d2304fc09846ff84d602bc0ad86fe8e6704f410d826c8d731ae410b813b04d91ae610c826a8cf302c40e8826a8caf09b410a86ce8d270994383828f0e051a562fc872108da1aa4331847b0d2a193c393845d0d2613bc32b872d08de19e428886b90d8211fc290852d0d2e1a3c27885010a26148c29787330a721b6c2a287350a9a1cdc33986df0ae619542bd86910b021a642c686bf0d0a1bca39dc03d0e191ae6286851e8caf13ac27d467989d613fa349c6930cf1193e349864e8d5311a423c463f88d211f22fcc44308a91a0e221845a8cf719ec21846dd87ee103a32ec3f7081119f633e865d08ad19f633e86dd088919f633d867d086519ee319867b083d18ce3198683081518ce345863307f117ee2fd85f90c7e00a4354801a8ceb05e407b46d982ee022a344c68907161b6433a83a08d171a2434586570719194e32986b88dbf1b7c35c47398b0e164239bc5850b1d1cd62ba857c8db7153c36d47338a7a151a398c53b0a8d1cbe29385308e5b141428b472b8a0e145a394c5070a311c9e34384f48cc7120433147258906198a391c46308e51c8623084728d03118c23a467f88761142371c6e3085519de37184288d131a2433b836a8d130d9c1be46998b9e1a62348c5cf0ba51c7e38f84128c8f1c7c20846e38e3e1b8c20a468d8d1a0fea38fc71f0c8e1a44344867f0d020f1238fc68d07fd1b8634683fc8d33174434c46558b8a195235cc5b50d711bce2d986f28ca7166432946df8b2e194a342c5950d091b6e2ac86da8ce7155c33946518aaa194436f855e8ca319442b4468789861a1a347c4c10d1d19e625f86788cd712f433c464f8976193a331c4910cc51a5e24786968d2b123434a466589161a52349c4890d25197622086dd885e19f620d867b880e1a0e31983f48d170e7c36c46338cea18cc3458683077a0e7433d46338c660fa233ac3890caf0d9c1bc465b8602196a32cc2ff0cb51a6634c86590cae177232cc6590bc91a6634c86750cae176a33ac6590bc5194e32985a70cea1682329c6530b5d1a1634285a50cea167a342c6530b591b6e36d86df0ac51b6e328856c8ce719cc36f85608ce719442b546878d0e19cc36d84ce8ce719cc26d468789ba1392347c68f0d0e1b6c26646878ce61362347c4dd09c519e633c868f0db6132a347c67309ad19e626e84e08c9f193c33c86db099119e633984d48c9f137426f46638cc6193c33c849c8c9f193c25446978d2e1a3c33c849a8d1f193c25346958d2a1a3c33c84988d1f193c25246938d261a3c33c84968d1f193c251468d8d1a1a3c33f83c10d0d1a3631983ec8db31b6434686850cfa0efa36cc63307d5196e32d86d90dba1974332866b0dc11c762a985510e3a154409d85528e3b085c13646d584d6)) (q (ReplayFast.packedGroup 6 0x1c8c331872704ce028c36d826b0a921b34100851d0c8a18c4323875f012210b438c86a3003e17ec2d886e5086a15dc136852909f21d3c22386bb015e117c376873d08fe1a5c39a85010e521b04135826d015e14a4115874304d2007c2fd859304ca027c09c86d50eb21bfc37d850b0c0a188c28980610a7e1c2c29181430d321cc429786b70a6e1c740ea87688deb1bd437b463184d2028c355809f04c919ae0a3866a8d3b1a7c38b8119008218ea335c6cb08a613a43808549048608ac32e83f30d1a1d6c3a1860f06ca0e1c3448733087219fc23b82010a3a18ac31785930b6219ac133843d034e1bc434e825304a2112c21686f70e4209b4294857708ba10d412d86630d761d9c22385330e4e11fc36f86c30d2e11ec39a86dd09da140c36b87290e5f148c397852f0e6214dc38e87698a8a1da43ae47018c1e08ac36987010c621c04135822b0e8609a4334864502ea040c36780d10d2204dc13246cf8c860992318c631040208ac13386cf045619e40d386a28cf304fc33c826b0d9a0804115826d02661b8c335874f04621b9c087873d0dd2008c30486fa8dc708ac135813301f204fc10086450f0a044c021814b0dc618da304c6090c1a019239ec07302ae053a371c6e30e7918c6135820104561914315862f0cbe074c318801f01a2099c0d386a304da04cc37f463184ce18c413682530cd518c63c2813f017a03e40898043029618da380c22b0e861b4c121865d0cd21c0411a4665831200a40f446dd8dba1992327c6dd0c9d1a5e36e86968e4b1b7439246638dba198a3bcc6dd0ef11c063668701043e082c104826904ca027c100822b0c5618c4338826904ca027c100822b0c8a02f431a8127025204d43a487510d6209b402e87710cd919c633886e104da1dfc3088651016e1d6400e87150e8e184c384470184d2099404f8201045619143808127025204d43a886b104da19b43b2801d0dfa02f40e9805d0e911c063668269040208ac315862f0e02077410a865f04da02f40e986108e0309a413286cd040208ac322862b0c62090c38081d30ce21b84387875504da075c0c486b70eee027c01d8715010201c43b047778eee1d1c309826704d219240ba86ce8e0309a4100862b0c6218d4338870f04da075c38086108c2709b4323873f0c261c423b0c7610f051b3e12d81a70ded1c0605d86b68c6b09a4132809f0402191405e86350c2209b438082670d9e1a9c38687770cda192435580570e3d1c063c282668c2304fc132809f01f218443c282668c23099408987170eb200743b7c0430e8d1c5600e803b0e8d1d66132861b0eb11e163a682bb0f091b3e13682530d9d1d2633e8129024a044c3a886470e991c7e095812d02251bd615d86f48c1f08ac3348243046a1d0c307871f044609a4100822b0d7219f41088129024a099404f81370ea21ac413586470eca02f40e9874d00be044a307c20104da183c3a482648c1f088c121822b0cba19a43a186d30402183c38a876f04da03e4134861104da09a4132804b0e0118463bb8747028e1c243238611027e1d2c37b471584da061c11186cd04d2080411582430e2a099404f8021004a007413581d903ba1ad40f7871b0d7a17fc300869b0e751af605e826904ca027c13686d10e8e03f401d86bd0d3e18640a387090c8e184437b874d0e9603a40a9460f84da061c111822b0da61b34121865d0e8609a433482010c8a183c30b826c8c1f1c54132809f0c1e1c1430a80810c361a4c305803b0c761dec35a80b500e21b4405686370d3e193407280e30df91c7e11586d30d9a090c32e874304d219a41008265013e1c7c132822b0e8609a433486450f0e0074336826504d2027c363817504ce069c3514787840208ac36982230ede18d4132874304d2090c32e809f0d9a19a430b860f0e0a185430d87030d4e1e1c32382670d46016c35047878d8e04bc31087870cad1c7e38f826b004a183c30a861b0e06182c31d80ab04ca09ac01286548cdb191c33686f88f0f094c13346f98d46099a3b7c1870d9a08ac12181ef0dc21c3c0eb826b030e090c3b781ef019603b437c478582e205ac37a475583de075c387477b84d602a432ac6fb0daa03ac32a461784561b4c36682430cba1d0c134866904ca1c0404f87050c2a00ec132809f030e088c100862b0c5e090c04080830c36182c31d861700e21b44056877b03ae07d432f80bd023a19323bdc6450caa02d43b0878301ca1a7c326461784d6188405480cb0daa079a380c265013e1c04381803b003a1d1a337c6a70cde06b4133462d8c5a08b432546198c32185c042464b8486192a39bc6dd089a1c8c22e86630ece1cda328c0f901fe083a351c26f03f21a8a3b3c46f0dda1bc43b3471f842a1c5231cc1ab035a18e22fdc07d0bf51b7624386dd09091d6e3ad871f0ca2103238fc71f0849194620b841905321012340c51d0a3603fc0fe826c8eff04d43bf465d84720adc11a47698ce61e02399c3f30e6610842118769080a1972362c2690d8a1ac2338c1cf0ce21c3a391c7230d021194233845d053e114a364c0ff01f20832343c21503f2084a335c26f0dca0af437a46658cca19aa3adc71f084d1a3e347875b0d0e13da33dc68f09e51cd634784f08dbb028413246e184561b82385c74f0e151d460cd87508e9705c43a547338e661b7239dc73b04c9) (ReplayFast.packedGroup 5 0x1a5c34782650eea0ddc36185290d0214cc1c380610c66062437980e70d0607a430786eb03e6076c0f8872d0c7a139c360846b0e6a1cc423d85010e3a1b7428984ed0a4613f4297850f0a6e14842a2865b0ce61df43c086be8d0b1df42bc47738ee61a12307c26504d604e401280af0c361b523c2c78502251d8e3b182648cd3090c11582010da61d0c32e866904d21b3430787010cd61abc38d80a3008a05bc303822b04021abc0b7804504d2028c36686450c5618bc35c81d903ba078410a82650cbe09b404f80bd0d561d7c047808d003a020c30a87030eb21b4430586928da31b44036811d015a045432680590282189c07a87830cea036406b46078422050c30380610c8e027c132464784d2028c13380450c8a1a8435586470ebe1a8c301826d0c361a7c08a80bd0e1e075c332471b8d96114c11586d30e8609a4121865d0c1e1c04335871b047a1aec2bb86eb0a920fcc346875b06ca0e1c3448733087219fc23b82010a3a164c299869504561b4c3a182690486197430787010cd61c6c1b283870d121ccc1f984770eae1a343ad84390cfe114c110823f0476087437787210cc614cc365823d0d7615dc3758549040214742c981cf03be09b429484e70d861c9c133843d034e112c216845d086a1d9c223847f0dbe1a5c23d87350dba1cac27686c10dae1cc4291871d0a5e14dc2a286730f021d740a385b08eaf1d5c13381a7028e1a8a3abc62f0c56080432f81e309f20874110823d047608fc2a4826704da1b0c294847707e61a343ad8365070e1a2439984390cfe114c37787210cc614cc2bb86eb040214740d3842d086a113422e876708fe1a5c347872d0d821cc438e86bb08ee0d941c386890e66069c216843508a60fcc346875b0872113422e876708fe1a5c100826d0d8614a429986cb0aee1bac28e8593087a111c36f847b0dba19ec28085130a4614bc29b85450ce61e043ae81470b611a5610881e1042a09941bb84e704da14a43ba86c304ce10f40d386f1089610b4390845d086a18cc331846f088e17e4393847f0dbe18fc34b86dd0e6a13b439586d70d82148c398852f0e3a14dc2a286730f021d740a385b08de7011427c86f30d2a1e1615381148ec709a4051809f0d421aac13386470d451abe0e986af03ba1c3a38dc23b047e080411582430e3607543b181dd03ae09b410886af0286088410e82670f0a1d5c051804500c206243b781e9054e039c08a476f831207a405d80290ede05440894757834e09643ab86530496071c330466b8cd6011411586d30cd21d0c13482430cba183c380866b09d211dc1f9868d0eb60d941c386890e6610e433f843d0896))) (q (q (ReplayFast.packedGroup 4 0x1d34134809f0c8206343a982530d46011c12581b50e2601d40408025003a09ac3438739028605d42fe86668d5b09b4356826d04061d3413286410d9a1cfc321807300e21c0c1368021003a18dc3b547038e061c1404186150cde182c31d80470d3e1dac05b86c90286045231bc0fb0c6d190e1328081003a1d1a2fec5fd0c8518e63348243046a06743a1819f0cba099c31c864b0da61b34101876304da1b140228741027e1e1407c861f04d2028c132809f026a1aac3ac801d0c3a1d7a362c7430cd2192c121865d046a067c101819d04d2028c13386390ec609b421e83f30d1a1d6c216843708961d041b284770da61b3436585330c5a164c2a4826506ee1a2c04f87750e661b1435086ab086a16c437286f7088e094422f86ed0aee11fc34b8773070e1bcc31981430c52050433e86830422183c27c868d0eb619dc21b844b0e46198c347826d0d8614a434086eb0d6a078439681a50346139c360840508321cd439886590a021c74236851308f6148c36e852f09da14dc27e85450a1e19cc29087810cb61a143b6460f84d6183c01280af0d6e079c381861b01061d6437d80bd034a068c034806b0c4a03bc04486d902c2057c04b823302a51bce022826d0f0a02f41f9868d0eb619dc21b844b0e46198c3458733086a111c22f86ed08fe) (ReplayFast.packedGroup 3 0x19c34d862108a61b2c34085330b261bac11e85770d76099c21e86f10dbe17e431f462184d613a409c80a904ce10f431086d50df61bc412880e30a1618942bb84f90b121de2354c265013e1b343548265013e0fcc346875b0cfe1b3436585330b26050c09f81410cfa152410884f90eb21a04375823d03c208542bb84e704da14a435d86c30e6d1d6613580250eb2099c38b86a48d531aa41328707003a1d1a383c7170c361c1c3ac46a984da094c133463f8c7e1aa436e864f0cf613bc39586d70e5d1c1e132828f0e0e1a72316c243046a0674334864b033e19743a186d30c5a09a4132809f0d661b3435682670406)) (q (ReplayFast.packedGroup 2 0x1acc21684370cfe114c32582030c82067c3a1847704d21b4c36686cb0d02164c1b2862d032209941bb868b070e027c39987750c6610d4224844d08be1bb422c87230e4a11fc34b868f0e9a051c2d886e50dee09642bf86a90d86094c13346c384da14a436180f90a92186c132801d0e8d186e30d80830d26) (ReplayFast.packedGroup 1 0x267028e1a343a286f48d1b051434687450cb91bd6137825b04de07fc37a826e8d1b051c137465d848619741f9868d0eb608d40ce86690c72))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080084000080800010000000000000a8008000000010200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080084000080800010000000000000a8008000000010200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000080800010000000000000a8008000000010200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 87, 99, 101, 103, 156, 175, 183, 202, 207, 219, 235, 250] 0x4000800080084000080800010000000000000a8008000000010200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)

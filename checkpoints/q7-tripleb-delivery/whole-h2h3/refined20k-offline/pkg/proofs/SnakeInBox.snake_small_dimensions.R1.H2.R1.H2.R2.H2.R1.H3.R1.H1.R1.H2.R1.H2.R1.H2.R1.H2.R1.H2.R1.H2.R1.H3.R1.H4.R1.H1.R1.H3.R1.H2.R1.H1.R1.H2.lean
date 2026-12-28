import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10f18d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1706d929e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1171bd)) (.fork (leaf 0xda1a432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2b44682d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x14227c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161bf)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b7)) (leaf 0x1101b9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x14622c41803) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14e8ec)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4781f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c6586b)) (.fork (leaf 0x110197) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a31461845)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x18c7112ae)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1181f5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x17a2e45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca592)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf61742d84b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x154878)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023045f8a1)) (.fork (leaf 0xda19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bf)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11018f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469853)) (.fork (leaf 0x10a16f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x152874)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xda1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x4e01c)) (.fork (leaf 0x1622bc4782f) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17a2b45282d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x185703604)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1822c457891)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1578fe)) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1686c9590)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0x129822))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17def42a6)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023045f8bd)) (.fork (leaf 0xea1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xf21642a819) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bb)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10aa13) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e72a2)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0x123816))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x102139) (leaf 0x1de39c63867)) (.fork (leaf 0x12e25449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110a1f)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x184f022aa)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b3)) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2581b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea19431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa25449815) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb594)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf61742d81b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13623c45883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x105159) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10f1bd)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1568fc)) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742681d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15787e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150870)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf616c2981b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431845) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c929a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce35c63847)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1538f6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21742d81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19226444809) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1646c1580)) (leaf 0x1822c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2b9)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x10915f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(start h 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1558fa)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x18ff1862e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea19431845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x2023e460881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1696cb29a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1548f8)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x101147) (leaf 0x1da394668ad)) (.fork (leaf 0x10f19b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1528f4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4f01e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13625c49883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15687c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3646a855)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca29a)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bd)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x115195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43d86d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c53867)) (.fork (leaf 0x13625449883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1857032aa)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21842c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2b5)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1518f2)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x12622c41803) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(start h 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14e86c)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2c45688d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x181efc2a8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2844f89b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742d855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1a432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xb614c2581b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1161bd)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d84f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x612191c78b10c90c764d7831c864320dc41a8184863f1e140c2431d935a06120f9c1f317bd0c6e0928188863313ec62484fc86172fac111830a861f27ac64e89e4861b228c5f1430b8bd6175a179c8d1113d0bbe4d9818485db2f9c1758c4b07390bae1d08be685d320c45f542e58ba62faa171c9e302c627a2170cbe11736219216fcb7316b10b763c4818485b72f7c3c387e685b3063c3b5876285af24844f142d393d632444f442d1972e26544f141ed83da2f7a167ca7514ee0612163cb9717d50ade30685ce856b183c5d28be0854327c415042b3946228ac5fb42b188da114c153c3d907b6060a150c9f503110a765ef8ae50fd50a5e3c38a770ec50a565ef87f119021faa13dc993132e061213ccbe1050e30c4141427787a20f340c1427597b211d4139c08701e502565ec8475012a03ca138c3d707aa060a136c3a7075a061a134d08b2135074e0e98ec684cf074c762426583a63b0a130c1d31d8103ae0758ddc84bb03ac6ed425981d6376212bc0eb1bad09460758dd4838b07146e74241838a373211ec1c51b9508de0e28dc8846b07146e341c7838e36c2119c1c71b5d08c60e38dac8453071c6d54219838e36a2109c1df1a9d08460ef8d4c841f077c6a5420d83be3522104c1cf1a5907560ea8d1c840b075468d41d783ae343a0f1c1d71a19072e67f81e3039633c2101c1e319d907d65eb869083d3119422941e78f021fba0f2c7530eaa2fda0f0c90f159e24e20ecced912463b6a0e9cebb00023af20e8c1e917bd0736043807e839329e453d8184805b2f941b7802d06ed071e6d2818f1b4d07166e18dc502ef1e345ef81770f1e2f820dacdb3185636d2075cdd10356374a005c00b1b1635e2005c1e501d6077c6a881dd1a86076469981d51a46071c0e281c9039a07440da800b2132425c659400b801633020dac1b5199d07460e88cd8839b073467341c9839233da0e2c1c51a0d071e0e98d1481d7077c0ee81cf03aa075c6b28d671aaa353c69f8d411a6e34bc68e8d0f03c2072c0e38cef19e233ac66f80eb19b9078667f8cfb03c107966b48d7683c7078c66d818b19b9078e0e38cde83c31cac5ed41df9a8a06846a341dd839e076469841cf83ba077c0e781cb038e34046818cfb19de33c46758cdf01d233720efc1d71a2107760ea8d1e83b307640eb81d31a2507660ea8d2083af34240018d0a83ab345c0c68d1883a707140e78d04838b07240e28cf4839307340e48ce4839b07440e68cd683a307440e99097212a32c20e9c00b197d07460da8ccc839f07140e58cf2838b07240e28ce2839307340e48cd4839b07340e79095212632ba0e7c00b197907360da8cca839707140e38ce0838b07240e28cd2839307240e59093212232b20e5c00b197507260da8cc8838f071466881c70392423c8468ca88393002c65b41c7836a33120e2c1c5038e42448478caa838f002c65c41c5998e06d65ea8cc280172f4465a4009801231b400541b3801231ac00541b1801231a400541af8012319c00541ad8012317400540078012310c0054005800a301c00341ab800a301400341a1800a300c0034003800a3004003400180022ffc001418f80022ff4001418d80022fec001418b80022fe4001418997ae2f4c5f9418797aa2f445f8418597a62f5c5f7418397a22f545f64181977a002a0bfcbbb001505f659f800a82f72cf40054179966a002a0b9c937000d05b649a800682cf24ac00341639252001a0a7c927000d052647e8002828f23e4001414591ea000a0a1c8f300050506476800a827f23a4005413d91ca002a09dc7a1000d04ce3cf800682571e5400341298f26001a093c75f00050496381800682471c0400341218dfa001a08fc6fb000d047637b800682371bcc00341198d8a000a08bc6bf0005045635e800282271aec00141118d6a000a087c6b1000d0436357800682171ab400341098d4e001a083c6a5000d0416351800682071a8400341018d3e001a07fc671000503be337800281db19b400140eb8cd2000a074c6670005039e00386650009039600386630009038e003866100090376003865f0009035e003865d00090356003865b0009034600186590001033e00186570001031e00186550001031600186530001030e001865100010306001864f000102f6004864d001502ee004864b001502e631f8008816f18ec00440b58c6e0022059c621001102c630f8008815f187400440ad8b360022055c49d001102a624d8008814f0ccc00240a586620012051c32f000902861968004813f0cac002409d8652001204dc3250009025e191800481070c84002407d85da000203dc2e9000101e6172800880ef063c0024075831a0012039c18b000901be0c4800480db061c002406b830a0012034c17f0009019e0a3800080cb02f4002406381760012030c0b90009017e05b800480bb02d400240598166001202bc0b10009014e057800480a302ac002404d80fa0002025c0790001011e0378004808b01b4002404380d60012016c069000900ae033800480530194002402780c60012012c0610009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f8a1b3cbeb0bd20d9a1b5c18f06d50c662918318888311045f5433380020bec25282f08013002419946178c622bda0f0c00503c10a5e0c782968a03200c10a8d911b1e1d44280812d17b118562c38009090a18bc32341918356148c0b581f702b606422ebc1bb184e06f22e9cbeb0bae316c2e9411b82362f6a307c89f17c502fe0d080be8bff1fac5ef45fb8bae2faa2e7c5cf17d517662ec8bea8bef21b45f045f590d22f822f9c86b17c117c64338be08bdb1fbc5ef43ff87fe2fa22f2c001120106be0d78b42836306c45d845df800a24e20d9c1b30c7103de07b8bd88bab22845f145d1913a2f8a2e3c1a10e0d16fe4e88be88b7b000417845bb93a62fa22dcc0030d6516d60d68a588b6325f45f245ad831e052a200c40117d1100e2018be8880f101c5f4449f835a127a2d4c18d00fd03c60788bd881e703cc5ec40f581ea2f6207cc0f917b10dbe1b78be4805f062c017436d86da2f9219ac0050669169e0d581908b4b06bc2d341eb83d62f7a038c00300e10b9e0c7876285030a045f0428385062f82003c00705cd0a161428be087370e6c5f345a386ee2f921bac37517c90dc61b88be48b4325d45f2459f83662efa2cec97917c90e8e1d18be687330e645f3459b96be2faa2ccc009178d165e5ab8bea8b2b228c5f1458d96c22faa2c5cb5d17d516065ac8bea8afb17445f545798e8a2f6a2bbc18d0d8d15d63a48bda8acb1cfc5ed455d8e822f6a2adc74317b508c644f8be2841f226c5f141d78462083c6cd8d6917b235e46bf8d6d03ae15566a980cd1aa9083e1078d7887973dfc1e58f808aa32fac5cc883108d5153e70987fd1c291536256818283cf2f7c3fa81e68a872f7c14a81290ff206222a0c045030d14fe595853b95f6324c57944c7898e33f2107c20f1b050ca6194905e8a6b0ca482e4497892e34a224ac4951a7114c65918afa8a5f2f9401e804706e114ae19c8be68a5325dc5f24527849230b41264525a0722cb481d452182ba01dc12545179e5a0ebc79745119cca21ec73345099efe27dc7c04507948e2f6a04ecbe506de02741b8450584ee11a422c4501901208740c48005030d13a6750839f1d3d13967398e751cca399c72c8c411ca113764328be088a3114460f845a86e70dcc5f244db91a2226a26cc711113513565f284cd86ee302c1b941f183e22f7a264c9f313de2fda15bc2b717d503ee5ec80fb181603da170cbe10dd20b82244c589032e155a209c9430cf225d21cfcbe311b22f6a108c48917b60826374873e83bf2f7c3c583de83bb05841f141cf882627dc5f441c7873e2f9a0e2c4a90ac213da0dac18b0ce503ae79683bf1e5d002e0da84c901d607140ea8dc1038e0844104800b039e07740ef8da11b4635a42668d531b1e34940698bd8899b34b46a084cd1aaa364469b871d17b513366a78d3d1a9a358c6b98d791b0d08261048d5d1ad235c2108cd69042235cc6c4800b1b4513266ef8de8836b37f46fd84c9036a37b2264c1d51b7a090412e82339bbe379a0eac2330992083c6c481d5042235d2264cd9f041e360c6bc420f83aa35a46b841d7839635620eac1cb0412357a0e5c20f099213340ea81d7098e072a266c4971a55132624a8d3a898f2f9c2638bdb19f61a3467c44c797be33ec02d8cf8897b3ab40038eae896f3b9c0028ee8896b2f9c77a834f1ded12765ed8fb9149a3eea24dd02f07c240c2194c32920b617b482c432986522faa24cd07b036641f2109d08300124212108c2091ac6084c24a81dd1a7d08261088499092e082224cc4951a79125e6928bd90126349a13fc27f17c1125669a835f1a6d124e0d0818689231e043f6448f9476123651c8bf68917000419f82fb05e1121e806852f201d120e0bb835f10c609fa240c2db030911e64e68be882532f7c1ef81290fd511ae5f58b5719322d7a143c28717c1119e2ea8bea88bf234439f444f97d62e5c5368b56889729945338184888f087c1108182887b2f941bb802d09fe13dc052843c88832dbc52e8b60887b01bc0c34431812e061a217c28b02b2093220fc563095613da20bc5210a46061a207c4bf097a060a202cbe7074629345ed43fd930a263c0c443fb97d2244c517899d16de0fd21fccbe913a6323c4ea43f784da0dc21fac9cf17d10fce146818687e3024407943ef858a22721f6d00d15a6403a1f4ca09141a06221f3c80517ed0f96584893d15e90f8e1238c1504950f862ba8b1317c90c660ad831887bf1f9c5ef43d7902e204c5fb406980d2061a177c9b505dd00c60188bd887ab24ec0c24329a0b2416c1948b7517d10f463f78c710fd90f2e50189fd03110f2649e8a7915e907be61781ee874b0c745ab43a194e229bc0c2439d873a2f9a1cbce191c5d0e5673282911ccd0e4e5cb89ad071f24841c6c9ed18ea279a1c4c8a517c50df6254830a86f714d45fa436b8eda1d8a08fc7871579046e08d811f0e890da682181af20890d9e25485d886cb40348078add15be06221b0ca4705a50d7e3758bda86bb3d447b3435b9f8e06b47e44351a0ca0d421acc86f17c10d5e25485d0864f0c9c8374351864e41b2196c32d17d10cbe251832e86931d14638874686672e4c46b8bc6866320943b1432f97d618341854323973e0c8a196c40318921012195d00d0a4a403a194d0590bfe416a193d069036241aa192c83b1072)) (q (ReplayFast.packedGroup 6 0x1e2c390474994862fda3a3ce3b1c851d160af82448e8717ac2ed473b94f21cea3a0ce651106399a391c7230b690fa67bf83e91f011cfe0af84fc825717cc09584dc8e7b2c4457a473b920a179239cc34d068e060a39bce1310063852399cec906123b2a398c2fd030511ee7d4847b1f551bde76483071d95147e28f86f68e5b1d9417347278f162cac0ef8721820a17b238cc8730e3117de5f088750bed1c7e01c81868e3736446c7812d0262061a2d2c2e70309082e10585a48e3321e45fb47179eee3e32040c0810b511c1e02a86ac862f0c5c2de4109821204042ae4705854227a2381c46908a51c0659581de8dff401480c46fd8dd22f6a37dc1cf030d1be632e849d064e1884119835104b91bde28e8bf4821b041c086855c8deb21dc0c446f396222cac57b445788ae314422945299c86396218dc529191a1672171cbdb0dd227a4171831b0af11bc633c81848aeb19dc0da455b8aea31d42ad46ef8bde15f2376c56309111bae37285768dbb15ec2ab46db8d0e17fc085855a8db32f843c586e9173e137235bc6b717c11b5e45683888dab032406581828da72f942b4803f06dd0a0e1408c2f05051b460da81848bef1e0c2fb46cd96062bf20e0c1bb18520702364c6c306491b1e2b4815f0d8e066c0dc46c78ad2057c17d81b90d8b06640c146c38cf206d2253c4a7094a060a360c03307e11afe0a981710b591af65ec80c90d491aee0a981930b59048e1b88c4706e9047608e81230af11ae645688a68d6f1b7443b86b586b2320c2f9461f959e2b440c445d78db2187a0f7c1fb007a175a0f6cbdf03de07b20cfc3410196067a2a6c4ab0a990fc65ec82bd07e11ace16682d517e91ac646388ab0c1d1abe17c85bc8d5b00cc0658195005d1aae5f585ef0456119a13ac8b117b2032413a46a9919a2f82353c22f045a060a352cbd9057a021407946a385fa16f2350c39f041d1a7e46388a90ba90b2e16585d48d3b05bc2d6469b897612e40c146998ae6057c34bc1b7186606e234ac1f703f6061a349c09107fd1a465f283050ae60dba347c5e90bb5067e01a819f005d1a2e384857688f711ec51e8be886a70d4c1aa818288ef1a2c519847717d11a2e51b8be48d0b28cc5178be517b215a401f8370860f0c1c48a8be48d032fa451783f48cff2f8c45685948cfb023407b46739fd2400a338cfe91ff909867ed8faf04c119be7c28f988cdb3d6c7ba466b9eb63dba334cf331e91199e7848f1c847b3c24791420d841a08f2332ce6b1cfd198e7358e848cc3126472a465f9c7e3952309ce3f1cb509461288e2e8433086470544c79be2382a25ec2191c0912de6f88e04896b126c2638e6c8937126425e8e568933126425b8e408933094425a8e3084a308d424d8e1a846b08641288e06839b063400982710399086611a82191be5125e5f188d10e1a226a198ca61031e1e1c3b78330883b2ed434c4369976622ea101c6130839072e0e58d7f040612646cb4235839608d424b8d8086530da419444e989d20ca2311c3690c45197627486228cb7402c80f4659a012407a32bd00b20391956804901c8ca73f8c7fb46519fc63fd2327cfa504cd19367be8f928c973dec7c946499efa3e42323cf7b1f2119167a88f688c873ca479f46419e563d0231fc1d91e29074e74581d28c7b3a340e9463b9cc639da31cce611ced18de7318e788c6b38dc72546339c723932005c00b1c4d18ae0058e24839718ac0e58d5a8c57355c6b74213a0e6084a12ed071042509068399076846741c483b41d583aa383a102c1d51c19002e0ea800b1c21075e1028df483ab18ac119825d0482075c0ea8dbe8c5708146fc4625840a37da109d07504250c9e83383268653415c1944623a0aa0ca229ad0530a691886828853486d340b41b444e9a0560da224ad0290929127681384948863408c21842679f6e099a132cfb504c90d6e7d9835b093a3f021adc35b1f9d076676b81d884b33b5412c42579da6095a11ececf0479074e74e81d2846f3a6c11b42299d3208a2106ce950419131e72984bd9c7a12de71684b59c2e126e7018251843237ba11acd950405086624c849b04a208d46db8d930431126e6ef8de0893335f424bcd571ad5078e67581e284d333a40f1421384d2084c24c90808427084c844426984d2125c24c907e892f084c843436986d2410424d903686d30da48254495892a40fc24d9034892b0da48244431886240f424d903288630da4823426784ce12747e2426786b63f4a132c265093a3f0a132c35b1fa10986130849d1f7d09861ad8fcc83b3098413281d91dc9099625b8ef284c312d4780425984b209840ec8ee284c312dc7784259896a3bfa12bc25704b207647704259896e3bba12bc4b51df908f611e825703b23b7a12bc4b71dd908f625a8efa83a7074c11e84e91d5508f625e8eb8846f099c11b84e91d5108de25e8eb68453099411484e91d4d08a625e8eb4841b098410684e91d49083625e8eb2840b081412c81d71b7608f2102cddf1bc9080e1018257046e08a46dc42039bbe378a0f1c20d092a125c10281e30406131a1bbcfab08de3ea2178ca4d17b500b60008be506ee00b421882f087cf27cc4f783e70541052e0c7819d02de052a30fc18d0d921b1a248cbdf0fea124203fc18d010a01fa30ecbe311a2136230dc18f094e05540a5461989b2) (q (ReplayFast.packedGroup 6 0xe5c0ff8dfe80b710642848be880a7016c3468bde80a30144029824881f72f6404580fa919f1f4c20247fb9f120d6e3fd8f9d06b52326462820e85070a0c5f0406180be0194124405980b2018412448c5905e20b40c244199efe10647c048c38042007c38d8bd89177016445d48c1919a2f6a45fcb7d0b3d0b065f182c10462322c2e8466f9e5a19bc79743b99e5e3cb41dc8be6877b0ee41de8bf48cdf0ef45f342618cde098245ecbe3119616521eac94107a922ee0308246916f29c457948b5965629c457d40f981f22f621a7c34f17cd22c6122805d0495229e5f08e4f0a22229672c8e6e914717f4048824e914300e40fd81c287e70a2c1f940f197b200fc15e80f08d832f642348bd901961b0244fcbeb0c1a088c2e9489d97c21e7409582e286470c8c5f0489b934a26a40c24895806a0dba272ce7509ca393c72c434986922f6a220cb9708810be617c837891270b14179c2f317c50dee806900f090e0dea3f4ce650fd2399a408c2cf102122465f2856107ed086e10b821b17e9133629b818715ba1332297c09d0a5e061a447c04f030d222e7c690191f424014132888986123fc2443c8af1632167a1fdc09107f5220e622840291031c54389818490fb2fa418188688d030244049868090c32f8c38a886090df2ab4168486d8ffa0a52435cb9b16c521a65f48407182e1002430c86117c5219e46684dc90cb2b1c6408ac090c7158c27b409381262f6242ec56910b9218645685d090bf20a45b98b6290bb00fc0dc43f797ca0cec1fb485b82ae0912266c0030311028e04f80a3099921665f283050879213649085e49097054c420c2bd048920fe4a48947064920f61628244906f11d41ff482b86be0d82407c80f17c5206e48f89e6902b2974408cb9716c5203652e880c901f232c33f480d972e0c745b1477b88d20f4c22b47619732165a36ec0f300b203d22acc5590db91cce7098e15042a08740c3406b837201ac0dd406d848a01b412446f997ca0bfc2d146f7814e061a1abcbeb0bd20d5a02dc05b17cd1aae0308059048508ee5f586ab097e08ec20746ab97d617bc2fd85d9044e09c211dc2710d5508e611d823909ed176e0e58d788a4b17ac2ed427784ee1c0a25ec5ef07fd0bce38882f284a314943bd41e38ec237fc5ec81e31ad212f45ef83970f5209420ebc7611c022f7c6f681ff03ae382470e464f8a4a1be2274c52509d10dde1bb864e84c31ccc1bb826088631494218435b86ee0d6a312c7610c49083623d820c84af11ec12b44b58ec21bdc25a8e8484b311ec12c463f88f618fa102c7610409202e3b081d684331bdc3b0821883ab1d840ea46618ec21bdc330449b8ec21bdc24d48078dee1d8425e48058ec21bdc12842358ec21bdc11a41cb8ec21bdc0e544998ec21bdc24c8e5a8c6b002c31a4633801618ca32ec5250cb90ca629283288c47149431144958a4a125224ec5250939194e39986528ca31ccc328426586ee0992133c3771f4e099a3fdc7331fbd0c263998fe0860f0c1c1848be88fef2f8c24b88d1030a1c24107402b837200ac0df44db89b62f8a3facbd908da00a23f8c187082e0c0427c47ef97d206143f1890507e91fb61ca8e728fd72c045838bf68fd3223444481888fcf1f4c24f8bf481f303e460480f68fcb16fc64685ba8fc726844d181848fc3027c0c34699807e0af434c47df97b211b401a80f28fb72f9401a812286870cfc1a181828fb31b844f347d797d211a419645558aaa2f623eacbe310622f8c466889a8fa70ea41d58bf4862709b418983a28fa3024404983f48f9f2f6407a8c1501f119d6341867503690936045828d04991f2e0af87ca87e32f6401f847507e11dce2fe87728f9700fc2b981c28f932f8c11885950e1a0c923e3cf1917ce3cec79e87c58a2e3c847818f0c8f871ccc1bb8fe51e322f9c7878f211e7a3d3c7b18f771f1a3e841328fe11fe21efc7f68fdf06b63e747c48f731ebe3d343e0cf371e72145c78186668f7f149480387790cb6188c24e870b864e18841a8870a8f7b17c464284dc84d3233441782688f7720b45f147b588b6115c1a386d48f632c2457e462b81222f62005c7610c56002c6ff81fe8017081400547339faa29cc7eb46f783c62f6223dc6f70e662fa21bbcbd906ee11ec5f2470ba0f2084a371c70b0dc615da3d5c5830aad1ea62a78dec809300cc2b1803182be06e2017c049006200ba3d3cf191e411c3e0c2870f0d1206d20b3c16715891e96385870f03091c063808bde8f47298c5b147a197362e942ec479f806600ba2aec105021615723cec579020615923cdcbe513062c0c2d845858b0a155a3a9cb090ea51e665888afe82fb2c8c0be8ac68f2f0bf43cac3150b791d3e01b802e82cf059c55e474d8e9e1d345fb479380ea061a3c8cb970ec51e3e37488708f1b0ed40c345db8c1a176a040c09901011dfe37489e28ef7401c32d86f90ef3406480d832b1ff240023b9c0910e891dc6732887f1ccd09a637184dc839735a40e541e384d201040f1476d9e6e1dae7868f208ed3384c4088e14805303dc01480f283ff384c0ff8e148ec70a841c682d3123e1d8a3b2c2a107191d8e36f81888ec336d40b08db282772f7c3c08ac5027617b23afc9f50dbe27a23aecfed20011d5644181888ea70f8439f474b81160a9429347278e4e2f7a390cbdf03be) (ReplayFast.packedGroup 6 0x202648983f49007200c4048188947b39944ec8e66946f054c2d64a338206042c2ff46ef97d60f3c37747c382be1f0a4eec99512421cea4ebcad515b62fda4e1c6e9173e023a49acff9200224d2310c62106a117762ee85e317e91f0e3008b6f09ed09464ee82508833275c4e184188f7f27743df43d393ba0f4c3e141e39386275c0f1464f93ba193a334c3d30cd112d64e189d7096919161e9864486bb0f4c1ae421993860862330c9c313ae198224dc9c313ae126a403c9c3100d20164e189d7100908d64e182348397270c0e5439793ae0e5a24cc9d71386126231ac9d70c69002e4eb800b1c6e3932193c9dd064d0d464ee835094570f4c7a64a2793ae38d2510c9d71c65287e1e98f4e943b18042f585808bb32fac2ec8c3f0af90fe63c08ad107f11bd643a86f4943705542d64a1782be17ac27b4a1582ca16b2509cbe508da1b4a385c9dd0c461c2a507c3951c9d283611186a9041d25ee5ef8687101225ea505ce711c76197a504cb0b15e92816536853e8aeb1a0c2ba46638cc608a24fdc03f13f5280e536855093ff31341b649fb82aa06e62b981b893d72c245318af493cf029c03b81868d73233440e86b893c309b4091414d829a16b24efcbe50ae60db24b9c15f12e527768308ba120c50f4e7a183d31e8626647a243d397d20f4c7a2463393ae38d431944e59cbe13924edcbeb14da166a43dcb1115f50a7e43d829f17c1276615782ab030d1a760aa869c93af38a41128e2a8fdb2f847288e5d0fd920ce5f585e9079e15f2112cbe3106608945f049a9807a0dc22e7cbeb1352173a27dc4ff185a13ea4eac3f30a4d010e021818693a723443e449d1807a0fda4e7c8892009273623a88948d8b066c36248918cca0832432cbe5030e00ec448416d860a17a427f414f829e05b4432429b9cca0a6c73349cb8bd6092a4e4c15f138d05ce25485eb0e7d058e0b1817310c9271e15e824c8eb7247c432817307191d666c88d8f0eb61d645fb45e5830a226c2f2414b82ae052a2edc5db1387354c0668d549383391472c896a937b238479243578bd212a41ab8c3f0bb11cfe2b1873e9377046408a89e6936b24f44a181849367057c49749a998c2119a4cdc825104e06124c7c26d054a1f4a4c6c093012216fa4c5cb2b14b62be21fccac319222b12090c12107f1261623f846308a926060cd8199054d1b665f088db0db1009601c8025036d25fe1148e6f1d0525f64be859688f74054218405f87fe017c203422988f608a2106c47b041908de23d82368c7b11ec31e41d388f6074a4becc890b190ebe1d7837092f723442ff42519ff2096480282510cb63fb43278fe507da40624bcc1750a350b7e5f5899d05bd25de5f589a70b2d25d60ae852309f91d1e73984e50a221d1a4b9c5fd048925be1f08a7d14e613da1accbe1119623140c2878506b1206670988191c2925ae1ca8e6e8bcf179c0d94969957a327c55f4963903a203a4afc8db0f1621c249ad015202e0fb47f286708f1b40348078adf126903ae7968f2f01d61e324aecb6f1029256e45588b317ed25664a981dc88ef11dc51786d281f700140c4405980b203ea4abc2a1122a1b84169495580de13fa481c6891205254e147828917e9252e00b8011054d0ff679683fd1e5d25163c482e69283164c29e8afa92772fac4d88596927318042f4859a88f73a441628e8e83ab11ec0ea89371c1107560ea8e20926f384c70a8e01187237fa49ad00d099a403a2c9c59317cd24ce3188931879e1c0a3abc7510eae06221dac3b517cd24be04882bd048a24b661d824292571ba444e49298dd21e721becbe31196083a139cbd903061b5413941fd86fa2faa0fcc7090e1a061205fc1fd03f22fd2047c9e3192a2792030c18707e6023c028c05900c2014405f4927a03224967bb90051f1a23a444445bb9bda131c70e8e1f03fe37fc25b446f8b761f942378be492130ce4484491d935a0b5a48dca4705e21152029c05317b524664918398922f1e2c5958abc922b0a840c4891f13d92426232845a92072f7c46d81de920339941558e668c77233410746378c7618dc7328e671cba39446208e4e91ff28bc4ce8a288ca7252457a46518e121c340e445b1819a17422aacd790aaa072a184c5b112fe19e434c8bd884cf099c184425784ce1942114c22904ad08161028e2088f7075471143098612194a12cc3091fe5076612c847b03b23c5a47ec2591e25238612c8f1084cb3e8c13245939656164c5ef42c5858a2f623ccc01511c11e5e5958a6d0f310f361a383cd0f2d208e4ca88228d272fa42fe86928f970af43e548fb894a1e5a39dc93d0e751b5e36b8be28d3f1a7c5f1468b904e1b2c34546bf83261afa358c6b117c5104e2098be4839b00340e640a381462f92266c53909991f963f28be884d309a45f0431b86362f92091c12317c9131e31284c68cfb19f45ec47bd8f7a2f8247cc949128e061247bcb970b1923d64898b090b4123ce5b9858a91e32e6c2c548ef90521602476cbeb081e15f2475c91317c923a67d0826491cf09ec0c2814713d923965ef8b2b0251238e4cb86e505a5238634d879491bf26545f548d98ede0b9a46aca6d17d5059e0b3818890d72e042cf482396e6208c43548d3895e12c40c140cd819a2f621bbc3770ca123265f188cb12922322346c3b90cde2fd220cc235100a)))) (q (q (ReplayFast.packedGroup 6 0x2e42c98b2d128604d40af85eb160d08365ae820c8173164c5f18b2d01720a243848bda85130e8429d422987422db20f1c8cb0e0104d65f58a6d0a75034e555876481732f9c05c857f0b22304c5d58a6d17d6296c5388a73165a2f642c981e306e6034c5d58a6d14e6296c5f58be3165a08a42c98a71026a0f8450b40d3857a2cdc50b815f0bd6088c1f085d30496091409a82b512a6024c042846308fe1ce45ed86ad16ee1bac5c5818308b216f418b80d3070226ec4fb849e84531a2c5ed41e3975629b45f58a5b14e229cc5f18b2d0b26285c1f0813517b62f845378a71105e18ea09ac9b515ed02e66f6880b03aa18cc5138bb31c76391c31b8bab14e6296c5368beb0bd613fc5568f03142e02b40af8b3717b20af45ef904f1fca29c478c8be717c62cb428485932042208449f89b51f2a2ed41ca82231366272c4e485d30a423d54147828901d602e41318bf51ed6394409a8e5d1ce618f431f864306ba191c1bb8ded101607545138e471cba39cc7ca8f191cf63a1c6bc8555046e16ec0f188e11442270432f8f251d061994114820d07a52ed65f0882f0dce232c1914bb3975629b45f58a5b14e229cc5968593176626d457b83e1142d2ece5f1868b17b52ec62f7892e975f1e244334bad84560214122469d9b22363c34e871a9757164c29d8b2c97530f3c2348456918323042ea49d793ae403a433cbe10dd2219a5d3cb9f0f121e3a5d2cbeb04462e2c5be4ba38bd615f25cacf8d1ed63dda128cf5f04a10c4618885bc972323343ce4251a09e09425c7c1950326060a5c6cf251e752a96552900c95ab2b5480747298e52235c39284c905a52e2e1ed82a711a60dca596cb2d17b12e26465881d041d2e1e73786628ae315c44e042519ef209421e0c3c107e509467c688e904ce09441ad8f89170b3dac7b945df8542187c2ef818897030c944ae41e9879e07a225ac4b504512df62f58b7991a615f25bbca47152d2cb65f2852b0ae62cb25bac4c911c5206e5cf86f50542206a3a2c5eb0e891bfe32a86fe96db26d4482818491bb23742cc4b6991a617625b3c8d3142d2d7e1cb861295fb3dcc7c68afc94d7038c5354b5d8cc20e543324909879e24225adc68907bd245e5b5858c86a312741a84911973e248453789168bbf247c48885de8f7b2f845cf86e911b61e2c3de41bd837e30240de41d783ae288255fc5bb144128ae2ca8c790ba1178e79c8a2a8ae32afc737453588da0de2280c3970a0238521a8c32908620c9c29a824106a2084a27fc4ff185213e2164c4af0da906ce2b885e308e20b240d94b598962234c39c86ac96af207431d4b51807e15cc236834306f118ee0fc863a96970e8429d40ed830a03b41ef4b478d6e17dc0c44b41835603aa55fc5111ca114066f685008a732d041064493a01a403c1b285390a6e124a4c5cb0913151a76002875686e7064c34e4037806e0dca4b5c96b17c11efe80287bf0cb63fb47f283ed157d136646684d8968b09648024b4391a620ca5a0caf90cc92a7e40f8a9e967f234c2454b3d9e0a2f945f38f190a2e29f2266cadf09992c5e6f68bdf1c0207fc58b41359b2204d46c74b3b91822ce6066820e966f057c2b885f909ed2cd645383951cdd2cce066820e837300fc0dc44fb87c213ea155c2ab0b4d14061cb84190a02384a597ce87046d2b4e8068ad3201d272e0af89ca965b2f9401f8a66964b112c57d4b219c3a288258fcaf719422bca37cc3a70df11b2e36586e296373cdc5154b1997d62e64190846a87830f044a94b17896e0e5a58ac2270456060a410c96f0a7d1b8e41086e2866b0e9c19a4aa5954a403a57ec8e91f122bf2553c64d1f1a0ddc4748aa68c9f3cec3238a1f06ee3d8c32a8f770c9d091e1238c2704912c4e1cb8e44960f14ec4b7c96f15ed2bf61ad825095f30e5c32f4af187c22bda501ca0317d52bbe2188aed8a6a0d42574cf0f1e412b9e32f889095cb0d6c7868f891e422b8e7b98ad99e6e28ac7af47c18f8228aa404cb6f1011200e7098e150e66068440148a79c8a229a327c88b0c9d282e1148e451d06229e72788a71cb2282a56bcf730ff52b3e7418228959b061c1368334958f0e5c7228e5895870fcc1274abfa03212743854ab996ca16323d8ca5b0f610afe15f85e68edb1db45154ab191a61d0a557c5eb02be15cc46984f682cf04ec0b34aad8ae6285a553c65511121bfe37f864e954b14dc29c8186953f1e2446c4a7f92262c2453f47678ece1df4173469d845a1a7254cd00d0a72403a54bca2f127e28a254acb8116f62fda548c1f915192a3e0c2868b8dca1a2a546c8d109b6321c1184a8b8ec61d7c06e85429513145c7814a8788e206ca42fca6d172e217a542c605150717842fd4a7f8eea2a4a53ec6670cd12416482884c94eb1a1c3b14a6b81aa0a8436f836094d327d43f24a6797ca11b41b74a5992222a4a477cbeb16e623ba1abcbeb079e0d5a14fce65053e399a16cc78705b1295e5f188290ba129565c5858c94a7055c2d64a51906a293e3c282e6949b0bc452384508a87079c5ef81890d0e150a525c91f07191f664fa87d8912b11b444a47a99bfe1ea45ef476d9e322f9c5f28f050a2e1db23d4c8070f5129160318186947f089c51b495d932a25723d4c3970f5210623e0cf1917ce3c3c79087c08b33292c2cc416585120a1a0a6c1650299) (q (ReplayFast.packedGroup 6 0x23c203fc3f3025e254a02ac26f04c60f8a025cbd9091a2eec0878beb132a16245cb88f30602311c17d804b14e612b426584c3099e11ac112819f07c60a341f9826d04160a3a025cbdb091a043c5dd82fb188e0c045f58995172e23cc2368055088e052c36a8183031a02140258711148e1ac43ea83ef10720f541668527058a08c41cf88d700fe0b540ba8beb0faa26545cb88f3010a149c3fa82c5178208c40cf839f0c0209e42c6835f10dd01fe5368a4708822fac5cb89950b1216343008b6b102e0b4403f8287088a10dc0bb855702f2076c48c404b821e2fac4ca8b970a1e043c5dd848d0882311c5f58995172e23cc17d8055088e180440b830102961b540c18085009605941f78b4916ca2dac41c86b1031a11b41838247051a0fcc5e288650076248c079838d046227bc4dc8b1111ae2fdc5b6894302fa0c22287ca6d0b190a3e2c4822507c60fcc027850f010a09141618225033e0a34136828f073a11fc24286108a1f01540c142cd85160b32286c769103224520bcc38d15822af40bc84c885a30d7c04c82d104da061c0278b5a82cb2fac4ca8b9711e602140c683010e1a0b3c2c68601048e11b41f9803b0d79012e0878beb132a2e5c3038bbb05aa05d40878beb091a015417d84470296060c36a846d0602162430081651776043c5f58b97091a0bec02a844705aa0c040a58183031a1b5423685890e1a0b3c2a8846b064a012c220850d0e7d012e28782f108aa1164314804b1475143e2368b97123a0d7c14183f300761af20b2c7d50a1e0bc422a84590c52012c0b285151475143e5dd848d021e2fac4ca8b9711e6110418082fb00aa111c0a58183010a1f54623881705aa05d45e087f5178a143c39f460794da163228ac6070a2a233a3facb9705061fd41af891c8feb149c3fa828497831f540ba8085172e16243038515178a149c5e082c5123a08c41af839f050d2f06042852717820ae416180990fa62f0c0c34bc58b120a341f9826d009e071a5e1c04f038d2f0629382870feb0b141cf87c887df0fbc29387f507e528ee141828f07e6258c47fc04f07390b36146886482cb0b340b24615947618521eac711148e0f5447f48f397d620a44794ae386b62b8c7c4441397ca2fac4ca8b6d082626d43868aff0d622c8c594848e977f24b441e4bbd8daa11624e2c9c513d111065f589950881104e5f28beb132a2c44209844f13ba0c9230acb6b0b3d12365ed8be51622043c5f58615172e0c1c5f5883910762f944da899514da08a42c68aff10121c342098b6516462ca4358848c8c2b043c5f58995089d18465fa89530572092216ac61105aa18525ddc10f17d62f844188995089d2ee6178889c976f0cac80a445d8daa11b422e4bb390522572547c27b151d1f760bb87dd03a10ab6456859485530ab415481868d7f089c35f4baf83fe2c822fac5f10bea322c5f04bab845601fa5ccc8f914511e9e1bf8f2d0f4d047608e818880a3022c0284b5d825e01c2079c2c501e52d6e49181c695ab2f84306817504fd25e6306897894a722b44cd85d0914b390c4528ace891315a42444209919a08224cfc2cf1099205e0ae83e300ee13f20cec19d044e05c4529419f8516067a1ebc77d0e59081e56a900c833f05741f1405580aa067a100c201040e061a087c4a90c620d2c2b184888217205c1eb810b021e13244cf4b57905222b45a04b438b16329c2c04b418ba231e42ca4b379cde08da59ac94316952cb62ea88490d692c1e5398af2953f2f845cf8bae85470a8c2d34a918b220612542cbe1173e250c4da88c515092a36178808e950f22c40c34a85975e2f6a35ac6b517c12a0e5f588311732276a4b7cf3b0c89240e4b78af291d7240c5ef45a191d616823a5c2bd10b90cf607581a107f900de5f2833d006d1a36075874b0d191e561a3879480630af401845f9915e1652280c5f9150d09065ed8d790a01084e120821294d31c445bb4a279706289a29ac569007e14d2513c6cf14d109967c4826494432f7c4688b5a869323f47924125824a0d223ffcb4107f9077e5ef88cb0d12077a390cbdf0f161c842f687ff0311242e485884c84bb2f941a08a12846708cc12e48019b221d5c6c747ff8ffe20045fb4a1f8686114a506c1cb096d279e79d8940939b3dac33542b7854e0ada4e0c03f08da03ca301c603150526ee781898e8c2738ec7218613166926867bc8f8c933f123c2da47a78f4e2c6a4c7c23d0bc63c6433345e1894617ac44f43d39ed60f4a2eec2bb0bb90f1630185e10ba50f064a983c50781258e4c782a30fa51e8e5cd87a28f2b0f643ca4767819a0894506463d94e220943b341d98c7a07620e9c1d303b118fe31e863e864f074c31f4241864e0902119c3270465191650f8644929b287c7b24941943e3d8a102c205144d07560ea8a26846f3a2411b49179c3e2882464cb4317d518ee31d8be291732d5c5f148a795222f8a387c8f90e1d20865c48be29013245c5f5479990122fa226cc4d917c51d965468be28e772a145f54701939a2f92365ca4717b51ab64a388c88ccb00443cc45858942065c2b185848c670b1445c45bd869e25322ddc99f0d950dce25883728367189c0d9459194c22a7a2b8c3e1128112964b18be2879b12941e6455593421cea15ac82d14c21e241b541f580a607d2144c571114d04d603289e68173) (ReplayFast.packedGroup 6 0x2272140c35f0dd20a02189c313030d2a1619c8be68b9708942e54a818082048a53fcb9711ee32242cb49cd939a3e2a2e5c5cb0b2d1d5e11288290ee504de00f801b03562f6c3ab81368f27061c20b879281c3036407083fe94ef2e845cf81fd17c129a60e4873c8ee70af43b941bd82b607dc0de497597d60c74227414b92ea311c0a54a5f97462faa237c46f060e0dba4b9cbe901aa038c15089950b7d23c607280e310022f6a3a0c3950e822f8224dc8af09351b460c286890da1204e0618972840b081470981d5101637b461b8e148e5324f454241bb83762f8a09fc13f0e511f863f08bd88217204c0854099802a0262138c8cd04e1169606185a48a4b088c292480591e22f62144c80505111236061848c8ce720143394247848e2faa529cb7d17d5267e067899e949f26445bb47a3934e1e8a460c0cd1181292e5c18a7e888b20e422241ed83da2f7a044c22b011107c60f88bde9083297c4204817915a205a524cb5717c50a3e1478be2841308245ed419d89760672244c33b091127064e08bd88a6b0d0429a46038c062faa2fcc5f917c5289e5138be892332e245f143c5878a2faa482c9931209217e4ca885e8b032fac2cd8c9d0b01233e48c8be28e0f2d845f54337869e233a199c33706650aa658e82a8869b0d34383479596822f8a2f0c5e117d512e625c87948d17265c345405b80b63dfa437c86f0e8d23de47b8bea874b03140688beb172e0e9251dc01d00321cca518c023003e1cca509c03f0d2d283e1cf88cd04fd00265248b2900111b3659186cc84e71a540de41bf858a00a20aacbd902aa056c38f8272805713f401581be804f0e8c01383988d731ae45f54a0194a62f8a3bfcb9f0efd27e60d583ca93af164c57d49bf937e2fa24e9c26d05d72f9c1758c13074527465cb89ec937f17bc1118be901220ffc201806d013e01424dcc9d317c525ce3c385a515022b12496c4a90dd91b0e0c289b503f21b0a3c9c30309fd1bee0af85fd125a25ca02dcf8100b61bea22fcbdb0d121c3422f402b80561e4a4b1cbe9060a1a4a270c1610485137e270815b09be21a402f86f68fc32fa4234808712aa03e420180630fc125565f48469010e0ffa49dc99114d124d61118953049524661188c87041d242e15e815f006230cc0db47d98fb22bda1dbc3b7120f30cc0f5442f844a20c4414842f17c123ce584803f17c920de5f483050c5620da478c6d50fbe060a467c92307310cce18a83328e332f8438c881d0d6922fe7bc864d06ee195432e82130c42127480c9005111223a4441cb851f1d21be590854f157d047e5388b2b023d21364fc8a0117ed2106483884c852f20e414b467385122b3a218caed06a219cc5db8430838b0bec0e2481f858a03da40bc2c50c5609121e3ca4705ad0f0e0c182fd09ed01a6023806887830a2c14683c107860f1c0c3440197ca15a400c801b13a10ec61d8895280bb0174200468584da1a123fac26106a107c60fb816903e11f8e04380f8887b017c21e40078576001a1bec37d17bd16963c385a48fbb0af41f9805102b20f8a1a8cff91fde400449a901b06a108a61148bea8fb3329457a4761903e293a200cbe900ca220c20047478c4a2f7c7008e09175d126672187ed1cbe1d1a200c06500ba10021cbc305081106ee5a082c517b200fc0dd42898bb618947048b211c8a126414483968e171274385472397d617ac251857c8baf175c0c4409997c2111c1f980988e0b275c8064607810a181a250c4a1082e1cfa2d4cbe70736314c175447388e62f62138c81d041d02260068271011216a2364cbeb10621d8235cc8310b2d01ae0e0806b008519e65f589a7089d18a65f58b9712ed012615e804883db07ec02781ec8b1b0f3c49d44b59c762f84728839515cd126e51888be872f176c3128e09164212dc1cb86131c76126c25a8a0f0cc51546480869c88271b142b48556863704ac382404b8696012a114c60d05c9052e0ae852309f1012e5ed8bd90096284c2098beb172e104c5f5814b14e611ac2a88589132a16345b58b65132a20ec41c8b1113ba26d43588aff0d922c8c5948053091e2fdc2648a43071a0b4c1148b5a8297052c0258a128297104c5f58b970296104c5f58995009629b42c687c284532624391414b88262fac5cb86290aa2104c5f586b1132a20ec41c83e1055215842c48a6d045226d40a5858d0cf22bfc0da831b137e2d945918b2900a60e345fb898916b518a62098beb14da11aa30ac16104d5157e0cf80508a03157c31482c30a0115462a88bda8c0f057c420455188262f64384870d17d6043c192841317d624840258555142508a641c87e30451043e5f582cf021d14560ab83e28a1f09ec11444ad92aa13da246c2cf1289111653b82e688830e7404b8398882712a431886ec87df097c17243b7873e1f72184c7110d710b4652382d085c72f6415e89c085bf0d7432342d5964e256a13cc3a7075a09e2147c8cd051d0b463ce82e28133026414142cd87e60edc4a942a991661852147c82f041d0a1e36a845284f30aa44b1426f94be242a135c2c5177d091e58a8ba284172e7c3ec41db8542292c0c4417d97c22314433404b8696012a0bccbeb10520b7a0b2cbeb10522dcc5a1405187e601440c3414b97ca2c445f58a6d08262e5c55c412f84b609ac125410f972e11aa079cbeb1062))) (q (ReplayFast.packedGroup 6 0x1f2203ccb050a61015e2d585c50c0e217c313863114da16ac2db85c10b8617140c68015002600340668be912aa11a40e680870f121dcc182830308060d7c02b80ab10522f9429f8bdf0d2a069c1a780ff127e26d449e8c9308b22d2c29882f116522f6c0578c790f922a7c2fc82c5037e22a40aa87e1109a05a42d3830f00f202cc48f81370272106a0d3c1a70e1a2f6a0d3ca6d17d225541828be50a7e1dcc414808708d2100c02b8303060e063400a800d019a1f8c0c28b4b15ea27ac2c98be707c202bc27e816102b6055424687e1034e07b45f04139840604e2057cbe9010e11a42018bdf0ee620a400980150f1202ac06680af17b631e43e48a9f037e1f8409a81690a5a1acc1428ba7108625125feca9d15250f0e2f481bd032a234c1e144318cb610c203bc07707c510c67f28fed0ef21274194843104251fd61ad87f480572fec015481381a220e44098b6297f7028427b474384461d0a5f8c0f502b61a5a509c2c502c21edc5094b9197b607e45c849cd9c02081400581d71c9218dc5ef8bd90bb62c5c72284e5165e076432186451e763c9447086991e05267e13d838c871f264c1c74963860e244c12e47e381a20c744cf466d9eae19b44e6478997b21b543f146b797c2207446686b68bc726c45f543218bc63c6433342e197d211d44b1401797b62f8c5ec80170e12033c0608bf10b8a17341a7845105e21b944d782230641005e5f88225069e2f8c00b82e117c617142e6822517b211b42298287167608b45f042e197ca26d45ed822317c223343c482e0802f2f8c00b801117e217141a78bd917b62fec5fc89b497f72f943b382b097f308941118a9e91b72f8446d878505c11b6e5ed813b0db606225f8c9471292088c5f08bf117b52b2e5ec808505c52abe00a82fb155d06be56581ae97e71ba44f24bf197c6231426c4a37897e28da5f7c2cf17d52f1e5f1883909b52db61a58be6920f0334107487f90fe0a445f047c79e321f1a0e8c90703a12d5e78c8be70c82190c54488e08f8f23f43e3476d8eda1f0429f8b6c95ff0c040c347c79e4a1f1a47ac15916850ece1d983b08f3323d45f243f597d21e645b78b5707e92a0e5f2803f0ad211b41a0809c8a9f2f7c6ff854f1799282e24c8b2e90832c444da87d900962f9a277c93d1081139e27384ef14cd27e6239845688cf119c63282e48f5318042f78a8280c3006401080608cbf1ea432f490196562bfa2f2c9210bc91afe4fc805a89772f1c7bf42ab89761afa0fbc1f702b20aaa3b8c469050d1c762f584a30bf519063208f191e490d666f68bdb1af2072c55f8a0b17b21c746bc81cb157e282c5f18b1706b22f6c4688225041d1c7671d82231c8639ec5f08e4f1cb22b3c737877112021a746b4841886b32f9c6bc81cb1bda2afc5058b1717c62f646b48241096e37fc20c8d9117b62344384871d0e1a0d3458a800117c608941ac859497db0d1c00a846d05f6122c22c837f16a12f763c2817c97af1c241d04bd58bb612da1acc22310920d625e9c6270c5a2fd25e8ca4f17c9193e47086431e4a0d74327496b92d62b3a5e7c35308a12f367048b20979711b41434bc99cf62cba505c2231cf6282a261c4c320192e7647c83a1178115062fe819e81eb03d404e854087f7024c1fd4b7d94da14fa36ecb97132a2d8a035c0f50dba01aa1c4cbe311a20e222eacbe3119a175256ace5d1ce523fe58488fe95830d2c5be47b1936a27aa0f0c5bb0b2223e20b1c93f0f61053e48f8163029e078247fc8f307c223fc5f2427f97c205d456a827f1742165a53fca7f17d51bd64a1857485a32f6c46686e905a11b860c486f50dc221c2095cbe1119a1ba409549ff95a2296c56048ff93fe2e723c0cbdf0f0228823c7c8cd0f1d0ade15b8bea862305bc35d42f585ea0c421fcc3f917bd0c4e5f3826d0b1e23fc1894b7d869e0ce45be4375874e0dd25cec3e111e60dba5c6cbe71e3203ac32147cd97ce3c640758b8c8eef1ddc3e64663927e2c243ec46618cc20e54331455b8ab62f6a2cccb9d11ae2ca42cc487990f22faa5e3c84d1f012f1659583f893a72f9c19c89d29787057c0dc4bc196562bca03acb1100e91bae1f0856115f51aa64d786ea86431aa41904bbf97ca11d401f8690977705dc5f0883110cd2ede1678a7e975f0bdc1884ba381ca03740738b9f03b52e264ca899914bd0b664128a7105b128565f58a6d11ed216e2f5885a82a3054450a4b7d8f622f920dac94903692d062598b40853f176c58b429b853e0a6a5bbca6d04460894314437585fe0dd25b6cb1709691d3e0ab8017162a17ac458434583360d143a74b6197422e5c2e7451f8946147c27e468f879e1a3a5abc30704b914463ca8bda853714443f48be100060a6c0c347f997be1a1c3fc82948ef726543bd8be88b8f1b3c2e3490594de241203ac93f0fb1010e03a804294032f8c3ec8711128e25245004b4997c623341564b4384460f8a1e3c6e9173e0f1a156c81d05592c9e5368b2b15f52b8622a8a0785e2270a2a0c6dd0a82048a43cca63164d06c65c18879140e2b840d843cb8796000c02d474b832e1d2a5a0c56906761eaa593cb710b010c6618c8792839307245f54b1d91621282209c34108252b9e0fb815b03852ae617e841e913b18042d5859a8b432f9451785a084532fac2f484a304510c865f083211736) (q (ReplayFast.packedGroup 6 0x19861028e488017081400541d583aa391a312c1d51c91176e0ea800a8833106472244c78bb6131a30dc5db0c49072e0e584c689032f7c06180d1018e2cac240428985121982309c875103517e600a87888b972edc5f545c983f21b4204cc0190131169606885a48333066451b4061803e01822e1c71d17d5170637c8be48b732dfc4434525934e1dea25bc4a30a490d961b28bea82e3064c0b841a7834e2f8a246c97d17d5119e2338bea87af00445574311843e0c421dbca730b950bce007874e84df24f44824241932609ba11fca47113628a20e9cbdb0bb608fc5f582ad1e0a074c3a38abf11a222b433f82f30462209c41280cd0e1a09041a089330a1e2fa2120cb11136a1f620e9ce7b0bb618940ea848d103a074c456879483a71a646b485db0c4a07545ef8dff1c1221bc1db8e7b091a074c40e8b2f101e0f5c6f684b7048116ae41388251369137e58887d8891b0edc26f423f847e29245ed423f847e0a7a1f8c1d71c0208141eb85db162d0a7e700820503ae0edc73d81d3165e0a7c1eb423f847e29245ed423f847e176c55f423f87e237b440581d51cf60edc0e98b2f091a0f5c11f8be3019a232c467423f857a35a42ed8ded048212dc6ff874b047e27021f8cded101607545f188291cf60ab478285db157e0edc0e98b2f091a232c4108595019a215c42a885307e22f6c5f188211052125c32887090ec226d43f7896d15e915ee256826c896b18dc25a44df83a6123459744cd965e074a25aca0b03a51296588893f15e9123672487ec887b2f8472883950c7110c60e5862487af392472284e4855b39ec193843100160edc1eb86371c8e38ec21e8be3119a176c1568abe887b35ec0e58abf094a1d1a218c1d50bb6189220fcbe11ca20e5456a441b8dd22e7c4af43e7860213521ebce5117c2002c1ca8638876f002c724863686cb29b43644343905a20bc5ce421184221152187c2051c76002c723863685ef2fa41e782e085030f3436a42378c0217ac38341f38c16254a0ddc2c50f2905be0c9816f03e505c60b8861a834f22b452b4089802602220b3c02d17b103d65ef839f02ee0eda02bcbdf05b61e1c2f6810502cd00b65f3802d0c62015c0668bdb0e1a1c441a5898501ea20a4418832517c2000428085eb0952057c0b082bd0b0e15ec49a40f5805a18c42548be717b61c441a580cd17522fa43768bdf0ef61c2438682cf18f2015c5cb80f50b26160c0d3839313e227d400085930b06150c09d81db0ac61b144ee897b03762f920d3c13b03f20b6c3978a7481eb2f6c016863109522f9c388834b019a2ea45f486ed17be1b643bd87090e1a015c5cb8563165608dc0b08557034e03d4178875e82c3158c362855681eb158c16784a90002061419285a50f0e204c40880f502c22b1455c841f09fa2fa417b84cd16e600641f98b42846f158c25486310f561b144a585248407088c0cf41e5916622ac264884d17d211a41e7862b0659069e0cc8981179d05fe04885ef028905ee5f28be9060a0f3c21e4145844e212a09cc9b50e7903d630089390dba2fa202ec73d17c900b65ed8a6d172e033438687110e1231e40168185063a0e4c07a8be508da2f9c19c805d0e2203d45f2846d0e1a00b4384818500ae2e5c0668339027200041a681830326089c51f83111775017609c815517be0bc45e08b2b123a005c0a28afb0e560f8414a812907be05dc02e817b17be16641f38b6b02fe1f44171405d97d20f3c0f485b70b560a0402e885911e61a420aac4590b86115209cc5c10b92114a07ac70d0e1200b40c2850f136a2fa43f183cf08d20c1c349402d805a35e441c8a9f031e35a42ed862503aa002c3888f950b3231e4384870d14da408402b8f6b172e033429d853f16462f7c700874717ce3c6472487390c6e03d40c78a6d17ce14fc5ef8139054e0d3209cc18f00ae29b45f381390a7e2f7c1a6818317d211a417e869281eb29a44f58af51bda2c5c7f283e1161a0d340ff8e451716060c4698e7b0b2a13945f68b2f058a3c0c0ec8b5711c203d441c8a9f14da217c5fc86dd1392272c3e1890b05160bdc38f40f597d23d5c23485e91366141417e88fb0d460d7431e88a905e20c5c434805f09fe13dc2568ff90d3a0cf425d884d09be1f34339864717e60c3c00189411e1a0ddc72886df06ca3ddc3d3820d0caa3e347af866711d23dcc33488891f1219ac80287f4805b063c3888057019a2f941a1815517ca11b40c7834310722a7c536885f17f21b74300819f0f2a0b1402c802d17ca15ca016c0f5006a0a9c0c188d3005905565f48931079e16ac41b8be4805b0bec016413994da14ec5f380170e22176c31281d50a7e1d1c7248f1917be2c8c41c8a9f01a23e5463c870d20423dac284885f17021b7471d8fe50c0212640cf81a714da20e436e8b6b16ca26542cc8b9707ae04e40858a4302a9069e34c8b1713660af44e48f030c263d544e58e7b01d608dc1488acf139a2e9c3e386470eda12d44a083771ebe199c7bb8f730cd23e347c4866b11d20d6c13088891fda401c218415592b628aa085c75f122a19ec0f2810b0b72261c4ad879482732e5c397872b0155015e02b8be910be17ac057413797be2cac16d40b381c603544ab405780ae03345ed871117522f9a057c015001a2c5430340ab932a24744f489f313de13245ed895b118e) (ReplayFast.packedGroup 6 0x115c5f3448f891e1e62437c433050d0dee29b8f771f1a23a4085888906b640147c4865b1ee61c2c7af901916360ee41bd48699716173a42cc90f1525215651d8aa490a70c847af41119c1204422fbcbe1173e17da425c82917d51dee728877b17c1107620e89510b7900c65f28339075a00c23a3c34d17151bfe218874f0dfe07fa327c74f099a2cbc32746ff96261d1a232c34b0c6224b21bcc42105c900f65f485e90ae60c1423287e30dfe0ce4256826d02da00f41bc4841814e13fa41bcf5713cd208658d86d0866f22fc54c833690371b545d4481397d617a45b4432d80c60cb2357c33f0d5d1f0e0c58a8f17b51e8e5b887a28dff0c142f4805e8a332fa423a80870a3115561a486f88a6f3c342aa429b9ff23d547f28f6b137a279c7bb8f8d0f8623a458d88891e421bfc786900d201e25fc29b8add0535204621982b08ef72c4c3bd480f96262d7a406cb7110191fd6345850e82eb05d42c781d080bb0d2c02e47ef94922faa2aac6910aa91e2632a89e70f111f8e5f483050bd2101a3f0ca6111b114665f483050bd20ffa289c5130a3207423e7d04f02ce41323e6c33917cd154e539855315e51f260c186c5009119fe2b083e115e9072e21881cb1c1237b470088d10cfd1f1e4ca8b628f872fa47aa85091ebe2bf229ccbe11ca20e5429c43578c620d5a3dfc5eb0abd1be64f387c50df11e9e1ca88a48f133ddc445870a8ef739643b6c39512fd1cb618283788c5329cc314472597c61c443b244bd812212f238ec021003e006416288ad00a22f6236bc13117b119a60fd804f00e118ce78686688c570af40af85630b6b065c4504585928a06121a9c3530b090aa61548be88a9f11cc22a417b97ca2fa42f4846502f51506787823c8a572d3c3ca43fd8ac6285a1e9cbe310521b5a1bac37517c90ed6466892883df065c2b481ee85c70ff45f2851717cd03ae0758be684ef14ac3224239819209da022cbe5030e09b4018403b898e153c6f6403188da0ed2016ce7b105220c45f083951c76394441d8839008a26d40188e431cb225fc016889100762be411c8a051c01019e11b8606807701140ff8a0517bd00c62638ded17b6194439e402d907620e402289b513d600ec033802300b620c44148e3b0c36075420f8635087a39ec59781d900623c0c33d8fe517b216d47ca822520423c34348823d131e1914368864906ee00b482687731eaa0f4a033c83110522f6401d8be1044a019c0c38541033e2fa430085eb132a285211ccbdb17aa194439e8dec80cf00ec4188be110522f64112808b13aa0af2018c0310c0217f42f58be9132a2852018c83b107201144da89eb17b200ec066882910622f8411282bd007e2b2c171857302be157c1258301047213d453980a50e7a2d440338030808b01145ed439b9bfe1c72022c39b07c2226444b87c9135a1944418882917b200ec5f0822517ce01143008be506722f641f3855f0579155637c852b9e323c821cdc899112e1f244d6865117ca2f6401d882910622f841128af5069e2f9c15e80450c0215cc1f3855e808b00b447b403b819a2f6401d8bd907362f9a01dcbe5007611b43e780450a56048a1cdc83b107226d444b8899105208945ed87c90ca20f2415e873d0a760f842c9803902be1dcc0db802517d2011c2aa8923038f071c628839a8b6b1c445ed43e797ca0e9c1f3454397be23442a1405d869e0ce402e44c7898e2c8448b893717a9163634a8b5d030d07460e88bde894b2be45c3443386722f9a216cbe9060a17a44aa44218c0a182c3e943bf8312187c52c43b58076048a1cec88f07390cde7bb864d06ee220c7b988bf11d24034807810b15be0d6c1e58f88855311a43494111964207fa085c2590f7d03de18e8a7e81572f6c5248a6d16222bd44a183c901560c945f140ab82222f6c210843302162e5c0558be9162229b41e4889d17b202443498403013e0aa43ca8be917b2024420182c504d600a407b806302ba061a154cbe117c62a7c31d41e595f207fa088c10b172e02ac5f48a6d16222bd44a1834f079212945ec846908b216341928be2821702ac5f48a6d16222bd44a183c9088610b45f18325019a16c40d3862b17b22cec5f08be90d2617f417e826b02ae1b52055cb1114da2bd44a183c917c60c9457d8531164e2f7c5cb846b113a17143b68a6d12862f8c19286dd16ca2ca45cb846b02ce1744455848f17b207944ad82c5041e217c4ca82a9069e2f9c5888633015629b45cb846b02ce1b745b2899505522ca40298bdb14860e3408586a902222712085c10b15661cb442040ab866e26545cb8be30552110417880ab13a22f6c3928b5b076a16d219bc55f066e26545cb8be305e202ac4e88bdb0e4a2d6c1df85b4866f0cdc1c68bda8edb2f845ed8be31632233437b46338b26162457d43bb8bfa24ba166c2cd07760fca0a0c1410c650ec65978b56859b0ec4166474f8c4a1fb23a5ce4f15f10cd6180833489f313f462384f88def2f8c0b38831041d05b60b684ad0ded1d1e5f08e51072a396459b471f83962c8448b893714191c762188e09122e153c6f68a0c896b18d425a44cd8bb6189431b87ed09991b6e36d8bde843310c410c46f99e7a2502368cf3d1299191679e86448d933cec4a6464191fa1902348c8fd1e4d19ee47086408cd3238479346679ce22b3a102c2051c8d))))) (q (q (q (ReplayFast.packedGroup 6 0x24f45ed859103f209c45ed401785ea3fe4108904f0f9e2dc42db8b97102a005c04a869f135e1dbc1738b2515662a743ca86a10a622a4c4578483060e2794426840685eb266c08183cf14b608a45b88815012a26bc3b782e7156e2c92108cf571ad2186c2ed86250c6e3c0c1938bd516261394597867b06ba2fa4728877b1e1a14dc7bb864d042208346c88d8f057a12f4111815f11461b5c120c30307e508467818f5713763d7c7b9888311d2099c2dc41e1915a0f92074c10300d603a410881e1019a11345ed8a4f032507862d58a5b14122f9c074885f00d6040c0f081f197ca0ce401f846d0e8e06cc2b981f106dd08465f385ab020601ac52d821115ea2c245f28339032508462d5810300d6296c5048be701d2217c0f08be508da2bd41f088ff0422189c62d81f084232f941a68373102107c65f28339007e11b41b8834d047e139c0d884d10d4e0aec1bc41e194b62c2457a419397ca0dcc11f86d481c305a41a686a707560ea419c8593119e0e7c0f881eb050a064c1c3829917a6117206dc0c9069a2fa41e7846906e617a446986d50e720bd417e80e100be0ffc34a80da81d32f9c5f481710b56296c5848af4812b20a4406406b97c2164404a8bdb0d1608441a781e1136a2f945f380e901921e8c16288ad00d508465f0881d119a164412081f9041d03a62368591020603a462d8459075e0bc45478921138503a646680e915c2084449081f8812b2f842c8881d17d22f6c46686e90d6a198c19f8711127e288c47c82cb17ca1b8c01f88451182025219fcbdb067e2f840668270867f2f6c0818be9079e198c1a78be717c2207437488cd0d6a2e7c09586b708d2116417881710b22207452d8b09127a0cfc5c888471086187c42c81888cc72fa45f381710b56296c5848af48bef0d7432445df8ae61cb22ddc8a9115e12ea2d5c5ab17cd16e6085835b0cda16e400d8a7c8b7319b47c48a7d020e1afa2d5c465020507a654281e8898b21a45f54175809e05d41cf88ce84532fac1e686a70451126e33b85c8887b002c21e448f9af235a420c42cb903a233416543e58f2a16ac3ec40fb8ed2206407d43bf8fa6048a1daca6507c909ce26784c504e50ebe06180c511710e4629f8765092e2f5a19fc1f90ba90b8e53788a680d72f6401f846d0ae608fc04e8b8f00d5094619f823f807e15cc17d8a66847b396420c8289162507062f5814a83632f645f2846d007e10cc5f8406b97b211b401f857313f61b5403541af9cce21fc732416380460084075410781aa035c17140e781ca039c171401b8032006c07540db81b60702081cbeb105221e207dc0fb0e65040678189bb047a1b42074c1010446041c5f08bdb119a2f9c080822517b203a45f48ba9019a1ba459640e997c22f6c46686b702062f942c88101044a16643d8868b173e1ba43fa85f70bbe26d45a381b10d6a03a44c18873091d041e5f3846502062f940838bdb17c21c4452d893f119a2c242c881630ca61b3459486e9047e28b438c4107946a16e2081cbd908da2f9c5f08bdb119a0404112810717d20f3c0d7810317b506be5d48909019a0bc45cf86e9056e2d1c48f89e513fa1f8a083cbe1119a1adc2c88a5b044a2e0c083846d06722f8446686b7007e0ed449d83ae820f041c3d886e90bee2c2413786b5077e07e442185d4820306bc5f0837304a22f641c88be702022f941a684af08e909460d78be104a22f9c080885f06e62f645f28339069a00fc15384e70af906be5ec8391020209445ed8be717ca041c1a681af06e612bc23a41af97b20404128839117b62f9c083837317ce04045f2825117b20ce442f834d007e0a9c273857c820f2e7c37488cd0b2220742cc8be5067200fc23686b70d6a21cc1d78107020a1a0c0d78a8f12420e3c57084c9115e1e8a1d7c5f717ca177c2b983ae88eb11b4153886e87230e44083810517b606bc12887111322166446788c70e6a0d844f789f309921fac24d41af96462c040d743b58d060ed40f0824087230e445ed43b58b762a421c8c2510e22233c46387350b32296c52389910d161c445c182d314d627bc4f982a10c3e1fac3ba863d152626dc5cc42b7876a2f6a144ca310d3909460808bd917d205c45f34235961628020b8cbe5007e11d41828bbf189a277a081cbe10e2209c2080c6631f2a0e440b8868f1e322f9c58490211ad22f64284885f04de1c8c06b80d50206041408082e31b22385415b8ded069a131c5ed8d790d061a1c3d882351336380454f85910f32394437f8f551ed639ec14489cd041a0d2432387c10df20942391c3910d1e198c5f38a5b16122f6439180ef15e91ec634187f48f3323240648ba88e472f6c137899b12262e0c52d8b090fea1dbc173863d15262a745508aa305420efc1c68ac10dbe266441146638d1e198a1c8cbd90f322fa43478be71752032423483cf069a296c029872311920dcc469882916e21ce40c187b50a7e205435189af0f620e443b782e701ea2ce23d1c81d11811c8e5f0859111921ec406087228f331a3c3314777910a171a391c81d0b222032347cbe708c90ade456877682e32f64391868f17c22f9c0b884a3069a2ecc15b468f8e462f843068be909461a3a391cbd90e4605c4153834d17cd1c8e3cc87a30e45208e54684508f47298c4114799894620745ec8be9079e20cc23487a31676) (q (ReplayFast.packedGroup 6 0x2045868b03064e3c6413e8e7b1016176c3128637064e0d3435380810a123e5400b8fe513ea1b3c36f8241103a0a4c31d42418e9e2cbc33d89bd046a3d541ae864706ee09047968f2f1312259c4b2847916f6094a13ec78d0ffe190c4de896f0c8e0ddc32a870b2032401444488e91f1a3ddc3648b1b1e4235e4786877b141a380459588b7114d09ce40e88cd075e18ec51583a10b0a210c5d34253952a1d343bb424193ce3ddc7c688e91112401432d870b20322a9401c86a4846b1b7c4fa834d06e617e43a885c7111a08d2114c17517ce09cc5f2801702ea09045f382731e0611948108747069a37b44058e7b06e63dac1088ff9007a217c82785091f2a3f94114827d05363d546bc871f050205d401e885f17ce1d1c17180c9045e094c2e742e382ea2f9c01e885f069a2e92140c281019208bc040878d0ffe3c643274281869a2e9213ec229002e05d41208be704e63c0c23290210e8e0d3473d8ded10160dcc7b582111ff200f442f904f0a123e547f283470e72206c36a86a701023d542e7878d0ffe094c78c84c70c9d094e13e8baa8453005c0ba824117ce09cc781846520421d1c1a68ded1016176c73d8373042200f442f904f17b614247ca80e301aa03943f4822917b600f40ba824117ce09cc781846520421d1c1a683731bda084442f8f95068e1ce440d86d50d4e173c78c8f5501ca03543f4880b0bb639ec42f904f0a12005c26386250c6e0c9c129827d1755094e7288280845335e4129871f0c4a18dc2728327165e19ec114826f052622e2114ce511cb225fc786869104ee0a6c78c8228853708e44094293904a233443b8ba685031d3c597867b06ba0a0407280e304a50a0672c897f045109ce3a3834d06e611b440884750f6a0324257848b06fe0dcc2198b5105f62f2a120c17517ce09043a34253900235e438f8d69083109065f3824117ca11b401e885f02ea115c06480cb11a617ac2ec4241807a2f9c02581e117b508a67f28f6b0c8e0ddc7fc8f550536155400d8f7709262a9a0f0cb1103c1084601e885f0bc205d20f8c0bf000f1acc00341bb9bda131a0bacbe1103a2f6c37488cd007a05d40668b2c82eb2f845f38b9f103a2a7c374817518b60ebc3fa827b151e2f9416b846d037505d65f08be7103a1ba446686b5173e2a7c2cc868b02ea2f845cf8a9f0dd22334236833908ae2b8422a8999124207e45dc417597ca09bc3fa89b503f215d45a38613123e24344cc89c313f2290c3cd81750e3106ee19c82f108b105d64578b0d10d503a611185eb158502ee26f8af1036d00f601e82f717c900f60748825104e26d4414904f01760bd45ed8be717d207c42328ded007a38041718bc0807b3d5c00b834d007a3c0c5f48e7b1016176c1e78d790e3e189431b83270fda2cbc33d835d1ca205d47fc8f6b08ca40840ff84691f2a28343bd85371e1a06447af8131137503a600b8be717d22f6c0f8834d007a37b417a83cf1af202ec0ba8f6b08ca07fc2348f951fca39ec405871f0c4a1fb45978f031eae0e447008a0d0ef614dc2ed8637064e19ec1ae8f770c9a0ddc7868e511ff216648108795037608448278a6d0a762c8c78c85bb1f1a23a444490050cb603a44dd8f5f1ee63e241ad8fed06a21de48008261093a19ac1948a7d0426006c0838aed092611ea108c71f20423c6410841919fca0cda098c2bd01d335a45f485e9041a36446c784bd044602440af824f0262090205dc2f517ce2fa41e78bdb03e235e423281ff1bda39ec234881d072235a470080bb0ce603a46c886d71b1d02ee00b8be917ce2f6c1a682f51fca07fc232803d1ed635e40ba8ff9017502f6181827281773e545f48e7b03e237b4405871f0c4a20741c88e0117aa2c4c2728b2f1e063d5c29b85db0c6e0c9c33d835d1eee19341bb8f0d075e23342cc902103661e5459d81bb119e2ea43e787090c5a0e8429d8f1916463c842dd837b017602f4111815f12a6228a0bac01706e611941a681b30bd20f3c23484a30b1e0f3411482810d4e206c0c1882902ce18b404081cd072205d43c984170632064414c829312f215b41298bf50a2611fc1c5845885eb2f6c5f0881d119a1ba435a881d10921e5201ecbe9079e00f421688d2846b0af40af8b15114507c64568b1116922f84524835707c9040e420887c81d32fa42f48359057a12f4048815f0482093a035cbe506e608fc0c140178b5603a400b82f5020601ac1a781930b56040c035823516162f9c074801705ea217c0f84235802e2f6c2d580e917ce0bd442f834f020601ac19f8235032607c219fc5ab01d2005c17a810300d60d3c0c98be7002e16ac07482f5020601ac52d81cb10be0d3c5f2803f08da0d343a38373006208fc09184e70ae611643538183074e0dbc1c383850102061c34a84e309e613440b485a70ba609540f542f59706296c584826f1226250c4cd82f5018e1dbc3f08bfd1669086610c8b2085eb2a3c5ed4017802e2c245f3817117d1005e081806b002e2fa41e7846906e61b5417e84bc802f2fa45f3801702e1072e5958afa812b22b43ca40178b56040c0358bdb03c237b40ff80e9127a250c4cd8be9079e35e40e58b2117ce0d3c234893f08b23dac1788a5b0a7e38043818f951e3216641a68e7b20420dcc2f4801717d20f3c234803f0a32177c469818306fe1aba00bc01701d2) (ReplayFast.packedGroup 6 0x12bc5c785191e060fc473d8b2f0cf60d740eb81ff04e238046f6805f1af228343bd85370c92021c0ca86a71ca2128c7fc84b10bd240847f284690daa25543eb81cd1ed6130c426835f0e2e0d8412b89a70caa07c410981bd093a40644e782651ee63d7c09887c0817b02f45f485e9069a2554469405f800e2f6c388827117c100f60038be7007a1194140403d80be00f45f4800702f62f9c14083cf034e11a406d808c80bf069c0038281007a2fa41e7819506e62fa42f4846900be0bf435386d501022e3a01ec01717ce001c140817b034e2fa42f48171127e0f3c08187d907c200f40c3800702f62fa45f38171127e1f641f08039121500f61b98be902b600f41e1428197d620a433c41a797c2069c5ed410397d20c0c081408d811a2fa20d3c0070e2209c2046c08d065a03e20bdc17b000e20a443081a7134e1c4c0b385ca84fb07fc5e64277837a084a083cf73020e2b6210cc1ff043105ee5f4800717b605ec072830917c105ee0038bdb17d22fac1e7801700ea2f9418285190f9a09f4469827702f509f6380827787c2280213ac6a9030909ce32c824106563fe211fcfed047d0966338901684a7096432b424f84b2401a120c8890cad08fe444900684733de47c742359eee192a117cf771f1d08a631a86388017002c31b4211a09a1972106d04d0c45081e826862083e3413c32e41e1a09e188a0ded04f0c4106ee0498576833317940c241918742161201ec221007905d6009823881ef03dc5f54095812a2f8a0b7c16f17bd05b62548628823f12f45f4410b87660b3204cc00d0131040606385a481cb0d5c5f540e1844e066205fc55517cd01ae2638418800f001c5f58829172e276c5ed88570f29001e114817517ce316c0038be508da0ce41a6803f032608fc03581230d4e0204136803d82b617ac15e80850516093a003cf6b045239ec01e8bdb02ea18c45f3902118b608447fc885f209e1a2c2848f95002e3f9413781e11bda06ec0ff880b04e61d3c59784cd1e322d5c0038bdb045218c40f08ded101606ec73d803d0d1609bc13984cd0e9e2cbc0ba8b571e323dac8108c5b04223fe442f85091f2a005c7f281a101ca03240858f03137a02fc072801517b600f40ba8be708d208d205fcf5506ba191c1bb80bf02c6006c075815b057a021407440bf845e413c4f38f771f1a23a444490050cb61c2c80c900d154a00e42f582bd02be02145d5890b049e13041f74007800e3d541ae864706ee0384064822f010202fc1a4877b1af228347008b2b114e2cd445b40e1802e3f947ca803d0a122f6c114863103c237b440581bb1cf61a2c1378273099a1d3c597817517ce0d345ab80071eaa0d7432383771e3209041b9902118b608447fc885f209e234c0c18baf0d323c0c4de80bf00320af40af808b01d102fe7f2878d0ffe1e22003cbdb045218c40f08ded101606ec73d803d0d1609bc13984cd0e9e2cbc0ba8be716ae3c64120801706e607fc8108c5b04223fe442f904f0a123e547f284691af2001c00a80c9045e02040e680e1177a1ffc1af8f0305e226f44b7864706ee02fc7908f0d0ef628347008b2b08be2d2a003c01702ea2f6c114863103c20dcc62d803d17ce35e42f484691bda202c0dd8e7b0d1609bc13984cd0e9e2cbc1a68b571e3209040ff90210c5a189c1088ff910be413c2848f951fca234c0c186a305fa248c0038f03137a04046f68e7b06b21dec1728a0d1742380408f88a682033c3479082770c8e0ddc05f88c3011a04042048f2d1e5e0ee4337841500c601940f883bc817f3f943c687ff0caa2c6c38586c9124d001e2f4846906e600fc0c885df011a0ea41d58397082a018c03280bf000e1f4a085cbdb045218c40f0869881c3005c31881e10ae600fc236801504e6316c2f48087060a177c13a8397074e0eb41368a2b07ca05b434a815b037a20944b089710b66154c34b81f90b920aec07040e581aa03943f488f103422f6c114863103c237b440581bb1cf600f4345826f04e613343a78b2f02ea2f9c1a68b571e323dac1208e51002e0dcc810862d18b608447fc885f209e14247ca8fe511a6060c085803d17b605d41148be7069a005c1b9818311a623c40d0824104de316c108885f209e1a2c23485e90d460bf46bc84ff040e0bf401f85730af60be2103c20717b605d41148be7069a0dcc3138f2d077219bc075837f07020e0c0b485330a0a1acc066876503a1081e781810082173d541ae864706ee064478189bd0216006c24986550e164064802888911d23e347bb86f912fe3964247410b8dbe06840f08f6b2042217c82785990a12005c7f289e71eee3e344748889021640141ad865b1f121c2c7b990191ebe40348078207154a2c6c56d80391e423c341ac85eb12160b941f084d717420f9418b808f115222bc3a44191869a060c469803f0ae60bec5a883a9075609b40ad84ad0bba1a5a080c6311e3239ec0f08ded101606ec139874f165e26f41b9818305fa13345ab8e5103fe40847fc8f9512de06444da8c93116a35a47008673041a3c3408041918c621f641f08b66820326ec53e81011ec20642120c2291cf62f6c31881e11bda202c0dd803d0d1609bc139874f165e176c312863702ea2f9c1a6801706e607fc8108c5b04223fe442f904f0b3214247ca8fe5069e0ce41a3842908921ce43ec8f030d4e))) (q (ReplayFast.packedGroup 6 0x1c6ff8be506fe11b45f383391af2101c1cd8bdf17b6234428b81651f2a0b840e98f051cf6233c0668d6908b23dac178885f0a123c6432182d91bda05c4506806b1eaa2cbc16f89bd13ce1c5c4748267078e3f9404687fb1ee62b643b5823d066e1c9c13b43c78a122f8c5f281d317b6001c5ef88d1119e1c3478c86431ed60b7c7828e7b1bfe35e4203839b1ad237b4506806b165e217c19888a704f624843bf823d07790b665f1800717be234446787090e1a0e840e582d90ff210a413d82a1078e0a543d943f985be0fe20b2cbe3000e2f7c5f282e106fe05943b28bda82cb0d042368be3019a114c3188beb132a05921f8cbe3000e2f7c3928bda8467279c3b5823287d306f4109423d97c6001c6ff8ded1af228341cd8bdf1cf608f21bfcbe3000e2f7c3928bda847b394411e42e185c22f921b7cae906db0fc45448ad886bb014c436426997be2f843c58b2b04d21062197c2f117b61ba45c8430997ca11b401f833913c108be7f2864105be08ba13bc32f123e270a05ec82106fe0c2405e4179807e15cc1f3830102f108ce56c8f730ff608ca11cc3e107cd08ce7b98fe506ba08e41bb836e845f0ddc7f280bf0465041e7aa8537020e0d7413b41079eaa14dc3b58f5517d21c5c117810707d100ae2b1815f00561cfa11ec23d12d501ae1b6806b14621cdc34e423d847a1cdc563432d94b60cb2214cbdf16560f3220cc8eb07410a2628489a083cb201c0f2423d9af21c7c11e8bda83cb35e45ed8af9051207921abc2a106ad05463628150868f26d41a3441587da3f92005c6610015101e088866083d7275c0f543ff901e1db43a5866687872f7c59588ea86131c5c184850907850fbe47483ee877b3e544de89e70e2e23a41338ae5077a17847fc43f98e2e02f21f7c267077902f61bb88e901790f461e88bde877b0ef41f743f18a82214a1f7cfe501190dbe474808c84e7134c278857c847f14241b740bd939e090405e42338ed61c5c474832b139e1fec1398f7303e22b64119801b037a124c1cb408d847e09cc0f8808d04250cae7f2832a817b08441cb80bc87cb2bec57b894907410cae11f827303e208cc046c1bd072e02341958ff90eb90f1e39783c6879b124463881e6878f1cac16943c39eae2b621e0c3f3078226a21a8c44b06a10ece80a83aa86ff3dac1bf4351918a0d421c5c38b13ce1c5c474826715d22b647b987fb168a19640f883b3046509de1bb88e904ed0ef65a2865903e2084c1d9c1bd07da0e5a13bc9cf04820ea41cb8276875f004400a8b3e85270a4c5f14175801a05d213ec61b04fa00ea088c39b08620442106d01b0419078680d81e0811b406c04643aba03612521d4d01903c10e5e80c808c87233fbc800438b9e1e1a421c1d02115dd07c681081f0842340841084381a04213a211ac96f04690dfe322823486bb0d7411a437b92de191a1bcc6450c8d0dbe322864880d701ac272436d96261392190c3210da10dae58d8f60865f2074197429985322faa1b0c46d10dd0d5e3f28356868f296c1a34017802e2faa0c8c8c50321095e12b8864866f2e7c19b429f853e2faa17ac58305e90b361668bea84e309c45f5435b972e29da0ccc19917d507960f2865e85770aec5f141c7838e2f9a128c25117c90266010809886a30d440c241ab867211840d5435788de16fa10cc219007507be0f7818686a31e141b543479612240219fcbeb172e29745b789950e0d0cee4d684ee866f207443a87830f1d0cbe5cf878b11961b82196cad114950ca652d81ca8633250c57a4309970a08e2182c92102f90be643f875485eb164c2c483f885c7096c2d6428182be17ac458828115590b3641d89af0b2d0b2e71d8be11ca20e540f28890857720e42e8429f8c6212a42ec429b8ada13dc27e80a10a5a061a14cc325021d064e0c98be0852720c426c4285844a088c227428195fe057429084f884e3265447b426597c620fc30e425797ca158419d8301074e168a127c15f16390736029844081cf02fc07389e683630e8429f41ab88fe11520d3c2250446219a0cccb6514a906561978bea832720d446d417b93ce1be40b1801b147a25fa0bcc42b06d905b63568bc081cf38ec0b1801b01ce28f440184a482d3082c30f415b9fde093a01dc61b007504c633087ec82072fac5cd831d0919036e3d28a4e817b081c109409d82d6148c28d40958d121ebc3f9408da0421272043c46d08ad017e4d283c6802f17a45bc4007800e005c043805f17ce1192043cbeb14da05e202fc017000e2f6c49d8be50e2211b402f8573007e0944140885f08660dcc0d98193013a048c5f383ab069a1d1c1d481830d4e02040228169012a017c00b800717b624ec5f2857308da00fc1408433013a2f9c3a38251069a1a9c0c98373030602040228169035616643888991011a28044678087161e2c144638a0f099220aa04ac1b105960aec4678421073e1314142829917a5023604a8bda810f1a2c3888991148e20945cc88f917421d7c0ed867513360e841c789b70331017e0038bdb0e2209c45f0403d9576023a00bc007007a005c0b684a91095005e00b803d000e0a0425884af17d211a41e786d50119005e0038be9050200f40bd8be7079e02f45ed800702f61c4446788c7007a29cc5f4801717ce05c449f86cd0b321f6458684bb1eae14fc14f8281079e) (q (ReplayFast.packedGroup 6 0x1f444c68973147227c44f982d483732e5c59888dc82e72f94236825682a32d4c26d414d8376149a096cbe117b604ac168411797d60b3c47b4115843e145207ec5eb17421d0c3d08be080932f8c5ec80fd00d60af45f2844108da2f9c2008a83022e2fac0e18bdf17b6234402482510c3208944188be113aa0d744e48085008a05440c140fd822e2fac5ed871101fa070c5ef8bd9025a187408a875707aa2fa2096c83909b5045e5f38bd904660af431881c317be2f6c4688711022e05340b985630bd612a40af8a17060e04b40e18bdf029a2f64119807717b62344388844113020f3c0dc8bd117d104b6096861910622d34307822517c209ac45885210d020c220a6cbd904660af43188bdb0e2211040e185630bd606cc254814d044a1dcc4e5874517d209740af8bd9057a08944588773106209240cf8be084bb15f421389810f56155c52783050b0e2f9454183c08493024c5f4811708822f641fd83f50d0a2f920acc3f3057a23d4028414d83862f7c30e8bda825b12a452f8225041d04a6146808b0855045e08b81c317be2f6c51284da822f2f644d38233022e20b45f0812913222fa208bc89b17b2070c5ef80fd022e269c1128bdb144626ac062818b0b9201040968beb0c6211a42f786bd11d904b64c88be8825309245f540fd83862f7c0948beb054220e407e8a1908be0bba07ecbd902522fac1508829057a20c45f0883b107208940e18bdf17b623443888441057e2fa407e842f0516056404283e30c0204b45ec8a11145e11dc2b282510996014c362814d0336060a096c7d1060e0f5412e40fd857e2fa45ec812917d60a8441482bd10622f8441d8839044a070c5ef8be717b623443888a4707aa117c2bc8be5064a15a4236803f00020fdc04589c7025a03f215fc2a117b204a43ab8bea8543070c5ef8bdb11a21c4410741c582be0eea0dcc6310ac612a42ab859302be17ac15e8bdf038a1f2c0dc87fd0bfe17b40298177033603840c141298252070c5ef8bdb148e117c150805f11890a865ed81c30c3a2f7a0cdc19b01961e7a094c1290c620d6a094cbdb081e26ac1e781c3086e109c5ec863108822f9c5238bdf11a21c443ce8be9148e27a44f1892317be234411982bf057a0a840948be10446014c2d483990b0e042c4e5440f83862f845ef8bdb148e117c14f8a4703862f7c4d389e30c3a2484192424984460af431886ef0bde1b04124840e85ab2f7c16a854288830d2c5f342bf8ace0afa0e1c1c317d611945f341c383862f8441889a717ce119422741ef857a065c5f281ef02b221720f7cbe5150607ba0e1cbdb17b2001c388815f0776070c5278be8849b006400f802100a109265f5808507b603245d5824904be119a0e1cbe5007e2a0c03582bd0ad2065c0e18695049a088c5bb8bea8867158c0af8bfb0e7d0d765ec8a73095215345f58221172e269c53f80668093158c0af82bd0696066c1a680330092032c5ed8bdf03861e7c468835c868b2c2c1a2442d83061ce45d7442b8a4e090c30082250b1510663ec8413960e1d4a08fc09f023d0c7e1f08b11063e2f921fec9a717d5054e0038e3b1af20444294815303fd07966bc81e484e717ac529827317590fc65ed86e91722231418d43e986a2030c1d4c9b507510f1e1ee899108ad0ece5f080d117b90ea637885c8874b27bc52182d2863f0ce41f342dd97b62f84374838708be0c7a0becbe1173e0b740be438797b62f84374845f02f90c165f08bdf0f162e7c5f18b2b03be0c144b4438589520d2c3764129965604a217cc29105f22f8218ec93f0b410a8e5f58b9b0d71064e5f1810397b22f6c081838517be20c4465809117361bdc59d82a3092e19442cb8b9b0a4a0c7444e819314a20e9414584e0820729b41c3810300d60e145ef8b7d119620c41a589071265040e1c28bdf1062040c24b8bda82070e145ef8b9b1062166c465859510a21d8408143a5858a22f21c3c831070a2f7c1c38a7914f622041514387870a2f7c5cd883111961bdc4bb4007800e2f621c2cbdb17b220c400388cd041e1ea453680911062059c3868709074a25d43ca81910c2a2a7a1bfcbe51e0a145c156864286f335a44034357858a0c32151cbe31196083a100c023003e080415141af97d20bf415441539af22f6c71d83ff12fe201c0d7855081fb054c36a80fc868b0af41f088f30d2d02be2fe84a080ef17ac057406f80de01da19bcbe908d2047a190c17301420ff2003c00717c50b862548a5e853f17ac14f42d9857a00fc363423d94e614fa119cbe3000e2f7c3928bda82cb2ba40b241d39e3202fa0b2c82115120c82082c37b0f8a0de2035cbe302ca04145f1800717be01ac3de8bda820b2fac41489b1089d01ae5f2803f02ca0fc462d83dd079e01ac5f1816507e22f945f38bdb000e2f7c1ec83db18b60ce4236803f0ad20dc408280cd0ec904065ed8bdf0d0e28cc2ad406b97d214245f1885f000e37fc6bc840707362f6c3458bdf11a23d547b58be517ce0ce42368f950a2e074c7828e7b0eca35a4066870d08aa0e8417881cb05b20f1c1f08ded1e3204045068643114e01ac4908b2f15c226f411e8232820b0ce422a8387070a0d14207841282032fa45ef8b2b17c620943c3863d02020b6c2ca85ed109e2144082835684ef0ea41d983e882cb05945f1800717be1ef45ed416597c6) (ReplayFast.packedGroup 6 0x2fdc5208a291292251c192867881272dac58788b30b3d02064de805116562ad454d8e011ff2403c09d876b017901b60288a0317c229b45ec8b97132a0a1411b819e805b2fac536802d08d501764668bda80a32f8c0288be117b6233437b405197b602045f3805117ca024c5ec8b7d17be0174030c34d057a088c2f5855f00ee0dcc5c588d3085901760498bd900ba00e400e8081057a01445f28b7d17be088c5f380610c4e18b40ce89cb0ada042c03f866880c30174049805117ca2df4536808117ce2f7c0fd804f17b20d3415e8223033a01dc4e58b8b16b21d0c1f0825504b607aa02ec09300a22f945f18b7d17be059c536808117ce2f6458880fb015601e402e873d10f61ac41e4831913ae22cc5948325041e1a843dc834d00c2013c0fd81ed01ea05bc0d482e7054e2ec44da8a4d16ea2fa2030c09300a22f945f18b7d17be2f9c5ec834d01f629b40558b9716220f2418c832510f62ca416280790102088c0308be9023e08cc3008b6500ee057c4e589c903662e2c4ad8ab111a60a6c0d681f280c32f9c0498bd914da01445f2811b17c602ac5cb887b165203ec45982c502ce1ac402e80790102088c23483cf0bde024440b8ba902ea01844df8a4d00da032c0c38995099227b4181815711a60c5c36a40fb80a22f940498be316220f243ca8b5306320c92040c09300a22f940038b7d17bd01661538081030501465f3833917c601644188be1107220ec5a98829044a06d40498bd90bd6067c07d813900620144010830881f72f8c02c883117c220a411281b517b21a643a281e717bd01660498bd900b2001c0358b7d17bd016608d825d01262f64236824502aa0bc42f58249036a016473d8e3b04ae38041028d6904fa126459784b517c607bc34c82f703723e54536816700f2083c2e8839f027a22cc5f38f1916ae145c5ed8d791ed604fc3ea88d70a122e5c4ae84c91b2239443af8fe513d2201c0a980fb0f1a0d7c1a481050a7209fc1bb816515d23fe438b865511d2273c1cb838104260e0c80a875d0ff63dcc56c836b1eaa2cf405581e8848b09740498bd903de1a645f18b3b17c2088c2f585b10e3a067c5f3826d14da01e44598bdb1672235c46382f7037206d42368233172e13245b28393071a2fdc4918a43074a0bac4718735086a0ebc36a818f02ae1b0c12280d90245097619c8be684af2f6c5f1816709b5092608d8bd908da173411582270b8a287a0f7cbdf17c62f6c0b384da828b01dc2f581451009079e0498bd9011600fc0da815f0ae606dc2f5846d0446067c5be852e83732f644ca82f6836b2f6415e412d9ed6142456b411b97c604b4111811a825b070c5ec812d17d21dca0cec0391215054603b82ab030504b60968bda829f157c727412d97c60a4c5f38a470e2204b45f0893b01262f640188a6d17ca0ce40e186990d6211b42f58203044626540048079029e024c388812d17c229b40e1893b17ca2f6434c899500f2002435885eb0406088c010871d051a014429585d10c1e0aec16182b910762e6415989f3072627a4192835f0e6a0a0c0da84211501053e0c383e7063e19fc2b5856f0dd6194c5cb8947064a1e5436e88b316ca13244ad838d11c6239c0d68923156611144e9848512b104b65ef80930e2209940a88bc0824b2f6c4958be0823f2dbc53187c682372f844188b9b134e0372049c11b17b6024c5f08be3119a20c4107411b82ce2f8a074c11f08050386003819d00ee0d4a06ecbdb0e2204b2049cbdb023626545ec8be30c6203840498be500d611b401f856906e203740498be50c6212a42448be681bb2f7c59588d117ce037409287f903ce16bc5cb8a4d0ec5024e5ed80e902362f644b1814f16de26545f1816717ce03740258bdf11a20f4c30782c50126088c3a240e186962f9a06ecbdb03722e5c08d80e914ba2f8c06e84bf01c20c440bb8bdf1656288455e8921170103765ec80dd12960f6c3e440dd84462f6c0dc863117b22e5c1a580e90236258c5b7899517c6059c526875f03de11b42398be50fa2092442f833b01b9092608d8bd9132a2e5c3af82bd044603a452e87910c3e292c3a241ef823618c45ec804917b60d2c5268be3050e000442f811b0c622f644ca81b9172e2f6c3af822301d229745f1816701ba1e445e2838517bd03765ed8b9714ba057c4e380dd03de1bd45c040dd81ba2f6c5ef88d116561b6a0a7cbd9029e057c5d84089819202220a7c11b17c603a4414895c823701245ec81b901d229745f181670c622fa423483cf17ce0d2c22d8bdb05e22e5c124800700d620a45ef88d1029e2cac198811b0db509265ec8be9079e05fc19b82fd1035046e5ed88d1172e1b7c08d891d08be09d20acc00f00220d543b8413b822239ec1bc83fe824b088c1d683a702b103a65ed8be304922f7c4688125004200645ec81670116183c162815f01d10496092813a8493001c2f5822309522f6415e85630642057c2da87dc827718c45f38384824b09245ed81b9172e12a45ec8be302ce18c45ef88d116da054412b875b1656136c5e38101027620ec0c489b50dbe17ac3cb8125005626045264125824a27a212bcb5509b509265ec8be500d611b42f5820304ae2f9a015cbd9057a00aa119ca6d0db9087e465820e838708cc5ec41b98c622f9c1a584b30ac61eac4c084b681272f7c0dc8be90126)))) (q (q (ReplayFast.packedGroup 6 0x2f8c5f38b3b01f200a40c98a44815b1b045f440a797c6178c5f48bd903da113a051c1bf0a21026e5ec8be902e22f9a04bc76717b5024e0cf81c3057a005c1f98223139502265f480910bde0f3c23480e8802f005c49f8be702f1020e0f18bde806b39ec4bf401797ce0084011803502e6005c5f48a4f17b501d60ab82e3022900d601a801717d2067c4c880830b26022403a80b90bd6028420c40898b2602245f34083802e2fa401a89910105022611c8af68107022404b8083016a13543658a9681132f9c04482f108462a5c5f283a70126028c2d180a1066a2f92049c3e10fb102265f383a3074e2f9454b8a4717b500d600b8be91322005c5f4803517ce0ce45f24035952e141a00bc19f0bde02442348017014e02841e78408802f2f9c0118469051a024c0568be5074e0bfc010833906ea00d400b819f08d217bc04882ff01360f3c2044017959a10141d181cf07d6067c4c8822305a60d7c21d8089002d02d61f087d8815b293c5ed4093833e2f9c23480910bde088c2c98093051a067c5f38469038602442f7834f127e0dd42e08be506c602b42b88a73016a0f3c20440938126067c2f780a701420f3c204409381260f3c0cf4093816e09142a28549012502de2c98be504b20bfc14540b5812217bc111840b08220fac0498085016e02d4308428d833e11a404885ef079e03a2145caf7163e2c1c27d42598a7a152c2e0424588262bda108c2230f7d067e46a81c317b219e411283fd05462f8450a8601057a09345f3819f03da0c245f48a4f17b508365f2869906f907c61468242834b0b141c44175872209140d2841504b20eaa09fc63117b205d409f41e183c22f6209fc63117b20f3c2f78159027d07860648baa82f32f941d3817880c32f640038060837b18c41c240e197b218c407041a5837a078410641a3837a07c41084073834a068c039852e850f28bc2a74285974218342f9428387e22f820a8c00702a107960f28bd884ff0f1c46f4015800e0b2a009c013002a0f6c1b041eb88fa07aa13ec0c3076504160828be6847b12a411e4277879a2f7a044c08917b1066e1aa819a8327064c5f5426b865a01aa131c3d9075d089e513806a83bf088c028873a83770db45f3416582ca2f9a0d9c36f17cd05a60d98bd882ab126425a83b0826b09240aa406980d20f645f182e904d501a603483cf04ca0d945f14069809a09941b28be2809b089c2218425087e013421a826500d209945ec8bdb0dd22fa45d18b9f17c61b540c78227019a09bc0ef81bb128604d45f4818f174609bc0ef816902ee12c435d416981aa2e7c37482bd04ed04d62ba81890f060af413b406997ca2f645ed8be717d22e8c5cf8be3119a1b540c780cb019a04d45f38b8f00d60af45f2803f11a615cc50d87cb02460bcc1f38068826b2f7c0ef878b16562444537892115921c9c34d8169026903d60c4878311a6055c2f583e301ea0be413185f084ef001c1b989cb05f217d20efcbdf02661e2c5958a21118906ee0c78be3000e09bc28788c50baa0b1437481bb10b504ce4668bdf08361e2c59581df0bda1c9c0c281330bad07ae2b782c30bcd06b606f82b905860efa09ac06b035a2f640ab85eb03d600c427c83e30c12105c09a851d05e622ec15282c30fcd09d60cc8e4e842719540f88397037b06f4109422784ea0f645ec82270da909d6132836517c509ae59d8be284cb0f742f1425d973e0b5a0aac1550d71081e7008bdf000e0c3a102ce0117be001c71d820480d701ac5ec41bd840e01440de407980a22fac318807884b7014403c400980122faa036c06d17d5040e0818bea84af2f8c466881f061909265cd8bea848f014414f424580a209da117c051045d041e0288106847701441f741e180a20782119c051071507c602881f0811b0144046422180a20caa0fec051077907be5be8bea832b01440ca401780a2005a072c05101c907b63ab8bea83d701442e141e9876e2faa0f3c29717d5076e0288246837326545f541b580a2294a0d6c0510c0506a602883c4834301445d2419980a217820b7c0510ddd059e02881fc82ab19445f5413f80a223b209ec051113d04ee028823a82731f545f5411f80a20d9a08dc0510ba503ee028830a81eb01442fd40bd93462faa055c83b17d5024e028857c810b0144172408190722faa03cc2e117d500ee30d874f083e00ec0ea80071c7500b60188be5068215841f3846d00d60af436982d9010a08844ea4009932a0024028802d17ce012c5ef8797127a250c192844e805b2f6c5ec802d17be002421488d10ff22f9c03c805114da23bc036407982e606845cb81da805b00240258be6801301445018be114da2f645ed8a49001229b40288b6504e1002600488d717262ca4016846b17ce14ec57d8231044a00c418f82c50abe265411b400997b62924536807900a2280c5f08bd9172e26541668285005a165c40486b11072132409c8be7071e00c40048b2713720c7c049400997b629b403c8051172e00b4358899510122fdc264875900123e54028833f1fca2e5c53682cd132a165c41c813917b22f6c5f38f1906fe2f9428b8f6b1e0a39ec5248a031c763804102841f165e290c1d286df0a1a00c41c6823717c20a146bc808115f60c7c3ee409397c20b142af8b97046d00260288bdb14da01e44ce80090e22066435882b30126) (q (ReplayFast.packedGroup 6 0x88c4f388211eaa1dac0b783cf1e0612c4257836080772f9c01d8be2808b2f94236803117c2001c2f5820304460f9c04a804507e60ae41618b43022a01fc3058605084206b426a87db05f6016203fcbe50bd62f84111811b0132234c267889480772f6c036804700fe23440578f19000e38ec0238e5117c20e54114806d0446026c5ec8a7314b629c45378fe503f217ac101811b027a39ec118860b1ff20b1412680b101b63e5404e8f95008e2f845ec806d000e17ac10182230b32026c09e8ff91cf63f9478c8e3b1ca20e541148699116622ac1d48d791ad20464372803b074a2cbc38281d916ae02ec00e871b043202dc1a4804081772f8411182c5050102767818327171a02740b48070816301b40238be1000e17ac5ec822311a208c4162824d04060c22057c0af14de29c43fb8bda815f2f6c0e583e117820d3c29f800700da011c5f08bd90f2a0b1404a407f8a7e2f645f0803100c101c64e5806102160074027819d03f600e42b6807f00e102760238be117b201b42f5820304460b1412680eb0b32026c2848f6b116622ac1d481190dca00ec1d28b2f0e0a26f405c83770426273c474871713ce3d543b94017802e084204ac3e700620842036c09b11aa02540368225058e11aa04acbd9057901b60f78be517b211b404d8be3001207bc5f28bd9007e15cc035815f036e23545e0834f008e2f844e4806d0a5d011e04d804714062f8a028c6d917b5011e0238be30f162e7c112822310ce2f6a023cbe300a22f940238b2b166a057c5ec82bd1196011c0288be5013609bc2f5878b1656106445b8095013a01bc00380ae80df01bc54340af81da246204ec4190142240a04acb2b17b21f6437983e1033a0af40af8039017608742f64051808e02540288bda812b2f645ed8be3012a232c38682310f162cac34487f307861a643d6409597ce2f645ed846d17c6232c0238b2b01360e845798095030a051c04e80cd0462011c04a818500022f6404d8be708da2f6c5f18b2b07422bcc0a3809d0daa05240e5818111962cac04d820b13862e8c5cf85991222290c1c789f30e420aaa04ec33915c2316c5038458812b2f8c02383a103960f840d8806b16562bcc5ec8bdb0f16034441681910b7a1e544a781810f6e284c1b4814107a101465f18b2b07ca232c3c58bd90c3a02541a1882d14de0f0c0288698812b2f8c388816c80a3061404a870e808f2f6c023809b132e033c0638be3105e1c245d18132808f001c373809b132e2e7c3c58be3119620bc5da887104460a445ed8709034a053200dc16300361f72021cbe300a205a411e85eb02be23445ec82bd01362cac5e08a6f0832240c45b80a10fee08944e588b1023601bc0588187174200e413480bb0c16086c10e8043008e118c23f829507a2127c3448aab13ee267a039cbe31276026a028c06b0eca2f8c384870d036100f601e87d917b201440af82bd0bd6128c1f08753082e00e40db815f17b20af42f58169094601cc27e8417004a011c10b82ed090a11fc28f407380a200f44c5405183322f840af8bd9057a2f9403582510d3200fc2b981b7028a022c5f38309042a027201ec19917c2057c5ec82bd069e02bc02880ff17c606645f085eb127a231401e8bdf119601ca057cbe500d609442368699007e15cc0db8145011614bc10a809d97be2f6c595878b07a101ce5f081b10f1614fc0898aa909b9017644881b2807b2f9c5ec84a3007901461a7819917c22f642f58be30946017449e894317ce2314028803d17bd01760af82bd0bd62f94035820d08da2f0c01f8573044a06dc45880731395014610f8be280832f6415e809b0a123dac2f58e3b0ee63d5416f83770426273c474871702f6279c29481630036053a01ec0e117c60194003815f068a1a645f280770b1e0aac01e8199069a1ce462d8be102a2000418a8665175e13ac271819d14b60c644628bdb0082061c0b5809d03ee02ba01ec03d01350106003815f057a022c12182af00b900f6003819517c201940af83450d322f9403b82ab057a0d3439c8151054e199402880fd09d6242c020831d007901465ec805104e500f62288bdb05e21ba401e81a6815f2334374828480cb001c05785eb17c62f6415e815f00ca0064010808b1162090c11289d900b901960328bd90d322f9413780af03322f8407084a30bd62f8c07c80c517b62a7c31d405d83322f8402e86b50df9031613788c512861f62057c065000e2f6415e80af044a05c4062824f11be180450a417180ca2f6400380af044a237c50a81710c02181a0b8c06517b2001c34c8be517c602bc17480ab044a02044da8be11392237c50a87d90a1e180407c818b094d02be03288df089d01960038bd9057a057c5f4809b01221bec2fe8469018a02bc1218be10d5601943eb80690cf903e65ec83e10ea6067420b40e9832e00aa062c62b17b102e61bd82350a1220da05bcbe11ca21e9a05ac33d07962b8a056c17f00ee1cc2051cbd907c2242a04dcbe30146001c5ef809b015a2f6c3b28709036102b6051800717be030c06288a717b5029e49282128147028c5f483cf17b205fc03b81af0d82060a051c0a717b22fa404882bd015a2f8c0af81ed08d206bc1548303016a2f8437d8447000e228c5ef83f30146033426d8bda816b2fa40538bd905520c0c04887d717c607b415e8bd908d2) (ReplayFast.packedGroup 6 0x324253814b09f20c4c0ab843506661b5201fc5eb006900de01a804f00322f640e18077057a057c2f58017002a2f7c5f2803f07ae15cc5c78ae71142061c1808b6709ea029401b8be6809f013c00a8be4809f013c00b8bde809f2f6c02e804f00b21c4c147405d8d322f6202ccb0b056a23e43ec404f97ce013c5ec8be117b61c44049404f802a00c45ec40478a1217da021c4a3019601a419981da808323341128b328033005404d80410c0200645f080430bd60102021c8df01e500665ec806b057a022c5f28021003209444ea844701961f7a020cbd917ca11b45ec806b057a022c5f2815f0d5603c201cc209056e03bc20e81f4806b00545f2801717be026c5ec80090d31005604d826f002900ce2848b94802b00540198be101822314063863b17b500ce00a803317b2005c5ef80070bd6080c111818d057a057c0b489c913962f9c030834d00360074027803911a618b408d810b025e09542c681d10afe24d2019c015013602f4055844e803f022c0f84015802e2f7c0038e3b040e081404d8bd9002a1f645848b111fca01940eb8699008e3fe415e815f09323c0c31f801f14062f847288395077614a47aa8b3716ae00cc7ca803503a6005c5ef800701362f647b5850911be0b1c1fc8129154900ce04d819f0e2a0a6200fc017002a1f6458881d7040a2f7c0038e3b09322f6458480470bd6057c051803307c201dc5b388d30ea6028415e806f179202b47aa86991e060d6431981d3040e18fc320821117c2089451e81ff00ca3fe46f6801f09b22f6a00fce7b1c9e2f84112801717be001c71d8e0101363e5400f80c302fa2f6a00fc63b1af6283457c88910a8206ec11f8289025a08ea00acbe717b2005c5ef834d0086007c59a89b5128601745ed817d127e39ec00b820517be001c71d8e01069e2bac31686271af2044424c8b2f02aa026c2848f6b0446316c2c9818f1e322f9c7ca8bd90bd6080c02080b70692041400a801717be001c5ec82230bd601645ef80070bd62f6412f8b4302bd016608d88d300ed00560f0818311a62ebc08d8605002a026c2848f19002e2f7c0038e3b1cf60814700811102aa126459780b706923dac08281991ff217ac5ec820304462f9c806900f07da121c56f80591eaa024423482fd0c221024206847f01520e7202cce0102222f7c0038e3b016e081424c8b2f013614247b580bf0e2e08ec05a876b1e060f5a00ac07100da2f6400b8bdf000e17ac101871b1cf638040888e3b0446010405b81991ff2081424c8b2f013614247b5877d024e28ac38e8d690e66201c00a805915d21c5c11d80b51eaa1dca036c01717be001c2f5822302362e845ec82030e36026c2848e7b040a38ec7008d79022212645978041016e0d247b581051ca206647fc83951f2a01b4491807317b2005c5ef800704461dca039cf55017e1c5c474823b04ce04b410981b3139e22447f289ff1ad20792038c3b90cde1a3460a861080db098c3518f551e0607f202ec043002e2f7c5ec801f0c4e18b45f3894317b605f40038223057a01c202cc349000e088c73d8e3b017e05947aa85390bde0102021c9430532026a00fc94301360a645f38bd9002e2f7c1a689b5031e0a9c04d8be7127e14247b58e7b1f2a2cd44a1801717be001c71d82051c022f6c6bc817d022206540aa8ff9194a2f6400f8f55008624fc03f80971751010e00b8bdf000e2f643ec873d00860f8458480a3045600cc0568b66803f0164111801f128605f45ed401f9cf6005c5ef800704563c646528e3b040a2f643ec873d07c22c2405181d70d320d647f28033093212d47818b67165e08bc056809d01ae035400f878d020d016600b8bd9194a010c5ef87290035011e5ec83e116220672021c01717be001c5ec87d90e7a028c01980770369010600387bb119a25145d3829103b900ee15381b48037001c03b834d0341005e00b8be301362f6c345806b16562cd400b806b013609bc5ed8b2b116e229a00bc06d008e2f845ec82230bd6080c00b89c906122f9a00bc03b1bfe011c6bc839b026210f45f083951ca238ec2948b3703b201b400b8e7b016e19045ed81991ff23e545ec85eb0406088c595809b1ed6006c2848be704ee1a7419e804117b2011c5f0806d0bd6080c5ed803b1656005c5f1801b04ee1a745888599013614247b58dff1af20e6c098843d072a394471d8529166e076473d80b70c8223440cc8ff91f2a185c59a83291e3235a438489970dca3f941a4810503ca08c41d28377112222ac45981650e0a029a020c07f1eaa0b7c78c834900b21c5c4748267008208cc4488d690cbd010604d85091ed639ec7ca839517b20d2402c871711d235a411081e500ba04b200dc03b1af20e6c0238e511c7614a46ff8ded141a2f841ca8131166e01b400b8e7b016e17ac1118bd91e320d243b98f5501ce2f9c00d89c9087a076432081991ff23e5404d8f6b0a1202e438b8043192608ec194812d1fca06cc039804080872f6c036803b00862f9a039c8550a71005e5ed806d008e2f845ec8be317ce1c44449801700e600c200bc01717b102767f2809b0a122d5c16f83771e322f9c3b581d3045e1c5c06b88e9016a088204cc0b703f9004e5f2833908da004c0f5822311a606d407d82a70c16045413c81f3024606ac06f80d910b501fe5ec8be702de2ea425882c880b3))) (q (ReplayFast.packedGroup 6 0xbe00285e2804f001409c4023800a11aa010c00517dd007600281c8803700141744019800a02aa00ac00511bd004e00280808017212c002c00b000a2f8c00a8be717b2007419c8bbe8017009c00d80cd00422f8c0028be717b200745ed833908da00642f5801318b618b431387670046066401f833317c22f7c01c86d50582055c42d83e301b209e40058122804700842f5801b0026316c5ec80cb0192234c5f1801d000a00dc5f38bdb0ece021401380cd1eaa35e42188e3b03aa145c7ca809b1cf63fe400b801517be3804782811109323c640aa8b2f137a279c0238023058235a401780210bd62f9c00e833917b202542768054805f393c0a9876b15b20a24096823a80170ed40054013800a2f8c00a80210bd62f640658be7003a0ce45f18005006e005c5ef801317c62f6406480cb17b601a402081b48027004c5f0402780363d545f18005006e2f9c5ec801d1af210c40108e3b03aa145c7ca8019013639ec7f280271ff2005c00a8e011e0a00c408882ad154a1264597867b1ed61424019402797b2032c06488d30bd62f9c00e833917c6001400c819903822f840348043066610e436a8b1502ae021427c87f10a16140c013401b80363d54017403385be0ddc10989cf11d200cc4f38f19137900be7f28d69000a026c2848f6b17c600dc5f38bd9003a35e421880211c76075428b8f95003239ec00b801517be380478280311e3204441568aa50c86126416f8b2f06ee26f44f3803311d2090404681a3025a0e5c56c89cf0ed63fe413a815280472f8c0028d79002e00547008f0502223c64011401b800a2f645f3801d06722f8c01b8f5508da006c62d845905e200ba01cc03d17bd00be78c800501362f6400e8be3006e00547828d79002e38040888bdf14b62f6c01189c312421a6415a8a0903f200e2011c005013614247b5801d055a39ec0108e3b17c600dc5f38d790862075424c8b2f0cf60b7c28b809917c1006e5ec8be7003a0ce45f18005006e00845ed846d0136115c48d827f08aa0f6c0118005002e2f7c5f38bd90035008e5f088cd0dd22e7c5d1804f05ae02cc112882d118a0cbc0c580f50561004e022856b002500860028be3002a01aa00ec00517c600545f2400b97c60fa4147870d0e120d42002c00500422604123400589522f9c5ed834b00462fa401086310dda0014035800b048d00160028bdb17c60d2c0118be90c621bb45ef88d1165600845ec82230bd6059c1238b8907b60f6403a835b0daa1f2448d827715150016318834b0ab200840028bd9183e118c238801d00462fa45ec846d17ca0d2c31886ed17b600840058246803b088c0ef85eb02ce091c30581f307b62fd408a803b057200bc108400b8016063c00e400b97c609bc5ef88d100422a3c3448bdf09522cac0728be913022f8c09b83df02ee002c3e182a680470394010cbe700422f7c0de402197c22e7c010802317c62f6c5f086e9122201b2010c04d17c62ed4010802317c22f64041805303360124153818f0a1e0f0c5ed404980922f6a026cbe70c622f945a0898100a101265f1827d17c21ba45f3834b0c62008401188cb17b2293404780490c62089412d404988be09ec141831b01ba04940a181470d0e15740868109019a0a74043859c804318c45f483cf00422e8408f402197d22f9c1a583cf17b218c45ed8a4d17c22f8c3c5802100be0e1a011c1bd17cd00861e7863117c62f640ac813f02762e840d340058bd600142548432803b2f7c5f188d1095218c41a58bd9079e0f6c1ec8981054e2fa40b086d503161e7c345859300a60b6c287400b845a286a002cbe7069601645ef800517c62f6c468805705e201cc024863117ce3dac00e802300b6058c03283cf1eaa3c6402e8f031cf601646bc839b1bfe101c0308e3b09322cbc4de89e70e2e00840058327171a0b7c7ca88e904ce2f6c02b8c7505e22f941a583cf1ad21d045f489f511e2038c6bc839b17b63d545698dff17c609bc0368071173e2f7c5f188d1079e2fa41ec8265009a1e2c1e188c5050e04844384071803a008c02d81631cf635e42038499165e26f44f3871711d2394405b876b016a094c0f2889114fa19ac130815b00e205d2039c07700ba2f945f1805900ca0f3c0398be880ef062452d88e505ea0732039cbdb17be1a1c4688b2b04de12040fc810080e306647fc406d97be23445f0832307862312030cbe300ca0f3c5f48bdb0d160994113805d17ca01645ef8005066209ac137850f136a126c0c4405780ca0f3c02e805917be2f8c5ed88d117d209945f2800500c201b402b863106b5015e3af8a5b04de1b6c02b81f880db2cac5ef4061833201640308bde80cb01645ef8bd917ce01241a5863108a20bc4123806197b62f8c5ec8be1176a2e7c37482dd0112264c12e405180a2089403c405d97ce2f64011802104da0c0429a4059837a2f9a027cbdb17c21ba446689c3153e2e7c35a8921123e04ac0fc8b91023900fe00c803f17b22f9c00a8030807f105c01f8bd900322f9c027805902ba05ac100805d05f612e401a405d82ba2f9c19c8bd917b6032c06484a7019a1a6423680070daa063c01a8199162a2f8408d81a9008623343048627087208c414787d305da20f402980d902460ed4361405997ce0ce45ec80cb0192129c00c8313087210d419981db0069013e5f383390196) (q (ReplayFast.packedGroup 4 0x54300803c8003002c00c800500222fa45ed800717be23440188b2b0002180402a8045009a1c343c08a210202034a000c00f17b2001c5ef80170696006c595800500222fa4018800b044a2724009801902be0af40168bdb0c0e0d1c015873f08660034362806f00fa00040018a4d16c2010c3c087628017001c5ef8bdb092e2344107800500222fa45ed8709006500160058bdb000e2f7c468820f0e1a1c240108795007200144288036800b001407b401b8036014c5f4401b802200fc5ed400797c600d400e8be9008e003c003801d17d2010400f8bd917c600745f4804b00820d34003801500aa08dc00d80e8803f005400f401d800e004200dcbd914e600ec033854c80232f640e2800f97b62f840088bd901222f8c01387090e1a033423488cd003601242fe800f003a0d5c12b802f004600a4349840300c6027c0c3804f17cd00465f48be1002a003e5f18051004d00360af886280132f64006800f002200243e4401f97b2057c15e89c9003e089450e4009800a002201ac0050069015600282c680a700140044051800a04d2027c005020501360028116809300141244047800a0cfa022c00504e1010e0028298808300145368bea807f00143f7403d800a285201dc00503d100e60028580806f00140f34033800a043a018c0050371) (ReplayFast.packedGroup 2 0xbe717c6003c5ec800717be005c002801117d2002400084ab0a9a111c0018606800300040058003800a00440018be88017003c5ec801b000a00445f48047000e2f7c00b862f001608944e4815f057a14042b1824b0c0e00ac39f8433001a042c362854700de01ec01281c68007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000804000000004001000000000000020084000000420200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000804000000004001000000000000020084000000420200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000804000000004001000000000000020084000000420200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 58, 86, 91, 101, 156, 170, 206, 215, 231, 235, 250] 0x400088000804000000004001000000000000020084000000420200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)

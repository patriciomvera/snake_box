import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c619c31823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141b9)) (.fork (leaf 0xc217c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1131c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10218428821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1111e9)) (.fork (leaf 0x15226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c436869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x73066)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e841) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee15c1b817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1181f7)) (.fork (leaf 0x1422744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x1c22844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10aa13) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1cc32835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239464869)) (.fork (leaf 0x18628c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1101ef)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb255d2b8)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc59837)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda19431825) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0xd219c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d21e434865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1962ac45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf616c2984b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x20220438841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1131a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11018f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b837)) (.fork (leaf 0x102159) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3945686d)) (.fork (leaf 0x16224447889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c434831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0x13224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1121ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043e879) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19422825) (leaf 0x128820))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x117197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x72064)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1101e9)) (.fork (leaf 0x19224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x16e2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc217c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10f1c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11a804)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc061808ae086232dac20840f581ea0592187c1bf04ad0c263a38a12860f04443bb4305924605920c9c19315c90c0e3ca8b970f2d0c063598b8f0d610bce43b82cc85e31ddc5cb877485cb051c0b542e186c2105a157c2af15d90b7e57582dd16ae0cc216ec33515d50b6e38e8aee85b30b9c17081628117022c3288aec85af2b94099851901c50b560b887d30e1e1c1a169c133096d0b4657987d3151229b2167c1710e1e1d3438342cd834e0982165c3e307be059a160c18d15c90ae635b8ae0856f15f42a142ad92d20ab215ac42708220ac61be837f02c50abe0a08947055b25b40b542a98d762b82075c0eb01da059a153c57f013e081a151cb470fe10a7e2bf8542853b150c1bd837902c50a6e1088b350419050657689430282251a14cc36d06d2058a14bc2eb03f50a5619d834102cd0a4e7c78f9e83b307646e3429183b23712147c1d91b850a1e0ec8dc084db07646df41838306338a133c18319c109460c18cde849f060c66e424b8306336a0dcc1b919a909260dc8cd2848f06e466842458372333a121c1b91999072e0e58cb88483072c65b423f839632d211ec1cb196508ee0e58cb0846f002c65441d583aa315a119c1d518a908c60ea8c52845f075462841b7836e30da0e6c1cd184d08b60e68c24839f073c60c4195839e305a0c3cc09030e06545fd422b830e2fda112cadf0e51088e56f866a844322e45774203951219343f841ff95c6028422980de83fb2484224840e83f7108420841f995ca1e7c5c3879c83ef0dd40b141f395d6145c0f6c2c7065907ae3d187150ef9078e37686ef15fd07860708ae283b336ec0008dbc81c70624572402995c6037c01480e283af26cc4da816483a31df45c0877a811b30bc618864f011a2bb20e5ccad02e232ba0dcccc9199604de09b8af083533394673818b82ae1d24572418399ae05d466c41819932325c6368b2b18dd002e62d800b03a607546498181188e315c633800b03aa06dc6498181192a31ec63e8c6d18de318c62a81d7188906066428c83187a2c9c61f400b83b207840ea8c5903a6312c0e88c3b039a30b40e58183031606a40dc818100163e747cd8bbc8017002c5e5418183022f620dcc1b917c506a60d48bf08317062c6004183830630420e5c1cb183d078662d8c6a83b307540e981b718fe32046368c6f18b6319c62b8c4903af30dc6178b1f1861061e0c38be502da2f9a0c3c18717d107566268173189d074e0db81d1187106de0e981d5036e06540c38c0b181a30145fc8bfb17ea2fa40648be683ab073c60d41d3839a30a20e8c1d1039e072c60e41d1839a30aa0e7cc13000630520e6cc2102de308a0e5c183036e303a0c1c18b03062ffa0c5c1a903162fba0d4c1b903522f820dcc1b903963e6c7cc8bba8397002c5e441b983022f5a0dbc183032a2ff20c1c18b03062fb20c5c1a903162f7a0d4c1a9036e3e647cb8bb8836f002c5e341a983022f520cac183030e2faa0c1c18b03062f720c5c18b032a3e5c7ca8bb6832b002c5e2418b83022f4a0c3c18317b6061c0c58f931f222eca0c5c00b1781061e0c08bce8307060c0c38f951f262ed20c3c00b1785060e5e8818195ba2f32005cad9177d00260048b7f001505f60048b7d001505ee0048b7b001505e60048b79001505de0048b710015001e0048b4d001500160028b0f000d05d60028b0d000d05ce0028b0b000d000e0028b09000d00060008b07000505c60008b05000505be0008b03000505b60008b01000505ae56f8adb15f5059e56e8ad915f1059656d8adf15ed058e56c8add15e90586563800a82bf2acc005414d9562002a0a5caaf0015052651f800a828f236c003414591b2001a0a1c8d5000d05064698006827f233c003413d919a001a09dc8cb000d04e64568002826b22a4001412d9146000a092c89d0015048e39e800682431cec003411f8e72001a08ec737000d046e39a800682331ccc00341178e62001a08ac72f000d044e381800282231bfc001410f8d06001a085c681000d042633f8006820319f400340ff8cf6001a07ec677000d03ee33a800681ef19cc00340f58c72000a073c62f000d0376315800681b318a400340d78c4e001a06ac621000d034e30f8006819f17d400140cd8be6000a065c5eb000503262f38002818b001c2f280048187001c2f180048183001c2f08004817f001c2ef8004817b001c2ee80048173001c2ed8004816f000c2ec8000816b000c2eb80008167000c2ea80008163000c2e98000815f000c2e88000815b000c2e78000815716d400440a98b260022053c5910011028e2998008812714c4004409188be0022047c2dd0009020e16d800480fb0b5c002407985a2001203bc2cf000901d6166800480e30b2c002406f85360002036c291001101ae0a5800480d305240024067828e0012032c13f0009018e09e800480c304ec002405f8172001202ec0b70009016e056800480b302ac00240578152001202ac06f0001014e0368000807701ac002403980c60012016c05f000900ae02e80048053016c002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b822a4c16d005d063e0c78ae48a8b12e457844c189822bc225fc4bf15e112f625e8af08a8305c4383432f865e2baa18ec31d15d114fe4e28aee8a7b271c577453b93922bba0bec17d15890cde19b8aea865b0cb4575453994de2bca29bca7315e514d65358af28a6726fc577453194ea2bca297ca7115e514b65368af281bf037c57145238a8a2bca28dc6d515c514460b7863a8a1b1b64571450b8d9e2b8a284c6d715c513563688ae2899f1b4c571423f80121702118c4cf09aa2bf201bc03715d1073e11f82311942328c64c8c97030214241188ca10302325c64c8ca30dca32146448c7318b6073a284cae101e6320c6448c7318b6073a118c2310a12142c1188c5b039e31d462e822f093602241168195095208ac5f98b1317e9142e1188c6f18e6316c0e7450998da31cc62d81ce877339fc1dc8e8085eb0bd417d816283732bc42c38af1026606e2282cae110c2193415c44ff9a2a1eac68b44f792f6260457f44a98952301a119c2331ec513d61198f60846308c46474089811230ca24dc49b188112d617582ef05c612d450344f381420a24103418d83620632278cf3d1e7e149c57844ef8a42144457e44ed9c5e0d0c718418d82de0db40c644eb9aca209c6b344e99cfe25bc74044e7800a059a272cda104fe367a271cd731aea35946b38d5916923542270c97d15fd137e16384c089a704cc25f44cd809a185c57144cb94361242264caed06c210841cd44c78b4a098a0c8c19115c913161b08414898710545ae840e88872bac171844d088512ee517804f140d12d65178aea896725ac4b38afe8963245c48d82b7856e2bca257c587040d12b610a820e89571d343a98164887307240e3816287fb1994367437d86fa2bca1f0c3fd12de2bb21eec6130c2a0cce1998aea846f1d843b18164839712ec57841b98a4a10e20dbc16d0bed060e3ae875702c902361f083dd15f9002e25584ad030606e40e68cc70396002c62d808d18c608dc0c08c76801708dc0c081b718f632440058caa895b06a467844ab99e63402120c1a919dd073612084ab046232440e681b718f912ae6538231191a320c6428ca519322cb464b4231839a31e462d81cf830e317a0e6c187011a31920c3c231095612b40e681cf0952061a256c089186912ae24d8c42895312ac2548ae31806185c60244ab95d612ac2548ae3180a185460144ab95ca30140288c028953300c0268c04894f36b40038dae8947379c0028de889432ba46fa82ef1bed127e24f8ae31d76115c75c449f9d720dfc75d442b95de3ccc5118f3484672bbc7af842b1eb907567bf817d1f01074e7c380091f1106de0468c6903aa126c0e98c46811b08cc0468089036d023624d8c44811330bc0468ae1011230c224ecddb15e20b246ec449b987a029461f4499992e326437c86f702d5063603f807283132bb41b182a507350186572818900c2063224bc16b02e6059a24ac5fd0efd124e55a8a1d141112465078ba71411123e32387f0891b26a4245ca1b141912262198470890f1a242fd85f6828b247c321863a827f2bbc57588b7139204fc0a288fe890b04dc0528811040d120e571841f09031a1c344816486bb0d74574447995da19243448945025a0592238c8e1082111be78884d31e25039e5728799022a039c0b5446d95da11ac5d4894882172bbc4e28ba3138d03f657180fd02161b42235c94115d9045657283c3022a1e62234c35f06aa059a233cae5111e1c941e144658b0e1184231c3db0132059a230c12b07cd117e73f8e810722260c576422595ca0f0c3cc8137022a089222ecaf314d62ea453941f786e207da22dc42b15dd11662a48af288ab2224367444395d60a540b3804105bd11061e7807707a910e616384b6886f26ac4d681648867109c574443195d6114c217c047065910ae543855f15e5107e57186d301ee103636f816a8817113420944098b52104a203c5030a0e2bf2202c6b915c103460758167006a0342201c1bb02b616a413d8256880304c410343ff835601ca027c8dd11be0592026c04f009a2b921fdcaeb06660cdc58b837f15c50fe657689471746252207bcae30da603dc36743f792862bb21f6c9c115dd0f9e10b820e87b7081c1068063079b08640b343cb94362bba1e3c2ad07a20f164bf898502d50f0e3ca8ae4809f013c30c8aea877b0afc1f783d087771efc3dd8afe875b145c1d643b992ee25cc0b543b595c219241c78aec86630cc457543b19a3634ba1d7cd65043a359a018c03115d10eb6163833881cb039457143a98e222bba1d3c94b15d90c1e37087b71141064e572819316660b02089c113060d0e963a583a38e221c1a1d0cf4702f23d22179c86310ee0bcc1cfcb4304b10e7607e82e4861f09e418743919cfe0f9474040e195c62c8c070438f88262d9c207438b9ca6399a1c4cec702ee3b221c1cf6907050e1e1b9840e870b11cc2a1417b82f63dca1c1c17b1ee10dfe4cf845515d50df62a68b410a850dee12d8b3f04ad0da63bc811b0eed0d3e3a88abd141d0d264cf861306350cd6343863a86571574194c1ad0a910c9e2ae8548864b28345d88a0a86471e943d48afe82f73db40bd8f6e86370c6c571431995c6184c18c43218fca1f8c0b24305924a0c1218fcab915990c6e3678b8f0da10c6657188890d161b3a18bc10f02d50c563f087dd02c9)) (q (ReplayFast.packedGroup 6 0x194e3ac875502c9194605280a10a15193e45988c30ad5191e5728a290f52163a322c27904c504ee2b385530276039a320c74f0e96059223fc9b715e611fc578463f93520df42bd8af087cf0dd41f3463d8eb628bc50341098432026410540fb81f6042428d463b95c2192436e82b8828714f40a183ec8c73217c0cec75110b1065e0cb819d059518de542852c8c6b2c841cc4211841e2ca410846338ea2286c50942a1858a0a82195c32b15e518c6579857f0a8607140e181628c5f11f423d81628c5b112420d43e7813e01ec1f3462b8ea2132a314caf3150626a429642ff85fa0bfc0b14627935e26c40b24625918e15aa311ce8d1d1e0e4473986219caa397a1a1c34315d1187e5788587026212da2e8cf150935173e7758f00850f3b6c75782868b9b3a1474c45cb885639d22e4ce5b1ce9171e72d8e6e8b8b38d472545c3845a387a2e0ce091c3d129e7048e248943129c25045bf9ad635fa2decd6b1b0916ee1aa8d548b7334fc6aa44e59a7e356a125c24b1a5d138667b8d0e835306a468444a399ee342224fc49d1e2e174477f449d892e17447814497893a125c2e78edc893b127c7764497892e0a1c2e68eb0892f120c2e58e9a890711e42e48e8688f310ac2e38e70885710ac2e28e5c885709b42e18e4c84db09142728e36848b08b42518e20845b10ac116824504da3742215c49d1c1508b61d2822d0b82365a1d2c3a10b7e36021d0c35f0b7a35b21afc3550b76355a1aac3550b7235021aac24b09c234c216cc0c3018203f4571841f0d0e120c09a84788497090c1258d1c848706a41218d0a835308ec0d48cf8805f003c006816d008e0b64017430790da001c183433586be242c4898355092d05be492864102de1f543308334852705c44d887e30749099e51e872c830f061c1334195830e32240ca842b193d08ee0c3823b0526322a119c3a10465175e2eb82328bb70e842ed461d8bae176a30dcf0d1e4518667878f208c2f3c3479046119dc63be2301cee31ded180675282908bff39f474945f79cf63a4a2face7d1d2117ce73d8e908be3394c73445ef9c5639022f6ce2d1c8117ae7168e428bd3094470a41d99b1607622f3cd8d03b117966b18d768bc735846bb45e19ac635e22efcd371a95002e0058d2684cf322411d418784ce061c630426798ba31d20e9cf7703a509267ba81d284833ddc7bd422b9eea3dea0e6c1cd1a21002e0e6800b1a25073e1158cfa839b177c12082670492073c0e68cc48bbf08ac67f45dd845633f20e9cf7903a505ee7b5817a84673d6c11945db9eb208ca27acf5709e917667aa84f487433cc41d045d79e5e0e82254cf2d0951175679584a889373ca424d45d39e4e126a2e8cee9093f173c76c42919d6e0a42147ceb5051d0e267598389093e3b021c4c3891d9d173e2e685cf1d5a127c75e45cf87123b2a2e6ce970b973a0c2e4ce6d0b8f39642e2ce490b8738cc272ce1d0947127470342519bae0942127cdd5049d091e6e982468943373c122449d84da12842518dcd093a3772251c4a31bd512862508df883b336740ec423d9b3608f2117cd99045d129e6ca822c84db170413684a71b2613946d144a7894e36c22e0cd7d0b7f35a42decd530b7734f42dccd2d09c33464125cd07048706a467a423b993a06520d4c42b0352092c1218cbf193608ea0d4c1a919d110ae643829398ba31c2044cbf5011107565f9808883a70a4c0e981d51f09074e0e98f8c85270a4c21581d51f0510ae0e98f8a87430e847a2842b1e750e861d08f4e895312a47a1842b1e7112a61d08f4c8937126c7a0842b1e6d126e1d08f4a85230a4424f8ec485230e24769428f851e127c761428f87123b42143c287093e3afa143c3891d9909461288287093a3792143c4a31be509462508e00849f093c128849d1bc509462518df0849f12846ff4247848e093c24e8de0849f128c6f74247894237f2122c245048e12746ef4247894637b2122c4a11bf507660ec824509ca36aa122c4a71b7108f6148823d09ca36a211ec4a71b6d08be147822f09ca369a117c4a71b6908b6143822d09ca3692116c4a71b6508ae1158251039e330c123422b835233b20cac195049e091411e8cc0832b06a46754089845e126c044822d032a08ac25444878bfe00dc57044579d5610a4754437f86fe115c57143b5876a0c021ffc4ab009e05943078486853b2bcc2bd829c813705bc04d83fe88bf39fc740845f09c116de0b7863f0c7516d61bb8449098516ce21084c489bf2bc42bd84de8b631244507852715d512563d3849480e705bc04d8072828b05bc0a245ab82de1a1c0a2459982da121a1d1c1710745165e0b7809f00e50f9e0b783fe863f049c1f3400980120c7a2cac37f070d164e0b7833486930d2457142cd84d20b321ebc3d516b20f5a2c8cae10d6a2e24154454b84b22cdc12e45478c9605cc41d89810d090396579854b16de151a070c0e101c902ee0b980ba8b1f1e6457245818f3e2b922a1c54315e512de25b8af08adf1e6c572456d8f3a2b921c9c39315d915ae00088ae8ad3270c577456791fa2baa2b2c6b315c1158e3588ae08ac305cc342455f928a2bb2150c0010541088e05282228ab7251c5764559800618c22abc177134d154e4808aea872b0e545764397872e2bb21cdc39b15d90e661cc8aec8a9b05bc03940c7818e) (q (ReplayFast.packedGroup 6 0x10062c38400901735943c78d66813b02742a648078f423bca402c51f01c5200e5a78396900319240b547f595e2146425b47f395e2146425f44db89b62bc23f7c02b02cd1fb632187eb916a0592159c2b315d105de0bb8afe8ad315a457747e981420f52020c04101c11f9e384800302cd15a62b48b930a751f7e00183ef02cd04be09784b6874f2bb445a8a83074d1f0e1078b230415063e572818f162a06420f0c27f1106028410341398512038a02bc1e100ae037a07ac0cd027203d23dfce191c7638142e046cd95ca2204366463588a60d8e05083ce83130d8c15286350311103636e840c8f7b2b8c2678b8b0a111ede30984ce8f6b03bc0788afc8f67023c0b344cd8e36286c3bb405180a213345754705830208ec3828c828f63169431447af82ea05aa262c2e116c21312110caed1512088237ec2b315d1157e57686fd0abd19fe0ea867e8baf07542eb449d88ae13c404484d5090e1272300c4570c010a1e2788457050d17460ea85d08ba707542e94497890e13c422b808909aa125c783438988ae0e222eec4870bb9128626a84a0845b121c26a8089045a3892123c4d5048d0e86243808907423612127c4d5049d17a626a85e8839f121c0e741cd890e0732215c08909aa121c2158e6e848b121c26a80890489170e044848709aa170a2ddc487011216ea1afc48701120d7a23cc08909aa121c23c426d8112121c26a826d1c9506a6044848703510e96243808907491eb60448487074235fa125c4870112092a121c4870112090a11dc487011208ea0c0c487011206021aac48701120d546ad45df8016177a2e5c48709aa02242e5461d83aa1872119c1d50465176e0ea85da8953075425445d583aa1752308c4f10c21180e2788602851f115c147429188ae3a9c14847ab89e23b7a3d0c4f11dc1113e346868f02c90a362c18515089e0a342cf823e8f3f21843c4479d829e054c0b1479b95e21e66099820e8f2f056c0ae81628f2b0ebc6b94793942a286457f479195c602fc303841e8eeb12542fe87a70ee91e3e41e883902d51e36222840e8f1322243ad885885930b245784787923a247c0b2477f8efe1dd65c98778866b38bc19a8e3087e309fc447820c87d30fa41f88afc806b2ba41a0803506391dce2d88af08ee316bc55e854a8edf0ba417681628edb2bcc3ed8a9f0a69131621184c48ecf09a42a5432995e615fc1944763957a18f2372cc990dca325a3aecaed1cae0e440c347598b0e04cc10442db8b520a5a100c2db0e3608023aacae5111216023a7c62702ca22d44e547498c4e1bc40b2473f82aa09e412f473d9e3e3bf4782473b8bf621bc3bb47399e221c2478947378112121c12183b1049613fc682433d867a0cfc57e4735852a0af419b473395ca09e4099819083831f440e0827904c11cc67018e0c85c3108c170472f9c7238ec2768e030b811c760bd85d907061c72396c5af0b4a1172395c2690b4a152a394c4dd15e11c9e1758719884e0c4618884128de32bbc5418681916a0fb2005c48719e61c6400544f19daa11fc76b448799760b6c65e41d589e22bac5788f3f0d021bc2044c089090e075226ac4d515d1115e22b8ae88e3f10d4570471d9efa074a38cc1cf03991c5628b85008e172bc4163803d8a2e12da018c03d00621522384c9db13b205aa383c15502ae2822294c5290a322842382cc9901e6325a381c2c7088a0f62380caf3153e1a5a37fc6e10dc62bfa110caed044219341fb46fd97120e9a37dcae302d6182420f413b95d62b945178613030604ea37ccae30dba196428d46f58a321402379c65f0b251bc65178ae48ddf0554376c28106f5159e5758a2f0c26159a375cae500922b94292813302a6038a0ebc16503061c7c0eb44358dd610d457446eb93162bb2374cae30cca0c6a181c30315c91b9e37486e715fd1b6617b86d7888a103a36acae50f461c8c2c046d3896e12fc15f806902cd07e657287a30e4607e2368c57d0a9d035e13c80d68d9f1e8c0b546cd8f4a163a0d1cd150346345a365cd651062359a0cac4ff1a0a128a0c3ce5f1ce63a220c0c18703020652363c2ed05d206c2361ce390d7f383471146bd9a2a1ee468b46bb90de080a35cca0513fe14b235bcf1113b63c4a350ce7f07ea3a020ebc1d70d41072e57881cb16ae12fa35aceef1e091ace05080de8d6308ac12446af9a2a1ed468b46ad9a76350a352c4ab0d490f166b288331acd043e73f83c51d0103fe08780ff0ab504061d3810107ed1aae16284b68d5314a457241b1835e06c40b146a78b162bc2352c7090a811a5e2978bb10a71043640f8696818f184c571408b8116193406341079932325c083810d02cd1a8e2a081648d3b1a7457146a182ca1c2c2a0469d8502037a34bc82515fd1a5673b8e8c89ab37241598dca81af055412b40d381ae034c26a46918eee03643be468789562822342cef30d073c2478e43e187c2059a340cf3d0a523cfa33fc61d0baa05ec2ec822b0706092233ec82302d519ee13d8ae28cf310545af84108cef1d043a281648ceb0fb408e853a8ce72b8c36e865b0a3519c62ae85228acb2b84326886f0ac9199e43186668cdf161c09984f28cd724444878afe856708841598aec8cd3082c598820c8ccf1d0c42c465d82b605740fb432b95e615fc195465595062bcc22d81ad08b1049e10b81270421) (ReplayFast.packedGroup 6 0x1042308cf051d12244a11dcc5b0c2224dc3828c6d047524de2138936928f11245714945900e3c224a1c5bf09412506032806b042124fe2e385cc927b35941138d66927716a406b4939889a104a49bc44d082d1bde1bb89170dee105a49acc5b15c6320c37282429267316c11d8704919f35146ac88ce917f028445f492f8d52389a1e7c163013e0f3a496c7cd0f9e059211dc23b03021b9464248ff888a23fa494c1550c891fb6576855f0fda0fe2493c26f108a0962490c5a510ed04be578862f058e04ba3b0c7610a81228620e88a08f5f0fbc4bf87ae86c7161c1b14635858e161c31a44699c5e11a4718491b845e35bc6c1474b9c5e1d2c718406780ce059a489c83f1ddd24461e78b6507a1243e3ae883e92132bb43268908845f1e8411744a18f42128211ec7a10479179e3d085e683b31e840ec42458f4209122e1c7a10b8509b63d0826c92132bb454483f6837710040dd47af8f5e059a483cab515721bfa238cae906d61084238490584f2095a2a4c0450a91137e57882c709be019425b49038286048c0b5405b87b2016c1e749018af6162429b48ff88420d8420d48fd95e62a2448b85388d3b2b8c025869c91e31a2c430885891db02dc0598ae50c26229a471c9ad10c923862748e6a8d5b35cc27184eb0d59236e4d6862a91b315ec57848d789b61ca40b3485595ca182c42a48d59a2a1f0468b48d395ca184c444811491a338bc4898e30919f0ebc6b747e78e521f9a083c691020e1df234cc69b0d321dfa466c60b0f4e163a460c8c115d9232e002816a91931b3c38d81d08fcf136c3f3406384f608340318206918b2bc401e851700ca1302461c0a50415230640082ae91472bb44b488a2917f09ec103403d807a2bc23a0c0af01661d0438887250d4522f64d883a29073025441c47f595e204cc3fa46578436085457e430f82ae0c3a2dbc6570b6d1f0e10b812b0f851dce28b877286672bac19b8b17066522ee3e987d502c922e6575852500960cb2459caf10a4a0b4a31dcae504f2055416b440595c210145c0863a9163028422483ce8f4336441378d8e839b1e840e688af1a1907360e68d22915f345468b8d051676340a456ce4706ee3912293c52715e11a8e31386a2915726a457742d395e215f416945118c861442454ca111732281a343cae3089200a21cfc361088a1a1a063cae504fe09ec063858e84b70e7c12d455b8ab610a62148ae88d0f0b8c34348a795ca060c1e14645834e19120cecabd110a1a2c0ce43a78d162162184ce891d1613a473585c6827b28bc184412d8f461c5c3be4051825a2bb41d38a83027a20041fb404d80a2013457148a593221ef2370cae310fe1b8428648a3916e157a1cdc0b1073522862128afc90ef09a412c4687884210622ccc7870df9101657086490dba10120d0cae3132e1ba20ccc19903420b2a1cdc4ab0b310e66576839916420e6a2f2ca8310e5178650d86868a7f17942f08d651ace35746a88b48829b0fb40a6853e81cb116c54180e490e72bcc2968b9f0a6118466418c5b0301180e1b8878c85230a4430842478522180a117c22f048d1e860e68d248c231e8430843898f423bd2128c3891d0a3a7a127c24f09aa094470b47ab849e384a354c24f1c210e261c487aa851f3a8c14745278a4e2bac51a86a884df09bc43b8ae08e9f2a0c3a746d38da62bc2417c43710e51bf605a882e8ad702dc4d9804f0dfa15aa44fc269036209723a4c74915dd1e7e345879e8f6316a413481550c8918fe23f863e801328b4004479b8b5e1ec2353ca9f0d4e1e6a3c8c0bd0f2121ee22282e3082d2056345887b0dc2133a269caf10afa134a3a2c60d0e891d2e485846912261eba25ccf111e2611bc40a41bd837a0dd42cb407595e201d404184b88e1f1f34387874b0a8122762d3845b14a21162427c1b50316213c12b44e18bba138244dcaef1506050a44cca9f0a5d225e23a847702c522563e8852c91272a0c579489191061f6c333488d9d420a3a2c5c58b0a610b4657989b505a1221e30983c290fb01242a4487984d6099457e487382ca060c39287c710c921ae4358af290e326a4541853090d7245c54487cb0e0121a6392886490cf17ec26648658e26150242dcaf30b4a11622c9c6430b251a5e34b8af290af261c2ab48558f4e15ba368c27b053517e606e80d50b0106de0df86d0834b17e40db419f834a067c57e46018c02180a423ce051c1918561ac835d15f90146028861515c92106744883f8f563a741c4483d93a23c4a1dfc3bf1cd520e6010801904f60f6a15ccae105722e0420246cf8f4e1b3a41ac88510b120ce3ec87d702c920c649d893d07d9041e090816a81f3008400f8c99192e041c07c8ae10dca2b8a39ec73d0ba905f6547817c86bb38bc1ae8e30905f10dc45a856a86b338c4717835915d120b67178b631c6117362e6828690571af419a45538c26154a402cae502aa201237bc42115d903ce07986f715c10bbe1778ae8904f35646b7470595c231bc38246858baa1e843424009913200221e6c217079920761b5881b8aba153a25fc4b700f212fa40ccaef0e2e0fb2391cae50f461c8c2b640f1944e28b425940e595e615f40d680e481df03bc078823101d5205e575833316aa0cc22bbc27b043615dc050820c8d9711d415043c58d960f140b5481589b22bf23a2c7450b31)))) (q (q (ReplayFast.packedGroup 6 0x39924b7c9691cc507360e68970847b362411e48ff9a4225ba2c4c58915e104d617188fe80a304d4028494786e6251a26ac4d515e5075e45d81d68ae315c45794959931e2b82493c7d11331189648a86248feb1fd4578481592b22baa3d8c5af08210e6e056839a8dfb02c437e40c784f2031a2b5c0b50ad506260c48aec8cc7069c3d845bb8f8e198a250c1b5124d0c2640a8ae2838b0c243ae40ed8b761282020cae301da0102039c07b00e5026e03f809a8387070c0e2876e82fb26240be47ad8f5a128249bc2e3084e24dc5b78938942f06b40ef820e942b081c02c820e919f35bc2de43f587ea233a1a8c35107991e4657180bf0f2107ee1b581fa8743261c57f422f874208ba263c1bf04f6131a4fdce6113f617222b0c65b0ac11816571840d0c0a107a2dfc3b109c9102e171840a830f39540c345bb8b760ebc2df44d5917623f2241c5d50ba6120a003c4d5000e117a4b9ce3b12e5284617186d68b8b16942e24a0b86e616944d849ff9c1a27aa1fac9ef1add0ef61de83f493fb0d84210841693f70e7c72a41838cbe060a361c2c70d8523b6572888f11d927e6571888f06911436303850c93e716bc2d2852d15122bca0ffc1ff15c527be2758d5089cf27bc25042298892105a0c3c187107d089e6b28d67101608a411384e693e30e2478445c5888a0b8c2e249478d16251c26149ef936a16fa416ce0515d22bac70d84ed1339127e7178e3111a2127a3dec6090f791efe4b9882d0f7d27ae71189c493d30ebc6b748ed8e4a23b21f5ce7f1d020fac1f98afc915b2bcc2bd88ac84ef09dc25649e786922baa4f2c4270621278e6c3823c93c316bc22481f70985277e363831093bb3c4446b8f1293b7347c4b749d394162eb450343cf83ee0f3a4e8c27107d1179657989a90bc9272626e87df1081271e04c8212938b38e44b949c395e62a243ea852c83ff0a240ff471985c61c621a8c3510cad270625183b0937f0dcc36b49bd9cbe39ca104cb3d041126ee22484c293730ec46a2444188820f324dbc889110d26d61d885b88f5f39fc74086a10f5d26c622484c29227196448944f58ba60e0e27a8382935f383c71147af930a1eba4d3c361082d2696739872f9c7225cc72f43c58e5e25ca11ac235000a0f124d1ce7310811ece6c1822e87b30f6402d87b2934331b45708ae319061b942dd45718ae2154422c46c380b60a52341c6c312e50e961d284a08333185c40386830331233678887091e25078613f888303c22cf405082088c672af44d48632890f233457243099cc239cc18484871d1117161b984270835170e2e182450b8a267e2768e02933b17042e247c98f8e1f240b2489595e62a2444a40eb81d603822adc413071e156a4ccc1b504f6095a23cc75716d6260a044c08908f239ac27485cc932b049c231499184f6095a335ce2f0cd638c24c7c5fd0dbe16424c6c98d02c906763ed819c931b05b41ff45418e4a150214fc747143604b2139c373053d097e139826504bd1f6620685908a231f6428844678f4e17f43bc418386fe2bac5718ae50306184c447834908ce1964027813a931710fc20e84128d0f1a1c22083da8d87386c5758ae91c0a13b43614757886a1042331c7570e4a238a288c6630a21260e21a84128c4b22d4312471d89521c7239fc1a70e7d120e11984f509050fbe73f83ef1d011cbe70d8aeb1c1e388c39746f98df21bea4c0c0bf0df51f7e73f8e810d421f7c087497f8c861bca4bec8a311810fd61fa816692f722d41fb4979916a157a4bbc58d0afa14c24bacae3111209b2489c0c3018210342868b850df108d66b282351acd1e4620687910c0e18165c6850c834b181411b81a502c922b61b9837c81ab035406e858e8ce32bcc1b586708d67112435947a182e605aa3c6c9fd140614b239bc361052d1ac60fb840e8cff0ddc3c645d9828203fc0b544f18b86171226ace7f07d63a0224fc90b02d512762e68089090f0e4472a448382f60e0c35842878bb20e0a044c8ad18b6244c3d0828709aa022424384831d31126e4898c5b0e6d06660cc867e88af244c62d88ad0f4212720eac8ad1226316c3d081d5090e13c422b84d50112127c24d4497915a244c62d87a1092d171645685c4845b244c62d87a104590e8662d8913074117c645685f0871722b41c5442b915a316c48987a10855170e62d89130b8516ee62d89130b750d7e62d891306bd11e6456891318b61e8423c41a998b606a21d2cc5b12260e923d6cc5b12261eb2125cc5b1226092a121cc5b0485060662d81808763244c1d843559226316c1aa45df9226177a005c913001634dc6a645cb915a244c62d87a10b9505ee0cc817a870706641c14973915a393a4b8c9131a6925be4898d3292d322b4728496191422bf421d841892b71134207467d904219f24acc9970acd19ce224838684db2b8c34589970ce61bea122c913115a316c12285c509c609b238ec1990bb61c72384c8d702e61c22003c00715f9254e50d875114111fd62c387f4929b2b943098a2f0b1d16f62de822e92972bcc54288948c731f1431c445188a208fa329c1330421138e70c882d1c3506665788f650b123d9a0cbcd5f09c502360cb8199011908e6329888910b108d611c823502cd2526177840f088a11245758ae309121a2c57049139a5206d469547959aa235743ca4705884e) (q (ReplayFast.packedGroup 6 0x92e12583549007004440146ab84961aaa392c8f30e4902b605880ac8e3b1f4438e473f90c61cfa0f9c1f315dd05460a88ae485770aec575458d8d1616321fec3fd15c527a64ff8af28ce319c45794327864e2bca468c8d115e521d644289e88fcf030c3f3455395e614dc5d5852c82fb21d40be4073835601ca288c9190a210f861f08e7e872b154c5754085810a0e52520c01d003201f200fc023003e01f21e8c58707a128fe3a3848a865b09fc442820685572bb415583df073100b619b802d0659252e4d4894a8edb218c3b642a5854a2bb2361c6c315d528f638b81d08d871b0c16383369473149c5074a3794722bca033c1910056019a16ecaeb05ba2c6419b479f84de218c12e471d957a1e7a260cf191ea21c72073cae30636196c07344bd95e2130459a84bc8e7f09bc39f47c18f821de24e0c5a30afa27ba1f0ce810d420f8245cc07d06ad1a4e571840d02d6196c284445595c618343498454854b0a941c948b185ee2baa266c86f09991c862d4872080af2b8c226804b00ad1c8617b895a8d4b1c84352455d95da15741b5839281c706b413b402b832200ac071450d8a1a2bca197caeb0a4a012c19788b8903326a44a947ef90c61d0c3ba476d8e8604b229dcaef0e362a140a1450d8a022ebc3b642e5950a14e20f9c71b150a14f203bcaeb088a07ca031c81905ca14ea014cae308920dcc13d88b10a1a0284014807700c6059a25fcd0315ca33cc27f89c0823b048408e81d080d72b944c7806915ca2bc428c813305ae134c25f819100d61fba4dfc2d7032200ac36947b395e20b1c46245d18b9e1742355c3550f6519a6745883e86b7028433443538a1e1aaa1a8c21704320d441a9835b02cd266657587c310fb059c14a82bd06650d161a28656865f2d6c19748038f3a21f21cacaed10060e52356cd430f2a357c3564097803e006404b82cb07a92406026861303e50d8e0fb836280ab0154207405b888a0b1c02d48ab85c62ba21fac3d9115624021aac9330bba34344ed8d4506aa0fd41d8498f95e20b1423a87f48f5b286c504469d95c6113434e4007800e39fa38fc15f0dfd08be1af822e8b7b35443d6442d932e196c4b241a3885a1c7a03fc07f0a9901f668a8d1709fe2b940d1807c876324cc2ee8d0d13b6128c1d8898f1a760d7c1d785bc8887006400d801d0885226625489991e35147e17b851e8af32bcc54185788683049c15d8340895f04cc257458d9112199a2bcc6270a5914c65778a2b0215147e44c8445137e2bcc5778a83037211fc2bc8a370a6221cc2c6852d036a2ba428f8af1058e11dc23a813304f204240938207052a027c19c804902c528de51b8ae9137e2bcc0dc8377122e15e448f891d0c8228ec0d38279024e2bc4222851f058e11dc23a8587079e1b0c0248338947722143ed83a694730c842964a3795c2179c57445758aea083a19dc09f102d0aee19d82ba94430e2c2f9417d944205f24dfc5a3137d28d615e833b06710d2e1e6834b0cad192e32587f085770aec19b45798af22af45794a338fce119c096816a8fb3261c1914579957a169c2bc8af086d32b84345886306d21f62518c2bd02cd28ae348870894531cec0b249a5820e14f23eccae110c61f6244ccae3009607fa1d3c863074d140657987db1131066e0aa85a90a0101f60cd816680e301f4038433180860cc2471caef07db286c4d483ec80e301c42a24871907e2694744433d90e22bca10fc21f0679063e0b3829500860ce20a8c28905ad01a60ac815080cb0194034818e90cb33cc0ca44df95e215ec26f483d8bfa164406e877e904f20f4788457988e622b2228c57908a1205e2be8133040d1e662be87988a67350c231c8270f65065627089db032a23fa1fec88507f904be578857b025d0d0623180430682205a060caef0182031438b81070a6505460a881628b4f169c55e8af28e272a4c38988650c9a218409b82a3041d08f66b7823c8d1b2a4c389868d11c52896411848e944724cc51144eb9c7a17c224ec94309d60d5a215c42b0939213e140884e944713844ed43f3881a1562003ce8107e6001a4f5c42710f5239e5758e1b09da27aa30ace5f0c2a271237cc8e70df1090612081d28a1b0dcc28649ef835a2072117c5bd13de08ba286c4490a191e4605e8790851f3a241474a1f838a0a3a3f4c7ab1c4d14362bf87e8864f06cc193422b84560922193c365064d03565718ae501aa1432338c67116ee27fa291cb770a4518964d58624943b06042514a199c7a25ba468c37311a127fe1b583268ba73bc47828f1f0baa08cc11585d3049126b64ff8e5e8e4b2b9446e804f11ea1c923ebc2ef06211d864a184a6895b09c4256470d935a1f5c38687210ec127a63e288f091a315ec2a1480b938a25cc46885c11016250a0d0cae30c26223c0d045d38706174c78d89999dca173a4c7cd3b1a8613944f443db9cf23a321abcd3b06be250c1d743518cae0d5c1a84095804202541ed48a7814a0c623f3c0c101722302346c7f70fe1144634685108e4b1c9445343879e221f9c78941a5888a0e1a056c68f015a0692097c013001e04ba489c91315c5166605880b70b310676431819c924306cc4904741816e1f743a045e78b521c9a127c5e7049d07660ec824e8bd3179c2f4496983b217a2120c17b048108ae0bd822a8be325a42f8497192d2) (ReplayFast.packedGroup 6 0x1b8c4c985088cdb2bac22283408bdb069c10e820e8a571e7448240cf828203fc36740cb8196033c3bd442d92da10b228ac9b715c9143e287851515f9134e190858c810b0d84165808502cd11463e385b8853b14ac2284059813201641064017802e0044579847b05390cc6016816680f32b9457884d305a601e419845eb8bd617b42718e268c931edc57144a39266128a313c6650c1b265c36d413995ca04cc09c45639a1a276a139c5a304e500ae01586d303211586138827d15f9154e2d481fc8a83163c404856e825f2bc4292812e8a6f1e9c2ac451b9aba35ca1ecc02d07b10f564e789d515fd017e3d181d080b3016402f83d482a328bc0a844d78c8228ea249c8d50f4111b655e88188577111415d446b9a760ebc1d24429817202f44c044198fb614da196c32d0afd0d3e50d834e865b2b8c2678509014a0cb21fec57b103504360868af287eb0d841b9837715da2bcc55e85e4811f023c0c743b18b1215fc29b438584e62bca133c2670cd90cc6099802b0f32205c02c8a4e855b1834156897902c90c5e55e8af286032bac14a852506621cd20a4c64902910ae638d878082bf154c57941598ea20e9a0a8c88715c900e601c831c82931b744b6856081df03bc26884d70f69047e08d811f0fe1051e33b8540824b388c4e2880b1c6101a65728af1026614644c7809900d226fa022cae502b201140a8411795c6265c1fe410d8af60e1207ecae30c2603f2069cae906ee189c38780d3123a247c25589a9143628342f085af021a1c1450882ed05d22bac5178ae503621d9a086c627123a247c4d480d30bc216bc2558a1b141a0ddc5708ae913622b8c08682ed05c61b1c57583ff145e05c4572876f0ee207bc0de410d923a189c48f89a901a617842d7837715c22ba44d88ae30e36193452f8a8510de0a8c35d84ab1436283408687b1081e12045c781a30842111416a856315d604dc08b85fd145e2b940a388b70cfa20d2086c91d0c4e247c4d480d30bc216bc1bb8ae115d226c45718a5f0e361aec55c84ab143628342498a85057210a449589870832272c1bf84450292057c575810d15fe241c51781250a362b9457881a7014a03d215cc91d0c4e247c4d480d30bc216bc1bb8ae115d226c45718a5f0e361aec3268ab90956286c5068493150a159415c85fb0d46045c20688b71396052438f4147939611b40a3831681eb09e425740d3923a247c31384ab143626a41bb82ef01a6297c45d8491019a032c5758ae9088a21a2069c2ef06ee0fd42d7893107ea16bc177891d123e12ac1bb871b150a2b84437864d05462ba44d88ae306020fd42d7837715c219344378ae913622b8c38d86bb15722ad450d89a9150a208c410882511861c6c57086bb1042208c1fa85af06ee19344378ae913622b8c177891d123e12ac50d89a9150a1ec420780f5171e068c396842106fe0ec42b187fb01a605ac45b89cb028e11aa461c95902d622dc4e589cd021a1bfc4784301834e0c041bb82ef0ead0c0618080cb081e1a8c09b821104fe09e45728af113ce161c46149318e0a2ba2478c98705710fd6177891d123e189c2558a1b13520ddc2488aeb088a105c1fa872d8346247448f84ab13521c6c1d186a301ea032c57484270ac90fd61778377122e189c50d891d123e12ac4d48491141e149c09b8aeb088a286c4d48a8515e2161c1638545005a0fd439481f28e1f189c4d4871b150a1f4442f8abd12a618ac575870f0e5a0a8c49888e28e5b04dc22282ef10be1f4448e891f09560ddc47888130e5a103a478c2ef157a0ddc478821104fe09344a4885891e3094c33f470f8c4e2af44d4862b15d611144a982ef0fa2247448f84ab06ee1c6c38786a301ea032c5748869882e109c0d18564906b09e40d382108c4f20d43138ae502aa16a41bd82788c4f1c6c57485e715c221bc3268a850b5223c45718a5505462bc448e8377123e19dc31385e715c20bac057816d0d1217ec2b28429083211141ff8aea8c4f1e1c31386a310d204dc2c381a7041627fc05284c313cf11144f34a558bce2b84175891d06ee247c45d87d302da1a242fd85650852106422283ff15d523c62d4837713622ba241ac5a906ee20d45238ae8906b16a45788ae1157a1c6c3e8885f150a1934151891f123a19041bb8a5510be1f44345883511e2163413f8ae5034e194a52acae313622ba2401c03310051e8635e87a100f91cae0d9872a906b1f6c41a44398872153a529c7510e8e062c4828ae494a31d1c0c5875115ca09e413045539352154a1f0cae5145e121a055c3b900060f82053c44913f901b603680a701562bf2527c0670252059a525caef0e36286c52184ab13490bf617e8371081d29261b2852c8af32bcc48e85788aa72a142a9419b85d6066a523c2eb0e09291617b81a494872bbc38d8a1b028527fe13f888f041d1cd639a81669217007c19a42098412081a405c9c51016242c71749c184d206c413048f3907e0e44744462591ba1892291caf30a4611621e7c587079d22b657984730b4622b22cfc59f088e08fa44acaf30f0e2252458caf1058e187a03bc8b100ed1f360108019034e11923e3c933097d1c4e16383d08cf707dc4dd40df809a184c33d80de8d4b073467981ce86830d04575468d8f9a1c4a035c57f00d50ec63e3868c845f08bc1d8435588e62702059c0b30d49))) (q (ReplayFast.packedGroup 6 0x23fc45784a28b730f9c3b7448b8a862bbc23f848a88b3116c54284588b6f16fc48d83ae815720fc0558e8880c32b94025828100c112f66798180885f111417189fc869b33cc1b642bb95d60b8c15d434b95e2145c25e434580960f0a17acae505021c3a046c2c708a60232165c2cb069a0f32165c34506950b0627b86ce8323126c3ca408d95d60bd42178162807f02340c882c1025200fc16544639aa20ebc6ac823c803f38145748a190a920cd4711801f127a38344dc8462830306044ed88ff115e28722cbccf309fe288a2bcccf306b5022e2ef808a814f0ffc24d853f0f2a029a2a4ce3f12dd143e71f89708a1338fc2f844e59c7a25c2270c7ab0bd5131e3d58e28897f1aa42f544b78d5238a224ec6a51a8d002e352800a839b07346a3449b839a35221ffc1cd00150e8e24d84e486db126c2dc435b893635121a9c93309c10d3e49985dc8303060427042ff8b622022034c09f00d10ad639a8aea80d706945794015802a01aa125c78115e508be125822e856320f457042a18a122b8a149c0a10da109ce3bd8ae484b309cc579425593520d3a05ac0b50af108ee22489e6816702dc05940af8b120d6a056c0af015906560ca8af2847324642db409d86ea0272108c91f0ff5067e68a819f1a2d065655e894a82b32bac17181ec811714fc04540a793c60762045c6a303b101ce0538aec806f0bac204400d8d4a002c045800d1a7601cc2f3803680e709644b485e91af60b9c6a4807304220794577408b9a8e14fc4b485e91af61ab4045415191be0bfa045c08b00e60b9c0ce8c85030233cc0ca414782a22b92019c03302a60bb42a4408b98de24cc432407384aa060464180730ac633cc0e74037834e34ec0ac89691af61f1442f8269001a1d4401b815912d235ec006823914162bca01bcae3110a109c01b81e515dd00de57981470b4a2b940a88af10ffe19c45778aed14361c6c549803701161fc20a3c26915e61694322814702a60ad41f3876e80e72bcc13485a5098e051c0a982b100e61dbc15a423995de079655e89a90c55056669d823b03ca08e43e28abd10ca06044998c8518de22140ac423995e608e412a41e586a607941498153029e0a821a9cc83030233cc0ca42ff8c1e0e6a150c3e7089207dc213876f082d0a4e2b18cf3039d08e611c818084ab33cc0ca42399416320a108c66315ca33cc149400d95d633cc0e781cd0016003417f8aeb084e003467981cf039a08446798aeb001a171457982a1032a073c0e6823b0bd235243ca8238842308440ca818119061b6c12a813915e1084611d8d490bd21e5410842ff9a76351c29f85e90d5a06540c08933190a320c637893715e60674173cd51075e146a150c1811266321438e8c6e852706540c08933190a1c746374147829e1912006ccf3039e0734575800d1af625a411d81950302320c0f28aeb05c6158c0a7814684b3354400583af0bc508ee0058d490a7d08e6213821190f60fd457741e584f60b320a3c1f7047500360068cf3039d003600682e703ca25a44018ae51af617a43528427028e158c3a18181126635243568795190a320c6378d3b10ea16bc20541e58d4a002c173800d0a7e35240f288030ac5079667981ce828f17740e6800b001a33cc0ca8d490a7e17a40cb8803097e3512088c00313b9024e19d862e80d718bc15040538b4a0ddc02984c315d1014e1ff874d00d60ffc1b68aeb14ce29a4530891f123a0ddc10881110392111c21d8af10af611cc2a78aef0aa21c441d18ae9026e08e4175809303ca014c5728147041504465348a6707fe12741bb891d123e29845348a6706da2bac1ff806b042205c417f84110222236409b817105fe111c21d81b315d2109457884730a9e15440498ae5028e0964578826503ba143c149820a84b3096412e879706a6158224ec3a315dd0a4e1e084b681272bc40aa854b0fe61bd404988788423124450d8aee80d70ffc1b68aeb14c2084403542398392165a108c49d15d101ae48f891d0c820ffc1b68aeb14d22984570886303662ba4505894715c6216411c8a3b04fe15fc2de8aef052604dc153810904222bc4239806a8b7b236c577449d8e4e236c57743ff86da2bac48f804f123a1e1c0b68a6714c22ba45058ae307fe2b842f385e115dd0d7e1af849c86db0ddc2d2844509862ba204dc36d0135127624e85bc892f0bbc0538ae888af125c22b8f1a83ff2b8c02581fe8ba317441c1458395da0d84155423f8b0608fa03ccae504f206fc0aa8078898b11142624037806e1dda26dcf111e26276426d84928243239c3df89c48237046c090810a90372bcc1b9885a8a9f168c239854e8b8327144b984e30b810a76145829c9033148411f413995ca012c2928138901714940f642c395e20b0c45948098922282417781ec900b2bcc492850c8ff71f844bf47c795ca0a041bd47b786fe105a3dac1b307f91e862d488768e172bc444b870a8f032a7c18a85348ef7121c5ca885480f32b94578851900f11cb611585ad048103ce64c8c9701f203cc3a5471f8a4e013447d81ec87fb0d941fe470f95ca012c402470594360742377ce1b15d617ac2f7899f0d510d1e1a3834483db2bac22281ec8c1b184c30646db884e0b8c49c46d38b521bba363c5e515d9158e5728d0309fe158a351c6ad13c519f6481810a8233048408c856e8a13) (q (ReplayFast.packedGroup 6 0xe2430c454987123c2a29fc8070c310ffe73c8e8e874739dc2fb43839cee3a3a1bcc3ff0a7d0d1e7a8861c850f3d442ed42499ea20a1a0eacf530c39074e7a985da82f73d4c143400b83aa12740e78d0d094623fc6a1819713c624bc50c8e771d1a22344038f091ab2246c7068e23138a397c7398e89107e3bbc7828f1f09520e0c005853f0bd212fc1c585f30c02186c11981d302f63df20e9c1d30b5e0922034cb2900d10a2e2c2828a837306e457242fb8c922b8a165c347059501860308ae483570b8c352401586f20052018c2fb006101fe0d5807e816b0d6c1d140b1816202d2056c8df01590d6e1a9835a8a0b221434585048a870e2c2fa42c395e211ec1614177904e1a8c0bb84b88a271af43df45058c121b7c31340f3990a2b8c21c80f280db14140368ae90e4e2bbc2a18a850fa21c6c42f8ae10a92144c576864d04f2069c151865315e1144e57085430fa22bbc38d854915da1aec57489a90a2515260368ae90a0a0d8414b454380da22b457845058b5201b2253c63915d9040e25c8103070d0a2e145859e84c720fc090875c83c7209c35181e304c50b5e026861305ad0a2614485dc85a70b4c28284a689c720fc1e0863080db18bc271806c837304bc57881b904f206fc23d86eb0676058a10fc21f05290a9e35e88d5054d0f5673583d489c72bcc2d2854915d10f5631183091ced0cb673585f70be639dc1c88e55065d0c2627284e30a1d024e177848a80db18bc57985a515e204cc3178af3037e15fc575809315c201b4315854315762adc4268373070a227423f8aef14861c6c50d853d15d20dcc3458a0b09860dfc184832d01ee1bec37183d48c5718bc5798ae314162ba22a1caf306e6150c23f862b15dd024e578862f15e606fc0498ae88d1b209c3518afe882b112420a462f8c5e1a3442f8751088a2bc40dc8525058e04cc2c38aef08fe151454288ab0e36286c0168a2b0a791a360f28aee8c730dcc1bb86288c6327143ae423184621512317caeb03ca2bba170c44505c10dbe1b78a488a272af43e88a8908ba0674571875110c21fe43fe8859059e282c347889488b30dcc1bb88728243383c711812082b32bac29281588873359c10e8d648047008c0108468882f02e405e849e818b030c062849e8783006400d846885db3814197415f95e61f440af42d399e60d4a153c8cb00f907160e2883e84c73c4478988270e72275c3734199911a3d4c0cc40938c622342039c5051ab101b657481bf128e2bbc578857d00da0dcc22c809300da01cc55e863881270e1423f87c510c2098c38d8a2480db01b457882a705a611cc0498aee85a701b43e881bf07090a9e5748af1009a2bac292815884c72bbc3a88a1b0e36290c4d240938f9e214c049406d837e2bc42be813304f2081c10782a7082e0dcc574827915e215f457681fb0b660ba417683c10876111c3ce862f05a6098c21c851300d9105e4308279082e2bba318c47d0b7227922e0c80b15d5057e55e815e846f354411b454985c60692282ccf306b500ee176867a807300ec01c44fd9372118a253cd590f0101ce42480728933271428744179526193438d82a3035a1e62049ca1b0e3618ac46d89ab01250ec635e8498865f383432542a99c0a24bc2a487811c1908de4dc87aa828b26e42df40c9894e1702049c641145101ce03986c9110a1b045c88aef012609fc574832f15e606541bb80c915da26a43ff841715d503262d38af313522a141d8819506ee21843268145123a08dc129868d112a032430782a913d62baa197c5a5012501ce0498aef0a0a06545798ae915e22b8c224832f1352169c31580d309fa01ca282c5a50125105e1718445085e2bb44f98377082e27ac21a850481272bbc3f98aed15d20e7c57583610ffe2bcc3f98aed06c22ba43fd888515de0e7c57587ff15da0d84574827f15e207ec17482ed0386024c31847ff85b607923fdc7f315da2ba41b089b115c51fce5748aef0fe622141fa89b115c51fce5778af104fe21842c381331526193438d85ed0fe1192e26385488c5b0bac210862c865f2bac163832e88a72bac1638453065d03fe57680ff0c95025600c80948f7f0db44a18e0515d2267448582448c932224324445d88ba014c53b44e79aa20ebc27340ab81563bba299c3af0a651eae6ac8781875e246a3bdcd3b0b6d1d660908ae88bff383c70d83c51c46397c2878e790bfe091c7468e8f0e8713a47358e72811b2bac28b808c896f383425b4345809a0d1239ac5a314891ace3598ae281e7128c4da89431c322bac4ce80f3048901660df8ae3005209ec22480588deb055437a41a3834610841fb470f84fe221412b46d18abe13dc0b540618a4a018231bc63715e51aa61308b3904b91a96292804b089a28d2351cf1113ae3c4a0e2ce6b0389127e24f8ae909da2baa234c46915d117c627584e30a1117ae57584450a4a07b40c283408a9328642a484e389c6388a020cae3089a01021b3c94f0b3101fe04f836700fd178e570868b0809177e13f888904ad00c60ae80308bbb02843378b3d0eb113ce2798af08b7b0b8c57444f389e60a041b883750f3a0d845768aef06ee0dcc57989a9150616f40da879b06f516f61b883750f3a0a041bb83730cde095c2d7887289e70d84576837306ee04cc5778af3157a161c2f28629036a13ca1a9c35313b6) (ReplayFast.packedGroup 6 0x22c313838b04f607f43cf829f021e2bc4079817708f225f20bbc2ed07b6069c70c8aeb1cd60a4c2c38e73042e21041e6899d02ed03ce72a82ed021e0f6c5418d3b18da2b8407985c9108205dc23c897c80bf2b8c64186e50ff217241ff81f900be20d20fcc88d1a761fe473585c70cd205dc21f8e7f1d0226142154177911a39ac49f843e801719dc5758ae50d962b8c005888f0e962b943a3880715c22bac3f98aef15ca1b2c571800b0422223c3a086130cee07e43238ae50c262a0c51789a915722ad450181510d9a1e1c0b288b50c9e1b42005cae115de2b94005874715d62b943ba826f15ca1e9c0d38a2f018e1aa2005cae50e8e2b843f9880715de19dc5728ae905d616b400588350e2e1e8c382400b9dfa39ac5708aeb100e3954577867715ca1b2c5718af10c2616b45178ab9156a27b4366805f18da0d3c69d81cd0ac61ab46bd89e31a86340c67984a315ca13fc2db82ed1c322b843f98ae915c61b94641835f0242397c6a883af0ff217241ff8e95111a022c313838b07460a442e3866913e2186c175810f0b9a3bc47828f1f001609f4138823302ee109418842339e3212a4119872d0ba23b92005cae10dca3b943e681a70b0e11842348e951c322b843f98ae9075e35ec69d8c6d0ac6350c6a88d591236340c67984a315ca13fc27381211cbe1fe42e485c70cd23bbc2d4879f1c0a002c14f87de887f3bc42a4832d052210fa41aca83122e11e44be405f8e2e017a3a5ca0507c11b2e574867704f6100c41289e0885739ac70c8aeb0b9a1d2c215467795de2bac5728677145e26a43fd46778cee1fcc5778aeb15ca2b843a086cb042220864d4804f143604f2365c7f315de2ba417585a90cee2b8c2a986730bc919de5778aeb15ca211c4038ae115d61fcc5778ae915ca2a0c41a8ae30c26208448b89970d9609fc18d8ae51146196c367866112ae157c45a867712991b2e4038ae10fe62bbc5748ae515e220841758a83122e228c2d481a708f20a6c12b879f06e21b2c3af87750566230438b88e2908f28bc41fc9a90ff520f60018692904b16a40ae837a90433a544038e5518da0d3c69d81cd0ac61ab46bd89e3075e350c6a88d5912360bb470c8ae115d61fcc5778ae91a0633cc2518ae509fe139c0908e5f0116189c1c58af1106a2b8c3728c830ff217241ff888d1cd6161c1d185c7052219a477e89f11dca3bbc7828f1f104a09fc2e386691dde2b9430984ff19e6069c1d78d511a76340c5178747028e0f8408a8e05026e2084087810913ba0f0400548259dfa3b947778f051e3e186c2c381a7075e354469d87cd08c211a47828ee515ca13fc6798d03107a38142c2800b09521f7c11986b7104920f67028088853716a40d386a904ae1e5c0de809f03b60a6a41ac5a9034e100c4c8815d0cf520962e8872c90432b9427f8d030746171c30086690c2e3bbc7828f19095208cc3968e0510421742411c56108c920862e68089082e043a39eceef0a92117c1a3822b0e7a09221e6cae50c26008c1e0833508d20f3408a809907e1202e3a08211009d201e4038aef13522b945758a2f101616bc3fd480b95ca2bac4038aef135228bc51f8ae905de10841884701862a1c02403cae90b521cda36ecef1100d183634588890c1918b61b085a90c590a5e1b085a9052d183632d86dd0c1920263728244900f3bf430d8f051e3e0a1c12088990491200e70c8d3b024213fc27347ff89fe26d22e7c8411dca3bbc2a4845f0156173a3f9c7f315e606cc57685a50ce22bc230cc3890c311fee50d8747141d1fce5728ae90fe62bac5178aef14361d1c4d48a0f0b5e28fc1778aed08420c420c1cae315ca2bac517818313f11fe670282448fe716a4574873715d9117e77e861a887f3bf422f441586c21052204c43f08111eae1438f190f551f4674a85dc8f9f0e443524563869e158a315ce5715da189c31544c19e3a3bbc78284c08c570bb41c5844a8b3f3c141208f1f0b3d015e571828100ad130629f84c0889739ac1c8862a847f112c2d0823e8f8b1fa435e45d380da174c13c82cc8f7f12ac24847ad93521eb23d5c4a904921cb2304c5f5138a180430b8e5f068e0f6c3044009953600222e9c5d315e601b40aa8157029e2cdc0a98ae915de26a450d81f7084e27ac57584910b5e0c44174889e8f33383419683d50bb90fb61598aef0e362a141f6462b8be618aa304c241111a18223aec249048118c62fa88410c023bbc30d8f051e3e18c22e9c06d0e55117e30d85d288af0f043d7819887d70f04438400b88ae002a0bcc3eb02f2117a3a5c6a10e951bee67983528dcf04340e986c99e4a1752340caef13561a02342cee50d69074e0e986848c5f1fa4706832d1c4618044e2861707aa18ba360c84706111af642385f081573bf45788f1d1e3e3c4478986b71e0a1374055462b8c0218aa30ec5f507b6091c30e4619868e1862352c5f507b61772347c17b048118c60ea86308d0b05ec115464999e606020ccc5f30d2a18040cc46318c6208aa2edc61b0bb5173e1a385ce8c132514304462f83aa2234317822a8c6317540bd462f8d0a05ea315c6950c39189e70284be8c470e8c73986010706187630b888d068e251430cc2410c133c742cf45f78d2a1776300888d0c2e25142edc3471e3a173e115859f8baa0922128ce8904a116162e78f1a8713))))) (q (q (q (ReplayFast.packedGroup 6 0x39545768e6b0c5e0cbc22b40c595ca1e743e340239c3617bc3778023018a124c1504019803200840848b31132910fe6368c83069910f61d78d511a7631b45708c83126a0db43b0835c842706f404f81db04250a2e28e828a88372b84345886312b10d7669d89c50eb2008c062835c824f09e40d3812685330a64210841a80ab0154571400b9c1e048400543b1879206343b740558d3a113402a40f998da0d5407c8d3b18da33cc1a98d430b6e0ec406182a68873195c2ba8878876334ec6368cf306a6350c5708355076216da214c68b085110ae36f87bc8853221448943d1869e34ec0e68cf306a61ab46a182a1047a0a9c07c80b4879b161c08443c395d60b1c22283368037006400d8300877b33cc6368ae10dca02d448d88cf1af60db40ce8d5085f304cc13c857d142907b62d787d080932bac292804905f207b21c7c587034e09e40998219138d0e1643e8aea86bb124c27343598842269a1aacd3b19e602d448d83ae865726740e2407f80fe14aa181c4f312b50a8669d85bf00bd099e2d786ec84733a5427684e50c3a397c2178e54846707341bc42258e3e1602111c309089618843114217889a0e3a105c43d082507e606f85c883c302242c24199889a0b1c1b1418386ee245c31a4177848a1722088c35f1059037e6368ae115c6320c40440dd8daa1c7c39140d98ebe281a05fc4eb0be213b439840598f5e17da005c6c10015000e0018af30b4a3864636834f1a7607342b186ad017e35ec4f18d4315ca2b8402c8aeb01b206846a88d59075e246c3f4808b0c4e1af43f984e908a2250c0018e9515d638643f48e0f1c461d6436085f503422bcc0d98af10afa19c472a8ee51cbe18041ed888d1dfa25141c283731036117c2b886e70aaa3c7457484c31e2211bc21d83c9094a158410440d980062ba45058af280b30164570800315de2ba406c88ad15e10366579837315d62b94517863f147e23745058183098501667358003017e2bcc2bf83271caa38646bd8d0318da2b843f9837300b21b9467984a31a762b9427f84e70ac6350c6a88d59075e246c57481211cbe39cc1a781cd0d5a278c3f48e0f07aa022c31386bd01b222b457840d99e4a3a545058e05190607e205fcae900062bcc2d2800315e22b8457580bf0fe62bcc2be81ad15de27a4572875b145e2bcc2be894706e6036432a8ae30c2622244cb88d30c0a0c644ae88a281b32bcc1b989ba817f02fc00188ad15e1035635b8f1c817f000c57985a500062bcc5758ae5145e1d6c1b98e951e4a2b8457889bb15c622240a388d3026e02fc572875b15c62bcc444814706e620444fc84c2817f31b40018af31dca15ec1a78d3b039a158c35683791c0a17a473587f31c32350c6a88463075e06b4194832b1ab21144313892f0ae204242aa8e55119e0e2c70682ed065a180405f8e191c0a383471189c506b20d7401183c1104502fe72f83d51ce6223477e894508be18c4373810f02223c7205ece95033102e64f182ed123610e2056c27f11122b8c22480a10d0d017e11e83ae80530cd42e5400b9cd60f541d185dc80072bac014805f15c22bac0058029015a2af4572800313660c8405e8aeb001600a4572875b145e121c575800b00522bc4572875b145e02e205ec58d15c502e6572858703c204dc42a400395c22bac0058029015a2b94305800301721d6c51787f315de2a0c05e81b50fca1f8c190804f0f0e189445a859915e20b2406f8ae30d16222406a8177044902f63f98aef150600a400180bf017a002c55e8ae50eb62bac5178ae108ba162410587f315de2a0c0058abd08ba16245728aeb0eb628bc10b800b10862bac572800b15de00a43f98a83157a11742c4875b0c1628bc0f081370ade037406c884b0b21085e0d380c684172b8c4ba868b1112145421480d5026e18e41bf80a5034e1104105417784ce088a06fc587014211243e183d112220ef42af402980162af4572875b15d628bc3f98ae100521f6c5778a831352117454c8a9d01be2b8c309868b0a2a08444768789101e013c42e82a10f26284a06fc3f501bd00a6577800b157a2b9457580290fca1f8c410402995ca2b840058abd0052163457140f3834e12b2014c00b157a2b9457587f315de03cc005884915ca002c5758aef15c21fcc0148af081e703cc3f287e3104103ce5728abd0eb626a45418a2f08ba16240d380c680532a0c55e89a908ba1624445888915d21d6c25a886303ca05f40d38553109620e414f862906aa00a44be88a3152e261c0b5832304721c14388882081bf2ba40f285a91361031e5728449014222fc09b80df0785017e5728a2f0e8e09ca005c05f0cee002c2d78aef13522b945758a2f15c21fcc5418741147e013c177880b123e1f845718aeb15ca28bc22486730d2e2b9405080df10262034181405f95ca017c57081a70cee16bc5778aeb145e1e9c2fe8747018e1e7c3bf405f900e3954636834f1a7607342b186ad1af6278c6a18d511ab20ebc48d82ed0cee002c74a85af15de26a45728aeb145e2b843f98f250116189c1c58d0319e613fc5748a1b0e8e28fc2518e0510060bbc72f805f100e39545728d3b18da158c6a18d511ab235ec1d7891b15c22bac3f98aef15d2340c67984a30016200c72f84ff09ce28bc4d48a3f05de38143a3834f039a1ab44f181a70cee3a542d78f251506) (q (ReplayFast.packedGroup 6 0x2b843a8819d1436161c13c81a7007e11b40f285b105de19b201fcae504f22bc4099858704122bb4574806909f21cda005cae515e2002c1448ae908a62bbc57986d31352054c50d849103161d343a9826715ca002c140837b0b4216745748af302a62bbc4d4844915e22bb41b084970a5217341eb80a0801735ec636834f15ca341437d849b007e34ec35689e319062b8457186e506aa3b9410983af1aa215d44a18e0f098e022c27085f115e2069c243838f024e002c2d78aef1cd63bf457485a90b3a1684792835119e6088c5788ee515c22b8c3728efd15d20b1c29282e3088a0ce40c7804307de277411c8e050879088e70c81211d2a0c241ea8223074614dc26d87f90389084e1098aeb15e6002c2d78ae315de2b842d489a914360544248874d04ce002c2d48f251af631b41a786fb093600fc69d86ad13c6320c5708ae30dca0d5404584e10426070470c85af15de39ac77e8ae915da395c1c882ed0be6160474a862b0a6e0b3c13142678f0e1792109caf115e6002c2d78d7b18da0d3c37d849b007e34ec35689e30116320c5708ae30dca0d542708aef1cd63bf457485a91e4a26a450d82670422179474a842f123a3954255838b0922386c3f482ed074638143418e0d07aa397c11185371ce6084a133cae9085e2bb2109cf111e261adc4e4407f99e634ec6828ae506be0e3c153400b9dca069c5728ae900163954210831105d201fa103c54b0b0e04cc13c82130a55002e6bd8c6d069e1bec24d803f1a761ab44f18c8315c22b8c3728355078638643f4808b09c207041698f2504ce3a545778e6b1dfa2ba417683a300160b3c0908206801735ec636834f15ca341437d849b007e34ec35689e319062b8457186e506aa022c27083c3038239ac1d18e190fd20b4c7928e951dfa2bc4574800b0bba1a541c783ef19e622e21e1cae515d2111417181a70c06103c1ba852a85a72b940d380d684cf3a546bd8c6d069e1bec24d803f1a761ab44f1808b19062b8457186e506aa13845778e6b1dfa2ba45768e5707220e7c1c582ed0be638642c082671e4a0a444878121059e177477242cf95c22b8c3728c831af6341463684db19e60d7a133c73715d9019e5728487026609e41c78066838338643e2403f95de099c5788ae5034e121c57081c10c9a2bcc01f8bb1150a21bc38d8a1b0de20a8c45d82a58ea6219a103c9bd040d099e0e0803f15ca0762103c00b0d6e383c09083d500160a447888f1310821ca43ef41d995e61f2c5708bb1150a2ba4437871b01a6286c51282030a721ff4167815315c607620a9c267029e27840a9826683b32b84378867d09022562000c27915e204cc2c3864d150a21bc38d8151034e121c10382a3013e22ec000852a838300fc74a85af1af631b41a786fb09360de47358ae915c22bb472b839108420e7c20a8e1915c6320c3728579032e278c0ec8627071617cc0e08f25034e0a9457987cb007e16bc5428aed03823c941c88e6b1cae2ba46bd8c6d069e341437d849b06f2108420a8c8315c22b8c3728579032e278c0ec8627071617cc1b08efd10de0fb438d839907be0f8c03e84f305da1604512838703da3b92152cd5105a60bb42c08291121e0484578858715ca09e40998a151aa22bcc5748aed07da2b842d78421082a2b8c3728c8306c235ec6828c6d07320f7c03e8cf301d9070639b8ae8807f2bbc01f81b515e61f2c578858715ca09e409982070896070450a87d515d20f0c01f81b515e61f4c3ea87cb03822bc42c38ae504f204cc103844b009e0a921e1caeb095a250414a8ae515e22bac29282a505de0f0a152c9a90e36178450d86f0838300fc0da8af30f962bc42c38ae504f204cc103809f090e2b945798ae903ce07a40ef8aed038210841b082a50f39112e572827900d213e406b403f807e2bbc1b7caf31352034c31b403f95d22bb41b78af1092e108457983ed15de2bb4572828115e626a450d85bf082a14a4383859d0b4200fa1e5ca2514950dbe1b78af315da2bbc4d480d30c6d0dbe579836f13522bba1b7caf315d2112c544852d06de10bc48f891d15d60b6c25584910795112e6798af315d20fb45708421072239ac636834f1a0a1bec24d83791af638144b48c8315c61b942bc819713c612fc72b838b0be63bf45778ee5150a16fc52183df07c6124c355832f1c1a160474a842f1c32388c225836105b5112e792844b0a6e138c4ee45cd807e2b922dfca8506de0e622dbc3d51cbe268c29b45578dfe264c2ab45ad8cbe27e22d3c90f0521167e0e28291911a0a4439e8ee48b231a84420458d95c6223c32c8349081d0e261c487aa844739ac11145819cd60e4434a454993e2186c2a481d286db31b45708ae319061b941b641d383aa17540e985a70d1d15d65708ae30dca10fa2a4cf1f0d0914d6023856e8a5f2bcc29785348a6f22341488ee50a6d09461968e611cd60cbc34a8a1f0b8e172414882508a6f3bbc2a4845f068e3bf42cf44c19dfa130221cc26b0871094612885748a5f2ebc29743438dbe0d0c29b44c193e23b94260457f858e00b22bac9f10bb616bc30c456f888a1ac22b1c35b1ab1154e437871b054510ae2158ae28a3b286430444f39af633cc35544ad95e20b1c2928544890f09e4329445d8e8a059222bc68b01ad11462e488f288830e441ed4417872217d2084c62f082e) (ReplayFast.packedGroup 6 0xf5472f82911ce6071442080df0d420fbc6818525024e063a00dcae3005e00940058af315c2084401e8c6d069e014469d81cd15c62b846bd86e51906002c574842f1caa0454679859706aa13fc49a835b01161ab4150802305da0e2c7728e6b074600bc74a8ae315c21b946418f251dfa31b400d8d03022100f602c8aea8037111457482e315e20b1c0178f25004a002c7358efd15c2056416e801b009a00f2088ce1b0fd238143418e0d07aa1e6414884db0222071208ac025005e2b8c5708af30422002c02cca2f00b103fe0c28158807b082401e40598e8e1d04027848c80a3002c012802f15c62b84579821100a22bac2dd804f135228bc51f4051801600945788ae3088a2ba444782e300a22ba4171842f15e61f2c5418ae10e8e034c437871b03b21a5c101881f0ffa0584112856c80a32bcc3e58639081d00f64668058806f0b1c22283ce805f00f4012800b15e2014457482eb007a1124578802f15e2145c1638ae905d616a45798025007a07f422480ff066610c457785e513c200dc23b815b06161c52017c635014209ec32e81bb0332011c01783ad061a00da028caef00a202842c38ae905d616a457981fd01ea09ec0ca813480a32bac57482eb0b522bcc0fe811515de16a457482eb15e607f454487cb0d7228bc2f2819513da2bcc4d48ae100a1045657780030bca2af436940518da6014207fcae905d616a45798025007a07f4224800b15e228bc57785e5140a2af401b872113160dd432e837b04fe09d414280ff15e20c2c1898407075a00bc2b98345026e1c2a07fc71508ee225c29a802f061a0eb2028c7cb151221bc38d8273144a19f435d403d81fe2bbc571800b15e62b842d481a7022a084c72a8c6d069e03fc69d81cd00162bc401285970d5a2b8457186e5190633cc1ad84ff126a0a84119824f15e601441d783bd09c20e2c0d38d510e8e2bbc50d8ae905d616a47358efd058e145c2228ee500ee340c1d28e0f098e03f415d802d078a17fc2328e5f07aa39cc01e84fb05e60a7c233810f119a0a3c30b89451e3a0a1c396824909523c647828eef1d2a210201ec27d04e20bac5788517058e111419b833f005a161c2d4834b007a23141ec8205056a197438987150a0e0fa208acaeb000628bc0a880d7157a134c46e863282032bc437a87f50a06141c1db896081fb16a40d3807715d20bac57884451202145c16385870e8e286c4d48a8315c228bc07e847708ea13ec1e784790062177c17983e1129a051c08a8137079a151446b85310ad21dac45b83b502d503f65788517058e161c2d4803d0c3e04dc0a3851504fe20942b740778a3e035a028c00b004a084c3a38aef14362ba417585a915e626a45418ae315c20844447874100a2002c5708ae315e200941098af3033a2bbc3a0888f04221d1c50d8ae905d616a44d48a83088a240407e8077020211dc23c867f0ade17940b68ab5157227dc0b287ed0b1e1b3445a87a70f5213dc031410195d20bac2d4810102b605742b7410195d20bac2228af10a2e0b1c19b85a90e2a0c2c188405195d6184c0a8804f0f0e05943a488b50c9e1bf438b840d08f20fdc08080510d9e17f434c86f90ab101de57880770b5205540c2837a81fb1d04571888f0422286c4d48a8302a2013c3c381650e921bf445a864f0e2e23dc475855f0ad2103418d80fd073a1b3c10640ff81fe2bba0b0c7a915e6034c38d8a890c9a0dbc35d8697156a2ae4067814b074103fe109802500162bcc5448ae1135221bc38d8a1b0e8e034c521829f0e0a1a0439d877502d61e943d488bb091e03fc34b86290296261c4c4816115fd084e57485a90e6d08362fe8558841317f41a140f387aa26742cf402595d22bb401280f30b5e108420a40f395de2bcc00580f315d6082451789a90ff508260128aed0c5a2ba209ac1a7041a077c35440f395da10bc574402595e6009455e80f315c60094576800b15e22bcc07c8ae115e600940058ae30d16224207ccaeb0c262224570868b15d203e414b8ae881f31c743ad8a2f08422bbc07a89d30ca20bbc1b087b681eb000c0d380f481e72bb42178ae880d335446ac8237123601a452086af044d028e2d4813480d3320c07c4025804a2bb45798807085e2ba2012caef1af62b8457186e518da320c324834f00d206444f180a7004a16bc57683911cae39ac5788ae91d2a0e7c2108e190c4e0e2c2f987371e4a028c5748aed15e600942d780690e6e002c5788aed15d20e7c5758a2f06c2108413c81330b0e1d1c1f6848d05de0d641cc83ab0411028e69d838f0b0633cc1aa807d04860bb427385810242169a034c02515e6002c2d7806915d628bc5718aed15d22b843a3874100e21234177804f0b5a0d62038c73715d901a601285af15da0e7c574402595de0094576800b15e626a457487fb145e10bc575403f8f4e17f415c402595d22bb41b082da80172b940058af315e20094015cae908a62bbc14483f5136216a40f2402580162bcc55e800b15de00fc5718ae515e22bcc5748ae1008609e40d3806915ca2bc40d382790ca6086c257809f071e04cc574851905d605542c3863b0e660a2c079802b00ce225c15f807500e200942a280a311420c72034c58708da079412a82ef0a4e19b2021caf30fb628ec10880b10c8100fe0058af3157a2bcc572800b15de26a45718af115d2))) (q (ReplayFast.packedGroup 6 0x3bf45728d0504f204cc50a85ed02920e1c153822d1d2a1474772408585c6286c3a384910ee6110c1c2406187b600b202ec42f15d1010e6bd803d0016069c2d4804300ba028c574405d81ae3b940038af3122e2bbc5718e950bca0ebc6a88d3b18da320c57086e50c92350c6ac891b19e60db44a18e0f069e073417389e31caa192c274893509fe340c116835d1cbe0f6c2638233049e13842f885f515d213b477e824700ba001c2748c6d069e34ec0e68aef15e6245c2f282e713c60ebc6a88c8315c22b8c37286491a86356448d836d1286383c2638233049e13842f8864b0bea24d427f8d03045a0d7472f83db048e1d1c50d817d067a2a6c4d48997145e184c09e8e950d9a3814472888d01be172442089550982078c42b868c80bb386c27885c9051e251442086dd1c0a0222021c5a901ae2b9201ec03d15dd008e5758815118e008a01ec00b000e2bcc48b86290faa2b840038af3122e1c6c1688a1b0e9200e643782a4805f2b9409982f48057276441e402382de1172005caef15d22bcc01189a900161d1c50d849115d610bc576400b80562bc400581a70cde2b92015c00b034e2b940118a1b04f62bcc4d48aed000e2bc4574802b15d612440c587530e9a2944529830504d61684439824b08b6231c46e856b0a521734264402b95ca2bcc54f89a905c6113437b88730a5e116c3f0845305c6113437b8ae50356012c1408a1b13522bb42108491004a062c4638061032615ac01c8084804b286c3df402380162ba43168aec80172ba40058aeb085e2bb200dc37705b5002e579801b145e2bbc4d48ae900161fea00dcaed06c22ba4210800715e22b9400d8ae315de001c3328af3153e26a45768361132e2ba42108ae102a2286c00584910e9a0c1412588c70ad625941f283988037069c13c8487095e0ecc04f81890f3a09840ee81db072d002e2d48070800f2bbc579802f135200940058af115c2006c3a38a1b000e2af401582ff15d6011c163802315e61f6c0588042800f00bc50d800b0e8e006c57989a9004a2a0c5788ae1000e0284056800715e2006c050827b0376002c2c3802f14361d1c2248af313522ba417187130332011c07482ff012201742d784131032109401e40ad95d603d451784910c9a034c437871b147e16bc14f88670eea0bbc46e849708f2176445d8202807b0b1c0d382930aee085410f84ef0671001e00d802f00161d1c224802515e62a0c5788ae915c202b457582c705c610bc00385af0b6a161c050827b034e1e7c14f8775078e157c2ad88b71001001e5748025005e002c00d80ad15d610bc72a8c6d069e165c24d84ff19e62bc42298d03094626e40cb83791af6278c12786ef07160b8c1638e1b14361d1c57989a915c21fec0be85b10bca289c51683330cfe034c19f859d0b421dec0038e050fd20cb401e40ad95c2286c3a3844915e626a45418ae9145e124402c8a3f0b5e2ad455c81530c86247c3f082ef092e11e42ad86970282014438285410e3623d400140518f4a1ea416040438fb6220c3338741089d00ae5798a8313522af43b188df11ba28dc46f891f157a23741908639145e161c3ad8ae9005626c41298043015a031a021c8dd11be220c4178725000500b6420853680471124050827b03760d8a00dcaf3005e26a40128f2500163bf45788ae918da0d3c5708ae319061b94324849b06f2006c55e875b11121c742c384b51a76350c3568cf30fde13fc12a81e510c60e9c0218935016a0a842938aeb1c360a7c0da8d511c0a1ffc12786ef09da0b1c222810f0bd60ebc49788cf005a10bc68183a509d61a0c4668e55105a094200dcc6d069e320c5708ae30dca192424d8af3005e26a4012800b1cd62bc45748d7b003616bc2ce85a1004634ec04586ad13c60d543a38a1b0ff605f427084b50b6212445138a2d15d6386c16384450fd20cdc05f833f000e17cc01ecaf313521d1c50d849115d63c947358ae91d2a10bc72a8e050d0638342db402395e6006c2d789a9004a002c57087471436034c437871b13860b444338748803735ec5708ae3190600bc792800b15e22bcc5748c6d069e006c6a880231c323a5401e802f15c62b840128af300462bac74a800b0c2628bc70c801b1aa235ec3728c8313522a0c7928e6b18da0d3c679859709fe1d1c0a880010ff628fc36680d310de1c6c49a835b0322029c70284631a062ad455c88dd053e1dd403484bf1c1a24bc07689a11176043c0e081250d761a5c2f983d502960a44335832a807b34ec07a8003075e073404c8649024e146c1de8cf3014e11a44f184e109fe24d43f481c109ce38141968e0f024203ca011caf10036161c6a88d7b15c22b8c3728c83005e3c94012800b1cd62ba4636834f09da0b8c22280231c3633cc2cb84ff126a0d6c0c880a700d2278c2f787e9017e00f469d83af034e139c70783c507aa0c241d18e95052207142e18d030a4a09e41a0403d9c361fa43a38f251cd62ba457084cd10de17f47028683053e043c706832d07aa3a5421781870521008e2228ae905c62bc4163801b1aa235ec5708ae30dca320c0178f25004a002c7358af318da0d3c5178e95085e3954679859709fe1d1c246893506b606440538e0511ba0ebc0348463097e3834197838b098e0e8c01181510e8e184c5178af300021c6c45d86cd02c21c12011cd3b087a) (q (ReplayFast.packedGroup 6 0x27c30182071a0502fe188829b084a1582056c42f15d1027e6368e05048900f65708ae315e601bc0158689001616bc003803d00ed0256171841d04150216578800b0b5e2ba457282790dd60b8c1bd814f0add01de50d89171506228c326886f0e36069c52984cd0efa1a4434f8909118222d445d811e80df2ba42178aec8057001c579800b0b5e2ba4171802b042e2b84205843512b60ddc5768a830fce228c13d805d00a31d1c36787050e2e25f40d3805080bb002c2d78ae905c60c0c572404d95c62b840b7886f03ae021201ec42f15d100ae6bd802f18da0d3c6418ae115c61b94324819113c6029c679835b009a24d403484e109fe001c01e84e900162bcc74a8bb115722ad46a88ae909da16bc77e8ee500ba34ec1d784e71c1e131c2f8806109ca01bc2fa8e550c02397c70283db111a251430d802b00162bcc74a8ee5000e00f42748d7b005e31b41a78c8315c22b8c37286490322278c679835b009a24d40348bb100ba13fc69d84e71c1e131c05384e10be22ba4276806109ca17d4300806f1caa397c1ed888d122e2a0c45181a70b5e024441689fb0b9e01dc792402b9a0609144fd88410b9e02ac7778f25050e3c141158389049200ac2548e1b03c102465718af315722ad42d780071dfa2b844cb8613005607b4792873f053e02164ac869280df10bc57440619c0a032202ec74714362bcc5418ae1007221bc38d81f30a76017434081070efa22ec0a4883702c100ae5718613132e3c4478986b700562b8c30989971e223c4c35188270d6e23344ec841f110212cc3468987121a155a02eca1b15062b840b7886f0e3614ec4ac8681106210142b2816b0bf6075a026c04d1caa33cc6828ae5000e00f42748d7b005e31b41a78c8315c22b8c37286490322278c053800b15e63a545d88d510b5e3bf477280551a760d541d7857509c2250c1c58e0f0c9617d4300805d001600f457281a70b5e01da02ecf251c0a10f472f83db0d4a223426d81770b9d015650d827915e62a0c326803910de1c6c0d3868109aa22ec15186a6809b10bc574403d95d210bc576402f95de00f4017800715e62a0c54f89170d2e1f843ee800b156a2ba417185af15c20134571840b12b6085c21a8055122e2a0c45187e70d9e1d1c38286990e2e0fe41fb816b116a1dd40b2886d09420334078865d09190156017800715e6002c2d7891715062a7c34b81b5007a01345718ae115d20b8c10b88a3081610d43f386cf0e8e1c1438b816b05621e7c13d40518f3e1dd2026c03d0e8e2bcc0178a83000e2a7c48b86970fc21f7457482e3001616bc570888f009a01543448481116a014420582170d8a10d40d188a30daa1f9c34d877502d501565708007005e2bcc5418a9f122e1a5c3ee87e1008600f43a381b515d20b8c00585af15e2015422682171306228c20286cf00c225f438b870480ab013401e80070e8e2bcc0178a83153e245c34b87e10fba01545784051916a223c3a38ab9156a2a0c48b8ae100a210bc57440519146157c4b6805100ba05ac303858f0dd227d41b3405d911e1d1c50d87170e461d3c02e80f080c32b842fe89590c0e0d0c3cf80db05bd0176091830680ab2b84447879115d20b8c21780dd11460ab4302404d95c2001c0178af315062a7c48b86970fba1f84021803d001616bc5788ae905c6170407f817f06f500f6572800b15d20154003802f007a2b945708af315062a7c48b86970fba06d40268481116a157c4b5896712da002c3b8826f14362ec455c8ab500c617f41dd8779140225442cc405582a62b8a026c00715e600bc48b8a83007a2bc454f8697001616bc02a804c80af31b4641835480ab2b9429281b515d20b8c5708ae300aa256c22682810356213c062898300ae01bc3cf818f056205d44be404d9dca2b84003802f15e62a0c54f89170d2e1f743f080430cca1b9401e8e551af631b41a7886b1a76073457286fb0d5a278c045800b15722ad457482e31d2a13a42d78efd15e20c0c641835509c20e2c2e082ed009a1b8402e8a031e4a1a0c72f86a503c62294346405d9506245c1cd8165116a16644a8855e808718944c6403d885e2ba2017cae9085e2bb2016caf30f960b92005c03d005e000c70c8aeb00162bcc5778a8318da0d3c69d8233039a001c48b84e91af62bc42f289a9034e35441738977075e09e409989e3063e28542f68cf3049e189c2348a1b06a6350c6ac891b03821fa401681a70b52035a016cf2509221d1c68284a31d2a38147068e2306ba0c242fa8289000e13a46368ae115c6320c1b686e50292250c153899d1cc20f6c2e5802c805f2ba4171800b15e62bbc5418007122e2bc42f289a9034e25dc021844d0f8609ec04a805d04f611340d38ae905c62b842d4802f08061aa441287470532260c13788a3143628ca02ec08515ca04e418081570995010e01e8c6d069e34ec0e6800b15de001c57989170bca0b9c1198d7b13c6093c1d78d51135213a45748c830c92350c6ac891b09c233cc50d836d1286383c26385f100863c9402e8e550c9617d4048874709223a5441688e71cc217240304091800e002c2748d7b007a31b41a78d3b039a2bbc57989170bca0b9c4f183af1aa2320c5708ae30dca19246a18d59123633cc1b689431c1e131c119824f09c217c402e8e5500863c945418af1135225dc0d38ae909da) (ReplayFast.packedGroup 6 0x2b8457186e50c92126c2bc819715ca278c026820680bb093c313405593c6022c31340518542290411a83d0809b3b947928e1915d6009c57180071dfa2ba45708947085210ac39c8e05021101162d28006807b054421b8024807715ec1b2802a805f2bb4549897a8057043424540298af60dcc456848a804f001c5058ae880372bb450d8a93005d002e57680e5096225f2003caf300162af4577800b000e2bcc570801b15da2a0c48b88a3004e2b94431802915c6106c314833d0ea2286c0d387e30fca09e41b486a70bf608740b28149116a05ac060402995e62bbc00d8aed1506001c00589170a02009c572828915e1009e5708af3000e2bbc00d802715da245c19e800b0c521f8c3f28a8315da257c4aa89630abe11543f5402795e62bbc00d8aed1506001c00589170a022b844518af115d226a43ad8629096a25dc0da87e30fca1f0c3f7886314360a7c01e816b15d6110c0b9844d0ee60ad200dc01b15de002c579802703ca2baa013c42f15d1006e01d8027000600ac578828915e6002c00d802b00762bc407c8ae2803700a457880270076000c57482eb08422bbc00580070b520554140801b0a1a04cc14680450136069c32288970dea140c20484388053009c01d800315c2001c0058aef15c600a45788aeb132e14640aa82790e660b5c026886315c61a2c3a88a1b00a21a4c38b87b903a101462fe87c0809b069c0028066807b013c09e403b81462ba2015caef0016001c574801b0a1900a6579850d100a248c26b4027800e002c0af8aee804720ec57687d9019d002e574800b005600a401181530005008e028804d15e200a40158af3001616bc0038ae915c221ac13d803b0fa6249c01180a10d6606ec013867a80770144003886b005209ec0058af317622a24570864d122e2bc42d78ae911fa028401e81bb007501465748aed084200a400585af08290136578802915e62b9402681b50f9619ba026c00b15e616bc5728bb10052001c028886b009a23f2028c00b15d216bc0148aed08421052026c281034e09740ef80ae807b11244aa855a804705bc575804f004500b63c2870480532bbc0158aeb005a001c3128ae315c205445798a83122e265c00585af0052228c0268d7b18da0d3c6418ae115c61b94324802d007a029c015819113c6189c0148e550716001c57989171506228c5758e051dca286c312800b176213a40d385af04f2015467983551c1a0bb421e85f51cbe0f6c02e8747012212043cf8711053e119c028877680bb002c5798e951af631b46418ae115c61b94324834f005a00f40c889e3005239540038bb100aa0d5417684e919e63814706843d1cbe0f6c4468ee5014e189c1c585f50c0234ec6a883af034e16bc77e8d0501ae3c9435285cf09b607e2026cae50006184c03b804c80a31a7c4be402995c22b8c016802b15e6001c5758a1b00162ec454181a7132e16bc02e8029145e184c09f8061147e0bbc0058ae908420d843d840299af631b46418ae115c61b94324834f005a00f40c889e300563864579800715d63814497800b00ba33cc5d8805506aa383421e8e230a1e029c31381c11a763b9474a8d5109d20ebc0d385af1a0a035c792802900a23982030c74714362b8c39f8457053e119c34940518a261fe2014c4170c022b8457186e5190600ac70c8aeb001616bc6bd80071dfa2ba463684410f9e22347888f1309b61adc2e78729005100b6577802b15e6002c003805d1cae35ec636834f19062b8457186e50c9200b4053802b0322278c313838b15da0ebc6a88aeb19e60d6c6ac891b05da105c0058e951c3216bc77e8ae91dca014469d834d1286048472f844100c2002c57485af00e1018679287cf05223c4478986b708a21ca419a8e05133901765708a1b15ca000c3a3803f150a1c6c571816f15d6184c5178bb1132e290c0f9811900ba000c38d8aeb15c62b943098a2f0e8e2b845d8899714060e5401180e70e0a1e0c16a405d947e013c16a816b0cb61c143c1831a807f21bc01f4051805a2bb45798ae908422bc41f68aed034e121c1b081e903ce0e4a016cee5000e002c2d7802b15d62b840288e5718da0d3c6418ae30dca192424d81a11a0a15e40cb83791af6278c127862707162bb4572802d00ae0bb420b8cf315d2108474a8e191dfa2bc41c7858300fa0d5c0908e5f08821f3c14889dd08a20f04702899c80a32ba40388f24805b001c5708af302de00b201ec00715c200ac5758ae315e62a0c48b81510c4a1c02016caf315c221bc3e5800700162ec454f871b150a00b45128923149500be576864d03d6119c157402b95de2bcc00585af000e2ba457082e30056102c4ad821704f610d41bb8aed1506228c3f3805100ba00ae003806f09d235ec0178c6d069e320c5708ae30dca19240c889e319e60d6c042893500d213fc01e8d3b09ce383c26380a709c217c40568e550c9617d41d781a715d2002c1718e951aa216bc5788ee500c2180472f83db111a03140058e95000e01bc2748d7b005e31b41a78c8315c22b8c37286490322278c679835b010a24d403484ff007a34ec2738e0f098e029c27085f1015a395432585f51dca180477e80611cbe0f6c4468945075e069c57485af005602541718d5115e2115c681809f13f621040558eef1e0a0e247888f1308de136422282fd017d031679285cf0b92)))) (q (q (ReplayFast.packedGroup 6 0x1ed400a404595d2005400380450b4a0e7a022c0070b4a0054570802715c62bc45748045111e016423e81fb0b661dbc11d80a503190166003801515e216943da4015802a2bba017c6cf147a05aa00ac059000e168c02e8ae115da01640578003002a2bac0138ae315ca223c003837315d20bac2d1821100a616ec2c6804f15da19343ab8595005e04ea057c00706e62bc42bd8ae905d600542d1847315c2009c571851902aa066c2838503033a06cc12f854f0aa225841418256815b024442080670d6a08ac78c807681572ad40be4059800e2ba402c85a505c60694003405995da0054570802715c608445758059008901760038ae905c6069200ac01515d20b8c02e806a811f24bc50c8695048e185c038822b02f602444a28e951119017e3008a19015900f6312803c80bb1694003405b8a4a0b8c381805b011d005657888ad002900a621b8a4a802b00540138ae315c22bac02281a1111e001c57485a5005207240e3876f03f500a600385a506ca2bc42bd8aeb004e2b8c5748ae11036234423e847103f616cc3b7837f0692159c05282c90a9a0e341e9401595de2b8400a8aed0c9a009c5718045000e2a4c01c87470e36286c43785a5092a1a0441787c90de628943f883810c7e19f200acaf1000e15ec00a85a5064d005672a8aed18da0d3c570802715c61b946418649093634ec3568aef00062bc40038aeb008a06842bd8e6b145e38641bc8efd15d20dcc6798747016a017c02e80ab14361d1c575837315c6184c51780150eda1fbc0b585a5036618fc014852305de116c2ca813e815735ec2d281b310360d5401485711dca155417682ef1c0a015474a858d0986152c35f8601088e099430a80aa815b185c34a8071111a08ac4a2809102f502ae73983ff111a251422f8071045605ec0488095070e164435a40a3845e0d7c707822c8137148413e823e812b3c7c36440919e3a1b22042cef11e0901fe70784c680ef3c9427a40719e4a0752034cf25068d019e79285d680c714241d1405587160e8a028c5090be900a60148af2802b10a4571400993360022008c011002901360228007035a2bc45728051008a3b9467983af18da009c6418ae115c61b943248d050af235446ac8d3b087e233c1a7849b032e118c72a82ed15da38643f4837900ba07040038aef1cd63c9477e841b009a0e9452084db0b4a1ebc05e405184f2169419d80170a5501360138ae3083639ac1d18f251c323bf45748e0f02420f5472f82471ce63a544468549128a210430d810f01aa074a022caef009a2b94022805515d2108400385a500da06cc2a581ef07da01442ae4055808a01345768051804e2b8c5708211150a26a43e5886f14361c6c34083ca809b01145728aeb15de01a40288007036601345728af100aa0ff423d820680ab2ba40038ae5008a2bbc0268051004e2b8c5708aeb15da3c9472a8a1b15e23b947358c6d069e320c3728649093615e40cb8d7b13c6015c69d805503820bb41d18e950c02014c1b98e190fd206cc2bd8efd0a96130c137826504d60dfc223843b0972185c0318ab51572019c572854b04d609946798d7b1a763414578807f06be030c68a8493026624140b482bf0461019e707812107aa397c4468e73128a3c742418f191e0a3bbc420817900ce1eec2fe830f0ef1018e50d8ae315da084454189a9007a124405b88dd0b3222d43278681031622a447c88e90abe19d43b487650e1e0b641f9806280d32ba403480070366169457883fd08fa01be2d285b3076207ea034cae1004e2b8c4cb89a915da08443128151008600f42558315016622f43888a1b15da2a0c0038053036626a40138ae1021601a4137877080d31c444518aed15c6044c348810712fa052434f87f701f5019e0878179105221fc1834051808a2bbc0f28aea809b16940034045808a2b940038af106e6169403681b30a4607c42a54045800e0114578804d0b4a001a026c1b30ce10116013804500ce2bbc5708ae30dca2bac0038af115da3954312838b009a015c6bd875102a2218c50d868b110a14440d9883310b210dc0b2870d0e2209b42bd8373113a050a026cae1000e009c5718aeb008a2bb457785a51caa3a54636834f19061b94324849b1a0a06a42bc819700d235ec282842900a20bb41b98ee509d217d4300804c80d3011457684e91caa31b41a7802719062b8457186e50c92126c2bc819713c60bb42fa800703662bbc2d28e9515ca2bc41b980171dca1804026820680cf34ec636834f19062b8457186e50c92126c68281a90af2065c575837900aa01746bd850508520142026c007036613a457586251c32009c5718efd15e22b84282868b0852045c28887390c1e059430b870d0dce127c78e8945111a0f6c72f89c51c463814706404595ca001c5788ae90af60dcc02281b3064e206c2b88e55098615541bf84470876013469d8c6d069e009c6418ae115c61b94324849b1a0a06a42bc819715d60de40038ae900aa35ec4a384290856014402e404d871601340cf8d3b18da009c6418ae115c61b946828cf3045d01360038373008a2ba4578857b09860dfc1938aef1d2a31b41a7802719062b8457186e50c92126c68281a90af2065c57580671af6251c214804d08560142033c00706e601145748af10af60df423d84c306fe06cc1938aef1d2a31b41a780271906) (q (ReplayFast.packedGroup 6 0x42d1800315e2001c00084730afa27ba001caf1000e000423981bf04b20004003801515e211cc03c8aed00122bbc54180530b462b8400588a30e6a001c0d68aef0002009c5718ae115d6000c309899700c1002e0008007002a2bc4239807915d20bac0048aef0b462bb42be802715c60dcc0058517088a03f426f86c28017001c578800108e600541b981b70aa22ba417581ad0afa000c07a813304ee0a2c08040098002001c57880150afa06fc1b9854f08e601e457482eb15c22bb402985a308f2088400880090f2e07d40de400995c2009c57180070e3a00042d181f104b500060008747000e169400b8ae90036001c5788017000206fc517802318da0d3c570802715c61b946418649093600543ca83790012001c1b98001037e2bc400b8a2f1c0a17a4468852308b611fc7728aef001639ac6a88efd19e6133427f886f147e290c12185630bfa13f414f82ef08e200f408784bf1d2a01ac3ab8e551c32178c510892f1af6180400f87810d2a1afc00c402395da11c401d401b95d60b8c0354019911a251430d8071045605ec0488095119a0fac35a401795de005c00089a900162a140038ae1145e2ba42668a1b0e361fec24685fd0e0a2ae455a8a6114c60bbc0fd8aed0c9a1aec011867c802f0174575400b95c2001c00a8001004e06fc5788ae900162bbc50d8001002a009c571800715e22b844d48017145e1244246803714c2298c576805d000603d40528593009e1c4401688bc802f0174575400b802e0dcc00584c306fe111400180f5114e081a005cae915d60b8c035400995de009c571801b132e0004309801915e2001c00a857d18da0d3c57086e51906192424d87951aa20de477e8ae919e6286c27f874710de1c6c12185631c0a00fc178812d037e13f42f483b9097e00242d2800b15d20b8c004806a8017386400580070002006c2d280090e8e06fc5178af10afa0dac049802e80172bb472a8029007a25d4349865b029235ec34f831b0f1e0aa400589ff07e2150c09584a500de3b9419a8f11011d00a65768a9310de00e406188a312322454014402f800e00bc574400980021d1c50d801b145e00640138ae3000e2ba457089a9064a1fec17785a514c207ec004403d94361d1c464402f8b4a07ea00dcae915d6001c2d282e30349002654288a315da002450d874710de1c6c055803f0efa04b4017801b0f4a1ea4206865b0a8e0e8200cc0070b4a001c5708af1004e2b8c0008aef0032012434588890f2206b42be89e915da01344cb83190cc20bec371860d0eb6011450d8151007a010c45b8437156e2aec1d48705029a0c8a026cae915d60b8c00c806a8093001c2d28007035a0064578804900322ba4171806a8093000c00b82068033001c2d28018808b286c017401995de26a4570800700020064517803715da014c54188a3000e014c5778625000228bc0138ae3132e184c4d48015035a2bc45708a1b0e8e05443fd8a3f14ae298c022800304f2205c052831b0b561e2c45e8164808b184c47288ef085a1b3c01786df041900de5778001000e2ba40fd82ef147d006602e8aea80032bbc0138ae515c22b8c00a800715e2015c1b98037003201b40df85a5090e01cc0228ae515d210845708af1000e005403685a506e606fc2438073006e009c57181e700020fb42ae404580022bb200cc0070b4a0124572800715e200542be813301c6015c1b98ae9009a009c00a8d5115c22b8c3728d3b087e31b46418ae500b20ebc467800700ae00dc00c81e51af606e44a1805e80330054003805700922bb472a8c6d069e2b840138ae30dca320c324849b0f2a2b946a88059075e08f469d843f119e00dc7358e951dca0d3c324849b0f2a0de412784e115ca2bc42be81ad00320ebc6828d511dfa33cc0f28d7b0372049c176846900aa1cbc3008e73070622344a2861b008a290446a84db0f5e02b2026c04d0652155402d405f9c3226ba02dc37315e204cc2be82e30e060a7422282c7095a02a402d84d112c1011670c87f90b8e19a40228e050111012600385a500ae2b940038af10afa06b401b89e9103a11ec0f28206806f2bc45758049058604bc01b405780ae001c02f8067002a2b845768a930c9a06fc5788ae504f204cc2be820f0072286c38d8553125a1a02033caf1000e16940df80670afa27a2033c0070b4a015c1b58ae9084219e40f28aea80bf2ba402b80070b4a00540df8af115ca09e440b806f05f23a54636802719062b8457186e51aa2341402c81330afa0d3c324849b0f2a0de477e8d3b075e17b418f843f047a233c2348cf3049e13840338aed1caa13a40a4841b14420e1c153805f15da1d4450d89a900a62a0c451816b0e2e047429e405f88d601fc772805e80df0efc1e484c280cf07ec33882ef08d9015e02b8007002a06fc5788ae5026615f413c85a5142e097202bc06f15da13a472a801518da2b840138ae30dca320c324834f1af6029c24d879513c6001c2d28ae5037e2bc417c82791d2a04cc682857d1aa23bf469d8057075e17b418f843f09c2250c0a4846919e63b9403f8387054e286405185430e5e18041ed8617111a25140488067045601dc04f8f190b921842037cae9000e06fc57885a50afa207423e806e80e706fc0f4852280b319240394045810a0254033822b00ee3b942c24015800e01142d18af108e6) (ReplayFast.packedGroup 6 0x16bc2d4824d009e002401b80330eb600bc015879b15e2012401a802110a2118425d8167052a001415e8a1b0ee60e141ee83fb099e03dc28584850eaa17e408d816a800735ec0008ae9084e069c577871910f616bc2ce85a106e2004c5788003000211bc4ee80390432020404c87cd13a202ea001c0031906028413d800d0002004457285e715e22bbc01987190b5e0b8c213800f00a21d1c50d82fe801b100400c400380023a547028ae9001a008c0088d3b093a1c642d78aef0bce109c43d801305ce278c25f8ae51dfa111417183591caa13b477284bd00aa12dc00186bf1c3628bc026401195e20004331800115de0044004803d002627ac574401180020b1c292844515de0044577801d007e00dc2c38133095a0b1c29284450b7a049c00d4011834e198c04d8011007a1d9c003859d0066286c17782cb00a60cda00ec0010a3e1314576401795e2000400b8ae303fe2bbc57283e7003a11dc23a808d000211fc02c84f9143600a409e401d803a161c578401d803e005c574800115e2145c45882f715c6109c36d802d0b36007200fc0170f66161c578401d80022bc45718047003a007a00bc037009e2bbc5718af10086016402b8587036a00d401080270b7a0004578804102ce0af4571844d002e0004019805900120104571875b09762ba44cc8a1b1471005e572804b0a4a04cc03a8338800f000413c80250599000e0278499000e1cbc30080170005002e0008361001607da001c88d0005006600081b10032058a02dc5a90db100460d3848680130044004405980220c5a026c0110099009e0088026804b0044012400b8022002a001c0110005010e0088042807f004401f4057802218a201dc011007500d6008803480670044019402f8022224a010c011005d005e00b844115d9006e00d8336803f2b8c22680ea803b008400e828d089a011c00f80ef01c10146023802c807b069c028403780221d44577803304320004040804f007e2bac50d817304d2069c1008ae9007a042c0838427108a00ac01b4009809e0c5c01988930011001e24c800680ab3544299404f95de2ba40278aeb085e2bb2027c011007e013c5728a1b0066014e0008269034e09e4028849102ae0982028c0010b5e1d9a027c0110066286c3a3804f092216bc00a404f95da013c00082e115d5013e4558aea802b0054000401386e6004a026c83f15e501262be858a8047008c0004027804e2bca012c02515e500de01b8af28087060c579403f83ca2bca01ec89b15e500ee5d88af2806b1f94579403393522bca017c7e315e500b60fb8228804f06d43ed87c2804b05540ab87ac803301ec04e401386ee0d8436340118022004c1b980010b4a2ba421385c515d62bbc0f2831115e200ba00aca2f00522832009c37315d2000400885a50e562bbc00982ef05c62bac5728a2f0c7e28fa009c001084e1694208401195d216940008373148d00260048af28017056c0d787a115da05c4134800b15d616a40088a2f15ca24a2004c009083100465798a83002a18cc3f2891f0f19002e009800f15e2225c28b88b0801300245758b9f15de002c000803d13d62ba2005c5af00122bac000871915d1002657480251cae2a7c7358aed072200ec000802315de07946bd8d3b19e6073c0e68589004e00b41b08423055626a450d849103161d1c0198c8303021ab44f1808b15e2341450e804309c23b9401a8efd00923c4478984dd0b122a7c013802515da0d84000842300460aac0168aef143626a477e80351a7600ec72b8ee503ca35ec679849103161d1c0198c830302341450e81cf039a1ab404589e3072239ac7028e9513d612fc70c8a210c0200fc004858109b61adc446800b066a006400840499d2a0bb40044045834e2942021c00b071e01f201fc9e31c3224bc05c8a1910560512019c3610002108c043826915e20a0422480970066125c06889c10a5204a403282c50a890096016803b006a2e7c57789a90c5202c448f8024805b000401382690b5e1dc401f8ae8802327c430d8069002200b201fc42713bd009e577800115d2109c5728a2f007626a43a387fb0b5e009a01ec361094d00ee00085e715d100e60b98105020500de55e8628806b00d400085a5005100d601a8aeb14ae296c0008037007218f451780d9124100e601b8001006a2bac572872b03ca2bba01bcae90002168c393403594ae293452d84590b4a22ac36b400994420022017c1c30b7211f415b402d845616bc120402b86ee21ea011caf10b0e00bc1638ae905c6174c572874700461694579802d1512109c2d485af15de00ac1b789a90f5a286c38d82b3116a27ac51c81f3006a22ec0b680cb03ee1e9c09887090a8900be2e98ae515d6008c2d785a90b4a2bcc517883f15dd00b60168aed085e2ba2016c5d315ca2bac51780230b4a2bcc2d485af107e2bba011c0230e322ba2015caef0e36238a014c2ef08660c42011c02900462bc42e98ae515d628bc3a381bf0afa0dcc244802b091a2bba014caf315d6174c572802315d2109c517874715de009e3eb848c8023092400880948047179c574401f95e2072c1a5812b146100664d680188037020c19840199cd60e444d1401787b61d0c1ff4015809e18ca008cee50d69002e0a2878080131a54300888d0005001e02888e100c5000e4a2853f00d202443ae4001800e))) (q (ReplayFast.packedGroup 2 0x9a449d803d008a001c0028aee800f000c01e8ba7000e2bba002c0331436283a001caeb000a000c57780310016016a002c01115ca1d1c5788aef00662ba41718a1b001216bc3b984910009002638c8000800b000c222857e80070004574842705c60c440008003002e0044572888915d20b8c21381a715de) (q (ReplayFast.packedGroup 1 0xfc001400195d2179c0004005800a00042f38ae8800b001457280070b5e00ec57780030e8e286c00a4007800600145728a2f009a2bba002c001034e) (ReplayFast.packedGroup 0 0x8aef000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040010000000200000000000000000100880000008a0100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040010000000200000000000000000100880000008a0100004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040010000000200000000000000000100880000008a0100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 55, 59, 87, 91, 100, 173, 204, 218, 230, 235] 0x840040010000000200000000000000000100880000008a0100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

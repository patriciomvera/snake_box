import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeadce252)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec4e89b)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdfdb824c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12e8ac)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde1ac33863)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd9dac248)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c53867)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x128820)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4346)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc78881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xee5d53a8)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1121df)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x111197) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758723e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2c45682d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2bc4f88f)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdcdb224a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4d62234)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xecdd2254)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe0dba24c)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11f80e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xfbdf025c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023fc4087f)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb024a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c678cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x121892)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x101dfc260)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd7da8248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c460881)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc024e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x120810)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e895)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12681c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x123816)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11a804)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a824)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394568a5)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150870))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfb5ef25c)) (leaf 0x1181d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023e440879)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12589a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac51883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x124818)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x16625449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f478881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12b826)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846f8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc7d8830e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xfe5f525e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5788f)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x122814)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x620bc1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10815d) (leaf 0xd55a3246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5d64234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xeddd4254)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12789e)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc658523e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2c45688d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xfc5f13e0)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043e879) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba3344e88d)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdc5b124a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf55e3258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xcdd94242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda1ac32863)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744681d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd8daa248)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xee15c1b817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b897)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b724c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2644b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf95eb25a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x138840))) (.fork (.fork (leaf 0x103145) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1318b2)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb355f2bc)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f636c5d89b)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdfdb836e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc3d802fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfadee25c)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c440871)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12581a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1288a0)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3a473867)) (.fork (leaf 0x13625449883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1181df)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117197) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be33c4f88f)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdcdb2362)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12d8aa)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728e3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x10615d) (leaf 0xd4da2246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x139842))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xed5d3254)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11f88e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfbdf03de)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2b44e88d)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdbdb035e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104159) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1025fd260)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x20238440861)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd85a9248)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb956b236)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ba354668c5)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120890)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3545a895)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdedb624c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb155b2b4)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd159b244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x131832)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141852))) (.fork (.fork (leaf 0x10215d) (leaf 0x123896)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a8a4)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc578a7)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe05b9370)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4d82302)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10c16f) (leaf 0xfb5ef3dc)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x104139) (leaf 0x2023f44087d)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdb5af24a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x6704e)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181ed)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1308b0)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x124898)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb8569236)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e478881)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2d44e895)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdd5b3364)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122894)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x103e00260)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xee5d5254)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e841) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3345688d)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdc5b1360)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe75c7250)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xce595242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x102dfe260)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x133836))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1cc32863)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd95ab248)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x14227c4e89b)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12e82c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x105145) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xea5cd252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105603262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c2fe85dc884f26944b18652884b09ac315856f0acd108649f8922883b163c2f5441988321bc220dc00912fa23b44ac898e883319f433d8412882f1dd45318778882b21a4435825c88271e143bf8260881f118c3c2876088170cac1f242bd8fea102a15dc2bb057a096a206c3cb0fae102e3fc82608813163c4358566868f0cbc1a389ab129a0ffa203c0dd01be097a202c94f127e0f821ffc709117222021e8c7a50f5209721e7c3db056f0ae415b825a879b1ddc4d343cb93521f4c10487d68793381c70b42c5858a325a1ddc2c519290e261628c9287070b14648427d84fa2eba1bec27d17590dee13e8baa86f309f45d4437784fa2e9a140c28117410dd61408b9e86cf0a045ce436585022e6a1aec28117310a1e1438b8286930a1c5c0433f850e2dfa19ec28716f90c961438b7a8647002c5b9431f85462c7a18ec2a316390c661518b1a862b0a8c58c431381ea2bf2147c28f15d90c2e1478aea85230a4456f42a585222b72142cacf054a0a145604307854a2af217fc99d0afd0bb64af871d114d0bae2fa8a350be50ba6159825a85c716242f942dd8bf215d42ed42db8e0e22e439a42c9995232ac141c71f0506269a162cc8b00023232161c6610cc6199433382610f3a1e7c4dc42a190220c0c17c428d95ea2bdc145c4b913510a1e5bb826b16f10a065ca8595172d09fe5c289ef170d09f65d18271174903365b18b6113ce2ce2065c0cb1699002e0058b5d169a09ec005828905462d740668b0f163e2cc400582a301ea2d740668b5f168a2d1c59c8b2d163a0b0c586427b9646279459240cd969a2c144ed8b0680170b1406682a316420a2458982a116060a3c579827f04fa0a04143828b04f6002c70a8e131505002e0058a9084f709ec54f428b85162aa2143c287156d0a061408ac684fb09f456b427f851a2b92066c2a3051203d41478291166a2cdc5918b25163e2c3c5888b0515fe2bb456f80cd050a09fc55f8ac115762abc07b8aac819b2b3c0668ac8858b0a8c14480f516922d2c59c82c116622c7c58882c395fa2bd44ea8af685832ce459189e116490a961528aab04ca2ab2152c27f155d0a8e58a826d162d0a2607a82a1160103d615182a505120a1413f8ad115a62b2c55f8ac115762abc07a8aac854b0a4457042a3851e2bba150c2a105220a3457142a1851e2bc2148cad900062b6a147cae704d22ba2146c27d05122b5213ec28104fa2b12140c28705022ad2143c28b050e2a9a145c28b051a384c7088a80851b002c547428b84f62a72144c27d050a2b0a13ec28104fa2aca140c28705022a92143c287051238447078a7e8513002c546428784f62a6a142c27d04fe2ac213ec28104fa2a8a140c281050a383c7068a7c850b002c545428184f62a6213fc27d154209fc1408e0b1c1229e2140c00b150d09fe13d8a9484fb09f413f8e0d1c1629ea13fc00b151109f654b827b933e2a4a005c99b150900260048a29001509e60048a27001509de0048a25001509d60048a23001509ce0048a1b0015001e0048a0b0015001600289c9000d09c600289c7000d09b600289c5000d000e00289c3000d000600089c1000509ae00089bf000509a600089bd0005099600089bb000509864d0899d1369097e4cf899b136509764ce89a11361096e4cd899f135d096600589990011095600589970011094e00589950011094600589930011086e0058991001108664ba800a842f23ec005421591ee002a109c855001508463998006841f1cc4003420d8e5e001a105c72d000d08263958006840f1c9c00342058e4a001a101c721000d080637d800283ff1be400141fd8dee000a0fdc6f5000507e6379800283ef1bbc00541f58dd6002a0f9c5a9000d07b62d3800683c3169400341db8b46001a0ecc5a1000d075e2cf8006838f167400341c58b36001a0e1c599000d07062b28002837f158c00141b38ac2000a0d8c55b000506be2738006835b139400341ab89c6001a0c5c4e1000d059626f800682a71374003414589b6001a0a1c4d9000d050626b8006827f1354003413d8942000a09dc49f000504e624e8002826f126c00141318932000a097c497000504ae24a80028253124400141278916001a091c489000d0466243800682231214003410b8906001a081c481000d040623f800681ff114c00140fd88a2000a07bc44f000503d6226800281db001c225800481d7001c224800481cf001c223800481b7001c22280048183001c22180048173001c2208004816b000c21f80008167000c21e80008163000c21d8000815f000c21c8000814f000c21b8000814b000c21a800081130024216800a810f109c004408588360022041c417001102061e6800880ff0f2c004407d8792002203dc325001101de148800480eb0a34002407185120012037c273000101ae0a2800480b3050c00240578282001202ac13f0009014609e8004809f04e4002404d826e0012025c1010001012607f8000808f03f40004043810e0012020c085000900fe0408004806f0164000402d80ae0002014c0550001009e0288004804b013c0024023809a0012010c04b0009007e0028023000d00760028021000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x268a048c33f01222dac0668b6116c62db42a48b4d16a22cf41488b2309fa2c92048c72106322d3413d872101220a4459f8b27062a1a3c146830b054a1bb41838ab9139a2aea13dcb39167a09ec148409196460244592472d8d562944357416982d2268a395c9ad12c218c4174409f813e026c12d47298d7e12dc29344a588ca1292300cbe50c022f9a21cc43913551c9e199825a88ab099439d847908a90b8e2fc82e28e4b1ffc40389b88ddb1bb4566431986322d522bec57d1bb51c8e2be8dd88e430c645ab428d851a2be2347c68f16111c7e0a88157055d1c6e4d4870b10661f4a181c9a906061c2c3ed46fb986a19a461b46f99a661fec69a466f986a19bc61b46f788ce1d8a37ac60f03460984002825e8de731c43718c6e8ddf33d43c38cf68cfb20044dc465380f2143632989a487830f0447989a685830edc160446f882619f41304323814208c218ec937126226e2189ca1105f10b065098398855b1fdc3f989b8854711743ae42898396072412d420f841e26b2143c5930bd50a063fd89a8823f099422a411d823a047c4d1427f934a162c331865684fb11bc4d240f58f5e1eac12e40cb81a6276406c40c999ea0ab467b400b84fe1bbc13e8281051e2e4c143831d0626002c07a828905462dcc5b08b7516460b040648b2516c6143457b40c995fa2c440658b2316c2032458240cb963e2c3458e8b33168a032c5ac431386262cb419180cd16810c7619180cd063a2d145ad800b16e91bbe0ac8bbc84ff2f445e786ef177e09fc5e046ef851e2e3c1ba837d069305645dd428f86921bbc18c8b5b051e0c745a346ef96e20c645aa8b4d16de2d8c4f48b6086330a3c5a18b4105820a461428b28851f0a141898b2e850b0c6437786f3051e0a4437682848de70a3457d46ef8d1e2c2a376cac9008a2b2a375cc7d000e31fa372ccb7000a32e236bc6d7052e331236bc9a70e7a3312363cd630642358235cc6b9135636dc46e8db48d7336d41d28db68afb15f46eb83f11ba915f62be89ac8d5b37dc13c8df8863f37fc0048e00863b0c4c599831f0d1e0a245874313863a1ab414683128d5b1a3c5864159976205645d885b7176505664d1815917651a6e4d285930db2196a111cc35044630da34bc9ad089210c4490468f960a01e4583468796c22d8c2aa854f04c100d6233899b00691a164d285930db210ca341c741104e116c3ae468184da097a33ec7050ec919ee4178829137119d61f8890307c5197633286630825192646488b08c771ecc25684a28c5326a430a8a6f0fb1185e4d5888314be221230ac7d1135106960d289b6838717ac0e185ee8c2334cc69a880913510ba64d6892114de24a2157c2af05d10fc61f883f387e626aa1efc3df135901c6167807105a917662ec89a287e724f41f989ac8c17150c13045f58d8e092c4d145e39346053408ac9a3022a06440b745e1868a0d0c12d45d5873a0e9c4db45d18f361e8413045c193521c2c41087ad127216922d4c9a90fae297c3ec45a78462282435a45a58fa626a22d1c87f135516862a885531371167e45d88b7116a22e4130854b0a9a26e22cecda1117a368a168c2bd05a2166e402880b04c1156640288011016098430489b883d707ac4e981ee88fb28541cc437f93560dfc08b8352808b011423e89a68aaf155c2ac89b88b3312b429145978c2e18544dc44318f8210c22bfc73f04b9157e361855e8afb37546eb894113511596338866b1371158e36d86310d5d158636186aa8abf16bc27786df0899157633a89b88ab71c4c24d8539917e230c4dc453588261d7a299cbeb180114c626086588a5f1644280451b8b5e1aca28bc7db135110ee38e88f10875144e4d286e7098e18dc22841ab835605942904505934a25842c586530cb6131c0f9850192c2105424cc8ab14c622ba0dfc499134506c60df81b089d715c42b344e78a5e14e429242759b8a09d46e3443d828a10f2272c71b114d138e6d08da31192232c13044e184c21c143ed44df92aa257422144418882269226ec92514b224aa220c5930881136e6888d1e89b335b41398d6e8977378425d44d78e1626aa26ac26301a5134619d83da899b19744d244c38e26098225fc4130ec512062408dea897712046f444b9916e22d44dc44258b5a163c212420f87c628041ed420b8416083c3ad44a58d8613bc29244a18cc6197224fc97f12b21b944c741d7934617640eb85d6893b1c4c105849b915229dc456449983c207642ea445188a2269224bc4eb0945125619789aa8927188c2b3444f92d2113a248c9a30bf215a42ee448d8b5e1b44245c5fb0be512262fd85ff1371121e6d083811b4512163bd8a350ef1120e3ae8a670eb512066f282771bcd11fe2c988a688df1b9c228446b8c7618e412e4453882a2482228c961089f164c329444d8d5a2964359444b8f0623543af44498c6e18d412e41b18362175a223c5eb149a17b2222c6370829110e3c08783137111064d2896111e2194c31b8635082a097438c88a6887f268c2eb8a4d0ba908260d6841304c208243ad443d8422098221dc9a70ee6299c3b8442b8d8610aa21cc70b127221fa206c40d135110de20a82ec886b17042e782ea8867269431889610ca510c63df825c885f18c44d6411f823e15f44d5442d8e6e1bfc3ae442b904e13ec29143b9876e0ee42f544299346) (ReplayFast.packedGroup 6 0x1d72469c83108ca12dc365852287f31b0c45143f387f20fca428c9ab103e214241dc83b1349233e4d4894d0e35025635e851a8127024c04a825a919b162c32d48a38b5e1ad244fc9a30e9e27b40b8489382c2058c157466b882619c433548918b7a0554354488d8d52293c357488b837a06ec3fd453f8982150429f488791e20a1a442c45b023d17d62fa82370d5d220e2dd85b904b922060a8825a90ff16d42d9825c90fb117408f4875821a04b40824863821a0524082485b935212bc4a6885690b326ac4a6870b0ee113ae2d984ea90af26a438587d890ab12cc2a08526894326942c584a090a7098420987130eb521464d5873f0e961c1c2bc8260909f217c430825c90871c043bb45b782ba05344d186bd0b6e1aca41dc4c1106b1994411c4cd14961962198c85f0661207e45c88bb04c11c9e0ae814d134616dc2b044a98e0212a2198c7030951012e19887268093012c02483da82cf059c4fa8168903706440ca825e901b092c11b85628fff13fc13d47fd906626a23fdc29b053a096a3f6c86510ce0972335c4430cd6104a3f3c8650fcb1c5c3bb41ff83f607fc45347df840207f445347db9a7e349c6898d168fb326a441085a48faf16bc35e86b08fab16ec28586a88fa708840f346f59a2a3492374ccf91a151b966698ce686cb334c675430b86160d9236bcc3b189d1ae661d8c548d5b303c612468f981e30aa1bbc377180105660ac8bdc8b032f145ee457d82b22f5a297cbc517ad134e24986e51879124e24986d7184d124e24986b91821124e1bb86ad18050dde1ae837717d90d760ac835d17b105661928159178d107e303819b0de90f262dc886104d6163c2b98492878b02c4053852e86fb1ba42c0426f8dd2134a09ac26f026900ee1e2803a844f107c11341a9883e06a207dc41f01f50a16142837c854b0a145a882a50d1e2da2192c285064a0f245a9427584ea15f23e8cd9f1b551f3e6ce8daa8f8f367c6d447c19b3a36a23decd831b251ed66c18d908f4335441c1479f9a62350a3cecd2f1a851e6e6988d408f2734bc6a047919a2234823c7ccf11a051e366798d028f1333cc682477b8592337a162cc5b05891d0e62e82c48e4730c462346fd98663122379cc091835002e0058bf88ddb002c5fb437d96a20c92142c37d050a2caa1becb27167d0c7e6f7831e86eb37b418f43499bda37ca048c09117c10c1e0488bde801702440058be2851f0c1c5e440918dda0d241be837501220a3c5c846ed860e2f32375c30717950c7e6f8831e8903378c240457d9ba615f2363cdd10e4509d66d88274871336bc1c443839abe0e0a1bdcd5d06f513666ad84d90d8e359a26cc4d91ae50b2665382c886f332941bc436799460d9a1b2cc9f06c90b1663682c4867b31ac19e431598d20c52185cc6506151b9661186d7981a1ae65ff86ad97d20dde5ea835d82b22f0a192cb6705490566347815906ee0d745c48b65064905660ac8bb48d1f2d3c1e4cb2716750a3655d828c87772ae4146431f87760c7c3568dfc863f0c7c70243bb87920eec3568dfa87770c7c701427584ea370c35c8dba84eb09d46e543898712370435c8db8871309d46e4438387061b1c6b5438389b235da1bdc37b0d8e35a21bdc4d91ae90b261bd8383059232d21c1c6e519850dee36b8cce86f30de41bd82c919650dee3728cc086f31b5c666436786ce0de41648cb086f31b9465f43678dae332a1b2c36506ce0b2465743678dca32f21b2c6d719910b1616283650de631ea1b2c6eb19110cf61dd833d0de631e219ec6eb190d0c561c483150de631da18ac6eb19090c2e1c1830b0de631d2185c6eb19050c1e183837b01222e341b3430782b22ee2152c2a506f20d9419e8b8a854b05645db428d862a1a3c146830b054a0c1c3764335866a218c4d5467f9b7a0f046df462b90ce15cc31585668ab320242ac4419800e1adc20c43cf935a100c1e7467d846e046c0f746499a6634d4308867c8c771c4c32444a980021d0c38c86fc860726a449c8302894709a425484a280b709a4030805a86370c6c40682f88b4309a431d44eb84d613aa2cfc8b5116e16842cf459984e61ffc42d449f89e6166221dc43b134d125e13484968013002424f42dd85ba268a16dc00505b51026135840889d30b5450782d685a70b644ec82d282db149451c852a82d7268c0b589eb02d909b625a826d0cfe201c27443e187c226b20d8c1b1134510964358424890b12144d3477987c226b21edc3db13590f8e1f189ac8cb7196c4d246578cae269232cc6591349195632a89a48de3001c37845dd8bba268a3bbc0010df91dc644089aa84ef09dc4bb4735800a1cd2211c771134d09e613c84228eeb1f644d447738faa26a220dc843083504ce2ca899f0265133e03c89a1099d1d9e3eb89a8891f000c2474417882e269a3adc77b134d1d5e3ba89a6869f0d3c4d5410584d60412193c273064d16ae13885aa8ea309a402d435586aa26aa1a8c35113550d4e1a989aa828f09c40a3417182e2268a3a7c16b1345014e001805282cf059c4d1474d82da268a0b7c16f1345159e13585668e9722144d545db8bb6268a2ebc5d713451cfe44389aa8e6709e44c54731924a26b2397c009131d1c8649089ac88d321f44d543dd925626b219fc92713590c6649189ac85230f744d6427b84d2128a019c03308d2))) (q (ReplayFast.packedGroup 6 0x1b3c35d86ae95331aa452086b08e7b19645238656852f0f4447e41e9852e1cf44d3403f83d200fc0f74a97934a307c37d8a95985230fa501c9a308ca280a549c0a30ff50c7e3bd8c570f1e0cf426d83790f26336c26c8ced0f6a33fc3e08d0f04ea346c2408d2b063e34f425d8d4d0d8e0dec493c389146e249a548c02f032a05ca4ecc93f13b129462c488f10bda29442f84a8f8bf2161c2f9444f889e2692213c9a5099218dc21347b98f72132413d466f986a30dc337867913712a364c1825d08d6142435449bd873e26f2545cc45183e30a2544c85d08b3207c457411f88b2047a543c531131609822d8c5b108a91d3e04c8a848343268c11e874e833b06740d089b6950b01cc3a84a5f8716097c4648a5e950728dc6c646c18d82235c3994a818966098253fc50b0a12097253ec28b0fb1277e06789df01a129ee3188a7992c624b2534c28305a5158643f8560949302bc0528a68915722c452488aa94e31afc25b852294d31af443f86aa94cf18c44b0892c94cb202c40f800380060b8412f4a6380f21a1252fc00304c1295603c868494a70efc4d34a4f848e07a2526c113069d29163718a0b11190bb647882ec8857119421547d58db21f524f7c02700461d324edc6d90fad08363b28123041a09824ebc9610e41066e5f28be70336068c12f460b8a82182a02ac16900aa1d3a071c0e101c626da092c109024a0412229c9ad12c2114a4dac5030b6a11dc43e495984e2098241bc82d106e26e2490c9a9127e276a3b9c9a913ae1dca33fc9210cfe26d2490c9ab0cfe366c3e88a0512411e8627786b28f3f19fc4ac89ef1a02343c67d879e8dd719fc49044d992b21e82269c95909b10eee1dd86ea86172554185436792aa0d9a146c3bb051a134c62a437992aa0de23bdc9550ef50c1e1dd8306851f0eec1474159851a0eec0ac409187760242249c3bb051a124a2bec28d077615f251fc28d0776134c627437787760a341bb435d87760a341ae432587760a3419240cd87760a3406646f380161bca13ac67f04e90e2633f83888f7b27bc3de47b593de1ed21bdc95906f50e0e4ac8d53070528e64f78d7e946f27bc6c04a3189e613dc12e4a29906e1cca386c70d135100960b4802502dd289e4d4825d14221bfc2d24a2584c2207c38988ac81ff18b431786d90b2607fc12e888301fe0a1a511c9a3047a05540b44a1b8e3225d2509c77314b61d9a508c7b10f660972507c961138324e44e049d9904a2762211c9a708f623c42114a0d986a088461b4a0b8c622692504c9a512c2164c32d454996c615245b04a07903e217424c45638c62158c36d8a4f0d5128162ce8da494071b2c2eb4a01851a0eec1ae86010a6527fe420881c93ef1c3414585a480cb01942d249f5823600c41d6817293db1954529850c850b1b6c31782848ddb1cdc39d825c80170eec37689f517a627cc4f6800a93eb0c1c00549f393422efa4f7cd79066a35ea1ddcb85023a2e1a146c28d08ce0eea4aac95513510c7e6fa831e93db0a3c04848f791ee26a24f5c601178100ae4d1802b074627a608d816893cf161c30385f293cb26a425a88fb901618520e1c9a7079a070c2094207840e22ba208c8fb13490b664b1841105b1278651b852493bb15142a389b893b726a438689d9896e16924ebca390a2d27563b1876508ce23740b44497898e125a4e9c71d1165237646e89d0887f268c46d857b087d27461d289aa838b07142f6405d80d20172103c207114d27361fe83e707c9272638982da938f016412f49c58bf2161c1754951882625423cfcd0d1a3a34ac3cf49c3882609843838764937f26fc4d249c190ba1cc24dfc9611199253e4a7876491c71e1447142a7854e097a16ec9a30bf215d416e8a2f0bb926f61cd89b6937717e413049b59b361f4449089b39b4a369c2438d951b2d14c661a8673186d0a964d284130cba14c2142c4c70a19033614280cd054926c62098900935f335c674461397ca184c5f349a197ca06645f3499f9a660b9c69a489f805e227a0f6c589115e07b42f9499d9b12365a494c2870b2624a24cdcbe50c1e2f9a4cccc0b1825265e4d285870be607842664995934a161c32d81e10be5264e0a182609323046c0f4498f87de0f924c6c31700e3035c038840693132624266498b986a19dc61b459b9a66166c69a4989828a04fc3b34987835e05943b3498582360d4a4bec659038a14324bbc517031616924bac6ff0eed25ce0da81b704b525c647189a3074626ac38588dd024525be4d3875714c20f324b6c4710ead238e23188e3120125965f2860717cd25666aa87fd1aad255664c870d193515a62b485669253042c2f9479f8f3e1f6c3d08d4d0f6a0dec494495380f20b3a49bc661126d2546130846f0e0a253e5178762919b269433188cc9283159c12e493d84c6033a49bc667137124c66958d3c80bb01743a8492b80fe26da388c9a708260984388875a881f236c20749298f82360449089279b1a24966cc8da4924309d41c484810d8e0d2425d8374922319941304903982630a2480c75f14b61d8247ec4af04f510ee23d843a91f71994262865891f3168c0ed873e83e726942c386630cb5071e0f981c70cb5048e3ae81230ec913864d4840d057a12d427048f7857a0984382877491e70554477c3a308f923ae4d4870b129a169246cc46511b6) (q (ReplayFast.packedGroup 6 0x1ba657386e8851b2c44592828c8f232b9c3c844db95ce136a0accb1102b1124e5888b25092515f6588857c947f2c445928a3e86ef2c44592837686bb2c441ae40cd96220332299cb250a651bce59286f280172c940058c0918391206596848089772cb425d4b4f95ce34325a5cb25180d2d265928c04813b2b9c687406980d2017c04e4b478486064c0b7445588b611525a2c83108ce148a5a1c83111d52d064d3871310a628cc1e643e7935a0f9c1fe83e29223198c4884b3f821e041259ec11b07de0d3a495c351125602161a7808506a12cee4d6820f03760ada59bcc4118161ab259ac93913512cce10e89b68d731ae418a43ad875a05a21a5c3f306961c2c39f407780ee01ac12f4b318e162c12597c9ad0f5a2b1a50bcce3142e3392596c9a51bba25ac6ef4a8b985e2a2a595c413052a269a295c527145a14aa10fc221043e097a594c1b9146d2c9e4d4870516192c965fd8bfd0c6718cc4d24a1f8c6628da4f8c9ad143e0f6a1aac35513e20d42013c02704bd1d264188748963f269c3898b1e964716c42354b2195063662440c15711011b5e36b830a963f11e41e64b1d8e260f3258dcb110c02268c0cd8a9d15512c661f781ee962f0cbc1f789849157081410888aa962b01e40674b13852a269a192c32516232c8c27e8b24961f28e46764b0d935220c425b8614930b26ac1d189849617023c17c4b09865e0ac44c74a1f943e0f7a583c6230c4a09722a4c32f146d0c9619280cd0a922d32582c9a91042145a3a4c45b0ec51d1e3a387490a452c0e0ad815f05752b560368ad4809f0b84402804e960300cc018876295ff11e427c888495fb1afc3964afb8c4e1cb257cc315187e314a56ac2e709d127664ec89a892ab043c1a7433d935212dc4ac431592aa0c52162c9550dfa30bc1628c430ef6315c3c7833d09b628e43c98ced055633fc3e08d0f15aa1baa185c95506152bde4aa833c8e8725543a14af592aa0b124acc9a9127e1692027c95904bd0136027804d02dd19fe6ca84d31b3219fc3e88d890dd6361c2ce8da4834700bc0d181a08c571634315431f92aa306437e8c2d058a1f2c18f4af388ca268a578c83108ca148a4ccc9ad127e1e9c3984421935a1eb421042b9837a0ae4039805a92bb1be469147cb98862a2c37d89988f9326b4318897f12ba0cfa231c41308de118c480418b83161f2c3e4820c95df0fbc20182b103720f9223ac47515c52ab62398aac95db162430185f2932f26944cb8a3d132918665f2861917cd1e5667a879519ed29ce1f682788f9b1f343e585a2914f229c53988a8945f186c36c89db148602522eec35f1b290a9e6d08da311962b92064ccf519ee032415345db8bba28bc2ed48f781b603ac47b45ef88e617f42f7440d881a26a2540c00504c11036540840c8e9718c43a54acf93521fd456745ad814e02c42d685710b1a2b82575c98314cd174667a85d119ed17e62ba86630bf216aa574c5910acd28ae5658a2b10a916662a685988aa3152c2a884e292ab31841258c5e8123255404889fd17b502460488bf293fb2f945f389fd17a52b9e68482b51a0d2b966d08a131b452b8e27b888495c31fb44a04adf935615ec385846988d229cc2d14add824e09823b8c9a30066091c0b8474b8db216f4354450393561dc452e874a89ff13fc281825c95b7065c0c989b695b312b413d4ad782ba08c256acd1b1b4a34ac6cc8d3d156e2a0a397c9670e5d2b4e4d289610c422334488865a959b11ec5664ad19a7234ec37c8d230de92b3e384877291b31c0446c4acd8dce0a1a565c4b30a8214a2564cc35043e30da51bc9ad07de1de237ec6fd185a307a40ec8210f5a20720a9c52502a6148a3dec2390f6b06e411845a78b4e1aaa26cc4d90f790e0e1c187bc86cf0e0c3da4315862a0d9a183c30717e525560488bf48f7b28dc3de44d3946e363a1bcc4d31a6e352a164c37912aa0b246704abd86f2337251cc37919b5134e2698a3886f7353c1bd46cd9352166c30686090c91092e12586cd1345214e42989a695670304559429781620a5a507c3450666283c4d54a7990622af252fc7a714f129161318a448f431b7c3d049f5848e27d250dc737143527064e089ac90eb283c4d647e78c3626923ddc7bb0fcd1ffe31284af0ffd05260a48874924726b449c885d124512a642f84a887ff0ffc4d545b188ba16c2509c38d14bd27b650989a8894f187c25384bd04f50a1614289a486631eac19843f187e224241ef458187761602051c61f0145278e4f689a481a3035c4f180d0958f24fc19f4ac582220982561c9ad0bc20a4255ec4b715792b062098abf88c21d8a55ec70b129a1f7255dc7ed0e610fe627d86d90c620fe255cc9ad0f4e257c4e04ab79a9a0dea55ac47b0bd52ace4d5881f0af21dc2558c5730acd2abe1038260955b17f42f84a79927e1ee63108a78866f0cdc19c825a814712bc3dc409d81461d4204cc099013a096a555c70b11b1273e06a89cf01ad0aae26c87b485530aa415589b695530d741bb853313422f4a553cd39154b28e46a484d295472a7c3544aa18a4e28ac29449bb8bfa26ea54fc62f0c5a097254ecb6301d22d82502ca0507110aae67a82ab19ed0aa667b8cf505522a6e37789a6942f33d450b8cf685571e1c15589a6943316bc36c86b08aff1d042bf4779935a0a4450c87788d5f) (ReplayFast.packedGroup 6 0x12041a4409d813a1e425a1c09d1a392c5e04e8d1a860f0c1c5a5409181222d2a57bcc5915ed2bfe5f88b4895df25ac4d2431f80160c7a4c4c98913490c4e27d82b106250eae1d589a894a329444d443df87be26b23bbc85f0eed2b465d089a88e071e943814ab3968e268a4dac74115fd0d2e46e834a8347068c4d148f781da23da415c32b15dd11d62dd847489af0ea446e83a309ae120a30ec0e715650a5e05282968b33218430e42e785ce3652275cb431351101e58b89aa870f20ac2cc42b981160ae217fc73b1369065631688610b2213aa03bc11d05fd014e56889a88087010c03b402f805e037c0ca803d00a50e161c28387080d2bb60ca8680899320844ff444f934a18bc26486d9089d1b463688aec947f2d4c6d148e787de0a421bec37d11cd026e26488fc80cf026c02fc06700bd0c2e51f830a97572eac6d04c319182368a60dc9a512d21b6460d46b58db2186c35a4c2b85622ac2613c6d90c361aa2384cc3f0d710c5615e881f0e120982146c28d06290cde1f78337052105960b289ec8efb1e14239877c93230fbc4c84c258f2634ac1558d3d156e308e6ca89ab1b0a16745d649258f8224925e6c5330d1d1c5655b8bcc8e131c543848734983b26944b484cb0dce306e2c989e2939705bc4e5874c84db09b42214b4f99fa2d3a608c407139d2f0e1588bc2981f1b6454c4c0d80f213a21f5cb6301de2d821d5c4b5101627b2127c3ab07d6093a604c2630461093e180824f04f11ffe26387fe97671c143bf876281e303c45d94c07927e26b2602c96b12c227c2601c6ef176927c64d682b113e1300603c82d497db049c08185ec96171bec61046819b42368c271838d07161a02573c41316392b962308b66944b03b406d80eb14492ac618b8b0a8f17134c6cc431389fa0c5c18946e9846a08c230ec61d15610de63c586e906f11e5659c8bc117da14cc0028ae686f336546918ad10dea0dec33f8a8306f236644cf87d115ca3694375478b99ea33dc3ca878a97ff1c642114b7d96fa148a509c8cb14252b162918ac50a4d2ff66748bde97f7095c5fcc97304612fde4d5811b07560fdc1a74bd9862e2f621d6cd331a6a0b9616f82e5136d00c64d1803107592ca659489ac96bf26b42018b5e86d3315c57b42e78bba0da41aa404f85ce013a58cc11b16312fd636c8a9f15312fbe5f78b4897e7266c5434bed96722f044d18533155225943434beb92e62d925f4c3e907c92f8e4d5832b16792f8620f8be697bf33ec5a74bdd8ce61332251c4bd09452c160dd81bd04b51f3606684971699192e4d5870b104223ac4a6864b0f9a2c120cecd331a6a2dd417282df03392f6603982ce96b720c45ad4bd7835a1f725d5cbab1b452f562c588bb0af2198c2d54bd1813e2a125e7c53318292f361c18aa50cfd2f2e36f8ab4979314cc3564bc7878e30fc2998a0d03352f166998d35133e013a5e1c31701420c4a5dec58b119612625ddccd919d1013e405804e810333ec5a78d1680fb01f4040816e94a324e45284bb9925207b25dbcb69000a2a1a5dacd23185a1f2c62b8af7147230a461f878d19da314c67f8315013a335c3c88ce90f3d0f1e60a83c6966f001434343c7983e2a5c6148b36826b04d41e3475198a60c5202fc05f0ea12ece07989b697630fdc4db4b118d7e2c421efc3fd07d20f7a539c24914e52abe14585a483db07b45574baf813601cc0674bad8f822a0c492c9250dd52dde11b81b916ed2eae1c5838d04bd2ea614182ce96b7104c5ad4ba788c21d7a5d2c9ad066e28da530c9a7057a1c44130841314c21c1439a4ba38db227125d0c70b127225da568cd191a4e344c5684ab18b222ac25cfc06d139d2e762c588cb1151293604380e2929726ac1f78a4c928b252c4a289b8973721f412e4b3d967a26aa5ccc30104f12e5e18089b6931319944c442058dca1ba2101c2050406145a5cac53910061cd25c9c7f913d922263848888972307844d54b878e2a2e1a50cc63114312e3e089810488bf117c2a1816c971b06e43554b8b8c6a2e262c6856686ab0d544d54b87919222a25c2c60b02d92e0e385861496f318bc5bc4b8180f223f25bfc0e301952dbe5258b6e96fb04442934b7b85120f6a5bcc4c915b1031e06380c502d12dde13183228fcb092c11b86b28b530af425985a88e071c0c3f24b43896e2d0a055c84d107e12e2054c0ab01512dd64cf825f16e734cc1708d3496e306ec5b24993932a1a6c10389930a192dbe06d80eb16cd02a60548168800734cc69a899f0006166a5b6c0c101ce2d9a24bc4ad092d294638585a48eef1c0c38c87768c0f181c5284acf959e103247dc4b311f52dae303860f04c12da661a821f186d2d9e40f88b109321c4c2c5826096cb04340824b5f8562083a5aec58b09312d6e480846108dd279e4f38a8f02dd078608d8b1a838b07840e24b598796261c1304b579062289a550caa10a52119c0b44b41968209825aacd3305be34d25a9c8c1118e26e227cc4f908b6148a5a8c56b04c128ce10288ac910b269c1e68a330eb511de23b8884965b2324130478b8f160982592c92904c11b1e08c85ec89771b1c25d4b1b87e624e41a74b11896e234c5a2816895cf2c9458d431f95ce2cb418f467f965a19fa554cb2516222aa2162cae7165a0b123cfcae7165a1e7a500cb2516222802375cb2d0dd5)))) (q (q (ReplayFast.packedGroup 6 0x268c5ba819d113d01961c980648317269c3c2896f02021d8a032c065076e20c44d289a305260efc4d3814d0e160f040f4829d11161ddc0c58b49166616542c5859104ba2dc43a482bb082631243ee418b8316222c62882b1134601944d08bc10cb22ce4192858117de20c460f89a5052636b46a2870b09d6302c6098b7918960e3c0f48cd117820a3c048800b18321bf461687cb0ef60edc2ce83bf134e1bbc6ca8ce3134605341e089770b4a1ae41458dcf146e0a441f08d850b521d5c5da486392c22b445b3475783a630d235cc85d12c22db45608b668cb3268c123814d071e222c2d482b90ff516a64d18b3110c501961c980648877269c425843a8aaf1ae4585828c83ff11e4571412588262d0207fc28b0e3501960c580ff00ca03fc0c5812480cb0ac438580651856222c4198c4912ed01961588295134e0f044d289a303fe07a43bb86d9048e164c38585570b5211e42398a9f10a630ac15c883311161fec624826b021a1c6c0328b4b02522f740f845a9934a1b644d388870eae16ec2098a9f038a282434d896b041d155e1e08295134e07a44d182470b260e541c782e108e61dbc40f849b18990b8636c89a70b26268c44385ed110609a43fd810d02de181c5738b6a83ff0a544d381e907921ddc5a584af119e30aa0b2c4b5172504961e083b513460ac40f48b5f1272100c385839511160f941f68125134a18c449c86d9134e1c2c4b181ff18ae05941704125824a1ff461541258a2e019409242e1928220c43f1851682cb269426287f902ca1962121c977041a145a0ffc269084e30f43fd41fb838a196a07fc9a50782090c2c982e101fe21744b088af0db2299c342863112f225fc504859f02862a2423089290d42155a07fc0ff0782090c4d282e1056220c43858c4d041e25ac0fd8777132618bc1b541fb942a269a07fc3c1048626941708593106207ec42e896103fe1b6407f8a670d0a28240a18a8908c216a449441fb8782090c4d282e1056220c43858c4d041e07ec4b580ff06d516a64418689093d0dae4d285930db2196c28681430b4a080c2568883132a2c92170c88b18a1090e418870b134607a41ca829d11160dac2018b5f05620f9428b85a507da0a2c09283b5134e20c438587bb0fc616a2092c2b10806222c1c7839507660ebc4d1831715aa0f840868b7106de0b4c17082e504860094092825e87c30a6c5e887fa86d70fcc49c8c4907c20dac15d4c57934a1b6431887bb1106265a0c5c393031530ee4d3841310a611c420b437b9a720dea0c5c9a31042062c62b83bf134e091c0a682b91116314442b851909ae1fec5b88b31821a05e40b74779811a30ea0c5c393031512a646888b50e7d0c9e029837a8317269462b888b077e268c5a782b1041e0ff427d89a709521ce43858c510ef22cc442b83ed051612b40c5831705620efc4d38739077a0ec44d1814d05260bc417b8a850ff609ac5b8810d04ba05e4559816f08b61d2417289b704961e1c19380f302d926d636c859309f620844d18883136a213c12e8a9f0ace1f9408e816f02e2119c26b4c5d957a33b262dc47307992a5e4d285870cc62a5a51ec3450bc20adc5424941934e104c388847312dd211e44189408e5f2604423872e899b28f42664c5982a22d923cac335065e18743ca4c5798b2315c1e089a507260ac45a784a90e16264c25687d91116314262cca15134d264e441899298af288439c89a50db213ec410870b1346315c510873909f613244c18b5e98af0ac45af8939130618c4528881d15a22cc444885f5051612b41908ad518ae21943f688831369315e5108b5f0562268c49683a905360a7417b888b150a096c086812516e200941b7825f05c20b621d4c8dd07520e8c39f85a303b608322d4c9a516660ed436c83c1110611542c6862d0772265c23985a90e21001e00389b898ab207c42788ae969f24e45a7418b8d06213c0c54a338b2624a42f9860304c1155e344816c81df307c4d28c0b17a62f0459c83250a5e03ba1a5cb630aae2d820c5c8dd07520d2c45d818a8d0723741d486828fbb12cc3fc87dc8f2b28cc13040ef8f2a1ab40774c2589b62c5c6124c5384ba213c2b985a298a30fcc49c8778915722ac1304b4b9106097423c86d9050d022e0458b4a989f186c488864c989b083c57789a50b26229a4c9c20f15de269436c82870b2624a423c884f153e264a624c3f312720a421bac593040d0d261a4837496df164c5a44a2596de2892623c5891151311630d86d90d6530260dc8237013302646044b3b895a16921e7c40316760f3a54bc4cd147a07ca22acb331462115412e4605952e1d42301c6030c0a26e261ec59516e12bd6418845b14e103be36b8531141a2bd45b18b610d0e03bc0028b688f431afc3d04c3b847a052c6044c39819a14ba619cced17e333fc58b4ba185622e825e3c3c7178e30fc299800517e50dae1b58b7097c30a241914ba188060f6a5bcc14b16ed2d4e5a18d2a969f21745754b4b80e6035a5a4c9690e3a229a5a3cd2d1a79067e5f2819f17cd0d961b28bdf169e1bbc67286e49477302c60f830a8eeb28ec3ba4b3389e62de2111cc35186e088c5994af59782268c36b830b13161d0e5f08be489db2f945b58be688ef1cec27684768b5b02d431a85ac85931d0c164479195ea0b223bdc7430ef5120657a877a8693) (q (ReplayFast.packedGroup 6 0x351415a83bf19c60edc6ca83bd13422f04147809100160cd448b829317ee0d3c1a880851256078466882a916aa312c689817b13f207440f281df0b520f820bdcc0b182e126c61686fd16721204192878f0b02136c5f78793063e304c3e582ab1b4630a41b48a3919da33fc58b8d2b1a7a2adc33f8aa51a72349c68b8bdf19d2335c3a88c3f13161baa069c17b01a505e64d189a5135a258431889c113560e8c08d87cd009e0efc4d38179134a26b4434886b16661d5c22a47cd8e620e4c58d4179934626944d689610c6227044d583a30236348c3e88bc1051e0244005804f076e268c4d289ad12c218c44e089ab074627e454b898305360a4c0bc8c0b182e1bf460f8c2d077e269c3778cd11a8a25e44bf811b1566361c6d68ce3077a37344d0833517ee0d44495827316aa344c0f08c4b09021e3c26d8793055619bc5f785810f9a1d5c4a947d18e620e4c58d46eb941a284a337cd95183e269460987cb18520da451c8ced19fe2c5c6958d3d156e19fc5418aa51b3234e43e88d270dd6345c6d28bdf1b4633a44608cd70cde2be224dc2fb1561078614e89a3074627e424d823712e605ec2d48a93046105e64d689a3134a013c4b08631138226ac1d18a97130627e408d8ab3077a24fc0f08731048e00ac19a816f17ee0d3c495817903a20c3c17d8c5901260abc17c499392e62b5a4a9c0cd0f9a2d3423b8414920b26b44c18b2e91eb29ac58648f382f6126a432ccff01391f765a6835c8f3f1b5c37d8a3a86cb1c2c59e40539a463344029836516a61e7238ac9a30746126a029ccd106ca08145a180531a561f6c38a449b934608dc24d413d8b3a269c6ca89a500fa1c2c4188dcf08a228240a186b880fb338c4d38c1f134a3344601404f8f3e26944d18631135a21944d2804f00fa1e7c31889ad057e18b409e87dd142a269a432c9ab07460cbc59e47dd91ea2d2c0fe839318991d76385875c8f3f268c3ee89ab074601f43cf87b3135a0cbc59e479f934601f402788f5134a1b643cf87dd135621944d683a3065e2cf2432c9a5050e1a3419a8415122e11e407e86a911e6269a3eec07d009e23d44d286d90f3e1f144d682bf0b26219409c850d12d61f72432c07d009e23d44d286d90f3e1f144d682bf142a23d44d286d90f8a0a1c4d38479109e133c4b587dd8726083a3e2c85d0d191e7e2dd807d0b7228444d6804f13461e7c2dd85b9142226b415f89a50db2164c3e281390a1a25ac1c9820e8f8b16ec2dc8a11135a0afc47a888303fa0e4c626479f93560e8c1978b3c8dcb1f744d344cf934a164c49482078a1a081c32d426f899e09bc3e244f989f203d2102c9a719c61bbc102468d934a25842c98451141224a4103c143040d126e08d816e876b262c5068742809f013c03e849b057e100c510820e86230bec18882f8809f01f424d89a50db2247c3d987b11236220c54c89a500fa126c14d829d05120e3c1da89a71346013c5f144e594622bd224dc07d135a1e9c4d28631056a1b6418b8952886701841f043b993460e8c08d8a22809f268c11b870b02aa1ecc3d888830f4e1eb431882b50db2028418b82f903d20e3c419804f08f22b8a027ca110fda09ac2c68b890ff60f841dc811d00e60a2c239802509d2013c314440d9062116c241407d934a268c03e849b12d2164c03283c1135a1b643188433089e1a6c55c814313560e8c272811b081913962dd8883082a1392206c9a50b2625a44948997040e098419a8b8706a10de61bc840c8c1b0abc542449b9442268c24d89ab07460d7c1aa44e7857a1834156449b876a01f403289a5134e26b449c8963072a2ccc4338865110611521cac6310e61017e02f825a86f31c143b9436b92722e42170c24713d1071e18b808f05f103465188afc80fb01944d689a3134a264c318887513560e8c54b807d0236258434d86d90b2610cc0a183c110620b841038335120a21a41a880d10b7a2654130870511920dac24d40d1934a164c4d689610db218c434d84330286268c43a89ab07462a5c41882e1040e260c6a2811b1b9a071c03c86d90b26268c352868d0d4e08dc14383170be605a40b78045083e119c29284e701d203420e3c1e118962f041478bd317b62ce4192852f15fe269460f8091183230b43e583691346302c6098c29178e1d4455e800b0dfa0b244d583a31b0e18c44b0869b0db2164c21981431b5a3654691833510d221ac23e8293134e338c66886ef16961e3c6768d1319ae144c67f8b1709b633a451b8d2b0f3e2f7c372879d0fb6368c15581c706f1081e4578207038e0982170c6d90b2611845f689290d421a2429241e1935a24fc398833510d221ac1a78a3103be2c4203ec395052a023c4d28065135a18c44b0869b0db2164c219814300f20e4c4d389a300ca26b431888751356046c123807d074625841e081e117ee02140f48731062e21a4170804508f6033c52680d6952f26b4318887513562584395833f066a07824a9c37108a20db44a94a898826275251bcb4d01dd264e51089a31326269403289ad0c6221d24c9c9ab07460d7c1aa408b808a022a19ec83106790fde1fb8b9880db01b406b418d831a2c5460d477985121de24a0c41515d501964d1806513560cbc1d18b3c919f18cc31383da913f183c2f647dd8826316a3abc5bb1106105450d4659934a1b6430d8a96833b) (ReplayFast.packedGroup 6 0x5144f642e59066090a003c80105ca202400347038dda1c0a2d1c5a30e7e076c23742ef862e1fec1778073139d28fe15a85330536027a51dc785157d28de2598bd70a4d28860a0808293bb200c4ee45578926155a4e5c0dd173d0c2e610830a82ff28fc6d040d39396268a05dc17f01a502de05b80bb02d1286e19a832f0e61254e0308952942b20c424f466d8cda19aa509c329076e0e62102ccd1040927e6259839e90b726a43d7885a93d31c64421419b833618044d1453b80f214ec06749d7935a18c44eb49b58c621c82170c2e1134500ae4d18247005513e618e84f88a671eb418b82f8851b0c941dd8bdb17de14bc29983c718160a3460f49978c6606e4446496b927e2502355c6ab13551e6649b879905850fde46d875c873f20c42328520863326b449c8318849b0e7c12683f692a7046c52743198fda0c62337c9ad082a19ba460c41515d122c62ba8c4e915b098c5f047d380c61f4a411c8dd07311f463d68b4e8f9b136c3c947bd8c662e322b8c9ab0ae221842d147ab87fe0982362c6c50a85185e4d585771176185a3d2c4b5189d0a8e15182428eeb26ec2fb4757927e13823a4cb0511cd1bae4188aaa8d57253435546b989de1b0c0eb86c3170910864d6862713061082355c9ab11b62b7a33fc9ad0c4e24fc139466f92be0ba232ac83108ca120a2c2c6c30b0910e64d588db0ae2219c21c458594621aaa2a1c82f0a8515a64d68627158d150e4bc89350e65015e02b81e68a631b0c277844c8147142405144f984ee26e2215c4b70855139627082bd0ee90c7e0af831e829306ec0a444d58d9e1ac2260cdad0711126e32a865714ae26920dec1bd00b5116e20089b6854729b43d780f50afe0a8a22ac6bd160e1aaa1dfcc1307272a543a8430f811a0c3a096c15b037604b45c7438f8b0a15a21abcc311b410c7e0ad825a861f057413187bc855321a450d4273867e29dc18c4223935a2174395421f987e2bda0f0c6731502087a0efc883184d07564588a4b1159074e51c8c3282f703042bc8c4e82f311842a18524827b13dc57a411580f2020e41189a480a71b3c32d4043871e010a027c3c51421010e021805300ca013c1c989ab1b0a020c6d6870b077e269c15f83b7134a0f040f482931116312408a888b13f2268c12385a905721fea08ac831027a26ac3d587af022904f66a2813d169229ac3d287a90b16164430a825d096605ea09ec9a513f20efc4d3870b03d2222c1488831027a33445e0828f0122002c4d189a116720c942c08bef18321bf460f8c2d0f961dec6e783b70b3a36540bc829113f2077c0f285a907c105e66058c1316ee05e20bdc4130e9105e6625807c827b30d4298898b03aa074c544408387261e9c3d68d4507820edc1df89a7134a247451289150f6618c46d6870b13f2268c4d08c1f17820a3c048800b03d20a4c6688083111627e44d182470b520ae43fd4083967220c435c8083064a02e425987230b022fbc60c8c2d0f961dec09e87b114de1afc627857309ca284209ecc0b18262ddc62586d9027904561df89a713f2060c4da40838e1614c44c584130e921d8c4278ae48087014c1f7832f1346046c1a7804f076e0d5c03283bf134e0ef41d889f907822694385832f03d222f44d1811b15660fbc15f82930536222c14e898f052225ac041891d0f5a1e9c3d883c5116222bc50882830b2a2dc412d811510621ae422d8a3102a629c41258b19062e01cc012804305ad04561278093136e027617d830f05f1026641884f8810b062426a4053871e013c02989ab1b0a05e404289ad0782269402783b700a626ac42e8961077e269c5b681790f4e1eb415a89f91b9a268c60f8247022a000c04e83931346091c4fc829b053a25cc2d48098813b312c1df89a70dde268c12383b71b5a348c67183bd076227e41498cd1013a04340c1816e813b2ac4180829b1346091c6c28d4517820a3c048800b0ff6024c0308311150a344c111872309021e3c26d87930556308c55b8d3d1a562c5c67f8ced14720da46218c2d182e302c0e7817b02d102164d18b39064a0edc4d683c1077e269c3d387ad1a8a338c3858831010a27e411b829b053a098c0508bf8810b312c4d189a1178216045f789a5183e0a3c0488c19185a1f2c00586fd06d20b2437789ad10ba28942ce8dad1b2a18c46e6829303d2334435c80b913162ed46098c0b0db22444504405387260214385804f077e269c37789a5076e26b442e896107822db4512817913460e8c4fc87ad053636b43d38d4519c618c46e689a1183e2f04147809100160a4c0f48cd103c2312c1398b3910621a1c19286b90b0202e44c584b317de1c8c60c8481185a1e3c3e58369147233b467f809d00a629bc35f8c4f10f215cc15440539816304c6148c3f0ea2335c02986d70d5a2aa436c845109822d32154c40d142109ce4d1811b048e060c0b7417b818a2ac2042c9ad134a013c60f8dcd02f21eb43d38d23010a1cac4bc897f056a05ec0278179056a0e4c4fc89a30746046c1a781d103ca077c2d483e082f7302c1c98bc1051e02440058c170dfa307c61683bf134e1bbc6c389f913460e8c08d8ab3053636b46a28ce3077a0edc4d0829317ee0d444958cd104e62d540f08d131896126c2408b390f1e0c9426d85810f262fbc155866e810b361c4fc89a30746046c559829b1b5a))) (q (ReplayFast.packedGroup 6 0x34cc4008d348ad326b43d38568936f0afc3d3829086cb0e8c1b2476793521d9c03244318862114a3b3c70d0b491d06131855686d726a431487670e1a0daa373c92f137111d63a084748a7f1b9c29f485585ae0b4c03c8aef0a1914fe23d88450a7d1e365e986010c711ba63e5836884af095c37446c9875e0ecc4db4365865e0d9214fc70d053d0fc657783f086831aec36489b882f326ac418870b10aa05e447c826082930d040a447898f121e3450b8cec8f07190c107866d95de1a6a335c8f1159914be192852e82f71afc25b894d02f515763c187810cda15743354b7795de083a5bac29b053a2c125b7c413174e270a5b6c9a901ea13aa585cb0b0ded1e1651d878508c22c2a5b3cbff134d18e65ed8bee835f06bc30a4583814e02c405a86390b05228e36c88a296ab0a2c2e044698c6226921d6c4691355091617c8311172d06764d183ad048a06725a9cc2d18852d3e1f58bb68bf3161c2fc4b49934e338c3778bfc8eeb16bc3ba4b2999a228e4594452d896e14b259fc97b0e6528a6364897914512cce3058b1a965336144d38ce30dde33b43c78b289663207c0ea44d189a226b24c9c9ad07b626942c98992965f1ebc24b4a9593260f6a238c47115292c6e35f8b1a8baf175c4d1465f84c22444262865e8997269436d84cb12f92ca667f8c24804b046c01240319346046c0184b2587e60fbc1394b1b896214aa58cc3c10731175e23285d68d73268c3618465142a20c432a842d0e0a21fc35c4b15968a2bc40b44b11807e271a586c25d0dda07fa585ca5d0ebd2c1e194839895eb1eb44914aeb8226005458283ef007d2ba64d18b010eca23740b3440b8806102a551c6d91545134620184d095cf196c0a1850c95cb268c11b816695bf0a4c0f486ea95bb11741fb443f9346119421f4ad587e60fbc4d487ad04e515fe052857f10f91fe64658c46804f016401347f1898a1fe43f84385934e20ec46682a5168109e61c280e28483090413c4351934a163436c891109990cb64d5810f065a0d42563c8dd07820e624f1c9a515de164c4f14ac18822104a23ec8dd08f90c664d687b106312afe2088710955700f4065490d87e624341f14a6594ca26b2554ca5d0ec52a9611b8bf895430e8c5094a9787620ef44db4a958f0a105a549c345057528065bc8a009513164c3ba4a6586760a6c14e82890e7928064d68a0110d621a45184a018d4e269439589a88323096c0258b3e82e7064408b817293f70dac03a898492eb0ad443a89a892db269c3c2896c8e8b1bb44ba44c98e8a260c28584c9135121f62da887c853f119c14f876293d326b41978b28939315440bf499395de100c45349478826272413047b5846e1ed2476c6d90a35239e0b6815315b91cce418894711ae1b2439948e5876e0cec1cc43658e1a0d923e1c47b11e21072004c8ed00111d8642287988cfb26b419d8b5e8c1b02d4058811d02362b844d54009909a002222dc7610ec90f661fe845a87af268c08b819101a50f4e5008aa9134503fe47389ac8187262c4d240bf89de12cc418854100bb1194361852c80ab0fbc0dc867c805300a419789ab12720cd402a8aeb134901561a287fb00520d0c049832f135624e41ec83d7156203fc306404f852a269a014c3450686024c1ec802904ca1784030860c80530d143fd87a707ae0f641a28343012601741978a1108721eb414a89a713561c2c19d83d3072e0e4418b82f90ffa269402783e1051602fc01480c30c52015453282d4860f0c1c5f28091051e2f045df89fb17cd1e5615a87c2860b26a44198304874b26ac1d288e48b470cec3ca42e58246168a151c2fd05c9063e15189a8831b063c0c64557812e264a146c55705191ae635c89a286f326a4418837889cb13944d449d598a626aa0a5c14b181108ce1198bfa8c97192c4d448e1929e2752224c94f13a90f1e053844886ef0ddc1e348c1814e23023a4c74913590cde19b89ac8dcb0304372417b81da05ea306c00d0c190f3e1e789ac8cdb0944336485f90be27a2299c2b50a6504b61a0812c83ff16ec0ff409b8f52026a254c4a9135505960b289a88e7b2e844d6433d867a26a21e1c3c107851b1639e89a489bb13744d644098b721022266c9a5099a196a29dc6e30a7519de47086c483c319dc0f042a98f620aa2542c7a916650c6e41c831a85030a046994a6f8036005c0cd45278a4e092c55049c786a6271c0b74a6d895e0194386895886ff09c41bf826107e625da264c7a30991059e0b389a2889311245c44a6b8ada140a428c9ab10ba24ec428467595de19d24dac9ad0892114a2d5c5770b55250e4da89ac8eb3250c4a389b884e709cc4d645838b0615b442347558eb2104c3aa815285030a0469a49c7804a271a516c295134d1d865168760932708e44c94395935a25841ca472f8db623b439749d1934a24dc30d808291bf237c4e84a0b8dc6098c5058a9894af23c445344098c7210223ebc6270fad2766506819a92ab34ec552441b93521eb44ec40dd93560e8c4aa89aa80db037403641a98dba106a0d3c1a9034d1e6639c881c8f2f1ce423142c38f321e5c16147cb9826269461787ca949f23c45b74a4d896e20942934a4b93460e8c08d881b029a034a1e3c32507762f6c5f783c68e7f220c60746d3856a023c17e853285bb268c2d782dc828b1b4c226413f827e) (q (ReplayFast.packedGroup 6 0x562314cd01162d188e6808b428c3f33fc5a1460d957a33ba2f1ca390f11176e6208af68b6731043a84307860e305a2c1c3071831002e183800a8123024460b4581812230622bfc09100150f4e1e9868e8a930f4c35643bb87a63052192c3250b01096619283ba819b03342c0418d983a0632129c5af1511017e04f805e8437094c10d825908861ce44a742ed81420bb22a1c62f0c5a2d2a1fcc0a70c190dde05a874486a3188c1a8428d86ee0a321d0c98307f1089e435822681130e84044453f8ec226a2084c15b021113c6278853e8a1f054453b44d792921b02261c2b112e9125e2a489ac863302cc18c4495814e15fa249caf51359107631a88c087ef02e437240138566004a1ecc7b3092d0f1e4338582873f003c575439d8e6e217a0ffc73b03fd026e30f809a87031ce44ff433990ba0e52185c6fd06150c361b4879086171ba43c84305819a0eea166c9a5183e1bec5a9422d8c3602c42d9856f118108a61f983ef09b905c60cc816f02e2119c26b41d9859a07643d887b31236247c14a89a711060a6c0f4822903fe05545fa89a484532c34135809f0f6a1cfc4d241d983b21b8c48f891b045200ec35442298f661ec444141d986161ecc13187b1045208b43d682b5062e028417c8839178607a43718305122a247448f81d886170a544d341d991062694586858d078e2b9c32d82eb023a07645ad841311ba11240b7870516d50c262dc86df0f850c16182830b123e246c3d987b1056a0c2401d856086170c1413582b90ff50c163d88a11052a269c51885b0859b0b34182826b05721fea182c9a3060a0b3415a830983721b0c135803b15e20a2c1f043059346247c48d87b30f6200ec2b042ed89fa1582172c3fd17d10b3650887b114620b320c9c49303250b364d182950b62269a165c5db13450b1e4788aac84930e044e942278b1e0bb20f6c9a7088626e4474875a821710742c785f3021607b2112c90f12122a620f7c5af0b7a23bc4d141e5958e0a6c18f41e391e217bc171826083bb0ce44a541938f3e0c2a0c4c6cf13a1059e3b884d701a504ee329805a81f7043c06940f99072204c17c403b807626a206ac41315522dba044c8dd07462bcc241407b929e2ba201dc31301f201ec15c803b04d61fea01dc1e900f60ae414d888b0ff60aa453f807b18560c0417d82b1106200ec01482b9134a022407080d502621a1206acbd704ba0c7c07b83f701a9022603d82a9106200ec01482b90cee26943188bc7011204c434240f9852a269a06ac9ab161227342008a97137a0e62044c317056213fc27e8bd704ba273c18f80f700f20fdc4d58b09171e0b3416582c70b2a215432b86e30dba157406589010312208a03dc8310076269431884fd09de13cc27b8a41052a10541588317134e07a444582a9146221fc135838f0ff60f84039828b073e01ec06b804501a901ee2aa854f12a100ee279813b02ce064c15489a3134a18c45e384fd09f60ac418b81e90536222c14e82f90076059c0c9888b0552268c0a682b90052091c3fd826b04ba03dc26b85a8807713bc27b8a4114621054135859105de017c1f0828b007623741d18543135624e438582e50c52116c573880703c500ee03d82a91462164452082b1134605343188bc7007613dc08d860d13561a445b2870b15ce28ec503403b956627bc0448249060a0c34184803b01f600d407c816b0a1e15542a78197176609841ec8b09092a29ac4d54089934605342f1807b02d22acc4f78467006a148401c803b0aaa089c186830501120fb40ee81ee83c71b7402941dd83c208920c9c295134d059e4d189a5178e1a1409881670c62164c36c8ae7055223c45eb8883132a21ac49484c304c2207c464840682cf0a544d3413b934a18c45e38295134e0aa432284fd134a241414a89a705520ac418b82f9111607a449f89a3029a059c4d1824700520ae40a682950ff6269c445826b055216a41d184d7135603dc09d825c82cf13bc5208a3104d60bbc1f0807b03ba078c0f28b5108ce059c0b88391073a0e9c0c983d907c92d4625b8bb30a4215542a78b51189d191634d86850c8a04c42048bd6938f2e0c4e345a98b520e62544c8f10db22a22482c5090a16241209dc4af027629425ebc8f11695035606a89cf0dc6221a24ac3f3127212541f24191910206425e8c2a904b92f1e4b089a4970701d41a74761929a2e0a283c9ad0f4e258c26e41218a0e260c3b04109821204841a28104976b028427e844c974f036c05c86d90b261dd25d0c2b10815290e3588a430d652e7e1d1814d07312dee5bd89ac94bb26ac49d885d10a2098452e861c8ac713bc2b1415388ca054a41dc9a50c361b6c41d48f991f2090a5ccc2690ff50f8e4d682b107c52e5e39c87bf10bd2c1e1db8b06972716f41cc405f855e017a261c8f1134a1a1450489610b2624a40a18995098622ca52bc59314ad2e4619d83e494db26a43d389208c6f29b44d444978c6e125a5c6c83114752e260f48295082d2e1e3838735100a26a25c2c2631549105e4d38413082e23c4239885296cb05344724053934a1574029844294d722ec5354013802600445e84a77868a2d92538c04b11dd25ae27d8a70920b1eb44b54421935a108453b890493c310544d6452993c214a22b9c9ab0ae62162523c5ef148e2ab206ac31701a919ce33989a4959b) (ReplayFast.packedGroup 6 0xac421584fd09ee13cc07c829b052a07a44d38421109e135c36c8a9911e203442c985df0e320e743ef81d5079a255c4b3859f083110ae35f872c883310642214421853a1a3c4d54099813226b431384211351026604c842b1351026627d86bf0a1a26a44128a4d096e2df404c46198f52269a286c9a307460cbc0a68399030626a4412896b08ce05aa04cc9a9096e209c4d580990a7e06b440f4099935626a427584b70a1a0262309c50d04b9179e30986190bcd1f6e27780e71481187e69187db0c3e34aa311cd230f3a34ac689860c8c3f187c44486228c07184456686028aab2d8c2aa8b60820320c40808b7c8f53104c58e82608d9b2d8c5b083eb0aaa2f12301c6030d991b3e67189a718ba1b3a3bcc2b1056a19fa39ec08f123d1c1e3d987fe89ab1adc26a40c9986e19cc61a401f803e007406445d1817203042e84017802e006406446f193520af418646cf8dde2fc2019c03316150ce619c89ac8c3b1fb428345e9876e0ca45cf45e79502066a2dbc713170d15ce3f688f88a77295429d827e8963132c55f44a7956e373c5d644058d6e1b3c33086f0862712bc18687f5189d0c3625787a913d90b0606080ed116103ce06b80f300760cec5af4101971a1bfc51840f39352035c2f4833b01e620c40808403056228b446785b7052a23944d2888b11ba100c19d873d080a07644878b091356214438584a7081a2752079c0f30c362692079c5b70581035e25880d709de2d3418284fb1a8a1cdc27984f7135220c42f480f313561aac385894d109e268c5e0861d019a16045898a01189636b414a8313134a07a4166830d0c361e141b4859b0ae626ac42786c112d21434208881e8ae7348c6898b28896328b44d680d70c4e13cc27b8415134a25842f4845a846b26b44af899881e7035c01d829b053a1a3a06bc5e90ae603cc2f3847b135203cc4d68317134a186c2f489bf127e16dc4188101096e1afc022823501d6288433284b1189e023c04189a3023a01e41d180b701ad08d64d280f3135a258430d85e9137e26a42b985b710620404130870501121c1c382893f106211941168293046a2eca383c1e905262ecc233816b0e0e0cd422d470783060e622f3c9a5135a258430d89ab10ba116a2f2c9ad047f230c42f423590ce1bb2079c57308f603ca109c81f0a1903ce2f289a50c3617a435f86b303d226a407989a5135605ec18b85731062040402280a1127a0a4c10940f3862e15cc4d2861b135220c408084b70bd20a4c079805d046a050441a4235934a186c41884b711a6017404780e503d2273c383895081e70cbc2f489a50c3616dc4d488310d7e01144d18b9f053a0a6c429832f0562179c3bc88ad05121ca411a823f139a03cc54b48538bca1aca383c0790941179e13180a1019515ce14a89a68a1b26ac430857288b7179c4788473040d084e03c89a50bd2186c041865d0cca2444383871305b6116c2f388f111a2235c286896713a20a5410988529443269430d8a2094bb2b9c1304a218cca288458d44b1934a244413080830962050402e478997b61e2252ac9a512d22332520c0eb166528e649b84cc942f189c4d6439398720e4a509c665097a020a4ffc2051a3120b65ef86228ebf20b43c0875e870313ec1c0475793521e9c3ab438193060e024fec8771b09183666b860c93d72f3c5e64629960a2e92306c60d0c51276e4d68a110cfd236627e8a3101f22362461c7b30cfd217e20a872a8baf075c0a9452d8a5a268a160c33b058115ee46182608a5b15ec2eb4103874626b4197868f00de2cf2080c103020214b23dbc0c101ce03b452e47379b9e00ec6e647018e6e1c021c0c7b707011dc64d1825b110200aa347c68f135903461e480d08afb21743b882228aa72f4c322857d10bd154617481d9125905fe2a884e30aa605fa4dec6f91a46349a4baca5501ad033e53180ce80230044007815114e11d5e3ab89a887af268c1d183d692970b3460587ca8a5b1afc2964949848e046c1d18059829a2a42010c0590042097a48fc31718210b7616e89a2923b16bc5d142dd8d7a0b7229ac8dd1425054e0a985348703209c1c0491587462cf2487c9a710d21c6405989a903b20dda23fc96108fd0fee4b08a5680d70fec1f48b9080af01ac02b47bb8a922f2454e87428e031c043dd490590622942010c0270042035a064c0c9153523d614a89a691830c943c68bc08c8b2f4c322462997e218a4444ca1719d100964d18237004921ee0aa82370461219e4d487b316750b46168873490bf2f3c4f583ba8baf268c46d85d6904716e431543f587ea2ec2409c0df1555008e40d825f004605aa3fcc8a90ff22cb2095c12b02521bca192c32517de2bfc4fe852e900f186c4ed47c380762bea3dac261103e22223cfc6d703362f223c8cbcd0b661c0a3c4cbef13e603323b8c93903b2299a3b0c88d1345146e361851a89cf1fdc30184e68ea3217433e47258e4a26ea365c5430de510fe365843e8e8b1c2c410876489eb13d456c4703983e2f22379c9a50db21432374c03b0c621aa2372cc29043d1b06381825c87272f3c1c946ad96ae26a2348c87910f6120a347cb05092d194e1e48b6c819b03345f78aff13fa30e2322c30517b62bfc3c68bc1187118be4d4870b129a23d4275462d859a0da2185c6f306150c362bf85810dfa0b341864159860a))))) (q (q (q (ReplayFast.packedGroup 6 0x26a4068815d15be268c1d18b9f0306010c1a680d281cb0e6c1d8839881a3010435f80bb01a22804351852c81a3269405d81e9052a0a4c4d389a902f6234c25b88310e161ca44d1853f11e206b410680d10bd221bc51240d791ba0e8c50140bb817626a2063c5b5023d02ee0638041134a02ec131829b053a155a05dc295134e02ec11688d3055228c2063c04102ba26ac4d183a301422e7c14d829d134623cc55240bb808227a44d54099817e2d6a03ec7130efe0b6a020c0411351017666889a719c61bbc0e9404180fa269402080bb018d01060638adf008201f406b898300ba056c0af82af156202f4177405d818e0a544d38099135601f406b81e900820a4c58388e30a6a03942f4808f062e26943138961045a017415a8a11054211745d989110d3501764d382a9134a08b44b0893f0d7a189c39880f7095e0b044f68465106228c4104805c81ef227415489a512c224fc35e8627082a21fc22e81d712021974595813f0cad039603e80c70d7a2694313803b11d9035e14983170082023c0638295134a269c03e86770d7a026431380d712c208b411f872b11861de437685b51492117407e8895113a226c44780f909aa1ac422583cd0dba1e0432e8443093613e44048c0c81af031c14a89a700fa269441881e90339031e14989a900fa269404c89a3029a2a844d5857d0db21c2c3e8897912fe189c02080d7056a1ecc3d88ab1110623d43fe85990dda284435f844d141203dc1618762817708b43838295134e0bfc5e8409980fa02ec14a89a510761b6c4b081e9013102ee14980c701761aac4d440bb93522d341828bc1019a160406389ab1896269437d8c1f0afe1c8c6688481008201f4313857d0fa235146d68317011e130c6898295054207a406b891b1b9a02ea06bc4eb1355031e4d2804100fa0c5c04789a9127e0a544d380c7045a039415a82b101ae0e52072c9a500fa031c1168041022a26a414a89a7011e0c5c3138961054207a40728917142211745d986d90b2623c422d8ae70ee903964d2804100fa04544c189a9018e0c5c0f48ab1045a0a544d382a9011e189c51881de81af0aa431384b7146220c402e80e5139e01e42d0887f082a1bb406b8ae283bf035c05e887d139e2e0412e40c780fa26a431380c7056a20c44d189a9127e26944b08a1b173e248402140c7808201f408a8983134605341d18ab11346046c0634115934a201c08a419d8c4e258449f855110d21af401d81d9111a292422a8415095e23f425182c10c9e118c2df864c822b26a462589a50df6307c5a683050afe1c8c6688481178203342c082cd06d2178c02089a3029a0f5c1d1807d12c236543138d23127e15f42a88dad1b0e0cd4434839911de0ec41de8043134e338c3778b0f10ca0454386841b00f904566a281150ef2344c5588bf10ffa0c04695819d0f3a34f41558ab7150624946e6873703b218dc0ef42a590421e5a03ec9a900fa1aac14d829d0d1d045618b808f139626946d08da317560a9c1c5838d1026199439e86e30229044666b8b4880fb19f44d4829303d201f402089ad052a0ac41ba89a3029a0a7441889ad02220e742f04111934a1b6c30d883b134e26ac385820f15de233415287650ec6235c4688ac7070a30ec442811108ae0464426883f0e3210144e884b9098e184a1cec2b913590dd614d829d0d1d01f64d289a9008201f46d68c4b17820a3c2bf8b4d019a160437e829319a212046e7883106ea13ec020807d1356186c275881915f90dd66a2829503d2344c05dc9a71356312c691817b0f0a166c3168b2880fb0c5c04789ad0562268c0a6832f0746093c5cf83e707620ef407189cf017601cc069810f0ff5010602089ab00fa26a4275813d0f661ec450888830c562692162c77f0e1e0f32020c04100fa0b141ba88f5055226a21baca31045a2692162c04111a626a2020c0410bd2268a020c293008105ae37686188083269402089a88133189c0f986850a7a105a020c07d127e04f41ce841900fa04f41ce823f12f225fc49f89611b5a373437d8cd101ae365404c8d45167209642bf8c4b1a460a544d38ce30dde0aa40b584ef09e61a543508a31169a105420e826b045a16442cc8317072a04742b589a31782361c15a8a3f029a0e8c19288f114c611fc1ba82ef0b0217dc141868713de180c16b83bb0082344c5d582c4883326ac19c83c9142105ae49f84b70c4e1afc4698b45134605341d18c45110605ac3d9818314362e7a1cec83100fa24fc25b89610d7e00ec0ec88d316fa0e744d1807d03b220c449f84b7065e1d9c5cf439d93562174385817b14f228dc45540d18d7e12dc418817b158901f633e807d0c36269203ec293134a01f418b89ad0562034414d81e9073a0a7434740d180fa234c4d4407d934a312c6688b3904b215fc5e083250b021bf424080d11b2a026418b89ad0562373c6a286fb08321a8427784fd09ee13cc07c829b169a0a540f4829d134e36b4210859d0b32213c3c28a310d1e1c646c2807d16720c941dd8b6316c2153c4788b30883336b40f4829508320a6c14e868e883326ac6c2859d134e1bec6258cd1167209642bf8bc1064a160437e84811346268406b8d950132373c6a286bf00fa2f3c47886d9188a177c5108bd50c32104c20b855508c2123c29b87dc873b26ac0ca88d881a3269406b8317135a) (q (ReplayFast.packedGroup 6 0x36941eb8d89154e349c6898d168413361c4d58d23167210ac1c68da11b460d5c3408d27118e0d2c537820889cf24e430e44d79b2a14044fe842a89ab2c3438b82c089a726ac1af8b251309132649c81ff10621c2c5868a11095a1692246c7a7066a21ac4348415146212b42d087e906d510261f988668417119433b883103fe1e9c2d788f112be0b8c154866f0bde1cc412e897f125e163c20485f313a612342e484890416110c41e838704c112ee30f8d171a4e0e3225cc93903fe20c4385877310ce0ab436088d1078e120c2308ace89630a4c253c83103d21e1224ac8f10b26111a22bcb7303350e361558ab716421f3c21582751b42368c1a4838d11960ddc0018456886f15545a74193969a2ce44aa8aa70dea0814366819286f30af41bc44199b0a362420c843704ea0d245028376883b0d2420c841c88ff0efc4da44719346022408d887302d2119c241446d8e16236c32a445d967211745e44463843e283423140f990ba275a073cc0b167209fc6098c2908da039c07580c301f111b6605827f182630a45e9852f0e861eec23640f98d0e03e2236c28d169e1c22231c21f0bb6262c3a18bc888bb25942a487bb01d61a1a22dc48905d5113e2ea86c9073110de2ce840487cf1a1c2a443bf8e321054478847e8627258c478871d0b261054459400f934a164c4788312801b003400787fa872f0fac5b4432188e6227a189c44f086d0bbe60f8c29134a2be41da879084ff0964460422d90ba08b2129c9ad12c62662127cd1300b9052e4d3884b029508b649f862112c215420d6cce319a22c3c08881ac83bf0c5c4e541d38ebe12220d6ccd70c46187c21540f38f4603ca003c00714d103ce4b480f2831b18e41df411587e62b0a051cb210b3a028a07dcc5d19ae188c67482ab17be1f0430f811481e71c7442087f081471f0407d409b81360a544d3409b813601044d487a3014626b44c1867e8147026c02089a901e626ac19789a501460a6c14e82f50e91028e05187a3127e13244a0418b8f362d1c21541659a4e17440404159819a27cc0ac41238f2624c415584a681f70dd46d280fb0691026e14a8041134a25a430d809b134e212c36d81e911e206b208ac375156e05941a440fb87120d3204dc0f3135603ec4d280411352048c149832f052a269c4b4861b03d2026c4d188f1173e010c38681150f4e24fc418818b09c2145c3f4827e822b03cc4d589a901f62694020812305360a740e9409b853a0a6c07d89a5008226a4091861b022a297c01d809b082a1d045244165924e0d3208ac0f3008226a44d580fb134a048c14e829b03a503ee02089a901e626ac14a89a70e3a269404789690c3607a408a89a301f61e9c49f86d9143606244788b9f0eb60c840c640fb81e626ac08a89a30746094c4d6832f049e03945cf83bd18560ac417d83e701c62b6c07d82ee822b07a44d480f31356094c14a89a7011e01044d289690c361af422d893f12fe25e4154822d072e0c5c08a80c10aea23340ef83130d2a01145cd411585261e9c49f8165134a186c4b48a1b045a269c15481e90826118c41e87e30fde0b6c12e845d120223545638937022a25bc4dc84f908da15ea231c9a7082607a438e88f10eb5116e07989ab135a0a7414d81d2872f1a8404d887e84a705344d189a9052a01044d3815b02be023c4d280f303d20a4c3fd8269072e1e9c49f822d0552059412e845d062e0abc18c8bb308f2094a1cbc3970536057c4d589ad16061d2222bcaa7071236244d9445599c6269c377878e883b369420e442b85562adc210c7c1164209d46d28349083b0e241bb441b89a61f1a20cc4d31b35101654187c687af2a0c6cd43d39a5a34fa1ddcd2b0f390e766958d3e873715fc391400b80161c8a1c5c57f0df90e1600586fc84eb373413a43779b9a12ea1bacdcf04e90d366e784ba863320e440882f884a3260c4d6411584a20452081c1031355008e01189a2831b0634020417f801e2faa05cc0b902fd0c5642f89ac861b1fcc27340d18c4a0342162c2c5134d0bf623889a685b70c344d442c3922a26aa12ac9051351086e12a821a858302cc1bb40c789ee031a153c7af09e907760ee89aa821306ec084421384260f4a150c1bb0a1d0a5e0578318847f142c24a422781621072109c325077508260c989fe83bf26944b4853a83a70ae431441ad92da12c20acc15917dd067626d879a830720e417e8adc82233344088414b92da1c420a2c6b70289048e4d689630ad103ce14a80f3134e2694527804081e701044d489a50c362ae4079829302461b644d24123934a186c4b4841114aa269c0c483150e1607a40c1896f109220f447488a10296235c4178122831326944b48a551581060e4d2896914aa10445c4417f81d61e920a5c9a50c3628e208fc227161904560c489a481fb269460f86fb0dc903462798296817727242a6817e8083010405d829b053a1d0205dc9a901761aac05d804101a2268c50089ab135212dc35f813d106214ac482853f16fa28440d68212817703444d480bb052a269c46989a5055208b451840bb808202ec50e89a9096e1afc4d18a0102362d1457240d1817626b419780d10d5626a2068c9ad008202ec1a283430296268a05dc0d101761aac4d440f98a921c2207bc8dd0731034602080a104c6268c0ae829d05362a9205dc0410176) (ReplayFast.packedGroup 6 0x2c3c4328007135a0ac46a285930b3a23c46ca8dad0db2083c0288c4d15de16e43898719006a2f5c2a18d85050a2b9c07d8b4d09da039c54e828c81cf302c5e98b39051a155407340518db2221c23c88f11252164c62680510e261c6444b8a9f01df265452e40518db2221c23c88f100a2313203fc0f509450146107871915de2a7c26740479356001c01ac9ad1116125a003c9a9134e269436c829303fe001c3d38a85006a011c49c87010fda220c5868a7b078e16344bf82eb041224e43d38831159e182425c4047934e2a1400686d91356243c4418b0d0b1a0bac02389a7150a26ac48788830db22c342c682eb001a07fc3188365099a07dc4158a8511061e9c36c822517ea25fc4bc830d0ee5011e4d1891d105617f43d3822506f100d64d389a5000e26a454281ff09ce00d201cc7030bb500d64d38293134a001c4d48a850c621b6401c89a7134a001c01a89a88073268c0ff8415041500d64d583a3150a003419489630f4e20c40ff8631091a1354114858d130a23c4124400d83fe0efc08f4007934e26a400682b103b20a4c41881ff134a18c418b8007037202840f480350b5e16f435280511346095c49c870b00fe21ec19d840304ce0f94433877307d20fb43f68883089e24b442182df05060b6201ac9a7056202840f481b903b220c40ff86310db200d449c846d0e16268c0aa887b004a095c133833b08060f9443385a512ee1dcc1f483ed0fda0a2c1d4844f0e9e0e6416f87fb05a60dbc1504035934e06e40ec883103fe18c436c89ab10562c2401c8aef11e200ec49484ad09462654346826112160f2a003c9a71352003415881d9052620c44d280ef0b7a014449c870b041201fc19d8403000e16e44878a30800f00d44bf891903d2222c58483e510ce1dcc47c83ed1106234407b8843075e0ecc003403584121c2c49c85af134616f40ec883103fe18c436c86af0bea07a401a82a1008e219c22487ed09be1542077c6310db204cc36c86311532244c4bc897f044a269c0ec883100761f9409a870b01de054401a40ef83d200d415080470b2a03ba09ac1d9106226ac1f7832f02360e8c1a789f711162642099c9a30076146a03fc6310db2269c4b085930076243c2be8ae7140e220c34484ad16f901462d789a31356101c48783ef065e0e8c14d888317260a74445826900fe2c245d08191080201440998135078503be224855d0cb500d6158888b155e0f82006c9a7134a00344d189a9052600d4361883108ca127c48e85af03fe18c436c859305520c5420a82eb108e1a9c47385c90e0a120a01cc6310db223c420a868c806b269436c800d134616bc36189a713520a4c5da883108ca127c318891d03fe157c18b88f10b26221c49482a9082a0bac022884712ea1724241870504c2153c4fc400d801a03bc4d389a50c6226a401a85b90d4a0a5c2644035934e26a40068035016202cc2644035934e26a44d2829301de003401a84b1041207fc3f686d90c62009418b870b127223c44b085930afa130c53184a9132a0bac573897f09d215644a340358e1611b449c823702aa20c40ff86d9023623c41d189e702d207a443384670fda1a4406a8b8b14222b42012c8f10f8900364d389a913560e8c07781550536028408d8237052620c40ff89a5032616bc2dc86a30d4a1a2c012871502d2284458a8467096612b4586847f0dda1bfc006832917662e34119803507320dfc5b58039075e069a0c9c9a7135203bc4d583a302aa0a6c478811b046e0a4c41881ff134a18c436c82e7001a0ca41cc831714c60dcc1b8836d02fe064a173c9e70d1a11042c98929082a12f40f48261082612742244193855e0b3a077c9a7135207fc4d280ef03260f6417385b911062844376877685cf269c4d2866b032703bc4d381ff134a18c44d481930b72284443a420992f21cca0c9c29319a2338c59c82591816024413f87cb18960da45878c1317a6269c4d480ef08da2f0429782ef0222335c30f86ef07161dec3c788650c4620c40ff89a50c621b646d68a99130625fc4bc8d45156e0e0c0c984190e1623c44b0859310ea217444382a90f662b8443c887711661da43b68764832735141498b39181609fc6098bd3178214bc17781111352344c6918bd31a2e349c0c98aa70c062f9a077c9a7134a26a407783d904120aa4441420981de269c33589a481df269c4d4883103fe269431886d901de1b0c2d78465093e164c154841505d6172c42340ef93560e8c4d4811b1b0e269c14986ef19c62ce412c8c0b012209fc3e5838b19a21dec3c78c4b06d22c3c43281ff134a18c46d68c1317a62f0429782ef0222335c311861f041216e44788a1101de121c1948b9305ce35144c184d285cf26ac1d18b931b0e20c421585dd05ce0aa44c2870d0812220a077c9a7052607fc4d485b9142216f466886ef19c62ce412c8c0b012209fc3e5838b0ef61e3c6258369161e21943118cd70222187c1b38b4d1a4620c44d286310db236b46ca85930552220c51884ad0946149c5f684e308420c9c077820484130a4c66889a70dde338c59c82591816024413f87cb07161dec3c78c4b06d22c3c4328c1317a62f0429782ef0c46361c66b81110c3e0d9c5a689ab1a46269431886d91b5a26a454c898312fe25e46a28ab711e2164c49482eb0412180c6ca8487080a09d41a483770712))) (q (ReplayFast.packedGroup 6 0xaa44b082e910d628c44d1814d053a26ac14d818b0d5e1c341d1833503d22e346d6811b062e0a544188d87014a1ecc25684a30b42071419f852709c601e44c28935125e06b403a8d4503520bdc22189cf053e03a4013874c817704d402889a904660aa44d2800d010a26ac4d183a310620c5c0a6832f06ca101c1588b1903d22e3405d81690c621cfa05dc9ab13460e8c0ec803b0c62258425684a30b4202ec1b58867100a242c0c940bb80f226ac4d1811b07de0d3c03a803b0c62258416b82d505060f545ce819104c217d446486511151021609a89a50c6208cc4d482a91062014423286c3093e21fc1768a0b010a053405d803b16f2158205dc315014e09942c2829b1549021611989a9026a269402886c31062119424f89ab018e0aa44d286310d8620c4232849f05da21fc18b8961065e00ec15881e90f7a2bc42b0872702da02ec2d3898f139a0a2c07288df047610041cc83e101e202145c740c783fe0c52006c9a5046626a4542800c8177268c36184650a46032c0a9887f0b1606fc094849a80a326944bc8051046626a415480bb14620f14350822700ee076c2c889610d2a296457381e916b501de0ed82150ba601dc1be83a4817704d4028814d13560a6c14e818b189607a411989a903ba0e8c6898233135604d414a8831023625e44bf80c71b42368c05d811f1196149c29284b302de138c209819908e6123a063c135183e0a341b482330dde338c59c82591816082c66884810f1e136c41889831a8a36b44bc897f169a36546c380c70df2028c30881ad15f209246148bc118261194225834b02b1031e11989831a8a36b40ff80c683bb20c44d58919123624244898365080e23c40f4863b147625dc4d28193977a09820c5c0a11709047e233846508c22bb43a640c784661bbc6718b3904b2302c1058cd109021e3c26d8135183e0a341b4805d0f3636546c3842b1262003c691405180a220c44d440518466268c23289a903d22ecc09a80c703ba1bbc6688b3904b2302c1058091177e0c943e5877b18960da42f1829519c62c3c43282a90d86285443f89831a8a36b452c897912fe2d340c584f7146210541c786870186335c0888d1300a208cc3618465142a0aa408f418b8466268c2328bb308961bbc6688b3904b2302c1058091177e0c943e5877b18960da42f18ce3161e21945a68d951b0e149435980bb03ea1924689805d03161e6c68b842b022224c412480c31a463084343834b12be0ab433888c5032507764d182a90d86119450a887f14b225e44bf803b1232244c291828b03d2032c44588df13560cbc1f782b107c2004c089815b03ba2e3c0f283530e1a165445788c700a6253a063c0c7106226a2065c9a308ca175a063c9ab026a25e44bf89a308ca1a9c36185250176148c14581e90466112c14a8bbf1352344c15484ad018e08cc3778cd116720964605820b01220c943e5877b19c61e3c26d8c13130635146d6897912fe2d346ca8d87183e092c614805d0196348c0d683bb085624c405186110e120d2c2a440cb934a003411940c784c602840ae832f03720ac458489cd01ca0c8c1f08401047609ac078825d01960114063428d969a2ce412c8c0b01221f2c5a9828d02b2032459b421396720c942af8bc08187302c5df83251826268c109835d018503ee69180fb0246028c57c40c395f22834605879115f2030c2f340179a4e005c040428d84b2302c04887cb16a60e5c0ac427780ea0642125cc0b169a03346098c1f1852269459c825901221f2c10f85db086e1522124cc0b169a03346098c291672092457c85b3000a2da41f58548849303346098b3918522be42d980c907cd08ce14a89a6844b269431889a50db21a32105c091071507de41884b30a82149a0b7c24b0d8605ba0e2c96107e62c9422283dc834f02c431a8452832724bc13b41919356268c08d8b1082d326ac19789a30586101c03a83a302360fbc0dc8155046e2c4209ac295000d028e05189a88267302c4cf8b7301461e7a028c62300a1028e0648ac9000501466ca8d231b0e12ec4d540479b2a028a003c9a7008e001c02889a50cfa293a073cd1300b90146003867d00a1017e6688ce3134e1bbc07d8da1117a368a028c9a7134a23c402389a900be0cc42a1829310621ce43c284fb0b26001c36c81ff135a0ac418b8051066a0cbc51282071b0a2a1c577896701ce16e444180f5054e128c03c8ba9166101464d682b111e20cc42a188310e721e142c986d90e1607fc1078051189a2bbc2dc88830e26081c573865b01ea12b413081c50ed21d1443685a481cf269c14986ef16720964605809104fe1f2c1c58cd10ef6338c3c789a9008e11b44d18bd3178214bc4d28c13183e30a42318b0f10ca017c59f85930b3a36540038dad0db2348c33582eb169a180c22e87930e12044466b861f06ce1f041ba8349069a0e246d28b2106f6349c6898d1680bf269c14986ef16720964605809104fe1f2c1c58cd10ef6338c3c789a9008e11b44d18bd3178214bc4d28c13183e30a42318b0f10ca001c4d68d450b3a23c46ca8dad1a4620c40738335065e0d0c1a28a251b0a03ec0f4829d11161e1402f8a871a261c2402e8bc908ae048a073c9a705261bbc59c82591816024413f87cb071633443bd8ce30f1e26a4023846d13462f4c5e0852f134a304c60f8c2908c6) (q (ReplayFast.packedGroup 6 0x2414a804101860ac4201833b018e00240558046818f263c4d540c3815626ac19789a70d7e0e8c48788f10076189c4d286d90d6a164c4b0888315ce09a425587fb0a56043c5f6826107de1c4c3fc8352817f269426286650d8902ee4d488310ead02ae4d484b7018d027e4d482bd013e0f444db835107e62c9a023c497008e002431789aa813f26a425b883111ee269432c8351150a139437f8b0c808f125c4d481e9052a0ac46d680090d7e269c25b8041135613441e4810117a62ce42368bc10a5e20c44788d95008e361412c827f0b020e2c3778ce319a2027c2cd80ab169a01dc545877b0f1e16744d381ff1a46344c3298d4509b6048c02e80fc80bf26ac6c289a703fe344c32984db1a8a017c30240ab8d7e269c27787db16821d545b7409f935605ec4d24077967209fc2a98bcf16c62d8454e854f0e85019e29e827c808f10fc4d1401991f626a2004c00900ee0a54003814d02921fec134833b053a0aec02883b701ee17a40f489a713521c2c418840d18922d7c4d4870b03b215ca004c9a5052a269c59c89a900a211b403b80070032011c00480ab052a269c02889a90662006403b80090562019c19a886107b62bbc04f4067852a26a40288067003102ae6a284971b0a269c3778ce319a20964605820b01222f0419287cb0ef61e3c6098dad0b3a36545bc8c4b06d22c3c43280e701f630a460f409f8b260a145864067934e211439c82fd066211d42c9847b11e213c454f8619165e211c2b68b0c80131b6c003814d00a2269c23688310e1613bc42e89390412243c00483d912c218c444184770fca09742c883c5044e22e445a88b708e221c40bc84830d760d04230844301560e1c5034047852a10ec00c402391762d7200ccd13052a338c4d386ef16720964605820b19a201dc0038b79189612043c784db012201444d481e90dd62f0419287cb06d22c3c0a6870b171a0a6c14e8dad134a307c1248cd70222345c05f8345065e0e442f08a93013e361405d80671a46188c30f8317147a01cc69383670516273c063804706f62dcc5e28019004502fe689829500a226a40f486eb178201dc0038b791896307c12481111a2e334466b89a519c6269c3778b3904b2302c10584810f1e136c04883250f960da4587870b171a0a6c14e8831169a36b415880c311e202fa061c7491b0a02ec69186230c3e349c1b380c3008d031e4d481d904a9030e1bd8327178a08141f5835d026502fe4d4885d03b2218a05dc051149e269a04cc9a50db2164c47882068113220c2fb408586622f5a03bc9a300a226a42368295134d0146149800c804f044c0da8104801b08cc09a89ab001a009c02885e9134626b419589a90d72237c1db812d0732057c1e740519356003409a85e90466009c4d480511345009e013867d0019009e0068135135617a44d481351346119441886c3093e26ac00689a50c6201dc0428077001a269411989a91346119441886c3093e26ac46e842d10fe009c27b809906290216583872709ee026418a4077826a00344d58077130635144bf80851a4636b411986ef1352268c14a8ce319a22ce412c8c0b041602445df83250f961dec3c78d1309b6119441886c3093e19dc5a689ab001a121c6c388dd011210b43828883004e075c2ec86a70d0e312c061836919ae188c0888c5d0556187c68b8ab71a4e101404c827506920ddc1c48da507ae36245538acd0c22165c2cd4077960e0a6c03b409987de222c5d04085826a26ac0068099010a2c1c0ae89a513461b0c50c4085846626a44d1846510621b0c24f89ab11ba10b443f802703ae28c40d881e90cee1b0c2328831010a2d6c4ad89f90356050424d4099826a00344d5809912fe08cc4d489a308ca20c4361849f0cee2374216888303ae07a40424099960e0a6c03b8134810b1e9c23288310896238c3af8b5b06f227e42a586e680ef0c5c18f8187030a2eba028c009055220c423286c305fe02fc33b84a5093e11ac20a825d0a8e151443f838f0826182c38987050a72195439a88d513b900364d28135010a05344d5811b046602640f48a1d066a01444d68631001a1b6c27789a905520f6439581f7110625e423b850504ba2d6c1e2859100ee159a042c233013207a419a8051135a18c400684ef1346119436182ff135220c415483d91596117c43f808504b902666d6800d026a01444d682330dde33444d58b3904b2302c1058091018e0a5414d8b9f029a338c14e818b1896084c2408c130f961e3c1b48b0f10ca312c0a689ab074607a4478811b135a18c436d84ef12c236546c38c1f185202644d4812103ee010c6a2870d171a138c05d81ad15f2032409240c780a226b4318800d09de08cc4d186c305fe26a441882a907b228ac22f841510fe09740f480848177132c0a5409985fe14c428285c3013226a2042c38f12a101464d580511116125a028c9a5001a04d411984ef13560fbc19789a900a205341d18b7903ba101c161888b0ac6203413b4051906218c436d84ef13461b0c17f8a2b08be14140f48950801b26ac00689ad1116125a013c83111ba02240eb85d90e0a239a006c9a9010a04d44d189a50c6201444b080bb05d20cd44d58b9f008608cc3778cd116720964605820b183e0a343bd829519c61e3c5e0824b161e21940a6800d0552365414d829d0316312c124873f0c62) (ReplayFast.packedGroup 6 0xa4c0f489a90d562534385883105360a74144861b02e2104c20b814f0dee237451181a1023a0c8430c82610ede0d1c4c941718cca2b9c4f2808315de30020b7c9a7013626ac4d2816d149e23c42c980c102aa025c36c862112c224ec42e83fb09860a0c18b8855052607a44d486ab0e1608b418c89e508b2104c19089710dee06820b6ca6501820a4c4d587510136269c47889a50b26055404b86d90c42258449d84c3062e07a44d486ab0e1608b418c865b15ce19740a786f711ba288c0d0811d06421eaa0b2c04508f626320aec9a910421eb43ec89770a3212fa060c9a7134a026c4d18593052607a436c85af123a0b1c4d488310d5625440758ad313d1005e0ae80c11a46344c4d48931073a005c5e2415f808a01b20aecd130c1a26bc68989a912620e740b2859a82b330e407d415393560e8c08d89c7130902161e4808481ef03dc037804281e7210439c882101e61c74478877d12a1053e209846f120211cc363414b8daa122a0a4c9a50136164c36c8495119a2b9c23989508283186c34d413d968e26f41e94135917617e2099c9ad142221d2096c7b30f622f5a03fca9f00fe0972093c81f137616aa07cc59301f1049655b81239642032a08fc71917ad04461498006821f16746c34101860e0e1207ec58307090346068858281f727ac38185b281f3199448887130ff103c667189a717761bbc41640cf933a033a01cc21f076a00e2034c2b3036e01a2074c9ad014e069a073c0af01660efa06bc015029e05fa068c645060a1e22067cda70981032e6d284c0819336b41ba40c39b5a09d205dc865077502ae26d83ba80f721943cd407780f6001a02fc2c908a90146185845480832f945f3819f034900362fd85ff0e49001e003888b001900664d383f712a100364d28019001a001c31989ad135218bc41884b704a604f4542893f135629b419a8a27038206cc06b81d1039e0d3a00cc01916ea001a011c1cb03921fea00cc00d135a006402089a910620a544d388f103fe00344d286d90b26258401180ab017500664d2800d00820a544d38007045608bc4d681ff00321a942dc89db135100662c986d911e22ad418b85eb008a033a006c00d052a269a006c007001a222c4d6400d80a226a40068007134a222c2c9885d12c2126431981ff05521c2c41888750f66211c438848308c20262006c00d052a269a006c0071116014400689a5000e18cc26183170cfa26a4418870b10ea24e415484a70f66298c58684e9078e0064595881f0b6e0982006c0071116001c0288633157226a2004c9ad00be1c82003c009135a01dc00686270d7e26ac00384fb1306269436c83a10d6a268c2de83a3135212dc08d85f51629027e07c89ac80ef001c00489ad13060a544d381ff172e11ac24989a8800f00244d68007001a0a544d3807711e226a4418809f008226944b086d90b2602ac05dc9a9096e24fc41888f10c4e031c34d8ad316b21c4c5938917042222ca04fc9ad134e26a415484b7127e20c40ff86270d7e1c7411a87a710d610542d289ed1462027c06887470ea61f8424240ab88c224a45f686a10a51027e1548a15161901de14a89a703fe001c0068009134a17944d44023935212dc49f862715fa2a6427985b90d59001e6a28009135a334459c825900ee268c5e083250b020e2c04f8d23134a18c406189a91a2620c449c870b10ce032460582950f96269c67180070ef61bbc3c784db1b5a1b640ff87ed01ce312c1b4805d0776008c6898009135a027c4d280c9052a269c3778cd11672096403b8bc1064a16041c58c0b0f961dec671878f09b6348c4d1800701ce312c1b4805d077607fc4d4893910621c2c43386d9018618c46a285e91b0a0aac2ce822310ea0aa4065897f1422220c1e380bb12622adc0558aa71a4e345c0888249183d008e1df859d12c2088c2c98883004625fc42380bb1262135a05dc6030b3611cc05d40e78142098c11b8ad6819711ec27781ff0db2268c0a68831135a18c443a85930552284444183f90fca05c405d40c9935224e4418870b10ce12dc09e88230d59030e49988d7145102ae20d8dad0bd209d46c28d890839027e00489a9135a257c42e89390f4e137203bc295134e11b44d4405f94ea0cfa023c4311359002604f805f0012011c055865900820ac407f897f1232244c03b40ab865e027e004805f0562027c14a89a70562002402f89ab0af2011c19a833b1176162428183f10931027e3db87e707b6269457786630d35017e004804700be02ac4d4813d106212dc19786bf134a1b6414a89a7013e11cc2308b7d0a421a8409380bb8b2623c42fb40ab8082125c4bf8919122601de3f389a50db20a544d3807705620fbc2054077813200ec34d859311e2118423986670cc212645f685ed042e20dc294405f852a269c3778ce31b5a307c59c82590012269437d839b13561afc66889a9015602ec31784eb096e20c44a6870b13462f0402082bf0c2a0c945e985810db2164c478852f059a1dec3c780c3001226ac27582bf0156011c31784d10082365435384ef18962d341b4807700bd030e5be8a2104c2207c2d18713152902ee4d4846d052a269a023c047001202ec4d1803b11a626a205dc0470012031c061804700120a544d38627134a1b644b18411082623c40f4896f08e602ea063c627134a1b644df40c3808e)))) (q (q (ReplayFast.packedGroup 6 0x208439c881d00f201dc3b5827b047e0c52017c29d0222091c0178121052a269a017c2930572178441881e90fa226ac03a811b052a0d9403b89a70f0e00bc04781df04be04243fd40ed9892215a06dc061022a29f206bc9ab0746046c5c18984813b01840094097934e1bbc6718cd11a462c3c12780ba80c704440ec806302ce26aa031c11100c6058407b406382220a544d387b30f62018c441808680d309ac2c68068810f0a7414d89730472025c11889a511e21b8c4b086310b26098c07c406982761fea031c0ed01b6044415a87ad052a269c14980eb03d2025c0318295134e0a4c3bf870501d6036c0768097062e0be44198b0112a20ee2031c9a312a20c6c20b403f807e044430089a3004a26b404384ed0e8626a40348063122e241c06b87fb009e027419989aa81af047408d83fe80c718044d180870e8601a4031810d0ff5018e30089a3010e1d0c01f81110d3e018c01289ad0472008c4d286d901ae0fcc0f382211411035e01289ad0c02268c0438743134a2584034803f0d3e1cc419a87fb013b18044d18111047200fc01180870e86269436c8025135a258434f8063036a035c0f885950442196a043c9a5007e1a6434f8025135a25842c98ae6807f044401289ad007e18c44d2403f8c020274043815d004626944d189ab023626b40aa82370292056419a83f3007d027604389231351021e4d6808712c22692043c6011346055411b815d135a26a43d6809704621b8c15a8295134e067c4b282e9010e26a4174885d1359021e4d5811b077209340f48087082626942c98ae6810f26ac1d18335013a0c5c17c883307322c04043870d1255059e02780f682bb06d40db87fa82b318c44b0833e81ff236c15240f9925203ba050c1d910ba03e2035c167134500960128293000d00ce4d588db075a15c42bb818e804b0a4c01989ab00d6236c18785af056206e40f4829d052a269c4d286d9138a028415c85e10c62009420183e513520fcc38581d91062090a050ca65052a269c14d829d061e00cc4d582b103720ae407b85e1158609ac4d483f30e1620c407f406b861e00cc4d582b1037202844d1887b134a1b8c035829d052a0a6c4d388f1057203dc2f0826b13521c2c4188c5101fe18c43e286a50af903fe4d288f10b262dec6268aef0e32150c5eb86f3027204ac2d2406b8562268c07f81b900d605540508257067621ec13383110baa113c1f68301048103fe14a89a703d2008c0dc80a110f61b8c4d28293006626ac11c867d01ee25843188b55021a2cd44d481f10e1605640ae40558b262b9a019c2b1004606e419780ff134a18c44b080a1061e1b644c782930806164c5738295134e07a402a81590826105c18d816d02d200cc1dc40558b26008c02a89a9134620c42d7891d058e25420b6c8f10b5e253c24e81e282b326942c386730cb505264d68961128500fe01f8152828f26b449c8a11157504b64d6863112c21eb44c18008809f26a404689ad127205840da826b047208c44d28263067204b4027409b813600420a0c0cd17a618040ac413585662f6208bc0910f962d4c4ec863881f326ac49c88db13561c2c47c40f7853a0a6c4b987fb055e01843a740c18cee16bc22d40bf87360e2c37d8c0b012102164d183a305c101d62038075058501be149800680230a4c00340018046269451789a3000226ac197801105860ae424b81bb00de1dc2008c023134a28bc4d1800113560e8c19789a910421b6430d898303b224fc50486e90f8618fc3b38b928003008c4d2861b0db20004197808503de290c51789a3053226a400887d1056e1e0a042c09b134a26a442d8085134d000607b80c11352208401189a5145e268c36c861b05320f2415c85e1000216ec52180bf0c8623ac34d82b516ed000642d89a9109e03d412e864b0002220423e40f793521f444d240c18136269442d89a9010a269a006c9a305961224401800c817f18f43238a4280db18344d7893101022adc6938aa707061e2c20d80c901960d341a44017935e348c00b404d94262692021cae7029d008e14a89a50086198c0268023134a010c36c8621137d008e4d68023180a0502026c9a50086198c0608155135604d445d85790f6e26b415889a910b225343858335075a03dc14e8b7b0c3619b2021c16d006a0a4c060815502da0e8c4d28593012e1b644d3862112c207a45738417009a0ac4197831b073226a40ec814900861c3425b895880cf26a430d89a711e2164c4b4871d183613340c480bf07ee198433384850cbe298441e88490fd622fc4a2867b09c1013604d89a50c42025c060823d02aa05b41d1829d03d20a4c4b086d90b262b9c20b8067141219a40b78317134e23c40b889a9009a24fc4d2809b0db21884504866112c2164c57389a711e2111c33b8425029216bc23c8a111052078c3e4855a809b05e449488870be62b4c07c804503460014036825f083e045c026814682f31a942dc85bb13b505c6310845100f2269c504865d12c20e8c478859306520e641b8836d06be0b3c4d482b509860abc49f832d0e621c3444d888f07ee0b44569416f934a258431089a711e2164c36c871d03d20fdc32f8a0908a22b9c2138189163e19843888313082a20f442487eb117e0c7429c89790f7105b604d89a711e226942c980c102aa1b644d5816d149e05bc4d682b1062e) (q (ReplayFast.packedGroup 6 0x2c628989ac815b11344d640a180520f6a04fc7b31359021e3d889ac80b71eb44d6405590ba26b2029c979135900ee4bf89ac804f21ac4d6400783d2001c0148111052a0a6c149829d134e1d0415485af004e00ec4d382a9014e02945eb89a48077269434289610b260c5409886d9123a228c175843515ce17344d840278d3a2c8a00cc1950265001e4c1801910721a9434c8007052a269c478897912fe00a414d829d14b620a40b381c701ee1d044d588930666021c01389a50efe1c4c2ca814b172a030200cc295134e015400c801105360a743a04019852a269c47886a50d320b8c01d80eb0e260a4c0f480188077018c34c8295134e23c435282e304c229640298699052a269c47886a505c6098452c88ff0075001e149800680ab23c42398ba71349014e4c38a08807701544d24029852a26a403782b1007600a402d89a5134e0c5c029803b01360fbc19782b9134a18c44b087fb0602222c0ad8113171e0b944c781eb0b2a1004072808f134a038c122821d0cae196c03c86db139d00a602d883300760ae40ec89ab12720a4c014870b0ff60c0c56881e91116056c050885d13460ea412385a880b700ec4d289a700a630aa01dc9a50db218c402d89ab065e00444b08293015a164c34d8ae7052a269c48788f1013e30ac4d4883903d2076401d897f12f2242448c855d01321a340b689710b7a220c1cc812b0ecd00ee02d8011013e26a40ec8c2b107202b414a89a711e2243c4d286d9004a18c401d859313560cbc4b086e9111a1d2c44189a304d204ac1d187fb0732044c3b380d312160c8404c409f934a1b6401286311306027a056c05b13560fbc4458ba0813f13ec010876080b70a4c14a89a711e207a4037805b13520a544d3870b127207644d286d90c6225840478c2b10620c0c38d8ad1015a26a40ec8ad1134e269436c863112c211cc04f80b108e611e415889a50db209c42c3897d0256315403c840302c902c620985190ec502b60498413079a1d8c10182610232164c2f6409f8fd225f415e4093934a161c0fd405b80b600844d1405b80b626a2034cc2b03d20a8a02dc9a50db218c449c84511412217401d8143004a23b402d8295134d016e2c985af0db223c448e8a47086a0bac2e287b480af00444d1824702a50006000801080a700cc27d80211346023c4c18a4500a608e456b81b501ed014e01084fb0066260c4d186310db22232019c7390066014c0198819135a008427d89a3092e269436c899680a7203c01089a3052626ac4d48add01ea06544d24033935a222c4d289a9135a125c4d5870b0042268c46d833100a6065402b89ab0e1600844d188210e720fcc149803280af0a4419a8343068a185c049805704ca036c51e4057892e26ac27d8021134601fc14980fe80a70ac44d6402f95de083c15c85e08043269402989ad022200bc14a89a700420bd414e859300ae014c33e405791e2040c15c85e1041e313457787190d95014e34280218042014c31889a480a7008409b863300f20a544d382f705ea0a74017811100b61fec19b826b135626a419880ac80430a540f48111134a1b640108023000226b44c18a09137e199420b8815102e09cc3208afa804300bc4d286d9052a269c478807905ee0bd4088806905ea0a7413481290272035c13487fb021a0a6c44081390252142405980a50162044412389a50b261b6402b8079052a269c14981e9130628240d4896100a61fec086829b110204441238295134e0bdc179829d004a178444689a90b8220844d5802100ea26b44d583a304e62b544fd4021880e01ac1cf802080a7027c139869707e6086419a80dd0e1a26a44d28961104224d402940d7935a040c2f0888b01da26a2034c06901ae2824073896102862f5c441886b0215035e14a89a711e20a744d68103037a1fec2f0826b023e3132029c05311c101a614a89a70cfa0e044d281110cfa18c44b089830db20bdc17a80d7110603e401286a914fe222c03440f9934a03e409689a881f319f407c87ad135103e606b89a5022219f43188961130601e417a82f3067e0fcc39f89ab06520a6c14e897301ee03e44d5832905360a744b980f7130a0d8462c40f9930a31641b182ce81af01e417a82f3134a19f4318896113061b6414a87bf01ae205c448890f0012052419f89ab066a0fcc1d1839901f20d644c240f992c2002419f83f3059e0d6c4c240d7852a269c4c189a909f61e6202bc295005e015c4d3884503d20c245b380ad97ae269202bc4c7134900be088814d048e0bd401789ad00ae26a438581e905260a7414d82f711160a5434789a5134e208419880ad01ae01e4263805b0ff617841358c5104ba00cc34185a881af26a41498821052a269c17a802f135a269414e81e900ae04443858247029a1cbc15c87fb0bc22dc408688e1041e1654577849b167e1572056c29310420a544d389ad11160f7c1788077053a0a6c34782f703d20444385814d05721fec2f08b71021a083c6288401006601ac0cb817702ea2dfa03bc3a714e5015e0178035135500be4d289a90c6225844c187ad005e00244d58149066a015c5cf812114a5015e18b8111011e1eb44c1802f02920cd43188961067e0fcc00489ab0746026c08d834f0e1a05341238a91130a035c0ef825f1036292c0b9805713ea0a540748869051602b44d38a7f139e) (ReplayFast.packedGroup 6 0x268c35e85af05ba26a4214864d001a20a45ac4027804e1b644d24027800600044d18a1709e60252005c03b0dc2059a001c0030022026c00089a30b5e0b744d489a710620ac414981e9053a269436c861b05d617f44a8802f15cd000e2c989a4800300444d4809b134e20c414981e9000234cc69a880b134a1b64005859b0006104c239897111e2164c1438ba7079a0c842de85b90e32034c5eb81071731002e0088027134a186c36c829d056200bc0f94001800219640f489a50db2019a000c0f51a26348c4d386ef19c6008c6258011004e0a4c66889a50df6026c5e98c1f001612043c787cd005211ec5a680d10c8a252c1b4805d12622adc26c80450c361b6418b82b1011e164c024800104e207cc2508aef00f201c2000c027135220c40088001052630ac17d830103d2348c4d3802908e611ec5a6804d01ea344c0118c4b01362f4c068864512960da402e8931156e269c3778ce319a2269437d8c1f001612043c787cd0c361b644d48aef08020ff42018ae7008236544a8806d17820e4a026c2b1018e0282024c32f00d500a60148027134a186c04d86d9053a07a414989a91062269c0248aef03e623c414384950b261a6c2f68ae70086197430c88dd079a046438c876311061c3413480650bc22e4a024c029004e269430d809b0db2004414e82b1135220c44d388f1050e16e4024809b134a164c30d86d9135226240268ae717ae19d438c833505810126024802f03e501264d3809b11e2269436c85930bda0a1c2de8495002207a414982b1135220c4209814f0c320f3446e860f0506034c09a80490ff500a60088027134a186c36c829d056200a401781f28053344c69189a70dde338c0118c4b004e0a4c66889a50df6026c5e98c1f001612043c787cd135220c407a805508f628d45a6864501a2252c1b4805d12622adc26c80c7134a164c158811f019e020c01489f0810701ac0504055853a07a415889a50db2015404188f1134d020e06081fd040207e44d2861b0db20ac44d489a7058a0fdc4888261096a048404c81d501062bbc21e853f0c2a022c4d540c1910609a409c85e113c60302035c9ab1b0a1674202806a819f269430d86d900022bbc4f18ae70fbe04e41378112818f009c14e829b160901b64d780811a4e2a9c26c878b00da1f3c08780cf0185022e197890c80ab269404d86d9110e269a013c9a711e226a401382b5010e027c008805b038e0c5c4d38883134a026c36c89a9180e285c00881ff096e059405e813704d616343fd808b0bd5009e06381e91352301c0138055134e035c09f88f107ee0984382816080ab229444d84dc804f26a46038a17013600444d388f101ee047433f80270b7a16bc44186a104d223f409f810500aa26ac1d181e90ff6043406980fc820b26a408e8c07072a269207ec0fd08f614f4303841681fb004406989a90cfe301c09f808f134a164c0b080b7062e1c140a18b6b008a0412013c9a7013623c40a489a9023a19fc029803b134e03dc04d88f1004e07a407e847b0dbe13fc5e581451132108c44281c30a6e14f413640fd9352047433f8053007603f44d48027134e03dc6038125161903f604d8bd3169a191407e80d100aa361c4d58023023a004404789a711e2365407a8d1318961bbc6718d2305260c5c66884810f1e04bc4d389a90cfe014c01d88f1180e0eac0ad84af13da20244008805024626920adc9a7004e26a407b8b0c825f34cc3e682ab134a1b644438929008a050c06f86810f82030c0658b21156e24c402e83690599049604d89a711e21c741fb89a905b61bc43f187f30fee1b440f6412381361b64519411d9352269c07b809f023a009c586411d934e26a407b809b013e220c4788148820b026c2f686930be103d60108d4480ef164c5dc406f8db22a3c494807f04c100fe57c8709189600fc5e44033856201a401989a880d70cec6ca81228067222c037808f00660c444d1829d00ee053407a82b91062178403587fa80ef01bc1808076812f338c6688097002e032615580c881cb1f04091406980de0394158829d053604cc4d581ff134a0654034825d0e3204841a280c115de295a072c2b90ff501a6037803305620a7414d81331356236c44581e9052609a43fd85e1063e039406083f313522bbc385840f075a04742bb81050b2a20c403489c3027204bc0d7849a81931f0406441238246030a035c0c1021a100456d806a81930494061c15b0192030a017c153005200ba038c071022101fe53f807e81bb0d1406e4145804605144d6412b804a04aa0b3c0230fae26b20b2c0230f41058619e89ac812b008c04a40bf817e26920aec473174d056e0ad83488047008c008415b86ee00a41a64007800e26b2031c063135900ce014803282b326b44c186d90c621f540748a8c82a725844d6406d805201b2064c0290191031e06389ac829308944d640e781ce26b2007c00f135900d60148034828725d44d641038052040a09dc867135904de35689ac826700a4347413180520f8a095c469135904a61e389ac824300a433e411f8052134208ac029092d044e014879482171b4c4d641098a6626b207fc677135903e621c89ac81ef0aa44d640f580520f7a076c029143d03ae2d689ac81cb00a456140e3942226b206eca0f1359036e50489ac809300a402440d78d0a26b2060c029041d))) (q (ReplayFast.packedGroup 6 0x444005808f062e1c7c03680bd038d00360428399018a0d7c0ff898506aa0fcc38689a9106201fc0358035045100065a68005134e269436c8003134600bc03a859311e22b9c00085bd02a2055c443807708f200d4134829b04b5000608889a50db201d4017859315ce269c4788d9519c6000c4d1800118162f041478091019a252c60f8903001a30e401c8c4b002e317402880051356046c12383a31b0e002c6a2803101a6334419086ef03fe26bc271800f105a025a002c1110006268c4d5811b134e26941d18011029a01bc05480b701a601340cc817d030201e400280d8801b04444d38bd30006268c4d2814d135600441d1811b00de034c026819902fa060403c8005062e277a002c8f1134a164c36c847b007e0222001c003052a269a001c9a900422d344d2802f00ea307c00c809b1816000c48180cd177e1b0c47684f709e600144d286d9005e01d42f488f10b26009c01a8206800b004c4d540039352000c149846c800704444d586c3134a312c0018af9186e30d433c80210032001400f8025011e00bc03a85af11da13dc279804d004e00d403c8bb70132037c01e800d0526010c06c40199352269401786d90a3613cc27b82930031004e02e807a800b269401786d90b5e2a62001c9a9134a00bc03a800313560a544d3805f000a0152001c003052a269a001c003052a0002001c0131352000c14989a5005e1b6428d84f3003316bc4d286d9005e01d42c9802711e201f401a82eb01de211c38285c90ca9004e00189a5014e02940578bd6800b0444047807f00b61cec0c14003822226a404789a5005e01d4001800500aa1cec0c1807e8007011c6c38003134a002c01089a9173e0ec41de807d0026044418b824d011e01cc15989cf0622038413c83f51309004e3fd826b0031000e0888021008e046c1d1824700b2023c18b800313962eaa001c11100160084023829d009601845a68305181602444d48295134a17a414983350026338c3778c1f017e312c66884810f1e36546898d45005a0fcc0e68069186a000a016c1110042011c14e804b062e023c4a9802d006e012405e89ce809304440058ab0808f04444d286d900ea00bc2c98ae7004e26a42d786c30a36145428884f3052601f4586849103d2254200cc02f0031010e0c28048805305ac4d34021934a1b6c01784ef0a3500764d1815500ad002e01089a30b5e00744d4800700522694017807100161f5402340198db2010a002c005003101fe0028108800f0014003407d800a03da031c00500c5013e002804e80f700140a34075800a054a004c0050011011e002804680e30014074406f800a039a007c005001d01b6002814280d7001409d4069800a141a033c00514a226b2032c0050251017e00280f880bb0014075405b800a038a02ac0051381014e00280da809b001406b4041800a0ba201fc005016100ee00280ac806b00144f04033800a027a017c005085d00a6002805a804b0014029401f800a00ea00ec00504a1006e002833e802f302c481803f01f630d461b8a6f13360782005c0a501661424551400396a6000a002c295134e26a467182930dde00946258cd10036302c090803317a60404240878f1a26001460f89a5003a002c00f888b0229002e5e0828f022e0da4587805d002e268c6a28d9505360a7408181330b3a293c6c28d230556025c0058ab71262267c051819b0319007601084fb0052268a00dc2950001001614a80011816269c00d812100662f4c1838d1316e6348c00280251896269400e899b004e268c5e080f5051e00d402a86391b0a0da402887cd055600ba00ecc1f134a000460589a7003604840198bd3060e04046898b731a4600140128c4b150e2d4c1b4805f0f9a00746c2801f134603d4155802f80162adc498829300b9007e4d589a7024200cc2c986d911e226a42d7849502960bac2ff82930e16236c0f488310eba1d942e387810ed20eb445389670eb10076445811480370484034802518960a540008c0b009a2f4c183806513560cbc03a89a3177e0a3c3c687cb06d2338c0338b4d0282317461c80510c0226a400d801d1756361c0208281003e00146ca89a5183e2a1c5e486d7005d01a614a806513560cbc03a89a3134e009c4d24067852a10ea032c065052a269a032c9a50242293a02acc1f134a2f4c4a58b5317e618e2026c033052a269a020c9a9052a00844d189a7052601044d240499346119429a85d903d2074a021ca310a3500be6718d4501e22eec03d82ab0f82030c0658b21156e04f468980808053269c2d78043005200bc4d5404380b603dc0ac40418db223c42d780f300660b8a017c5b10e72208401385930b5e0cc438588db032a1d140178aa3043601fc3bf8781041a26044bd8565024d00be47885af025a0cc403e819500d201ba014c32f07de269c39c88210b261b6447885af006604c4076891d05d62bbc52185cf0085009e478815c802f06744ae80ba8023268c2f489aa801b00444a489aa80070da4001400b9b2a26ac6c2859d01c9000e6918ce30d9e005c05580c8800326a44d380011346000c0058087013e00342b78b0c801b00444d480030016016c15a81c7134e07a43fe80011346042c60386bd0b5e0b74214895101722692005c9a9096e00044d18003001626a407f8c07142e269c013800d0ade07fc09b400d93da) (q (ReplayFast.packedGroup 3 0x107a004c009003601044d583f3066a046c00e87d300a500164d48111134a00bc0008163000601d402a89ab000e00aa001c00100c626a2000c295134e2694000802f00ea07a414981ff000a000400180331351000e00189a9095a019a002c005016a01ec4d440058222269436c8001005e01d458688830b1a0194573800501aa1474288803a800b044428a851f0d65000e41889a880030a5408889ab0006268c4d283a30db200bc03a89a702360014000847b0b2623c4184866b007e2b9c04985bd01a60c840144001822226ac4d280010652023c00189a3134e0e8c03a800d134a1b644d380050006268c2de8887008a) (ReplayFast.packedGroup 2 0x444002800100061d0400a811105360abc3fd89730865000e4d480050002001c08880010006008c11c89a500ea268c09586d900120444000808d134a268c0aa86d90256000c03a8317053625cc04e86a504b6013c06e8c59135616541d1871514e22b9c1cc89a707820bac55a85eb02be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000080080002000000004000800089008000060000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000080080002000000004000800089008000060000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000080080002000000004000800089008000060000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 75, 84, 87, 91, 107, 122, 157, 175, 187, 205, 231, 234] 0x48000002000080080002000000004000800089008000060000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12361978335077e26b2245c7370dfe1d72244c82709f6148a243c9a308c617f42ee4485859618ac2b78566890724fc49144818b1e17aa23fc5ad088911b63ba8a630ef1114e434886b054111463c2877f0555113e4af89ac889b0cac1f2444b867610141ed44478fea111a15dc2bb057a0a7a224c2530fae111e3fc82aa888b163c4358566888717d452485ee8883037406f82a8887f2814326443d880e0f6a21dc7091172220221cc7a50f520a8221bc3db056f0ae415b829e886b1ddc4d3425393521f4c12987d68867381c70b436f86de325a218c36f192910be1b78c92885b0dbc648442b86de323a191c323175d109e1918bac884b0c8c5d5442186462ea220dc323174d0cde19b8ba088330cdc5cf4417866e2e72208c3371735102619b8b98869b0d345c14401869a2e021fec34d16fd0fee1a68b7c87d70d345bd43e980162dca1f3c371163d0f661b88b1c87ab0dc458d43cd86e22c621e5c17b15f90d861b08aec87930d84575436b86d62b7a1c2c36b15b90ce6567838506722b021e3c38515790f164ce857e850b267c14243c3927e12dc32643bf92be1c7445343bb8bea28d42f943b985660a7a1d8c5890be50eae2fc85750bb50e5638388b90e690e3e6548cab05071c7c14189a686df322c0008c8c8053033c01480d486b72bd457b8359897226a21a6cb7705962de219bcb950b2a2e5a192cb8513de2e1a191cba305e22e92066cb6316c2279c59c40cb81962d32005c00b16ba2d3418d800b06ae0dc45ae80cd161e2c7c598800b06e205ec5ae80cd16be2d145a38b39165a2c741c78b0c86372c8c4f28b24819b2d3458289db160d002e1ca80cd06e22c841ab8b1306de2c0c1b08af3064a0c8c19b834d06b20c6c0058e151c262a0a005c00b15210c6e18d8a9e86b30d64554434d869a2ada19bc337158d0c8e1918ad6864b0d6c57240cd86e20d5c0bd836106d62cd459b8b23164a2c7c5878b11160a2bfc5768adf019a0ce41928abf15822aec557817d1559033656780cd15910e561b8835702f62d245a58b39070e2cc458f8b11071f2bf457a89d515ed0e1e59c8b2313c22c921c2c38515560afc5564385864a2aba1b8cb15059a2c5a1abc17b06de2c020bdc371070a0d5c19c832515a22b4c5658abf15822aec557817b15590e161b58ae086e30d84577436f86de0dac1ad8ae286df0d84578436b95b2000c56d436195ce0b1c574435b86460d5c56a4323866e0c8c5624337869a0cdc55a434d86b20d34553435986b20d6c7098e1115010d6e0058a8e86b30c6c54e435786460ce45614323866e0c8c5594337869a0cdc552434d869a0d5c7088e0f14fd0d5e0058a8c869b0c6c54d433986460c945584323866e0c8c5514337866e0ce47078e0d14f90ce60058a8a866f0c6c54c432586462a8419283371c16382453c433780162a1a192c31b15290c8e19183251c1a382c53d432580162a22191ca970637267c549400b93362a12004c0091452002a187c009144e002a186c009144a002a184c0091446002a17fc0091436002a003c0091416002a002c0051392001a178c005138e001a166c005138a001a001c0051386001a000c0011382000a165c001137e000a163c001137a000a15fc0011376000a155c9a1133a26d2154c99f133626ca150c99d134226c214fc99b133e26ba14cc98d00150a464c4800a851f261c005428d930a002a145c97500150a264b9800a84ef25c4005427591f2002a139c8f7001509be42c800a84cf215400542658e66001a130c731000d095e397800684ab1cb400342538e56001a128c729000d093e393800684931c9400342438e46001a120c721000d08fe37c800284771bb400542358dd6002a119c5a7000d08be2d28006845b168c003422b8b3e001a114c59d000d089e2cd8006844b166400342238ac2000a110c55f0005087e2ae8002843b156c00141fb89ce001a0f1c4e5000d077e270800683bb137c00341d989ba001a0e9c4db000d074626b8006839f135400341cd8926000a0e5c48d000d072624580068353122400341a7890e001a0d0c485000d06762418006831b1204003418988fe001a0bec44f000505ee226800282f3001c225800482ef001c224800482eb001c2238004828b001c22280048287001c22180048283001c2208004827f000c21f8000827b000c21e80008277000c21d80008273000c21c8000826f000c21b8000826b000c21a800082670024219800a824b0024218800a82430024217800a82130024215800a8207109c0044101884a002207fc421001103f620c800881f70f3400440f9864a0022079c323001103c61478004818f0a3400240b385160012055c289000902a613b8000813b09d4000408784e60002042c1450009020e0a1800481030504002407f827e001203ec13b000901ee09c800480cb040c000405981fe000202bc0fd00010156043800480a70214002405181060012027c0810009013603f8004809701f4002404980f60012023c05100090106027800480770134002403980960012014c0490009009e0238004804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xbfc193478b858e016a1aac35513551e261a889aa86a70d4c4d5414785e2051a0b8c17113451e1e0b589a282cf059c4d1477d82da268a0b7c16f1345159e165856684e3001c1384779910a26aa2edc5db1345175e2eb89a28eef221c4d5476f861e262a39fc92513591cce49489ac8e1f00244c74469924226b2214c87d13550ff649589ac87e7249c4d643dd924626b21eac3dd13590dae16384a2806b002421440218042009c01a431b9356236c1f9864e806700cc23489a281230ff40488b6b019a2d845b18b6d0a922d345a88b3d06d62c8c27e8b2481231c3c1ea8b4d06361c3c048836b167e2c9c1e686dd06b60f241c286f7078e2ae44e68aba86372ce459e831b06d50246591809116491cc60d5872f84be08c2396c6ab14a21aba0b4c16913451cae4d689610c6219ba394c09f01360a7a393c6bf096e149a392c4650a2100fe134803f019d1c8e5f2860117cd125624a89aa8e430ccc14f4455857e1cec23c84548e3f17e41d8471b8ffe201c4dc46f78dee2b321eac3d516a9184e3098dda8e2b184c6ec470f87aa2d5a1adc35b15f11b7636e8b088df705440ab83b88df301dc13482028d3b26a438588330fa507b60f689f103e10c0e4d483030cd31c2c3ed42a599ea0a9467b4513986a19a461b450d9a661fec69a43e980520aa21ecc60f03460aac00282a8879731c43718c6e8783310c6228c35186e30a45038c20870f33d43c38cf686e320044dc4357878223cc4d3434d88a21a741554337814208c2192ca1105f10c8e3fb87f313710ab649387a7135105ee28989ac823f164c2f5411d857e1152054c11d023e268a032c06501520a7a069c7af0f560a82065c0d313b20362064ccf5055a33da005c3250df20c8c19b836117260d341ec83cb001605ec1ab837116e62d845ba8b23070e03245928b630a1a2bda064cafd1622032c5918b6101922c12065cb1f161a2c745998b4501962d621e5c3cb165a0fa40668b4087b30fa406683d9168a2d6c0058b748df305645de432597a22f3c37c8bbf064a2f0237cc361171e1064213840182b22eea1b0c4010df20f545ad836107b22d1a37ccb7107aa2d545a68b6f16c627a45b043d586c22d0c5a0838706d70ce4594436186720f2c597433987aa1be437d836106d61bdc19c46fb86b62bea37cc6dd16151bde564804515951bd663e800718fd1bce65b800519711bbe377829719891bbe4d3873d19891bb66b183211ac11bae37589ab1b6e23746da46eb9b6a0e946db46138c26375c1f88dd48c27184c4d646e59bee0c3c6fc43e79bfe002470043d987962ccc1f386dd06ae2c3a1e5c3d90dca0d6c1e546e58dba2c320accbb102b22ec42db8bb282b3268c0ac8bb28dbb2c1403c8b068dab2d845b185550a9e0aaa01ac467133600d2363c2cd05511b0622f85dc8d3f16242f8469d8e0a1d9234dc82f105226e2348c7890d210e0e6d083831b451a463c682aa8d1b1ecc25684a28d1712cc16387b3097613d2344c5ef044a072c1554687935219f453787d88cfb1f444d44679834a26da112c5eb044a17ba33bc64b00de0aa233acd331a6a20244d446738346059a337c9ad124229bc49443b9855e0ee21f8c3f10cdb0fcc4d543df87be26b2335c2cf01560b522ecc5d913450fce49e83f31359199e2a182aa8cc306b40d7829e8cbb24e442e892a8cb71b1c12589a2822b084c08a81f08cb306bc02d4657934e1dc445185ec86ff0df41bf82a8874f0d141a1829e873b0e741d389b68cab1e6c3d082aa8ca726a43eb8a5f0fb119463e989a88c9f21fc4d5464b8406082403e8647842a0aa2322c8f10bd50d1e4d6844b07b60b3c1a3828311e2229a321c5510aa626e2320c8bb116e22d445c82ab0a9618fe2a689b88c7b368445e8da28c67201440582aa8c4318244dc41eb83d6274c0f7447d942a0e62022c04508fa269a26cc40709b1187e2ab85591371185e25685228c2b185c30a89b880f701ec15444938f82124a30ccddd0826377a2efc6c30bbd184e6ea8dd7128226a22fac6db0c621aba2f3c6c30d55177e2d784ef0dbe12e22eac7130a12170e45f88c31371170624f89208b7f2fac60045ab986a086461b45a98b5a12022d3c845103916962c8859a8b4716bc35945a18fb626a22cfc71d11e2125a2cec389136d166e4b084530b3322ac53188ae8b2f16cc2b885668aff37141848dc68afb36846d188c911960aaa2b2c7050fb5158e4aa895d093515864eb80d28abf24bc2aec92514b224aa2adcd111a3d14ee6b682ff1add14766f0851c8a731c2c4d5452f86760f6a26ac4d51bd5147626a8de88a3322dc45a89b88a2f16b42c784848a2b25644a889b88a270f8c50083da84ab0954130875a8a231b0c27785248a1f25fc4ac86e5131d142e4d185d90456175a284c8a914ee22b227ac4eb0945139e0d883de89cb0cbc4d544e38c46159a270c5af0da217ec2f944df8bf617fc4dc44dd9b420e046d144db8ef628d43bc44d983620f9226bc75d14ce1d6a26acde5061a379a267c593114d132e31d86390541127e3de849e89731ab452c86b2894b1e0c46a875e89431b0c2778522893f1eec150449d8bd629342f6449b8f021e0c4dc44999346175c52685d4892f269c3b98a670ee112263618488892b1c2c49c887e889311244d444938f7e0a82248c6311359047e08f857d1355) (ReplayFast.packedGroup 6 0xfc40d883de92571aa452786ae925306f40dd887e898313042a0853e924f23c408f492588b6047232dc65b046e1aba490c213024e082a488c5bb0b720a82486c151053d242e47585ff0bdd241e12e82308d13108c3ba82430d11240e2da85b30541240622185ff0bf6145247fc45d023923f6086812d0f29223e1598093111d23ee08681490f2923e64d5894d0e161dc2427c9a90e16213a47bc4b30a82149a47ac2ab08a21c4c3bd48f393561ddc3bc87070af20aaa46cc7010f41227e42f889e9187101c2098468917f08e404b81ab0461229614f86610209228645c88bb055516de25d84a2841b05740a689a30b6e179a105c20b13ba083244fc7030df91c861988720913b26b420383db1137071c0e2829e912f04ac3ca489582ce27d40b4419583220654154488f80ea01843204887849608dc2fa48859346091c0868168910713fc1b54881906626a243fc29b053a0a7a43ec86510ce0a8243dc86510df1c5c3d0486d9a7e349c6898d16909f26a441086508f9b16bc35e86b0885b35f46ac842c8f9734dc6a347c99a2a34a23e2cd151a491f0e67c8d0a871f0e3c67346ef99a6339a215c42b0ddd1bde61d8c4e8deb30ec62a46eb8b4a3092374cc0f1849106e6078c2a8823106c60043cb978a2f720acc15917ad0f265e28bd6871f0e3c1e48411079632821c7c38f19a90f2637483c90f9a319a374c6e50f963142372c6130f9230f2309c5a50f8a309a2d2c5a50f8630422d2c41b0dee300a20dc40908362fb2204c15908122f620acc3eb02b22f1a2cbc321109d0f66303819b07b116062dd86df0a061aa2271c5b910c20b2c2c7857309c5134e09d81370b49134616588670c72165a20fc6e90b01107637484d2882b25bc268427f882a09fa175c41f05d50c1e20e8306806f107401b433986721bd21c2c33916a20e143758b6887d70ce41f586e516a515fe2bf861290c736746d5485b9b3e36a242ccd9d1b51215e6c18d9290ab360c6c848479aa210c2411cd2f1a85207e6988d40902b34bc6a048139a223482407ccf11a0520366798d028fd733cc68247db884a337a1b7cc5b06dd1f6662e836e8faf30cc62347d59862311a3e9cc3318911f466048c1a8017002c5fc471580162fda37acb5107d50ce637a833916551bd65938b3e87cf37bc1f344279bda0f9a20ccdef1be510066f68df2812302445f043c781222f7a005c09100162f8a1b0c3c71791024637a8401084e1064048836117211bd61e38bcc8de70f1c5e543e79be20f9a26acde309a9184e6e986128ddb374438a457f9b6215fa36ecdaf0db910c66af8430885f3574217453b9ab614ec3768d668a7714ec6b94425994e1092210cca50841105e65184168ddf327c208438f87961bbc3798c9d071e32b2379c6f319751bbe3778cc686df31b41b743fb98d60fea1e6cc69079910ae63283c887971f3421586f518c60f2c63946f58dea32023e6cc4d0f9730e43e4cc230f8b30343e1cbff0def2fa420dcbd5081305645e143eb96ce0e120acc6eb02b2106c2048b8916ca0faa0acc15917691bae5a786e5964e2cea1adcabb06b510ce55c835a87cf10cc1f386e51bf90f9e1f38e04886710cc37586e51bf51bae1f38e028aff15fc6e186eb1b7515fe2bf8dca8dbb1b746e086eb1b711b762bf8dc8886310c43768d6a886314ec6bb442f885e1bb46b4442f8a7635d2216c42d0dda3592216c53b1ae11096212842d071e32d2216c6f3198510963778cce88431084212838f196510963798cc088431bbc6664417882e10841c78cb088431bcc65f44178dde332a208c411082e0e3c65744178de632f2208c6ef19910dbe1b78411079631ea208c6f519110fee21883fb079631e21fdc6f5190d0f3621783cd079631da1e6c6f519090f2621683c9079631d21e4c6f519050f1e1e3842501222e3420b43c782b22ee21c2c385084210441fd8b8a870b05645db435b879a1b741ad83c9070a0f1c37b4335866a218c4d547b99b7a0d5c6df462b90ce15cc31585668483269c22882ab0ec6090421a47438fee1fcc3108446855b0fbc1fc82ac886f26b420184368cb30b1c0388658820b0b2c0ad812b02090dc66998d350cea0dc237ec0010e861c6437e4303935224e418147b5935212cc3ff87d689470b1c25484a28d3f17e434f4325856a0c5c192405b858e018402d432d85960cb408781048d83268c2fe86c08d1b0b1c045807100b519fe163868c89d70b1c275868c8cbb02840df825f02c208c2321c2c700ea016a320c2c70cb1185e32e89ac8b3f22d445b86430c810bfe17f87ff10b5143e279861689eb167c4d3448d858e13d223fc3290919112e004850e87570eac4d1436d86da0dcc1014395800a0e52222c2cb08890d46165847e85b3112c4d6416d85b2276416940f18a4a28e429540b3935602cc078835082d7268c0b589eb02d913a625a82cd0cfe201c27445618ac2035a28bc86b0a2d136e26d89a681130b3404443e187c226b21edc3db13590f8e1f189ac8de3001c37845dd8bba268a3d0c0010df91e7e18488fc8ee322044d5430d861a25da39ac0050e69108e3b889a6861f0c3c211479d8fb226a23cdc7d51351133603c89a109991e663eb89a8891f000c247479785fe216a236c46d134d1dee3bd89a68ee71dcc4d347758eea269a1a7c34f13551e561658104864f))) (q (ReplayFast.packedGroup 6 0x273c06b4aa58de62152551c409082216fc4da8bd293a303544e880d8954334e454fca4d1a9214ea54ec527145614a24dec5fd13792a6e317862d0541266600e801b002a191c4cc4a9996c603a45b0453f8cce14fa4f7c9ef0db92a5e4a3876e942f0e1c4d347cb99ea285c67b442d8f9610b250cc5af0db21ac21f0c9ad07aa28641f046cf8d9e1aec3574a958d522904358473d84be03520a9c14f02a60a7a21cc43912f50a5e14b873d134d013e0f4804f03dd2a4e6148c3e930f1b7451e8986933311044cc46478426191a548c58911e217b452885f087370e7c1cd45b188f216c422cc45902392a3e2d88454951b209c232852481330264545459d9b42368c1c1859c951701cc3c54a6387160aa44648a62951328f46c64a87934605441754a8589660aaa4efc0cf13be0342541c5950f2929263188963125905b6141816c941b0b5450682d28223043c088877080f705bc020807a8bcf240c2f348ab916229244554a8180ee0b5253fc15113461b0c3964a45935624e442e8a4494fb1b0c08689a294cb1afc25b852285d7268c1d48a6485d30bac1744a458ee229143bb4a7b8c6225844964a7990162284533c00305c20aa2532c03102d1298e00182aa844f089c2f84a61848e07a252dc6e30db2296a52fc8f1077d296e03b8202891311942444a57808e00ec3be46d78dae00a433582a894a7269c1c38cfa92e71d944b9825705551b5e06e806d01a90e1636b8384949f26b40e1843c93bb2f945f3819b03460aa23c3c077059d199e2a0866680ff05a403f878681c3038407189b68aeb0fbc2ba48ff8a0616d423b88fe93930bc41554993814213f43594981935227243cd484789f6260c39647db89de1aca3dcc7b913011bce4c98846885b27744c9842c8a77264c29d443388661bca215c9910855105e4c884168843264421043c793221f6a1c7c433078d0d862198360812310cc048435b86b610cc4c8838e8dd710cc1ad86ea8c2710cc1ad861282b30d6c21981588dcb0d6c21986e5189d1046219835b08211026219835b08110fae219835b07d50336219835b01991696219835b0b4a30aa3e8c00b0fa115fe3dc857e8dbb1ee436e485793ba215a42ac9dd10a910be4c9842e8863264c6a98430949b27746bf4a3d93ba360251dc4f309ee0a8241bc8370edd1c3638689a88817102c1d9831904da00d251cc12f0f2928de14f83b905020b3a020c169008205ba51ac9a90542286c37f8650945305840b1829e941716ac62146c193461b0422f85fd1415289e15588a10e2622b2512c9a3047a05540b44a238e3206fa510c79b14b61e6250dc7b10f660a82509c961137f24e44df4a11811e0352507c9a30bba282e52285d89413269c23d88f10845281616e82e3136d139e4d6840709cd28065b1854916c127e62078131040927d6450885d0b3127ce42e88a10ef127be31e8da493db1c2415549eb86b610cc20487230b7d27a6420881c93cf1c341ac865093cb018c10a81f093c7046c01883ad02e51ab635686b10a06132a4edc2a519d2334466b47158e6e1cec150400b88661c544f18bd313c2276c00549e3878e002a4f0c9b5177d27766bc83351af510ce5c280a9170d0d6e1ad8467086526464c889a893b70d8404849d98e462f024ebc9a300560e8c4eac11b02d127164d484b5101619f2457c9a7086a08942284505938a22ba0e6c1cd02fa0a82280c5010a0a0a824e9ca370a4927362a285471371272651c85a084a3095c128879a898f1d8c3b2846711ba05a2246c4c70919271e38e88b291bb237403444999346236c2bd849880d30e944d5405d80d201724e2c24f114d270e04182a88b0f17e42c383ba931f11444c749c188a20aac3838764937f217439f498d931a1d92471c78511c50a9e15382a88aeb10141f243ab934617e42ba83ab145e17721cdc39b136d26f62fc82aa870b17ec2f743399b4a369c26e8d951b2d033619c80cd070926ee66b8ce8936b2f940cc8be6936734cc1738d348e871d0c3cb89b88467162445782330be526c66c48d96933701dc067427b93521c344cd827a833b047c2c9819c935f2f943078be6934b302c60949a1823607a24cfc3ef07c918ce69986331a6907760fd81dd0f31267608d835283bf16840ef8650837f1bfc3d041b7837e070414f41b5836a06dc14f499980d602224cbc9a70eea298421a48e388c6238c3b0499597ca181c5f349939aaa22046ab499199321c3464d437986f60de22b4c5690acd06760ce85f2931f0aac1a68705131b28bc3b14565900a15924c5c56705411c4615584470e221fc24c4cd2b1a79017602e878a930f36344c2cd991b4926062bf86dd09aa1bb4200851d084d0de61bc89b68ccb1994155497d982630a23b0c75f14b61d824bdc4af06d525de23d84f492eb193c116877688af115c08e49738eba06a43b2497188c2150c294496f874611f24b6c9a90e16253432849499062119425b86cb0a450c6e4d5870b0af60c6a336c6c312910fe61fc866c92d7103c09886f88f27028412f80ce8f1f1e4c3c789b892bb26ac45088f292ab1af42d1409587b6101a049c093012a0a7a103c20713e608224a7c2a1122204724a5c1c7038a21fa4a4c5af0d6909de13b89b8928b268c3c389ed02e1250e31d890311fe132a4a0c9ad080e05ea49ec5bd02aa1aa21f8c939135a) (q (ReplayFast.packedGroup 6 0x2d2618b899a968f04a40a34aa382362a8a5a2c25303ba0aaa5a1c83114692a7654e852908ce05a2597cb2f05550d6e1ad87c2968306342904b3f9182231c4dc44f989f2116c291426584ca09244564a33934e10d4519877a967b11dc4924b0d91920aaa376c5c30e691476376851c95b7170c3334aa387f224e41a74a1f849608dc3554619943e2c34551436f95b618641b749eb943e2c344f547b98c321ee23e1cadb0f85204e56d88128ab72b6c2ad435b961a287c1ad46eb961a287c3754613961a287c3094159961a0562372cb0d143e1b92208cb0d143e1042204cb0d0811033658680cc8b7f287c2df45a5943e2c342d247d1943e1f42005ca1f0016302460e44d58c32135228ec6190a392cee56d8d0c966f287c6034b35943e3012599cadb1a1d2cc641884670a4525b6418896c965f269c38988f5146610d2501c25b136d199638e88b087c726b41f18a0307a9198e3318664965b01ac0684b2b821e1e52594c11b07de0d3a073c25b01ce2b12593c1230f2911ae0978a5a856f26b40bd81bb056d115e23584568deb1bd41e643ad875a05a21a5c3f906961c2c3bb4107820e1e52592c9ad0f5a2b0a516cce30f9633921e0cc2f078114ae2938a2d0a550f860dc83e0912f043c44b4a1f97f606cc5fe4a0b984230b450549f1935a0ac420383db935a287c1ed435586aa27c43c44b23808e0aa23a4c8310e911ab636f86ac9643101c4cf4b1f9512366258ec9ab11721dda486c15712191d1637b842a8b6313e43a285b0885b1f142164b1b8e2610d2121c24304c222aa58cc25f02aa08f40468230962f046c4f24b158492099445549e5848e2792589c1690ee302a43b84b11880e1be2587c11302090fae1f58b0d964613f45924b0b982a30a45394ae580ee2b92584c53b19d92c1e4d48831096e19f24cec9ab07462672536c08f05f1267e19782b1133d287e50f83de8c47188c31282a094030cbc1f0479b935219f4536879a87d70fac0668a0116991d2622d87628e8f1d1c3a4852293930b8440289c88f0f103c3c34b018d7e1cb2564c3cd187e314a4c8c047007203421fdc9a9096e2c02196c12f06590f364c883cc86df26443e98c2f06de310c1e38c57101e0fec2ad853b102a33b45528cff10b2343c56487b8885726442154b0593220fea3ecc9910fb12c0e4c8836e86b726441ad4b01935224fc32849c993920aa257fc08d01ca0352169c2d505a60c84141877a8457160c2b3822b0bed2bf603b873c8c5716343154afb80fa0aa2483c237120d2be623289a295ef20c4232852295eb26b449f87a70e7d120e4d687ad09052bce4d689830f6e11a202dc1bd057201cc02d4af18a1a348a4d2cc430782144c4d24aef87de100c15881b907c92bb623a8ad8954f11cc5534aeb8b12180c2f9422588f61b7c1124a738b5630fa517c8a714e622a22eec35f1b290a9e6d08da31196227a064ccf519ee032415345db8bba28bc2ed4ae98d721b144dc4ae788e617f42f74449889226a2542c25f041201f41014449950a11224ccc063133127b64d487f513d92b9612f820294f704dc09d85ad0ae2163456b4217930629ea108c217042226da4e8c06b13a112fe25f84a295c7132c354465599ea195467b4ae18b22159a515c7d7145623da56fc077062e0b3a56ec54d05fd15462a585510af92646630824b18bd02464c8809113fa2f6a048c09117e527f65f28be713fa2f4a56dcd09056a341a44fcda1113e368a56cc4f712492b5e43e898a885326ac2bd870b085229cc3274ad5846e02840aa873095a70724155433f835a0cfc51c4ad193fe079a567c9a30066091c0b8477993561dc452e87788a0713fc28182a0832f065c0c989b686d712b41b54acd82ba08c2565c31700512b2668d8ac79b4a2af66958d991a7a2acc5444a4597820f2c4d18bef17e226d451ecbd30791215e23d8856920f06ac4834a07953e27ce69c8d3b0a1a348c3e249ed8e12260242bc6e7023d1f5e25985410a5115de4d58939114227cc522857713d90f864d683ef07c11f4e3eb87d3186a30dc6168c21140d215641087ad1039076629281d90a450a660dc823084ef0a6413b43e987720c5c33583e88de71bcc42b44318862215a20bc43110a90f361e68416871f0e3c5f9499181222fd242bca3d10ad10be51e8d8e884b10bc69b8d4a884310844c8842519c129362108cdc8a77108466d442f8a762932052cd4f085d028e05180a48d9b26a4319860d0c120dc2125c24b0d9a268a47ac8f5134d2ab60a18aac887304ec21c4a13868a0ccc50989aa93e727cc4d54a8f8472025c0ae890694ff20c455e4a6382c229fa3edc6df0fb5278e12389e294471cdc51149bf937e26b243dca13135918a637f89a8812b189c4d6862901291eee3dd887a91071894257888291fb052447e4923935a24e442e8922887710ec4d54a2188ba2a3a44fc38d14c512ee51089a88383070405182b30c85129e31284bb094e220a3d5c7ab113d0f2e21983ca958b01ac06a43fd92be0ff2561c93f07e50cf619e833f053d2af625b8abc958311843b14abf927226b255ec70b129a1f7255dc87d0e7d2ae60f38ab78236268a55ac9ad0f4e257c4df4ab39a9a10ba558c47b0bd52ab655689aa814b029414f4aaf8f4e26b2556c8a10af21dc2555c5730acd2aa628282aa954f17f42f849cf81aa) (ReplayFast.packedGroup 6 0x282250aca15052e269c3d082b1134e252c14b8831080e0fc4385865106b212b44888b9717e62fde23c8ad892e70a0c38e8ade8d3b0c5c54045a186b21a720efc1df12e616825fac7f9095212ea5cbc29b172e21fa5f9c2cb086e0a822d3c5070b4d029669c80a497e3234445a87768dd71bac0524bef8d76149a5f6ca4d19d92fae0d88345074e0aec5e6468d838e1a325f4c47308692f564e482d4931724444c5464f91ba0ea41d187770c9e08b44b94007800e26e258ac93917a9287e2c9819d0be6180c155488596ee221230fcb630c3e2d8219fc151067d07a650f81e89503101c5404665962a0aaa08fc911054211e436c811e8cc7186c331864c87ab0fe449c83d48a0b164c282442792be1992200c401084d25a62c9896897c716244544be18c361b6435940a38146241a302c26900ee0c5c5aa4437895a194215bc403056e10da301c6030c0a26e25efc83108b629923edc6bf0fb52f7606683c897b333b429fccff16410cde5f28be7132a27745a683d9000a11ec42584c309de1b7c29f414b82960cda5ebc7c9140d2f5642e821692d325a438e8a2e87c3302c609841b07c12f466968d3c97770c5c5d0c077139d2dc6394803e833f2f940cf8be696a7302c30987450b550de607383788c970074035864a967b13cc5a94b3797422f92599cbe5045e2f9a53dc46f0bdd13b639d84ed16791f6609f863514f510863ec842096072c0c21043c78fb20f1a26acb03078d106626a84188803135420048139666204a59acb331a392c865998d1a871f0e3c59b409181222cda582cc59160928365f88b3485cb1ce4172424f849e269a169ca0d05a52c765dd89a896332c744d447a190be1e823d2cb7113511c0e3d2870295df070c58c434b91ba0d2a576c1b116412b761958aee955b16ec5764539875223741d1853909ad2aae0ba8aac887304d421c4a8f83562a3a23bc86108ed0da61b48d9492db25b44d4408b90562b7202dc08b00b523fe39d88fe878b02a41e246eb955626a2215c6eb08552da6067879316d12f3e0708a1095d71b445754bcd80c21a325e5c04501ca15825bec3f907de1a744d54153846e054c3984b3f967e368a473c59f0f2e1462442c59f114212cc295441f883e239a0a4c9a30292221254bc09b00cf019c5be4835906a2a5a483c14b120d1b96372842a96ef1b2435d8518965b2ddc6d049659182368a074c0e916591c3e4b2870e94db0ac45364bb5987e1bd231fcda11b46231c6d1857d0aa2230431f4b0b976a2c2a5e4c59516dd06a60d480f08e63028439849a187de26825e3cd951356361431e87b88def16fc20d46eb8dd616ac37b4bc582de272c3be4a45948a2cd2274c4e909352cee67e8b3a97871b6454a4bb5976a30fa5decb6301de2d825ddc4b5101612ea44bc149112d1d8e382877f0ec50dae1b582a0977324fc4d64bb7839206342f64bb58a26308230ec61d08552ece6d08da30afa0e341c586c6849f1c4c12788b097630c5c5404baf84d2033a032c9ad056227c444e81c700c90f6e4d681c307b52eb603b826913bd2eae0bc814502ee289a536c31714d9294e2178d988c3b2e3437b44778c3a11da0d0c1a10a451f2e59d87cb14a52ea66748b9e8a0306d411843e18b5630fa172c8450a02215216fc2df05ca26da1d6c9a300620eb2130c3e1135905ee4d6840302f5093e130824e974f315c58243698bba0da41aa49c985ce27225d2c6d915362a52196cbef1669053e0a7832c974712345504ba187b22f9a5cfccfb167512f625e84a297370d840488b371832282c1e08a9b182a2e6c5cec3c90b7d06f60dd81bd053d2e6e06681231699036e52b80da869b20c41a64b9983c61f72102c9ff04091be60d6812b0df12dde5bb8da2972f1ca45454b958b7e30525c9c66b059e0a161418284972319ac3234b8f8dbe2ac25c6c5bf0dd12e2e6998d35136627225c4ccd919d1272640589c8970f1ba43a24b8599f62cec68b4b1d92722c725c1c4b310161f72119c19d04652e0645088ac96ff2f945f389dd059a08ba1e6cc5307992df602f878a96f701dc5424b7980ee00fa554c3590ca108ce1198aa8930b026c03980ce8f73216454489850f710cde11b81b9066d2dde1c5838d05510d36228834c96eb11843af4b738db2161a5b8c70b1272077a45ecda1117a368a5b7c6e30db2296c4ff807704092db623985ee955734646938d1313e511de2c88aaa823b140c15084770239040e2b0810313bd2dae03b89de96d31b8c354410382060382046c08d04721cc25b3c2a519a12ca659489aa861f0c041874b65860226da3e1c6ef0f852d7e2e188030e692a8e55189aa8e1f1b843874b5d8c622862089c1130f291e3e67a878f19ed2d6e22f854301e10d561aa89aa887b0ac421e46238c462c025acc66701e12d5e385867c96a718bc5a9486f97a621ba0d0c1a10a4d2d56335864a96a713241b5433784c60cda533c24b046e1aca437c15914cd1c0e381886e92db12dc4b64b51909a20fc28c4b4f93660aa45a5cd3305c234d2533c5bf13b21862246cd331a6a26cc5338632824712b424641078246041a58ec70b0ca127b64d5870916391e8638187190f41181e3038a908c1f27b4224424f849e28ca117c6070c1e0aaa113c22f044d0cfe086833e8b3304343ca417b856205ea2c5c58b0b310d363b084610699)))) (q (q (ReplayFast.packedGroup 6 0x2bc24441db853a0a6c0f081b705ea05840aa8a29172e268c1ac888f0911019614e829b03c206dc149829505e60bd414b89ad149e01941cb8391074e07041ac89ad080e0f7c1fc89a7135601d40ed41e185260a544d3829d05360bcc17a82f7052e07bc4d6889d00ca101c4a5839707220e9c4d583df00ea1e2c1fc835903b7223c0f081db1352213c244804110421c2c3d18ac117aa1e6a0f7c295134e0a5c13b886910d607bc3e08c07092507be27d827710d20a2414a829d05360bcc17b829703dd0a461a989c302dd07be4c1872d049621744d58a7710d621a419a89a711e2198457683f3052219244d4892f05ca215441d884300ee07bc2d786b909be2ba45b4849b11aa1bd4445879e83df01dc1fc89ab13460e8c08d899d154607bc063864700822b2c371893c851318ec6304277852a269c13b87bf0c521bf213bc2770f5a26a213bc295134e0a5c13b863b180e132a13bc295134e0a5c4c18293104e169c03b829d0536198427d881d108620ec42082f305ea0bdc39688c318be318c36189a30d761b2412589a711e2298c53e833f051210d42638b690bc61c3445688a716ee09dc4d588c106660e8c3c44c6390fe0b1c4888bc30d521b8c62e8b5498c30a544d38297180e132a144c7830936145445582891259317e141871d15bd2da6022847909962da262ec0771595225644a89a298b715b43bc4c339356217449d895c90df30cc4d6431390de0c4a606cc0d1359160e2c1856d131531663e288fc989f0c8404782f88eab1d64228875503b1270e02089c297fb0a544d34b9d836e1cba360c9a30d8616bc3604b1390fa26b246fc939189d0f6e4d6896117f9095e4d682b107b5092612482570ee515c61258b7716250d462b8835080d3237c0344a8581420c5c158825f15be1a7403b802901562a14154431397a6268c5df87231739038e071831301a9315e4788a2e888b18e422247cd8c4e1f321f0c3e1079923f669d8a9e8427084c47e40d18076009c06841e98152087c0f44423808a108a594c0dd165130be39c88548093014c02482d4934b304c5058c2f134931562ca8593040525a6478896898a712dc4128526968f268c1d1811b032a053405d42db881e0b6a585c3b90f0d16961548647168d0f861f5843317b60cb460a85a516160f82628c40f111e0cfc51b449591ba1252140c2810f0d2f0e4888bc2989f26b44c187ad07b90eae4d185af07553136447833f10fd1b4e36984b885bf073c0e984ba800f200416f8809000d1c0e38a870285df0c5c43f82ef00e6273a624c2b50b7e0a6c3944ac18f0a2b025ccc4b31732149a623c80313992f1644785308dcb30843724b3f967e3682261c84b09861fc25d7c071175d02ee5e289a2816f02dc05d8168988b0cd4197873e9883018411f4c239062143a495c9ab06520dfc4ce44ff89fe24aa298c7211845128e19080790a62023c07289ce83a307442514c0199a2300261fc4b3073d30f638c88d893bb277439189a29573092c3618ab89877268c125811b02d130e620980770cd530ce318846895e726b44af8af293ab27544d149d79346091c4eb48eb934e1c7442584228deb1e0c47584348b7f1eb418b82f887c30fac2198bdb065a0f242df83e11816184c2d586f494c328a40464429885226aa3aec8db17d10e7e41884650a410c3e4d68939186509361cf824d061d08fe08d8a60844720c423282230dfe08fa111c4f30d86240c51d82230bad08fe11f875c8f3b0d643ce4c3390fa0f72612c9ad08a63092570c45315c130263618c08986306cc0d585e6962b1eb458a4c2b8ab62052362c3a7128109fe362827e984f26f42fb4429929a10a25acc4ef0d86142c3618b58890726b43138983090510a64d588db085103be4d68627127e3032074c0e901dd30964af866e961f06b4587408980c60222611c29f0cc22c3a60fc83108ca135a60dc6c3183530764d588db0ae2219c24a4c1b94761aaa13fc82f04fd2b0e4d68627158509fe4bc89350edd03e641880f904f609fc1824c118d8613bc25c4c0f896e1222549c15f181d23f6093820e863b06ec47e4043808609a418e430b9b5a1b7213fc27f061527466098a930799056e1e58723065904b60ad81bb025a044a2c2c0dd13a115a62c28568863b0c745b5496592ca3682607c15b053d288e4348a22981b0fcc53b83dc958b037456246d7811e09a403b83170dad302627d86aa960b26b442e872a949730fc58248b19162292c4564c0792222fda5ecc53b17b1198e4158b768af3050c2bc86628a8711842a1852497bf13dc5ef404f809e0aa2077c0ef05510fee6938cd907f51d26228874889f320c427c4b07935a260c5924a6b94d62c1a602ccff1025300e68987c496a71d142898b5297d31c2c3ae481b97d2269a175c9a3048e0baa40cc81b10321aa227cc4f901a530064d38ce3070e1f0a17dc2fb06220be25ffc061172d28964d183a3023628925fdc83108b6135a224cbfb08910a964d38ce5054a2ea25fec6310e7d019e033829e97f71c144c04aa392722a8a4eac24713a9106618b808f05f10fee6748b8487ef20c41fd430f87ee0c3a1f3c41907cd2ca603680d6942b268c50a89ab065e0e8c5944be988a22fa234ec2b10d39024e43f80930c850f8e6e783e307de2f1a5fcc09b0cb125de4d3884b12ed2fce4d3871d1096) (q (ReplayFast.packedGroup 6 0x11cc47a45e39176316a2b9c3450b31045612381148a3f1c844b7451b89f62992241c9ad090629dc583448588a626b21f1c9d30a510c9e14b829517e50b864d5857311f109e65738a47154d08ee18b80d48423163424241f19a66200469a41a5935a1e9c561415b9b5a26b40d88dcf05b22f1c19783e2818b09e415440b393520c9c50a403584da00d2004c0090d862f02004c15b00120fac59c89ad00b60ac44a0834510fd0026004815b07d62ce44d487b10f660a544d38a29059621fc447400982b60d8414d86c3155a2f4c5ed832d0d7e1b245f28be70c2208ec4d183eb1672147c28d83171352223c4868b19135609344eb87210cc22c5c59b83a301661e64004871a8167268c48686bf17ce2f940d283eb1672147c28d824b0236178c4eb8721016e031406086610e121e6458c81f101660b8410843278e1a1942108c32704212ab61f58b390a3e146c14e8b19178a26aa3ccc9a90d0e1e643868aa2933324bc4dc47418e822ab2260c6e709811c2633089dd16fe266458b82e7135626a43848686898311ec42284c0964f2f4c3918ae88ee326945d3407f935601fc0b48a790ee1077612981dd1379130e3fc84c2964b01141518496901b0ebc1d989b686270c4c37447eb910a2ddc2a1404b80de012c10443d3866a104c1e9844486831aec36489b8863b26ac418870b11ee150c4ba82aa83f30d0418e41f78fd620345168cec819f07dc0fc80ce90af23c442b43c987d60f222bcc6bf096e25342bc4b2385622b7a4e0c45116ea2702587c9a901a625b2539c1990bed0f3653983cc94472b043c28461144528f60668a3c95d32f6c1964583826e04ec09f86390b052b861588972949f0cd442e8a4e834b069430089a295a70c5c57e4acb84b62f3a55cc2f905f62d9254ec6df0b45226e4d6889b0879233e6168c42919b233446789b8951b0c4c5c34055934e338c1c38ba88097012c02a82d48c172f945f3860b0c2226e253ec5af184d29c61658a288a5b12dc29648378d9225e441b4a638cce12c252ac6310e65291645088b08a5f14bc4d64a3f9176162428448fb8826101c39947af8f5e048a460c8a10a1120d621e89ac88e311c446042e585ca26b2258c6bf096115262a489a2825704ac47d428f96ee146447b828f1069257646e895c8943119425043ad9346046c1d64a3787f20fbc60644b1896214aa2ebc3570731152623285d6887f268c3618465184620c460f848b0e0a240c2a4420b887e082a085c10b164d28a615087150b81288e52e875e941f1654095829f058e240c1508453090927ee194839893d71eb449149c3881e28da226c403089914be201852e931b0dd46ca494792921b2c25b8a3f073d117622e875c8933268c232849888df11bc2fe8442924b232c5f148ef81062c8a18cc4c50ff21fc2070c31901c1239612f8b6a861f26b43d8830e91c326b43d3830e918701cc5654501846e1402460c78508d921561a282ba909f13f4483484d853e1c8459540e996c603a45b04205856a21ec4d441bf8e2a06fa101c20504050b964af82e514aa11a2130c9ad065e0982421c049055121062a88b3e8ecf1c143b34299846e0a62410c0f103b22b4a40ec831128e235c364876e90370edc19d8398902f228462d82aa8f8311ec4788480862b23b418a47a3908a30ba3cdc9ad067605ea225c13f027602a408d8ad713550c56426844a83230c5401a41179346045c0c880ba86270fac189461993d618644d1478b8e7624923bac4ef096620c42a0873d88ca1b0c29642ad87de0ab44d6457793561c2c46d857709ad1cbe1a2887f111d15de4d588db08c615da23ac2a108ea253a387c04508f6097c067438f871e2f94048836117822efc4fd8be6860b26a44198304874b26ac1d288e487c70f8c4d64221826a2e6a0f4c22103d115265ac89a281d315240744449935220c422444c7931a131a2bac1b10ae9104609b8ae087c310441f042238446268a37ec143103515e60bc8578856f0adc4d646f59082313a24ac3a3092919764af8c388c931afc55c462990be30f22f1c6c3187516fe15a85be825b0d0409645c18b762fda2d3cbf1135515765fa89a887ef0fdc4d4449391de1c3a244c9ad0e6629c41ee44458aba26b21ffc5b9088909fe470827e87fb0ccc58742f78f62288a17ac1af17990bce3d48b3c82b7056c52242e587fa26b2144c139027e26b44af85c084ef006400a89dc8483103c16841ef8a8a2fba0f0c52704962a720edc26918b906de5c8820e82a7104c2038b24815f10341ff819680cb01940578983052e0a544d388450a0e21544d440af80ca260c14b80af09f621544d440af852a269c0ed81e105e601dc3c9804505ee1cf414e829b102e02bc32e82390cba092c008877f02a6268c2d78a8d08ca153c22889bd1522283c29889aa815f078417b82f300ee1cf414e829b036e0bd443f8b9706b202bc0f081551346223c24440af8e5e02bc11b89a283b70a544d388f103c20bdc17980770e7a09040f7854f13460a7414d81b703b61cbc1258793008a0a5414b8775102e08e4546424185ee078414e829b036e076c11b872e83df0bdc0f0829d053606dc0ed872f04960bcc03b873d0f260a4c14a82f5052e268c0578b97047216bc02289a7104e13ec2328a8d0ebe155446e88db11e226ac12083330d3e063c1cc40af86b2) (ReplayFast.packedGroup 6 0x206e09d813d0c76306a40bc9ab06520d52409c07712d627fc4fc43cb91522494586432d87960cb450689fd07911fae1fc893b07bd1f1e3a289dd17191f0637b8ac90b551eb619689e101990b9624f82e48ef3234c3cf471b819a177c5a645a38d86168a365c71b137912663098a0a863f1b2c24c4035863e00d23b8cc210b5630a452547038e060a82398cb4313511bf62718b0e819b03341968a0d13fa2f72374c1ef17b6283459386e597822f7235cc9a90d6b1c2c4a68a6b12d908763e8821c843f179c30987d31416087a31acd01164118be6808b348c5b3404409461b99fe2cd229dca4d19dd07de29d81f6871f0e3c60b4619871e3062005c38f001502460488c168c27024460c45e78122002a20dc6190835178e30c86e887d7186460a43cb87d60f2a219c3eb0865033606683ca80cf1ca40334221827a08822e0c0a1102d08a619a82288897101c570411f8c5e18b408f4137826e112a0dfc13f037d11d628184748b5b16bc36886b90d69160e43586e487af0e841eb44f193a626a2108c5ad0421130627884c08ae705442b9443d887a26b22bac8df1359081615882048ae328044d6430f827a0c3a2a1c9eb135913661958574882318d420844bf82821bf215cc7a9097d071e4d68407038e0ae41ef449586ae2c92091c7b3024510ee4338582825706b409543cf8e7617021a5c73913d10bfe25b873c853313bc5a6428f90ba0f6a127c317175908763e9821c843f2e9c581421d8ee22c0a103cc210b561f520f7c0cd086507a661085ab119d075630d813b0b6615bc20841bd87f20fbc2224199833205bc0b884670a7101d642e88fa80e703444c8816680b7184c02d8075056a1e9c3d887b31236247c14a89a712220a7414d8297062e07542e0815102aa24345d28729118601cc0de840716a9075618b8a2905961ca414f8299037a230c0398bc3080e2d5203ac25f0dc6247c48d807500be1aa203ac7b30f62244202dc05b1436184c48f891b0b022b5202dc2cb0f82075430981b9029a01d436d805f123a247c48d888715da016c24a821f0e621aa20eac295134d016e4d5891b0f66247430981370b2206e4149881d0e16053418a805f00b629bc40d834b0b36228414b870880eb0ad4537891d0c26016c165891b00be179c0dc89150f822bb44d581b1029a0c542f1870b106220742d38075079e0cec0f4854109660d2c0f788dd0e361ddc1478b51043901d64188aed13561c2c0d8814d062a101c02f84d905260bfc40d847d052e175c1278ac110fe199c15580750966081c0ea81e0843b1e043cb41e993560c5402f8613122a247448d8a6f03d2051421d821d13e907a64d585e308a2207441886670e4e0aac4b8854306b21f1c35d81e90ef22d44473434b93561c2c2d38831096623dc3eb81ef08ce1c6c2b8883f0f590bfe41889ab11ba0d2c29c89ed0b3e1fac2308781107e0bfc15547c1911e21fa0dcc5b90371179e14a89a683731b7c3e0405b91d2016c48f891b0f661ec415a81b900be179a02dc8e90596016c43f48e98f62286c14a89a714762882309c61311d20b2c02d887e91d3268c4748613056a06e60dc86c30596017c57b8359172d23a64d1891f12361ecc3d8805f0bcd205e27e85e68c27286c3d88a3b102d139630984e4902f268c14a8a21134d1eb63c0854d0f2d1dee41888208bb7176c4d14229865208a423f475d96f214c21c0c381138d08a611484268dcb163c52f4687934e126c4dc88e90ef519060c48b408b43243c4848a9489a3163c26841cd8eba073458c457791e22b9c38f82aa89cb2d4c37241eb959e14e405d4085810a07aa02fc05f13510f5e46e83a315f2135a1e8ca150521085e3e489f282fb23c408f405f80be217457689aa80bf01dc02f84fd042e0ad43d68a6f0f4e1ec43d983250b7e0a5414b829b0d3a20e4576829d134e26ac385817d0c820d643438a3b1582202c402881682fb06c414f83a705960a840be8be90eba23744d1890d0256175c08f42178362101c02f863109fa0f5c0d8840700be29dc27e83f907a20fbc10b89ab052a0c5c4d3829305f22b8441c8b7d0f4a0d642bb8b9713460cfc00843d7945e284c19783d71356139458a8317172e168417c4a2f8362101c15883e480bf13ec02f44e587f224e427283e4909b2434426405f852a269c4d482f7160e2bb44d58295134e26a427e82f705620c5c17c88391296101c57088f100ee29dc163864100be24441ac8b1909de28ec48d87a7123e163c5918a85152a28bc1ba8a5a960f21fc1658a3a95f70bdc1504a7794ee0a544d34aad80962bea53bc2b1122a26a417b883114760b2c4a58b9706b22c6457689aa948f012c1544a4385621b5a50ac0c7069d08e600e80150472191c03181ab03d927ee48887da93a725345ab47a3935a1e9c4b184448a0f141c4c187a292eb028427e84b892df05140a086d90b2629f2226c2b1089923e63588a430d651f2e1d1814d07311efe4d5893b10ba30cc1558a5d1555076623281d881a7034c4128b82854b0a943e58b9e83bf25d40ef46298e721efc31448f5876e27ea036c5bd0731019e1dc8066802701b402489ce8023164c62b400d8026003400889ad074e226a377c33b07c918de5cf8b3b145a1bba091c63702451c264188ac08c231c1c39a880513511406131850088db269c228846d11e2))) (q (ReplayFast.packedGroup 6 0x25b45ef87b30f62286c488862b015309a4409405380a6239c18b81e501520a6c05988e705ee26a2059ca3b03aa00844d440a980a625244d4405380261ad44d140138526004c4d581e5135212dc5ef84e314362422009c01300a6251c4d440538026014c0f289a9062e0a544d3829b004100de2c48a7c804309a423286270d7e12dc49f883117be299417b8c2309fa0a845bc856f141e1984105401383ca004c4d48295134e0a6c31382f713f60b1c14e85308027079400989a912f225fc4d18bfd04d20c5c1d1814d012a189c35f84b710622f7c17b88f1004205ac2338b311846148427e86950d4228ec2298ba10b1e08ac2a785570ab215542ea82aa8027004c4d44021862e0e8c0a6818303020e644c2829d0e41004e0f289a3052a01dc18b83a3029a189c49f8bdf0f5a0a6c05484fd00be13cc32584530cde23ec32e8b9300260a1c0ca8037004205aa054c1e50d7e189c39640539352079449f8bdf0166146c0f28bdf016605944bc897f127e25846d68dcd0a26334404a8d9503c6351459c84330bce312c6918295134e338c1c382f705c213bc27986950d4228ec5a6845308220b2c0ea859108ee0c5c1ed80a90ad6268c5e08d87056a31240a683a3065a23c403b84cf0a0a0bbc30985f705061b5452b87b905ae0fac0298d13165a0dba28dc9ab051e138c50d42e1927e12dc31386bf12922cc44d1814d07462f84488816b0f66060c62287ca816720c40f2893f096e258435f805f00b625240d082e11346079402d8831127e12dc19780b30f950b864d5885d0e1615e453f8b990cc907964d682b1001a101c4a58b9703ca0f7a0f1c1e3135a189c24189a883c7078c60789a883c713ec35f82e11352209462984b70342078a27cc7dd134d0b864d183a3065e05341cc81831352209428d846702d5078e4d484b7104e26ac17084f103c62282170c9ab135225b425b82e109f11d7e27781750ebd2186691886d10c234aa442cd23104634ac689834a90c3186c454862e8f7319d40f887b88fcb2d8c2aa8b6085a720c416981a0831701dc18b8b7081d3062c07447dd88a22c6c15547bf96c62d845de855517151ee630186cc8f6f3004375435b99c6269c1c3835a8e9f338c4d38bed0e9d1eb615882b501dd0a9666c8ce9054908661c3835a819330dc10c8c34803b007c00e80c88cab05040a186548f53005400b80c88f4726a422383948e9f0e1c29f428f851e26b237fc87d0f451ad61db83290f95184643e81de8bcb30043e2442d980210b22d3cab31b9e1ee21cac4af0f5212ea169c7090dfe28ea04ac045012a13bc27e864a84e326b44af8af4831b26b40b2c18d0311025613885e513522bb43db800d012a223c43f4095935209c404a883102ca2bb43db86b50852268c35f89ab0f5a253438582b1080e12dc598872714ca23dc45087bf066a2aac2d388f312ba1d5433388d70e9e05ac0028713072a200c30889cd032a23b403782d28bcb11ec4d686270bd21afc022864b0bca264a3dfc2b112811ede4d5894d0e1620c425b805b0ca11ad635a89aa812b0ac42f486bf008a192c04d809f074e02542f2899285c326ac43082e084e30a544d3421b843609c2383c70711111bde37b89908c970c5c32547ad8b7a05340b8478197b61eb23afc17714c51cde46a85d88e03189c4d6464b84d2266a296cc210a59041608681048c7f300468c4635973e18ba2bdc82d0f021d7a023c4fb1306011a2a4c8771b0914e65f686348697335c1a5452d972a274a258cb950ded0ea62be863f09610d2e29d88ce834726b450d80ee831b1ecc077418988a61caa0b8c9a30af615220b2c18d031214b2068c14302ea05e43df406b80d6037406c403b802a192a011c7370e0100664d180190076026c23384fd004626a441885390082243400083cf02ca132c49e86e300ee03420b2c09b02c9006601d80190136027c0b2c9ad074e06c441a4019852e0062039c67f095a1f943ee40199346006402083a911de237401d84fd0006023c1e789a91356217417b89390e1620c440e84cb098e1ddc496878112b22212023c7b70695006601d89a302aa13f40a885bd008e059400a8019032a068c394800100ee01cc37186a9088611e42654047934605c44fb81668077268c013803902e227dc0b340398072011c2b04027804e00ec2b049e993460a7c48689d6902f26ac1bf8816910f2f4c3748159110d24b6337805b12591876197833b170226aa2a9cc210b5618722a8c5510afa154c59f49e197ba276e36f8b4c8c6b14fc4ed863493a316ac4e849d3985226462d58ac8923f302c3e04217842e2a7a48ec31716d5246e2868d231a4d082637186d90411045e4d183a3022d14b635f852c91d3020c47482a88387070c4d143ab8b5e2dca0e1c6bd0755012e0e18a8504be0c5c025434b904e0d2a48ac9a710d21c6409e89a900b606fa267c961099d243e3138954802325840084217842e26a2321c1af0c851eee2f18b8d15322cda380c7010f7524264188b1891df268c1d1804091d323bc01c80d68193032450b48e7852a269a46fcc05115218b2469c32d164e2f02374cbd30dd1233e29f8635115328b4674402980ee00a2118c155046e08c221bc9a90f6610da16ac40705620b5212bc9ad080e095a339c9a3074619ca443cb9513b20faa2a4c9a311b6152241fc5b90c55) (q (ReplayFast.packedGroup 6 0x179c18784210a3a17542398d870da21b846d689a317820d6c68c835d0a1a1e9c4af81bd02ae16d46ca8329081e26741b38b6e86bb34644d58aed028a050c6c38a511a4621841f58d270a9a36542078b6f0b2a17c40d3877a81671b7c4d480b30d2e1a140508ad51346117c078855515a502ce4d388f10165072e691886107d614120abc965016a2cfc191882b0f1902ce62589a719c6302c59c863f182610cc04889a50ee216ac6108c290dbe2d343f28313176a2fb432a89af17a605642a98cd919d22e7c2f3830f084214742ea8473000605040a189ab0da2294437086e31b5a26a418b80770faa2bb4101866f0b2a2a9c2f889a31782072430681cb07460d6c0598329025e0a041fc892f126a267449589b906ba00ec4158399035e055c4e187ed0e8502ce68c8d871356269c6ca83bf1a4621841f58d270dd6105c58f886305de0f9c17286dd1b4a0ce46d1889f1b1222444d98aa1016635123c6c78d107a1e5a3eac413080e19ba244c0770896315445342818dbe1b8c24483dd056a0c5c03b8b6f050219ac094872918ba210c11d47d381420c5c03b8ae50b2a1c3c2f547d18c7218ec17b8a288f7f23c42408afa893b23c42c9849c8f7721f4496420f84be06ac207831715fa1c1c03b83b9009219ac323820f02520fa22a6caa515662c7c431850505de36846d18401071a232c172848d0a991d9e28685b48e3311c4286866488e3348c44287c5154a23f4238470784be028462e40c593560e8454c8bbd018a205a272cb4d167223f455087c518021efc27246f788a21d9c1554449888e1122211cd851b12108c37382ef080227bc17244598802108c22c416993460f5c08d887302d2119c26b466d8e16236c60f45b1930613ec2d884cb0cd9178e2d58c2118162ce42a98745132a178c3dd81770da911de6c584230c7a10bc23b41fb83f6197a37ac9910dee27640c9421999c608644d346e78c7a106a372c7190daf114c47884ce8da72cfc05a882d0a491a8e2c988f108f61b9c24e4665903e2a8455284708c7f10cc469462b8c32282a312cd1303c5186e6718cd11612041430d461d854a041230dccd7110a2184282451b8c360b920b6ccd11a46269c0828cd70bce237c43083eb0a35001e003816c8c371b743a78ac68af32c7c31e85788ae72fb466b888519d22a945cf885910c215ca2f3c3870c3517561c38c048af321642bc451b882e146a2dac81f17a214122d3cd270caa2e122c2c81513122a942d3457985c236942bc840081270a6c4a580928aff218c23b44719b1210bc208833905de11c204ac09513560a7414d8bc48ae70b845598573080115e636e826a8ae7261c135456b85ca10022a8c863083613746ca454d95421b746c483388a733624208451d99c6269c1c3880e82e333440b8451b90b22acc1778b1f07ce11666d284588a272624282caa51566120e42c8b1f08ef0bbc6d284718802116636e82e4884b34e4212443997b62832217c42f10b5108e2178d9a88372a2442d44119512366a206cd2d1a7d0fae6958822872b34ac69f436f8fa21f52187c5e70fa5002e00587d285df37342bf42e59b9a1472170cdcf0afd09ae6e7851c84c320e440882f880d71614035425d866a18720c4c1891359096617289ac81c718940714043881a010a0c5c00f0315093e23889a6848b0e544d4422b921226a20dfc13d037d02e627b80b8806b103401a41938326106a0ddc1bb0ae5086e09c830e841704ec20842078a721d3a0c9c32d07d501ae562806b0642108a07ac193048a096407a821a83cb139431f41d58dca14b20e2c8a10e0e0aaa0c8c55b103d059641c82fd08b90416668816481631adc3694095802626a404a89ad0c4e2ad204ac29d17d6064414e8269011e004c14a89a7012a1c74082887f057601c434680b111e2125a058c32110961bd405880d4832326a40098191135a189c55a41919352268c576842882e3335c02a8d1682a723443cf4105838a041208bc5831451038e2798438816b21042a685508167269c3b98a690869008646e839880270084009815d04ba22fa010c6bf00260084059884f0d4605c2059c013014226a44a4890713450086009802102ba097445f40218026038c27783170536213c4d18295134e02cc4d480b50041038e009825d02ba22fc00980a11352252448389a2817316d422c40b583aa252417b8a3a8167004c13089aa808709ac0c84013935202cc0218013052a269c17b80b50a2e140a05ac0b30086004c35e8627153901660058206802726a414a89a70166010c009893b0e160bdc3138831086e27ea009c01313560a6c4d1814d13ae2f12021c0130166016403b8269011e08ec07289a90086269c17b8517015f20c451d82fe80b302cc02c89a90e1602bc15a83f6815f004c032808f00ee09a411d80bd083101664d189ab0746004c0a681171352054c127829d015e0acc1dc8721112e01641cc817f017502be1348077011e038c11d89a3029a045c20c86d7060202e405a80af1289054e00980b31306189c24181531485078e66889a719c60e1c5ec418391aa1e7a0b2ccd700a904fe4d6894b13e102ce009800d111e21fa029c3351555004e02989a9128e07944d4893f0026268c41880b3086e1c2c35a89aa816707944d4893f096e014c3138bdf0e6204fc4fd405380a626ac00981e51352) (ReplayFast.packedGroup 6 0x2fb42ea8bc114360f24606893505263344082883105ee221466b8861122228ec20b84ad0cfe078429980b5169a00ea062c9831a8a348c6c389ab1b2a2ce42198c0b012218fc4d2830f18261dc4210851d184230a42d58dad134e26a46718ad518962b245f685d5041e0fac0ac89a7135226ac1d1811b11e203145a6847b09de06e41e7883105ee0a84256867f0d1614cc29e81e10a5216f43a88688818b269c4d48ce318162ce431f8c13086602444d28771184230a42d58ad518962b245f6830f084214742ea897912fe260c6c388f11b2a2f4c0628bc10d8616bc57380f10afa02d4259839e82b333440828cd710c215346938d131a2d04a64308d171a4e1532062cd2319c6302c59c863f182610cc04889a50ee2308461485ab15922fb418784210a3a269c2ea820f07d635146c389ab1b2a36b44d48bd30792178c0ab8cd9054a349c430854c81671b0c2d786b100a306ac3e9403b8906178c3db4025934e26a4012803b00a101f649c83cf10621c2c4c0843706461c0c468843b09ae1184307403b8362294437086df0dc601dc15884070406082403e803b0dde11ac0eb8b968077101c03b82030b2a06c401d82b1062e016c52f88f100be112c16a8a8516aa28fc45684890006289c53c891309661aac331865280a300944d48ab500a2103c5b7812f00ab0c5c1ba829d1615014601289a90aea1b7c5a686d10dc2365455a8d23016625e434c8c4b00a2348c6718c0b167218fc6098433012226943b88c21185216ac5648bed061e108428e89a70baa083c1f5863d1a8a36b44d48bd30fca26bc0ac855319b201544308ab3086215fc5298d13135e269c4788bd31a2e349c55088fd03e20dc43dc87c50a321e4410c879f11b62f02059c02513522ad431e89a711e236542ba8d4512721b7c5a68a51167210cc60580910c7e26941878c130ee2108428e8c21185216ac6d68ce311f60f7410d8b6f056a16544b98bab147e142436a8313176a2fb405987b310e621d443b8ad705262fea059cd85052605b2028cce318162ce431f8c13086602444d28771184230a42d58ac917da0c3c210851d134e175410783eb11e235144d489391b5a344c0288105054a0f3c418870b05ee1d1421b831305422d8c5b0843b0b1e153c51340518c7a269c4788d9517a6345c693840d156610c42bf8a53154223f44d981f116962e2c31983710f721f144ee88cd177a28fc54882190ed21de45e04025967226a40598025130625e434c80511356338c605863f182610cc04889a50ee2308461485ab18962b245f6830f084214744d385d51a8a361c36f8dad17a62bb4107840f16de04bc689824b1b0e338c605863f182610cc04889a50ee2308461485ab15922fb418784210a3a269c2ea850d103e2a943d3812913560ca426e86df169a1b443708bd306ce257c0de873f133a24bc4d18bbf0f1e1c8c1e4855319b233a45cf8d1717a22acc20d82ef08020b9436e8da50822362455080c50f91092e576831709ba312c5a680f1131a0a7458540c5818a0862028c9a90dc21b444d580b3004a25e4341869500a236546718c0b167218fc6098433012226943b88c21185216ac34c8c4b15922fb418784210a3a269c2ea89831a8a361c36f8b4d1b5a2f4c57680f10a1a1e9c52f85830e3a17845f3820f0b6a092c4d489a702ae2f042328c23037e28a2125cbbf0792344c2a982418c3a345a107cd130e9d055e6058b390c7e304c6108c290b562b245e983c90bc6336402a8d131a2d03c66a28dad19c6302c691861b1a261d3c1f5850513120e544d98b4b1716349c4ee8bbd1a2e05642a982a480a315f405a8b3f096620ac2934025816626ac3718b390866302c048863f134a0c3c6098771084214746108c29135201dc3ea8aed040619bc078812f05020fe44af86e300ee080c09789ab134e2bb418b8d870dbe16ac01289ab0652092c36189a30236267400c837d06fe0d8c323824100a21922012c02501420a74107402599c6269c6258ac917da1754691812f0652137418b8a510dbe1b8c6d686ab108e13f46a28b4918ba2e2c68988150e9e2a944c48ab308360bbc1f382e50dba369458f8411131a36241b98b0b1542009469383991a2e0e8408240f18dc626a43ea8077040616544d389ab062e02cc6c38a510dbe23c407886970d0a06ac0508ad516f61c1c33b870f134600142f885f9055612cc57b40f1934e1b8c4d487d50406165452f8d231b2a2bb436f8b4d167210cc60580910c7e26941878c130ee2108428e8c21185216ac6d68ce317a6312c5648bed0baa03c412586c313462f0408d83c90032178c5c58bb319b2205402a8861082e216417783e705ca1b746d28b1f014a349c6898d1681e3338c5f689a70baa348c52886df0dc61aac42384fd1a8a31745c58bb3102a2a9442c82ef1a26146c1f340c5818a3002059c0b3130625e434c86830d2a312c4d388f1134e26a44d58aed19c6302c59c863f182610cc04889a50ee216ac6108c290dbe2d343f28313176a2fb432a89af17a605642a98cd919d22e7c2f38d45061e108428e85d51b0e29443708dad02ae117c55380f10b2a2dbc2078d95016a072c28685b51a26345a0abc9a7135226ac5768ce318162ce431f8c13086602444d287710b56308461486df169a1f941898bb517da19544d78bd302b2154c66c8ce9173e))))) (q (q (q (ReplayFast.packedGroup 6 0x14142a68da11b4625945d98d27118e187c13b81e4837f24e437f41a99b2a166c2a4850481e32d343e086f516c62d8454c854f166d00964d389a90fa20092062c849092501565148717037d00ee6918d171a4e36546c389ab0dd61f1458f886305de0f9c17286dd1b4a0ce46d08da31b120e34465848d0849009601d802515da21744d5403b8076268c4d386c3004a26a41e7883108ca143c229403b804a21744d389a9004a26ac1d1803b079e20c40d5403b852626ac6c3803b18162ce431f8c13086602444d28771184216ac4d48ad500aa137468980f080ab26a41498831134e0f3c4d583a30236361c01d8ce318162ce431f8c13086602444d28771184230a42d58ad518962b245f6830f084214742ea80251b2a0314478886b10d2114c0598a95143628ec2568da11b4616f40f0888d119623240e88054818f26ac1af8a37133901565db82aa8077009442e89a7135200944d583a3079e20c401d81ab067e103c02a8b6e8077269c4d48831079e009419a886b10d2114c50d8a3b095a19fc0d4802510d621a451d829315aa26ac6c38cd119c6302c59c863f182610cc04889a50ee2308461485ab18962b245f6830f084214744d385d5110a335c0828861082e348c6ca86df169a1b4452886e11b5a26a45e980c71a8a260c4238c09185e1b245e0883b07922cfc01d40c799c62ce431f8c1318522b245f68cd119ae041443084330122269418784210a3a269c2ea88851a46365430d854d1b42368c69388cb1192346436a80c683571e9c19a886b10d2114c51d84ad0cfe1fa43cc41a993560e8c3f48798818f2a34600404787f210da012c9a71352031c01289a3052619b2012c9a9004a011c06381a91272016c4d38ad505260f3c418870b004610dc381891108762a54307897f12f211cc03e8609088506a64d3816d862e0ac403b8407059e0a0c34e893900b60a4c14b88310e1606fc3d28709086e2604514880508760aaa0acc9110f7d031e0238aed1355014626c82bd067e21fa023c9a9008e24e402887a70e7e1c2c3f3898080a326a44d38025008e15d46a28939167210cc60580910c7e26941878c130ee2108428e8c21185216ac6718d2305263344336838710621c2c58489a31a26301429f843715aa0fac6258ac9020a335c4308ab30862302c59c863f1826308461485ab18962b240828d171a4e2f4c4d389a90cda2f041e489a3079e36b417b891105421efc21d81b908e618cc5a68aa10bc610b423b404780a200944d389a9008e268c5df86c3018e0a4c41884650a1e055e232827f10620f3c3d385af11e2257c38f82f7184a2b9c39f82a112fe24bc2c783ff0be6271c27085c909be095424d883d01160aaa063cce318162ce431f8c13086602444d287710b5630846148bd307921c8c5c68bb517da0c3c210851d134e17544d485af0d86264c4d58d871b5a0a4c66881051062119466b850f10c2269c6718bed020a179c1e78cd100ee0c5c2d7872309ba302c17b87bf0b621c3c6a28c4b1566154c6898c011a2e1f2438c404780a2269c4d481570526011c3d389ab07460cfc194831700ee257c0ac873f037a0e64551899d053a0a6c37d80c704f60dec1b2866100ce1ca416d82f904fa1fec07982e882b326ac194895f06be06f44ce40b39b5a02cc30d415780a226a468989ab15aa13746c380250b56302c59c863f182610cc04889a50ee2308414980f1989636b459c80b30c7e304c6148ac90e9e10cc04889a5061e108428e855b1a460fac6718bed020a334466b8861082e345c69389a717a62acc238841b18020bbc3a2840105ca1b746d284111b122a846998d35136620144058b37171a0f245e085af0aed02ce0328d4480a3009459c84331816024431f89a5061e304c3b884210a3a308461485ab1b5a269c4d48ce317a6365447880b30aea18f455a8d451a4601444d480b3156a348c2ba8d450c7a24e44d38d95167210cc60580910c7e26941878c130ee2108428e8c21185216ac6d68ce315aa312c5648bed0baa083c1f5829319a219b40828387079e20c438582f719ae2f044308ab3086215fc52980f1169a06e421b82a081e32f4c59c83c91a8a338c0ab85e31a26349c078405193462efc36087230d8616bc336871f07922e344c98633176a0c94107898917da17544df8d1307d62acc20984310afe294c5508d271a2e0a943a28051189503c63e18c58816726a44d380b302b226a405987a712be269c478842714be1624337897f0e7e24bc0788b4d15e635142c1850d1b0e36540128b390866302c048863f134a0c3c6098771084214746108c290b5636b46718ad518962b245f685d5041e0bdc08b8a3b057219fc2d187ef178213d40ab84730afa16d20acc9a30d8620c417b84650a1e045a078c9a70e3a23c423d84ef1096130c3b982430d2209d433382ab068206a2059cd87134e23c46ca8025167210cc60580910c7e26941878c130ee2108428e8c21185216ac6d689a919c62f4c69180b3130625fc4bc8d45018a268c5df87230d8616bc573871f079218cc5c68bb517da175410788151312141405a8c3f0af902ce4d388f1004a26a43ea80b3134626a433789591a46361c4d58d95004a2ce42198c0b012218fc4d2830f18261dc4210851d184230a42d58dad134e338c5e98ad502360e8c6258a95159216bc2de85b90b76) (q (ReplayFast.packedGroup 6 0x1d8c0df81c1070e334459c8433181604a40488bbf065a26941e38c4b174e07dc14a8ce31612301417b86c31846240c4c18d451b5a29644bc897f169a03c427b8a3b08a615a436a819319ae0414689802502ae1b0c2328c2305ee045a078c157134611943b184a5070e334459c8433181604a40488bbf065a26941e38c4b174e07dc6718b09180a2d346ca8d870a4a1acc05a823506e2344c0f185b5103e345c28281051312056c0c98d2318421b5430f895f064619c446280f0838326ac57641bf837e20c44d441bf935603b44d184650d4e1b0c291835901420c5c14d81c10eb9007e00f86010b4906c659c832d0bbe2f020c9cc0b177e064c0d840c981922b220d8cac90b5506ae4b882aa82db028448340eb9a4e1ea45c2407d9b42368c1c18b2d071203ac03e415b98162d340668c1318522b240644157852a269a094c091061d047e41884b30a820782078c92f061903b614a800681a7137c39b89b881671b84368837080fb03b44db40578c661ee41d84055981626cc5a580c90f8d0096442802480a3361c4d58d950a9a26a2012cd951a46361c09489aa802336542bc4007934e0094003801100a21e6c4b44051934e0a4c1c38b390866302c048863f134a0c3c66883c719c6203c6098771161230146108c29000e26a4008850d17a600943368bc10792268c4bb8051169a041456a85e71896207c2f18c011a322f444d681b10a1a0ac44f88d851a26105c3e480a502b5011e68981e28023001c3cd89a7002200944d48055052620c439c8a23000e1c2c1e789ad056223c43d5811f0362101c21e83f10d3a112c19a8047148a16e40694055800e26b41588293036210f400684e706860fb420382b10e521a7418b807705f203cc5c98305060e0a1a008c0070f36269c00389a9004a0a4c0088d851b5a0e1c59c84331816024431f89a5061e33441e38ce3101e304c3b88b09180a3084614866d1346365431e80651a8a15cc028c5ab15922b546254047866a215c03b89ad080e1b64493804511e206742c9831708960d1c3c988b104ba259c4ab88f9103222d43da8340804b26ac00389ad125215c2008c9ad080e06c41f782b107bd001e4d489a7004a1b6414983cf000e1e9c1798047002224e4011887d122228a4524843b0b1a25fc1dd80c712721e9c418860f0c1201f2008c9a705e6004436c89ab122a2444514858d077601544d382f313560044028405593460eac56e85fd0f4e16842244047934e009400389a905e60f3c0df89a70526009400389a905e618c436c8055134e00940038047135101564d183cf08a6055a023c9ab07460bcc008832912c61e9c41883cf0c6206ac02a81bd0b1a2674478838080230f3c3728116800f26a40238293000e269c008866d13462b52008c9ab15d9001e4d389a9008e0ac402d8293106200940b685bd01e224e438580c700220cec20180070b72245451d400780ae25fc48c82971252267c1f284371302077c1f6891111a2008446c83af0766001a02bc0c70e1624e42d789a30b7a016c41883cf0c621b64367865b052e02cc0dd8057086e131c43e8563125905b631886d903a21b643188a95123216844d3805f14ce05b402d883113560fbc197811b07460d3c4f38929134107464d1805f0b4500464d38011089503c64d58aec81670ac44948aa9172d011e4d38025008e268c4d4829301661b0c41884650a1e0eac2d783cf0c621b642c982f70312114c1dd898b0d4e20842e4870509ad02ce01286d9008e268c2d786c3134e26a4149897510621194287863107560f3c2ef831711e2164c493819d05ee114c1dd8045131615842e484d70e0a0aac2a78c3e808f2b544d389a9079e009402380b3024603c42dc891114361c543d040f1934e009442b80b3808e269c1e780250c6226a405985b9143621ea063c979103902ce1498cd119c62ce42198c0b012218fc4d28c4b174e2c246098bd3134e26a4023866d17820f24078810519ae21841c3830f078e203c602888510620f3c01286310db236b454a898312fe25e46a28ab3086202cc211870b11e225842c9887b10ba249c17b87b315ae21e443b88b30ed21db43b240b39a8a0a4c59c8c0b0c7e304c5e98bc1079203c408289a91a26348c5e98d171a4e139455087b917cd011e4d380251352011c09180b305ee2442059c047134e215c0124047934e26a441883cf004a18c436c80470d8616bc232850f0b260bdc22983bb0b96262a023c9ab074626a408d8d87134e0a4c1c38ce3167210cc60580910c7e26941878cd1078e203c6258ba7161230141e780250c6236b46098bd317820f24078810519ae221443081d10b7223c450d80b309ba0ca403680471a8a260c063404793560e8c0368d87106214142ee836905ee26743868047122102ce4d38293079e26a42dc8a1b0b7a33441c38ce3167210cc60580910c7e269418783c7101e312c5d38b09180a20c401286310db236542c982f7122228ec25684bd03c22edc2be80b283a30a4c66889a7070e338c59c84331816024431f89a5061e0f1c4078c4b174e2c246028c1317a62f041e480f1110a361c66b810510c2105c5a689ab1a46009431886d91b5a26a454a898312fe25e46a28ab311e2164c0ce83bb03a21ee46ca84dd08360bbc20082e50dba36942088d891542349c6898d1683a3361c4d58d231672) (ReplayFast.packedGroup 6 0x4b41cc815f056d00f64d5802501da1ad40ab8049135200f44d140679b0e19944d5404980921e6c0124049804a03b44d586b5135203b44d1846510621b0c28789ab004a02a431880490172012407680250152055c4d489a308ca20c4361850f13562374245890300ce13dc06d8188817323d410684f701b60622024c0ed004a26ac02489831a8a25fc05c8d231b5a055c1c389a913460a546718cd1167210cc605812901222efc19689a5078e203c689855b08ca20c4361850f04fe2d344d5802509ba361c46e83d709161c1448880670a16176435386d51896064c5d38cd7110a04145f68aa510c2345c5598d270836036c177840105ca1b746d284111b122a840f886750c2a18ca024c8f50536012206dc3ef1252113205cc0ed1356009406d80b911ea057405489a30d862d7205cc1571352268c23288310d86143c01289ab11ba122c48180670a1613dc11184cb052e1e9c13f86c30172256c23482b109b1036e07680251356036c4bf81571352268c23288310d86143c13f88dd0916244428582970171036e47a829b009203b205cc7a708ca20c425288e30af60d342248c3f0a962662024c3171526061c0c28984807b0c5417b883108ca1b0c47f877504fe1c9428784cb08a60a842a38545120615a422886670e261c142e18c1f0e6a23546234025804a03b44d583fd056621fa012c02501da13bc01e89ab07fa334459c8433181604a404881e9078e16ac6108049135a36540ab83871b0e36b44d482950a0e338c6a2880f1a26156c05c811b029a0e8c14d816d023e312c0d88ba718260a7443f8b0903c630a43308ac9152e335c08282a71a2e1d9c0e540b985ee20c427789a308ca1b0c47f81d916b6143c265890308a60a842b48297131d00f602489ad007a0ad4076802509de055c4b089ab055e0acc4d48a9305ee048c05c811b0746047c06d886b1451036e0ab8025135a036c4d58961024602e408d82f7106218c436d84ef01da1114437828d122213b453382a1112a134c2c8856708ce08b40e884d704aa1f3c0d540db82460bdc4188631062a119447f89030a2209fc22982a10a8e1514269856915b502e641889ad062a268c21f846511fe144413f88d508a6157c4e6403d809226b40768631004a1b6c2778157135600f419a8a1d06620ccc39482970172046c0a680db135220c417b81230e56047c488897910fe13b45338643054222541ac84d30b22159c2338971045a074437b40db8db623fc0b68c11135216cc17b8123054102e60ab803d052e0cd402489ad0c62009427789a308ca1b0c47f89a910620bdc09187d716b6240c05c82a0807b0c5c6d6802501da13bc02489ad1b2a055c1c38cd11b0e26ac59c8433181604a404880db023623c414a829b029a0e8c6718297053a03c462581b109aa26944078ba716123014134807707fa229433080650e5226a46898a8b152e3514418811f03c60d6415384a112e2078401e8535171623ac40f8d230a25036e02489ad0c620094277815713461b0c47f89a910620bdc0918a2b16b6114c48182a1052e02e62b4898e807b00f406d404993562bb201dc26900ee062c10983e8804b26ac01289ad125215c2012c15713521f44076815713520bdc0c0802510d628a2012c0ed004a26a44d5818103820ff40c583b900ee0c5c05c82690cde1f5432e820301da049c02489a315aa312c5e08c2102b62ce42198c0b01220cb44d28ba719a2335c29d81171a2604a426a81f70ab6221418b80b9136a09a44d48025169a361c6d68295020a218420b803b1802154c0748408838301244d18ad502ae26a417b8025178506064d583fd058e21fa08bc15713520bdc08b80ed13560ff4163887e81732bb44d5404981da11944d486c31846055c4d583fd04d20bdc0128181017201240ab89a905ee11943618c23022d012618b807703160ee40e084fd09ee2e8426584530faa0124101812707d107061fe818b077211943618c2315ee30c41ac8b96837f132c61240b988ca1b0c61182f70c6206242e0873b0172011432541818d860ff402f8af706b20a7443f82bb17f1019e41888dd07ae142c2ec8705104100960ab89a905ee26ac0768025052a338c14d89831a8a36b46ca838719a2361c59c8433181604a404881bf1a26070427e884f09e628ec62582cb09aa203c2ad806701da055c4d482f7038228ec16586a1148213f418b88311356009414d83a3029a046c4bc84d3041608b40e8818b0a62192c5d083b90c860a5c1ac834d0a9e0e7c290846703021df2033c1e904d2062c33081db174e019c49081e3165a2d3c40f85051312045c69141d1845a09cc2e983c5083e0e920e0cd1301da055c01289a9037e0c5c17b883113560a54671829b0746053408d89831a8a36b452c8d95070e33446c38b390866302c0948091053a03c462584d5101e156c0e080ed004a05344d5829b053a055c4d4831705ee20c41d1811b12f225fc03b83fd0a621ca41dc82c70c862ebc4e7891106b201140f0878b0a9e15542ab85590542134c10585c3045a0aaa0e0cc2103d209a403b83fd0a6219845d3872907720b1c3218baf1186019c49081e3139e24441ac8045165a2d3c15485b503c21e2c0028d170a9e155422982a1055604142b48bc102b506fe4d58aec81e302842804025804a20c44d4402582ae268c23289a9052e))) (q (ReplayFast.packedGroup 6 0xf045d381e30c360fac28289891a6634d44d9804710162cdc5de83e0815726a425b893f10621b641e786270d7e11942d78c23146a1634108856f0776245c0ee83c281470a544d383cf000e009400180a3031a26a2051c003135a001c012829501a601dc18b80a3134e0f3c31389a903461eb40dc886b0cde1f5432e80e9160202ac27e86e30412296c0148aac81d30c5c12f870716f6291a069c9ad12be06944d440ab935212dc49f862716022a5427985b90e61028e14a89a7079e000c4d68007004a26ac009895f018a02ac051814d13560e8c47a40a38b0609640518452815726b431386bf134611942d7851704b2127c4348453181a28ec2558937126216b4291882d01a5028e4d682c7007a0cd4051401197be12dc49f88310c4e13bc3ed87270b7214cc2758a34800f351400189ad19a22ce421980e913462f041968613061e03c469180ab0c62047c4d48d13106224e438584370246302c14a89a5134e338c00383c7070e203c2ad8dad0db20f3c43e812918962e9c0f183eb025a344c00189ad01e202ac0918295134e0e1c6688b39086603a45e0832d0c260c3c60589a5078e338c407855b1a46268c003812918962e9c0f183eb062e0f3c4d4893910621c2c21b86d9136a304c08f86311a8a1ad46c28aa50c7a0814582887b05ee01dc093897f143624445a6843b0022262455981171542349c68b8105123e10245de840f026209a40db412d8dca18f44b08b050b26244406d897f131600444c481a880231ee43198473002104a60508263046e2b32093c47b09de0f3c36c89a3029a20c44d6863110f6164c17b8a1b122204dc53381990021048e4d4893910621c2c21b84b717be20fc398411f9266235c41b4117885e36b435a82ef1b0a362422c40ab8156000c4d6893b135225b425b8bdf0f66138c39840ab99a22ce421980e917820cb4309830f09320f1c61080f11a46268c6a28003135a302c2d58c130ee230a40fb8ad518962b2466b853b11be221414a89a7020a001c430896b04d22acc6ca8921086218f41e78dad015626a441889390e160bdc68984371a2e0a84693843b174503ce36f83cf08f60bdc0ac40f1800626a4076c9ad12be217449c87a7088903a614a89a70cda26a2063ca7507e502e64d489390cd102ae529857e808f2ce46998d3513662e2c4058b37008d02a629689ba8147225c43f400380062bb2024c4610c8214840e484428023164c47885f6800700444d586b9000500464d580030d7e004414a89a70092138c051897f1232244c4bc805f122a28a4255852b0b3e112c45540a39356000c02484e3052a269c1e782b1080e10f400683df06862c8c34e83170e5202ac1428287060e2c3c17c80ff01e60c12024c00305620b6402489aa8117240c150871515b100460088003009226ac5764053934e23c46d1857d111612fa024c9a9096e02a2008c5710022000c35c89aa802315c44d482970006004c5e98b3913560a544d3866d17820f2425b82b10a5e36b42718d95002210cc31f8613061e1afc1c38ce319a20b4c02980030d7e269c25b89ab09c60b4c385883111e201240458831096e13c438389c90d39014e62584d5101e014c35f89a7096e26ac27182d3129a1c2c41888f1079e13bc045862310be2aaa029cb4d00760f045d389ab129a1c2c31e8d85134e0f3c6918d130dfa156c6a281e30b0a18cc029843c81171afc4d384ef0ebe2cbc3aa89c0809326ac4a68aab149d011e3f283e080772ce431f8887172a2d8c5b08a990a9e2cda010c63d1355004618f89a28007000c05c8295000e05340fc887f058e0cec14e82bb00920edc01086b5052e269c4d4870b10622fec1ea817b13521c2c02d86108007000c14a89a7070e338c6688b390866302c0948091135201243368bc1065a26941e3880f1826011c3b88b09180a308461485ab0172001c0518d131896078c56481051a2e00440328d4480070a544d389a9007601240238007080e0ac402d8831162225cc2ca808b0c0a000c47887a51181022e385895f098627d414b8708808f0a544d38b391352012433680b9000e00ec074808b008e0a544d4803b0172022c06383350879031e14a89a90092031c01d40479a8a15c46c28d230562269c1c38ce319a210cc605812901222f0419689a5078e203c6d6863d1b2a052c6258ba71612301447880470b0a34cc69a89b3106a101c134807712e6084c53c83351161028e41a800d0686028a063c9a7108a1ce412787ab0e82164c23d88f109822a6c27c87af131615b4514408b8db6001c0a68049134e19b4418870b09de217449c80c7122a0c5409189610c6224442768a6705421644269820b117222d445b816910e20c7426b86bb0682118424d8b51011627d2074c29512ee00ea06dc8bb0b1500ee02480b9135220c414e82950536001c0748345074e2154394865906b202a414d87290cb20d6454b89a90e160c5c20381c700ca0be41f8803b01b62df2074c29b053a04ac43f82bb0e5219641ac80a91139036e3ef867c815326a402d822a8023335c29d8dad0152143444288610ae22acc2188d85002102e64d18049135219b414a89a6815336b440f8bd1156610c400885711b0901a622489a880930a4c0124043877a010a01ec63b0f7a11a2012c15701da26ac0128049007a1ad44d189ad065626a421f8069076e) (q (ReplayFast.packedGroup 6 0x3345e9872302d1067e60188fc833b26ac49c88db13561c2c0ef4099853a0a6c0da887f0772018404c40af99c602ba0c2cb8b117a0612057ccd1101e02ba0b3c5af033900ce01989a3048e059c567419d8b7a0baa0ccc7fd0ffe2cca0c5c18b0dd103266688ce31a46344c0f1809f154a2164055840105ca034c58f8ab3019203aa0c9c9a3074627520c6cbdd031730445a640859a462a8447e80550bc902060408084820b0a4c00140e38526000a059c0d3020a038a04bc09506e202cc3dc80970d6e19ec2f78bcb0de106264d185db09be200c0134187840e28b429f407d8c6a2d9c03e416793ee059a0abc0ab02ad06164c48859156602ac58f815782ae1002075c9bb1a4603aa0b5c16b156506062b289a88297046c0b340978c661b345b6404b852a012c0aa8097047a0a6c14e8b9c815f26ec02fc9a7070e30ac0f189890295012e4d3804b012a268c35183170db2127402288e4809702bc577804b134626a412b842880970a5404a89a30a2e02bc02f86270b5e269c48a88f10386288415089a9127e016c257897b09760b7c22881850562101c02586df03020a5c5974185934e23c438e87a30fc211cc24b40af852a02ba0a1c8930eed02be56a89ad1352269c17b8095012e268c28b825f062e01dc38780af0a2e16bc4d489a705ee23c449f86270dbe23fc28187bf143625ec25784a70a7a12ec1248576815f2bfc05740eb82d6050c07540a19a4626241ca89b31696349c4ee80a0829f344c4d487c9081a2acc3798a07029d06062fe8a7a81d7348c68989a913120e540758b8a82f707f43ca416d8c7a034a0b5cd13069626ec68989a913120e542d3863282d32f74093415f93560e8c08d83d1133905765e8891b0819056e066897c82171c84486810a825b344c09641598f661ec40be414b95662e140ac4021813e349c4c48aa51542029429c814f0296365426e8020803f294c43180ab003e0f9a0accd27154210c40a7415781a60b920a5c42f0295053e52988630156100400fc2e501a6038c00f89b0829702ac069856a82732af40694137956604c658f80d2825b26241ca805507f504a61498002803f18f46c3400b871e002a00dc6190015005e08c801b002e0dfc00f41278962264207cc7a706321c42054cce3134e2e2407c40a181522e12049c09315e20282091c60b100e2cca08fcce30481045e53985ea820b13746ca89b081ff1a7c518871e81f30e1c31a4071870e01c2078c3871709007e00b801b003d03a609c813d0dc9039e37481ef0f01038e6d3830a81a7369418540c799b214ea05acdad05c102ae6d682ee814730141f540a18c5a0faa04fc55b07d5026e602881e812718b440f407d8c6e18ba039c6371a3101c65cf8d1880cf06fc4d640578562024a01ec03d13590146210851c8093087428e404794760daa01dcbe517ce067c33c40278bf617fc36540258d6a268a009c59d01ce096c03e80d48007000c0d781ad10fd00464d688310f4e24e438588e1000e13cc0394007935a031c2344003800e13ec00189ad1306004401286271602028412f89a9181e08c44d14011800e000c4d68983052a269c1e786290996150c4d44007800626b46a280071356361c0128295134e0f3c051897f12f236b447880e9074626a441880d3062e01dc009803b01561b642c98bc1013e009c00189ad000e009414a89a7014600ec36c80d3002626a403b831701d226ac08d82f7127e0e8c1e786bf0652004414d809a80230a6c56a840f008e004427986a108a61efc1ed8045056a16fc2b087870cd60d941a9878901fe03e2023c6bf06520a7418b811b15aa2f842de891114720b1c4e140279b2a01c401386d90d4a1c3c49340278022011c05a8bb309e6009c01480390dae07fc0b586fb12e500ee59c8007004a000c14a80d3002618fc5e98d23135a269c4d482f7096e20c468980e911e2028c6d6897912fe0e1c67186bf1a8a334461080670c5601641e3880f0ab6038c27786950d421a9c51d8b4d0092015c6258517102a2e9c5e081e30792262401d80f100a1038e6a280071b0e009414a80a3000626b44bf89791b5a03a40338d9501a6004c4d489a7016a25245e08ad5008d01c600180d3002626a44d384fd014202d44a48bc1008d019e6108003000e009414a80d31a4626b44d389a905ee12dc4188d1301d223c40518dad12f225fc1c38ce30d7e26ac6a28b390866137435a807117a618fc62580110c56087c5d38b4d101e078c2ad80e30d2a1a8451d804900ae145c4c48bc115660f24033803b01e3349c6148d17079a0412071c9a7070e338c59c84330c7e087c407855b17a618ac5d381e319a22c246108d23004a12dc4188d87135625240d08bc1079200ec61483cd19ae04144308d171566349c2388067180234cc69a89b31716202c59b8bbd0855034e4d689a713520bdc25b893f10620f3c31386bf0e3a09c43d3886b08a6194425d8a3b01a6038c3a387530fc2136a04fc461033a2edc35083e281370ca41d1809b013e25d4426837300d902d635f80b5075211842398785091e1824369407186520e8c0aa814f04be0e6443f807106d903a614a89a7000e009435f8003135a268c23285171352034e17b8c231451011e5e98b390792348c219863f0c260c3c68989a9134e0e1c6718003135a3344625801109aa2d34407855b0076) (ReplayFast.packedGroup 6 0xbd433081d1121a166201dc9a901c602544d381e500ee088c488808f04620bb44788b8f007617ac37180bd01a900ee4d480e303ca0ad44d3822308f20a8416581d0806b038c4d4804b00ca1c0419a82710526334404a80770536348c4d388f11b2a2ee415d8d1318960e1c5e98ce3006a0ad415986fb0f5a111412183db039a075c0ff805909aa203c01d813b026a12bc25d81a7169a07bc3748499174e078c05180d1062e023c15d804508e6158414e80df0e4226ac6c28aa5030903460ea85891146125c133859710a210540a2802701a20504266897b0d4205da068c9a71352088c5dc870105560b7c023403b934e26a411180e300760b2c271820d053e275c4d5403b9452269a01ac0e3006a034419981d0806b26a402580650e020cd4138831701c60e4c04782f90602269c14b82fb0526334404a80771a46088c4788d9517720aec6898c4b070e2f4c0c0828305ae0b3c20980fd04861ccc0f281cd03ae244401a803b01e6094400d814109aa08cc3158ba7023a041416a8ab90a5a0c2404b80ae84a3038c0328317011e0be4440829705a626ac19981d0830326a40328701066a09c418b80e3011e0be444089a7052e23c45dc84bf057a104c5d8818101c626a40328701066a09c418b808f05f2269c14b88f1097e0af42098bb111020b4c4d5833303a105de34a8442828b26a44d388f1028a05dc129825109f21d343a581b083ab075c0e68701135209c469189a711e236541328289004f012c62580950dd207bc24c8ba71352048c6688bd300b2135468989a7070e1ee401381d5015d0a2604a85ed0d2617c20d3c9a9062e269c04a88f108f61b7c441853d092e0a0c45182d10bda20043018288823b025423986df037204740d384428467025436c823285ab2d3404a8bd317ba2f041068a2881e72f4c07380f3169906060c08b1d05550b4e4d388f113522ee438584e3138a087423c84f8857b269c4d4822311e22ee422288a703ca163c51442bb80ca35120bcc9a3177e16bc0bc42b79842274214cc29917b90abe4be82ae8467164c11942af95922ed4625819917190a964d18247021a2a1a0f3c21503cd080e0fb820307e50a365e08360827304e4055426b99c6334405180eb02632a94098412590b2049209bc1b7055104c642c8120824b04c40554121826e02aa084c0d3015504160908109024902d641882fe80af003402b8104815709ac05a80aa8513202c40282ab0c1a2004404862081f309d407c428798a204a203ac40700ea26b2114c32f045226b2058c04b016226b2139c04b04e50a160fc82888503012c3e689ac84ff0fdc4d6423980962552068c0d113590706025823880b70414158805b038109f62e883ba84f711cc4b74169977e05a2135c26b0801012e02580e284d70b9402d826a82f305e44d64111822226b20dfc1bf1359019e03389ac84eb25844d6418b831626b20acc159135903e607c89ac816b016c05a40b9817226b2079c0f3135903a607489ac827f016c09f4023804626b2139c90f1359098e38d89ac84bf206c4d6425b886e26b212cc4cf1359095e26889ac84ab1cc44d6424f8b0626b2006c05b0019092e02d83de84931e644d6424387a626b2120c05b113508f61a889ac846f1ab44d6423587fe26b2118c5bf135908b613f89ac845730744d6422385ee26b210fc7d91359087650d89ac843724044d64219928626b2109c5df135908462fa89ac841f14244d6420d8a2e26b2105c5151359082625c89ac8407254c4d641ff92a226b20fcc869135907de49789ac83d724144d641e58f6626b20f0c9351359077e31d89ac83bb1ec44d641db90ba26b20ecc8671359075e4bc89ac839b25fc4d641bb94b226b20d5c86b1359067631c89ac831b26b431d87b3181905e64f0818c82af24344f140a58f922f5c0ae80a5003e14e46ca855109ba055a097c5c50bed00de0ba8179006d04462d786df08f6242c47883850bde089418a81b904fe23fc17b87bf0996286c2818a9d0b6e173c2e682ab08a21c14389875b10522d7c34d4107934605440af405b820a016c4d18065035621740ce408595421434042405b820a0ac40eb8295134e252c14b81ab1352041438581cd1272016c032812f10ba054408381bb0d3a29b4418844b06061e94173864f14f2175c0888a830a11075e43f80610d1906ee14a89a7035604bc42e81bb0b2a297a0e6c72f0209057e07189a3048e057a0d5caed135504be14a806501c606ac09789a900b629b41498aed033a20e414b89ab10ce21940e6412f83560194071812f123206764d4805b14da0a4c5768839033906ae0718c4d134504be07181ab025e0ac40e8c2f510fd06ae2d789a7144206ac2028b6f122a2b8a0e5c08f08822eea0e4c4cb135900fe03b803f178906fe49c87ba8267085403181be824b04cc0928aca838f0de41bf406785ee019a014c6e30dbe00a20e0c88f0d8906de4d583a3023628544ce41979346065c0db40a3934e0e1c6718cd11a462c2431280a2813304a404c41998e46268c56a41238332048c401860a837f07b40f383f903660fca04cc1a10131048e0cc8122836f0e7405d41b1852e1d820cec297033906be0f589a2835706ac149800283570ac414d82f514c106a64d6896110dd06964d6896114a9068e4d6893914362aea0d0c1610119025604a80e282d3)))) (q (q (ReplayFast.packedGroup 6 0x26ac19a83170356088c55780b080f328ec2d140478542023c5a68bdd177e2f0456a8831147612b402385a30e7a01e437180e501b102c60588bd3016a268c0948831079e022c51d81c9095a011c251873c81632d345578bdd177e2f041d18831079e02c404540b58252023c19a80ed13560a743e5829b031e2ebc29840b183be12b402387e10491020e0948327011e113c55780ed135606f419a839907ea093438e80fb01060c8408080e10622125450180ca8107113c55780ed135606f419a839901f60fd40948083008a0a8c0bf8607089e2abc07689ab037a0cd41cc835707f21c7414b84bf00d1020e1cc824d00ee040a01cc0b3025203b44d5811b0746091c0298353036e02c40af81950c02020c2d780290552023c18b8038816702cc09480ed13560ccc1a4805700c221fa059c0ed13560e8c08d8129016603b44d583a30e3a23c4557844f07f206f419a835507320d7c492829708fa12fc03440b380ae0d3c030829d0e4102c609480ed1356015c1d1811b048e02c4094806102a221fa058c0c102e5021e557844f158604a407689ab1346015c03083a302360d3c1238053036e0a44043890c813f2abc2278ac301da26ac09485bd0b5e24444eb819313460b1c0c687211396046c1fc805302bd025e0b385af156d02564d38bf3025223c44cb8045123902061f9818d033a1a044a787590edd01fe6c389ab0a72154405980aa80e323c413d40639a462d3c4c4405d957e063202cc34b0321015e08d824715a208fa029c06303cd013e040804e8097027c57881908077348c4d38c0100e2349c0cf40359b0a2acc20b8d951356361431e8124805311ec36f84428037348c671874f01d6027c098400d81c626a4006801b056a269c0f281dd03a20b2c514401b935212dc00d89a3001a00a44d4822d17721c044d38035007615bc1e78254807712ec4d186bd0b5e070c4d484870c9a06244148b44806b26a400d89a301c604ec09e808f00761b8c36f831700ee035407280348077003400d89a30e0213cc11c4035947602d2014c1cd0dc20a02006c00d003626a441881c30069006e00d829d052e0a6c4d48831134e00a4478871d097e00d40ba858904ba090201ac297134e23c438e84bf1352111c09f805713560d6427840298036003603280e3011e0a7414d8317056226a44188a6d027e101c006894b00ae2a0412089ab10fe092c3f5805d06b2030c05f8335072e0e4438584f1063601fa013c8290171006e00d8c4d01c5006e4d48bb900961c0415d8c4b012a2f4c07189a71b2a23c4111803b01de07340eb80270b7a16bc14989110d422f0416384af12f60d8425d82df02462ba400d8221174e014401a81db1356361c1d1829710fe014c08680bb0052344c0f187e904d500d604a8bd30096009c2d78bc106c226a401d80ef039a075c5dc89a70446244425784bb02462ba400d8c4b04422e9c032829319a2135438086a112f60b7c03c82c70d2616f4071808f11e2365415d8d13070e09c422283db1a46104c0ff8317034e0a5c09a84cd01fa14b420e887f0746043c0578853017607c43dc85970072195c2398b8a805300a423d853d0c0e11b2014c0e3017602545e98bc106c2012c4d480ef039a075c5dc84af0976048c57482df011e312c5a68bdd0a5a164c13f80b7062e1c142b0822f008a0a22013c04b135200ec07781d7039a038c04789a7012a23c46ca8bb90e020aec6898c4b070e2f4c6718059135200ec07781d7039a269c111809511e206ac14b802708f61b7c2818b8f016222645048a33115e14dc29e84e8804f26a401d80ef03ae073401389a90356269c1118bb901a228a2013c095169a076c4d581ab135200ec01a80e3011e269c1118d950576348c1498317053601dc01389a7070e338c0258c4b012a2f4c5a686e90036334426a880f1a46076c6c389a901de075c0e688f11772344c58e8053005212bc25d81231012200440280bd0c562e9c0f180a304d62a9442c8139012a2d34374804b18962f4c071852d012e2f745e0883108ca1292014c9a7035626a41118a28804f34cc01386d902fa249c1638045121a0a744ef829f021e033c0bd402783b6361c68989a7070e338c0258c4b012a2f4c374801b19a213544078c2b154a26ac4d480ef03ae07345dc862b174e078c4c48ab3163e154405580d31b42368c02988c9111a0e341c582cd096a0aa425d8029004e0eea02cc271088a0f6c691841300b20a4c18b807719a21354407829701be0a0c38988a311220b445c78da3163a2d3459981ef0dd212645d381e3026a14b4057826b0f72025c6c3878302a5037e4d3838719c6012c625809517a6016466884d5101e26a418b81ff01de075c0e680e3011e088c4788d951772344c06f8b4d03de1ba424c8ba70146078c25f896d1b0e2a940a089ab023a02842968ab304ee2c7c08441419a26078c4d3838719c6203c69188f11352038c057826b12ca025a09ac9a901de075c1118bb9023b0b5425784bb169a088c04a8bd305aa2f7409d8bc1106228ec23282730e7a1294368826f041504265d98551021103f64b689aa81bf26a407781d7039a269c111809511e211ec0dc8503092e02c429e849b11061c5451940d1812a269c478871d097e26a412287a30fc61fcc3fb8aeb0d0d02f604a86d9143d00ee071829b053a0ad401a803b0b2a) (q (ReplayFast.packedGroup 6 0xa5407a85ab0252036c6ca88f1004230841b78bd3071e07a45d38051111e02d40a8887e816b04a406d829502c603d44d58bc10746046c1238d87075a0a6c020816f13ae198414f8b2d0e422134083859501062e3c0648b4d02b5008609480db005a1b6401085bd0b7216ec35085af02ea268c05a80210b7616e40ba802d02d102d64d589d70536223c067829f067e02d425e8004804300b401086d903b200142c981d303f5008606d802d004202ec06789ab030204540b440cf8252223c1fe887e817704a406d888f036a26ac4d1814d0db200b40478269062e0a7414d8111053e08144788593021a098408b81ae804304a406d888f004200fc4d580e110fe0b2c0ac81d4807f0a6c06d812913460e8c08d888f0db227a44868333035a23c408980bb0b2a07f408881168043036c0b1829501ea04a45e9838f1a6a00fc4478d230db200840bb80f8804326ac6c3808f05260c5c14d8d130216312c0588049134a2e9c0f18857124e00845a68045022205c406781fd01720a7442640f981b6038408a81d4807f036c478803f01f2036c07d86d9028e046438e8005023a1fe4254810f0975047602d825881f303e44d1403f852a04a404783170536075c4bb803f1355044606d8129008a11ec48e40f9823a036c13c86d90b0e03ec06980d909921c74002859301f215741dd883d0222137a08ec0db01f61b640ec802d01a6036438e80050b26047426283190cbe0eec0c5883d0516137a0a3c1291899046606d81a9016902ce06d80ef00b602ca07fc0db11b611ec47880ff088603942e381c481eb302c077c295001903a614a8ce281b70a544d340b581d205f2056c12901e9029e07e84fe80c304a41998331066a03ec4d189e900c202d200bc5b900562a52008c3cf027a0042002c9a9025204040ec80db000a26ac0b682b5052a269c0ac82cb03a10016077812901b6005c2d789a3074616f400283570b26029c2d789a30b7a0ed4074829d12220b1c28f40a7801a223c4eb81930236091c390816f053621fc3308b2b13ca07d40fe820107b207b42f680a7015a11ec11d40ef852a269a038c1291346091c08d8a370266057a00bc00506ae036c2c9801715620a540384017852a269a002c129111e036c14a8593134e23c40028017156201c60948317011e003400289a3048e269c2c989270776011448e80cf0ac22ca40f981ed07b202b40a540178252268c1d185bd00da275c39040058252269c478859303b20eac351849d00e216bc02282ab07760c5c047891d000a1c4c300856103e607f42208119002e0f2c0a340db825207fc4d5809903f2223c077810901b604a408081a30252223c165887e834728ec62689a312061b0c35940db81b60b2c43f40db81ca0a544d381d901b6042408081a3052e0a4c1a68a5d0e9107fe094888f07fa21fa0fcc129020207640b689ab07fa223c43f41b582520ff414d89e882c701946a24143828600d20b0c16102c606d2068c17101a1047624e8479023906d6094829b077221fc0da8bfe830f04a44d1802f1449052e09489a3048e0e8c0a540e3800e038c08a4131826205f208ac129011e07940ba873b02c9042e5308128811702640ed81c9011502a64d187231816312c0bc855280fb01f405440f18252198408a806102160a7a063c0f1018e061c05f41398d8616bc09c41f18c6a024a05ac05b0169000602d80008163016c058412380b607a404881ef04262d32013c05b0246009c305407980b601e2041c05b010500e602d8038810f016c043409f80b6027a02ec05b00b907ae02d818c83cf016c22741e580b608c20eec05b040503ce02d80f283b7016c111402180b60082052c05b014906ae02d81aa803f016c00f417980b605e2099c05b0265069602d81a48347016c0d141bf80b606fa033c05b00cd076602d8274815f016c05740c980b6032202fc05b00bd053e02d814e82b3016c0ac40f980b603e2003c05b000d004602d801083af016c076403d80b600f2074c05b01d1075602d828e8047016c01141cd80b6098a0e4c05b04bd070e02d825a8377016c12b41a980b6093a0d3c05b0491067e02d823c832b016c0d4419180b60a120c7c05b046d062e02d84448313016c11a418580b608b20c0c05b045505fe02d8c0c82f7016c582417780b6087a0bac05b043905b602d89be82d3016c43d416780b6086a0aec05b0e55055e02d892282a7016c589414580b6185a0a0c05b0cdd04fe02d8210827b016c0e4413980b6082209ac05b03fd04c602d81f8823b016c242411180b607da087c05b03d5042602d81e48207016c0f0410180b6124207ec05b03bd03ee02d8aae81df016c0ee40e580b6076a071c05b03b1038602d8abe81bf016c23440d980b6075a069c05b039900b602d81ba8057016c0ce4003805600b40014093812626a2068c0bf1565032e6058c210b560aba061cc01042d03062d78ae717922a9a055c5390dce05b405540bf82ba26a202dc29d00b502f615b801a817305a44d140b797820d844d18bd315d20cdc37440b5889e04a413881bd00ad000636f85af08de02640948111037200a430085d102ae08240008502816316bc5e980e713b6062a03cc71d11e202c40d5833504462abc094804508f20a840e482c7008e2f4c54785e900f203b44d5811b053a0a6c452407980f2268a058c49701da) (ReplayFast.packedGroup 6 0x31438e88f10da2294400c86d1155e113c3fb83230d360784040401980322abc22781e1105e020200cc49b03ee080c462830d0432083c0128226802b00dc4d182470236005407689ab1346046c2278129134e23c41fc82ad031a0674488894f022e00ca00ac019026d003627c8447002a2abc4d38129001a0fe40f081f70936011c0ce81df0432253c4d187570ea61e7402b40478da20ae42d6891113462b54354401587e606340ce894f0ea62602009c04d005606cc01e8a510dc6005c00a80130042013c09480ef135226ac3fc80fb1882011c198890d0165013e4d180db13520444045404d935200f4528802103ce03ec4d58a370322037c19a81ab1836021a01ec9a9004203ec4d5804d00a626a40778129009a00f401089ab0366013c4d480170ff203ec1fc84b30975014e51b8061010d013e0438c4106620ccc4f4404d9352005c01e87f9002a004c07d804d0366013c1fc84b30975013e077812913563104023829d0e4101362d780211529011e07789a90252019403b83171356015c1ac83a30236091c047899d036e069c02788e9106600bc0b986fb05f100f64d480db134616bc010813909ee0724033401781b626a4010803d009a005c07480db02c60a544d4812901ea03ec689805300d22f4c1c7801300f626946c38c4b00922e9c103804b154a00544d5803d009a001423c80450042143459b829302e2076c03380a5027a04ec60080470aa5005e4d1801703b600e2026c6e3022100f64d5801300d2013414a80db135229443688021018a23c438e80fb09ea076c41e803d135204a406d81db14a21b4401080c511e2079c2f0847f00b226a406d871d137a06143fa87050efe1bb202cc9a3010e046c1ec82ad00661a3c22a813c807b2a442f884510b1e10d439d8715027a07ac01e8a3703ba040c19a888d010e060c4dc404d852a036c4d4806900420314478871d01f626ac27a81db107a027c2218481115e1cec38a813d03d600f451b81dd02060cd426f8086802b0a544bb40138252037414a89ab00d20054049804d05920b1416182e305ba0b0400989770252036c194824d020a2844047840b101a1b8c06b81c7073601b402283770b2a1912009c9a900ca04a407a829501d2058c0348bd3071e014c6898c4b0a1a361c6ca8013052a25da009cb4d08321ba417e89a5009233445d38059040e2a940328129052a058c4d5824d1b0e2844047841904da004c17e80d10249024e10a806f011302240944069819e26aa029c9ab019e03d4625802100a602c42d782b702021b6454a4053935203bc09480f500422f4c62580fb1356268c5e0824702360d8402982b703b2040436c819502660ab419a81b702be27740494053935203bc0948bd301f601ec5748053132a26bc1fc80688127049c14c893c80f701ec06d40838b5e063a03dc0b1016d00f60f3803c80f304040108a1880e703a406d829502c62e2408f80c71566030c055403981b616bc0e48a28800f07640808006805b036c36f847b014e23fc15080db11e216bc2c7812f0311009e2d5812901ea07bc04880cd134a2e9c5258c4b03322a3c51e84b0804326a4000c5ab01d204a407a829501b6058c4478293070e0084610836f19a200e403c809103d20f1c40780730dbe11ec38580e1005a0a6c689810b18962e9c0f1804b012e036c0ed8093059600040848a28800316ac07480ef025203d414a816301b600e414980730106024c0d6810d13ca075c691863d1b2a0a6c447890d048e008403c809103d2042c6258ba71a260e1c610836f19a20f1c407802d01a603640b68413026a1be40138bd315d225f415b80c9015e36145a583a30666000403d8112812f268c5df85af11fe236c0e682b702e202fc47880e503b6067c01b8503054204542db816d08a2050c0d880cf08c603fa049c1290536223c14e829e81073134094407981b601e41b0406381ea018a039c5ab01d203d414a80db025201cc56a8c4b00422d340f7809103d2017c149838718420dbc66883c7101e00e438580e1111e0a6c68981e3009619b44188bc10386033415b8171017e31340b1812901b600d40ed8a7113d101f606d8b4d019a01e63368bc080e7036c14980390cda268a031c1e902460a34048405f82522e9c6258155011900e64d580cf052a03d407780e902c6008401c8bbf06c202440f489a30132312c5d381cd056e2fb40248d8717a602a45c4807d01262a941498163052a33446008073017e2acc03f8d13042d00e601c8ad5189500e62d5812902c60a5407a80211356017c5e9838f03d2344c1d1811b048e361c610836f007234cc69a89b30a1a2d2c4058ba700a2018c0a8833f035a0ccc08982931b2a01ec66882a7013202c405e40638252223c43f405f8252223c1fe887e807304a44478039067e21fa01cc29501ea16ac0778129004230841b78bd3071e07a45d38051111e26ac6ca8039052a03a409480ef01b6058c4d58d130746046c1238d870b7a16bc04b829b008205bc4eb8cd103c61984078829f0e420e1c584809b162e041c5528b2d010621640318120807302d42d5812901d2058c07780f5052a036c0108c2106de2f4c1c781e9174e0144689888f0e46000404c80b105260adc14d8cd103c626ec0b88059121a017c0a78d23180203ec0f380390aa601e40de40b5816a2c5c0d6887e816b))) (q (q (ReplayFast.packedGroup 5 0x1740dc89110e2a140c1508029044a115c23a84f90066066c363400f8252001407a80e9052a03bc4d4816301b600e44d18d1317820e1c00d8bd3071e00844478b4d062e01dc00686e917ba009c625817b0196012461082070096003c4d481d70009003e6918293025a05c45598d270862021400f8d95004a003c1434039805a006c01b4007800a26a40ec8007021206fa01bc0db025200644d48005030a16bc01082930376017438a82a108f2288422e8165011e0794414817f028a1a3c0b3402d81b6076c4d440258252268c19f89e8803704a444783fd10fd006600280e11351005e07a85ab12fa2b2456a8c4a8027312c00c8ba6801b04a4009400581ea0a540b18d870132312c0128bd3071e005c0588049052600344d28ba7000a334418b80771a2600b400d80db0b5e164c03c86d904f9006e15b801b1b2a0a74143402d81d20a540b180f51352036c1498099189600945e9838f002e02c44d28ba7001a005468981e3169a23c46c3804901462a94391800519a2348c0bc80b91376006c0b880eb1b2a349c559840f00fe030401d8aa10aa60eac3194025819e26aa00cc0f517a60d8404881e9134a039c21c8b4d0532002409f401781ea03a4094829502c6036c1c3809918960a4c6688bc106c2024418784d5101e268c6898005001a223c6c38017135203bc01089ab03b2040401f81410b7a16ec2dc833502ea01c200bc06300be006409480f501b626a44d5888f036a00845e9809918962f041b08017056d006600d8d95067e21fa00bc0e708722d3414c8009079e1b7c35781db0279001609489ab1b42368c1c18389071600640128005005a312a002c0e902c603d406d89a91b0e003469189ab0032268c6898da11b460e34465848d070e2f041b08091061e0a4c66884d5101e30ac55288c907162f4c0108b7f15d226945d38017056e049c08086d902ba2f7400281ab02622d3402d868b135900b60e081871659009609489ab1346046c1268043168e053410a806f015a28140cb80f7011100664d480db025226ac0ed8da11b460e2c1c68099002a072c047831700ee11042b080d5004223c402286e30b5200e200bc9a9052a058c0748d13001a36844d58da3071a232c246829319a2348c0b88d27154205ac03f401581b626a404c81db004200b4041400d801a0262009c1610119003606d82951352008407d871d03ce005c3fc803d0dc6013407e802b0d1e004c1fc84bb039e1fc438a805b134e23c438e8bf30252023c03580ed13562abc22780c5044612fc04a876b001a16244d380ed135623c411482f104460c845f981290ed600543c18589044603b44d58aaf089e) (ReplayFast.packedGroup 4 0xb607a838e805703a4584402993521c2c0024027989a04a2012c0f51349008e1e780da803f058c552401d82c62aca00dc1530009005e1c380da801320c44d4400393521c2c002400181ea16ac00281291352036c14a81d7111e18f400e8c2106de2a3c6258063174e014400d800f03b6000407e802b027a1c5415f833d0526116c4d480051b2a3614011847500f9000607a85ab02520a544d4800503ae223c31e801d18420dbc5478c4b00c62e9c028801b001e36140008293002d00064d180010062000c19e8d95004601f4004802109de1cb2000c9a90002007a011c0f5052a058c610897d0191007e00d839113520014094801902ae0ad400d81d700ea223c0a4829d053e027456f401d803226a400d83350002069200dc2930252005c4d1812b111e21fa00bc9a9000a19b406d401181b626a400280230021003e094888f001e0ff443f400f801e004e06d89a903b600da007c129001e2d2c00e89a31782344c0098129189a268a009cd95003606841fe82a5004203d400289a901b60a540b18c4b03ae348c1b08091061e01740bd8c21002603cc5818017015d006e094888f10fd003e00f812901b6003c01c89a30746046c123801b008200bc2de86730051007e00780391346046c016801b000a26a406d8295025211ec4d1802111e2)) (q (ReplayFast.packedGroup 3 0x4c4d14003800600544d14003800a001c00b80050006002c6898b848017003c0028003002e00045e9800b005a07a456a8c4b174e00e40f88635017e009c01a400780022f4c01681e915aa312c5d3802b05263342002c02103b2040400c8007001a036c4d480e3000900362c08ad51345000e0008003001a268c56a8c4b0526334401b803f001200bc06d80f3135100360068001189602c401f829319a200da022c0730009010e14a8170808302ac002403582c600d201fc0f5056d00f614a80a2803300640d2400b81ea002a01dc29501ea012201cc29500a100de07489ba8067058c5504031852a078a017c0190385) (ReplayFast.packedGroup 2 0x29300022f4c0018b4d000e2f045ee86e9005a001456a8c4b007600945d380290042003c6c28cd1002e004401180091a4600f400f8d13005e00c400d8019184200fc00580e90141002e0218045003a349c00580ef00a9002e0198040800f000400940058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480000020000800800020000000040008000890080000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480000020000800800020000000040008000890080000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480000020000800800020000000040008000890080000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 75, 84, 87, 91, 107, 122, 157, 175, 187, 205, 231, 234] 0x480000020000800800020000000040008000890080000a0000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

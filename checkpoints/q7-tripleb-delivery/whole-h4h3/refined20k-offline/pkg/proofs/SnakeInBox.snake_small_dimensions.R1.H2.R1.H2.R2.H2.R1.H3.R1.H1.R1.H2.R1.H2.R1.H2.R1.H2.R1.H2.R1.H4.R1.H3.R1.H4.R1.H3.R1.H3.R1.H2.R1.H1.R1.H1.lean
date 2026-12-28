import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc157b2f4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1822844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b3364)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x110619430)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x105603262)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea5cd252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13683c)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x124898)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc2a853)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x125643274)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x113e2026a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee5d5254)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12163b272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13783e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf5de4258)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xbd5732e4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x111e1c268)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a8a4)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1308b0)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee1cc33863)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x126e46274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfedf625e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a8a5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xa213c2684b)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x109e0c264)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12b8a6)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x103e00260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0x129822)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11b62f26e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3345688d)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134838)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13c848)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3545a895)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11161b268)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04406)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11e635270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd85a9248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133836)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x125e44274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12781e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeedd63aa)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2b44e88d)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12d8aa)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11d80a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1358ba)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce19431843) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x139842)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11862926c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c440871)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbc5712e0)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xff5f725e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac2d84b)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf0dda256)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda19416825)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe95cb252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be33c4f88f)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10fe18268)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc05792f0)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12be50278)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5a034)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12681c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3544e895)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10716f) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105e04262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeadce252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc2b853)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x125643484)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba15426845)) (.fork (leaf 0x15229c52889) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee5d53a8)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1378be)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12d82a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xbdd742e6)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12964b276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb836e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x111e1c436)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd259d338)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xecdd2254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcad8e240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be27c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13b846)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x109e0c416)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf05d9256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x103e003fe)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1298a2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2bc4f88f)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13c8c8)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2dc4f897)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11161b434)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x106605262)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a824)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x16629c51883) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x130830)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762726c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e891) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfe5f525e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12789e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12b826)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba3344e88d)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10e615428)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf75e725a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d88a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeddd4254)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1398c2)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e440879)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x128649276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c63867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1a233c2884f)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf15db256)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb7d68236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x15a29416825)) (.fork (leaf 0x1161a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe9dcc252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x138840)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de33c5788f)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110619268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12c651278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d2278c4ef131a13c20f8c4a309a1077e0f881df0c6d14ee0a2815a8a6f15bc43b4535893a14ce3e487968a5f197448141b98372089419745278b6626842da45258e0e1c2448b452389a226342674521920216544d085928a1f0b0c19744918922241a286c8e510e1142e34886e4899b070c0de8316891b073424644cb8a9616ca263c3410a5a15cc29444c58682053c2a6852882cb05944a6815e898309ec13b8322827b04f448a8137024616d209ec127027a16d225fc6fb13661bfa249c70b0e0a0cba1d4c2cb0751123e3b0848e847b08ec11e8316892308b43a7848f8eca0cba246c1c7062d122e2de899d0b6d122646583a4890f0f241ce4485873a0aee11b8235062d08b6483874b05761d3a115c22d04560c5a241c207041a0c8a240cd471aad0fd61fa8bd888f30fd45eb447387ea2f52236c3f517a511761fa8bd087170e2c578445987162bba22bc38b15d911561c58aea88a70e2c574439987322b8a228c39915c1113e1cc8ade889b0e6456e444b87322b6a1cdc39b158911261cd8ac2888f0e6c560444587362afa221c39b157911060058ab4882b0fb4534440f87da299a206c3ed14c9102e1f68a6288130f1c52343d187a228da203c3d114690f4e1e98a2887e30f4c51343bf94320fc41df8a0a880b0fc4503440391f214f2025c8fb009506a60d4890888031ad441843ff8a8a16ea1fec5c10a62166a1fdc50d0a1e245a1fcc33b08c61ccc22d43f797d61adc5f643f5979a00045e743ef958e14e456443e98c7218ec31e863f065e1c8c3928916804b24140f2802503d90f3e452883a879b28fc52083c388da240a1cdcab906822aea1cccad70aa22b621c6cac7127e2b22072caf315ea03942b8890087172b941a58ae681ab2aa4553893b1505002e0058a951549002e1fa80d507da29ac1f58a5d07d229341e88a3d07320e341cd83c3079a0e2c0058d551aa62732005c00b13b50e2e1c589e8879b0f344f943c3878628021cdc39b14210e361c68a2087330f3c51740d587da0fac1e383d107a629fc5408a6f14d2296452d8a51149228dc51483ef077e0e645048a0b140a27e406a89f687df28641f78a1487eb0fb41f583c715222a4c54183f314f629a452d8a47147e24cc52043f3950629b449b8a6e87e30fc44fa833913ed0fc61cc89f887df13a447f43ed94be0d0c53043eb878e0fa452543c787d60fb41e383bf0732286c50e8a151412282c50289f901a627da1f6c3d314550fae1e88a3887d30fa41e983cf14590fa61e88a3a87a7288c0018a2487a328c419d8a32879f0e341e38a1e871b0e6c1c68a0e87370f0c1cd89fe87870f341e189f0879b0f341e78d531aa2272a1e7c00b13b10f361c589e6878f0e341df8a0c871b0e6c1c689fc87370f0c1cd89ee87870f0c1e38d511a9e27221e3c00b13ad0f0e1c589e4877f0e341cc89fa871b0e6c1c689ec87370e6c1df8d4f1a9a271a1dfc00b13a90e6e1c589e287330e344f583990736352c6a489c28737002c4e843998716277a1c6c38d073235346a589c48733002c4e9438d93c20e2e47d89dc801723dc4e74009801225cc0054389801225c40054361801225bc0054357801225b4005434d801225940054007801225440054005800a249c003434b800a24940034343800a248c0034003800a248400340018002247c001434180022474001433b8002246c001433980022464001432f91fa23e4489432391f623dc488431d91f223f4487431791ee23ec486430191da002a17ec8eb00150bce474800a85df236c00542e791aa002a172c8b900150b8e45b800a85c322d400542dd8fba002a162c7db00150b0e365800685831b2400342bf8d8e001a15ec6c5000d0aee3618006856f1b0400342a18d7e001a145c6bd000d0a2635d800684e71ae400342638d0e000a130c68500050976341800284971a0400142498cfa002a123c565000d09162b180068487158400342338abe001a112c55d000d08562ad80068423156400342058aae001a0fbc555000d07d62a9800683e3149400141e78a46000a0efc5210005077624980068377124400341b9891e001a0d3c48d000d0656243800683271214003418f8906001a0c6c481000d062e22c80028313115c001418788a6001a0bfc44f000d05ce226800682a3112c00341498892001a0a3c447000d050e22280068273110c00341358882001a079c40f000503ae206800281ab102400140d3880e000a068c007080a0012067c00708060012066c00708020012065c00707fe0012064c00707fa0012063c00707f60012062c00307f2000205fc00307ee000205ec00307ea0002058c00307e60002057c00307e20002056c00307de0002055c3eb0011029e1f48008814b0f4400440a3879e0022050c38d001102561c5800881270e2400440918586002203dc2c1001101e615e800880ef0aec004407583760012039c1b9000901c60c4800880db061c004406b81a20012030c0cf0009017e065800480bb0324002405980f6001202bc0790009015603b800480a70184000405180be0002027c0590009009602a80048047014c0024021809e001200fc02500010076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5140a7477f90fa226443943cf836606d41e743fd87fa24020c1c449030508e64858239090d1df65548505154d1dce269898309b11dbe3ca89910f3518460ae894502c1183e4818611130a183a1d0c90b074e25341d043a5874a242a1cec39d12151d9e1d3890a8c1b1834481460b8c16240a3b2c6111205093612689068d9b0004344435786ae22f21b0c36111b90f9e00286cc87130e241f34495868612523a8c751120d1d363a68906832300040c8474f8e9e241a376c34d0fbd1bae37689048dd31bac4824305860a2422372c3410165093e127890684a30944483425584aa241a163c34d058d159e1a5856680c70cec03141e583ca2412013c339004d078e0f1890486170c2c484430386062422184c30912110c1e1838908871f0d5c1c7410982122402081c1031201016e001805a81ff03fc4804105820a2402083c107120114a61a0852883db07b448241eb83d624122ccc599120116562ca89008c131b9448245ed871223ba27cc6e91209002600488f289ef1824481439f873e242a27ac4f511fd116e19d845a89e713e447f44ef89de23fa223c4f711fd10ae27988fe80830d042f685490a5100fe020803f120a10ac48041d7888e075c5588aa71552141447f43d394da12dc53741d7952a0f4a080c101120107460e881d7062d172659385c916510b5616a831687ff17041ff476189161a8c2e2832e8ebb1dac3b989168eb7229c436472f8e5e285a1e9c3d3153d0ed61da8d1c8eaf0ed468d43cd879a290a38cc71914a51b6648184690ea5104643688710a5e1b6420846e78dce24123a9c9030c7a18323a5cc3d041e30fa320cb790c822dea3a4c9030c7614c4308473f98fe1d9c640473d83a61e5239dcbb308922ec2368cb8516f2253c5bd467b987a1c3461f45858eda245a0f4c1e9120915d648281ed125607a22b9c4930da20cba26ec909034a0ecc18240db86ea036c19e44bd8ae615d418e44498cf623fa220c16d02b9103e0b6815d081305340a5831687e7153c2d943ed8b06161418e43eb92120b441a38304878f0ce4208439b8afe15e418e43998a8e18ec318438d8e661cc418e427984f209d448a438b8f2e26e43c9400b871a11241c5839907a22b541cd840f0812002c1e383eb07da2ad455b83f3088229bc55484bd148111065238a5b088229bc5548a5109ba23fa220ca6914ae299c53e8a8d152a2a82204c40914ee110406a8a88881f110406a840f151a2a8c0058ab68893039457f438d96262c442248b01071a2c0a224c3d115a2114422c840d81ca2bf21e8c449081a0f4c55183d1081e2a3a206cab307a62a5454f43d387a22a2c54483f3077e29ca1e8c3bf081229e21dfc40d0e761cf41e883d30e5e0efa39ec3cd14891cee38c8a548e5f284c21f8a14800f2efc0038bc08e532fe40028bfa8e4f23fc65487d119551c964848cf906ba33ea1dac90b1a320ed468b47239a6e0e2469c44159a7e00246a0440f881229f420a871907d62962204c40f0e460f34204472394ae1c66527847f14a11c565538aa90a361454197470f986e31246258c3d187e30c44af8c288dff24143d6841b0dc9154e48284250f5a154a378c32f0ddf0d0c19146e1835e07440c8408b803e022a36bc5450b711b4634b86ec8d970ed41d346c98c7a18ec24946c38002071436146c78e32245a362c6f90e0210cc35f832f0e22245a35fc70f0d7d1b0e0cd81908d83215441d432599c20c9467146bf8e2a0cba35ec4990832104235dc8ff0d1e125e24b84990639086e10d86b98e1a2412265c4cb063907d6481820503ea182a10ac903030e0cbc10a82430c151ab62db86a3030e0cba352c749120d181e30389028d4716cc0fb85b68d43087410b83228d3b19d42a485b28d3731fc64085f50eea241a180c6630602148a34cc86f134a21d21dac3b512110e8e1d1890a8d2b2404071834f0205165e2cb89008d2707d410a85b48d1f23fc27986830d0f13fc197468580fa01fc18b468391fe13cc0c784ee8d031d2c483467f9112223448481a503c919f63b88777065d19863cc89930f35195e3f7886c86bb0d744458904863f242418f80b90611190e06b81648ab7088c2ad462b8f7a1f1c48b46298a3a147c48b46058b7625ec2dc45619092213c48b452f8fda1fac18e402f847208c424e8798805b2cb45a1402b88e218ca014c02b120200b44828029005e222429786050ade1582302c90512022224297860511fd189e3a989068c270b2c2bb4605920a1eb4482849d0dce134c27e8492864f0c9c48a4601906a26cc41c45fd89be13a426945df8e3e177a2fdcd0706ae34222fcc94b02b914ee0be853a8bef0b441d345f598fe09f464045e999c2338c42a8857065d177e28187de8bbb0cbc34b87528bb7088c1d145d3893a23fa2d6c56f10e511fe23f88fe8b57316c63645a984ba0c722d1ccb3069a32d22cdcd230b350b6e16d839c8b430b441cf459f8d62097441b454b8a9634b22cdc54b1a55094e12989068b271274269457787660e9a2b8c4f512f613da0a7c14f0ac6240a0d5c1ab121115962a388308ac718ec31b45619202165c10a85948abf151c31d862e8abb125c22d455b87660e82129c25112aa094a2acc5c30b75155e2e185c7122d0c86670832119c51556380897f0dfd154e37289048a97349c1b08d2889e313c447f453d8f5a)) (q (ReplayFast.packedGroup 6 0x1ffc3dc8801192e200c23688da91e318e447848f58d2e1bac15f8626908b10f447f42fd8c762112124c24905fa245a479c52b098923c631f89168b7b31dc6444065830e051c2de406380ca018a477c0ef02b523b6024808091d7024c48a46a989260cbc354870091d311ec31648e7932a165a46ec8a707e5236e4038cc31196236666688d799b2339a46ac6b5114a1c02465c7cf0e4e152c3ab840d0b361162454c8a9001123260a2889b131621fa463c63d065d230e0ea81cf081115a62b4856d063922fe5ac8b6c917b10d445586fc91771b9c4d584f8917310d445586fa916f18f423a8632916b260426b489f82b6250c0b04417882e0f1a44dc543112f18ec31a4211848e084431a45dd89e6262421544918c1205cc375448f920e124424784690bb9225621084ff09ad224e247832f0d2e1d42448c1f5029d223e1a480da86c70d8c19e488d8f6a1094441488b89fe06e2441c46b0cba1342440c56f0b021104480416b82d605ec0b2487f8a86053a420c54f08fa234431646558caa21021dcc8cb0772241a43ec71b0e2e245a43cc4fd08ca1352427c8af06ea1be2424c905069e00f40f248478c6a18cc2a18471092521162a38634908721ec43a48418ad61932084c901020624f4084483f920e068c13b825489f711c427e84fa907b22b41f9483588360f1a06fc0df062d1ab637c86fb05121ab20dac191059e06d437c441d883a0f1a417c46709fa13522b1c5470ac520ae19784930d561c022b9c573120920a648384690c1a07743a7482588e218f440fc637133e18ca097c6910d1104ae095812f09810b5616982d4902f241c3e987c100d2094a06cc19903210206018808101b2009a40ac1b30321184e309890a902702e4083480f920a00d43d747d7833a06423e9c121024a130207fc0ff128204023e0c121024a0c8a3d7c905034a0d6c0f243b98772242234fc4ad08b5098e13187a90556241a131c7af120909861318261106106a60d4869f12091ee66448c8b0bea31d462f8c648f63241c3d186808f57318c639477b9882315239dcc1918591ca660c8c3288bb1174394472f96fe2e42392cb7f172d1c8e5aa8b688e332d545b7445388a62d0a072c0e5163d1bc65838b1e8d8f039458c444d960e2c62203c3f70f82310a1fbc0070e7630ba003c3f7080e11340038be287ef0fdc60d44078d8e101c3dc8ba88d8f1b1c3d88b928d8f17ec3d58b808bf7177c3978b6a8bbf177c3928b568bbf114c3918b4488a7112c2298b2e889703942258b1a81cb110c0728b08870b1ecc1a685de842f0874389871d042e1bc215cc7d30ef5023e15c808e809b0ae40264383870a0e0a0a0c38502810efe1df87d687e30efc54d83f10e322aba221c3bf08861b1c54e43b58bf60ed23e8c5fb0fa11f3e3e787d0901b337c676480b99ba33b2404ccdf19d5201e66e8cea900b33146694803998a3342400cc9b08e51ffe63e8c8e8ffb31ec64747fb98fa32323fccc7b19191fde62d8c6e8feb317463647f3987231323f8cc3b18991fa661d8c4e8fcf115c61243f5973a0fd23f2cb9f07e91f8e5bb8b888fc32dd45c447df96ee2e2a3eecb4b16c11f6e5a68b628017002c59d47d980162ce23ebca9b08850efe3eb83bf14e91f5e5388a86882b34c420a44599a5e1052228cd311a6910366978d3483af075c591440583ae2c82005c1d700162c921e8c4051615075e3eb840d08b211440eb83d115a51f5e2028b0e8fab101458644159a6610522a5cd250a950ed668a83b48fa3344c1da47579a221d5a2fdccf70bf51f3e67a85fa88f333cc23c472799e211e2239cca708e511b6652846c8b47328c2d187271959168e2d18cb68f8330ac39dc3f7182d115e5f4845688ab2f9c22a444f97ca113a394cbe108990fde003873b0e522f7c1fb8bee8e531ca45fe473b980e30221facbaf07e911165d6844488172eac205445d974e101a003c7b908ba001c5d2873b1769001e0038bc28f732e3c3d8cb7d0f572d9c397cb530e4b2d04391cb2b08a72c5c225c0e51609110e55683f081cb1c64072845308962b2c555844281cb039457b471995321b1e5388a84879b28141e6448194060f3220ac481082a1c8c69e4415882a3512240c4810d8e1c8c69d46c7882a350a2fdc5fb1a0a1c9467f45fb8bf6343223cc4791a061c9467e44798bf6342a239c4730e4e32c2239c5a3197511b62368727195d11b62d18cb888af115c23683f717ed11b63948c0488af301c608445588aa115c1fb8bf488af1ca46014455980e303a227c44f08aa0fdc5f944558e523002227cc0718191136226844f07ee2fc2227c72917fd11366038c0a87eb0fd4226873b177911360038bca888b11e4222873b177511160038bc8881711cc205873b1771102e0038bc6880f11b4203873b176d101e0038bc4880b101422b81d7159e113a202c0e515f50fc61f88455089a111456643f181ca2be21e6c40b0e320f3420383f1080a1cba362c7d111fd1afe31c863d0c7e18ec36286ab065e10cc37d86bf0d8d1af625e831d08721af2242c90b078a1212370c90b079212122c2cc7f19021a6c2c246c18d561b02344c0010d621a2236bc0e3088117de2e086d6859f000437040b386820b3c05b80b28ab7242c1d985f6874f242c11183b30ab625341d347a18ab6242a3c0c3390d79157619d855c829f) (q (ReplayFast.packedGroup 6 0x258c1d244bb8f9210f437d44b9897612e429744ef91fe1f2427745838b061fb44364a158f921e9c3ce499b92e621d2319c633133618c21dcc3b91205284e2558a6f152a0352200c8a5080111ee251845f0bca11ea508c0dd01c20c5a507c8a7073621b2506c9a90c0d01ce039832294172d943208b6d1705165648084250b29282639388d993d22362503cce70e4d264e3e488fe931f1e8c482479b8f36263c3c947399326241a39bc7370e720c7223dc73908f6116a502c0f7001a073401989fe8dcf00cc0f246d1970e1b445b28b6c80cb1b9c45a8065065d280e0b1893502b515c62b888fe940306bc11087d693ff0c5c342802693fb10ec2b68419078d27ee3d6842509a527e63d38794864f33846718325064d19165bc864516f514e6480816d020502ee05d8539120127be194832310aa27ba152c2a5122927de4f48ccc92a7254c12849f5920e068c498495784c61e8c128426b84da255c1354931920e0954498824e92471acc49149f192020d3c4f849f3800609fc19149f1807a04024f7c003065d27b635986cc8a6f229c29b49cf889218d24d7c901020a02ee05d89088cdb30a46228c470cf6305439d45b78dd6124415f832e86c719b42db433f867e0d8a243c90b028a121a343c21f01060ad44d74133964e2ca4099813b0645111e27e868680bf040402f8102885723fc2158987088d243621e842a80eb01d419145a192160ecc2d048db806a232e0708100883b10e420e480d86960cba240c90909022032400c481139e24346258c59188a236a3eac4811195168e4e7880088bb273c2d143ef87de1f521e6c8fd08b9001e1f788fd079a001c619444f91fa113a22ac8fd08a91f9e47e87e6880b0fbc20243d187de0f42072c3cd07de03920ebc3ef03ad0fde1f788fd079a0fda2fdc3ef079a17ea203c3cd07de23f42038c548d8f0f341f786c688a70fbc1e6845288970fbc1e6844a88870fbc1e6844281ab0fbc1e680d48bbf0fbc1e685df16dd1f7600587dc8fb7002c3ed47cf89021f3a1dac48107691f4624087d088f3120423c472789021c9a402c90d1009200e486880288db273c2364473939e327423949eb921a33024f4c90d198506ae25084a5063906a60d481ab120d279e07480ed062d279624c857f078d1a3e24c857f1069191e47f80cb08621a3a322c6470c8a0cba48ec6b1123926ae3a689ab0e9d278e61e8217187d264e3d3899293c310f445686f8838b07140e5831693bf037422045059552141455349dd920e31842fa894a93b703bc4ecc17d02c5275e48084190b2b19742ca420b879a0fbc22585c900590826104820b1229275601e835b0215274e31789a90c59179e2f38902939b18f4238863087c30f8448547d9856a087c133400b87de1f644e98b1513a2273400549d3880a002a4e8c93b1601243665e87ef197d0fbe4848ac7159224341f78902921b02ec4804481915634021e6c90d079a109c240490d920224341e6842909012436482848100860f3247ec8fd120e24324e7cca10556327a4e6c3d103ad224e4498906939712bc23b845a9393038c4e3c36d067926263e48988938b12cc21b841c9387172458149bf8a86173c2dd404581c22692014c0450052009a309c90b078a184a1bdc37b06de21c2151c2a3055a2452409c121102526f61588290907f24fc41f8322936f11fc23e826a936b0c741cd84b3086e0f1a345c68b13671a9c366496992d220e24d8c7c911fd26be14c8290810b02140418794935b06dc15a8270934f12bc259831c91eb241c47a890491d323ec2a788e9073522a647088a8898f0c74297854d098d2696018802689eb13d409c84ee82e713fc0b984d6934313fc210889513032604269499d8a02140c48b4999920a1c8443d86ea932f23fc27e847109e5265648381a9132711ac340499191fe0cbc219868e931322ac21e839b0d59260e47f84fd08e213d247bc2b50d8a124c47b882a92ff0dbc19e455d88ee15724bcc65d084a148a29bc8890a6d25ce1ae890892e3140432c84d892df2264172883a92db1964331852492d722ac21e86f8916b1b9c15b86088bfb137c27488b50bf9225e2148425004e1eee07089008f6f199432e815f01ae2402112c4f7044a18320d8c1b103210aae3db87bb055624123dbc7b7120d13c601a802683eb240c0fa889680df23fc23e84f080c701bc0314969854220c2283c5090a0e245a4b2c16d01c6057a46dcc5718d631dc46d48af915e1bea477c17d11dd25862e0832e8b6f170c2db480d99b62034465895b99ce33a41908cd519ad1a3634686cc92ab04440844951876e0e224a5cc6507e331d464243bf9206182c4ca860c8057124c364802a81ab0efc06a83f0928b01a43e04943983a30c24a0c90101ae24da49fc90700d209ec129493b964e04a4594493998fe0a04640493792020c8c3e08037021124ce0bf85969257151441c82450b75239e6658cd68b33239c2cc4927881a116247cc3f30a9e23e2492cb5116b1248e35b82708487150c31a82430b7524860188108923f063431b467d98fe19f464046cf8d9e1a020c6c195031a1d3a48ec6910d99246e0ea81cf062d246637d89b10df9244e296831c922305b406b815e921f2c9c2e78b28921b2f6c0d58bdc91fb2f6c0d48bdc91f7153c45383f311f3050c2dd48f78d8a12fc21988fe91b7) (ReplayFast.packedGroup 6 0x814123883691d70c2447580a5860a02941844acf920a0a744244407955a089c1e983f70ef62af42034acd887a1a0c3564acb8f921e5a564c72508152b16480803d15892b1e3e4838a958b240405b814186b6040209fc141027d2b0e47f87c912192b06482835b03c52afe480816d12e624244098940957b257c6144abb9a3e234c69047db955a2d243ed46d196e61b42232c9030e0a1c2c2498465025b2ac44bb412b825604b413c497789aa25dc26c4ab98b4e2ade1e288d3129d2ad60a481b8956710644894ab189ee06e43064aaf8836034c48287e306b607a2352c9070d2e1a92556cb3d0bce2cfa114c90b076608a41cf4aab921608c41e485a6954b242c1ed82290b4129ee21d89188b4f242c53d839c8b4b16942d38968954727dc66c4aa192160b4454fc90b07921e82373c2a90dcd16b644485ac953b238c4fdc57d0eb5196e32d89fa95170aa454540df81ce037a54dc56f10e52a6639783cc952324240d28a909527109c021890095230ecc1854a8f80861342546c1a503d92a2e01c81ee93fb129c4fe4a898d561bf212bc4c10446095a543c0b902092a163e588a88d9b0c7439b86cc88970f4c47f8a950a0a112a221c44307a70f4c47f45db8792176a540c38d0edd29fe3e4870294fb271461a46a5920e1ed423586a494f7259c1d1474d920e1a944dc874c8887110c06a8505152d29e648387a30c4d210648583dd0bce28642d089071206178c1c646618bce1982011c67510810086011802103d129de26b84d512c2010c332810093d30a4c4f448cb920200c4465480d84fe1dc44064a758876129c41a46a1987a1a8461f464598921c3c61e8c3f14c63074389864514e7102c5c18b94948b291461f4a7183fe07ec0f44a4d8e5219b23a9c753149929be05b830494db093402c825494d7173c2da440b91fa102a1e6c8fd0799111647e84448fcb23f43f243f591fa0fd21fbc8fd07ed101e47e8406942b127450a480d901a0c8a457c36d115d0b5616a83470679251621f804913621bea128c45d0902332c664419f84aa09440cf894482771f243564037806e04ec29c43b187620e22477c3dd11dd29a633a854f08e2274a533c6b7035e278202bc27100ae099a10fc297043e0a424edc049112d236625f843510551fd660e8c370e1e1fa462c87f518d21fe463b8a251912201c51e88d90fa9273e06280bd087a291a492cb850da21904492493582be17e44e74423920a124c2b98423117523be4ed893511dd29962a4863694c730f438e8c3e94c30c4c66a4a5799c2338c42b8a56913b0c1405dc0bb12050fae3d1889c80c324241f5834700c20c2a52fc66509ed297621b87cc913b1f0c3cc487790f6227443b45c18a6218ec2e08566854b0abc1524a5b8a9a14a252cc90b142e240c1dc83b30e71145e28c8421099d144628885170bd118fe466863f0c6123f65d186651741075e47e81d712922c720ebc1d7166925265938b2912922c52113cc5318a2089c39a890694af33844f78ce2896319d447f429585220a7c14a8914895b12b4258831c94ab118422d49a3922e18fc460860c90eb21d44d1886c94a7102451386e494a32c0c378890116622ccc49d8b15089917e62fc815e8f53241c3d4874e93f30e344fc4a4f844628644fc89068013233c00446d98db22936112832e9497234c1e2883094931a441c686cc948f0e6c2d94a31887a1f3247bc63d0c7623da311cc85190e1cfc63887aa8c3b188c30e494f8a9e229c41847e3878e20d43f1461d91fe151c30e894e8f0302c43c049e9853624524a7c44709e51f3633a83f288cf1a3c47f413188ce13f426b406f91fe1f34037412d825a04c42604781897a1e02336cc450e9619b23f1c04312091f7e3f187df16f22dec5b8894f16c9201651383b30741200e47f8a9507a603522d1c5a3100911ce2398804889f11cc401440b8816113a202c405166923f60eb8b36900b27a4402445d93d2333a22bc45d1906325222ac45511fa115c61349eb88aa308a4e2c4551841117622e89ea88db326423645d5810e28c22e8c5f5120e19f42ea85d10b09127e24f88fe896f12dc47f46658cca240a464c1d1062e0b5450048818bce2322414c82912051d963b289028adb15b44e2481390262402323c0c90c8d1ede32887b68f771944332865d0f76057a34fc57d110117ae2f584630d3d04be398812e8aef242c3f78577121102be06280ae948b1c4c350871d101927be19589ee85a70b4c110819d059d26ae4d58906808b01fc02248bb91762412166c2cd045e06cc36146f187de1bc2521c4490ce20592520c889116928fe04a89148cc3242c1ee839e89571e6433084ab02bd28f664b846c947710f42d94a398fde0e7a076c0ed146f01240134a3586be0e22519c13509ad28c60448316945f109421381e48d1f10dc34749e5886e2792516c969065d17b646285ec8ecb14ac31d876494570f8c1ef879a945302bc18e4a2785ae0b6418b4a0d9206283427b40af817a02bc2f184c6944b168c4014a1f982a307250eca1d143e2452511c44b08a600b449d8b14931f32144bac9eb1926117239ec1c1131e1cf24b0c4d512ea135a2f8c5c512c117be2f885ef0639288628288fe8f271f243c94a1f987a086c61f4a1d987e30f410c8a1b8cf624124afcc3d12be30fa50cc7350446241a50bc90b073e)))) (q (q (ReplayFast.packedGroup 6 0x1fc42d58053012a028c48a405383d215d402180351506135c370848507a613fc5b28a0b19aa190431d8723172a1cbc33e840b079a1fe460e8a250e1e1ca44038aeb188a31a45788c7718ca1ee407d40518f4e127c4828331065a0cd4199830500a219940b7816d120611ac2688a9304090146199832d06620c1404987a7093e0244482890b15ba0cd419b88b302c623fc224813f142e240c1dc83b3075e11ac35780a1022224541a680a303d207b42ba803b008600d4569807700f629dc4b886630186060c0c2808f0116004c0298051090a0e7413788d30d6e153c0fa8a85016620ca07dcc75147a32144fb897519b2332c6738cd70fa233942a58479124e03e63ab859a8167158422340a39166082410c84ba812724144858331065a0cd419988b3051a0a1c1cf839d11fe07b41d583af014e02541048915043212ea048cadd06620cb419a83370666179c049824b0f4e024c481846b016e02ec2f3890515ba0cc41968335066e0ccc459849f012205a40b188ff02f601c42f185e5014624142ea82870002079402189b48147285c1dc8a0d0cba040c01e804309ae27944fc884110d61e6427287cc8123024c481846b0176179c4858331065a0cd419980b30cca03e40b781e503d2024404a80a3122a029c2448a0c8167305456e8b8d01262d3c3ee8a1307de075c5778b5d0fbe0fd43f3849f0f4e240c23580b70bce2414687890b06620cb419a83370666058c47f8a950156141405985e711fe1e9c04980b70e561554198833506660a342ea839d04ca0642059cc71142e0eac1d983af05f2332462f8a1d19c202cc648830d03d215d401d8043006a2b4c07d8a8309ae04c437084850be62c0c52884ff16ca33545bd83d315da2dc45ad8723170a282c397872517320f34205844513d630743f8870f0e5216ac5758c4518d22bc463b8c650ffe1ee463a8a25147a201c4fb8cd919ce1f442a589270b361d5c23c8ce519ae03f4665424b913e0574055806d01f205bc051820583ca07a40488a3e827f1e9c39585548147242c1d583a501460c2a07ec975190a31fc6408939101902ce4828331065a0cd4459828d0baa0a1c0c882cf03da1adc04a87c9122a0864380409392160ccc2f383310126285c1d783b3065a2b74481828508d6241419a833711661e9c05987a712160ccc2f38331142e0ebc1d9832d060a240c142846b120a0cd419b88b3093e03f4332816902da13542688149152607940f482870122025448a837306d6029c2d38735149e1ea4116879910d6219c0dd832f040a151437985b90bee2b5a07ec49f0f4e242c19985e70662285c1d9832d060a2b74481828508d6241419a83371166058c47f8449015603f4055890b0666179c1988a17075e0cb41828905066a0cdc4598acf050e07b40f280950086220c08380710412245410c84ba81fb1abc0388111061a07a42ba804314ee178c4f2838d13f208b43cc886b027d02ce220889f02ba02ac036866501fa179c19b833302ba199444f806d015611044858331142e0ebc1d9832d060a241419a88b3012a245404881e5008600d426884cf0946129c2f18841063a08b43a78681049606ec12e871d156e0c2419785a7040a02cc15d40fd83d207b4021803515a603f426784a3094e178c5068841063a1ea41168681049606ec162825d156e0c2447585a700f60aec3728551062220c410282e708061de415c853e81670c44059413f888e139435140c391fe127c11c86e1045a004c37280c3088e022c2e7813f01191abe4ea81070216109c441430d812a242c19985e70662285c1d788b30412245410c87c90df61e6421c884081270cb4198828501250c1648583ab061a028c1d2420986e20822142c3b90609024e39587a706660cb41988add1206179c19a83371166024c43586af0e561e9c235890512162b3c1148791045a0a143d3890508d629dc14388ff03ca111c021888309a219940b18107089204444df4285913e0574055806d0cca2a3c14284d08d5f155447f40938e56024c3e1879a8aab12743e2879881270ccc196833115ba240c2f38905066a0cdc45980930e561e9c24f88ff0f8a1e72049c89f02ba02ac036816f0bc6179418480a511d6024c4f481ed0412086453d87c3063a1abc2aa4285952602540f2828513d20eac1cf4227844e2aec3fa4251957609421e9caad07a6288a240cabb090120061138abb1001082e55683d304151f5655d87d48ef7089c3bd4007955a0f4c47e80068fef089c3fb45ab844e16aa072c3d301c90fde1e98aad07ed17ee1e98aad0bf51b1e1e986c688a70f4c556845281ab0f4c06a402d955a00b22efcaad07a6177a3eecaad0fb9002e556800b16962d8a2a5cabb0a95166e55d859a95e3089c62b4aef955a2d22576caad168d2bae1138c5895a72ba44828ad303d92ba63da842909a12a3e4828acf151e07a2573c6ab105625f437e4ae589c6139c37c4ae38842136a570c52f0a9a20c256fc4390df12b7648185e10ca2238c254857d0cde193256dc42108360cbc297896895b3242c1d583bd0ecd0c3e185830f0ecd2b5e2e78104956308b45584ad58ce610dc5234ad385562a3a463c63b118d2b4615581e4917b02dc372489d91a2253a303c60d0c1e0ee444e42338f4e08b2102c545040a20dc11986068e3b07ec38e88bc848f238c254864c840b) (q (ReplayFast.packedGroup 6 0xe7c481846b073a0ee43da832d066a22cc06d8aab11a628342a789d302d223fa0c1caab11a628340bc88ff0a4629a43e4843d08421a4c415417982ba199408888ff12f2148c21489ae82d3153c24e852310f211dc4bb8adb09be1a4a09cc5e30639046e0b4817b02c5030e21c8834811b17942ae407186620ccc485823112160f141ce405180e21e9c02887351362174c3cc405180a2127447f405180e2014404688fe81471c4c19740918a9e1e9c481846b06620cb419a8337066622cc19c8035004e10fc02985b30b7211244b287bb0c0e135431e863b0c2e18540bf83f9065e14bc2d2405390d615e44fc405186662b7402983370276014424e88fe80a30dd41b9833306622b74485809100a2014c56c87a7028a240c482832d066a0cdc459811b0812064435b813900e20dd4048805100a6028c3d3890308d624141968337066600f402184d10cca1edc08888ff0d5e1f2456380bb0f32219c061413983d208140b783af02be1d9c224811111fe234c35787c905fa02e409c413b82d205ec0af4139842e1c0208dc905006a009c102811b02de0592051c07100a6242c56e8051120a0cc41968335066e0ccc459836d06de0dac05183c5102a0e8420483af006a009c102843f02d2057c47f8449093a1f2456384fb10d604ea07dc0bb061101c6038849d11fd01c6485823100e101e648289e9122a07b403c829080e3242c028807108120cd4198819101f61f2447f40fb94ce23fa050c32f012714ac0204071865a0cd4482803503d202540f282ab00a60cdc013843f11660ccc1988add01220144481846b01262b3c0388035004e240c235811b0f6e251447f860709aa1c4c050407181f605a40af844900e2265c47f81030276161c44140fb81f602ac05387bb0742134426a83b902921b6435587130df903ee149829b06620ccc56c89148147242c1d583bb0ecd028631d84468127242c04582cf0811022e4828035004e07e40f4405380a20cdc199815902aa024c3d380530e6a264c2554053893e01440aa80930142014c05c80bb066a022c4858091120a0cc419688b30272242c0288903066a022c0508333066e127c0aa80930f4e014c05d846b01220cc4196897f0146064435b80fb0e66030c43388690a5e1e5c3e387bd02f2197408b808f020504e609c80010322205435b80fb0a9e1ccc061839b0a5e27f421d808f0d2a1bf42dc81e90b9e085a09cc905065a0cd44598409003e23fc0f48ac7097619d421e886b0d46085a07ec5f518bd030e19a833103221adc3d3890308d60cb419988b301fa1f1c3de81790cc6196406188f10c7a18ec0c1856105ca0cbc37e8139146503f619a833103221adc3d3890b120611ac19988b30f2e06d4380886b11be23840a384c5071a034c26884d70cb20b7407e860b077223043b3891711a625ba0c1c6b7106e267c1e741799206181c27b84d109aa18e431e863b118a1d143a08149065e03f42b083e681fb18f431d88f10e220cba07dc3350662242c028849f00a602ec04987a70142028c0c886b700020ccc19b815902aa022c481846b01220cb445984ab0f2a1f1c3de886b11be219c26280c30c7218f431d88f101660fe418e80fb155e034c38d86fc81f713441e385ff01f608b42b0855b11a60f3a07dc4d702720cba061c90308d6183c3058659077223043b3862b0616234c426883a8167186c30c8830814705540ac83370666102419c88ff0f922b1c255886b10ce13141c640a181260ccc24f833506620cb406d808d11fd02760a885b481270cd4045805301720144485814b01220cc419688b30112175411e81910d6e0b3c0a585d5000223fc24f890308d624143d382870f9207b40f286f90e02010c2fe8439042e135c1fc831d0a822b940a74077866a0cc40c886b711fe127c19988b3096210f44cb88151462153c43485b50dfa2adc41b82c10d960852029c49f00a601dc1b9808d11fd01de24f890b00a2240c482832d00a61e9c19b83350116055435780a1012201da047c43b0fc502364598ac710d628c2045c09d109101de3d3832d0662240c1428155093e11ac19b8a7700ee23fc3d3849f120611ac0a2814d02960cc419a88b3008600d404584d108120aec046866303220b3c40a83830d6e0dfc56387c9109e2b9447087990bfa10e435f838d03be182a03bc1010cba220c2c884f680a70cb4198890b00a20a140a58091066a0cdc56780890baa08f40c886b711fe127c481846b120a22cc3d3828714ee07b40f284fd03e6010c3e48ae50df21c042fe871311222642028c90515ba0cc41968335066e0ccc0288441113e0574055806d120619940b7846b04960c143d382050086148c47f4051893e0244482890b15ba0cc41968337066622cc3d3805300a205a40b188ff089205ec0388179142e240c1dc83b308d61abc05d80b709ee182c32e863b020600f4021803509ae0aec223839d045a234c2a787330e6218b42fe8a4680a7242c05580a71406058c2d383a51206199439a83b9076611ac26a84d10c0e08b455a84f680a3024c509849f00a2305456e8b8d07de075c3ed8aef169e2d743ef83f50fce240c23580b7017632443d38091120a343c4858331065a0cd419988ff152a141409f8c71142e0ee41d583b3075e0be430584f718be28746648ce10cba2c0c5288aed16b21b445cc8445138a) (ReplayFast.packedGroup 6 0xc320c6c46b0e9e08b419788c7031a06ec3178091040b112450140a5920611ac1a687a71216007c4808331065a0cd419b833306e602bc50b83b9141a02ec29880a512120ecc1d7820506ca1ccc398838d156612f41e3843911fd0d96235822d088e23fa102c4db012210942138a0302f608121a6c01f1202238c33786550bc2240a188c231149d0c164858145003e2404182865d12050c164848305003e24041998331047215bc3d3890b1166285c2438aab153e0ee4527890310be11ac17383fd0e9e2834116832f0db206ec3108625061b136c2c485ba860b0c14199833104721e9c485801f12020cb419a83370a7623bc4818883145e0a1c16e88fe860b007c48088e30cde19542f0890285cf24042e2841f0b2d007e00f890885cb127447f4043920a010c102428d962a0a3216ec7c90f310b3e0a484d4858b242c1e28815057310241ce42b18f4e134214fc6b511390a36363828c853724e4191829398fe09fc640428d805a270c1e9428393062642132cc7f190224e44f9867c84bb11842ae42098542077a0fac5cf0bae0cba048c09112ee24120f9c0cf019a111c279897d1305053e358839a82732344200412d917610842b940a18f6a240c23585230842089409684650d2e077c145875481231dcc549897715a2135203dc659122d01de23587b5134225b4382812c80e3258426b842902010196573832e80a32094197401f9216007c02887b511fe00be3e4802e803f0144459807700f6179c48180a1003e082447f40538afe29d200fc8ff12162b7403d8331059e102419c805100e201dc050833706660cd419689c70a9e007c481846b0bce1ed4459849d027219d4048805311a6233c46686cb104a0fcc2ad843f03e6011444b86630bfa135c0a7899d10f60192050c01f121601ec028807111fe0dd41968331066e0ccc481846b0bce1ed445987c9093a07d4563879910d6237c47088670e621ccc1c686bf098e131430380bb0cca1edc0888106803f242c03d805100e2028400f88fe84972134429891682f32b8418e41698176041a00fc49f0f6a0cc41968335066e22cc0fa8ac70f9221ac43387990e621ccc1c6801f06de036a00fc1551206179c0da84c7098a1adc05d81910202007c20440db887a1a72050c05100e201dc485807b0296055424f890308d6179c3da8331065a0cd419b83331166036c4e382cf08121a142a78339003e23fc44680530202040c09c89a10cea20942dd80bb137e234c46786cb065e1764506860b0ab61a94331876911e101ee56e805100ee1ed44858331065a0cdc19988b3073e0e741dc890308d605a41988333073e240c1dc839d00a201c403b849f11a601ec1998331073a242c028807100ee240c46983c5093e0cb419a88b301b6028409c88fe80f705e424f83310666178c2f2807b03ea23fa0bcc8ff120611ac3da88b3158e1f240fa88df11c21e6435f838d0c16153429589cd042d05a6220889f02ba11243328a0d02f20f14469854f13a605a447f4233894e106c2684217892623620facac710d6030a09cc54f0cea1a3c31a89d300a611dc47c852f12d2231a050c3310666178c2f2807b0d1e23fa03dc841063a1a4452c407786620ccc2434071921608c44858071028a240c2f380511166028410b833306620cdc19a832d15ba014403885e71216051409c8077014222cc1b28373027623fc56c890b03ea2b6448588d111a60e841d78915056226f403d82710d6e04f40da41f58f92240c23587b5093a08cc481828311ee0ac430389150cca07d2119c295134208cc3328a43104a0bf441542339206268430388790c7620aa10bc20911fd085631e863b112508262a787c90cea10f437c8825097e1ac42498a4703f311dc2b141f5875e0e2209ec7eb025d028647f890b00e2051409c833506620cb419980db0a9e0dc402880771206179c3da833711660b3c33a868f004610244128ad9056a0a4424e813d093a0144347890b00e204e403b83330cea153c481846b0bce1ed4198832d066a22cc46988cf119a156c36581f30cc6028439887330f1a291c1cd852f10ee10fc4ce8045112e135a09ec89b13a611fc23b852f129e25a435b832f04de2684218807b02da0a7c0188527027a040a050c1450bce240c412868f0a9e11ac3da82330aba1a042978691148e0e6c18e8431014107ce24e890308d61ed4303861b07f214bc0f981ad0d4907ce506875311162b8a0d6c2c3051620da03bc90308d605140a585e70f6a0cc41968335066e22cc24f81550106175444688ff03220b3c35b8077035a077c3648607030a07d405d860b118225b433c81f283eb077c08381010f8210a41a184d709262b9417e41f385fa00aa0efc6fd12fa1c020dac90308d61f2437c870108721b2430381830e660e34297854d1062061646788cd12d9060e235855d142a14bc18e88e10a9a25b446688308273242c03881450bce014447f836f120611ac198833311661f2421e8675115e1b2442383cb0d96182c349849308e2153c31b4071921608c40388331066601443da8add065a0cdc459839f073a0ee4481846b0306242c198833312060e7403880510f6a22cc24f808311fe268455588d308ce12c42a78a6913a611dc2978ab912d220e4358832f027208420c1c441113e0574224866503060cdc199815d0cca227c22484410662))) (q (ReplayFast.packedGroup 6 0xafc15b875486072a0c581890111fe2a5428283d285e705cc19742e1921605141ef85a6850b00d40f4425184a22bc44a5897482eb048c0ba420388ba33620a4c2b5037e0a12021c043120619442f084a90afa0632053c14d038901d635b807480872404482890906b6242c18183df029222cc47f8a3101ae010c1798a828087240418189091166052447f8a31040630a4481846b011a332460a8b8d16060f440eb8aef169e2d744018a5115da2d643688b99088a27142828a9512160f7c11887db0fbe0fd43f38641120a31c41e9871917062e542058c1d0e1e30dc57587e90fee010c3f787eb0fda14bc2438497067210e41e38b6508261c8c2c8872f15e20f34635873b18ee1ffc3dc844f0f9223fc3f687eb092e242c11883df0fde2b6406b8d0f19aa31c44598cef08561be427e86b70bd21b0c40384090faa169c08d8a3919ce029c1d78cd9143a27dc3bd82e085e7020c01e8911022214e2170c0fd08d9010e481890111fe0c0c48488b3029228c410180d7121621cc3e48a1505e6010c47085e7028a1afc47f849d0f92153c21e84bb0cea18d421582e1119a2672101c0d712160f7c118890503fe07ec1be8369040607ac2d3811b077a27a2304cc3d0e2e30fa301ca270451176e0a285da8b3705340a58409144e166a2e7c66514191576251852e8607174c47f42a18612259c18141499216052448089090b9e23fc2f3825d0b020a843e485f2840724141ad814d0406157420485fd944e1b0a150c905029605340e2823106b60a842048a2706fd164658189010b220f34397872314420f4a051cc3d187e298c05145f38736176635889e08ba71e9c20145cf91fe1e9c201459b85760dfa2c8cc15149a2412143c001081d0796219842a829316042c888650b362424021cc1516060f440eb87db15de2d3c5ae87df171a0fd43f3890112160f8c24f8a83088629445768b590da22e6422289c512062aac5058b950816307461b87e90e1e2bac3fb8b650c82241463888ff152a14141e987230e5e0f34394866d15e231ac63b87ff0f72242c1f182310b4e234c1de80a7120a0d6c24f846b1a1e305466a88b319de1e0c46f88e10f22332422781e500da0574332816f09a213544178043143a05240df85e91852201c39d87d50ef6339c07e8cd908da27da0f2c90506b611ac485808701120a3c1438a2703ca08a411e8a93045a1d3c26b84470a8e20e417785a5909626722cdc8ff0f4e100a167c2cf09a1164650a88fe8b13215c4f7409188d6140432c809080871e9c0218522828324040b681408a931a14220449f810611021fecc310ae90e1e3d18794870315244e742c1985219ec1fe4141920200f40a04281823a2c52104c2c1041102561cd886c81172e64222404f8502127a026c04f00e5012e5988aec8043241445980890396022c01a802703d200840258095009a0e1c1c04587810e17540e288148abb02242ae453f88c614fa2bacc4515e115c601e85388a772e0c29d402d889a00b22aec9050386022a2aac03f007a18222a0c4a313f114fe2f289ca825b1ed4096453b98622e542058c1c86cb0d9467145298c76159a113cc350fd216ac60a8c71183a089c6188c7f190220043bb8c3d186a1fa42d58c15120a31c460e8227186224e4522880089ef00b45ad44e5805a1c8a26ecc7f190224e424f44cb8a8e215c30041f388e207ca263cc1f1861127e3bb880c88cf0e6c26544658e462a62230cc4515e23192213c4310b69107e47c83728807127416e440198e22dc44928b99088a27145b68b830fe230d45ca8c4908162bac60e87f707fb30c440043f991b624021f3cccb18ea263a1e7cb95081501d6138805700e90f2e21f87cd11fd0eee0d78266874b25cc439438398ee25d43ff87b9147a11cc12841eb83d624121bfc1af03210a8648281bf011600d40f6c28703c907ae0f6892d03d5050e47f854f0f9a19d42dd814305410dce4958a2c854321cc17188ff0cea1274118886d0f12237c470898306e60914197890905422ae21b9c54f11fe20e441b88d3119a1adc133899d08fe15c21b6c80713ee235c3ea436b919e22a21b2c32906560c8a096c493025903f66338c750c4603f4642417582ea040a14ec7eb123905a6306860b0cca05a2142c231053a020c148423d87720a141cf80b704790d363d1879c866f23144608916866b18f448f43318e761dea196c69113d90a2e04184b70f2623fa139c28b04e6189a15ec2bd04e620da186c5e30bca0c72036c15b00da057200fc01f093a23fa182cc3d10fa30fa173c6a70d1902ce2a48528814b0ffc19784310ec1007e00f8901014a197448140a5814a179c00f8901120602cc399873113fa131a059c305003e242c05289010bce240c2358749065a0cc4303863d0f4e0cd419b8333116625fc059886b142a23fa059c30d10be219c21182e708d62404355868d0166295426389d70176180c26e822c85cf0b9c197430d942a23fa182c8b3003e24042b78a3111fd0b9e20f893309b50636471866f0c99029600f8901014a197448140a5803e240448180a5015e27f41c640a59206007c480846b06660cc450b83b9141a14c43d3890b12120ecc3a7822d014a15bc1a68305065a0cd419b88b30a9e0b9c2a78a170772242c118839d11a6063425888fa85cf1e5442f82e70db20cbc0c681bb0c3e) (q (ReplayFast.packedGroup 6 0x1409f823106ee0f24170890886ef234423e86750a9e274a1b3c3f108d90c2e413882313a50c2636a86ce85eb240417a82f9060f041c494810485df19940844265807e22ea128ca5115d908a66238af0800b08a448180050bc219443378246845315f4002414987be05220f3c0e10dc10636480816d01ba2b120c1c57d031904ee3208b82800b001448540cb838a13c2055c7c912d5029e33a838080f30e9c62f40218d2e1dc453c4005804200141898315116623fc481846b011a0a740654021920611ac482818307be08c40028313062a240448480fb059a0d6c1dc83ab075e0c2405d80b7141a161c332802106ce0ddc06b813b0c22029c03c402191fe0f7c4598a31087a16040b2815d0156008420441df87be08c41e2839d029605342c381c509e20b120c1c5d311fd03ee07d89088197014c1cd852f063a21cc2f180ca82f702f42a0416798e209944f18c89188a28f457889f718ca0f9c2404143820626bc2e740fb861624f418340cb94b625cc07d40059216032c4718403046200140c180cb13f61fbc243409188d21ddc4d5408187720ecc34040058196238c00240438fe616ac5b28b710c822e14664890919aa31c45ac8a0b173611144e28c3518922bac6348c770ffe28942008b9519c2338c2058857065630741328c311912311451e8250800b23fc0f389030086060c0488403046222cc06585830bc2242448086710286209411487ef0fd614bc56c84ad07da0ce406b816d10e2020c0ef8973067208c448082b506fa0da4497808101e6059c088817b0a72041c14a803f016e073c1e38317085a018c0da8005157d077e21c84170822077c032882105f908a606588b30afa21b20f3c9031166032c4fd88ff0fd6153c0a18ad50a5d060e20183df1215050e23b85ea8103230c040859b1211032e02180cb0286014c2ae41438086100c065829d0f22128c50740cb8196240c021846b11fe0234347852e8197240c480809102da100c04188b305de032c2f3849f113e18442c0844912122aac0c140cb88060bbc06581431215032e065867511fd032e47f89031166010c235808d0452100c048890105de24240b680830c2224440a9803f1202240c021840301220bbc485823102da020c308814d121224440a98031144e00f4065846b0f6a136c1f085030a0213fc0f388e111be0e8430d88d310f622d40da41838bce153c4d480f311f618bc1b9847111fd050e48481451555032e47f867508060f840a180c901961e2414141438086100c04888b312020bbc485890907c21324118818302da020c15a841b093e18442c0814283070a74481882508d60234264890b0f6a24040b68083116626243c486110f6e10ac415814d02a610e417e8031063a234c51386cb030508a634782288837230c3c4859b085610fc02243e1942a23fa1e6c6970e0a1ba2177c3df12150926289861a83cf0ee41d98ab08123024445982490c96129432484a103cd092648180910ca211ac02187b509a2106c124852f011a23fa124ca9d0121079e297886c8307240c23583cd1206231c3a9860b0a56079c1978183146108a614e843d08cd06d641282fd065d06164c383988307209422487b681e7234c30a40a18cf61002048c9030086024447f853f0d1e14ba048c8ff0c2e242c20187910f12238446f83e1120213f406b890308d6010c3da88b30122242c1f089090c1e240c46f88e10f222174484890b0f120f8423587b5120222cc0da8185029605342f389030a7e08c414780890baa289c2cd800103221adc0ef86f901e605e40c188d30d9602820c2c61f0bce2684118890101ae19943db8a430222260c084842909ae08a42a382fd0ac6234c466847f09be267442588370d6e099c15a8185097d08a62148447105622d446180350b3506d648188df11c21e44484853f121608c43c483e101ae11ac3da85a711a606d448582310b4e234c481853f0f221ed44d0878908d6021c0448a2714b2285c11486970d220ee44d584970bc60c74119841b01e604c426b861d065e140c41c884b05de092224bc903118e1d4c305866503ce058c18e844901e60bf435d41b5913e05742248665130608cc4bb84d10c32151c41c88510b490246439890912e621ec04885e7092e052c0a685e704620a3c04485d5144e166c00081910d6e06d224bc61f0f6e04440a9842909ae140c24b899c8123240406b890308d6164448582310b4e234c3da89a108d60a3c04380890122289c11e8a59045226ac34b86df0eba0cbc26b8547133a0bbc41c461f8bce240c29f87b5134211ac11984d110f2187c46189db0b35187e415829d0eca0c7230dc9a31205054e48080d702a6255230cc44715b61a2c2a6831c8c2f285447f4615921608c42d34591913e0574088866515d225dc4d7899d1182283227ec043080622cc47f8a311206160450a83e111be23843c48865121608c427e83c905c2242227ec90b046215e4347849d0f6a2684235854f0a7e19d41cd85f300021a443458a49056a231c35b890909fa179c2c844fd8a9e242c118849d0b4e296446982d914d220e42ea832f10960574428866509f9183e0a28aaa8b2318dc31a847f11a6099a27ec99d12ed0ca66708ce30bd20cac19486ee892f23c446081688827280c0b2807f0811100e02187a3080623fa104c6ab041220ea1e6c6ab03be) (ReplayFast.packedGroup 6 0x1e3443640fd971a026c480866d05de242c4818381003e010c18183e711fe12744dc89a1199224ec58188030de2012c5b283d103ae2d7c5b8892500161f7c0458455169e2d6450583cf13d6257c3f8872b18e2343c6778cd5192203f423589b90e66035c1ad88ff093a030c29a838d0a5e237c47085e314b621cc05d852b10f629dc1508447133a233436040fd982630743878c370b0e1ca4400867503e617a203bc905182a07ac1ad8c1d14e20a143878a930b36161c08d85a7077a27a464888ff152a0c0c282852307ce1994394816305020e0a021c903013611ac1c08733003e242c39a89010cda200c17780d7024a1ccc401804319221e3408e886c80872e34480893b16061bc40258b6507a2075c5af8b71124a022c4818b4f16b2282c1e789eb00161f7c22a8c29186a1fa433d8c490b0e3324541872b18e2343c677864119aa010c4dc8733120601dc24e80c30f9226841c6852f0bc6296c439852b0dc604c44154077971a240449d8b030de2012c5b283d103ae2d7c5b889250116240c5a78b5914160f3c4f5800b0fbe11546148c350fd219ec624858715061ccc54b8077183e0f9c1e98a750d4a2aa4553852f0bc6146c28a886d14b61e14295882a80ef24041ad867b18923324614890308d61cac6388d0f13721ccc6778cd501ae30c4160857519c2338c2c1832b10aa215c63b87ff144a045c53a86a502ce14bc2f18c5f10da296c43987470f161e1405d86db02d229dc45c81b88087304c0508c1d0086338467180fd18be215c429885507ce1d1c38a83d30d4a2a5c2f1849d0f9212ec1b58076824b24141ad81250f0e1e3c3c6865710da14bc19c88ff08721be41e387e308561adc0f684c3032208f444f8a0d022226ba092c9b919de324447f853511be23843e489030d7e12745c6890112762c0c378804b16ca0f440eb8b5f16e224940458b4f16b2282c1e789eb00161f7c22a8c29182a2414235872b1a1e26e43208cd501ae33242a789e1097619d421e86ab02e613ec2df8125065e172c1228401044e30f462f887d0e8e1d0c4668360823b14bc06188fe8137240433680d702da047408b8911013604220edc01b090107660ed81d88903006400e8936880f31242c343f7953219044814383880e0fdc114838281fb241460985eb0d52160c07e8c7712ea1ffc3dc8ccb144a28f44fb84808703007c1c043338cf63052187c33312150bbe36787330e620e6a166c90b078a240c48080d712120b2c1ad85a7059a0c3c0ef85e70812045401a846b0d85049648083290bd2049401d82ef105d0fee21983fb08551b5604189108d9f007c1c045718ae22402361c109135e297a050cc2916ca241460980a08b37052c0a684cd0b351aee399838d0a5e02ca357c54f11f2084631682110c6919b633688b1146223fa0e7c1cf06fd19b6336857f0af20e32354cc290cf60cc2108c193042106460a6814b081207140c84285920a070c14246a792e60c7a352c053071910be3b886a4874b0e6c530852f074a10ba351cb5914151a76337857d048d06c60e781b08cdb007c1c0407992160b2c63c8c65078a01e2317c62f0cd9084641c896904220cba1f3cb6507cd1a4e42284ee88a311c431b441588a21052123c651048d07660ec86928d2b1e9c3254091920618ec2f1852b0c1500860108091065d0c3e1dc830e826b04d437446938812127a346c64115911a2e21e86828cef1adc3ac82708cdb22dc2bd4663892620ac21984be88db3214236465581fa11b2318c9eb186918be2a1863b0c610dce2a788f90caa23341b9457b89261aa421a891887e719bc2bd843707e507764c58636832b07740ca862f0c6e234c32cc5e7074519562a788f90b7618941974629955218a4553464d88fe09ba2dcc1870b71192625b86488c97127416e464993261e621c1c58301fa0e0a11fc23f048209b222cc54f12d1103620684588c6318dc4c5889a8c4f282c1e746258b96173448b431986320c541ce462381aa1132310cc350c3f31242ae44658462119230ec0d713b111961e2839c80df23fc21e867500dd0f9e4818b4f0c821192199c33307cd186660985ea8c2f0ccc1f3460f8652339a301cc79191117ae394867b0ae9174e348808089331e8c53c89850ea10f9e1f3800482cb28440b2423b964e07d459441b1847606c203bc0771205067e48382a9033d004e00b801314a507ce0f988fe82f7031452440ad815a05ea061c4990185173e008800f140911563f2845487eb0fd422a45918fca1f9a2a5c3f50fcd11462a58450881b152c206458795d61fda2c1caeb18d515765758c68880b101457741d783ae2bba222cb9b088915065998aec877f180c485412d825a2412017c7ad005d05a61df81688a7f201448540918122241a010c021120d0dae33b836a8a731b9c4824037806e240227ec0ad0f011346399853e811b117c04640fd81fa2772217c52f063a0a842f180bb14b50fc629783f085430a844844417885e105a125c24b19c504e62a6813886cb0d9467044c9909a338a256c66f094b178432644a18f461f143cc44978a9a178c31841ed851e07b2243c4a3094e0c72216c3b3142d106e3e1879a88231f141a6440b8e1610d4381440392120ecc1158a3887e30cb418e43e18f6a22141f043e78f8628aa1f0c6630bd90eae3e289a70f310e0648188ff1216))))) (q (q (q (ReplayFast.packedGroup 6 0x30a433d83fc8b2b242c111861287d712dc39583ea8b1f241c4ca801e8ae322ac51d44db8a8a22842e685be89072674038424b8f4e11ac26d4055920e13041918055049501a6034848285b70b6c48540d9835e036212ec73304b9126621984988a5b0ee41cf4529828e1c02291c79713761e5220dc737083514562ee88fe807724041ad890110261f4c260803b0211142e3da850a885b10b448543a987660ea2286c347138d13c648282a9007a1eba277c34706ea0cf2090c1210211138e1a3801f067901c653b80711209067e48383b3107d040e0cf810289b3138c25f448b944e0c5c15d837f83360dfa1d4c3c507510b6e1e282da81cf039c0e684f0832718d40c9862c82c7223432e846b131a058a160c4310b8a122a102c2c1040a274a011c5e7028a008a26ac5310a5107763f581dc80cb075c40183ee8057209417e802b00c912e632784b90305093e03f8033049d0e260a28903169e1a8a0b8c1710711134e480856f0be216620afc4490cde057a267c8d30a9e274a264c14b1179130e48584090b4112961dc876689331c2c25f410b824202e408544819422110223dc8a510d9025e04b80990499119628881ec88a710fc4d886f8888b2a4c482411b877a046a1e9c901017204840f5402d888600b2105c20b07a62402208c901006a017a202c6650ca20572200c405164e075c1e88b031602251c59441fb83f6240a09dc4530275093e008824e87e31cac2084359818a0d621f4c2d10fde229c2d643e791562a6a009c00f00250f96232890a874b178434e432d810619220eec72d0659018e11b814d00fa018a0c8c177032107560ee863483630754476417b85be06c2058c0b102f503f607e82508707241414b880e803b007400c813287032264421407189aa1994038437d8f8207aa1bdc499120d0de6292862b097d03fe07f890086df179c1dc839e86bb234c365428d8c322412012c347004900b6146802c86b3240425e88890a5a16520c5c2c907ca074c0c5431f884a199c26943198f920e2a0ccc19910e10c56480834f0ae10136536804d04a90c4e482834715190b86485823105c10c3e47885e1103d0c264528874860f1dcc26c84d307860aac126402d962a240458085c900590c0e3d689a080c324240d28060833f1f4c0cf42ef94de2422166c067062d0b0633889d283230ab40c8426d87c614340ccc9c110dd05960cc816482cf059c38f83e882cb13341bf40598d0a227c0a6816480ab016402a826c854305b43214291862e133412742818bc602ca127c9e7146d092e4838953049d08f65ac8b73124905960b68164845f11ac3d384d4844f23fc33a849d087a13ba0ffc35d1112041a02bc1b700ad040605d8665007e163c080413b88860fbc58e804b16b6177c09d890282eb05d448041fb8bf61a320f6c24b19c107ae183890083bf304c35441338266172448041cf898224c20dcc90109821f4c543419186b225420c5c3491391059e478872107d104fe25a813e82c71ed421284ce823f10942cb406b81720a8202ec06b00ba047a09fc671094904c611781ce824b16ac3fc40c18be216fa05ac0ef07ca0cf2009c0b50182004a08ec7c90715046e1e0891481fb1bc42e4804a81d7132467040a1856a0a4204dcb83088901e63f7886c80ef20ec4cf88368087271431040059166001448185e10d390016485800507c60f7c18789b90a6a23fa002c0430cda0dbc48580050e56343c399873105de01dc002866d00861cd403c82cd192101e633680431206242c002872b06f22e343208b6516060f440eb8b4f16ba2dc45c2808b120224ec40186f100962d6450583cf13d6002c3f08455185230d43f48b6d00f2010c002890b0e6a0c642f3831312020bbc484835b054202ec53a86ba80f3305460e86451862161c39a83c5062a1d9c1dc83190bce0c4c6388d0f120619b41b78cef12022424664861306b6317c18f82a10aba02ec63b87ff144a059c31d846b0c1501de482807719221e3408e886c80ef2e34481864116ca2c0c1e881d7169e2d745b88b850116240449d88030de2012c5ac800b0fc211541bc836f120a33241898ce119de028453a83a4800b19b4021837916ca2d3c480893b1606200c378804b16b22db45c689030c820f440eb8b5d16e22e140458a0b079e27ac6148c3500ee304c32289050cf6307461885750b061e8c1b7890b12120b2c19080050f861cfc17780d70626234435a88d5053a03ec37c81470d920ee41d9848f0a8e343c03c8c8901d6026c23d846b13560c24048876306f60fc4470896d046503ae002873f120619045b28b0307a2075c5a78b5d16e22e1404589010cda24ec378804b16b2282c1e789eb00161f8422a8c29186a1fa45b686450b0e19ec60e8c310aea160c3fd890b1992113c3e18cef19220fac51e80eb13ee20243ea8ce719b20e942d8818b0c5d026e0b6849f0106179c49a4077920219b4021836f121624241658379000a1f0c06b86b50df210fc0ef866d06de001409f88fe8087242c02183df0c2e26e41f1853511fd010e484866d00860df41b48903013611ac54183810e5631c468789b9003e33bc4858735171a240449d8b0310061bc40258b6507a2075c5af8b71124a022c5a78b5914160f3c4f5864100161f7c22a80d703f607fc4af87f100ee0e04399801f05de23fc061852f01fa) (ReplayFast.packedGroup 6 0x14e661487f3066615aa22bcc8508ad117622e88088a53117466d451393ee2022288c9f719b5143663b87fc89e731dc64544cf899e1f82005c00b0fc1122e26787de88cb343c3e7445b9a1e1f4207ccd0f01f10f0e1e1845a83d313340f443b187620c721f6c52f07d9032e00680ca87eb129c3f140d181a20fd2081c0d702050eb611183ac87fb19c448543d7859214320b8c3d702e1093e27988fe84171ccc2fd41bd86fa082a06cc1bd01b1037606e824e838700340e1437d8712122a10ec21d0d71047e08f890083472294439401b8a52082419740198032006a072c1a306f9012e072804a83df0d6c0f743b7920a304c1fe42ef85de242204dcb650c82026a1a2c4650a261442156c905034a14e20f4c0d903d105c61a283b7055a05c2211c9051112108a00dc01b0651010e6098905185219ec0214423920a1e8c21143fd983a0ff2359c90b0446156a354c1c303f51a8e1e289ac8d3731c434d437d85e20bb41be46a1856a06fc10f469b8f72081c63b45d198e21ff43fc8c770bea317c03942078bc2081c2c1451b8d36190c2e844dd9552146c553429389262a24197426583b62414480893905260a6c26e87c107a61c2c084897304c9174631285d08373240406b816d03711a7647186510952042a346cc290c62051a2fcc1c3120e0aa411181fb0aab004c0cf410b8afa12b2081c16d007a042a063c907120200f408140a39202205c084401b818e032405140198032006c2fc41478c3e0ccc0394135828e04d20dcc90704460aa401e835b04aa076c0dc44f18446130413544518c7a11421b6ca3d1a1e0db2237c905007a0aa40d284f112b22b021bac38d06e90d96214810883ff07fc2aa42eb84523192174cce105d60d941748a6c82cb18f4237881e802f088c00b82d702c9145e43d8516862715d42c1424d83d2019e48382a900ce0932039cc1d062d00964838905034a0954189802514da01ca338c3c505961d9a18bc591062d0bbe16c82ee8cdb123419e4255920e06941d98254849b241c0d283b3049915060a6814b03a114664b983490d3113ce2a08b15152a2a0c28286c709e5144628885e90a3207b20f7c1a503dd0ef6480834907a50eb61de83ad0741142e1108b51047909be60e850a84d309a44b1826e87db0c741f68a5a8ccf0b443d0464d983e1ca20adc4490ce2056a1cec7350739002647088a3001113ce47f8a950efa13ca02bc3c500ad17e63508a1a8b93101c10385868abb0e242e48b028a832c542fc43178c3e1574103cabd186107a60e183168343241410381a103d10dd6173831c816b074c1ba80b48a2b0ea418e42e192160f2417044f7828a2a82279c4f71386122a222c3dd05a20cf2221c4f30a2a1932214c42908890e26221804b0a8225241c446578f7e1e7c3ce464f89ca274425c46138eba17c22bdc7c30af517ee2518a5481372db404d40d581aa012c2a089490c4517e62cc8b1d0a821724581862281fb133c27d87df044203f2072c59901c91576625855c8b07312c2c145879896161a2f0cc490b0516764f586128b2327ac61b456b938a184a285c9c5186d10062008b5c8017100400541d783ae2d7227dc1d716bd133e0eb800a8417082c38c44b984161c8a245c20b16b5110e22186f087df110c1f740d581aa1bc21fac0cd07e9114e2f084b882cb00540b240498092114a0fdc4cd091504ee09d81fa83b325740ec44c98f66195a24dc49d09f50ea6285890486ff06f41bf435f84460ea2127c2d90991070e0e1824e86b30f2426742a7854e0d7a05ec0bd06b1004e074801287eb17c4298859c84a322ac25d418382da17e207ec08b07e90196481856b0a962e342c8806516060f440eb85e1169e2d7411e825101aa2a5c07e849b030515ae0328b0307a2075c00587df169e2d72032c06500162d3c5ae87df0a962e3448188e30952193c2b584ac8b3303541f744fd887213f2110cb650c821662085c35b0215036611080d8830b061401543f78bf60fda0efc1df1209195e38385130dd9037e1a480df067913a627584e90df1186e483827713e9145e28b861a839f241c11181ce85730ae448545298a521be21edc90b04620f6c3b342af9432242a114c57504522af439d4177855e05dc51a464b91fe12bc23b869285230c5c01a82908c931f243cc44ef838203bc27746459302135a321cc7f0eda3202317c2ab052e2b2a310c9070c42007a07ec0fd16061974481462d8a9e16fa07ec0fd152a0352310c1a90d0113ee33a84fa8bf3038c2fc461d88120f7436b44fb887a1f2427d45c9962a17242ee46198392192a016c02d0e450b7e00b801112160b7c24241f581a203340fa43b18d661b321afc16f07aa0d7c1d8461792160e7c3f782d108f5184e3f487f1157a30d22f1c90d11fd091e54a80d504a20a2447f8673048d177e3e486b10df1113646984cf04220f3e23b852e87770c5c15d83ba879b22b451843898886113217dc3cd12090bde17b82fb03d5091e2be85e7048e240a144cb8d07120f3a055c0ab11560a2425d45dd963a012a175cce105d624222e6c90704f224c229cc905039a14e22e2c73504621dba2e0c1450c3907de0fb82450c01164e22385928b63242c1ed8614804b009448245a1920a1094520459b92160f1416583a68a1b0704286459996e22e1208fc889023d165e2a185c087fb)) (q (ReplayFast.packedGroup 6 0x1d32021c8ff0f92004c3d182230d3a00cc480816d0b82035c50b87670bce234c45280ed0932027c015818508e211a431e89cd089219ac52184970daa12ac25b8acb0e8e1d0c1c688df15be128440e8360802700cc009890503722422009c013008601fc03e8a271211010e34e806500260e541ea83d9008600cc48080d702d6031c4848907044624040b680d7017e173407282ed00c50196009806500fe01f4513890880cb1a74019890102da010c00980d702d60a843088181029a0e5c0638909120e088c4808191017e289c2e6803105da0bc407f4043802600cc4528065008601fc03e8a27121101963f78907044624040b680d707c60f741ca899b1212076c30d83d3039e0c8c031c2f100c6232c513404398c230a433d869d171a16640198b0312022a5406a82a102fa13ec110808b11fe060422480d702d61f2424c88a5002605b430885e7048e0e5c412868d018e085c2f48c13069630744848c610d3a2e342cc80331606240454a80d501fa1fcc2d589070bea1fec111816d01ae23fc0ed82d10596067c6778cd5053232441024013920e025c34e8907075a019401983910086004c48440438d3a2e342cc80331606240454a80d509f60f24110808b01fa01941ef8c9107ba33bc1f1813d19aa241c2fa8c6102da035c47f85390f9216ac24c89091992076c0dc832900861fec512880708ca105407c872719ce2a8c51e85bd06ee31c204bc3a71211004e4838223120205b406b81db037202fc009816b0246025c084819d013215543424013920e088c30d890101ae05b40ed83d507b217341518279033a028c0cf82530062004c16640bf83b6241c111890106d20d4c09383d3025604240cf81cf071e00fc13181a904361ba204bc1db120e088c04b890080cb0194019812112110196484869d120e0eb46308b8d0b3200cc5818901152a035427d816d0b82088404580fd0c22091c2ce85ab0bea0534032814b03d2304c039865f192223fc2f380d714862094150818102d604f466a8223074e12cc1928cef19920db463880bf0fda04e2102cc310aea319430181e10769019603280331212048603f8907044624040b680d703b60ecc2168409033a025e04b8121039d0196102869d006624040b685c10c2223fc06b8a430f9212640324205920e0e9c48441e198ea0ddc63841718cea1a4a09ec9090b36241a095c1db05ee073a063c907044624040b680d7054e031c0f083550b9903c63e4849d050502a62a684f4813f12640c2866280cb179c46988a50055016e46f85a2808f1dac23c401d9992319463a846d07622a8c22b880b0f561194198840d153203e42728727003a183a01cc47d11a20812019c04711fe00cc01c89050292016c398869480b723fc0198039120a011c0e184d1015e1af2023c8ff0f92176447f803309a213f4514403989a204f425e841d145100ce34e80390066241c11187ef0792051447788a5121205142d383e310e900ce484803300720b6416b822b07d22412019c90911fe229434e8907044600e402d890500ce1f2407682d10fde21d446f8c61182a01945c68599169e075c110808b0a7216ac2fa80af144e0ce4154825504fa011c63887f907c630a453e8033034a33bc1658cd5199202a44b9885d0cfe078c0e58c91095e2894466899f013e338c17488190439027e4038465081a03e43938ce7154628f42de861f0c1219d421e809e815300e43f782d107cd027e2ab85be80b700e416888a50fde16b2023c7c911a211f439b86b50ebd00e6484890700720f241d340399212027c1ea83d909b2241c11183b30072027c1ee856f04d900e648280670bf20aa40d28047041a00e42f0825506a204ac2e680a900b5027e04f890881db19e43e58008813f241c26c88ff085a0e9c0a5814d07562414453809f00fe232412f409f8d3a241c216814b09b205341d588ff074e2414453888907820ecc1d68223013e0eac48288d311fe03c406b87ad0cba168408f8a690be1027e0b5825f03a205c4464833f01da046c2e68279054600fc15981a904a613e404f821284bf19d42d6856d079e0d6205fc5e7120e0ecc111847d04be24c40ce840906720b1c05f852e858f11f412f80bf058e24c2192c907064a295c151893e89b3242448383a711a612be47f80ab114a23fc2578a6911fd12be33a854f0ade030621e80c089431f2445286bf0932198c292802b08e2136424a43c38e5612821d5c14d02961aa205fc4af017e1cdc1d583c312ad166654a85988cbf246c343454799de1c9a102c5470732179c102454d896e269c521854d13a517b61ef849e8bc31b0448244798cd619e448b445b88f2116a259c1d1111d1076259841c88b7116c36342578766095a074c0e90296280a2d1c7a50cbe17b2136c88904d914463188c1d0ba230c45128575100e1a6c28842078bc2081c33d8a1e8af7222426943b5947a263c2d18203100e1aea1d8ccc90769087610e870081cb039448042c783520ec2126c8ab0af508ae0e1890704560932109c213058d1b2607c8a57140d1ae623286b88d8f03e420646c1807208340f1404b81aa274402543b599960ed21b6c7f90b7a28941b646bb88ca339c35cc6b9081914462328a3d0a22103235cc72701f1144650480f8876b3324484851112b61c9c07c840d076a19c64058513064233522fdcccb0a21) (q (ReplayFast.packedGroup 6 0x10e48081090062289a01cc039121100fe452843d073619d431640398d3a00cc48080d7007a00ac0b682d905ae04243428113054100ae01583df07c6004c47f87c9093a0e2a015c9090056241434e8033120205b40c680390756070c308807d03f500e647f869d0066240406b802b120a05b42e08b8d16062a5406a8b4f16b2189c2cc84fb0442022c60a8c1d0b2203f42b585c901da00f41ad817503b6040c14d818d002630a43e48039010601fc03e8685096e324415d819b07162b6400288df0cda010c677803f00561a740198905031a00e403f82bb0d0a066c47f8b8d120205b42e08b03152a03545a78b590c4e166427d82210116305460e859101fa15ac2e480d701da22943e48083002612dc1c588df0d7e33241ad807d000a19b467781db00862b64648803d0212049c0a080bb02ea179c02e8c29120a00f460a83c507820e4c66a82a502ee078c08d8a1d04322354288405d8ece0ee4235860a807f280c2168a1705be060462f83af19aa287403987fb040900e634e8033005624040b680d7120a00f40848113054100ae484802b00261e8c39a832d0d3a00cc480816d0056035c11a8413081e00c4089810880572424015869d006600e403e807519de018c609869d171a16640198b0312022a5406a84fb02da1704110808b169e2d64313805d0766317c03988ff0072020c00984b701ae099407e856b183a16442e481db01da1f243d18acb11be010c1968731114a134401f83c318e232441e28cd506da332201fc39d087a19d42a7839b0bc61a0c2df812902fe042401f82fb136a0cbc3f688f280eb240406b8349096603a406e80b7021a07aa02ec69d0066004c015806318262e34480816d0b822c0c54a80d5169e2d643138c1d0b3213ec110808b0b2203f42b585c9007223fc04184b700fa01fc06b8a1707fa052c0ac8409096633bc0d78cd501da0f0c63887a31922304c60e859103b6240413287c91596237c664804306da051c62f819d1402001407d820103fa0174260817108fe09a2021cce119c603ac194885307f500e601989010d3a035c22085e711fe05b42e08a4300560a84412814b029a12cc67780130f4606040b58b8d0b322c0c54a80d501fa13ec110808b00c6304c2b58b4f16b2189c60e85910b922b640ed895f04ca1f2403a83b9075e0ecc04b839318be187c66480430f461cac01c81dd11a211f4054848e808731c4021890101ae11041c982a1036e046408982f50635010e66a804306da324446181b1056a0a542078353024e04c417f810680eb1a74019890101ae05b422085e711fe170452188250ece234c17e8493114a10f453f86ab01e1010e4528ce119c617a4193832b0e1610cc159807514fd00ae484869d0132020c00987a311fe12dc56588e111be0cb43e483eb18e2324433d8b8d0b3200cc5818901152a03540b685c101fa13ec110808b00c6304c2b58c2914fa101c06b81db04ca2d3c3fc8b590c4e30741db869b147a11cc452849906521afc01583b318be31940f0898f08ba010c1e28cd50406339c22d8ce519ae332c6644043873a179c6648ccb0a52256c22d8ce519ae33544b582510cea20b4423402b8d3a00cc009890102da17040318c13171a16645818a9501aa13ec110808b185229f433d80fd0ad6101c04c80d704ca2d3c5ac8627183a0edc45288ff01061e8c25b8acb11c2237c3e486bf0932076c194820707d631c43fc832d192201fc50b80430ece0ff42f3840918be234c66a82050056027c677866b130e0d0c2348349077a21ac24b8941071a065c21c83c70c0e12fc08087090e0e0cdc3054099921223fc3e480130f461a74019890102da170426880d70882091c0318c13171a16645818a9501aa13ec110808b185229f41db8207183a179c52182a10cf603f42b5840703b609943fd88a5104a1264331809f065200e42b188d30d360e9c3b38c5f18ca33240f0844f08da144c04c8cef0692025c19e81d91922263c665852912b6116c6728cd719aa208c416812f15be13a418e8acb0a5621ac26240999992144c232840d01f21c9c6738aa319aa20b44b54097920205b406b800502a604440d482ff03fd01963fd898f144a332c4058cd719d21ae2031c0130d3a00cc480816d01ae23fc3d18099012e1f24677831500c61cd41188235065a12ac207810f0b9d018e34e8033120205b406b8099012e33bc4f880130b82018c032807f00fa24240c682ff091a001416a40638132010c0314099838600cc051807d01322422051c69d0066240406b84410756242204cc18d03f5025e47f802f11fe1f2404b80430766242204bcc5f00261e8c0318065010612dc56588df11c2229435f890911fe1a74019890101ae1f2424c801301060fac6388c9100fe0ee45c6859916062a5406a84fb02da1704110808b01fa14e42d5803d03b6040c0a0818d02120ca404b829b169e332405d82ff0d0a04a45ac80050c4e1a341b68cd5078a12140d985e70636182c2a88469013e198c40d8566812f0be40a04065877223fc34e80331202035c3e4816d0b82004c2208a430bce22944128663121218ec0a080bb08d6182a031c8ff0d3a00cc48080d70f92004c3d1816d0b82285c3b385e711a622940768499013e00ac23884690c7a11243358a43092e1b5425584b7071a10e421584bf037614243698709066e) (ReplayFast.packedGroup 6 0x1b41f188ff005e2424168842d1206241c50b83b910be21ac4338047120a23fc24e87ad0cea1a3c0f9812f0c921a94096830d00c5011e03688e111be21ac481890708d60d2448287ad01c60f8c3c687b10b1e1a4422280c3051e1014023402f920624140178901017a197421288890f5a154c06280530b520f9a031c52b016500be037802e808f241c235822d120e11ac482830d1052183411287530c72145c096402f80da0f8c48288ff0f5a127401788a501fa24242d388d300c6192408d89050f5a23fc24e80630c923244017806d07c624242d383c911a6240c07e88a511c2237c2828a9519de2e3454183ef009613ec110808b008e0ecc51c86750225011e6648c130792190454183ef16ca133c2a5856b19aa241447f849d0f5a26843e48505152a31c44838c5f02c6134402387310b562c0c1be862700e6042c1b6411b8d1e10f411386750a9e11dc130846680c7241447f802f00da0f8c48485a711a603f4452849d11c2237c08d806d0f1a240c48288ff005e0f8c48485a711a603f466a88a5093a1eb44d088e111be1f2467780d7199204841d980631472056c0894121971a304c1e4864115060fbc5b284cf0a962a5447f8505009613ec110808b0ad602346388905120e317c0b18047053a16ac5818b4f08960df43278627153230742e8828d0b221a6c632844f18ea201c232840d01f21c9c6738aa3021611b208dc3cd0962153c56188650c0225a408141138a9e116456181030c01042e28d803e81fb23fc01783c50b4e2422075c5ad1605011e47f846b19c2338c07585e9068a214c31e898308e2011c24a40e988ea18f4319406d920601b42548651021502de5a7823c80f7240432e8905084a1eb4062846b0466044a036c90501d22414481806d121201ec16883dd115602dc216890705c216c4258854f11a6274c48287b511fe29a423b868f0a5e116455b86b1061a06d404f84eb134103a629e88fe816f0b441ee842d120e1ed416d85c511fd01ee482807b0a7a23fa04dc053015a02fc297812f073501ee03d83df121208c430a83c5013601ec48280e911fd026e48383b314720a7a03dc3df121208c445280b7076617d451c887516062d3c638806d1852241433d8b8d1826240c48482e10c822a0c1f78b65099e152c3f981d70712142c5ac809b14fa189c60e85c90ff233241db869b089e0f7c30a83c511a633bc47f8a950a0a12e454c81df18ce195463a83b108ae1eac24e807b18c102de482890312120b8448383df0c2a0f1446988ff093a01ea05acc710bea0d9a036c0b5120a01b405b890902360f7407e88fe82370f242d382e5062102de05a82e1121102d6482806d1206046c4468901016e0f7448482d10f6a285c21683b9024202dc1ee8909023624140368903111a240418885a711a60b4450b82db0f6a1cc439980b502461a3c47f4123914e0e2c46986f502f1048639e8995023102d61a480e305a211ac0e980b50232111417f88b30a9e12c40388a4713a6137c47f411f8cba11ac50b8a5907721a444898a0c8237127447f411981c60d2400f8444816f241403687b502320f7c08d879500a602da08dc06d120a04641ef80ad094e14bc0978a0e8227044c48241199212046448283110b4e0f14469806d120623fc03dc8a70a9e0f84181868f09a203b4534852f0702283c41c84590e62040c1978657045e214403d41198946129c482806d0232128c253806d120a1e3c453852f123a025208cc8a70a5e02dc48e80948227240405e842511121452032cc7100c901b6482806d0f5a0b9429988fe8223241448084250b4215ea087c675036901b60368907154a2422036c90500da2404444856f0331031622f81f080db01b447f89050f5a14d2036c3df12122aac08783df120e24241d980c504460d7c51c88a710da15bc581858119aa332415a85f518e233bc48184b10a9e03cc41889d30d6e11fc3ec8269078209d413d8277026631845c68c1315060fbc1c484fb0916152c285808b0ad616ac3fc89030c822d941ef8907120a018c0ae806d02de2d3c1938b590c4e307403985bd089e201c232841501f21c9c6738aa308da31d463285eb1532112c27240c5822224143d685230946129c2978a0f018a106a088c90905c2240c1bb88fe821f240c2be865113f61fb43f581ab095904360278922820f23fc2828a9515062d64025824e8207111c42885a5088d0196632869b18ea0192072c4ff03c9025e3e487ad01ca0d142f48961034e1322032ccd51992242451e8aa31016025c0324101952e12e207ec49d070e1a3c05b40e5893a338467180e510aa215c223831e81f7061c37440e9893a0fc2072c3450cb607b206ec3dd05a213ba06ac1d7091500e65548aa70e2a147401c40c78a5e283a05bc8a7015a1cc405b40bf8a5e1d6a05bc52f012902a62eb842681470e6c52e409992e61a6204bcc7f190224e423287770d92103203fc54f115a23fc113843d0cea177c23b8a4680fb15145354075959a23fa031c08701120efa02ec90b0446185a021c54f115a10f433a85268073147c2b0403387de1572006c00d121500ae1068a8a8027240432e811e801b242434e8033120200ac16c82d70d0a0a84089869d0066240401582d905ae1a1400982d101ae05b447f84d1007224143d187ef008600340a6840f0bda0f8c3b78731141d)))) (q (q (ReplayFast.packedGroup 6 0x1340f740538e1a07ba027c1cb0705012e20c8882808f170c2e386128067012c019402f88a202a419740238cba10943d680c4803b00741d28902803b0074017890b0046240c440867511fd008e4828023003a093400e8903005e242c0a285e711a203a200ec023120a00bc48185e711fe00743da846b0f9209740278046803b014c6778023114a304c6148b8d120600bc485814515060fbc5a781d70442022c53e81070c4e30741db869b120a19ec06a854b0fe6101c2e888ff18e219045b2894d120e318411185f518ca02d43d6849d08e62684484859519aa007402b844b0aee03aa029c023120600bc48288ff00ca179c23587b50f920974027804780a610f424d85d90126011a032c02f1216253448389090d66015e4698023120600bc4858145114a23fc48285e70f92126c04f4039857e1d42011c039004601ec481403980720e944814039805e00e40a2890a807300e4481837711fd00e6481802308d624143da8039009e23fa01cc03911fd013e24e88948083088c0a68409144e06bc3eb4039808200bc2f389030046015c485803912122414347867504ba2094032804f0d29019634b8120809f0ad411888c30bce229c2a7825d0d1e14bc33a821111a620940768113029a253423587b501020e8451380e1011200a4050804f0a9e19d410888d304ba090411f827108fe1adc31b80b100ee18e44638a0f058615843c48384809f0dec0278677016201dc049850e808300bc011890b12122414453814b029a25342a787b503a20b4408c84b303520104210813509221ba443085b88083240c017890b0046015c48280390bce242406f814d0296253416884b308d61ed41a481d101c61114310811903520dec47f83b9120a044c453854f0f6a1a3c33a825d093a03b429788250422234c1ae83db0b8a1e6442f886b0f7e1bac15f837280732e344818a8307de00bc4858b4f03ae0884045802300ae046c1238c13183a16445b28641099e152c2b585c90ba22c0c4828113129a335463887310e660254648810b18be0c5c6648a250072008c3998909005e242c0a5814d00ae038c0e88349023206a4091804111fd00e667780650136014c2f5878b11c2024c54c803909ba0c0c080403996ca2a0c33e836d19c617a401c849b020101063998731073624144818113114e153c23587b5005e179c3478675093a03b444a838d012620941088041065e233405d89990905042e01180571216242406f88ff0e661cc41cd8903120a242408988a7005e05342a7846b0f6a179c3478675093a03b444a838d0a5e042c108804110e6289c46680bb12e621ec0708482812b015c011809511fd048e42d86ff0a5d02563c3836b0f1e1e3439987310736240c48289090226229c2a7846b0f6a00bc2f3868f0cea22541c6852f017e0844020851910ee038c46680bb0905015e0118057012a1a5447f41218d22024c1974095805e242c4a6814d0296240c011805712120484482859b19922e346098b6515060fbc32084cf0a962d3c0eb8221011615ac62f85ab059632441e281b708d61ed439a84a50e66025436288ff152a041c3478675093a2254313838d130630742e880910b222894197842f0a5e26dc09340958046015c399890b005e25340a6814b0e620e6c1e2890312120b2c39a84a50242179c482859b19922e346098b6515060fbc32084cf0a962d3c0eb8221011615ac62f85ab192206dc1388267085e11fc08d8095048e2a5c60e85d10b22289409387ed1046121c31981230a5d049e08d8b03005e179c2a789030c7e229c3998731073633bc482811318e219045b28a83141e21cc470887b0c5212e454c828d0d36319451e8c750762263c321858511e219a431b412183a203f204ac49d0241015e48583c5005e052c0a6894d036e240c01185e7118608c415a805704e2099c23f88a7046211ac48287b5041624240c582cb0b360ff41dc842f024e229c3c687310f1e02541cd88230a5e048c3194127810226543a7869102f60b1413f839b0baa284419c80290a5e0c8c35388728247105c4634121920611ac48287b5005e179c3478675112a0e344638a64823f146c2c286690b750346212865d111215bc068411b92062414212888d111202bc1d484868227237c1f04023804600bc4a6890a8047008c1d2890281270e6c29780930639008e4858113005e008c47f4113971a240c017890b028a2a0c1f78b4f03ae08840458c611826041c3138c1d00e6241c072802f1216051447f8675022624143478c61171a304c54183ef169e03542a5890303ae0884045856b0b5631c42fa87f90c822d9467785e7093a0c0c08d89070b2a242208dccd5114e24242a788250bd2042c1f48b0301862a641468c65016a11cc4038465081a03e43938ce715463322089c90b120e240c48287ad1212037c48084250cba22242908531116a164c47f40df805e05340a588c906720b4c4a682d103a203f406f88b30a9e23fc085c02f028a240c2f38905093a0c0c33a844d074d03f61a482c91391039663885f50b79030e54188ff152a141425c402f805e242a05ec46b056102ce1be8b6c80db039447f402f80da238c01740638a9e22b42df4047914a0a4a017c02f00da0f8c48482d1085a00bc0238909120624143d68901084a197406282d100da0f8c483846b111a08cc3c5811e808f) (q (ReplayFast.packedGroup 6 0xe41d981a50cea0bbc01380070036234c1ac8ab708ee00fa00dc90101ae23fc00e812d044612742d3814d0522055401d826b08fe0192003c0390002242447f80110766176c33a854f114e001c4698359156e29a420f84770afe02f2003cb150072007448481a512020ecc1ad82ef1992000447f8011003232442828a9515060fbc01984fb160603142458b8d0116115432085db16ca02cc539859d0cea153c4538cd5089604b43a582230bea31c42d38b4f0bce053408d802d08a213345088339006a2a6407580d5144a006c2f4880701d204ec07c80f1154628f4072861f0626318400384d10476029c1ba4003803a0d6c0d2822311fe000c27f84310c8e1b14221827b09821624035403f914e116447f867501321ac40fb803e804f19d41d98223003a28e42bb811b06b20ce41e7401b803a24041ad88ff093a000c18184ff0c8e02a40d086c5020e041405c8054803306fc3508087011201041df40118b3600e2000c001007224241d988ff0bb612743e4806d0446004451c85e70156043a008c001121200e42cd800f914a23fc104849d0f9201b42a7849b087a19d404d832f03ee16fa000c0390446234c4cf88cd0aee000418488df001d000600e890911fe000401c822311a6169c5c68a8307de2a54282803309f602dc0458c29051218c40a28b65169e15dc24580570b36335464888a50bea31c43208b0301862a64263809f0196039451e84730032305425d809b0db6068a007c8ff093a1f2403688a501da02ac24d843d0cea026c19785bf0856140c312400191fe12743e488a500fe00e4000803911fe12743e4806d114a01fc11189090766166c170800f00221e3404687c90156126c33a85d9007e0cbc0da81f70bce28e2008c03912120ecc03f82e1114a003c47f849d0f9201b40558675013606d42f3805c8003240432e84fd1212166c01380010f061e3443c808d003628a2000c039076613f400e8297114a088c0a083090296053429785770092166c14b87c90446021c04485d50a7e000400886b704b62b7c12a84d102f101260e284d1043e096412a40278072166c1d9801d034a13f432e88a5044603b424e88d3133e03cc2bb83a70296053418482d7144e279c0e288df0f1a17540468a290d621a2403b8049057a040c0138429060d006e29786b10aca006a007c0d7003a0a5c46980f3074e052c0a682d7144e07142ea8035009e003c0298944813723fc3e4822708ee17ca00cccc90bea31c405a80e5147a2a8c031880b131e03a463a840d013603e4198801901e105064528223147221d209ec513154603a407880f902771034472841482731934175412d85ae08d41bf4129815e1e9c243804b1451024651e8461012100e601c88fe8237052c0a681fa8203107c357818f061a034c26b40bd8d621bdc233409198ea263c031c9091992040201cc90b114e241c2a780390ade1974057849d0f4e1344076805b045e02f4025852f071a0c7443982e70b16111c08184d48073241c01c83e307be12743d38aca807300e408d8675120e018c09989090e620e6c09484370a5e02441c641298736240400e835b01da127433a854f114e11ac26d85b30b7e04a406b85cb020e140c096833710e6050c1fa852e826717940fc4063920e00e439a8731121210f4480801d06b613441cd849d0cea153c453846b0b6616fc09480d7020e140c2808447015604b4439852f0672018a096c0ed120211ac1718337028610a41fa8301061a23c40b44039920e00e41f183df093a1e9c3ca412b90fe0d642d341078f4e08bc322866506c9018e480801d06b61fbc297837f07ea102429681428073241c3d3849d023600e40468b8d15062c0c1c483ef09f6142c045890106ee229c00e843d142a0b74118890919920d6c08380630736219400086b10d120a7455b8a7f0352185410782850811018e480801d06b6127448387a705ba08c450a88df087a03b404686750a9e229c235883d00c6136c09480d70b9609145618503133a0cdc39c874f011e167c3ba86a2820f240400e835b11be10f4076849d019203342f48a8316060e241f784fb0a162d9432084cf06ee31c433a88a7120e11ac62f8c2900ae177c1cd803f1312136c2e581f50a36035c0928b4f011e22fc1dc88c107fa0de41828cd5182a041a048c52b0501023e48080910286023c18e41238cea209453485e701e500e648387a7011a229c235843d0936048c19786ab14fe0adc01c4123887a127433a854f114e05cc091814f14fd049e24e80ab05e60942080c5fb0ce203a420680f901e204041908cd511cd046e483811b07c60f7c24e87a71595048e27f84310c8a05442df41218bee25ec1ff411b893a046c48387a7028a0f2448485a7055e0b7208dc2e112110466399878d141d044e1c6869482171124339889e813f0c4c19980b48137026c199809e820f29f430f85bd089e201c074840d01f203c4551846d18ea238c2308b8d0a75005624e807318c21e9c565400782760fdc60f80068023004400a85fc820333a42a340f199ce151a075cc1f0b2103a6677846481bf16ac28640d5880e1fe2065c5870ff103161be86d0816b08a42c1409f8452319a04dc57518cd026607888fe812b17bc1f6407b86920262032c17111fd00b6327802c801f003c065404f809e241202dc88700b5015e22a8538809b) (ReplayFast.packedGroup 6 0xf442ee88bf14e631c42a188ab120a304c648803709ca2a6409c8c7509e628f4031898f0a36047c43d870910960d5a012c54311561e8c2b785ad015e165c2fb80250fd621444258811087618ac514830d007100ee2a188ab12161e8c2b783e90b5a02bc2cb85f7004a10b43f588511096204421d862b0bce024c01cc38d0f3206241cc4011801a22ac472890500321e8c2a7801102da00ec2c085790afe2174432838d025e0cb41cd830d02be059401c403b801a0f3447f4039920a124c2b988bb086a0272008c00d0a9e00bc45588e111be241400c89010ade22242d680af004a1fac0084037962a2a5431140279216088c484859b001a150c1a5802700721fbc16c82d710e601644b98449125604ac2dd88d308fe169c2788157006d00e6006842d074e179c46982430cea23fa016c46912161e8c33a8a5d14d2209446985e7061a0e74016403594d2209446986588067134452e852e805f21ac00683cd11fd00b62e98a16802324044fe830d1202241423580110026109432e83a9090e092c2e38248804f003409088fe804b19a42ac4023888e092a00cc90711ca0064484890b0766176a00cc019001a238446f88ff003b153c4558675079a1f2435f85f308ee179431b401991fe003400c85810799006600c88e51212241c482890b003a001a00fca69083d001e480816d12160034111859b0cea153c45383b311ca15c421e857f10ca16d400f86ab0d6202f41868007026600c40178108803f1f2421e8675114e242c55b8a7f081601dc1d18705048a179c028401d844619d4453856d0b5a14bc2bb847706b1006e27b890a8033003443583cd11fd004648287ad0221003e25b831911fd000e4d3811c8003242c00080031212007406e800f002223fa007c00312060064484800f003a00041ee8963003607340e384c28037007400080dd11fe1f2424e896307920b441d98661120206941ee80ef069e22941e288d309c6006c5488061003e219c3178255004a096401d87ad0a66055410f401f80da23fc10484cb088e0cbc21585af1399003e0018019003a000448480dd120e1e9c1e288d311fe007c0e485350002219c007401f803a000c00089031212037400c83c911fe12743e4806d120e13441ee80ef05a222941e288d309c606a40cd801f0bce102419c852f0412231c0da8987092e0c741c68688803f240c001801d0002242406e83dd01de24041a782d1120e1e9c23588ff093a138c0d4844509a21f2450b8a5907720bfc398874d00e206ec2f98117011e049a00dc00105a210b200cc001003a0f7448482d1003207340e384090cce241c3d3839d0c3223fa00cc0011206000c48482d1074e000400e8901069e03bc22283dd05a2241c3d3846b003e006447f801b07721d9c1ed87350d29006e480801d0336102401a85e7120e0004168834f01de0f7431086c30e6a04543b380e705fe055407f4019920e122448380190679000e001804311fd000e00d807f1206000448080e3003a0d3c0e08909088a0b441ee88a7078a258c1e488d30a9e23fc24e867514d2008c1d980270cc2292c41c8459036a1adc00140238cea12742a7800107ba241c3d3846b003e06a401187eb04c226cc310836f036a18d42ff82ce8047153c33a89d308ee0054523839b0a5e040200dc00107ba242400d82230ab5006e000890307ba242403f8901003a038c1a781c1088a241c00f846b0f4e229c096854f11fe127433a84d1003608c439a82dc803706a43d3800105a20074480834f0572169c1d082ff01020fe43988155148e10fc0734019873a1882000c0011205005645380a280030e940004011914a153c33a856f0156126c06040078cea088c19d847706b214fa000c06f1216000400388e511fe127418484fd0a5e11dc032400791fe141454a8641171a2a0c581800714e62d3c0de400791fe00041ef88e5093a001c60a87ad0a65001e47f8505152a2a0c1f7803309f62c0c062848b171a022c22a859d007217d4638800718c20494484859b19aa00041ef8c9111ca127400a80e5147a11cc3e4849b00da33242f4813c800f23fc00083df11ca12743d38aca800300e411185f518e22a0c1f78a9511fe141401984fb091619045c6801d00021d2c48483b3000e0044580844b018a022c22a85db00322d9464880b314e6167400d8a391992046c5a78339005a14bc54c84d1004603ac6308c1501aa187c3268a2501ca024200dc03f11a623fc0088b01171a190401c89090766176c00e80010032001c057874b0082324447f8505152a2a0c1f7803309f60314245808b08aa0ecc2ed8b65016629cc2ce85f518e231840928cc9144a166c66a801b15322d3c25c401b91fe13f400d403f91fe141454a8a8307de00cc27d8011160203142458b8d01161154320803912120ecc2ed8b65016629cc2ce801d00020064648859b19aa112c00380af0e96088c2fa8c710aee169c5a7811b005a0ce454c80eb01aa332401f4041815e197424e87a700961344094822f071a1e6417384e109ce157c223401b81d6006a01fca250037332464885f518e223fc076849d0f920c2403688df0226318430f80e5147a018c551898f101631d407484610276193407c8c15012e03c2008c8ff000224240038039114e153c33a856f004e21cc2c6843d0b7d001e47f800112122404008801d06b6))) (q (ReplayFast.packedGroup 6 0x179c0a48905056a001419a80150b0215fc2bc8019120e08b447a846310b20dd200cc01706f61a0400c800d002a16042b780131216002c2a788a70006020c0038231118602841558687120e24240a4800502da1a0409a84630b6a009c2eb89208033118c197839b004e14bc17e80b10052234c08640178006001c485800b11861a1c4838149120a1a441cd84d111fd0056485800b028a00342a780130006020c00382311186028415586870bce0cd415a8149120a003c00888a7029a052c484800511ba23ec21f80450812289c0d7813103520dec00a832f004209cc161827111a620ca00ac12b05fa11fc46983ba801f05142a789070bce1cac46881dd03aa003c47489850429004e33a88fe8023242c00581450006001c4618687120e020c006854f0462028415585e71212052448282b5000a008c0db83c507fa0ee4008867511fd004600789ad04ce11fc185856313a620b40588119004223ec1cd84d111fd003e48381450bce1cac46881dd110223a4247400b92162424001800f120e0034041869f000a05b40b08449002203cc2a788a70026000c0058909024623fa009c41f006623fa008c2cb07c9003e0058003010600140b681610892127c07089df001a1a7c484890b06be229c20180f30a9e007c47f400b8006020c00289df00222422003c3a5000e003400c400792160034455800502da000c0418145030623fc34f810b00561f243c88074800b2404006804311fd000e1d280070036242c4848003000a002c480835b007a05b40c683b3034a0aa4111801700ce2844266810900be0132005c00d008623fa002c8ff001a19d4325800e80070054480801b121624241d98003001a23fc002800b0026176a00ac90b1212001c1ad801b07660694177800d0446166c453854f005a005400988df11c2004447f867509a200d400e846f002e1a1402c868f0a5e00bc2d3869f11a6107a017c0170d0a0d6c01e816d034a0aa40a6811b02ae1334014841103de01a412b401580362424001800d11fe1344007846f0f461dbc3988015018d00b600d89091216001c1ad83b3034a0bbc001800d005a004c008800b11fd00b62b7847b13fa02b4297401192160f240a285a7046a1a14008402b9216051434f815d13be01e40f340278b020a1c1cd401b91fe241c00688a7079a029c2bf81128023242c0a283c9090208dc2d3400f879a1f242f940058ade0012005c67500b615bc453854f015e00cc52e80ed0582002c302877f071a0b9c02380a5118e11a45348471092a2334283400b914e15bc2688a5d14510016453803310d9000e485800305a22422001c0070006002c4858223000a0364484890b07ba0d1c15684c2801700144858907001e2404071800703820f741a7833d001a24244598901025a0634342861d11fe0ce4005857910d61e9c540400f801a15bc1e688fe80170f2c2e7400592160f7400680051202038c0058145030608e450184b711fe11243e4843d002222ac145886b0d59002e0068018800b003402188fe8007000c4838005121213dc485400592120014001890b05a2001c0e08347120e069401583b300c2073a002c00d0031000e484890b07ba001c0028145001e009c48583dd05a200140a282390006003400d88ff10d6218c09083c90912002a013c901031a038c0968548801f242c1ee82d1000a051411c80030f46001c006832d0306240447f843d11be2384055825110c621ac42f801b0da61b74384836306f61d742694005800a000c47f800d0cea1344003890b05a20f742a7812d001e229c435886711ba29742dd802d083e10fc46985cf05720aec1a0818d06ea17c2007c90b07ba0f5c07a80f7057600ba002c003001a23fc46f88e10039000e48582d10f460f74001814504721dbc47f4003800e242c01387330e62003400780050ad2000c47f402f921604b416883dd078a0f5c07b82b88007000c45580da800b1ccc39882d1068e0f74480818d02da00f407186d71156057c0a6848d0cda00140cd840913fe0ce421f8466804f1e8c3ca808512160b44003834707ba003445680270f461e5414e80af090d009e480818d02da00f407186d702be0534246866d053a00140cd861d13fe0ce421f84a308cd0096229853680470f7407e85410dad006647f8019079a1f242f285f2803322ac47f8675104a10f42ef864b1311001e47f8905000e14f2008c8ff0f921a2a003c0130022001c48280190f462424471890b028a0f242d382af046e08d401180d11209008e4808a11065a1102009c3e312150046003890500321e8c48488e511c6237c470890b028a0f242d382af046e088c11a832d0d3e1204480842307d2033c23484891356011c009400b8f4611ac24e84250cba08b40114007800e0ddc47f400798e20044006890f005e304c58a864116ca002c4718b8d0a96238446f88e5120a00646648c91004a2d3c0068b150022243c4828909003200bc47288df00762c0c1e885dd1202166c66a85f518e2033406485e9115619ec609864116ca002c4718b8d0a96332464884010442022c2b588bf14e609bc06a8a25100e03a420680f901e22a8c51e85bd0626250c3268c291532009c27285810c46001c54b402598be009458183d1169e1774200850b117e022c539856b00e6037c512803710ca04bc1cd84d111fd00de3208b15121e) (q (ReplayFast.packedGroup 4 0x1404183f3006602fc04a807b03a6038c168833f067a02ec56c837103d604dc14a4013801e241c00680030012242400882e1001623fc2be88dd114e238c07684b5027e00cc32b834d0ca621dc276830e8023242c001800702922412007c0090afa242c003800311c6229c48483b30d0e074c4618079073d002e33780099216001c0028003010600340a48231120a242400585e7028a053446186870142241c15588a70a9e00440098015118a002400a800d0006020c4858007056a0524482800b11861a1c11880a10556004c0078145114e05340a585e7121200140b6812b05fa11fc469835d07760fa401880e1134a042421f807c8013005c3c387330e621d14004839b148e10fc0228a2706ba064c31a841f02ce14bc06986e8802f00541dc80130022242c00581450006001c4618687010600342a788a7046202841558149120a006400b837b032a16dc42c81ad065e04d42da815101f5006600a800d0006020c4858007056a0524482800b11861a1c11880a10556004c00781450a9e241c0a685e71212001446e88fb087e01142048a27035e04c41ae81a913a6064c1bd847f065e1dc41344015802a23fc003890b0016000c4618687120e1ccc006873107360f3200ac0131216002c0a2854f0006020c0038231118602841558687120e) (ReplayFast.packedGroup 1 0x4818001000600141ef890a800b000c485823111fe003c48380130e621ccc00680090afa229c0058003000e238c48480110a9e16ec01282b51216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4089008008400008080002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4089008008400008080002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4089008008400008080002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 175, 183, 202, 207, 219, 228, 231, 235, 242] 0x4089008008400008080002000000000000000008000000810000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

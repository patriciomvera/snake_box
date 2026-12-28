import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb956b236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a815) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1a432845) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10813f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e871) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x130830))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb355f2bc)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1d239c728e3)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3a472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109153) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107147) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a177) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc568ab)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x20220438861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758730c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10218428821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x16228448889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba56d236)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x10d1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d432835) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c668cb)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x15a29451825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10615f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2022043c871) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642a819) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e25449883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5602c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da334658c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc4d82302)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x109159) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa25449815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c147) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8569236)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec578ab)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc8589310)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434851) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb1d5c2b6)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1dd)) (.fork (leaf 0xf21d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c668cb)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10a13d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc658523e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd219c32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x123816))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6584b)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4581300)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b897)) (.fork (leaf 0x108a0f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc7d8830e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5589b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbbd702de)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x115195) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21e42c855) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x105153) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 2 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104147) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc758723e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21842c855) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c4f89b)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f42e83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021c437851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8d6a236)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c2d68665813a098a331c6f1138e1b2a329c75d16ea1d5a328c66315920384327c109021614d2326cb310f7519265458a7d0af1191e567826d163a09a2322c09d153a2b3a321cad1125e101449946419592108c04380d88c7f0f4c1e88526886310c44bd463d875a0ecc29a463b9eba3db22eec5dd1b7518e62ee8db88c4b17746db461f8bba36d230cc5dd1b65169e2d38cd28c2f169c66846158b4e333a309c5a7199918462d38cca8b7716ec662460f8b76330a306c5bb1981182e2dd8cbe8c1316ec65e45bf8b7e329a303c5bf194918162df8ca28c0716fc65046018b7e327a2ecc5d9188917fe2ec8c428bfb176462045fb8bb230fa183c3071845171e2e38c128bf3171c60845d38ba630122dec5d3180516de5fa85b70b7a2f9a2fbc5b717c50cce562833286632b141984161958a0582050cac5014117d64bb8b9712f517ce5698a99110627f22f8c35509f917be4cc89748bd71d745b2875a8bd31bac3ad45e78ec21b6439545e58d7a1afc57145e38a7e196c32a45df82022b2a2eecdaf000236c22ebc08700fd17160db872c8b870dfc02e83868b7f326c2a08c9c8b7732e465d815f8dee1be4567815f15a516c66548b151955169e66385451991002e625800b0b82176464085a7186a311462b800b1906317c63445a798e231bc6158b071859002e2ee85df0bb2311c2e08c390bae30a42e38c190b8a16c42dd85bf0b86169c0058f6b1ed22ea2005c00b176d169e2d38bc48b87170c5e745bf8b7e2f722ddc5bb17d916c62d88bfc8b8b171460545df98b6312a2eecc5f18d916de2db8bd10a7a2f4a2dbc5b717a9176661d85431879170618385d7184d0c1e2ec85dd0b8216f42db8bf717f22fc45f28be717c22f541838bd28bbb174c60345d98b8e30522ebc5d70ba6171460445d78b8e305a2e9cbff000630022e3cc0d0a7e303a2e2c5b10b822fea2d8c5bb0b622faa2ddc5bf0b762f6a2dfc5c30b7e2f322e1c5c30b8a3da47b38ba68b8b002c5da45c38b4e2f0a2e0c5b10b7a2fa22d8c5bb0b622f622ddc5bf0b762f2a2dfc5bf0b823d9c7b28ba48b83002c5d945bf8b4e2f022dec5b10b6e2f5a2d8c5bb0b622f222ddc5bb0b7a3d947b18ba28b7b002c5d845bb8b4e2efa2dbc5b1178e16dc2dd8f611ebe2e7a2ddc00b175916de2d38bba8b6316c42db8f631ec22e822dbc00b175d16c65de85a7958a2ee2005cac1175500260048b5d001516060048b5b001515860048b590015156e0048b570015152e0048b490015001e0048b35001500160028af3000d15160028af1000d150e0028aef000d000e0028aed000d00060008aeb000515060008ae9000514fe0008ae7000514f60008ae5000514e65638ac315bd14d65628ac115b914a65618ac715b5149e5608ac515b1149655e800a8a2f2ae400544ef956e002a273cab500151396557800a8957292c0054473936e002a237c9b5001511164d9800a888726c40054441935e002a21fc899000d10f644b80068877225400344359126001a202c891000d0fd6447800687e7223400343ed9116001a1eec889000d0f66429800287af212c00543d59092002a1e7c84700150f36384800687771c1c00343b98e0a001a1dbc6ff000d0e7637e800687331bec003437b8d92000a1bbc6c500050dce361800286db1a34003436b8d16001a1b4c687000d0d463428006869f1a0c003434d8d02001a1a5c65100050d263268002868f192400343458c8e001a1a1c645000d0d063218006867f190400343398c7e001a19bc63d000d0cd631d8006864718e4003430b8c32000a184c61700050c1e3098002860b001c30880048607001c30780048603001c306800485ff001c305800485f7001c304800485f3001c303800485ef000c302800085e7000c301800085e3000c300800085df000c2ff800084b7000c2fe800084af000c2fd8000847300242fc800a846700242fb800a846300242fa800a845b00242f8800a845300242f7800a844f17a400442258b8e0022111c5c3001107be2e0800883db16f400441eb8a8600220f4c5410011074629f8008836b110c00441b3887a00220d8c351000906a61a7800483470d3400241a1869600120bbc349000905d61a3800482e70d140024171868600120b7c341000905b619f800482d70c2c0004169861200020b3c30500010596181800082630c04000412f85fe0002096c2fb001104ae17b8008825305dc002412782ea001207bc173000903960b88004819305bc00240c182da001205bc16b000902d60b480048167059c00240b182ca0012057c12d000102b609480008157049c00040a9816e0012053c0b3000902960588004812b02bc002407d815a001203dc0ab000901e6054800480ef029c0024075814a0012039c07b000101c603c800080df01dc000406b80ea0002034c0730001019e038800080cb01bc000406380d60012030c0690009017e033800480bb0194002405b80c6001202cc0610009015e02f800480630174002402f80620002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10a42fa4a7782b620d45674a7194ee29c457144f389f62d042794a958d0e25ea546c31f0b3a121a545c953129e2b8a346c68d15ad2a1e18d84c309152a1656480e115ee037253fc31f0b16121a53acacf04e209aa10fc221043e149a531c67b0d5d1ede3db8ad68c371bd43a945c1829222822dfcacd02920b0c0dd45bb8826255c56845b188a2142424344b5896a2b4a2d3c53d0c350c1e56786ed0fc61f5a005c5b114c6169c2dd85c7196e16fc0058c4b060e314c62f8c668017317c2e08c6918fe002c64c4a63831633822d8ccf519e6298c67185b119c9298e2e38cb30c1e185c303c18b19bd171e3038a630bfa31fc2e385c118d5298e64a85fd18f231bc6388c93190e2c3c64245fd8b8e317c63345d38b6e313a2e3c5b7060e31522dbc5fd14c629d42e385d314a616da53aca311841298e4ed8c3094a72fbc31b8bf0949f36840038da2949737740028dde946f37ac4558dec933f3a844cf8e9e8f4f3c042868f028b1f1e9c796858f1e551e9e3d38ad68bff3d342c08f4e8bb33d540048f568b830c1c62c85d913b6170461a43078bfe28dc5188306946f276c6194a3198362b240498c1c831733540c58cd50e2e335a0c5cacd19ae062c56a4a2f9b9e22146e84a2b84ea093c501c08b1591098e1318ace93f714a4453897493d7112436f49e1959e1bd441a87da8533356414c8d5a93b730ac04f8c2c93b3386c7178e311c42388c70a8b451c19275e29c89d38a8614d24e8c6eb0eb1273e77284d71dcd1f3e0af809f0f9e098a1a3c75707320d1c29c49cb926a2b421ccc75307321d5a4dcc3cb078214d24dbc8430dde1d4a28fc51f0b8526d6567815511dd26ce52f8ad684db09b456749b180ea01e412645f195aa14b42f845778aee2b5a4d7cacb135b20ec3574997959a061c28981bc8e4f1c9c566499584e209cc13b8535077a243c570498f840608142934979870e170c2478487035225e24c2ca79137629a24bcc0e50a6925ce41482c7159925c60b7853492df140c2878ae092d320844128ac9159a010c06d495995c20b6c1388268926f220c4a5492f95aa144c0c184f492572c0c128492184e60504129491f8c9e14d401f80e28b2f165c13b824e922b056c131491385960372487c503077e0e1a486c20500fd242e2858453090d11ce26184c50a690f5e23983d70a2e2b8a484c0c3018a149a47fc46908ce149a282c5050a222b8247ccad112662e2c49a48f595961acc1a786ae91e718f41c048f1925e2b42381c94b0e06250a477c27304d523a61318269016a234e13a8534918b20a45648423117f024406c48bb85720b2c40848b99dca284c77348b792d225b429c47718ee22b8a450c24d15fe0942286c50d15a91c160a1870491332b5427d8b4309e9225e26281430919225625d8b1b0969224e4cb89a115c5224622b84f4851335641448d5a911f391448d8e46911b1c4c3cf88109117228c2944889914625da3d3cf2b1e5a1e9c53f8ad0910f20dc3cb8814910325944af853890e3343c692486f9ab209e46ad48698e1a1a92432c94b16d22512082c10515952176387881890af2b5422e852d1019215649b8ad090a719dc350485188a21bfa427cad508ba2136297880c9097252c5b5894890931374570484794022e3c50248458e2620e636986ca905b2b542798b4d09ed20362798ad490173c542ad8f16820f2b2c17081068e070da43814809913e25f2403cee51dce286450d8538900b220c54c894290032b2c3ffc2e9020d1ff60838aca8ff714e443389368cfb2674350410195962c14080409f813e19f456547f99c86395a3f8ceab0a963ab23f0cf370fc11fae5a385788fbb1f7456747e788a215ca3bcc7791e811f863bc8f3e8fa328345058ae28f73112c3a347b78af62cb42b847b594062b4a3d9c6b516c21ada3d8cad313fe2e74501477d95321df23d7c7890d951d1e56b85ad0dfd14ee552874682c714ec0b147ad8e1e20c43b1875a8f571d8c3b38ae28f533b942638ee68f4f3cac2cf8f2c8f3b23ac5b288e88efb220c4a147799e76158479e47778f421e7c294474f8d2a297a3a3c6f50fa51d0e56786c9153a1b3c3ec839d0a711d063ce879b0a511cfe44f86fa8e7b26644a447378ea62de43aa473591e223cc57143338666221c569473386d614e238fcacd0e4a2de43914709951e2a5c571470790f62382382c48b1676123237fcad7040e1bfa381c43f0a7109fe6ac827f1ab51c060ae852f03b5190e3218ad08dff16342bc46fd95a61a542f946fb933225fa37cc83b102519fe3cb8ad68b9315842e4409f813e19fc56746f788a2115c2f98ad68aeb15d456b40a1959e19fc05046e3889213e2370c35706a6149a36fc487091e039426185348d030d6c34046d5959a188c3b2872c8d9f250c1f989468d932b3c54e87d28d8f057425846c595ae1e3c361ca7d14c11afe567815104d91af656482b9010a0372358c7770efa1a12352c6f10ea51a8e43f89428d4325245c889468d3f2a644a1469d801228fc54a8abe8d3723945c788e88d3329f454083fe8d2f2b2404882b901b91a564e289c70a511a4e47a88ef0a711a4654c8ad68d1f1174346c5ad0ae11a2e4ca899b15c51a262d78aab159d1a164a886848d0f26244c18ae28c87190c499868592aa14e2341c7570ca62b4c22e853109f91a061ac85268ccf)) (q (ReplayFast.packedGroup 6 0x2efe6c085dc977b355c6b54bbb9aaa35aa5dccd571ad92ede6968d3e8017002c68e4bb58016346a2dbcbb50b6e31425dacc4d18c917667a285d88c2f3d0c2ec460f9e8a3d22303cf431e91171e2e38d048bf3171c681400b8b8e002c68345d38bf233b22e3cbb50c0e185c30785d30b8e32d25dac5f919e12ece2fc8cee8bb33d1c2ec47799e721de22c7cf290b1d2ec6793858e95ef3c9457b4baf9e462bda3d3ceff0f4d2eb677e87a694a73bec5294a319df2294a4edcef71461267e74e89da8c733a6c31c47f19d321fc44cf8ea48fe31fc47584bab9cba2ea67248ba79c722e967128adb9c1e292e5178dfa8c3f372c30f46159b921852309cdc70c2528de6e1860c945f186451b8a4b1b8228bc6e94a4b9496378251bca371bdd17766c885dc8c17363c30546039b1a180a527cd890bf518665d18619149e361c56d8d96949f293c6d24ba39ae22e866ae8b9f9a8e2e566988b939a462e3e686861199f218260c58ce68c03322c2fb418b9016062c3088609195a3224300418b83163362405cc730c77313463045bd97c216f22ffcbdf0b79176631d85d90bfe3d4a2ecc5d91eb518ee31d880b0bfe3d42405c5d91eb11e9e4058f130f4e3c22405c80b1e39294e5298f110f4e3c1a529c80b1e3528c65188f0f0f4e3c12518c80b1e31276e4ed899f1d51276e3f88eb48c7318e44cf8ea68c731fc475946258c4a267c75146258fe23aba30fc61f0c4a28bc6ed4625949637a230fca371bed185630a861f145e376230fca4b1bcd185651b8df48c27184c30a8a2f1bad18565258de48c2728dc6f9460d8c1a184c5178dd48c27292c6f1460d946e37c22eec5dd0c1a2b6c6cf460d949e36b2305c6390c162b6c6ce460b949e36aa301c6250c062b6c6cd4603949e36a22fdc61f0bf62b6c6cc45fb949e369a2fcc5f90c2a174c658860c8bf3062c66e45f78bee184c3058603195d17de0c58cda8b7b17ec4ed8a310bf216f42fb8a52971b01145644b8b9e1614c47864b8793861b5c3c786ca932b3a5474989951d26109474a499593162b424b8c27513290c3600083870b8625c4186477192a6253c3b8868494cb16342d08a648b5f16b42d7893715a523a64748ace921b14fc04e890c826715040c781570265216600088a710fa216232ac53f0cb2195232ec53f0cba19524e8c76113a101fe29f808500fd2ade41d880e950329ec5408a7d156e123a5bcc541089e04f409949858a7e02ec04e807e925709cc0a0892b124120e62a088388e0b131438248ef930a2b5a0a8cacf02a223ba55fc001062a11341864a9f95322b4c54e8a9f0d8e2b3a37bc4490ded00260048abe8bcf179c566435d86ba17ba5b7cad714f6270453046638a82198a347c68f15ad2db63b781f5190e321435d8adf02362b22279c4f315a906fe3c585e2837b2b340de8b11037d040608081048173150c05c45798af22b5a2b8c57115ad15ee2bd8ad6896312c456947db8fb62b3a3ebc7d7159d1f663ec8ace8fab1f54567472d8e5a2b321ffc3ff15a12ac60008858949b156c52649ff93fe2b4a503ca0715a528065008ad2940b1584558489b800a226a4fec9fd15a517865028ad28b0316042f049a181ba2b2249ac93515a124c64988ad08d3b268434e416182be05825b2c001061924ce4998ad08c97000c3254b5d8a8204ca1fec3fd15a110062008ad08807100c5684407880e2b42223c54b088d1c2e2a2870a96b714fc03f40d781ae2b22070c0e11591036606c8ac881b7036c56440df81be2b225acc53d006512ce2598ad2897712ec56944b989722b4a25bc4b715a505e62a281788387070c5664b57837a2b32036c00300d906e60dc8acc969f06fc56641c183822b3227dc4fb15a913d627a8ad489f313e456a44f789ee2b52365c5410d95099e1338ace84d309a4567426584ca2b3a17ec00705f909ae1358ace89fb13f456a47298e522b32391c72315991cae3958acc8e4b1c945664a6794ce2b5a5a4c009157d297e52f8ad6968f29a456b46b794ca2b5a35aca6115ad03fe07f8aca81fb03f456545738ae62b5a359c6b515951abe29f86548c0b1abc56545fd8d6e2b2a2f6c6b31595133600485ec899313242668ae08ba718142fe8c8f1922321c6428c5f159204446378c7518c6174c62545fd8bfa317c63185d318952d0e1008b3b85c20ac259ace6f110239c2598c81116fa20520ddc1bb15992c6e1af83610a4d2c5656b8a9b0f2e26ca34fc32d06561a7c5694b0f91061a7a586c975172a25ea585cad5148a13e2583cd090ed2342a581c4550a4d1c0603180570e01040e0818aca8bd31d842f4496b8ca60e643b2853892cf259c4b58ae295f3018429a4a5394a62fca2c7c58f1e612bde2c78f2e8bfb17f463d4a319462307a4edc9db185d2bce020806307012bc613a82730a6a0c6c4ca838695df093c58b825295db0514094825095d738841da8e2295d335643f48d5a95cf39bc4ab8e7095cb0dfc0ba838095bf1dd40fd853915bb001429a4adb9b2a20fc6c94ad99ace35a46ac8d5b1a9a2ccc6a24ac79c4223dc71147d38fa62b3a562cac901b22c2406b4ac39316261c1aa837e958320ec4074abd90422042522c8ab12e914c6522853115a52aee0ae84b895730e1c57b8382956f0c7c5684ab5959e09ac13184b900f211ca557cad508c22ab629784f28853) (q (ReplayFast.packedGroup 6 0xcac5b24cfd80762d6267dc1b119f3106429a4cf58ec21bac3aa43f587ea27f2679c57f0af933c656a818719df142c27a4ced824e14d2675c7610dd217aa674c67b0fbd339e2d6857c99c32b343b086d90bce2d7c3964cdf8ec214e266ec9431916252c1b4853899b72a7466cc67b1285335e7768eef0f523b4c76c485b90b62ac266ac091196d334e6ac87ed1ab533462c985c88b6f317c2db4ccf8bfe01142de4ccd9c0238523bdcd090ef6342a665cee514523b9a02cc9a100b203620f2cd0903ca342a1b6c36d159d332634288650d4221e43388538998f19dc29443bb8dd617841dd875a967b2b4c25a8b3d097133164aa8671128d330e7638ed899831fbc29c4ca18c361bd46504cbf9a121dd46854cbd9a5e34da65dcacf0dd21d6c1dc87dc99732b3c37487db07721d6a65bc147049532d62c6857c996735643f78d5a916f39bc45b8e7099630da41a6893290bf051c246439d8fb20e743e9421790be2ac2106c215042e149a105c20b041a149a657c09b017132b6684876f1a15329e54c85b315a50db6339894706da1f6263fc4c118fd32964a5836912850ad615e82b515c1328e32780da8dcb1b94366c6cd0d95328619b875a993f18d45654c47959e1f8c6234c9d990e321408d81210a69326e365852899331c5c5664c979cce39ea040c08116b5325673d8e8a992719e42944c9185fe0be419c8346991f36f41908dbe991b14b427e432d865a2d92645c875129610ec4754c8999061a144a34c8396d619cc63543418e4a0d043954c818b7614d263fc4bf15c131f63f2853898f7057c2584c798e1a1c442944c779a6e3532591cb2315a931d632d86ae98e72b542978c5898db0da433985af159d1cce565867b128e1b3c39986b29273197c49c4c699596269c6344c6b8d0a14e443a894a98d32b2c33d86350c09319e56786e90fc61f6a3fdc3cd076e1f6a321cad10c861a1432f87fa98cb2b540c38c6395aa142c44c4c6195ae083c62ec5910ae5315e62b8ad498b719dc3574c5995aa064c4064c57832614dc40645018a46140427e4c55959e1bd433d8aa50fa5314e18a8526920324144808ae28cdf19bc5674c5190422172627c53109ed3136289804306fd2c661338b1904d131262948c3d0b4d311e37687da988b208460fc70f10352c4e2c58c1e83872b345ab8b130385048e092812315c1310e38e8187101d31064078b7b102930fe5668513028e30fc0c481ba987f2b342898147062a30e40dd4c3d8e361c642944c3b8e3a13d261cc1830a4d30de51e87670ead30d647a85ed068a3092423c84715a530ce16f82b09863238447283ed068d30be38a87130a51188631085a6889b113c226852682f704ec0bd8b5c985b0e0459c838498572b4432d8a8917e5147e2e1851f146a2b32614c71310712fce568886d17e52dde4de89bf0a5120660c9817f159a208438b88188cdf19bc3f287dd16ee1f6260ec9bd1839167e2cf858b0d6d309e293898f026530965078a110a71308e41f82df1029308656681e1008206f260fc59f0d6930764318858964713d459184fc9607114c58148bf95920b0c45f4c1b85b20bac5704c1986262d9260bcad70b22084c2bb4c1595a2164404483fe982720dc5674c11843a086c2934c0f95920b0c04280d8981b00ec6004317862e2d92605c83f05be203a604c833103a2052167c2bb059e2052603c3150a4e04f422d821b02ae2d72602c46508c6149a58fcacd0a36051c0dc8b1f037507760ee81e10a69300e04883fe98030c7c28d837e912b22545694bff959a0b0c09d81ba912314244484bfd807206545ac4bfb81222b424e0c9c1138614a25fcc9c117ef21ec5584425931610945684bf59316261c564851300860e025f9cad1130e23c25f8c70f1042205a5f7c71b101d2fb614b824897d7142456a84490be12fa656480e11602036a5f3c50906aa13e25f2c08d13412f8e7628ed68c4b3aec74b8624975739cc7424ba9932639925d3ce4b1cc92e967258e5e9747389c71d4ba18bf638425cfcdfd1c21293e6fe8e16946f293c51b4b959abe35ca5c9cd5f1af12e3e3d78d4895bf34cc6a44adb9a66353a308c6111a49062e0c58d00956733a46804a4b831633ea517cce919f5275e4eb8bab1ce9275e4c98ba91cc1264e4c98ba71c99264e30c8ba51c7918663068adb1c5118362fd8a4b1c2517ee4c985fb0c1a18646e24993945e37fa2fdc9590bf62e8c6c54959908a2e846ba484590162e7c6b0480b8f5e2e546a547af8f5e2e4c69a47af8c222e3c69347a7965a1624567858312b1184630486111a2118260c5860919f9175e29f80130c7e175a0c5c601031633aa219c19302fe065c55e8acc8067003c006853d00a21b8401943cb935210ca1e0c3cb11fa241c1e089d68c771dbc0fa8ade8bef1c6c41d880e8bb71c644df85410de21b5c3d744398a82270c3cf884485eb2acc4c940a385ea028a20ec43908390cee21c833a83ff176c0ff45b78b6e31d42fb880b191918062db86010c7631da2c7c7a70b1d2eb65d6858e97631e9c5d84be1975a2ec25efcee31de52f767708ef297b73b8c7784bd99dc23bc25ebcec11da12f567608ece97a73a3c4cf4bd19cda3a025e7ce6b1d012f367368e7e979739ac73f4bc99c8639625e3ce1d1c652f1670f8e329787387c71a4bc18c3e38222eecd7f0bb9) (ReplayFast.packedGroup 6 0x170c564803f070a07a400386871126291c41e800914b6310270bc4e30bea109456485c30d3214d2709cad112ae2152708cacf0a9a15a46f28ac89c1f1e5c54d8a6a9c1337a45664d7596ba064453b8d749bef010c0dd4df585e615046f848f386aa23ca6f9c3210b61379609b82731141376e01f8d469baf24d4190813f090d373609f824a9b8b2d7424a848c8d93000c29c469982ee068c55c412b825613ac27685091b8a17542a685630aae15a42b38699025613ac27685091b8a17542a685690d9200fc56446c99592108c36484231b9a108c00e801b0c9e37942a08b310f4237c26e6cacb133a2c341c080611bca3772364cacd157a37cc4cc8b0c8d3337d456484231bb61a646e68df70d9204dc5ae4dcd8a6a375c0bb81710362123c6e684b49bb7376c29a81a31b6626645864dff863e25e26fec87f156137ee53d8a6a9bef04e453f4df58a821e846f84df38f1a2b345798dc7166137c62f789991bdf22a44fd412b8a1237142ea85cb0ba215342b185570ad204ac45585ee9bdb35e440b8797160b2b3c1358b0504cd376e09b8b5d016a093255ec13b14eb0b0c125412b82562b340c184f8883b108c626441b827e121a1f5cac9007e108c06f42d3807e0b462118db8825737ac095878d157904ae0958829049602b427c412b8256060c27c412b89f22cc43cb8acf0e1e204c41f8a5b015e02b40958d7904c6092c1128273013e37b45988a5b1bde0074001870f0472376c53a83eb14fe0b445c682d316e210743b0888108350fae1e383ea9bdf2b842078999128d37b629a84131332251a6f5c71709f10fae1c083eb070537a63c688211661379e165824a94eb0f1c211803f070104ae3c68797159e29d4138812b049d379641480d7007e2b220f4c1b503d22b826f1c83f05d235d66ba8c409bc3290c2f94ddf933224da6eec70f0df1376e4cc8b0c9bb300fc29a4dd7815614d40bb81b10d9212226eac14d1b962b3a364c0ab02be29ec3c68dc914d626ec5698a7702b61b24567867917de27026e9c83517dd372654e8a991b9137464dd8dcf953229aa6e6c9bb1b81372e41a8bf09b932b4c0c88ace9b8f20844128b569b8b02445644dc3826e052c5ae414f829e060c5ae40778bbe01dc07e4dc1953229aa6dfce0d1c5638b45638df9173d36f621d85389b772b5c65386b683f7036403e80da83eb342468581f503f614d234cc31f0d3136e618f850906fd36de0dd80c116ad36d612580c9049d36ce18c83869b6318d42f64daf821a043c5704dad836214d26d5c83b18891f9e56b858b0fcd36a62848a8c8e9f2b5c54d874e982f2b5c6d48469182e23fa6d4cad70b2215e42bd82110c7d305e31f8c168c0316dc3008d0f18dd369e2c68ce69af320fc41a826a870b0df45a08384999f16441ff4ca9934625d25e9c1011a8e2eb621289a912fd292e2a285388c232e2c67b8ac9199e317c52588711a3a18422ffc5ff175926564ca8bd28c4b32a44ca862493b717fc4ed47f1932a1fc25d9cb8b176528de6478a368bf72e2c64785bd0bf6385a309cc8f0c2521165c585bd108a35e230acc8f0c292f066478bc08bf32e2c2fc45d39716174a0c5c5bd1716062a2e3cb8b0b8d264e2de8c8f1716264c72f460d9716323c2de860c974316f45c58c8f17412e3e5c585bd171d202e5c585bd101518662de8b8b191e186471d4da58b7a2e2c5254959971616f44ac4d738b7a2e2c4228d729a9f2e2c2de86108c132e2c2de86088c032e2c2de86008b6f2e2c2de85b68f5f2e2c2de87af1a9d2ede0058bb697532e2c64785bd17512f862ff8be08b1f17fc2c74bb18bfe2ec2529c5ff14a528c62ff8a3097af32a45eb4bd599522f5231cc9950c71267e4ca8e91133d368e6548ebc9b4332a475f419182b62d7202dc1bb00b607020c6c18d0322149a6cfcad31b3b05741354d9b88922b4a6ccc717159a061c56a4d978332066c2934b2589f22c9427e47f790de359a3f9c7f70fe614e26cacacd0576061c0dd4af581be2bd44d0421790fa085a5c4c931171224ca6c9c1770a692dc6566872d16e21c9a58fcacd00860b0c58f4d919c420f047114d8f807203626c6c0391859362e31a8a4311c1362641f8835159e081c3234d879ab20a5c6ad432f865e252a6c0cad1012216741fe4d7f95ae1e5c54e8a5e9aeb1e5c5674d718ce62512443c797110e20dc5bd880e8ebb20ec3ae434f92aa0d3c4a34d6d8b7a2e2c3048b0710e135ae289818716a313d45a884f69ac310944be4d5f870235761d783b115c1355e4cc89809aab024404988f09a9722946a4c98712ed351e56480db15fe037a69fcad50a2605fc27c4253811609d41294d35828e34d245fcac90086108c45f4cd58b3a335269ac0430a360712699c5ff1dbe335c5ef8bb1146234c63bc8baf0fc234c25bfc7d516fe1f4a693ca1309a62b4a5dac0911591002e5c58bb51a6633dc6558d27001534ce2fc800a995707946714ca995aa3adc22b8eb8971732a40a48caa8bff2e2c56a45bd8b7a2e342ff4d319e961762693c5d30b8d349633a86ae9a47061c29684fe8c4318bc3104d1d960e339268dc52d096100de56680370a1628a60a381ba944f28a451385389a23107c2138ae09a1f321c0888c8487eb0fd42f04d0d80a2341a202c40507ba252a683c03716b1341635983350c09340e4418a089a03)))) (q (q (ReplayFast.packedGroup 6 0x32ba469c27311a537d656480430586035a6f7cac9017e1a5a6ebc0b904ea2b3a6eac4b102e612e26e7c6eb14861d545be87589b931d84374875a8a7714ec5674dc58cf21aba6e0c3d106260d4c6804d75959202fc07a8be89ad3066c006835b007229126a5c50906360d6c5fdc03906fd2dd63bb880e969f167418e89ea8993043408784c90c9d2b666b48ad91a863532444c9871a9622242944b37933a2c32580c2010b2d1ece3d98aca91df2a644774af193522c32522c52712122d624fdccd3196614e24b3c13b0389212616582b90df11fce7728ee7139e2122364cd590fe6356a2b1cacd05762d5a26bcdef12e9134e1c18b370701089634a8dce83f3142447940618a12134a02ec05d00c2035a0fbc1f703f22b82095c0bb017a149a003c5670ad2158c2a685d10b961754003812b1592089426b44c7898e137c569853514321b2232cc42115c1135e28489670f1a1e5c32c89fb159e04fc2d8848d11420c6c26b84dd04e214d4570803f08420f0c08f8447070226a452249678a1204fc2d8848d14fe0c6c26384e115a214d456980031432285450d8a170a722cc44128de701262bfc52a8c41104e207c41e89670d0e375a112c13f044929de5728af30a69110e212897a858f36847654225959204ac2ea854d0ac6155c2b48a77166220946f389730122024c5688a551882207c413883d044a20946f38091106a20fc5688541015e098c04f82c71be108961128ad3141628343e88a950d0e110c47c4a778f4215046f848259042209452acacd030619824fdc9fb1403261c5fd852493f722244bb88a50eed25b659b840290db14dc5f347b195a614bc258465d95a614bc25c44d189a2284c569412b82562b222f9c0fd161203fa2b0c09f128514962128987080504ae09f812b14ba15042ea854d0aae15a42b080af03062b346f88b311bd231046f3883f106a024c29282628ac304ac2ea85630ad22d740af8a5d044a0d74569850909f214c444187b08a4b027c35742ef9332250a163c1bf0cba379a112cb5d14ee35d440a8acd058e19820a7ca9d14d504ae564812b1332053a09bc8a7195104ae177812b000e17542e585d10a9a158c2ab85690ace04fc2f98de91142149409b822516ba35d40af8ad31b923704500887f0eed089605784f1044a10942fa45258a4a17cc6f4898711121ddc5358dc909d21c5c243881110da35546f3452595a2101c5808400844b2d7427484ed070e170c4b88535159e05bc70784b0826f17542a685630aae15a432c822514d625b4410813710221c5c5ae414f8baa0bbc2a685630aae15a4292865914d625b40a78e0f159e053409c8b5d03063822292c54102562c344bd842512ea22ac52a85250f4227ea292c5d50a8204ac1778a6b161a25ec2128975115615342b4850906360c7c29a8ad1007e0e041e383c300c227ec09f8af10baa25ec620842512ea22ac2e585d10a4a310409680d70cba1f241388ace8a4b2b842b08525106a20c44e48ace95e337a44504a55959a060c021851315ca14d4579813d169d053e5698137029e37a4566496d9bca04dc56788a1153602d409484b909da2d7232cc78d0f2e1962177c0070baa172c2e8854d0ac615a42b38a5714a22bc41778a7d14f204fc4508a5505de29f409f88a114de310441a883d10622b3c5ba88ab09e225dc5ae8d750d0e057c4b68ad296eb27242fa4a55959a060c28582c316ba123402d80b514a92bc62a68567000e0bbc53c813f0b6129560d08534939309c413b8425130e1a1c2ad850915c22bc41e184d292db28ec2f042ef95a210a45688091080504ae2a0812a80130bbc12b8008912720dc3e941e995a6281c5ba8a008257095c6f840078a82001c3d08df0800f2b242ea85690ac604fc00388930baa15a42ab854d025604fc0f48c41107e2b442a080af0e2e204441a8de91bce098c04f865d1be1224e0f48b5d1aea057c5698a4311061ec232ccde5159d07a656681830086144c5ff40079bea04ac2ea854d0ac615a40038a5514ba04fc56881e90cb213a42788717102237a4414824b0126255c4998931171210944e4832112f119660f48b5d1aea2b4c5cc850915a2121c2468177064202dc50d8a190a6a000c29c896d1262197c04986591592092c61788ba83d32b340c181e9058e2cc20f4c6611591001e2f9835d0baa158c2b48007015602bc6ba815f03d1024e0498ac88cc32b342898df68be72b340c18ac90086144c5ff44e3944e000c29a44d3985a00fc5784225815602d46ea88a083d32b4c52185f2800f17d42ea85630ad204fc5ae8de9000e2a64274812b15a2172c2e8854d084a261c4c489831592228434c822503d21e5c5678e1104e214d401f8381036a0f1c57041e994d6310453c8a6f107a20c42468a1515c500264108c2f1021001e2a685630aae15a4569800915a604ac56885d50a9a158c2ab856903d20c84436800716ba13a427684b1097205c426985350b8610942fa41e995a229e40f48e13026e2b444c3842508f612e425a84e302e214d424185c283d32b4453c8ad316ba13b438b84b1097237a40b884d31442289429a8003144e25b442a8931159219846f3881303d220f440941e990621a1a004c4c7097213b4271813f1b89001e0958ad10baa172c2e885630aae04dc70b84b1097205c41118a21144a14d42fa84251312) (q (ReplayFast.packedGroup 6 0x1e346d544e389a2138a03ec07d12e53cb604580e28c3b2b343b2861d16e13cae56782e104d202d413140d595a61c3429680b70975034e06980d506fd3ca63428e070ce61a82793c5b10a123c96072848e9e4719dc3024f1d8eee374278dc7971df139860458e609e3321e45034d1b95aa144c0c388988e1b346c56946d384b60bc438686d30dde1b0278bc51315993c060af84389c6b2b3c2ae85510ade38d45644e6b813639aa71ac2751a32022c71a8e61049e3c045654f1582d205ac2b38ad50a122c8a789c1090116035a786ca9d133217d46f886791e1a37123d8cad302ba1ec2404c99910113c4613b827115c120ae0a4882b0ec61712787c09b15f93c3648c89469e17337c32ac66d0ca93c266c48f078596205a782cacf04e60554582478f8f1e1e442944d8595920ae46c1cac9021225ca32cc42b0cb1346613a808b1d31345e6c282cb1b05171e68c85c7165233fa2e3c5c71a2d2ca66848d0b165233da781cee5098e3b9a360c9c119351aee35d86c10a713c06387884895572aac406412d849604b41264461840611840c84eff81220b0c1258efd9656092277dc67b1a093be641a871d101d14964c384250a4a05dc1ff4327864e2d9277bc509062a0dfa363cad30b5a1b1a481ca3d1206238a62ecad70c7e3172646c45d191929260c48a489de72b2421180431589214609585d683c7214456b41df83c6077c5704ef18a6a234c047807580fa39b403a80b89dc733945598acd1a2634540f28cf7145d3b86568898b12653b6e31a8e04986708046194ecd9d0e3a365738e769d132b343b086db0e5539ce1288e1101ee18f2705c0910495381e342853910f2252a702c8430c352ef64ce8974977335641498d5a96672ef45dc8d591ab635446a28b331a85368615c820f056121a652188689abf31bc62585b697af0d1419c85fc97ab25bc6af4ab5956a2b4a4cac99517ad267e4cf8bd68c27267c5ea46038c06184a2fcc5f91a2d34662e38d1897af36845eb47f19b423b3230fc7f11ce63a2230ac615191e187c7054df38c2a381a6d1c6151c091fc63f88da28c733a3431c45c5971a1712555c53115a916ce55585b3159d0b2e1658ac89a0300546804caf804232ba6f1cac9021604ac06f43bb87762b4a6ddc65b18b521b64368ad498072b442ce8c029b3f218c6f94d9b8b5a36ea69ac2e51bc51c4654e8acf1532329c6cf46218e221882686c2c31a69292605e8d0c913b2b545248a431b3613f210bc89d042d35ae6b58ad49b831e2c32d86ae94c32b5c53c89bb14c12f9e5f38ad497fb0d6c5fe4abb95a616b455d45d7801a175a231c4631b81292e47e89b9120e292a263c4e1098d2e265c48ad0964b2c9456a466b8f0a195c33586ae9daf1e2436887130d952fae5f58ad495672ecc5594ed19592042434b4be597ca2b22082c78502092dfe5bf8ace9d9f057c37a826d1d970b845674ec595322d1a74ec35512de160474e4ec194fa1ada75fca9d0d6d3af622f84610a4d3aee3c686b4926f09a43238ad3154e24da75ccad711fe15ca75bcad70baa15ca75ac8ff16c93ace53c8ad69d63051c5664eaf95aa1a04756c50909e93a2e74586389d5718d43a943d98a520f644a54ea98cee1a82029c05316b1147628e85809d4f2b2401c80de9a0330146804ea5862e149a751c63318613a8654e89469d3f0fd429c4e9d9aba0e1a74dc7650eb1339e10c8ce69d33083c57dc2b9049d116622c845b0a4d041632d8dc482072b2c0818afb02093a5e4ca8bd49d2b22e45694e91878a0f245704e3b8c12353c43881e519ed20a62b285491c7620a45668b1100fa17d42128a031be920a641485d515a9397e72f8ae715a1110e221837e9d0326744bd4afd9596040c57e87fc80eb01d403c824e92e72b240458a8490531c3c748880f0aca15242a98973170a20a47408acf133225d4749c8a711523992748c5650a92154c3878973170a20a47408835159d3a3e73b8e879b463a1c3f84b85804200644098811107e2e14474809b159d3a06010801911a6093c0458ac892e72b2c3878ca9114e22a474089729c6b029471a4e81906e39fe732880e92e715942a4870f159e28ac4b986f89633008400c8acf11a6026c58c4a2194423b9a73acb19159d39b605280a9049d01f603e80a7049d39ae0108019159e0b844744cdf8eca337a732c7950f2614a271ac0a900f6093c4b98e349cc3008400f801911a632ba6ebc09f0cf6375a72fce6f083239c272ec021003e32745644e578cee1cf271dc5650a92384472b8e3b05422b345678e110e1e393272cc9991619395e2a48565004200644698a03049939364b98e4b90262e144084c95992a18e2724c7a9100e2b4a1e4ce210792388a1e2ce23078a38825a2ce21168a388a5d5cbab0c49390e3bd8d909c7b1c3c41a88169c7715242b28e3b012a092c1618ac89c7722845644e39954a2b4a719cad50a2638ca71ac813102220fc5c28268911722944454e338e3a13e2714cec31d8d389e4d1863511c9389656589a30c09387e0888ac88fb32b3c33987ef0faf1f645b987d69c3b2b4c2628155167906160c081850a4d2bd657a8ac89c2f31fc08c811f08e5384e0d185349c23092c04a82509c132b3c6a18ae91bef35346b146018b3a024412a42899592317c30041e1807a07840e2427f851209fc5704caf8c9e) (ReplayFast.packedGroup 6 0x15fc2d2857893af168453c84868c4b347c6258e3a8b7b38dc6258d1f1a2e189464785bd1716275c7424d219a4234ca308cc4b1a3e18426b6cd1f189635b25d1ce37174517ee68f8c4b1a2e17ea422cc4b1a3e21125e4ce3717911fe671b87f88317312c0c549939c6e312c68f8d17132518366258d1f0c192e866258d1f17412e3e6258d1f171d202e6258d1f1015353e6258da492b3312c68f89589a83312c68f8d729a5b312c68f8d4e8c13312c30445b7989616da438cd1f10e11ebe68f8c4b0f5d2ede68f8bb68017347c0058d2d1a812ea671b8d1f1896345c5d447799a421de23f0cd210fc138fe71b8e3e9a57347c6954d299a3e34a2720ce371c813fce0a3858d09213fc64d38fef8c6223822bdc48f092615ea7f6c883140d3fae0238b58965f2b5c2bd8b2f0ae53fa655389429fcf2b4c3758a1117213f96104821916613f8e316890298fb1f8c63e413d827a2d727f0c1470b1a121a7efc14d16b9186668f8e37189618345d18f330c3134c66908bb11a613f764378d429fb703dc1284a2789a2150c5134fd99f0e31427ebc03f01ad3f561908ab89fa735946978ade9e9b3d347e8ca7901222b42147c28f15c12e4e5c986029f9f057c3a94fcd95ae29ec75d4fcb82a612f20ddc51b03753f2609f8f4e9f8f2b2c4d18db09f8b06c409485349f8719d47d94fc191ea30c209ac13516b90df628d837c9e6b3b0456b4f33968a3832690cd2115a63ccc5538f349a433ccc2d98f349627354c56c47e98b162b5c2d08b13173a1ada143c7e9050e2b3a14bc297052614d268fcd1f041234823fbcad50a262c8a3cccacf1a8a35443fb42098f3208245674fbf80820e0258bc3150917123c58b848a9f7b234c5774fbb80be14d27b5ce771ed53ee641d8aca9f6f01044794fb5858e3b727d9c8a7115214a27cfc30305fe309450c85091f3d3ec65c6837e9f5f1a1c42a4bfb88462fea7d1c4231f453eb618f85b09873062461c4fab972a28da7d4ca2b03f314d401f81f89f4f0c7c2c5848e9f4b0c7c1c34fa3807e0e227d0cb031b2e13d221ecba517550fb61f6843d03d13e7e2c5831f08a2123a141cd590506356a7cecd2f10de34dc6fb4f9b8b1a09427ccc2e1030e0aec05f85d50561094e0a38252887f11442c6885e87e70fcc21f81e884a70b0c1294f9798962b2c6388d0f0c113e5655885289f2704fc0994f9191a609b2144c289189510d669c8d4d1e790f761ee843503d13e3e6d18e189f1b20f457147e78b1611443f38b2f0af53e2e6d7810090bf142c42f4f8990a2149a7c3c7890f1614a2146c63d051a35727c2cad50baa3df27c1c1450499319656a84510baa3192310c8a50c413e0633d894c9eff2b54284845116493df60c38f7b8a2613da091cdaf024617b27bcc19318653dde049809112610f061e0879c97231ed45c885e098ab2b3c4218c54950f0c6c5438b17091d3dd629a831d0dbd3dce3c68b309ee338844dc8e229edf180c6b18d76949738845258e229edb10942fa4f6b9d0e3b1a053c0a70a693da65648d4701c210946aa4f67827a121a052c3ff014a101a5bcc15b16f1180e68b8602946f345c51b460b9a2e182a5dfcd17177d177668b85dc8c1b345c3064ba19a2e2e8230ccd170c313d962c5844b091d328e5648db719453d8e5688a7d11e13d862d08b469ebf142456a4f5d88462b42618c9a31861161e2c385809eb72b2401e8be89eb31c6455b4f5795aa117427c407195aa112428584f880d301a403882629eab057425e482d8a6e20b2361c6c315ad3d4e56680431b293d460a284c5091932f66b38ad915d232f27a7c59d04953d362d08a7b049513462688d270a69115e22b8ad49d3718b474d4f4b8d1216b44ff4f498dd61dac3ad4cbb95aa144c0c384f499732b3c65d8b6b19713a8e4548ea28eff34243bf8d0a9e8f21d44a8884a9e8318d441d8398920f38844838e229e7b21bc6b14f1595aa1c3c78b8c3a89c7349c271434d92aa0d344a44c6998d2210c5654f0b8b121602781c8a90c6623825cccad313fa2e644ff4e35930e227c4bf4b5f8f02372a4b8c62d120e238a3b8ced3092e3b52360c8430dea1f7a25acee51dce286c781444394f237420b5cad5191a2c8442b4169959200040b5816902ca0f4479e899915aa154456888090e1e3cdc7a0897b084a26244c18f39096a20846228831107a1424221804512e21b745b887610eca1d9c39887710e121b044a3866d18d525c64bc854316bd12d61e88ad102d205944048ad5096a142455c44b5802e3c54000816b02d2059c0b283d11e7a1c3c7a088bb133225ec2128f3715a2202456a855d0aa215bc2b380150a123abc27e85c30b023c2c41a8acf1c6a25e453c8dd115a614ac2398971096a362457785c11e8d3c2e2e1870f101e0aac03e897914f237445698473092212d40a4814502be14d436085eb000a3c2a7a3c15f013e024c35786c096bf159c0b5816915aa142461d81650aa216c41e88f3d13322b44212898913060dfc5af882b0ec21d943b3870918d520264c388089e8b33146354f43903e209c5714f419e6e1dda5afc16902ca3cf456a85510b620524396872b0b8a2d7c77b4f3f8c5a1d943ab4f3d93322b5456685131592010c2214f3b91920d1a79cc425130e3132221ce5908853cde12d82571be11a2e3b187670d153cc600285389e5f))) (q (ReplayFast.packedGroup 6 0x28ba860ce2f1a5142fe72d8ba4a17b1644048824ea177160c6d750198b46406285ccec91db23bbc518858f0c1e17643f089db0f523ba2766cba71d9942de4dd8e0ea16b266471a50b395a62a944418b98a163012c03650639a5e34dc56d9062a15f2b542768acd15920b0c0a38660a12739a473d505d9a5e202c7d58fdd1a81415610e8298a037026c2f94ff785b60f0e0f882fc851b3c441e1905485170a341458d5c9e17008404d88e885332b3c1748666851f35646ad8299051d395682e8d088303060480d44e39dca138c7734e539a123fdc6854e418fe23b743d48eed17be3c2a6bec6290ead35a64848ac890a3004c00a88508da70bdc3cd86d2977f00440078d688c2b2efc30a45dd8bba18525e0cbbf17811de62ee8bc08c1f1de430746078ef2181a5e4ce41179134ae7208e549a53390472945f98bf234aa2e3c5c71a55182e6be860a9a2b345469446838a2a1a0a7d0cfa115a9417e8498ad681bb0b2c06e501b8406417a36dc6db15993f1680d8ad69f3308647cc47e78fce2b5a7becf7d15a932366468ad49a0300446804caf803e32ba5a7c021003a2d3a3d1c2090f4500ce05e803297232e4456945c582921712614c793137e1bcc6144331910a0cc221ac4351fa52e560548fc4946f2e5451b50ad89b2136c32750ab930e355a854cacf0f2a19e441a853a9e9320c47a450a7810a092a852c08513091aee6438c850d76327250aca151dcd224e567867b1125428e2c68572a14339ec72d8e66864b0c945b2509f8c9e177a84ec2cb0576204284dc0891219020e04b8082a1332b4c5c88a07154e1f3a6a0cd41146d089e1138262a05740ac77250339d2e39ec8194ee3959e2a9441a8ee280f3098c03c826a96932a845a448fd91fa420284bc83f05c2203a83ecd63172532567348c94886b41f421a5055a0aa234a84ace5b1cc542063428c25210214e2422c7770885180e4228602a127162c31f8b2ea12324ac2c88ef0a11f19cc4a64cb78b1a32da846c87115b5422e56f903f10e142264cc8f02a10f027c39e50859316108c47c5015860240525cacb8f10de2e52841c62f0ea51ece33b87b2a10321e4435889aa0ff2b3c552867b10863b8e37a8b7e9c7f3b8c6944e2d9c5a38fa4b4cac9008625a406d82bb102d41f68358d62a0f731c42db50798c7a0e2283bc3c30a691a4e3498e2696db21c45b68d0aa0eb18f455c507385ca0ac2835cae91a892db66728b6d1599274e8358a3689bf3b94773880709c2137c4e946bb800a1aea507cad3141e21dc503427f946e09fc5ca4f3d9e7a2b3a838ce0d1c2941be41b880ea0db1fc476e506b95ee2e52834ccad1b21241e7108e23120e23f26dfce3f168a36fa833cc87024a3212832c2d704160ac2831cfd310de358a830c2af101d06ee56680430375047608e8e1696db21c43128b6d1a1135ee6bd860a89a33b942688ee69fe7112c2398ff29f37051c7cd4d139a2634a25bcc18116f136ce1d68db28947128c249848aa0bf04ec0c8505d8c76342a3c2c65b0f0938ae7158e3e8ac7010c2b1505b811618f2505c9870be917965068a0b159620ec31a85ed11ea17946125059872a0e7c55c4d779ac635da82bc05d0a6941561de8f10a0a728bc43850518422084c2934d25930e25da3c2c7851a4935de70a8d770c063802595cb2b04c940ae8158ee696230934588824ea09f21c469c504d813e39d2825c83b1d552bde4388ade8fc32bdc3f04ba3973e292c5d150499c0638527e7cfcf04cd411e73190459c5638fc72743bb99420eea821ce3b208300144fd503f9a12342c0fa85431fed3f4e69c8fd2a0630b1c7909030a07b180c69c8d771fa7350c7048d4d1fa540ee7318e8ea07335dc301503790e234e46a6408381062d6a81ac8d304a940ce7458bd9058e40c676e8eed1e1728c4698459b8b362b82162c2c51e1540be22c8cb49d3f16340a3851b08b2121a4acc959146d0eee1dd8e9ea05b146c7f0502b89be138429a5029906a33aa513cee5144e3b9a36dc7610db61ca25fecbab1d91013e02780bd17f9409e29486310b4d409656986ed143627fa019c0390065408e164842b1e1540866da891e968702fc15c8b428837163420d501f8a52370633b8dc0a03b20ec5608b811025406e2d290198b0615e280bcb9f17451e0e3c187850a51405617c86850ce219f2809c955171140462c689788be717cc5654ebb95ae29f475d500f819a28aa143cd59050e356a50ccad310f228625a4c83d169140363cb8e3ca017026c29a4b5d8c6a21a2480c13f16b921ce71089011c45216e439885aa0131bbc3654f45934e3d12803c647013e250a4b5c5e90a7218a44b54a19943227fa802c87910c9400e56687610db21cb26b8c9551ae1400656986eb14362e427ffca1911353fee67b8d4f1ff53ff631985a697ef218c5fb4ffb90e2347431249ab93562d227fcc27104d904d60a681348edf1dbc6e74ff78ede1dd429c4ff5827611827f5c86317f13a1631785289c77356414b8d5a9c6f2b4c6128a07108e21dc6d2c6ed0a710d0e09d8b5c866b0cd41a187569ae7150c29c417982aa05e2679c5a519e52e8601a8fea942f2e845d14a15942a285c5714d3391ce2d8c4754d1f910a2d9268bca190a7123f647e8538991f26644be4c4b9106269c33d8aa512852ebe5d787e0971714cc6ae457f95ae) (q (ReplayFast.packedGroup 6 0x2b2402790510636114402a85370a4e063c7c98901027e054c097858d08a22b2c02a853702b22404199815f02960cf40ba864f014620fc081809f01422dfc4d8415382960eac3278294821b0c541bd8acb15921144086812b031e21b2086c45110da447c2ea8d6f06f631c42db8bb30b8e002c62f8acb1592343c0c58dc31a7a2ccc228858d0ba2172c18a804f20a214dc59c8deb02a642d46fc8779110e15d418f8e4506362bac7418ae71cb60154790817f031e338c2938ef51ada14fc0378d392236354c56c8d7b1b462f143fc8bcb097a2b2c21682dd1ade31c42db8bb30b8e34f469c8d5315b235ec6d189a915ce396c02a83a311aa3ecc46b8e93021a1bbc5698ed321662a9476189431d2e2f645f085d9175e28c47768edd058e3a2c73d8e671a52276470090391fa60dd483144bd935225d21bcc8211bcd0dd63e58821102d0b767728ee7139e137488e4153862a2b242e585d108a215542a9868902a604ac0c7886c82a711440a9818f10d9054e228831515920c6c02787d5052210b44d485370a4e375c042808300fe2a1404f82bf1286220c46a8ad3175a31fc0a981f8852b0dbc1b88d4685230dd41bc8d46839b0a541488534821b2b2c08682dd039a12f2086c7fd021a193c70b8fca897b31fc25e511f88a214dc59c84fca23b2b2c6d78ae105ba2bf280cc45d2031446e5658acf1cea200408588d2a0372b3c17491129b87443c6558d1287172b2c1c5901b0c791f56076864f0faa149c0c782111b8544664178816a22f3bd4518415382a612da88ac1530cb90a3e1e4828e944328847724dd7910a04bc4a18527013e1f56109807e86f70dec56443cd8cf61a1443c8aa5129901d6045807483cf0afc0f343b7876e0f343ea4c138cee250a1bdc45106aa14dc59c84fd133a0d5429b8b391bd60c6c2c6837b107e17544098b0d12f6304c1658821222a375c5675115884a28ac37381f886f711441bd472f9e861cba7bdc17f1ef50dee1aa870f06f5443610882131635389640a834b1c490dee29b899d06f6375c59c84fca0df0b2c06c4dd78baa25d4749906e86f70dec29b8b3909f927f64a1886512ae375a1bdc99d161a25ec212837b0032006c00e81f886f70c6c4ce85d512ea221c09b88a92222235446b8acf040e234c6ce858d1f260c5443688a1032a051429385350a7e44345158fb30d1222ec1bd837713f9444e56785ad02ba098a6cecacf0b5a3672888c8211f0e2042609c209040e304c6204df79a6e37dc81c50238a1e408a887cab3160e344a0f3c1e705f944362ba806f11d1427e41b8a62910f11444434c598596035a443cc590e1e221a0bacacb02ea427a62cc5d50a6e0d5462c51058baa02fc88248878a6e221c1aa8b3909f9442e0a288a1025212320acc18f04220564480417582da05d41d54f0f959604247874a35946a13f2883cad302a6131459e4fa98f2e27040a746e784e6441a366c6e70d99221e4438acb0ad215342b38fa90f2e3934408882115920c5418d804f00ca442c0034fa9959615a42ab8567159e2c640038ac9159642947d4510b827e3842032cac90256149c03f80651b6a193c5424fa9862a013c2934887910e1c5c43648879592442c2ea88870ad215342ab8acf0a6e2cdc4ce897b17ce0c5418d8425032a063c29380851f521e3488682cb102620fc0a881f900320264474510d884a28ac6da81f89f5310945678c0b117610cc7d4510b86aa14dc59c84fc9f5305447d45109831e149a883c145114144160c982e51b41440e22884fca2031e344108810842f271410b50ff8d6e2e7435a50fd855e204214bcd630c1509163f68f31052d08ae122822b0ae943d614490f4a1f739b429a45318a622b527cbcac918be3e5a717ce2f179143e67d58ae920b943de82e8b8f21ed2b1e5638df8a1ef2ba47d550f59566344a2b1c563159943ce2288c629f872b34161866087eb114475743518fa61f6c1a883f49cab32cc6c38e54936f20d45658635136e3f0c7e050f1906a0b2c40b4d95959a142c0a38d94916f0be445b5041997a410465f8d12a1df2b543408cbaa0e719e44a650419ace41048394a298d0a1dcc54547fb915635aa2f0c2c314510fd62f083f50ff614e264fcc9f1c4941ce6b38cbd1b0e41ca876c9fb000638ea5b6c6e90e15183e5658c6f16d9176630785d8a1d71a5470750e9813e17ca873c7750ea9319e56788350f02319a147c28f1f5543962c68b2ea1c7220c4d38d8aa0d72e4c8358602a1c318d447a50df907630f479150dd987213d2809c65f2025436e73b863882fb02fc0be4fc1959620ec4d18fc0a10720ec84150d99be6386285dc4211e21261610e89848b0f0b342c34c67959e1ba43f18c669273255449c4c9b8bb614a25b5cc3d193516262c490ba8fbb2dac3ee434383060d0a85bca79216d435e37a8ca10eb61dac29c4ff583063fd286ac21f05760ac2869cf371e39433661e90cd0a5143464cc89748d1f086c34750cf843a1a3a866c633106a186a865cdb70a69382670485ee9fdb1e0463e87ba8c2f2b4c54c8fec8c0f181c30b50c995a61bd485950c78dd627fa862c1051f6541ce0fa8d129f872b2c7e18e249c132b5456688ab15923ce42fa414f94f2053a19ac3350a71319e3ee8b6b18cd1db670490388ed71dac3b68ae296a72d4c2b9417d857605f483950c38b6e) (ReplayFast.packedGroup 6 0x302c3cf87a11be1219643288850656336c4c78711200d219654f81371e6e23544328777122e1ada4fec99d15ae04dc79b8b0f0eee19dc1c54889913e42aa34fc6e700e91a260a38a7488e3270435a438b95ae1a5423841c7838e2b22196c79f1111071e0e384510a6e2f9a0f3c13f1141071e81181c70f121e2c0a941c7838e2b2c02690b50a122ae481182090b1a079c17490050dce18f478780cd019e0dfa0f3d023159e1e543c98152838f071c85a804d03261c5c811853703ce1e243c5833c83cf142455c820908a216340f38f930b1a142410484511c9a416c2e884fc83cf2b3c373863d105213f20e3d0b5009a1c5c81181e7216a01348118717038e1e243c5833c83cf079c3c4878b02a5079e56580550a122ae40c7819504121144792858d1f260b2c0f381931c95079e56781e705d21b9c041838b16c9071e2848ab9075a0ecc1d78f9d03260824228858d1f263c941658aff1c9a034c4098acf107e234c373863d038e2674081832d0d3e27f404f868911d13c967c9858d0a120824228905b200a174456787970ae5340679284868107020c293469f80222d94196869f12861a246808575040e2b3a680c689153a2a942ba8ad31a024142041d0510256020a36cc6d91fd9408e81184510e2e21b2811d0330baa408c4108810a067114429b850909f9408e228853717ce408c2ea8811204613a42e585d10b1a01341658ac9206642d482dcab9039a2284577814520b540ce56484e9032a1144026856520a22d94819838f157140ce4cc8b0ca047114429b850909f92d6605e8b5897db022c5f650058dce142455c83b3075a01d2750c99d1d413fe615f8ae09fa723544a14fcb8ff22f2a7cec50307622ae27c9c5cb2045079e56782e9040e0ec41d983ad0c7a234c0a885a50b5635746d781e69e0f28ec7a141cd875a0ecc0e64ec1a0a2317275fc5910122108c31f8408983720dc60d49ab954226aa750cd050e653a062ea88129c7329242934c1b8f2a310216cc8210dba1caa0e3cacf040e026473a85ab0b4a2b8460d82bf05b2045c0e382fc9baf1684450428b954a1a148479080839b07341454dc38cbe3fb26b8c5ab085e13325bfccdf0ebd2b6687489449363337c39349018512443a25ec2cb0979190e53e86428e5b3d0c3964893a0a2428a443caa51ae1200604f91128d871a1480285388ccb2b3c7328892809b0d54026465d95ae1e34361455595ae1e3423cca7d21fd01d646980750a6911c654c89b288db080c7c9446b8a4e263c7c9404d8e1e0132197cad70f2e3afa026c04d159102860d0888680d70ba4332404d80d6028456b832f15321f5418d831508e2115c22a846b08da2d1c4d982090dce2284469804d08f22b2c027812b0c9e1554293447181420cbc035831516720c6c56b8a990faa14dc2388f930cba14dc0508ad700d60cbc54c87d516720c54238831b166e26744bd8425086213e459281030a7e021457782cb111a0cf232ecacb00aa0ba4027812b0a4e0274400810b0c9e234c37386bf0f2e29922aac09d100111e64418a9910ca245c7404471840a1552218c27312010dee3bd877f1c0d0cbe569844901422b5c197878d086621b2197c53700d60dec1978acb009e0ba402a80a115ae2b4c0ae8315131e3e4c0958527013a200432782730dce1c4413685a10f2e1ada197c0a115a614dc2248b3916fe0c7c7228b3906362b4c22480a115ae26744bd842505123a0c85a8df900d605745738e5b0a6e0cbc569844902ba11e453c8ad90cba08246cd432f9d8610c4569844902ba14dc2d089171ea207e40458275136205d432e85b3065d10c62388ad308922b5c78f8d9b0f2e2c946a28d6f086111c68838b3d03f211c4045827513612dfe56b8b25220126c623b89b10492082445d49b188ee131423889b095b3120424186e713632284480c27503f10b6616c8ff891df046408f8534910f05b425947d595ae1e347604555820613e2218c86f1a5e2ecc2e38d3b1aa2359c6bd8da315a61ea476a8bb717761de477a843119c6443c7ce90391c02276470d8d291786399c5e48bd1206512f677e8de6886305fc03843ab91de2b5a1bdc1a102da05d21bacae11e220afc127437181ca09220bacad302ba12da035cac901422b5c5678a9d0f2e0c541b78acb14be115c29b806b0176040c5f3406b80d6028456b8acf153a1e5c18a8b3906360dbc5658a5f08ae14dc578886d164a063c09589a915ae2a743cb86b714f2168452f845702ea109448b894b1d42027c1b88f5111062b4a1b8cacb0c9e07e457e83711b0505d6565843080d7028456b8acf153a1e5c35b8a7906de168479a8a5f062a2ce4565805508ae14dc43681031a6a05d42f9806b22150dc641f8f0686df2b5c5678a9d0f2e1adc4ce867b1d42245c4bd427b84f6357219ec9a31f6625d2199c193102d0b763c6844282a73ecc2f7414b933a2c32086c781106e2062081c1952211028e28a84f881430d54228837b15962b2418a80a10256063c43640a186f62b2c08683151592013c82884510b1a015444380a3021a0c541bd8acb1592013c828853708a22ce46f5911f00aa154c34480a100260214852810306de0dc45628acf0baa3932081c3ab1332375a051c575014601bc07e81cf10d9028e18a8acb1592013c82884510a4e02847c981591c722b3a050c3151596))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c409850905962ed41278ac9014e2ae2031cb550baa15a42ab854d0ace00c40208ac9107e2b34189801700220d642fa8b65084a261c6dc803f0a120e1c0b788351bd22b3c3738ebf11d201ec186404195920c4c2b3854d0122108c1ff403196aa01042858fe100620c7c568403182da15342b483c702da010421f8b550a163f840d0911f0a9a15a4564910b011614d40428c39223e006400384eb16aa01042858fe1064217541ad8ac9006a051c28582c30bc2071403180310e1e0a32275c527010a2b221e3c68915910a365ac8bf51596355452b8ab6814f09cc13a828d077e0f1c29a40418082447c2b385690baa2b2466d8ad1014e05b42a68569000e022c55e40a78256029c564804311561a046e88c0e814f029c61c853f214a441c56740a79592010488f812b1592010c289856902da15341618b4702da149456480430a26029c16185690a9a01f429a8ae5084a17d2053c16d15920b0c020911f0ace15342b48019003a001c032812b03120d6c5d040418a4a05b488f854d0ad217545658ca309da13ac7db8019000e17d45648041003a006c00c8513084a0e0453b80a7037a02144d1852712ea14f44538777107631027dbc5f51596328c27584ed0a4a144c0b6854d0ad210947db8ae507022b2405382c301162d1c29a4fb780862b22651cbbd0baa2d546514f5b8a26006400d8fb69c73025c55b4ca39156229c45487771c662ada500c091157a38e2292c89f194615a42a6816d15920b0c0488db5217a159c4bb8a010a4a02a47ad8b371595328e56889870e7d2c261618e0a936b1a5442c8528904b023457a416d933217543c690fd0baa17d4412878d02da2fc465189990baa26d42fa84251592010c3c6816d17e2447c2ab8569161204ac16784d701ae001c52a8093012a02ac6e28b049947109456480430a261e34167835d18862b9465150fd95962adc09b863521bd26d60b685d50f1a1c64407482593322c320b6c999161a2b24021911f10762b2c41f8b7d106a209409585f5084a351c5aa854d225220ec5658835107e17d4212851315921e342ab856902da2b4c5b5831b0c9e050c24680b7025235e20b6c0430a2644a43c6854d0aae15a42e585d116aa43f44da8b6b0c9e13240b68ae509d612ea87ec8970636193a412cacf15921e342ab8569000e17d4084809b084a09a4131809501562bd441290fc9eb7193c88f80070a6a04ac7ad51318136098a71ccb1b1c7144be29b83551a7d025e38e84f88103025c0404f678a163d9a894d12911564342896cacf1f533cdc7d446458c8a2142894cac9225a44a420e512d95a22b2479c85f4a2572d7c56751299592159c2a690b5084602441ff4dd1884a1bea5b5ca7b1ba10a16657827d050a2b8236bc78d0a52270436b8b6aa24f0114562511fa23e2b4489380911591449e88f8ad10ace1534893831315a1449e1ff84231591449661e8ab6a23f0c5488f40a795920b0c6da8b111bea01740535123906220f4545512182be1d627d7ca8b1f5d447e5648017002a1a0479c85f4a23b14bc69f511b8de22daa884c2c311a601d40a088a09217051c48551078f2e374c7d441c7838e2b5a874c97b1236252a864c2cb10423bcc5664cbb95aa175465d496d9592108c0fd418d811e39b42044053831a014a200cad112da100282ecad1015225b482e4d539a6e1e646a98cbca11f057c37a8262a0d72b4c52190c8a0bb02a404a8400a0b70b2c104829d10210ad656482b517d140ce18f840882f314d44698178886b0a245d98cff1a2634e43d784350c05408e04281029a633bb45188d30a00f2b343878ce0a00b1e2c3574fed901641aa6a0cd451a81285650a8ee49fd3269c338894c9fbb02143444da59b4a1f7a7edcacb18e2343c6a74fd3889211cc42f446b960611aa396cacd0e1e1eac3964b5b801a18fc0448b5a83eb07d45838acc9f77027c35680fc9e4b2b3c293898f02b609aa720c79714bd070e0e18db71f75375e56b8a9914bd17862f08acc806f2b3416180369a6b220c7f443f587ea2b52691cad70baa3182306cd2f159e3514437860c99b72b2404882c31de52d3662f8ac9159631c4687905c968f05047ed81c495873b547208ad294eb081c5678209041e38f2301c289176633fc6898a2f10e2418c697880b0c063f745c949fd8a26348a4d9c209041e3102432cd9716850dbe53e90ea809b0d5402641c78b5a15d2026c1c7009a0dbc22b8eba86df071c56b804d0f1a14dc2198be682eb11cc19484ba809b071c56b804d06de2b2c69a817508ae114c2248455169a2b4c5648b15159e2b2c56b812b10123c3c54c8ab90c7a26cc5a3814504e608246eb4175959205d40e38ad706de2b2c69a8055009a20242848ab913320e448748b0e82eb21940e38ad706de2b2c69a8055009a14dc56990b50bea10945648f5f0b860e1c1c8838f0be605d404d847290cb21942848acf038e2b5c1b78acb1a6a015402685f5084a2b241c383910be6027c54e85ef13323f4a432c89f1a9111c60a284c509110f6656b8a7908e1038604280e086df071c56b804d0a6e2ef44ce8ac912f61424561803906de1c543898deb08ae11245818ad30a7e2a645a3891707b10dbe0e3836f089227f4569436f838e27f40e3804d15a6052c2848ac915720eb41d9836f11a62b5c4ce897b158600e45de853710ca) (ReplayFast.packedGroup 6 0x94048806314b2037c2938d1f1c8e39144cc8ac91296255c75f43cb959e266454c8b0f1bbe027c4a989c904d10c9e3cf8662861f0c3c193432d8a6a0c6c36f428d8f1a2fc20b6cac9007e042c06d4065886a40e201ac5d5065a2b445aa8031159a2b242b3854d0aae15a4027816d012617d448c8065159e0f2c4c28527051a00d42218ad30f62406c442908680cb0cb4568816d0bea24640328885086f26644254065865a2b440b68b5500622b342ea85f51232159c2a685570ad23cdc54e85ef06ba229c3cb8ac9009e3c346ef85410e262234569889522220b2c2618abf00c910060858a8487972b3c17485570ad2001c0ab913082db17541968ad116aa00c4566854d0aae15a40b6828d006a0cb45688a7902da00042b483cb05e21abc04f8f0d2036434c56943cb80622b342ea816d18823cdc00085290e9210e201ac3150a120d6414680350bea31042128979106a2c62146c7a10f3e37c20b6c32d15a20f2c564804f051a159c2ab85690802149c2a08007163205b2200c53f214a44b21e5cb551592013c2b3854d0ad2172c2e8850908020cb45688ac90796013c14685670aae15a40418b190a823c32200cf270b6204fc293812b0102021403f809f133210045878ad28803123c56486df0992130425f803f1a8e2a142108ff887970c841968ad116aa2b2402785670aae15a400385270796100421b89170be910de29f90a5159e3cdc8754401926229446ef43cb959204ac18d8321036600fc08583cb15a22b2418d81b3007e0c8420089170be91006564810b025623c42128d468797272c2128d46878f027c32687bb0f7a39d21bcc3150b610a365aa8ac90ace15a43cb828d159e4294613432d959202441e383cb000e2b24211804f004a29642b3854d16aa0cb429f85270d020c4c5b283ff110a2664874432d8796001c1968ac9084600942a6855716aa0de41e58ac90846009452e8031159a15342b485d50e2a002440882cb1b6a2b1401f86a30a690de634a89c115a600a418f850906f23dd41ac803f1bc50f2e56484230ace15342008ac9011a013c0128a590ace155c2b48b550bea246c1e380a900f639d44288c9306ba266429383cb1295100618f80a48797221418b43c78846159c2a6903286f314246ff83870b8626ec0d181b2865b2664586424d93321df211ec091159106ce569853508e644520a7c5610ff904b64cc8706819339e47434025829e2b2c2b4854d00622b3401281491f5a1b742b385cb0ba22d540d9824d025a03240188acd0baa15a42a6802502923eb436e8163201903265678275014e001c139827504ee2b2405180df130a108c204868101922d945058171078e0e120d9c091159105b66e28df0829f00940a4814e82c70b2c5da824a82c33ecc654414f80622b342a685690baa1c3c37c8ac9176a0de2012c031159a17540128acb026e32a445487771076310201ac9870be90096564802500622b342a685690baa00d452d8091029e09344108b30829f00d452d854d004a3eb42b3816104ea41740a78ace82c315a456480350c8a159c2e585d116aa001c3408a9d159e09c41398277014e0324008831316ca3afc0b888d30a123e8a06fcac906260c6409585350c9e0faa064c6811592108c09585271d4e00e4087864f12de0c641c440359592108c2a680251f5a00c456685670ad2175406488a10122379c06f8a6b14f20ffc82e8313000e00d48068ace806b2b24139803481bf1e843cf8fb321a103263c68dfa81472b2421183ff062600d64c2840307fe149c0bb8535006a378a020c4250be900a618f8f26804b00c4566854d0aae15a42ea84eb01921494275816d008200c456685670a9a15a45648091080200942008ac909d601042b385570ad2248c56790a514ae149c1968999161900964cc8f3708460ffc0bb80250f2e2a74649812b168e14fc4288081013e14d44a38943000621ec4408529185e1b92012cac90c9e108c04880310ace15342ab85690b9617445aa8acf14ae4294095852701be26840128029008a00d401382cb045e08f40808535160a06cc1e58b19082a10dc1ba81630e3e058429080a281932ed40644c93953a3cdc4cc8541000e1064425894710f6324a5a3cac90c9e108c0958ea70a4d295e2ab8569000e02ac0548b04924700c456685d50f2e20d46204401959202440b685670a9a1002351c55716aa06c40b88413112a2a646ef40c98e1e02c40648ded05962084127452589d601040188acd0baa1c3c37c8ab715920b2c5da8063051913ae0188acd0baa2b2c09b8ca911521ddc41d8c4082df2674351416d82de05b21e3c03f11a50cb656480bd0122108c031803900663a9c11784e902122c1405888f2851b1e5c56785670aae15a48528527000e02ac13a8b0482df0a3479b877682db0a340188acd0baa31041968031159a175462083c7059620ec5648031159a159c0b784eb0a7e021c4c28c2f159e05b478644eb8082149c5da8062878f1754598432d90762b2a146c87b114e2ac449186fa82df00c456685d50ad2001c046870f102220847e4416d8d96057c2a08acb159201042b385570ad217540b690a50dde2b3a0b6c52702da0b2c1178d79102d05b656480911596018e564842300722b12020c06300622b340208313000215342b485d50b9617441ac8c410f1a1e843cb832d185e)) (q (ReplayFast.packedGroup 6 0x449462d867701262b246fa863512c500ee4c7803b156e1c3c598871d10762b245018acd01e237d408d8fc6955310944ce897a92170c54485403b959a00ec5548a7716ad03c6165803b159204ac5ac80f1150943f62ea8c40a1d704fc00b90510b1a384273fc8351cfd382e7058acca1d306241ad8cfca1cb2b2c4d188f4a1bf05240a3871ea18f2b5428491029aff16842c68bf08c5318a43b286529223286c863477392221dcc6bf50d195ae16cc552857904322b3a4a6c67312aa2532062cad3154a220c4ff4053818a00e402950ad840e22820b7c67b154a05ba359cacb0cf6267441b86b29ae71dec6b981f495f307ec57c8c2c8b0342b46d742bd857a16027cac52910f63e52346c2090f1a1a323eecacf0dde20d463e87dca19f2cd40018a66a17f145429884fa90eb1a1443a8436a147428c56b4cb98b662a742b8453b959e14ec3398aa50dea32e46508539184a21e450450b98d2a375a852c09109d5428e4e08a7b0d69427e2d0858b065d04f62938b030279421e455889f20cb144c0218ae4863b0c742dd83fca0c72b5c2c5844b038d4176498809301b1414e56482b91341406604f867b04cd404e56985ad08963872595ce171b21296612d82571be1169e5958262876b238447685a7076a29625c1ca991c822e0c52f4fe987520e9c07e4e799d0e17f685f8e7886d72b2c7f4867106d617f27fdc2090f1a33525a9cad716a615da7fcc6810ff93ec641a885c9f5f16cc55281e3159d3e3656a8f7b009a2b32352c63514861a92649c5ad19251c162858704904b2b2432788250a6935b613b8d6c981b0d6c6064d6d89b2172266ac2c319a919a632b86690d5d087610d821d1635155e14485568c4b35b43128acc88e33d4459c8470954f428c56b45b38b662a9c5694cb38e1e17a47a48f8c964f3b84190837e95532b3401d8db694cb21bc6598ace936316345328ad693230d547d8424d813e09322fcc5f91a12171c2e98ce519c62c9c68541fd959a1da40fe419d959a1c5c0ce48af95a22b2421189908b6b2b4c5678aa90b6922b67d78ad090cf22b443388af13613fb68728ad69927324c56b4fbb9fda180a6d3c25b22350ace15990649a5b081c6d344359a5a10d2029c01100a5019669680649127224c56b4fb7a1be2b2a79dc8c71e753e9688e8ad496b7084c5ad43cb937a0f2a0b1c82102c53e761aa8f9c9f23406456b4465a13e2b2a0acc46502b13dee7bd8ad48b0f109c2c34b49a19e2b5a347c68f15ad29a68098ad0948329045a447eb88ca086c0c8457195ae1fac2b847d78fae2b3a3a4ca6915ad1a8e1e9874886a70d4c35143278e320c9a040c0bb01013c9e8978ad48fbb2b3c3ee87da8fdf20fc7dd446d88aa11b2122c7ef04893b1610290a494930d845244a6794ce39ba75ad10f1c7d39067628ad69c53007400c81f49c2f008c00f81f49c17010c5ff4dfd907e20dc13141c1808a036202dc48d00b607026fdc1470a362a32590cad5101a2c8427e47418e822b5a6f6c5090b85379e2848b248e831d043a74de38c7239dc73c8ae71c8e2e926e8ccdf0ca535fe51d8a4c909b2b5c56a90ff0d6a2b4c22b884c93b327645684d2193763b12427c103109d347e7208ad699b32a9466c4d059d1a18e2676c5451669155e7fd8556994f337c2f54ca3863625e2649cca71b362e6c52f4c819a0a14e2601cd9710192fc687f8ad697bf2a644a54b8d915618325c0c8ab1ebe2c8a5a3c8ab0fed2c666179110961f0c4c61c4abf9592016434f44bb95a612ec58e84b6815302a403d826494cf39c472f8c80935b2b2c31789ac94bb337c3944a5b82fe2b3202dc05b19d929665c6838094af2b4418f8c0294a30234239848a93b30c4c1ff411d9c2e047408b8472939704245f244d38a26134a128c2071e220942137c0a900f609ba4e4c64f050236ba4c2c9a312e925be4098b81101d22ee45d8ad692c7181408886b88ac72b34289856292b72b343878e8892473e4456748f195ae22ee1978b9b1afd225653c86b4911b2b540c7846909e51ff656a850908a22c8a3beceb50a4d1d2604389848e2b266454c88831949147e519851e8e0f14247d246e59e3e2b0c3f883ab1c523482351c32b157d1a4e0478b108cc739a45e88e9717b22f842ec8baf14623bb476e82c71d16425473e46458b421644533460d95aa145427a45bd9a262c1c71f4569913e1a4a2abccf7159a338c58390528a9b14842958dae8a4b0ae42c8820f1c1513ae10785911b6912fe4ad896315c50f2e4308dfc806314c47bf400780622b342ea8007159604dc65488a90eee20ec620417593262eac2de80df95ce391a051cad302ea14d2012cacf11a614d445080b11609001e2ea8031159a159c2a685691bd2009456880070f421e7c6f8400798822cc441a82cb176a2b3c5158db5000e028a01acad314862e62012c5d51ade00c467185d30b8e2b3401a8b0719ee33fc6898d3d1bd234bc6a98d7b0bea261c6fc8da318be0a24517887120c640e470089d900162ccc30a8e1b17862f245648d0f0e1e159c2a685570ad23a0c2e585d116aa396c79b8ae70bde0d745e58ef5114e1ddc6208ab7117620fc41a8831107a31c45a68acf1a8a1834527886f214a28ac7168619000e34ac7288e671cc639ec73b8e8b1d0e267c3f883cb15a63b547828edd17be42e45d58ba51c8a) (q (ReplayFast.packedGroup 6 0x25f28c0cb2309fa30ec2988ca099c32b3466f870f1042338429c86230daa1c9c0a48515090d45fe17f82f9106a1bd45bf50cb959a0c6428990ca8e4b01140218724a2d345a456b517d8cf626744a14601828a234c30045fd9c8e2e9c2fe433986722382337cacf0f0220dc3374d0b8e2e13da3bacd091a1638a43ba8a269b7f36fc7154f4f81223d3a8bdcad70b1a112c10381c6820f2b2c05f864f020d31e629486d118f1300e56a85d5180545e62c891778aee001c22e857c9c5b17544324b9f9c5638b47998b9ea2eb102c29a451d812236d2166c42b059a14728b0d16115a1410e714877f2085295e568842314ad3d76568916120a127667ae89d8a2e72b2c33a8c9e9f0300547c0507b842641447c0c3151d3d280e83d8eb491cb2a947c048bd94061ca2458c8b1117a23926c7cac90122108c15c8d8e9e6b0b0c49047b38f662b2a5cecad70cba2e7479a51718d2a2b5a2cbc0910b2d2dce79f8b731d3545be35188fea13714dc026888d0c7e2b42063c0c72135387e2d98a990ae1321e6438e1f19091b7e18f85090892340436f863d1f4545b6155880e8fdb1fb413c8ace9fdb2b5456b84511fd945ae56a835502d545a622e8324a2cf059461c49ab863614d2420ca3f108226aa554c2c71551245656785ad1229459676288fea2c70504856516188462e4a8afc207203500f601e80e28d7318d435c515d814e2bba8adc7a10d5d3cb60848f2ca2b31ddc89251558256038a8a9ca4315a5454667b8b072079452e6a98d7a997b1e6465e8d511686350a793c50d0be13c5e78b8e388aef15dc5aa8574940f2b545038b551e4d3bc6290852b15c1386600c80211de136c60af85b31731155e2ab8ade99db33b45334b0f88461a8c5878c4c982b220c5218f0288a7114c73742ef91060bba194cad30652130c25d4bc595a20f4c60a4bc38b1a112c2bc487197862f147998e188c2336c456544e78dde1992096d15118d204b463885b71c7e33942738acd0c2207947cb88708c2304b463885b71c7e139c5648d0f0c2104b60968ad30412081c62a4f598c6a290c38c8c3d1db7268c43e8fb311c1385e5218eda825b04b41038ace825b04b45668ad5030e1c7441a8209101d358e1448a2e825b0a240964bef8cf61ae64d386b8825b38fc2739159025a31c45648d0f0c2104b671f84e719ca456467b8a2f10e22b3465f8e291ac645448ad915522a604b48af915c825b2b548b08ad5159a04b41548d6a825b20d41048bef1eb22b24096812b0002407c0a58f6d226a2b42096c81505963d6431a8e171a1204b444f8fb30f0a144c4b68ad0825b04b48a59124a2c30d641ad9050a2bf2b541af836120a1457656a852d22ad456e007801720a145668a98acd15aa14bc8ab8ad506b62b541ac9050a2ab45548a98acd15aa4144298835922af2b5428984f8a2ab14c48a98acd22aa0d6c56a515595aa144c27c515388a22b528a8c207159d3cf679e90389ac734bc10782071a6e35bc5678d431a9a40e48218d62a07b33fc68944e7841e081c6b7903c89cb139c22284e515c525b65648043084625b453b4b6586b22d927b0c091049e42f47b0514f9376375a8a6c59d0dcd307e41a8c1ea0bb0d6c5fd485595a221544c5905c95f3036c5728af89f9f39d47e7514b98b6024c1a4899d05962b244b18a84a2932b244b189a0a28f2a6453551458a6214bc38787569efb14c47be51438e1e1c740388acca2830624038513f907e20d413241c381b607ec0e1485d9076217289eca8711a544ee4cc887b128531b66a88d66928f31b44a3513995ae08641924a639596210c5314b7f8e1e2dfa6b9c77f1ae544de697886f12b144d61898c4ca26722ac1aa8d8aa26326244c187aaa25f10944bd511fa23e2b52896cc251411281e5038ad4a25316847e883fea23f0d547c24a078a6e0d547bd44a588ae14c42528a06a23b2b2c17f862b0bda238a76ecacb133a20ec8718c9f0c6a22a445386771f6e1a94294492b9256144c7ad8db30a6939ae7358ace91d731a405f8ac886730ce44754ea1959620dc33d8ea08d9f19ec4ce86ce8fbf14e463e86730fbd0e7656788370cf60e726b4c9bf1332220c6098b771f663fc2674c83719d10c9656b85ad0ae105ee0ab817a86230c4419244cd8a6613321e5c52911160f2a207ce6f081e39c2266c5ab09992e4e56880910b2227625c7cad70f3e375a35fc4571bae3b7225fcb8f10de2e4a22ac2730d7d114e25f8e7085570aac56a845308aa35a2059c0b303892b76566814703751b261418add0d910aae1558acb017e2b2288dcad312221bac01a848e85570aac45589a312e93f0631a8fc0a22b14c427d510f828a1242600c11b011a035a5c1c4230086300220acad10b2610541fe42af8d2a2e0a155c2af05562b0a7efc5b3153a15e2756ce1100b52b0e7568ad4827304e47ef4a138b1629fc18f8a130921133e1aa8f14832304fc0c844cb933e2b0a264c4c90996133c6d743359e820cd2883cacb1076327a804cfb31332238264ccb21193220322f6c8f50bda0d1429c4c7998f24022881c155097143fe6eb8ad29dbb1124569482d86aa20b2698c8ab19512dee78a8ab695533b745ed8d308dc714243714a0396f61c8a078c4250be900ee1048203040a2aa455b870f0e3a2cc41658acd0a261a0401d899d156e1c3c566883b0002) (ReplayFast.packedGroup 6 0x2da417a88a512e90c2e4d18e0486131c6c84142f595ae2da456a835505ea13a418589750612296a185cad10f46118c8a5897502060c2c84147a38cf62b3a17acad506aa2b5c2e885cb0a7a095c04f915709f22b342818c2f2106013456884630cf62b3c2d68c1102ba40648898dfd1816204c4b787a3104e1e9478882f50a9622bc4bd484f959643ac5b489ed13e22b545658f0313762b5c4f989bf08ae38145a48355109d2d264f689bf13e22b2c7028ad51e0643ac4f989bb08ae2d246b4484f802e004c56a884f1932420a5a4cad506aa14f456a8ad716423264566908321362d2433d8ace9c0b095c7d98fee9ad327b44f88ad51e0614f44dd8ad713e627bc22b852706b232648418d6915aa0d647c6846315a11aae8758ad5137627c44f989ef13da115c35589f113de304a355cb771e063fc456b8ad50baa22ac185830918e62c843a987591c0a2b343558765159e1d8489c917915a13fc656a8ad70baa2fac7f85179994a381a781c52d13463c0a8a7c63f21e5452e1e990f285b30b64566514198262dda894c70f10261c843ad4a5b95aa3d5c52d883b012e1d4a88ecbb30f3109f616d827d013609a24b0cad70baa44e24aeca0512c2257429c50f58e364072879c5ad040e45e2875c9ef05dd43766b18af6a1a326644ba470b8fda1c2a866cd4315ed42ae8558ad48fa72b3c41a87d2a173027c33b867915962b3c170821904c542ae28990dc967322ac1aa8999067112262468b39091141e63cb880e9b5b3e9c6808daca0732b3c6a2886f1a9a0a5a2dbc5b71a26345459490c29c6346fc67f8d1522a233948614e1b959a338c58390f49be72acc8278b0719c9183e5db860e8bbb2b6c5d98b330f3217720c5d1bf031534a67188d289a5738c46954bc99c622f22438cdf310e1368e6f98e1a9acb368c4384d3d9b46386a305cd650c1534ee6b290388bf317e469d4d398bf234f2005c5f90015171e2e38d3a9767171c69e4adb8b8e002a312c62515b52b7e3128ade9567189469c428985122aca433c289176516de2db8ab28dbf145429884fc87770eec56944bf86aa1b7a21ac435097d0cce4338acc832f065c19942af855e2b5a63cc78318f13b6e17b8edaa0830bec88e4ff9a1722b5a18ec31d15a13f063ca879321993eee7fc8ad49f2b3ecc7ca47dd8f121f727c0c4351f75369e17b8da69d6b227c8554e3f8e1e20c440f881a9c33271c8cd4de1a1e62b52690cd2115ad35b600f8e189acf450456a4d5fa29e2b5a5e1cbc315ad225644a8ad688ab11545674d5794f244a20c8c203032120b64168ad49397272c5644d518b2a35b243ac30510e934b654c90d09223244456943579bc22b4a029c35700a5334e2258d2c8aef15dc56b4cbd80223e0233ac6750f2a1aba0bdc20302f5304e4ce8c12801f003c8754a2f813e0bba475c8f506691ebe7e08aca8ef32b2c6388d0f0f5d1aee44f8d56850f33fc1438d128c1f2ccc307405f83f6017c8659078841b0d6410645dd9af61772307d14b0bb916f61568df9113e17ba156c5bd19ca174c2e38cd30b7a33942e985c70d762f046a885bd0d761de45e08ad5055a0a2471f42ad959a35bc0c382bb055a33942e985c71a7a46ec8d88cbd0512317c3078a2f19ee23ac7bc4d519a5e34ec6a982891c7d334e8d58bc10f3233942e985c71a7a0a2471f42ad959a35bc15d82ad15b91aee2de8ce50ba6171c8d482891c7d16f62de85c705122eca2dec00b0b7a34bc8da91b7159e46ac5e091b31a7a46f456b8d5f15a916f669d8b330ef22f046a98d6f236616f48d98d6f15aa1aec637904105122eca2decad5057216f456b8797057231c46378837134602fc897828917663ad48a88ce3188626146c1908703ba34322dec5b717663ad42de915119c6064c021851318be469c0c589a31cba44bc4c29087028e07740e246bb95aa357c6a18d511ace2ee48d98cd30b6e2ecc2de904115961aec62f818a9abf46e46af51bf8b6e2eca8dec289176616f48de8c5f234d46f63c68daaa373064c15c85d5055630ca6afd1512372357c5d951bb9a7a34e458951b79a5e46da8dcd1051f32454467185d2a36f1e044108c1ea36b35bc3bc91ab16be34ba8d9cacf1a8a21bc63651b1959e350c5748c6c8d93042404680e2850f0a1c714877f0d9141068828cf722a233fc56690411f32350c6a851af90421e0460f51ad86362ae28d5cd45159e002c4378bbaa353002c69e8b32a34f2b2c6388d0f03153a7e6038e9ea34b193c07148bd917a2b32194cad308920ca28d1c88317bd468680a86c294b7013452d519f83be2d5a352c7190d49350638c8ac08d4b20ec352480b901635028ceca431d352d6e0098b5aa3371bc46f04c638e1e1c746318acc88731bc421c5199840e1b9a66ec33919b943e65218f3f0bd214e255ecb930a4d177e04885911579053e2ef89a9029d2af61088abc88b7116c20d4d41a1f235025fdc31f17f53f7600a800d20a23f7201ecb090586050429a864f0079040609488a080b7040402d4e8d974e3a328cbca43219904f661c813ca32b1a0459141018342121a023cacb0a6a193c0238100a327081c65a51919dee149a8c7c0070aa9463641f82df1881462e0268ad0a31310641fe51878042006415c88d301160804577478f8f1e36ea8c2cacb017e0b847874c6195ae18fc63051839156)))) (q (q (ReplayFast.packedGroup 6 0x354c6bd871d156e2d347018da31c9e398c73b8a5b1d86066c6b7818919c6174c566819522a22ecc4108d2f1aa635ec3078d37160e33dc6b184bb10e21c7455b8b4d1c06368c4ff8ae71cb62f2c30986390dca3a0c7434f0395a22ed4168906f084a1cfa5a2cbb5084641ba331c19b1ade062456688211a5e065467185d322a234dc5838cf71ac612ec38e8ab7169a380c0168027118a36fc33190708dcb3bd437246638a12066c6b78189159a2084697819519c6174c8a88d37160e33dc6b184bb1766354c6bd8ad70e3a2adc5a68e031b4639145a290c115a2183c43889ff159200ac013802f0a7a3bd43318ff905e62dd41268f03107e0e42331cad11c8a3c7c33189870e7d0e461c885f28cc72b4c3d48ec31bf2293c5cf8e4f1d06198a788c457089243fa781c9991d6a44bc1c04e8d9ea23dd243ec87d06711b0e31486c2999f0244667406b80d62b3a321c64315a139ee41f883504d112f641084bc9c972b2c05e8046937b1674048914d028a09cc4de4e318042007c00c82cb104201d45644e059cba07d26fec8ab135225d269ece011a79379e16181470a1607860bf81e09b972b245658d0f18be31c46b78acd160e338c5a68a3716be35126d3c2f104b62ddc6d34d69959a337c29c86231179349e2d6917d159d345668a8acc9a2f1c3c8144d159042401a685c2211b2d321e643861899b3269c66c4cd19c06293a662c2f305ee37c264cc50b1fc1314634080608bfb3a342fe4c2b95aa37ac5aa8d0a86e304a41b84bf98a5e3d52430c86117f13086567900b1245287650e853891d72b2c31a88eb0c21302e566817f0a263082512cee5144a3b9a4ffce2f13fe2f22546c28922a23392226c527089a04fc5464b7d960e430c57b4b6984e63e0a349c2750d252d2656482c30086146c57c4b2999ee38c2331ced50cc52c3e6b98af694b739ec7338a29a18234a44ffcf331c2927ce72289271c8d1ffe565809d00aa193c05d87fe80a7014c29349f18a4e2c0c7b349ef875a46b226dc53116490ac60c382b705610e0e6ae838285030a0426d8cd092d720ec387896a93db112429683551bcd26f682d824881c32b2415c80e0922b052436e858b1f59018605380608b3709d4239913c8b2b16542cd48af8892122a452cad313fe244468b42898512344c68a8b291ac508fe11f824701b111f6693847c8f4b225c19647598f02372a386c99919b91aae662896a8a2f16942d58d5c897742347b78d3b095f21bc866447d9d0e433c73b445f9a2632ac2db43cf95ee32ac56f43438b3a3bfa195c45f06561c32185cad30a5a12ea060c5630182198217ac5f5084a282c56485131f86010c5ab8141158a022c53b401395aa26ec56b847d0ba2172c2ea83cf00260bd4875809f13e227cc4f789ed13320d0c4dd8ad705ea43ac04f830b133222a44ba430b86162dda1a1d08906862ddc567834b1bbe2c3407885ad040e3c14257851713322c3428985d516620b2c2fa85d10b96255c5fa8ac9014e39840218d8914ee44a46218b568a2f336c56844af959e2b346208d891592029c030447d802627c44f6847d21122dda23ec9bb15ae115c85485ad0dfd025623e89bb15ae115c28b8acf0b5a02542578c2b040e15c2257c47d095e115c04a83cf1e2a095c4de86ab22222b32355c4af0a2e115c04a83cf13762b5c56785ad21d611f41a4834b0a7e0bd456a8b212156144c25684f51592027c56b8b0f15a22a2435581650f6d1aae7048c510dba2084326913e812b26ec56b8517159e16b425790eb08fa0d2c29f83cf05ea2b5422b85f516622b2421282cb10422b3435585651cb23134289804302ca2b1461c91571b8e36dc2568a77012a2c12355c4af21d611f41a58b3110422b3456485f5084a14fc1e78ad513322c3462686ab062a30e2355d0eb08fa12bc1a58b31059620845648ad513762b5c28b8acf0b5a115c11586608a2f43ac33c847c895f12bc875867908f912be4dd8ad715aa175487582f5013e115c56785ad05c20864134823b0af111f600989f113da42245bb43cf915626644ba43438cf242245bb421d95aa14bc446401380260d5456a401380262b441e78acf043a2b5429690eb137e26f422b8b21159a013433c9196802711f44dd821d15ae164422b8571095e43ac1e78acf0cf22ddc29e8c5d15aa0d0c5668017002614b41aa84f31932300c05681631c9511f687583cf159e26ec56b867916ee14f42319050879f26ec56b820708ae08744dd8ad50a5a0f3c27e8ad70b5a11f42bc43cf86aa2b5210ec21d137e054a10ed0eb114a26ec56b820713762b5c56a90eb013e0bd429f85d506961aac407883f0f961e8c10e8811079e27cc4f789ed08ae406c41e87a5115e39645648ddf0bea434446c84450a2e1d644278ad108c62c3c31f812b159a009c46248af93762b5c56a90eb05ea17541a586ab013e203c3e589ed13de27cc4f885ad107a20441e785771332406c4ba897b1296145c22288d90eb2213c2c88ad0914b19e4567484f92a61dac51447a595aa14b45f347a38436245210ec83f163620d4567821d12291aae35588ab133225d2355cb7d21d60d2c4dd8ad715aa17542968457188238cc566430b8cf2457c56742f593e227bc56582f518262dda17acacb13e226fc4f6830b13da27cc56586ab15aa26ec42789f11e0626f44df90eb08ae) (q (ReplayFast.packedGroup 6 0x2f4435382de8d1b196c0df864d2099158669887f68677087419b8c1d168a158456686dd1042087419b888306462b3c56582e90ea22b3c544878b0cb606fc32a864d013e309419d4561866e08745648acb15aa013c60e856111fe14fc5a24561864626645678ad50fee2d1c4bf8425175a0d64564804315961a040958c0e86470c8c835428b91062a944a68c251c6e211c46786ed051511d63de87ba866f2b5456989db0a5e117438e817f03262b341918acf0b5a2aec88084750af10c8e56a89db02fe2b340c98b5e860f120c1bf421d860e0cdc191821d15a22b242b08ad50c562b2c595868d15aa2cac0bf85130fee44542b9468d959a208436e872316e2145438e8c3b222a15ca2b0cad5159e0c1c19b8323043a2b445648561060e2b443158cdb1595158656688210dba1c8c5b885150e3a18ac565804f0d1a23fc4288aa51332220c2b0468d89ea44542b9c88316710c1e10e8ad515a22b244ae8883060e45a431a8acb1656387c3a8874b17310c1e10e88830d1a2b3456a8ac915a2108c5678781154a30a43a68acb009e15cc23488ff0c7e021c428809f060e25144408591080515ce564868d043a2b345678c290e9a2b2c56a804f15a22cfc5678aa50f02220c4cc895d15aa15cc1e983d10c7e040c1778aaf111a19e42988fb319ba1f1c2c945738b2215ca59fcad5159a0d5462b8b5e8e9b2b3c3c08631106e19aa346cad115922b54289817f13b60874346863515961a8c02788ff222a220c70f874b17311a36568868d15aa05fc289821d0cde3094252468d99b62b2a252cacf11062a9469884a516450df60218423063e2e0c59f837c8cd719ec552816f0d9e19ac63e8da4843b2b5456989db043a2b443468ad515a6276c0c9817f159a2d7c567468d82fe2b3441081950c7e1174346874d032d046e08d86b2988f2a9433c82ee85bf0b7c40b46d985f60c1436c481995aa20644ed466b8cd614a2606d08d01f92f4e5cf8e4e88bf33fc22f4593959e2a9462344858b26121211ecd45047a2b3a5e8c6a10b5e1f3a5d6c13b0265129625284f6968b18cc64d4b2b809e45ba19dce75067609b24aec78d16d51fd63fa895c8b7316d457482968b6b413c81c433b82be3d2a198c3310b6a0cec2dc4aad9c8e4302554ce2b1a55296e1558810949f03f45598d4c8bfb43642fe44179cde105c73847c99c021f22203c631203d0296568831f080e1c1c6f680a51c2508f6827823c9453413c84649f1882607d2391c33706461c8a3e4cda314511f1e3e487c71731276e56a845d1559274e56a845119dd26362978f5692470c7c60689f0918b115c3fb48a3906e01e23f0c7e11dea276a430cc4f16aa13e2203cad1063e162c20343ff95a20c7c2c583fe90b30aac6b747ef84323caa3b6c42512fd09be1378e608e232b3c46987108dcb2b3c00c8f0a84b3097412c80fe8c232b342938c39006d135656f8fab1bf2405c59586188313167481940d19076184205bc473115d02ce56480430a26419482b8380805f050405940278dca00bc41d8acb0312011c01680270eda2b3c103858d0a12114456480d11a8e3e4c1398145091a13542c080b70b562c123b6c4250be900be0238189159e081c2c686e5033600b4013802f0e3a2b3c284896f10262b2437382cb15f210942fa418983360624566871d106a00bc013802d008e1b945648b5f0b1a14242288e4d1366442c57c84250be91cd65678d4510de274a372c89f133225d2331c58d0d3d18e63cc8d5316be34ba2fecaeb218117764378df689972c1c8278b071ade03cc5af876d1a8a08f66a680fd90de3dba079cd2f097503b65668b071ade338c6e5912b169903465648d471a96193a023c19b09961c74023881080ef0c7c1c4404795ae14f40238777114e218456b853d008e1ddc4538027005e2b247f58ad1084636e2023c53d15ae066c3bb871d005e009c015802d03122b34671819519ee132c6b785d322a22ecc80687991af617743c686f918e2430c583904f1a5e12ec4388acf10de351457b8fab1c06368c4ff80471bf2293c5cf8d2b114e14243cf87a104122b2c78f8ac918be2f4c1688c87021604247228e511cd22f4403b810b0a122b3c29e8bad01e603b46a5837f11d2248c1908b1d047901de03b89c510b2093419080fd06fe2ae406982ed01a210ac8ae4077a0563b0c76a8ef500ed08f64da8ad280ef2e9c2fe8e7d0c72184c55440478a7a2b5c0cd87771146132c38e86f9159600b40158813107a20c433184cb15ae1c740cd8813107e0624566900d0f1a1be45678209005a00ac578807701fa1b9411e859d16d2011c12683288dcb222456846638cc626a458646638fde44ec4cc887b0d762a3c3ce898d0e690ca6569852d0651011e0238ac88997132c56b879f0f42054a265c19b1ade062467185d3159a06548a88bb3104234bc6a98d7b0c1e34dc5838cf71ac612ec4388ac9005a009c38e8ab7159631c45a68d0f1c06368c4ff86630dca317c4108d2f1e3e396c6af88f1159e351443785fb1a52399c5e888c515a22b9c77a8eb51bf218645d284cb1b7e39445d344cb9cfa39dc26548c5968a2b22265c61f0c72132a372c8c51c89198e013802d159200bc7818ac9005a009c3318b451c89198e5738e5b0cc6066c6b78189159a2084697819519c6174c8a88d37160e33dc6b184bb1766) (ReplayFast.packedGroup 6 0x76e3fc8bcc80ef146c03b419595ae2a743ea418f8606370a081c8371881025631e8d5d011a1052004c009113e4342029cacb133a3c8a004c00915a90126567815d20a900260048ad30a5e012456b878d0d7e195c1ae8fa509f22b3428a8c450e1e0252024c04900122b4c22e826b133225d2024c049159e2b3402985d516bd01e67068df909a9014e029800913b62b4a029c049159e2b340c98b5e809300245698053159a01244cc8009159a208403c8781031e065a03cc00915a614bc22e86c700a6081c2d6815d05322c140818167047645da024c9db0baa2d7c1038ad30a5e11742d6815d1baa2aec1748acd160a01e414c81290e1e14d402481db0ed20b64286898d0d0208d43f5418f8f9a1f2c569845d0a5e1b1c4428942812b1ce416c405395960254565899d00122b4c22e805304d625d204acad70f1a3cdc8518677220d014e5668053159e2b340048ad3159605742d6809515a2063c2ea8ae2831f276c0e78acb03262b34029882100122b4c42e91070412200204ac009159a1c3c566882115962b4c04a8ad3032a063c8a7409593b6175437c4053959626742328a2104390026004895d15ae281c566800900a602541b987811042257456b84750baa38f223ac82d00110f1e33c894286e72b34387895d15ae14dc566804d15a22b3c5958355101a175427c850d0dba2084395873912dd025604a819316be2b3204ac053009e0024566804d15a2257456b818f0c7e1c5c21186dd10420d545678b2b0d46040c1898c19012a2b340268ad10846257456b8acf0d46040c18981930e2e2084274899116e21ce44b7409586aa2b3429b8a350e4a0e3c1c24053959a257456b8acb133a02540298a21094a1192029cacf15960024566804d15a220841aa853712ba2b5c6ee91071fca175462b82ab013e223423385d700a5025604a8ca91595025656681931596208445488a71f0e2172004c95d001202545668ad708ba09ac4cc897484d722ac7d24095a0d602545688009159a144c021817f12ba2b5c567826b009e2ffc467426b80122b2c04a8ad1159a32a44558b82812b0024566851302fe26644ae8ad7012a14bc22e8b0a812b0024566851302fe26644ae8ad7012a04140a986f3216614c443088ab12e902560048acd02fe257456b8acf012a013c2ed81530bea14fc86888ab180e3ce204acacd0a2605fc441899912ba2b5c56588411b8234c419e897b1e721e244df8983131202545aa85d51616302429887d10f6a0dcc241909d0cc102564ae87fd15ad002600487890f16054a004c009133230a404a897482671b346764095954a3ecc33c82ee80130024099895d15ae19ac1358b5515a220845678c23009e1a8c04a426b92ba2b5c41085d510ba2b2a04acacf0b5a09ac87940098266257456b866b0baa002460e8475159e16b404a8acf15121b74410868c812b14a409980950dba1c4c37886ca82674344099895d15ae19ac2ea88e7114e20845678c23151222ac36e888311c21c5c617865b0bc63104103864d013e0f1c13685b302be2e64298850910c104ce0998aa518523ecc33c82ee826722ac4538132945f10642d7413395a2257456b8b19159e1a8c410866b1846013c5aa8207157a055c0998235160a09b42d98a2e957b2b44211863f15792c664ae8ad70cd617540048999159628842198b19159e316c0498ad108462d5428483ff0b161c1c18f85990b86159431f83fd10a604e40d18cf884d70f4456782070c7e309c0ab823504d5238641088108ef700246dd8b1889ab321c3bd84d48cd719ac441899911c2257456b88ab0ff9238652188e091cf30a486248519c1a31c45658851190d166618f905c8a0f238c5cb88e6884f141c2cc842705792cfe4558b249673027c8834b0f8206276a571c8211442261445388a91f0e308c58c81bf013e169a526cad70b1a2932557cdf9199929ee62f8fda88eb1b743c0800910422a2460e8b191882196c23a81be949b2b5c2ba822b06f24142510c781144128965878faa944320dc87e4a1f8126432250ec8ab1309161e288858684ff0f141e4827e91ef23dc6994a17913e26124a2cd91208d233e35184230d0244d429348818dd62dfa346c2070d19214680b874b0506364213dc27b0c79189e3bd877f0c4d21365108a2515c5211e2c687bb06591fde70690d90ac11f1e7018e151b7d1ef62c684708f7716347a84751958e285a3a6c81d22311d2e6ad87ed1ab11c8e01180211ee11b3617c82fb120d1a9e1818305120d19b600c801b1ee119ae10e84a50caf2b5456b878d086515868608ac70f91129610e8ad714f61e3442688ab0bdd0a2e5268a1f1439087610e820705160874104862b0c621294566856115a62b3c41b8c290cd5189e79881f48ac32b3c1458ad5021a276a252c28b0c5612941458ad5159e04344ed44a595a619bc6128ad5159e043428984a485170874103828b159208745658ad5009e101e56882110c7e3d72145cacf020a26642038acb15aa0874564804f05160874567840713b60a9c5af428b95a630a460e85290c4e1424145845716460d64828440795aa2b340bf8acf13b641aa19dc66d0cae401219bcc0115910c8e18082f916690b7e342886b10a908763168ad508a2087419b8c1d067618c47c38b6306462b3c2b08acd104237042038b77185e3b5c36686850cfa))) (q (ReplayFast.packedGroup 6 0xf761f983dd07d92b6e2288acd193210fc0d0850b028e16341078187056e3ab21f6cad310f20fb47ff47b98f722b5a55dcd2f202e1c8c3368f711c762aea08ac11515c1294667b8a509577397430c44a7959e0b84100801f004239ac58e8c20891b1284253848c905f34bc40c8d3719ee2b346728d63105d2ad6391908a936f2b2c4db91731eb114ee8358835002630747e0853a95033c145404a9b8e461a9c81f4a8d8d4a0cf2305cb73191115867068d7b1f1e15848608f6f0e963642257c297095e182a540ce6b1ee126964d28a4094a32b346718b0721b9293618d911a8f8f1f1c7274a3f948633d2518c199032126365fe898c8a3f3b244c645059cde0f6c28f44fb8a0a3bc427d451f959a2cd4676851f1d11276e41789db181a347431247519c1a1d4430c4a21858e2f7445c8ed493ff1ea474a49459d1e286c270894493b703f441740c99d1e032472f8ba31749253637a8a430c6a210c39b486d959e2b4c37a8a4310d9236e31690e690db42a437e482f9a8635345678f6f1caa12ea40cc86715191f3656b8a9d0d6d1e6669c879883bf077c0e2477b94fa1e1c54d8a6a8e8f0ecc7d14585909e1762252cacb18e2343c31243c7953a0f1a15ec5850579048624184a480db04840364717933a3bea1e6c99d07990876552821c8db3351c4b98dd88cbb405c5d3450d95b60a221dcc3b91991137e81e8df6850f351488e828718d9135657b8e05079d129623f8ab88867236c4a1441195aa175456a81938326276a205c58b0c7e2d4a10ec883133225320cbc7ef0bb10296205841115c10256568831f08460252004c0a500122b5410e8197163d087656b865d0f1a115c2aa843315a61424698852f09f1065e004899d15aa02940cb89750baa229c4548f870ef5065e56a845117020294004804d21c62b5428484510012065c569821d0e8d065e5678a2108a22e046544009814a1c5c2aa8b1f0db22b5400484511596013c0cb817f094a32646f38e9f09aa26aa0cbcad5014a01347068009216a37e43e685d51ade065c63891bf1596343c62f818b223a35ec7c785bd13da17442e58717231e3514741804f0db20ba422889991dea2b9c761850d1c0227fc70a846d1cb62f2c74b84df1c8a0c7c75f863f12ae16bc52644df840e3b0c3fb8c971d16163c7638e8f1cc6393c7158e210cda1b3405384df1b3a2aea2c7cec30b1d1f3656a845113322e044ba419795aa1e040cb85d5104238f20cbc0a50e2e2b542848451032d1b6658f80a515aa14244108717159e1e0422881970baa38f20cbc8831332212c0268821154a1e045c0897f1312246448b86d90e1a28fc51c9115151620bc0cb471793321c5c3c4878b1f6625d238bcad515a61124284852f0e2d1e963e587cd12851c5e4cc8ad508662c2a380cd9f1f29106e56b8a8f0fa90ce62c5903282af146c3d240a595a202945668157133225d20abc8ab113e2e0a052c0a50836055c0048b370671106e569841b08922b5220dc0a502ae2b547af821d95a614bc410878d0e2e26745854157814a00240ab821d06732b443c687e9063e108c4cc8ad50d9614242478d0106ba37b46ff808d07fa33ec8d1421d82ae2b44211831f15a62b2c10e82e515aa064c19c870102ba14bc052878d0d96142420d85a1213e366c55a82a909f5106e052821d02ae2b4c56a852f00121e34365850915a20c7c2118acb05ca064c19c870114a20aac2478d010986193c27d82a115090ce6565800915a62b4418f80a50f1a2b543658509159e427c24784c31a02193c10e81930a5e0aac21184fb05422f940b689ea843b02943c688211661055e4cc889f12e904362848a80814b00245688ad515c628c42848599021a2b5c211833915a211442c580290a1226746988975026e02946ff88a91f0e15942a9863f21fa055c10e433995ae2b442288509063e106c82f410d933a2b5c2288acf0f02043441b8a2110da13cc40c8ac30a622b4c45588831a660ce433785931b7a2392518cae3113e32a2473c88319b1163e4738cd714621fbc2c785d895c72b2c56b800915aa11445688a570a120c7c027841b0c7d2b6e655903c8e0300fc3808384957b1fbc2ec418b8b6e32ac0c54805934e331c4024abb9da60b1c818458f8b1e2ace5ee82c70f523b4a527cec711cd1c5e0c98717102127b67068bc7158e359230fce770c3d26fe5f18eea8fe31fc45ed498d8fe23b7a163c2c717b5239e1638ede91c339a473e48cf9cce2f3a451cbb71775223656d8b328017002c59948759e3e2f82430cf1f1761213e78f8bae905b3c845f048019e422ec23f7cf21175d11064ba844112ed1fae04986ae85eb0bd456646018036180226ac20509a9063e17c818e8fa33b0456b47b58a6221823d1c94f109d129601084a48e9b1e043a646d990421b62393c7ef159d1bce4c68ad48d97114478840d181a22b2a346cccf15a1173e1798eda884f173c21345878b96161a2d3c5a7159d09f613e8ace86570cac569467996a22b52335c7a3159d195e4f68ad48c4b14dc312444f9c322b4a0c8c44f032117f617f88748bc717f43fb453785122aca286cc7119c616dc62f8a4e89d3189c03244d582861634161808504e60952252c01908eb0b0c0a38415811608ea1b9c9a71a690a663b4872684d7021448f423b840e163481a418b8316344a10ec83f1145) (q (ReplayFast.packedGroup 6 0x40da701cacb13464382700cad70b22083c5a94b0b8bb62c2a367ca9d0d9d1886310914086072b3c17c83030fbd37de08c80b893b735944ed47038dea2a744cc8a591486220c623919d0d2a1c0a6f9cb2919ee2b346718b07218640da157cad708f229641574de39d16161674b85849bb3311c5a24bad95ce424a5a2ca590d291b8e3718ad48c4f22ac4ba44df99c6174c5668c97148239bc7388e5f199a259431384de88f311e456b462594b21892461c8c3116a25fa3c8cf8f0bc633343fc8b451d2e19b43668bad0b090abe3c882ae968b288c74b9045168a1612386cacf05c20934131444b88a2162c225911b0e19276e7e587c913b5372e5e38d650e461a9c6b985b49b87114456141978fe2065a63ec82d18fa176209ccb03187204e251dca3b21ad16167da82c70b0936fe70690d919b1289639186a7195628926ded04519563eaa627d04520d228da2c2cc23189e16126ddce8f133e368e8368bdd10ea368c2ec427fa08a09fc3e342839af60a0a6d2cc23109d2ad63e39045156a3eaa6d1c84f1b3f308c62b8d2b198522de72287c71cc622da6a6cee91a5626fa470ce6311c23a2c4cf8e8f0fe241b455e4d4b9ede410c6764d3b91be23644be49db992e276a69bcfb518450a0e3fb82830ac134ce3c28f591c2d26de41a8a43136d34ae4ff8ec2801717e40054d139a72002a67fc50d1a7133e622f8d38851f2aa41e2828e99af338c66b4179828a007c00d847302f133b651480fd219a34ea655c7230cda38ea147caa9051e331a520cc9716562b9c6554a0996762cac7318de28eff05d45d28e290efe33b45d548b79c8a22da4cdc99b14811c0e3818a0891d72b2c4d388ea99eb1a9480f4cef813e3fa2674c4590dc218fc7524c159332305266cce0d179a2f2c563cac71999331e7069049198d18be3178aca87bb40041ee853896c735145678aa916c6331a4f8cfab202e2cea225c44b064908f63fc8fcb0f9239bc7388e5f13e208f266bc1750a3d333e6688bd299972b9c589487d90fa14e21a7c34f1c0d22de45b830101911f1e70687c6916f39145688e8f116e032670680c899931ea47698cc296c327445b085e888fb3ed45ee882d0bb21fbc6118c571dce332c23e8cc2957b308c6138abc998f2aa45638b9e99832cec5638b889957391c8224c9b91a6029c7df49db9d16267c5ec882d13b617620cbcc23184e065a63ec7ef1793330c62b4bb39dd2294a511ce5b1791226e51484ae9073399441c486b90d6288c44d44e990ce062c5d9888d0a6e2f046bd8d651f961fe47378e711cbe1f244b284e893b73ed461187ee901734bc4ed84ba8bf73e044058e030bf505e600d801f02f10f3617f830507990fb656b825b07d91436433850d1031117e59491bf08bd2186777886090033bbc4004c579dde445a529ceef14a5313e7768860984f3bb44004c239dda445a606cec91db130267018da2905b3bd441648759dea21d22ffcef50bfd233e71788ce97932f2446747f98ff2233a5e5ce2f17952f365e48bca96272f245e645378a6e2c4a603d04f16252e7e5cf8d2a97132e7c7284b3b9c563942571c2cb057220420e0c1c1159113ee27d8ad493b7301c4ed47df8f021f7a258c20115c50e2e1c58ad6886312c421840f3980e03ca498cb891261180659d8ad68817102c56b4023804618020fcc4b103f127f62ea89fc8ddb2a943764b7995323eba143c287159d1c5e38b8aca879f0f3c2ab47798ef22b2c6388d0f0a6d085610a8b78980f062c6f94c058c2a27b2536cd7b0c1e27b2535ca6d151e29aa600cad51586009c82f4bff9872455a5fec9991f6625d23c1c99919162b3c386853910f61e0c3eb4bad975a3a2a5f2c27d18fd031e1e980c6907320e429449fd88ba27f25f1c7ab0ead2f8631688e297b70c6c7f94bcf9cf63f3a052c0a507f92eee56a8513187219e25b1cb63146d2d2e5a5861894c7066456144a78032129a317c62f14c51e1e56b8a7d0f0e1f32593c201150124c65938930976f229c7f54bb1a07e43da0c5c18b103127f61aa89fc975f11248ab4a9b953628da37eca590df90a0e1418f6e83cb33dc30c40f381e6079425d48398dde20e25cccad71732297a3a2c7451f6d2eb66768c96974729e42aa8ad294f314b48a1474995ae2a644dd8a790e912e6e04f864d0c8d2e665cd86b696c71c8c3538d7296972d2c80b4b51a1821f2439186a7207e08f23f2c86705122ecc29b8b131af61f248608a9b00c91f8e29b8d4c81bf3a3c06f8b328ddb1e043f186ed19d11f5e56786730fca1f5a3efcaa50dea20d43ef4b4b8e4640fa5a2cb2b1d152cee602832496672e9c73c4b2ba12a238258ec2ab1ef12c663f68cc086a32b3c56988350dea290c1a84b0b983a465a576c04d19c92b8e15b82ab167504ce6c38132956343b430c491d828e16347088ae320590dce33b83728d631ac45454741923a2ac2312cc470e8118262248da889ab34bc5678d4510de13547d5438b8eee0e2a0bcc0230ed205e205bc509016d12ee6978ce3051234dc56686250c123dbc6c38d2f09763dbc099ca650c4d0456336813282273b9477389cf20561374089811495c726ac0a28aed0911163e7618ef50b1e3a0c7b5407180e22b523cdcacf1a8a21bc528907c896314241aa831b075a0e1a038c52d00e10fce2598b4b09610fb6178879b0e9d) (ReplayFast.packedGroup 6 0x23d43b785690da225b20c7c0091486021c15586351076041c2118acf0cde26dc70b894d0dea366456687550ac60aec02186c90c75021e0838acb031e087c56b8463017e108c56a83030baa11744fe83550a5a190c26785f1159a215c6018a350ae2143c2818821122a0a7c04387250b52168c215421f831e2b2c05f810708462b5c0048ad50baa384422e8acf0f0220d410f853f010e08842eb8571013e16cc4cc87d322761f5c3778c3d1f6614a47518ffd0a620114279829f01b1087e0c78107043e2b5c56a845d0baa102c561442b9b5e038a10fc18f020e2b547088acf00122b5c22e85d511562d041ad83590d02365c10f84f3197214c47058acf0f021f5c4cc8c67106a1c3c79f8ea30f050c0e56b8ad508ba175418f858b0a123d942058ac309e60c0c1e9857a88172b5c2ea819b03320a9c205430395ae2b5422e85d506b60d646cb821f09e6124c2b8418f95ae2b542ea8ad3060608640838acb0d46063c02888ff1c3e0d5417080bf08560f441778cef180510ae6918ad486932b5c35188ff04321754716801718b901460288bbe86832b5456b845114c50c0e0c78107159e41ac5678ad31dc619cc55286f515aa0d5456b831f0b16319444584510a1200c46708a191f4d063e569818f0e32176c378810715ae162c0048ad314862b541a485d508a214245678c6706063e9c6968883106a3284452418f80122b2c0838ad715aa063c1a086a30122164471683d113b10d2656a87e7113e112a1a0c99915a6290c5678c6721523b8c37a80c51f66465c3398f9f10f90b7e5668ce316f9063e2fa8ad3020e246c56b8ad50baa162c2288d2d1bbd041e56b818f15aa17540838acd1f322b2c16f8d311ad50b7e5698a4315a6002456a818f15ae041c5668f9900860aec4cb8451159620ec56a85d51a3632ec36886350edd041e568810715ae2b542ea818f04321c3c41086dd08560d5415583490a62447c2e6845d0b5a3c9c42b85790bce0d04392829f0d0a0b7c32f85188b9b0d245218ad286932b4421582ab15aa0d5408386dd10421c3c56b85d5031e08641a4845d0b5a27f479388570af2179c1a08725053e1a1416f865f0a33421411f434995a6041c2158ad506aa00242ed8ad10e1e063c56b8c1d216a26641a48acb107618d46e08f4114d240547d98c4911fa35840228c2c8693176c4cc86dd10421c3c544821905c21464401897502a6232c46c81bf06760d244e8809f0c9a4204767919c8a33266438785e91e7e1a145e88ddf0f5a1cdc3ad8a91154234ec3b3868685bf0aac36e88210e1e2b445448d1b1e4e0b641a0872505bd10ae56b8ad50baa063c3dc81070dba20845688a8915ae2b542ea818f0432002456985db183a3b7460a88830a523e1c0df834916f2027c3268ecf0069041e56b8ad50baa063c228842b031e2b5c56a85d50f72041a215cacd1f3233c46988aca820f2b4456a818f020e002456b821905560af422885d50afe2b4c2848a4306aa3dfc44c82a30a4614cc3878999074e0ea4215895112aa25ac7c58aca88571a845e8809f20963fa2083cad115ce002456a8ad708a22b4c5218ed30e1e2c1c2158d45031e17547618e450b7a3a0c67b90b5133237e472d8107107620c441e8acb18e225ec6878f99237e2ca467c8c5f1312260c6718287086a358c50a85b513b510ae56b8ad508a217540c7851915ae2b542ea818f08561ee45694519959a3e6450e8aca885700243878835031e2b445218dc90c36328431b86ab0d0a2a943ef8acb1e5221e417089a915b1063e5688acf17f61f74633810515ae2b542ea8acd10422a2436e818f00121c3c41a85fd0a72337c31683410c3a1a0c4e68c7911562fda16fc2df19bd0af621585190b9a0af23eecacf18d22b5c56a85d508a214247138ad113322fec56682ab0fba14c444e84f311560a7c4bf842502da30023eec999159e04140048d170e1e20d479f86851e8e322421b87dd15262a8c43d8fb30a5225fc319898913062f8a713c00917f62b343878acf106a2b445698a43194237242fe87de97f72b544cc8ad708a2175467888ab12e9287650e8cf088b3162c6ff8bfb08b137ce04385d701d6038a6bec999191129a63b28d7c8227044c534902a81fb35145678df301f92f6e7148e53207e150c5ed4ab5a08a1a9c55a4d158a36042c5ed864e9a17042c5344cb19c2637e2600cd85108d298e56b85d514c630023f3cad70baa142422585990fce22ac1e883d31f4129a601f83b321610c8e3f78c2320da3a3c19180c891170d5456b8509063e41647bf46ab954a210c4ce83cd0d5521a66758c888c9314fc340410780123cfc567821913322b4444185e90d0a16bc4a48ddf0c9221a404f8a9115420b84393908f0e6e3aac3ad86370ece1d8c0838687000a32c487c4869959618d439b815f1332305443485cf0a5242e430246d58d0229da368cacb0c6a268c45591331c4e21dc2f6444b9c222b4c5218ad7043217542848451063e15c42d988830895190e10f8d0b00650cce5688a7d14d21e3436589870baa3e646318acd1a2a208432183330daa3d8c368865b111538668618cec80b7142c0a3805b10bd008e15c82010d2e008c32740a39c3a028a70ac81919ee353c3f14e139332227c4c3897e9c232b5c22e89609c0b31c45948cf71fb61f8a68ecec30f5216123f1c7e31a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43439285c5105612ac055818f09ca468a0c7cad108462fc4048855d07fd02ae004802b15aa008c44189990f1a2dac284831f0d962a642cf8d011486123c76e83a5010e24440e18487159e063c567824d05c2290c56a829d05420a7c386908f158602ac32486fc831f00240118a4300561e345b586cb063e142454c859f091e220c4888999090e05242fa8d0108463b7412682e1182a26941558acd0e1e208408b810d0e4a171441584ab0eca063c538846f0f3a272c45589788387108c0218b0d0219063e54c878d044a2fc419d8219211e2292086c31f1b720e1445583c0810f2b3c56a849709361284592820d0e19008e0fd818f159602fc56a8ad3021a112401181870a26010c15d80871976382418d83650385021e015810d14fa0cbc04341fb8056021c3c688351889063e56a802b021a008c0c3851300860aec797818f13460aac69889971b6e44bc0abc1fb14ed043601580230576010c56a8513030e021c568810d017e1e3441a8c45132e36dc21186c9020d0436634808780462b5404380431b29041e289899906ba2c3453b40e195aa2b4402182bb055608541a38b83113e17ba043cad500462b3c01580091e5e2b2c7cc878d15a6061c08380e1017e112445f810d1c8a16f467b8c7116521e645838c5f1fb616d44f68a7d1b3638347418ae7216a37e47c781570ff60aa472d8fcb010e3a2c64b8a812181055e0158ad300460aec0218f2f159602fc37d842503f6055a086cacf00562b4c7978acb05c23cdc1e5410795aa14b41aa8bae81c300ac0118ad11e5e2b2c15d80911de5008e0048acd00563cbc1a080e1159e345c56a82350a122b4c53e802308ba2b2c05f82b90f7636144238003003a00fc085816d0d0a19445f48ee081c32b5411a8ad300460434070802b159a002468b8f2f159602fc08340e180562b4c5668f2f15962b54011823505c216b4284845d0baa02fc2538da11462464c423819b02d200fc08580e10a4d08d6015834115a6008c566823f159a00ac410878d183e2b3456a802b1e6e3cbc56582e10b5a086422e85d5017e1c3c15c8f05046a38b421581690c9e091c673423f959e08fa123c247150908d629f809d0cce021448689c10c8e057c2a88235170e1c0436b442b8baa02fc1708da103321174716868107df05a4187434195a6008c5668ad1021a2b3c01588210f1a307a086c02b159a3cbc5658ad50d4643cc0b48e2c80472b4c32b802b0b7a002467b8ce30ba62b34583903d1a723cbc63890c3180e043462f87790b7227b470687d50b662b2c6878ed515a63a0c85a87871e6e37e45678d451f1e0b8421a8ccd07963b0c3d4834100562b4c566810d0f0e3cdc0048f2f15962b3c17083cb0f523b0c70690b51bf22c1c6a28cf719c6317c6878c71086a33342e9903d1a72430c60387790b723e3c2de89ed017e3b54741842307de1c8c0114341964e0d021e5cacf14fa20843c686dd07b206fc32d8201173504365698657159a00ac0868acf047d043656685ef113e37e44558ad115aa1c3c168810d10421b747e689cd0e4908fe410878d183d04360158009159a3cbc56585bd19ee338c2e98b07207a34e463890c3180e317c3bc85b913da2b4c3d48ec31c1a391c6878ed51d0608fc566802b1e5e2b4456a8ad30f1a1afc2118acb017e0cbc08684c3004508fe6a284351cb61e420abc16d047e055a1d2c509177e166431b83ca8743148c29983a507423e2a205c99d0c6a290c4418fb311d90fbe72d8aa91482288c6f143cb933222c439f438d959a28b43b38728856b268c31a8d8b10ee0ad208bc8c311821c7a043c08715a5017e5ab835500be036a03bc04308460e3403b801f011a025408b80e2871b0c7c03b863d028607140f88127090a35721a3c6410d010d0672290c115a2332c822858515ce3252181c50906aa0c5410f838d15710b663c78528856b1a6c51f85ec8443270c362421f82d20c545b2418f913e3492083c45d15a22a744cc85091912000c6c28846810f3b5468e402b95aa041c0158e11159e2b5c2ea80870556063c0438ad5020e00ac7088acf0f0236aa0c7cacd0576010c6b5818706b60d6486a8d7518d100ae56b8ad5010e041c569818f06aa087c2ed8221056a2b5c56a845100550ad65668f99068100ae56b8107010e2b4c0c78ad506aa087c2ed822104320c0c1a0883b0e1e267448a88210556175421185710b56169401584db15561b7c2878503053e1c9416c873b0246036a015c08700122b4c56a8ad70baa063c0838355043e0c0c11082191c3e0ad44ce870f15a620ec31483550a7a2efc0158637155626bc47a8b610cee309429c8b771e310ad615a819918c10ad604380090e1e2b4c1818ad7020e063c56a8355043e088410c85d51c3e15c42d285ab122a2084211889909e6183428785030e4a267438782ab15a620ec31a888311d60e541d38123141e414c15a8621088e0fbc1c2434185562b542ea82bb0086346c88f8347008626741aa853d177e18dc1c989af0682134a1a3c64111fd0d0633b83ca860708840838ad5031e01441a44221810e41fc569421f868241fa0c7cad315aa0024043883b020e2b5c31a89a30556290c0c7821f0e1e2b4c0048a43010e18d42e786a5134620ec8718c1511063ecc7c388e30cd2214c21d8346843f2b3415d80431f32144c0c380c1132e) (ReplayFast.packedGroup 6 0x8c0048cf714ae0b7414e8c7119f22ca48df83331c1a055472285bd1bf235bc5668ce316be0a1c86180fd1af6372c6668f8f0fee332c14e8c711ade2b345af80fd19ee33e48df82871af61fdc5738ec31cb6325c3098e8301da3a2c3e38e630b1d0cce19d8a57031e0b7456b82af8086307401185db182a0cdc10d85290a7e0ccc2288ef7055e42aa19dca57031e008c16e8ad7159a0cde36e8b5f104230742ed8a891486305444185291f0e3f6432d81bf0c9a20fc103809f1b1209a46d8826c866722ac86842dd831e295c0118f731042086c5668043044b1e3423c845114fa463c16e8c15228e0d741128891125e3bdc29f80270a4d063e0c78ad4865f008c0048cf71596343c6388d6f00ca38a423a81f4831f2b4c0c7917a860731c45948e8315ce33dc6b78acd16be0b0407e88e105764112160cd6f19f218e46bd87c90996317c6a742bb81da33420c7ca5715ce2b4c0c7852d06aa3b540aa8e4500461e3453e844905762b2c1a98beb17ce396c00387cd057a3b1461c42bd9bf2008c2de8d6f0012206467b87991af635947e58c7101fa03b43e48cd117a6325c73190db1d0636ea15dc78d1e5e3c5a0c7cad5031e45ec56942afa15e2ffa14ed01d21ea04dc38c901e841b2084387899912ea296c45488a71f0d074664b8e8b1f6a08345ee8e63105a41142ec866d0d9a1fbc5138c22831f002467b8a5702aa063c0e8829d053e33946b18a7d0f1a3b0c40c8e4515ce1f3472d8df9004616f46b7800919ee1e646bd8d651c1a3e3c5a881db15a61ea476a8c970c262f6443a85d9109e308c7da8e831d150a86095854102a50a7e573802300122d7c62f881919ee33fc31c8df90b7a38344108ddd1fb6372c6b78d7b1f1e39145838d45206e0a0c2658ccd19962b4c3d48ec31daa396c64b861317b221d42ec884f18463ed47418e8a853b2b4c0038cd283a3008c3c681d116de0a7452b81d1031e055410c429d9596441c2fb867722b1086e4c585f48433008c3c68f73104620741658a7d0d6e144c021899908362a5c1ae912f189a2b141908093115a24c451e893d1282422463a83d883a32b4c0038cd2838f29d4782418f80462b346f4415582aa0df40c7878b0f12054a0c7c023159a208459841898846142422c415595aa0624289802302aa290c0218423031e062452b8023038e0fe420e88ab0bdd071e8648b310f121e2c0a9418f959620ec80e8635043243d42e78fc71fb21c743c58e251b8e0b3c6988337031d055656a81890a26010c211802302aa2b2c41d901d13463f1c38e87190e1e25d419e88ab0f1610740de82cf15e60cdc8654155853a06240aa87890f163ecc2f7415594ae2b4c56b845d004605541ac835b1822071c1fd90c91661055656b8a5715a61a8c14f85d108ba16b42c380430846107483284d306260fdc1f883f9187215dc10d8c1102562e8406c8af5104a0b0408784c902aa12e40e88ef11392172214fcad708ba2cbc34783f70d02107214ec189170634c456580231ee6295c86483f906ba1072115cd3116f5062656a829d1c1a37e40118d6f00122b345af8cf719c6174c8a887991af63e3c2de8d6510421c3c52b901d159631c468780fd199a3dcc56b81890046295c566829d0e1e307460a911083133b0c284858b08a216647d38a7f1d0600a414f8ed31cb62b9c4cc8dbf18be03b474b8b6305422b5c70684231bf22e2480b8091031208ac5178f708543325c7458246853f2b5c228831f20c6127c5b28c10853b2b54569829d21e62b5a14ecacd004637a2123ce6311c222e42c7423f81da333a11ac0231bd108667ac901c811b371c6db808c842b407438c89a3107618d45fe82f30f16316c7db8a1f1029083623e8fb51dca288455e408d811a29da0fdc41d06262eea0e1d049032f2bac822418f9b6e29da0a1c39b073e12da08bcad3098a440a086c36d0e85021e836808681c320ec3148b6123410306387883b0d85021e0cb8bdd1a5631f203bcdc315a9017e01c838880572b54281852109f9008e011802b0f1a2b54043835500ee46bc56680e115aa01dc8d78acd0a26061c15d80c10086021c155842300bd038656884790ef6115c65d4077810e008c015878d00ee11e46328acd15aa021c0158f2f159601443c680770046311441f8acf08f208648c783550556142422882bd1efe22642918533033203842288acb0d4633a431f8cf307410386070802b00ee008c3c68479159e021c56a83331a9103864f783031b2e027457e864f1b5e16943934077959e2b4456a808706aa0aac011802b0f1a14242138b6b0d962c9429980e10576061c03b40e195aa1424015878d0046021c5b58ad1063e1b2c3f483551a02123c3a38423159a3cbc8c2853503623602043c02314862b54015878d1532305444189990d96142404391af159a3d4c0a180ab15a20434011802b010e46bc56a8acd0f1a14247a98143106a26644418ad101c2164c0e1410d863e427c88d81c2815704141b740878012008c76e8ad500561e3428486cb1332220c60a8a9914862b3c0438a7d055e42d48c782251f3214fc19d912f06ba2b345618f151042365c77b8315008a0e1c80189711c0d021e00480231dba2b54015878d16d61424365899911062a644d28a4315a2108c18f859f074a123c2438d01029217d4043891103862b343878821022e)) (q (ReplayFast.packedGroup 6 0x13cc27b835b11fd0abe0398337159e08541578ad4851b436c72d8e6280e70854011829d00e60854573833702b639147068c5f15a61ea476a8ec3011a3a0c6fc80230b7a35bc0048cf718e22ca43cc8d7b1aca2b3c72d8fcb1d2e2f647c78acb1a1e16b456a845d0a2635147ed8e1516a23cf464b8ccd1d163ed461185ff0bb21fbc3f085510ade3ba444b8cc31d1e398c1cf904519ca3dc4146883f0dc901ce0118215053a01ca1cfd04515362f4a0e3cacf0b5a41147108e23078a0f241038f05137215e404d86e505da1e9a039cacb00e638346fc80231ade002467b8c7116521e646bd8f8f1a1e08545738acf15a616b476a833702b639146a2808d038e33948618b51073e15947418c5f1c0a3cf46668df9004616f46b7800919ee2ca43cc8d7b1aca076c6728d0f1a8a2b3c7828e5b0722313c1cd439f959601cc56987b9159d0e167478384838f2b2c1068023104201cc7068df91ade002467b8c7116521e646bd8f8f0b7a3594687821515ce2b3c56985ad1daa0cdc0ad8e451a8a3a0c62f8fdb1c0a3cf45a88ccd03b6396c1c890451c42388c16181c71b0626e2039c999159e2b4c2d68ad508ba0cdc10a808d0046159c0b485510ade2edc1668de91e6e3dcc1658073115625d2039cbbb164200ac29f807300de019c704852b0dae2a1418d815f1392099a19bc009073e290c10a8c15066e18d42e78cf4866f08546fc80230b7a35bc0048cf719c6174c5668b07207a1e646bd8d651c1a3e3c0ad8e4518e203f43fb8ccd19960cdc7618e831d2e0e7c57388211ee603b45e990931d160e946fc8ec30f520b1c41685d90fde308c5278e5b116d0e967698fb517ba20b42ec87ef1846315c7728ee71986286c2708e8f1b22197219bc023159a08541cf8337159d0e7e10a8ae715a60e7c76a8e0d1bf2008c6b7800919ee338c2e98acd160e40f43cc8d7b1f1e16f46b2815b1c8a0a7463880fd199a1fdc6658e0d199a1ea47618e4501da2f4c849861317b23a0c7458fb5184617fc2ec87e11dd2330c72d88b686df325c1b743a1a28a31ea1cfc15b1c8a37e401185bd1ade002467b8ce30ba62b34583903d0f3235ec6b2821515ce0a7463880fd0fee076c7068ccd01da3a0c76a839f1cb60e6a1cfcacd1bd1056e10a808d15aa0f941e983d102b6142482e845b0a4d056e046821507ca2b3c011815b066e38220adc08d042a0f9456a815b083a22ac4cc897482b7008c10a808d13320f9414e8acb02b6008c5668de882b7056c2848ad482b7056c455897482b702345678ad30b5a0f441e98ad520ba2ae42938c1102b6180458285cb0ba2029a1cdcbd307210c8e6fc8bd31656398c745899f17b220b419185d8842b2b44011821507362b4466d8aca87370e6c3c4878b17f90e6e0118acd10421c3c408439795aa11a449743659d1e0d921c8d0931d16267c0e88d2b11c10a1e3ba8286870f350c567904517a61c8c3538bb086cb293c1b24385933e41b41b2c7f106c9023604688ab0bdd0dbe74b8e8b06db2f647da8365905a0a1a167c87506c9090e4cc897e82ab17fc1b6408d8486055456782cf011a31a2167c15515a22b3c3c280230f02350419e424382aa2b3c565808d15a22b540118b5f159a010c41a8781059e3be4330821b04862b12046cad500462d7c56685130846008c5af8acd008620d43c082cf102a3be40468ef286db1f842ec43659b4a17620aac15515a90d8e013803286a700e40138b58868f3ed4143cc23031f1fbc2ec4155831e295c004815515963704546415594ae063c00481551b822a320aac18f14ae15540aa834706a6295c1a3818f0aaa0a1c228833a82ab008c387882102aa20ec40941559cb6008c0048a5710423dcc56b8e8302aa39146fc85bd1ade33dc6388cf9165218e46bd8d6515ce343c1b182c103b60d947618e97192e3a2c2e585d1068e010c106917b1da63ed4559882d0bb21fbc6118ee5139e16046a380f086cb008c52b8333031d0d8e01188211ee62b5c228858d165d0d1e0118acd0e1e407414380230012295c0c78acd10423dcc7418df90b7a35bc67b8ce30ba62c1c81e8d390c7235ec6b28b5f15ce2bac0aa8e4518e203f43e481db057641148498e8b133e0d1c1998acc868f163c72d8e6286770d542fa833b17ea0e54719433b8046176c5fe85f512de06fc5fa883f013e0e5c1c843338e1e266460e89751152444215dcc7119ee35bc07e82ba850f063c00482871db90b765278ab3105a181c3f78c2318ae3b943b88cc2850f0ccc16e8ad7004600240aa8e4514ae16f46fc8cf715ce0a746388b291d06317c7ed836506a6008c0048cf71bf216f40aa8e4505ba0ccc52b8ae715ae114414e8c7116520cec7418c5f1fb60d9467c91bf1c1a35bc5af82870996372c6bd8ccd0fee076c1b1834686a7010c22882c306a640b21b1d0451c420d8c816436598e233e48df8e0d1ade2b340768b5f050e132c6e587c71af61fdc0ed8347a1263a2c7618e971cb6398c2c7433b868e0cec02180f1189a0b0c1a9cec5187d0d1e6fc80230b7a35bc0048cf714ae0b7456b8451053a31c467c8b5f237e0a1c6bd8d6515ce05547228e5b1f9638347c7820d06762ca41998ec318be3f6c2658b51199a325c30983470ba2172c7418e8b0b1e0d04731434795ae11442c68b2e8683411471083c9087e40b42c082948677) (q (ReplayFast.packedGroup 6 0x431c2918533029a01cc5678ad506aa431c04a808d004637844108f7301f90536704816518723044095806f00ce03f4046878d0aba1544621909d059a2a144e48e7a822f1f240e340fd8a66148c2288acb1492144c021835520b20e5407e8165185a0b6c608857f0cb103f628983a9074e41642f9816500de30e204ac023159a20846ee8094815b114428485990159025608b8ec31cb637e401185bd1ade002467b8ce30ba62b34583903d0f3235ec6b2807315d62b540468acb18e203f469e82150ace15242e585d10aca154c741809515ce053415d8bcb1c8a2aa48228e9703a10256228835515a20f4c211802903121c1c13e8094842b02340398acb004600246b78c7101fa2b5408b836308a214247618e5b1bf216f467b8ce30ba62b34583903d0f3235ec6b2882106aa2bac03b90c7015a2b447228ae71ee61f247e58c970c263a0c74582dd1d1e398c15d904483a3325c731828d0b1d02b653f80ad0c7d045e08b8acd004620846ee411795aa27fc08b8e5b1bf2008c2de8d6f001233dc67185d3159a2c1c81e87991af635940398aeb011a2b2c6388d0f01fa34f40e885cb0ba215942a9821515ce2f2c0a68e4506060ccc76a4215811a074474185530aca2b542e885cb0a92008c0048cf719c631c48618d6f01fa01cc56584510a1227fc08b8e5b1bf216f42e98acd160e40f43cc8d7b1aca2084387835515a2391c211831f0b321c1c3e4823d1bda264431f83af16e21d9411f850511c23b4c2968be7015a12445f28472829b1424567835507c20f941f483df0b321c1c7ce863f075e0a140fc814d050209ec58241d1804635bc0048cf719c6174c5668b07207a1e646bd8df918e203f469e807315aa27fc56781171cb616f46b2835515d62fac03b90c71da614c40e88ae7179608545448ad3133602342288509159a1b74410870f06aa0f841f283e707a2166482f82d113223044056872520062dc41c68e1f0922284c4f289cd0eca1d8c1ee89390fea1a1a10ace450f9203b464b8cd117a6398c146899f17b220b42ec87ef184641b47418e8e83a32b54284807315a20c7c82c41c7999a325c8228e8b1cc60e1208bc073011a159c5f5895d15a502ae6718cf71ac501ce7068df9004635bc004807316be339456a80ab18be085414e8acb1a1e33dc67f8c710a6e35ec7c785bd1aca2b9c0468e830ace2b3472d85fd044a01cc10a85fd1cb6008c6b7800916be339456a8c5f053a2b2c6878cf718e22b34289906b022e2f6c0324117811a02ac741821515ce008c004807316be2b346728ad516aa0a745658d0f1bf238346b78c5f19ee33fc63885371af63e3c0e38e450fca325c745810516163b542b385bd1aca3f2c4cf81d11a5623842a985130086333482283870e4619b416185e1028e08ec276808b022e3dc2112cec3044a39147e587e51d2e325c745858f1cc60a1c552821d1bbe394c4ab8065199a41141c38e6114950a1e5698ed50f520db20e8cc971d163ed40e88a21199a20b41438064838f008c5af8cdb159902ae0558023001201cc10a8ad51a662b4c22e8781045502ae10a8ae71332008c0398105001233dc5af8ce518e2430c67c8b291596343c56a8acd0a2620d43c0808d1c1a16f46fc8d6f1cb617f40e38b0b14862a9410e8c151d8608941778e53015611447228c071d0635ec62f8d651f1e1f947e58c971d2e3a2c1578ad50ae64602157cc831c92164c16387b9055d071e72d821515ce008c0048cf718e233e45658d0f00e62d7c6728acd011a383456a85bd1bf235bc5698ed51d06317c29b8d7b1aca3e3c0e38e0d1bf2008c6b7800900e62d7c6728c711596343c67b8cf9011a08545698c5f0a6e35ec7c785bd1aca2b347418ed515ce04148618b2915d23ea40ad8e451f961f9464b8e8b133e27fc5ec882d0bb21fbc611906d1d1e398c3dc8d43070e1f8c6bb41c79d861ea419b802300e62d7c5658ad508ba08540828acd0a26010c04681690aa229f41508897058640b46c181c6866f08947228fcb0fca0dba157c82d1da60d1a112c3e107a60f9c1e88922838f0c8468a8f6882b70f947044073842a00240398a4302b618d435285cf0781056e1578ec3011a071c74182151bf2008c2de8d6f001233dc6388b290f3235ec6b28e0d1f1e056c722833718be3f6c5a88d451596343c70a8f3d199a332c74b8567159e2b9c1a0821515ce0abc761808d038e3a0c6fc80230b7a35bc0048cf718e22ca43cc8d7b1aca38347c7815b1c8a0cdc62f8fdb16a235145658d0f1c2a3cf46668ccb1d2e2b542e885cb0ace08341129093051a163c72d8e62868333941cf9093051a163c72d8e62844b11441a041c79cb608941578ec3066e3a0c0ad8e451bf2008c2de8d6f001233dc6388b290f3235ec6b2821515ce38347c781c719ca430c5a881db1d2e2b2c6878e831ade383467b8b290f3235ec7c790c316a22b9c64b8e8b1a8a2b3c62f8e151e7a33341cf8e631d1e0b7486388ab0bdd08964cc8073066e010c10a8ad5225e08920e3c21515ce396c62f82af1d860cdc741815b1c8a37e401185bd1ade002467b8c7116521e646bd8d651f963a5c03988211ee638347c78acb1fb6132c5a88ccd192e3a2c1e58ad508a21ea40e38e831cc60a341b243cb9da63ed4559882d0bb21fbc6118c571dca3b9c4a28cc28783305480f43a595aa) (ReplayFast.packedGroup 6 0x2b2408985df163606940b5412982822b242ce8091044a0954094885e816320d43cb80b10e3a0a9c40740b1816a115c56a88350f2e007c54e80b1000e0aa413e8b9915920894620805b159902c605a845715aa20d43cb8a9d11322b24058809108ae167411e81450a16318c566880f188a0804124829313c102c6569852d101a0d841af910d041609f411280b10eb22b345cc87048163024405a845706e202c40a141a5953a1e5c56a8007173220d400f801b15a606945668c40844b0b2c161822484fb168435b40b595922a743cb8113016a0ae48528a5e816b044c0488a9d0f2e191405a870f159a0b0c0a08b091dfe0dc405882490526278413e8a5e816b1e5c0898091153a20d440b82cb1a3e13ac83c40b1816a02c4124427d8ada157c59e400980122b2211fc59d1b6908f616582b9102908ee1058dcd0a4d08d62db8cf7160e3862112ce3d1599088615c8acd030a2b7210cc423123d08566bd8e0d1f1e15848608e43145101f66c78059041601f429a420d8eda0362071c10f083e038a0fbc9a312e907d651e8a2d051504ce6978297026612ba0e8cd2f237e171c5948d5319ee2b346718b072186226a0e3cacd02fe069a0dfc70f0e3a3f0a0dccacd0a26010c0dc41af811604244d041ad9b0602da0d5cacd0a1617820d3cacd0586010c2898e0b1b6e1b540de41a58b3a3f4a0d0cbdd202e10f40aa41018b1a3f72072c0e50201065621f81a1193105566068c571a9a05520c7c451154d019e7da80668313234c80c4183959a0b0c0218c3e829b308c6648c56826b405c3538b4a822726640328b0c820b0bb426640d5a092028a062c5e31e664302051caeb1551025e5758bca812b17442998d70811b33dc16f407398fe3e9a033cc271986019a038cc2700cf2ecc0c7406580ce2b54284835513de01c40328ad7004601cc8c78787159e3aec22b87d50b66387464e8ad30f52351476a800917462b9c53e8e5b0f1a16f46fc8cf71ade407462f8e83103238143cc8d7b1aca02540328071011a2b5c0338ad506aa03f411a8acc812b39147e582bd00863cf43e48c971d1626545ec88750bb2213c6118fb51e6e3b0c1ec81bf0cb62504498407395ae1e345f58b9d15a501c6011806715a20df4566806515ae37a2033c06500ce01c4568819500e63b0c567806700e22b445738e451c1a396c0328ad700461e342de8df9001233dc6b78b9d15a63b5414f88190f5233943cc8d631af635947c78fcb16a2325c3098bd910ea17644278c231f6a3a0c745407380ce01c4568806515ae008c3c68ad516de08641108acb0bee0b62038cb83115626644ba406780462b340328ad71bd1019603980a3004602543c0837d15a2041404b806502de4492032c023012a023403980a3012e044c687800919ee2b5406a8c5f19fe3a0c2b3837d15a22b9c722851306aa27bc72d8b5f19ca16f46fc8d6f18e214dc6bd8d651f96019c032806720d60252032cec31d2e3b4c0118d6f00122d7c6728ad518be044c6878cf719fe14dc6bd8aa50dea2b9c72d8a43110626647a3821d018a377c81f895700ca1f2464b8e8b048e333c87b8d43087e398481284c680cf01cc051837d15a2008c0048095011a2d7c56a80d5012e044c4cd87811ba61524082851306aa27bc2288043106a01c453c8183102e43c4830874d1046019c56888351512176c294886310fe21544438951129e254c51d8a8a80cf225c3278a85197a019c30840978046025456a80d5011a154c03980a30a260d54228878115a614b471c80971595035603980a306fa2b4456a84510046002404a808d16be010c41a878106aa45ac1cb8c63218e2b4c40b90f10a62382437a899b02262074411875b0642059409587a3215621540338b67158a109449a4097906a1e041aa851315a614b404b916d008603c4832838112d2193c1c780d482272a9456586ed1d41028e011809516be2b3204ac0a3004601cc04a837d053a2b4207ec3e50839028e0518ec300e62b5404a851306aa27bc0468acf159603f42e585d116aa159409a8e4515a23a0c2b38df9004616f46b7800919ee31c459487991af6359468780431a8a396c5738fcb1d2e05340468ad500e62b3c04a8acb01fa172c2e88b550aca04d47228e5b01462b4457385671d863a0c6fc80230b7a35bc0048cf718e22ca43cc8d7b1aca3f2c74b8d0f0582325c74582870a260d544f78549041a044c56a8a490a260d5444b80710c9e06b40d7848d06f22a14033813c82273b4c7da8ab3105a17643f78c231dca3b9c4e7858109c213741618b4912e6108429a81f702250536672814d18be0cba0a6cce515ce1f2464b8e8b0b1e398c6678c5f029a1782051c08d15aa01cc5678095159603f42e585d116aa159409a8ad10676028a0a6c023001233dc6b7814c814727fc0398ad5012a144c1aa89ef011a2b3c56580fd0b9617445aa8565026a39145688e830aa6159c6fc80230b7a35bc0048cf718e22ca43cc8d7b1aca343c6a28ad31daa404c29680711cb62b9c7e58c5f1c0a3cf43e488e1199e06243278acf035606bc1068d0b150a022c051418999ca053651b8d091c5207d40d381a5082904d6524851300860d541e9842307a2107431f84d318720f8c1ed83af07620a1409a88f281fb02340398acb15aa02545248513159e0d541cb863f15a211444f78de118c6)))) (q (q (ReplayFast.packedGroup 6 0x34c42988acb05ca345c3878f3f1af907be2849010814b2b4403e81ef0632140c05243a982d22e4a097c3a9040e2b5c1048d5f15a6324c0ae88f105d2169c04f852f17322b2410289990bea3cdc212804f131e3af454f8885025e059c4a48d570d6a2704357891914ad0ea61008acb133a2c3401d43a787e2255c3be8885086d0e765678acb073a3a821d2c7230cda30821d0cceb0e050e565db8776870b1f0c3e2894286fb255c2d7437195ae1a5472042038eee2b5a0f3c20303cd0dbe0858dda86db0ae4112436b974e34121b2c99f20da0d865ee815486bf1d044a5423782da11c411b434d8f3e35021a3c8d30586458c03a43418d2624aa19dcf0712d50b164d88fd284631444162422d983a296442242298032007c0108074838f2b340e380431e25082e15c848109060c5410590a70a4d077e11c8231045a08a402181de866f2b2c6388d0f03150cce568863f22c10ade15b8ac8865f2bbc12485a104121ada15bc2b715a908865668cbd04410ade5838acd030e0adc56e430f959a061c29f802315b6144c02185bf0bde175445587fb114e3ecc7c28ad30a621a946d38fc115963e6456742f78b2e344217ac45719750ace1078ad7041208041598b9882ef05dc34642b3953a2b3a149c0f112f10a1e29f8fb2846f142419641f78f2e2a7435b41ef9592024415c8ab91b660c4c03e41e994862b4c22e80bf057214240018d83108d04468548c3c821b2b2456a810d0046441405a870f022239145688b071a5e33dc2fc800b0572083c05f8d0f0baa38347418e5b133242d45738df903d22b540869105016a044456885d5106a17f4835845d1a2e07bc56a810d220a02d40888ad10baa345c10782f9052635f20f7c53919be18b48a284f303321a047bf41e9959e35148d98f991c5a21bc671800108ce0d642e9915118ee0a5c6028f8f1f9607a441d8831107a25d463888a912f6086c0468c5f1b0626244c1816d20fa0b3489b884d192e22dc745899f03de290c422808705163b4a0f7cacf041e3a0c5698ed5051a16b4540811707de14d20f4d105159e0d6423382b9041e02fc2ea81ef08ce2b3c1708ad113324414387820f0baa25542d781f7159e0d6423382b9041e02fc2ea828d03d21ee20fbcad314862f448d188831336377c2bc834d1522168449991310eb507be0f78ad113321c3c2ea8a430bd23cfc5bc8c6a83df2b4c14687b903d305a42fa830f084a193c36c41938e1e14e466f862d074217aa091c6d30f2e3c32088c1930246008c10782b9217a02442c880b5021a2b542118039007e23fc0888e2d11a60f441898b6502e21022088c023220a1c3c022820f057242f485280bf159e20d468b8797153a1b4c7688def0a6a04444cc80050fb214e466f862d1e7e192c46683c709ad064e56a810d0046441405a870f0a4a048c10782b9217a42940488591017e17540c980390245064e47f8c61182e0d242118017033216cc0f78acf056641ac68b8f930326244c2a684f2832700fc835899902921c942e28515217e18345c68765074a322c1b38d7d1de214e41fe854322e9048e048810d017e0ae421180d8816b008c15c820f021a02fc56a8acd016a164404885df0246227c2f741238086144c211868115ca3cb401e40b595aa0434566818705722b4405a868105e9043608688a903ee2b2a086cc69159e2b540f48a31159204346348acf15aa2b2c0c981e905ee0cbc5668681066e10940918d97000214a441d8acb0c6a268c33b8604824711742ea802b1f262b3c2d68acb0c6a0ae410789a31076203414386050a561cdc04f815f04ce09dc091823712120ccc293433785ee2b2c4d1863512fa3ecc41d86770c090cce01c8d46846f16b422e8169061e45dc46982371fad0cbe22e85d51fea43ba17bc1930a8207a46348acf15aa0bdc2d6820f0baa066c6cb8169205d0bde2ea86810a1219e2086cac903262b2c4d18ad50baa0b7c5678837021a19ec302410d8baa0b7c567862b0f2e17544d182df159e20dc54e8acf0cf604320f4c1e903250b7e15c8b1c83d307a4565862b15a6220c4d18a431b16113c4718fb3068a1eca0f4cad31532220c4dd8acb134618d40f48c2506d5064e56482df15aa175456582ab03260ae47bc8c4b159d064e16f8ad515a617540c942df95aa175416f87b905ed0c0e5218acb0c6a20ec872896a85ef3b7456942df959e2b2c31a89a308c90b764738ace85b3100c02c8e6d1b250b363e490c1195641f2160cacf05ee139a15ecacb159e19ec4d686648577115c22e91531fcd0626569867b159e16b46ea8188856b027c33d8acf0b5a169a157cc2519be14e4375870a853f2b3c37487ed0fb50a765678023041e39ac2a38d18826728a409942938b662a9454e8bc315a50396072814509110a3656785ad1e090a2e3dc8bc3159e16cc41a8ceb0c150a1e298880c850b2544342893b127e3cec5f0428195ae2a7468f427d95ae1e8452f4255811a41f211fc0231a5e2b3c5a18c6f237e171c8d9886f1a8a0ae414b8c77055630cc594423da18234a47998ac6834b354c536416b8cee327a0a1cad70f2e2a745cc41299f660ad205acacd0a26382a058c797153a02c405a8ac90122008c15c90a51b6a168435b40b5816202d422b8ad50f2e2a746e9812916be40345da82cb047d04a65668129138226ec5cc853f15a6) (q (ReplayFast.packedGroup 6 0x3f445668ac50e1e310402287310e51012e564800700961c3c5668105159629241aa8f150ad64592082c10511562ef2082c15500961c3c5668207020a164459b81e18846089a082c04b15a204144ce897a820b0d543878acd02aa001c5fa81fb0a9e3c52025c03100960d3456087a117f9012e0158ad31532055410380af1376001c565820b0b22012c4d4842f085a2bc46fe897b084a3e4c1138acd087208ac57187a117f9012e565820b0d4605542c88207009604142ef82c3140242445248b1b0c7e119c188410582aa2b340158ad3015e2b2c1058439000e041454c820713762ff412b82f30f423c745718f4d03c23d82115cf610b2e09c45ea8e9d007e0c64469422785860d020f0c15504e200c40158ad3041602445658207015e0524117899b15323cdc2f788a71bbe17d43bb844503c1012e003802b15a605541058acb0d461644103801900360074025810b1c9623fc1158019003a006c7258acb0216012c018802b15a6082c31f8541044e093407f422b8afa096485e85c115c60c9c3d08bfc844f20fc40787a117f9082e0158ad3015e08b45684025840e0d1c0128175159907ee10383b3075a0d1a0f0cacd1376110c535881115a23d0c2ad838d05ee449a0d0c84914550656004858d040e114456482c30a1606540a381e12211016e5648acd0586016a057c0af13322c320cdc315157102be284802b15a600c41ae8ac91f2605542c6820708a2001c662824d13322964897877700ee431c61d80271e362b8c407844f145620fc5fe89790a7e0c5429381e7015e089c0304169920233dc6b78d6319d90306284820a80eb338c67b8c5f0c0500c60608ad100562b4c4cc8ac90062255c8d1403181822b440188acb02aa083c0158ad3057202fc730822d216a086c1ae816d1ebe11442c69199194601d2060c031159600ac5698007018e2b242288865002226640b440319592114415c802b15a6001c1558f7903362b4454c9015041e001c1518d311e2a0ac456680c100622d820cdc02b15a626740cd801102d1066e00382b9041e055485e82ab0336066403e419b8342066c03e41a18b22083c293863f16b609742be4169884602442c8801702d20ccc1ac8c1906262214204895717bd01f600382ab00fa36820bace31170900ae015800717d5056e3cb8835101d05560898ac8824725444a9833a81d73c8c294407f810a243459c807e80f3391470688b720da0682015cac908ba001c79b85ef1156229c3bb8f1501d617bc79b88a70eee00ac22e800705c222ac44f8f151bf233dc56481131a5e17e443782071d06383468782371ade08ac6388b291aa635ec03c8e0d0bde227c6fc8f37114e1ddc01582371ade0b8456481131a5e33dc2fc845d000e08ac6388b291aa635ec7c78a6d1a1e22ac43782071d062b9c4228c5f1daa353c4058ccd02aa43cc07e83df02b6396c0918ce31cc22c1c66c8d45051a2d8c6438f71132605d426f8b3b14122ea430f836482ab17bc44f8df91c1a3cdc453877708ba0b84003802b046e08ac6388c5f1592343c0898d6f19ee353c4058ccd108a3b545738d2f0bf22ca46a98d7b1f1e29b443782071d0616b472287f7162607ec41f88351a8a1b9414683cf1ee23eac822901721262e9c7458e8f133e41b45ee81551756396c5d241fb8bde3cdc4538777005608dc22e800711563c54407407995a2391c879809107a607ec72d8acd19c608d462f80ed0fee13a43e38b2b1d16267c03c88a71cfd01e66a2828d00f22ccc056851f06c23b541268c4115c620fc031866b229d03ae5658ab71092087c155823a815b2e945d5877f0cda299a015c00708ba22ac44f802b05c23c5456481131f26081c2d6858d196a3d7c86380eb1586227429580ad004e0a9456881e7043e149c14d8085013a3c2412742e188ba001c5c0899912e90b5e3cb87a518810a6e565883b0f5e203c1a687a11f65087e22e80070bde22ac3fd8c73159a087c29882d7043e14ac298800708ba17bc4558c731592008c15c889f00563e4c3fd8acd172e083c387858d158603ac6cb853f010a3ecc577829b1d360a945678a9d106a21a216bcacb0c6a0b5c1708acf0b5a083c03e87cf220d0b8641d873685af2b2c31a884322e61cdc3778fb2854b42ec030429b841e057c3778ecb0ccd08de00387fb159a083c086853f1f661b4c56782e11e02199a10fc0070bde22ac863420b8b1a008c1059187233241d20c9c45d0a12211a094cd83046d03ae22e800706b205a410f90c7095245da05acacb16ba04a2052cacb202a267433b8c8080fb083c152829b05462b441d780a51592008c21180b5075e0b841728acf0f2e2a7441f829b041e2b2401182a315a242f414f8423075202448528591054a1c3c6c7869700fa03ac002831916b60ff4346870311fe05c42ae87d9032502d65668adb016a010c6f9419383262b4a052c3af05c22b3c3cb8a9d05ce0b5c1518ad10b220a6c152883f041e0d540588ac900463e4c21180910a4a42f40e683a902920f0414f83c7159a01f4052800514661f646b443c78846010c6f98a0087832b44211835508a2142418f8fa70e8e2e541fe43af85460a6c152823b95a2164456491070046108c048809f075203645ad803904750a8e1518007075e0b845658d3100ed0ebe5678a9d15920a6c151883f000e11445618add09e6) (ReplayFast.packedGroup 6 0x22c1208226824b2b3416182070a7e0ebc11480f112ea25ec0d388ab22ce3ce208fcacd03063262015c5450c9e00ac5264119823216cc3488aa5159e2b5422885d505cd046656486eb0a7e220c01a8c47159e2b5437b8177057201f428482010baa08842c6818f1c5a0a2c0b2911a806b1bac4418a11006a004c68140898112108456440899332022456482c3010a02440458ad11c26046484389748233144c0bf81dd12ce0714340814120ee0e02044c0090079020645590d0807b08cc11c89990b9617445648df5023204946d7811f0d662b3c1038f350a6a421c4ba400f8426020405d80890b22003c01e4071981a01c41cf8d2b137e294a232cbd908c911a67b7811688cb34dc1c34463959a0b0c0bf80430a26467a201cc771a950fde554823d199a391c0268e0c87e31fc461183868667004400b83328187030c564439f88060fdc430438788060fc443a43698c4e13e2082c12b0209091e1cf8386800f26540038246850b0da4142404b8086012a015c02b1591116636c8ac8889f1c3c41c444b97fe2b52223c00909a90f961ff83e486df12fc56442c18a022b52072c0e51591096e12d82c086c70dbc564434d869a2b5a17ac2f504b90bb61b18ac8835f06bc5644097812e3362079c0f3083500ee100803a8463172c118422184422b2204ac2ed012911160038e00888711740038960887f08ec5c7443d840e001c7e2402380462bea21dc0231d31102e10780071d6d0ed60118b008733008c6f48ad6832f065c3e340d581aa331a0e1c1c30f8d0e2e011918686130c2456a437186b23bda184c38b06e2290c318883b0e360c244fc850907320d5461843998732262c64743998c62269c1da438b84b6095c7d943718c62290c38d883b0732095c12d840b19223d121afc8830d2229641fd838b06e2229c1af44398a122c0c58b846a885f28e4545442d9d2e0612215c62d22fd107e3e38184883b2b540948ad2826734bc0994067844a019a20dccf71a9e202a201c4030bb1105605780668047008c564406580ca2b22201c84f000e1fba0c7c007031d05de0bb8ad682db05b456b422b84562b5a1cac39515ad02c60588ad683ef07dc56b4067800e019a200cad7106a1e5c6e98b7482b7056c56b428b800e0a2a1ffca9d15ad0e4600383908737001c1cd4071800e01c208bc007022d0c8e0038322810f001c0434349800e0d221fdcb4515ad0fe600388e087ef001c40043f1800e20b21f7c0070f710fa64028ad687cf001c3e843e58e222b5a1f1c43915ad0f867fd8ad687bb468c56b43cb800e45a21e3d15b15ad0f060038fec876f456456b43b3800e45ea1d7c0070aed0ea60038bc2864b001c192439d800e2d4a1b2c9b515ad0d86003889286af001c7c84217842e2b5a1a8c00720bd0d1e4eb8ad686833f4456b41e3800e078a19dc00718b90cb678d8ad6864f001c75c4311800e1eda17bca9f15ad0b9e00386fe85c31c2456b42d9800e15e2167ca8f15ad0a8e4e28ad6853f29bc56b429b952e2b5a135c7a115ad09764dd8ad684b329cc56b424d800e15d211dc9c715ad08de3cf8ad682f711a40bd418f831e2b5a11ac5d30b8e46cc6a988e7140508b62d98946844b4114057421f90ce44748d988190b8e002469741c195ae1e845f841b7987234320c2cba71d9a2eb486d8da3149e3b4c55987a9059d05de56a816d82da001c4d18ca90bea04dc454877717e2245c8d1416d82da261c2fa416d82da1e843cf815282db001c56480230a122b2c0c29187040205dc15582b914c235fc373821b02da14d418d86cb12f106160038acf1bb22c520bbc8ab21a104c6455898482270c041828880800f001c56a410b9cc62b9c747410986423dda082c527010609aa061c2b9010a030c06c40af9cb62b9c81d405b9b6a43ea025c6e1030a291201bc12b234900ae084810b0659001e0158007159e1e5c54e839c801f05dc2014007801e001c4cc803715a611745c08974806f2b240158acf153a33146ec8a59188e383c1778ddf0a52027c2a0800f0bea109448b83a915a2013c8288f88801f012c2288ac90056003c15580230572163479b886d043e2b448528091006d003e0158acf001e056a01bcac9159e31a47af8d8308020cb2007c02b159e1e5c02584511592001c38e870f159a044c4e981010b1a0db464c803700b604c4007852680fb1c743878adc809701f402580af159a144c0158acf000e3c6c1ae8678815f01f40158acf15a63c6c41a8797153a26ec37a8ac9044a012c56680430a262d5c1a88a4311b501f6564804b159a061c03e404b80562b3c0e0802b159e20d40258ad102aa2b242928149041e164404882b91b6a02bc5698e9908ba00ac5678a9d000e04143878797053e1f64750822d1e4e108c0db41c18e1e056a0dbc149057202440e08697158a193c0db800514b908b60aa820f15a2164404882b91b6a043421183d305b22f12082cacf153a02fc5658717133a19ec3678733076e2c643b08b6c815f00ac56788350e1e0e82025c02b159e012c569821f0f2e20d4620404b805642dc567403182aa081c5668c0b210e0d1a015c02b0096331401880af020908ae41e869c844f144c02181b914aa1b52105cacb10763f1a082cad3148626ec60a822d1332434c4cd83570c2e17d43bb8ad114e627744ea8425166217941658ac919b6))) (q (ReplayFast.packedGroup 6 0x3541fb8a251c423e5c0538141123617d20efca51051d001e04b8c971d16121472d8591159202446fc8e0d0baa35bc62f821f1af63e3c5738d45040e2d546978cd50dce14242cc8ce3051211bc003846d0c7e09341be8338800f38346668ce31da62b4c242886f0baa35bc2e585d11a5e33dc5288a43160e1c3c1478fab000e2e2480b885116c23642044c03d04fe00f45648043080202242e585d1090a144c0bf82c30b1a051c0ef825084ff338c2428d2f10de351445185d518be087c6b78d7b180a0a2423787f7216a37e47068f8f199a332c5648ae71da63a0c13f89851cb6325c745848f1c46231c4c28d6f090a087c6bd8d2f051211bc3fb8e0d1da62b4c7418c971d16123c71188c910764054089890684ff17546b78485043e35ec697828908de1fdc6a28ed315a6172c2e88acb18e2343c56f8e5b04fe325c24b40b39592108c2428091216a0b0c34989210bde22ac05944979d16001a249c51313320da21c8c391208a1c8c33683e48803175485a8df91c1a35bc2428c5f043e35ec7c78d2f10de35144518c0510ce2b245738ed315a63a0c67b9151148611bc66687f71996396c64b8e8b000e123c55a86a708023f6a231c6351076194a01ec5d5216a37e47068d6f090a087c6bd8f8f1a5e21bc6a288a3180a2b245738ed315a63a0c5668ce509260b0c2378ccd092e332c01e8e4508c62c7c564446399ee358c55a8bad1d16396c003403d890a2b3416182070b9617440488cdb0b2e108c01e84631db9125e1038d2915523914391866d2121124e6728288882b3a2c8228bd90829123e66690451cc63a3c4ca906d022e2f746958bc9070d1236745899508c9122673180de81d703ac565448795522902242c065113e26644ba44819796233c5738aac88fb3a2c232cec315a63b543d4846488f3391c72d87f888eb227c2f7447399c6358a237cacf1a8a1772234cc770859100e6718acd0512358c201400f95a2177c31f800f0a4d0eee37a83ba885b3dbc83e8d6f056e2bda200d01512d50f26103858d07de0ecc37383c887cb081c33143c9905214d21e2c99912e90f065668ce30ba645445838cf71ac628a43cd439f959631c4687860286a70f944d8869e806f00dc565413b959a0b0c09d8a5482af0b0c0218ac5010a146c7fa81b702561a040ab43018b3218fa17dcacf05f600247418e5b15ce2b241568d651b7e2b3c1e0843d040e3e4c4cc8e0d110616345bc83ef1f760b9c6ef8ca51da6021403785ab12ae0a4c08b83c507920dd217dc3ef15a50a4e4e784b506ea09d46fb4269801234bc67185d30b8e07146a94241801234bc67185d30b8e07140d2423995aa1754569820f0751089e5878ad484430b2c15c885c83eb05540ee87eb043637d20eec04305862b4419980910846177c8aa41c599c60a220a7ce650205050644185af11ca39d404f86a080af05542a28ac90a7e05042c6814f040e2b547c9850908a242d402b90b50282053c56a8957038a1144284858d0a7e2b24730802b009e11b42358681062a0a4a0e2cacb0cee441a02bc5af05ce0ebc07889750ba220a4455897900c20c5418d81e70a4e14d46c6805706a63aa4565402b85f6290c015414f988e2b3a0a0c2f304ae220c0a78ac902aa2b547c985451106081c284858d08a207140aa8ad50a7e34bc17d8301100e1d2c2a2888315922b9c4ab814112ae2b5422881550b1a14241038ac91f2614fc2a280f112ea17542e8897b111222ac447806103ce228423d848306fe00e42938c4703ba027c1a5867718822b2c41f8e6104d2154c18641dd95aa17546b7874b02aa1634564820701e217447c9888912ea22ac03088a1028e338c1448d2f188e351463b8f6f15ce37e415688670b8e354c6bd8d651cb63f2c741845105f60c044038545110634d44a183af1052059c52581f91c1a045c76989f517f200ac76e414196f20fbc6098e5b188e3b4c5658c711a8a343c73091bf1496171c8d981412306223c85a8df9055a2b540aa8d2f084a07e462f8e0d021a062c5e38e831ade31dc7e58d7b08d107162d7811905ce0ebc07889750ba242d441488ab00c222842418ded157214d40d18d51121e0ef4570873d1d52027c56582db126d053e5678e650232371448c897a82830bec3fe90c70a6200aa08ccaa520e500ae08c8ad519ee055469785f9133635bc179853f15922b9c0a090a915aa05544cd83011592081c7c9858d005600d45488b7901e225d42e8897b216a22ac4c1898900c21dac4508dcf028e232456681f5196500ae0aa858d159242a456a8f93040e142437586f70a7e0c14180811f19be345c38790f90056373c41f85b316f218dc37280f112ea174485a88ab06a601844bc81e718a500ae564888321522b5437586f70a1205542c6802b1f2614fc182830119be345c4b5870f21f2373c41f8637216a053c05e81c507660fbc2d6882901e225d42e88193115637b403083151e490716488911b09120c5409f812a82831d2475a826b1d8637e4598821b06ba070415682cb09de0a7c03e84011e9246cc4398d7b1aca05046b78cf702aa34bc2fc82f3080246cc6bd874b1a8a206463b8f6f1a7a09ac55b81c1195a274462f8fdb0e6a25d46688e830bea236455489f31c1a332c66790170859050656681831899049656490b5024a086c5668043058614fc5628acd0586) (q (ReplayFast.packedGroup 6 0x396c80a818506c611547228a4b0a6a3f2c08b9065028102b67098df91c1a2b540ba817d1ade12146978c71237e171c02b8ac91a1e317c0c58d531af63e3c0d2888313322b9c0128c1d185e22e44378e831cb6061401e8d4508de33346df80ad0b6616b4652837b1da602045258117155239141fc8cdb0d462cec67180a503c902b66388ad502ea05f46b7805718be30740128c2f1332220c01e8e131bf2061445c80ad00920652056cae7090a34bc8df85c71592343c0c581a51aa635ec72d846f1b7e38346668d451f1e081c4378e83032233dc2ab8b071f56331c64b8e8b132a06547828f71202e3304057858d0fe242b41c3814719ae308a024ce1315aa2b247c980570a12078c2e880a7015a013c0ac804908d61a040cd40ad95aa2b247c988831c26009460e819d0a7e067c0be8d6f090a34bc67b85f9183a14fc40c8d531af606945838213159222e47418e0d1a1e396c5738e13182a37e45bb852918be3e3c22786a51fb62b3c6a2846f18e21cd443786a3199a36fc66388b7031239141cd8e8b1da626542d68f050fe20e1c61181010a3e338c64380ac833f2b2c352833c833b290c84485290a821a0403084250be9065604081e28323081c5828ac91cea057404e8081014906164418999040e2b2400c80210a8609d404d8e6112ae377c2d7884b15222a844748e7504ce20fc0af90f914862f3c8ce85eb060a44c484088c9048505d602b802515aa044e24284510b1a081c0728509159201042fa89871332054c2f785410e2622ac089850902560c5477b900f12f1044e1b181130b1a081c564838b1cc20df40ba4113935625e2012c02515a9029602788ff031d009602b853f141601040c2820b035e35bc7068df91592317c68780a518e2311c6a2822b199a3a0c242858d2332044c2e8808107661ea44148f71032a07bc387802509e206443404113841606142fa8989159214fc02b811303c616cc4cc888321a200ac521870f05de252c6528c6b050a3f8c89140258b5a16348cc8509040e3e4c03081e7215a2c140a38483095a37b41bf8ab90dc6009401c81a3077a06741df8d51033e2b846d781ff05b60afc0fe82fc83df081c7c982e908da31446ce4195890a34bc43385c7111a062c6a9886f18ee0a5c6028e0d1f1e2aa46658ec31d2e07bc7d5855715be065467141ef9c1a405c6608bad1d160b1c1c38c23015e293a0d7cac9057217540868865017e119c1ac8315035e07ba115c4851a5e062c63b886f1ede41f46b782510aad082e6238ace830b095c1798ad502da080c620820b05e6095c5058df91c1a12146978c5f10ce171c02b8ac91a1e0294638818b1aa62b540b68d6f1af63e3c0e08eb30a12069410185f5124a1abc48b8e711d8631044f9829f0b42260c4c480410a7e3a0c43787cb1a8a11bc66687f719963a5c134804f08da10e42358b030d023bdc18a890b008a2ae41a38ce3035205247cb84470f8e061480b8e23120a08ac39642699d06121469788670b8e062c0d28e0d199a354c6bd8f8f0fee332c74b8557045620c47d58873202e107a105c835159d044e284804f08da2c0c8ca40a58bea0bcc12b805715aa082c4c288ab15aa0bcc5058ac90082015c0528112841707040b68203124a310435683c682272b3c1038ad51f261144284820b0ba2020403085ad160a057c256815d1bd6044a105c37303c5044e521904a814b0354882894c80af044c2fa898904162b2c4d18ea91106210402b867712a21a14052862b17ae20cc217850684bf2b2c387910706962ada105cacb130a22a408982f1114e0fa2089cacb130a229c19e8c2f0bea2b2c42088831346290c41d863504161bc4820875f02260d3c548913082fb097c567810d0a7e30741348c2904fe2b342ea820f159205f4187427f85ba2b2a134cac9232e0cf48828aca84bf04342ea8ac904a20c3c22883ef0e1e09065698a4305ce16cc4cc89a511060bbc4a58ca5006a381c66e8953050a18b448188310d0e17d20c7cad311062b9c564846d1cb6121410389991c6a3e4c6fc843d1d0609446b78d2f0b1a1b9c7dd82e7031e2de408080850b5616bc1e9806f194a338c120826912ae391462f82931af63f2c144827f1da62b4c72d84851c1a239c12f8acb18e232bc68784bb1ee2045a13fc46f05f509462ea82de849b14bc0eac17f0925022661480888393221444187b08313396c64b406d82ba2b2c2d68207220e082c80c82b50312029c0ea81c9007e01b20efc8a915962664883883b0c6a1c3c3388c4101d630dc1bb904b0eba329c52388d1118e1eac358886a81db33dc076414198be338c1448acd159235bc2428d2f1ede11bc2528119826e03564c288a9029d02060038ad30baa0204566888313321e941c28c40811326642fa888312ea2ff47498dc512320462040c48515920b0c4cc82070b961744586804112ea22ac843851319363e6a01ec7a5070a203a003cac9000e172c2e88e59090a0ccc56884230b22142418f8599178a149c0f3808100c1001e2ea90b51bf238346b78485043e35ec7c78d2f10de35144518c05159226645738ad3040e172c2e88e83007a022472285910846396c0598ce3051211bc0038e0d216a37e42428d2f040e16440598ce3051211bc666821f1af63e3c6a281df090a42d46fc8e0d043e35ec7c789991a8a081c697828908de) (ReplayFast.packedGroup 6 0x1e62e882bf0cb2019c5648ad50a12114418a848b06660d6403b90b506fe06a45648ad502aa163422880e5007e14d44144077a16a2ae2033cac915aa11442c6850915fe0afc164807715920ae41618acd05963774564815501323b4c56a84510b1a039456580670c9e01e203bcad114ae108c6d4831f1f4e0f4c09f83fd0a4e1a04111802700720e240da81eb15c2174403b408395a62b54228858d05b2405462585b3159e377c0c78951148625aa03ccc5f15922b2c687815505860ae46b78c710976338c7cb8ed315aa114469782910386013c03c84470bfa43b47d58adf1a8602040c7407995920ae485a8df91d863a0c72d8ae71ade055469782c319c6174c2e382891aa635ec30788711b7e3a5c70690d915aa14242288aff198e07947458079010622dc0a641c395920ae47698291216a37e47618e831cb62b9c62f8acb1a1e05541618d6f18e212ec6978ce30ba6171c1448d531af6183c4388dbf1d2e383486c8ad50a12114457f80ed198e07947458079038639142cc808283872b2415c8155058635bc25d8e83038602bc0a640799d0619b41f5807885232b2415c8d6f02aa34bc1618ce30ba6171c62f82891aa635ec3078acb1a1e31c425d887115aa14242288acd1d863a0c026835515d60bb40768c09033e3a5c1488e45018a079474590b51bf2333c057814c85232b2418f87470105019e56482b91ade055469782c319c6174c2e38c5f0512354c6bd860f1596343c63884bb10e22b540338355216a0a0a033cad50a12114418d848b03522b2403390b51571019e70690d915aa1424010801d20561c8c2288ac91d863a0c1ad80831c8a067c3fb90b51d2e07946fc8bd900cd026604c8ac905720b0c56682cb1bb90266564815515aa11442c680e50a12099c04c84c1150e32747d38e4515a222bc565864f058e0a5471042678ba216a41d4409985ba026402fcac908422b54284845115fe16345688a571b520c7c1e9813f07fa113434081b500bd026656482dd02aa0afc1648e9115aa11442c680e50132099c18d88ef063e39140aa8d2f15920b0c67185d30b8e2b3415c8ad50a5e45446a98d6f0a5a06947068cf708a216340728ec31d060a446b18df9099608546668191208a3a5c5d68e8b015e053204ccac905ba10840aa8ad508a21634072850915fe02647228b4f1b5223bc09f8ea707d618fc0c9840d2065099e56482c3159a0ae456a870f0a120b2c2c685b1115e128c11784951af2204a04ccac905920afc74882dd056a04741618acd01320ad4564842105722b54284815505861144566858d08ee22841338ad50a1230ac1b38d4684cf351c01f859b159e393204cc70f15922b542c685b10a12116c15f82c91d220b7415a811d08420b0c5668aff0596351c753803f0b8a149c0c98e5f0a862b2415c8d6f02aa34bc1618ce30ba6171c1448d531af6396c3078ad50b1a16c41178ec31d0642d46fc8d651f963a5c17381551a5e3a0c567846f0b5a02643e4826703ca128423e42f19daa045a173c99915920b0c5668f4719bd0ad6564906702aa2b54228858d01ca14244578a8711de0ad416342dd95920afc1648e9115aa3bc463f8ad50a1222bc2288a871f4e2b44722815515922b54228858d01ca0ad4565864f193a0b1e56482b91ade055469782c319c6174c2e38c710b6e354c6bd860f15aa2b347618e8318be0a4425d8df910e21f240c88e97058e01340768ccf015e0794745814c858f3b0c7418ac9057235bc0aa8d2f0586338c2e985c718e216dc6a98d7b0c1e12ec4388df90f92064474b8e0d199a41145d68e8b015e053215acac905722b542288509059620ec4d188130e3a0da214fc9f713ea250a149cce305122b346b1829315d23dbc5839036852734bc20140f39a5e0f3c0798ccd1b7a070a038cbdd00e10a3e7e58d7b022d0a165678c6880cf3334745806684b72b3c55290a904b60a140b78e84850b1c3c41d90151ba10a0e28489ee84fb09f401283fa84fb1a444cc827d06bd09fe72284851a5e383472d8ec315ce33dc521870f0bf225ac87c8c71106a2ca45678d45236611bc63b8ccd0506411464b8e6321b6184c0a68e83015d06fe0df870f1d6109d674580af0299070634889991bbe0d7c4c08917038105b63878ad502da056a0a6cec3149e2acc0a6838684872b240428185048502b622880ad20f62472134cc1d16ee113a115ca43085503562338ad304d214bc3638acf000203541154269910a059c18885b31a4d08ae18a8e08844b0244211821304221a041038acf165a013c828863f06260e9c204421f840e2b3c107840700722b44048842304120364105c2cb05863ec456641ff87e62b4a0fec5910a3905a6583816883cf081c11441e595ce42820f1c92d0ce906be3e481da833f396c240419d828e0b0c77e868883372834541895315220ee450241958586278c4f28d55196d064657381da831739141124083863e108c048859108b618fc0418dad067106162128ac48237360c08d897282fb249c35b4113963e2b22056cde7159101260248ad5004a015c0894049840e009402b8153185202b435282e902fa16b40248d9c82fb1214697886f004a30740a98c291a8a228c10f8ad502fa35bc6bd8c0500ae384c05686a505d201046988df915ce30bc45c820715923a0c7068ed30102029405d809d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x338c11a85b71af606947c78fcb1d2e009c0068ad1002a2b5401b804d02e9009e6a18c7718be3e5c56f80f3059a00a200ac037110626640068ad115ce396c7228017159205546978cf70bf201e46b790b50e1e37e4013899b0e1e290c4cc8463002a1d9c3b18a911529009e6388099159200345688079216a37e41568d6f02aa34bc67b85f9160e2b5401b8ae71cb639147618e83159631c46878b29004e354c6bd80570f923f2c0f28e971d1605340578ccf01722a9453d8734817300347228ad100f242d46fc8ac91596343c56a8c71004e3a0c7618ae71cb60ab46b781551a5e33dc2fc8b291aa635ec02b8fcb1d2e1f240f28e8b029a02bc667870f160e00dc44189991bbe32944a890f9106a1cd462f8fda81332ca40d28fcb0106377c652895104fe43e4391866d106a0f945674083954a01245674079806e2b5422888831332003456881550b1a2b2410785d5081603945bc8ddf194a254485a870f060643e441a8041159e0a740fc817480cf44141288acb11ce2b3a01bc00d15a200dc5698ad5009a14bc22e89991c6a37e420881d502aa34bc43385c71ade38345688ae71cb639147618e8319c60a246a981a51af63f2c7c78e9708ca3a2c64b87c9218232ac0a040379d863a0c0068ad115ce396c7228ad5006e17540aa8d2f19ee17e443391511ade183c6a98d7b00ae3f2c74b84651d16325c0338e5b001a2b445738e831d86391456a80370baa05546978cf70bf2219c8a88d6f0c1e354c6bd80571f963a5c2328e8b192e2b2462f8079001a384c56840799bf21f2426581191fb5019e2378cb10f91015e6b290b51bf100de0aa8d2f19ee17e45698ad508ba1ef40068ad115ce396c7228ac91d863a0c1f78acf1a8600dc6fc82ad00ae35bc5f58e0d0bfa345c6c88bc71f963a5c2328e8b192e43047c78d7b18da361c876801d0325015e56983ef159e2b5422e858d041e3f7c387800d15a22b244cc82851a2e0a2c0f48c88806f003485a8ad08053079413a4027801a2b4402681551ade317c20d40158e1e0382006cad508a2019c56481550122005c2c685091b52108c18f848b027e00341aa8747002a2b2456a85090b320bb40a58aca802b18fc19c81b100b60f9410983a7159d003656a84511b5204fc18f8509091616340148ac90846024400b800d00220d6c01c85990712285c0d48036801b2b54033800d0ba205542288da9027e0c7c284848b0b1a00a456484231f26024400b863f067206c401380150426041402d8057007e047406b40279592108c0488ad508a236a409f863f0672019c18f858d00521424293868116ca221456a8451002e05542c68ac912ae42d421b830d03ce2b3a006cad508a236a409f8ac90846024403c8ad5001a009c1fa40798c7e0d841a88339002a0d641d38ace80e734bc6b98ab080cf2b2452b81551592024400b80730aca3f2472c806680e70f4c1e88ad508a201cc1089051004e3aba039cac902aa024400b8fc915de2b54228858d0a12295c2118fa7063e0f4c31f83fd0d0200e45ca805d0711019e56a8ac90a120c0452b401795920b0c5668017059629d202fce83015d00b60b78e64804b34bc5548a25173d005e56482b915aa00941aa8017019a033c0aa84510b1a039428482c3159a0b2c0168067005a009456482c3002e2b342a98a570e1e017c4c385f480cf0ebc414863d03f20e2418f831b15a214d46ee8987159625dc3878d0b116a22cc14c402d95922b540128355002e0334067850908a20afc164858d05b200b456a8451004a133c2c682d9002e202402f402d95a20ccc6d4831f1f4e04fc1c481ed07ce2e2c01684fe80bf2b2415c8ad506aa03340678509057e0b241c085171c9a2b3a012cac90586005c06680cf15aa2b3402f8ad300ce015c0128ad50a120d6418a880906fd0096095854115a62b34012815280af015c56940678a1211445648ad10666295c6d4831f07a604fc44185270d0204ac016905d07122b2c3da889f11ed017e5648ad50a12114415f82c904ce019c568833300be01ca033cac90572005c85a8999019a033c56a850905862b3472d8975115636e45728e4500ce2b240aa82c319c60a2469782b91ade174c2e381a515ce3f2c85a8df90f5238346a98d7b159a3a0c43783c90092050433682f080cf2b3c3878e4c802f2b5428484510b1a019c1ac831500f20b6400b84a3218d005e56482b915aa019c1ac83150a1211440aa80790666026485a80d3190a37e47068ae7002e004419d8e450b1a0b642d98e5b06f208bc07282c319c6174c69785c7111a2b346b78aff1d863a0c5698ed3010608d46ef82ef18be31c47cb8d7b180a25544ab809f051212ec10a8fcb017233340f28e971ee212d420a409995922b54228858d00ce0ccc03c8509062a122c16c81ed06b20afc16490b515722e2c863407995922b54284845100ce0c54245858d06660d6415f82c90ba201e41d78b6503da12640b980991aba42d455c40998ba20204198407995920554033833315ce0f447228e5b05722b542e8858d0a12114418a848b01ca34bc1618ce30ba6171c5668d6f057e0b241658ec31d0601e411984c109b21fcc7698c9d18be0a246a9860f1af642d46fc8d651f963a5c5ec838718463ed474581e50f9212ec6ee8c7080f32b2456a850900ce0d6418a833308a2122c03c81eb00ed) (ReplayFast.packedGroup 6 0x20422881bf0481033e567800d148614ea056c155023a336c722803d1bf234bc67b85f918e22ca46a98d7b0f920ab46b28ad115ce076c7418ccf16563a2c4cf80371d0602bc06980491da9024e021815505862b540808c3e80df332c23c400f82aa2b441998423001d00f60aa8d2f007a01bc672809310de033c6b78f6f1592317c2524093807a31c40378ce50b6e05545678d43015a00f40378ce502aa35bc04982b719ee2b2462f839e815b3e5c05640cf95aa00f4565806f159a175406740d59a5e2b3c6a2886f08d1024e037812d159a00f45658ad51ade05942ea82e5056101be037803d01ca01bc6b7803d15aa00340aa8d2f012605fc5648c5f066e11bc835845d0a5e124a063ca7b1591024e01e8c7100de2b2c5648d0f028101be56a85d5160e00f4565800d02aa34bc0378ac918be0ae48828835066e1c3c67b8fdb073e28a46718f990086350c2168a650126043483587fb0485024e56a85d5001a0d544fe8ad3154a0bd47be83ba80df2b3c56a85d5007a31c4565815515923e64037407f95aa0d542848c8c809731a4567403d95aa05540738ac9007a175402580d500fe039c564803d0096338c2e982b915aa2b343878155107626740068d2f220a33dc8a880c7159e350c33d8c7701b2117431a8bef1e8e258c5428093010a358c33a810d085a0d542968a6513f6300c6538335067e000437788d7204d03660638acf20d6003206acc6f18d201ba063cac9007a039c56a910500962b3400680c720d625342d68238818f2b5488281551a5e0f0203fc0e7159200f456a883b05722b44048842300fe03545678011818e004206ac635133a19ec8a4407f82aa2b542ea804b18de31a4037cce30b6e34bc5678d4510de0b7c63b825480970ae4021806f15aa175410782b10086267402580f51a8e10944bd404b80fe2b542ea820f05620b8c16a818700863e4c025845d03020d5c27d90ef0842303a025cad50baa0b7c0218ad31dba0d5468d911f072e119c06a842517ea303c1c9804a81ab26744bd407f98d22b3a037cad10122108c06c406b95aa144c1038a0716463dec05281d300fe1564035403d907635bc56480e7133a0554697806f01aa2b24073803c80df2b346728043117e0a24568846f0cf618d44b18104807b20ec6b7899d02aa34bc31a803d008622fc568814f15aa144c103899d001a281c0bf806f15aa1174126406f95a641ac04090e3110644cc5a384f703ae074c0ec90e911fe01fc037855904c5053e40c846f0cf6258c082403d8e1e2c1c0aa8d6f133a2b540068d2f19c6386c2378ced20d6358c22e85ad19ee072401e41058436351a06ac83b1ade2b5456480e7133a2b3c6a1867b020a2b341498cf70c6a258c0a7820b21fa2a14048808501aa2b420a7c7950f260cf2082cac900860b0c567867b1076039c4ce88bf15a218d44b1821b01b5039e56480e7159e31a40b280bf01762b545678c69133a04740aa8975026e01044548e93029e082c0e3882e81ab2b54006906b044e239c06a40e7933a058c33d8c6901ce2b2405f8975026e22a4749814f020a07d4566416382aa34bc0b2846f133a2b540b98ac910760554697816508de18d44ce8ad51486220c899820715aa003440c8e1b02c605fc0bd851311c61bcc04084f5118a3dec23381d7025626bc61a909882e72b4c22e8173040e03e480d881882e731bc2db8b2919c605fc297851306d105961558d6e82c720645038e1a82432b5408e835502aa16440f040f382aa34bc56f895901e63eaa08ec999113e25d203bcacd117a01dc5b840cd8e1e0824107820720a22b3c41a88170596018a05ccacd0e1e151436d895b0c9e011462c40778292058a02bc09506aa05547c9800d0b1a11448cc82c10c7a0a9409090ac806f05541038cd51c8a396c56a851306aa05542c68451020207ec01b852d00ee0eca01bcad5159605546978c71237e171c01b8d531f3235bc6bd8d0f140e00341038cd5023e16340ce809311f225444aa8e53028203344a7811d13d2277c54181bf032a0b0c7cd8ae70c1e015c7e58cf706aa3a0c5698ed313360e4405c816519be0abc00183e505061dcc311872e82cb35bc0aa8ce5169901de225816500ed05066b7815518be106a08fc09506aa05544c5898717ea08c47ad8ac9075a0ec40fd81cd00860b0c2c18589030a357404582db078614d208ec3550a26047416180431f2602540068093011635545f983211f3a2ae41c18daf0c7a09ec7fb411d82aa081c006858304ee07ec58880931aaa2fcc7ea411584f242f2082cc3d1cfd03ce6b7910519ed03966b78ce318e216dc5668b0702aa34bc7cb8cec81c3290408a8c96802338b4008834881af2e2424440d3a0da2f746cf8386817302e466840cf830e12c2066c7c9017342d46fc40ad9a5e31dc2168ced1ab2356c7148cbf0489019e03380790ea5026612b82f31cfd01e646b88dd12e9019e46c88df12e900de5948aed0b6d00a618d84c30921009e0088c39036e359c68387690c6e451200bce0d022d00562e881550b1a084409f88a100c210c42788461010100360aa800d159a2b542288ac90202047a006c00d15a200dc56a8015009a005c4738049159d005e0068ad1159200dc56a801500ce42d46fc804d1c1a35bc5738e5b1c8a005c76181551a5e3a0c5658c711a1e013c8df80ad0b8e)) (q (ReplayFast.packedGroup 6 0x74010872320ca13445548a5113e20fe2028c64f08b203ec07c80610c8d00de01a870f15aa000c41d899d006e43f44ba806700f223541bb8f3f1e8205843428e56806f01fc0094035959a010c1618ad50276000c4ce802912f6024c79c402995aa22ac1218680802f000c00b86771519005e001899d12f62624212811d15aa266c00b80030026267480a829f0cfa25444b54017959a0b0c021818501ce02140d3871d030e1be423183d50f461a82009c003133a2b4c00980171bba25ec4c1883b0e1e18a44cd899d001a405409186a10d52194c0cd9130803308241038c54802f005c5668ad30006267456a80cf023e25ea00bcad3000620ec4ce86350d4a290c441900911c619dc01586b9068a1a1433e401380262b3456980031076003400b8ad50baa2b4c08e800d06aa014400c8b430332030200cc003159e0f3412d4017821a438c5ae828680272b545698f99019d000e0018017159a338c001801115a22b9c722899915aa35bc2ea820f056e05546978cf70bf231c45948d53023a37e4156803d1d06430c0998d650f92076c0098e5b03ca3a2c00c8003002205546978cf70bf231c45948d531ade0adc861813315a200a43878ad51a1e033c01a886f1a8a317c0794029823a37e401e8d3d055a35940088ad11c8a3a0c6688b9f00de333c5958e8b133e00a40088ad10e1e266456a8d6f0baa083c74180af010e3b54521828a805302bc05640199daa195c1f783a91c1a2b3c2d9848f1a2e1b3464440179ade0ae456a85d5001a010c7cc8acf20d61fec4fe82430219004e00180111c8a00f408e8df902aa34bc67b85f918e22ca46a98d6f056e430c09987c9055a35945688ae703b62b542ea820f001a3a0c5698ed31172033c2c686e707163dc472d8057002d00466b78ad50baa00340088acf20d611141e883d3021a365c1aa8856800731c467b815500062b346718b07169a00dc08e8df9007a000c5668b0702aa33dc6718b4d19a234bc2fc8c711652354c6bd8d3d173e0ab46b2806f1d0601c40068cf718e2317c0018acd19c62c1c0aa8b4d023a37e401e8cd11a5e17e45948d531af634f45cf82ad1aca01bc00c801315ce343c741870f019e21bc0c48e8b133e00a45218b7301b100a66a2802902aa21bc5838c711a1e04746fc8d2f1a8a186400688b915ce3a0c1f783b300be1fc41c38c230a3e2eac00a8e451cb62e92038cad31daa0794745899f01a601c41038ad508ba04746fc803d1d0602bc6678e45064a005487940719d06317c76a811d1bf200f466881551a5e33dc2fc8b291aa635ec69e8b9f03ca3a2c1568d6500de267c069870f160e26646878acf1a8620d403882f905fe1b3479f8ca7015e2e2430c90171ab638343df87c1086501c608e8df9007a33445838c5f1a1e33dc6a18acf02aa34bc74185fd015e27ec0144037823a37e401e8cd102aa34bc67b85f91652354c6bd8d3d173e0ab46b2806f1d06391c6678b2b1d16267c56880910666338c5668c5f1a1e2b540668e5b006e00f408e8df9199e398c5838d0f02aa3a0c74780df1cde39c4207841712be16ec4b280c900e2055404885911a1e2b5408e8f931bf20034697886f012a18641ba8d451f3a41ac1ed90f280e32b3c6a18072806f00dc056845d064a005487940379d0604746fc803d19a205546978cf70bf22ca46a98d7b1a7a2e7c6678b2b1d160ab46b2806f133e01c4211800d159e350c8358d17006e2c1c56a811d1bf2055469786191b0e2ee455d81f91c1900de5d28bab1cde39c472f8b3512ca138c01b822b1daa0c8a056ced301a501c6006851f00e23b5445c83f0806f2b5422e811d08461644284831f03f2131488740298c322e2200ac11d15aa14247c984230b32005431f401995ce04746fc803d19a22c1c687800d02aa34bc7418ed320d62b3c6a2886f03121864745899f1982017c0694003823a37e415681551a5e33dc2fc8c711652354c6bd8d65007a00347418cdb15a2391457387c903b600a433680191172033c01b8e0d01e2055408e8cdb1c8a00f46fc8d2f19ee17e46388b291aa635ec3e482ad1aca2b4457381db00522b5400c80cf006e3834437800d183a38a400d80031332031c62f8d0f002616b406c8735015a049461e800d117200f408e8df9199a33940aa8d2f19ee17e45948d531af61f245738e831cb60794745899f006a3514123855702163eac3f8813501c903c67698e5b022d03664418a43001a2a9437a821d22590066014866d02aa047466d8ad11c8a00f46fc8d2f19ee17e46388b291aa635ec3e482ad1aca2b9c0ed8e831daa036456a801b00320474021851311e603c206cce0d199a41145958e8b133e02bc069402982aa047466d8ad11c8a00f46fc8d2f19ee17e46388b291aa635ec3e482ad1aca2b9c0ed804315aa144c00680291b0e2ee44378cab09a2033c06c8e0d11e603c206cced5007a04746fc81551a5e33dc2fc8c711652354c6bd8ae71d06396c08b402982aa047466d8ad11c8a00f46fc8d2f19ee17e46388b291aa635ec3e482ad1aca2b9c0ed8c5f1a1e3a0c07a8ad519b62b44289803701b211740aa82c30b1a051c01483e481eb350c2ab8fab199e2cac745899f019e3b5405780d2819f003460e8111019d039e045818512f503961c38ba5131a308a01aca43001a20d45528ca1006a35f206ccad5001a) (q (ReplayFast.packedGroup 6 0xd48838ad3013e117429685ad002a001c0068005006a2b4c7068beb000a003456a85d5002d00565668b2112f638cc2e88bf500f2029c5e740059c1a003456a804d0009001e006800315aa00545648f93000e00540068ad5009a0012003cc69220e2b3c04f820700321174297911305d6073c0368049000d0066001800d18d22b3c56a808108a2063a00acac9002a2b34001800d15aa00642c88c69159e081c0594019801a2b9c72d81551a5e000c63791bf0b8e223408e8df91652354c5e080291ade35ec6b2803d1a7a025c00a8acd05862b5409d8513159639142c68093005a051c08080191dba06e43408e73157100a600a8acd0086365456a401580062b2c41d8ac9002a000c6344015823a00dc0148e4508460244018859115aa2b3c00a8431087500560018c6f02aa34bc6a28037005239140188acf040e0484046886f001a2b9c72d91bf0b8e223408e8df91652354c5e08d65007a34f404b8e83199a2bac2438e8b133e2b546b78fab202e035c0698ed321e600541e540318006003456a803118d22b4c5678443002d00de0aa8d2f000631bc8df85c71652354c56a8d7b03a235bc0c38ac90baa31a411f402982aa34bc0018c6f237e171c446811d1bf22ca46a98bc1001a2b9c565803d1aca06bc016801900621c3c5648029159e0f3412d4031959605ac05a402d9d06003401e811d1bf21f240f28e8b15ce396c001815515a63b54564848f0e4619b41e4804a801b2b442c880031596267456a800d1592108c02880191076266c01880031596014400c8037159205545688591133a2b5408e802d00062b2c028801915922b444ce815500a619ec317816f0dea2a9473282bd0d82088408a4053823a000c565805100322b44564842315aa055456780530e1e000c56588491591014e21890bc805b2b340f08acf18aa18bc0164031a1c63b7460a863518d2290c44180d11c06229c3a2805301d62b3c4719041184a2ddc37880311a062e445bf8a91079623ec4bd83d71d0101460018ac915a22b545698c69159e081c8798015079500de0018acb133a22ac4ba403580062b2c41d811d001a18d47018c1d0d4a0c240298528805305542c686e700062b2c4ce8ad5023a25ec21281a103f1005e0018acb133a00344ba897b026e260c4c481de800f2b3402181ab15a900165038acc8007000c56a8ac900522b540018ac9220a35bc72d803d023a37e400681551a5e3a0c00b8ae7009a38340028e45000e00d4835845d1f4a338c0e285d30b8e354c0d28d7b1f96004c745899f006e396c00b8ae7000a391401a8ad500062b24882804d023a0034835845d000e3e940e281551a5e35bc67185d30b8e06947e58e831bf200f46a98d7b1c1a081c174815d0b5a09bc0e4843712aa138c525811701123b5201bcd43006e3b5424780d3116e289408c8f9680532b3409d85130586010c0bf8029037a072c7bd8b551a7d00de0068c15215209a201ac007000a391456a80031592441400b804d133238345738d6f023a37e41568e5b007a00340aa8d2f1d062b3c10382e9006a11747d2828d203605742d68ce3013e026c1d281c90ba6250c4a48bc70b8e25547e591b309c635ec08b80831da900d60018acf05d205541038007000a391456a8ac9220a005c0268e0d15ce35bc08e8df9055a396c01e800d1a5e3a0c5698ed3010222e4052818f0176027415d806b08aa36446718bc7046a0a3a003c8ab133225d2002c999000a22ac4ba400595aa2b2400b811d000608942119105009a1c3c01a8005006e17440038ac915aa000c88280050e1e1a8c5678e4c800f393456781ef000d00de2c88ad50006013c006839d064e41ac3518ace800b2b2400b815515aa04740018225006a001421181550b222b5400191050e1e35b40c68acf062a0264150811a800b07f42c883af084602444cc870f001a336c5628045007e14d400283190812255c34c822d0a2a337c03b403595aa2b2400b8003044a0244027863f006a2b54001811d1592005c07e910505960b44387800d008a2dc439c8812806b05547e4401795922b54001804f15a20ccc01a8ac915aa000c0278ad1001a41ac00b863f14ad00d656786a308d5005e0ac8ad48007000c564401395a239143e481e48023062c568400f9cb60382001c11d00262b44211833315aa004400b8011001e004c001863515a2108c0aa8091066620ec4ce8ad5001a19ec835896308ba077406e8acd0e1e3a0475383e6802f2b3c35185270d0200e46dc401180262b44007800315aa04ec38785410c6a108c048883b133a0f144248fb30cee4522007c0130006005c72d8ad1002218d408e842302aa16441998e47107637e41568d2f19ee17e401e8ad5001a3a0c05e80fb01f204ac007813b19c61c3c2e991511aa635ec6b287c90ff200d456a8013066604ac09d85410556000c60d8bfc806b2b3c3358de515a63b4c45c8a3f148636448678eab022e057c706843104d9005e19982110256087a009c017000620ec01a80370c6a004c4ce800d00a219ec4b18119017e043410d86bc80a30fbc5674017807a04746fc80371c1a333400180350e1e005c76a801315ce20ec56a81551f2634bc67b85f90baa17444d98d311032212410d81191ade354c0d28acf1a8a0a346bd886f1a7a396c5e68051007a04746fc8ccd15aa00340aa8d2f1d06) (ReplayFast.packedGroup 6 0x3656480470e1e2b442ce8091001a0514139800f01e605545b480bd20b5003e568859d001a2b54569844908e10036006800f008e00e45658ad500521b2c568859d009b2b24014836d106a1c3c568842322da1072007c009008e003441a870f01990036564800919ee00e4638845f1a2633e40238b070096338c8618c070b6a18546a2886f1596343c568859d0122391c56a8c5f086a21c40aa91371812031423c800d001e2b2404380f30012011c387803915962b442ce80911332108c52c80731bbe43e418e84050c9e01c46f78019101d0036211800d1592343c89b8d2f086a1f1c0cb83290bf604146b7400d96560032007cac900722b2c6878009008e2c1c0258ce318be31c467b91371a5e10d4761886f1cb62b442ce80911c8e003c0798e831d2e013456480f315a2167456a89990846377c58681f9063e023a026c7c70846377c5958e63063a3a2c3278def1ade1d4406f814c801f2b2401c8c71001233dc5658d0f0096338c0238b0718be10d4723804d15922b4c437804b19c600240238b0700722b2c6878c7115a2167467b8ad5009e216474185fb001d013e564883f15a23c3c1b7404d8f8e2cac741848c801f003c246404b95922b44161803915960244779404795922b4456a8acd012e1b2c0238ac915a22b342ce8091033a019423a4047959a2b4456780791bf500e65648ad115aa20ec01c8acd028e025c6218fc280732b24387884900a220ec568859d01222b5459b8bbd133a22ac8978509063e170c3838d810346016c1048c410d960a9c15484f4804308241008c40801b3a0c246400995aa0d740068009159e02ec0148057006a02ca006c009159e00a456a86cb0a122b4c29786e3164a014a004c0090032001c6f840099592002416582b9166100265648ad50a12008401c821b0012006c01f835d11122be2004cac9007200840048b1f231a2b54236806b08921424297800d1332222407283690076081409780471596149c18a81ac80732b240108009163e46340358ad508921424025815d0a5e0034568809108460c7c2ce899906ba07246c08b25019e02a402c8abf025e27aa010cac900122c7c8c68ad500d61424025802102ba14bc00682ab1eda013401c803f01963ef44c78315009e2b54224815d0bea261c01d8acb1332072407d80cf0366026c2d3404f95a2295c2ce8167133204bc4f5808f012a07fa026cac905562c7c8c68ad508da01ac224850900960574297899906ba07241b480cf008e01a4586919080972b2456a806b0a5e00342d98d9b0b42015c4cc8c9308ae044c238850900962b240048d2f00d6366c2d08c930116067467185d30b8e0e2c6b78e5f15aa142402f81130b66015c22b80211cb63834297835d1bd62b8c114828904c2354c0d2846f1af636fc86c8e83091a17d464b89f30479012e29a803f06ba44bc1b48deb15c62c346168ef720460172010c11300d6057456a804d15a2012c00f8055009e0234010404f959246340268ad101620cac0a88201131e31040278fb880ab2b546498d9b0b420dba025cac9231a2b540268ad108460244035852f001a2664025918d15aa0134035800d00aa2b2456a804d15a2108c048808880ab234c29a865700f5012e56587ff009e193c75e870f15c602845648acb00aa026c730897501fe106446a83a30096252a050c535007e2b1203dc10300f6052c01d407b95922b44211864700f604046c0406b95a602340354089959220ec387822122da0162035cad300bf2b2458f8ad50042013407d4021959235fc56a850915a20c7c21186cb1a023604245835d004237b44cc8b0c804303cc67d8dde801b2b2456a802115aa14bc0ae801d011a2b246498dd5001a115c211808915a100865698021011a142418d805f15922c7c56a804d01f5017e6c086cb0362122a010cac915aa108c5688b1f009a03ea006cac91baa028422b8089001a168402f83fd036205c4259401d8042007418d80b680670c541908ac915aa00cc4c7806b01e6021c75a8a591bbe01c44ab821b0a7e006473085271afe37940fc4099805202646e980a6821b2b240458253033a08246bf410b9592263c79a80850272149a019cac9008e00ca082cac905720aac100822920410406564831f23162c7a07eca5900e1023e568808f231103ee001827c81f3000c0e040f5800605f2079c0030d2103c6001817681d7000c10b40e7800608ea072c00306a5037600183948163000c05840d98006050a06bc00303ed03460018d20819f000c16b8ad6819b000c1d08ad68193000c1a640c18006056a05ec003065d02ee00183fe816b000c5db8ad68167000c31240ad80062e62053c0030e9d029600183ec808f000c023409d80060f8a04bc00307c1025600183dc8127000c1db408d8006357a044c0031129021e001843e8107000c478408180060f6203fc003050101e600188ba80ef000c35a407380061c5456b407180060d92036c0031bad01ae001855480cf000c1d5405f80060d0202bc00314bd014e001832c80a3000c1cc404b80060bda024c003040500f600182e0806f000c167403580060a8a018c00322e100b6001829a8053000c33f4019800609aa00bc00304b900560018258801b000c35a4007800608da002d01701ad000e0038005000631a4567820715aa00345648f931c1a0d545658635133a)))) (q (q (ReplayFast.packedGroup 6 0xdac62f8618804300344c386ba802b0304025401395922b34387800f15aa16747418025002a2b240078acd0e1e008c048801115a6001456a8d0f00260ae4155838b003a086200acacb109204c4010869f02960b4c5644013801e0024566870f1d06004c4378011000a2c1c6718d2f001a33dc6b781690182012c62f801518e203240b040158bf2174c81e8d531af630246a2860f10e20052012cac9001e21bc00880051a5e002467b85f919c6174c5668b07207a354c387800d041208046b781690182012c55b860f1af621c46a28c09159631c462f8d0f002b17ec00a806f03ca1232011c9bd159100860088ad3000a007456a4013801a004c565802103c6035a010cacd00260064565883b0e1e0084560801115aa1424011401395922b34387801915c614fc2ce809115aa00445698449000a003484b84290bea2b1407a8929007e16cc05d86af0a120074304831f00c6234c04f8e8d027e122c29382651cc21a0424e83df062d00460068acd01e200240088ac9001e34bc0048cf70bf2338c2e98acd160e40f46a9800d01e235bc6bd870f02d202640258c090c1e21c4567800515aa396c0398ae701e6021c44480f914b226646ef8df91156229c7af8fb30092255c4a8821b19a200ac6bf86cb1cc225e46ff8bcd120e00cc13f40119596097c18180c914b2024c7d9803110b500160068067001a222456a8005001e003406c8acf10de34bc0048cf70bf2338c2e98acd160e40f46a98d4518ee0a5c6fc8011007608040638d6f02d2012c69e8cd1004a07947418e8a80232b541ae8df9000a2b4c007800d01b22b3c4378d2f001233dc2fc8ce30ba62b34583903d1aa6351463b82970022195c5758169009634f46688aa903ca3a0c7454011801e03646fc80091a5e383400883c119990046004800f159a003406c8acf15aa14240088013043600b46fc886f1a5e33dc2fc8ce30ba62c1c81e8d531a8a31dc14b8e0d1f1e2aa40f280051d063a2a016cac90dce1c3c3368f711b22234c7188761114217141834013800a03642ce8df9001e2b3c4378d2f001233dc2fc8ce30ba62b34583903d1aa6351463b82971d063a2c1e080128023001406c8df9001e2b3c4378d2f001233dc2fc8ce30ba62b34583903d1aa6351463b829715aa0ca47068f8f001a1c8c0088df9001e2b3c4378d2f001233dc2fc8ce30ba62b34583903d1aa6351463b829715aa0ca47068f8f0a12003474180231d1605a40258cc703c9004672290c11d063a2c59583c1005a4112002cac901b2003c00880910b3a001415c82b3049611fc011cac90b3a02440118ad5084e2b4c2248acf001a108c2fa898706ba01842958b24800b2b240088ed5001233dc0078d2f001617e467185d3159a2c1c81e8d53001a0364567886f1a8a31dc14b861515aa05a402588711812396c002800d111100166fc842306ba3344383801500de03844cf80d3000a2b2400680d9159a16740488ad515a6112456780b5071e3cdc024830b166211ec25e40059c1a3a0c2fa8f37000a260c4c480dd1c4602b471f89050079004676a800919ee003c697800b0bf2338c2e98acd160e40f46a9800d01b22b3c4378d4518ee0a5c30a8e450022034c01c8ed50022034c569800919ee003c697800b0bf2338c2e98acd160e40f46a9800d01b22b3c4378d4518ee0a5c30a83c115ce396c72288711f96267c0f286570fed00e60b4804b10e23024062819103ca267a008c00d11122b246fc80391c1a003406c8acf001e002467b8047199a0134025838b1d063cdc00880dd14961954040404d8072396c6fc800f01b22b3c4378d4519c6174c0048cf7159a2c1c81e8d2f015611a474188b680972b345838d2f1ade11cc39a404799c6174c67b8acd160e40f405580d480733914569800d01b200245668b0719c6003c6978cf70cae35bc23981690e6a00dc74180ae806f333c4448df8805b38347098aae802b028c663400f801a42d4032400d808e00e45658ad10b3a2b540068acf005201e4365804d159e002441a870f01990036023800d001e027404680d10032279c07e400f801e001c00c8fb30bdd003e564800f001233dc01c8c7108be344c67c8047160e012c67190c3180e00340aa81d10c2a21bc5658d0f00ea21c40418d451a5e396c56880911c8e02b400a82011ade03b45988c5f1812014c2fd80c51f96325c0cb8e6300a10056564800d009e11fc0a480ad005a00dc569800f001233dc01c8c7108be344c67c8047160e012c67190c3180e05540e8861510de2b2c687807510e2020c6a28d2f1cb62b442ce80911c8e00547188c5f1ee244dc60480c5033e01545648047001a0554568859d01220b2c12782710b2e2b54224804b0e1e00e4565842700ae01141c68f430a9611047788b3e80af2b2405f804120dd01566b785fb032e2904731805300a10056564800d009e11fc056803715aa2b4c224804b008e1c3c01c8acb15a216740488a5b16620ae421383b5004609c402a8ac902921c3c0488ad5002a278c86f872b008a1a2c586820d11560b4202ac077139a437c02280e31de20d7459240539592209c40f802d1cde39c48678453082628b421180b880a33b5486d899f01a63a0c747404f9592011c006815515a2167404884bd16620ae41598f4e801f2b2402381550e1e2b442ce8091028a09cc5b4824920b5) (q (ReplayFast.packedGroup 4 0x69c3b491208023039c008801902a500465648ad5001a0014505804100860dc400b8457001e000c0868d7f033a217c04281b7024e041a001cac9001e00140a382c315aa00340048acf017600a441a807f014a27846bf8035232e2fb45058c4300820044001816c802314fc0d3400595922b343878013159e030406b85a1055600a41b68ad500222b4c2248005133231a4897812880272b2400880051d86003c697800919ee17e467185d3159a2c1c81e8d53001a004c72280211bf20ab4573801515920084011899d225e2b546988009159a1c3c424883b00222b4c002801d0a121124155838b164a14c431a875702f214d401f8af8802b35bc0b480151af621c43e48ccf035e2cac309846521b6396c73140239592003c0048acd160e2b2c6878c7100ea2b540088ad3000a008400e8df9002639140068cf70046009401b801504020e2c32b8e0d199a41143368a4b0d3e02dc4aa8fbd0b420422012cac9001a2b9c0108df9055a00240078c7103a235940098e45159a2c1c5658d0f00ea1f240c88011000a3b0c595861308ca436c72d8e62802b2b34387801480472b2400680211bf20ab4004800f18e207446b280131c8a2b345838acb1a1e21bc03a87c9032200440028ec30e1e338c6978cf7057239346b78d450096333c595861308ca) (ReplayFast.packedGroup 3 0x2b24001800115a600140068ad5003a03645678ff50d02419410d40039592001402182c3010a000c29f81610082030c0644003959606142fa40019592003c697800919ee17e40068ad5000a14346a9814705863a0c005800310de0d0c722801100fe351463b82970c2a001c00080eb114e307409b8df91d862b2c06380431aca03543e481911d2e004c04281850df5004e5648df900fe39140a382c31d0630e40dd8b0701e235bc39a8ccf16563a2c057814c800f00440368ac9001e0014001810d0012290c0068ad50586082400c8007009205847d98c3d141614f47fe8633159601040228ac506e2021461c81b7027a))) (q (ReplayFast.packedGroup 2 0x2b4c22481470586142c0208371187206dc0dd802f01ee07cc0f880091fea042c340812b19fa359c01380db01d203bc2958835227e043c13685950b6608240568896801300140008ad315aa2b3c05d802901b20b12003cac9000a010c161807d00022b4c56a80070c9e01046a383710556055c0608ace800f) (q (ReplayFast.packedGroup 1 0x1f40218003000e2b2c41d86350262261409b85f5008222a40248f3906e2206c0c1844b0e424512003cac915aa00140078007003e006c00180430002) (ReplayFast.packedGroup 0 0xd1c262b2456a800115a6112400282c3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080001400000000000020044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080001400000000000020044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080001400000000000020044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 154, 156, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080001400000000000020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)

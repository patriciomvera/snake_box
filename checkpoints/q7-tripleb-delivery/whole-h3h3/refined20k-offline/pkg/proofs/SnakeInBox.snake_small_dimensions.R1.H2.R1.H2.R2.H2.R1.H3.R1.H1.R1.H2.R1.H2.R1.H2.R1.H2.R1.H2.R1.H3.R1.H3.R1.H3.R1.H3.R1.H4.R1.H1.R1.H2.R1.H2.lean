import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043c861) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7506a)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2bd)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x11318f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b45582d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021f43d875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x11518d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0x123816))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e478881)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d452835) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12222408809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x6704e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x63e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(finish h)⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842e851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2344580d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x12789e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69853)) (.fork (leaf 0xe618c29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1161ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x11018f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1131c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x120810))) (.fork (.fork (leaf 0x105147) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043c841) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x79072)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bf)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11518f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x10f195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1101d9)) (.fork (leaf 0x1021f42e83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21642b855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1141a1) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642a819) (leaf 0xda19426845))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de37c678cb)) (.fork (leaf 0x1da1b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1101d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d44a835) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15226444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10218428821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d18f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6a054)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x104147) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762b45582b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x10f18d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x106151) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568a5) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642b819) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b3)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1c7)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xee19c31827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5702e)) (.fork (leaf 0x1822c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x112a23)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b855) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45588d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10813f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1922a444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bb)) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59833) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x73066)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xde1b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be45d944f3862e0bfa278c11b023a0c0a277c8af15762a1a276c3b7076a0bfa275c46d14e22ef2260c945177112f65d98437012203a21d8c3b307620bfa25ac96d141512ae1c4838f0605124e1848bb5010e0234181804b00c60462248d05520c90f761ee8ebe891b0f7475e448b87ba3aea242c3dd1d71120e1ee8eb6869f0d3c6eb4465869e375222dc34f1ba511661a78dd088af0d3c6e7436986d2372222ac3691b8d114e1b48dc488a30da46e1444586d237021b5c36b1b5510f61b58da8885b0dac6d3442986d63692213c36b1b4510960058d9a88430ee46a1441b8772350220cc3b91a7d10561dc8d3c88130dd46904393872634421fdc3931a1d0e5e1cb8d02877b0e5c680436d99e60ef41b68ce487f30ef467043f7976223521facbad116d0fce5d8865887e32eb432142f9975e0be21f7ca07191a282a1f6ca27147e282a1f5c981147e28121f4cbb90a8e0bcc1bd43e786121a0c4bb86768227044c5da43e39da23b4c17ac8d305ea2ee21eeceb300023ad21ebc1d1176d0eee5da810f005e04521cec309131a0de6048808686ef0d6c02f836286e7346468d80a086d7367c1858da086d336f46df8177976e05dc3ba8bbe86a736b46068dae869f372c1878dcc8207362c6c48d5d180a357a07ecd7301fa35d2005c00b1b0a35cc6ba81fb00160e841dc8d85020634cc6a18d5500160ee41ba8d850206361c6b58d6d1aba357c6a88d4107ae34c20fdcd4718063522081cd751ae634a45fd8d2a80170f7408183b91a8a0e8469b839d1a4e0e4c68b81fb06a60da41b58373069e002c8319061194d002e0058cb4869f0d3c661437386ee33321b5c37319b50da61b58cea86a70d4c67d41fb86f23422081c3b907420dd41c983971ab2356c6a38d491a8634cc69a8d291a56348c6888d0302060db41b48ce319ca337c66981fb19a1040e6798ced19de040c1dd43dd87720e841ba8d6f1ae235746af83c71aaa350c69a83d79a4234645f98d1a878f357c6ae8d47180235221dec3bd199e0c1c66843bd86d2334a1ddc70717690ee669c830d1a750e861ba839d1a490dd61d083b906ea0db41b48cf519ee33bc6718ce519be334c0fa8cd087730e5c68243a18726344a1cec39d072e0de4683439d872634521cbccfd000633fa1c9cd0b061234321bcc35306ea33e21a9c36b06a633a21b5c37306d633621b9c37706e6332a1bbc37706f2418482f8ca486f3002c6594377869e33021bac35306da339a1a9c36b06a6335a1b5c37306d633221b9c37306ea417c82e8ca286eb002c6584373869e32fa1b6c35306d233521a9c36b06a6331a1b5c36b06da417482d8ca086db002c657436b869e32f21b4c353198a0da41b5905920ae32721b5c00b19550da61a78cb886a70d4c1b4905b20b2327a1b4c00b19590d4e65d834f975e32da005cbab195100260048c5500150d0e0048c5300150cee0048c5100150cb60048c4f00150c460048c430015001e0048c27001500160028bdf000d0c3e0028bdd000d0c360028bdb000d000e0028bd9000d00060008bd700050c2e0008bd500050c260008bd300050c1e0008bd100050c165d88bad17950c0e5d78bab17910c065d68bb1178d0bfe5d58baf17890bee0058ba900110bbe0058ba700110b8e5d1800a85c32e8400542df9736002a16ecb7d00150b6e5bc800a85932bfc00542c395fa002a160cafb00150afe57c800a857b238400342b991b2001a15bc89500050ad6444800a8567221c00542b1910a002a157c77f000d0ab63bb800685371d5c001427b8ea6000a13ac74f000509963a6800284c31ae400342558d66001a129c6ad000d09463398002847719c400342378cde001a119c66d000d08b633480068457199c00342218cca001a109c62b0005083e3148002841b189c001420b8c4a000a0fdc623000507d63108002839b001c30f80048387001c30e80048383001c30d80048357001c30c80048353001c30b8004834f001c30a8004834b000c30980008347000c30880008317000c30780008313000c3068000830f000c3058000830b000c3048000830717e400441818bee00220bfc5f1001105f62f3800882f7178c00441798ac200220aac4590011053622b80088297114c0044149862200120a3c30f00090516186800482870c2c002413186120012097c30700090496182800482170c0c00240fb8602001207cc2ff00090396160800081c70afc00040db856a0022065c2b3001103261588008818f062c00240c583120012061c187000903060c28004817f060c00240bd8302001205dc17f000902e60be8004814b05ec002409f82f2001204ec143000102160658004810703240024081818e001203fc0c5000901f6061800480f703040024079817e001203ac0bd000901ce05d800480e302e4002406f810a0002036c07f000101ae03e800080d301ec000406780f20002032c0750009018e039800480c301c4002405f80de0012027c06d0009012e03480048093019c002402f80ca0012016c063000900ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc84503477f800a0c0a3bece9905563a5a3bdce6b1cba309472f47799e4a254c7934777976603a45ff80e68eeb1b744264551864228122a5c55117722bc42a58bbe8edf0bcc266476d86c62f8c1af465385ae0f2a02dc05b0ca62ed23b3cbc108ee1d962a484248dfb28e450241d983b22eda373c2ab10fa2edc5da855500b20f5a322c171176d18b659a8b2f179d16ce5de8b4105ae126a28ac5b3179e2cbc59144258a3a30d428a441b89f6282a204cbbd05ae170424d43c793aa27445e743b9976603c45f180ec87432ef416b85af09350e062a781930a410dd65cb864485570dd41558bb686eb220c5da436b87022ee21b4cbbd08ce149c24d43538aaa1be21a7c3070c5904664bb8973060103f65da811317f2046207ac40f08162f3206aca09191e2812005c3530eca0d3c1b483931b760dac20d840900160dd41d083b91b3636246ce8d47078e03d46a48d471b16362468c8d1b01aa1b9c5d940f59a4234d407e8d491a8e362c6c48d291a5603d437e8bb481fb350c6988d411aae35ac07e8d80881310246a884250206359a20dc4250206106c6b58d83001636723b2c19b1bc90d4e6fb8df50eca0d4c6f34765872636dc22a8465087b066c6f14393887a1d9420c8d830726106c6b647659b3210646be8d731aea365c6c58c071b1110661c98d691ace0f1c1cbc36d1a990e4e1b684091aa50db620c87650ece0e4c1cb876106d91d9e1b98d1e8ecb1d0469747618eca1d845da8ced0ca633ba3b2cbb9176e33bc02e8cec8ec333b402d8cee8ebb3a940038ea68eb73b7c0028ee08eaf3bb41908eee8eab1d545da8f97089e3e523aacf9508963e5a3a9cff90a7a3fea2f4c5e9204a2cec81145e9977a17a23a8d0450686411a210d04d0012413a20dc4091aae10843a083a11a65102620d875106e610223a8c7411a61066e6ec8ddb03362f021f1ced307c62efc17b8ed08e9f160c18088f114091d365db85490e8e15a43a4c16d03be07623a3cbb703c601342b0428b9cba0a2c72f47438b4e160c58e47419a5202dc695473f9b12362c39f873906091cf678f8f311e663c947938f1918723c3a318c6310de107565928b271312169a0e8cbb703a202940ea473b860a1cde18683028e6b2ce43e68b248e630bb418e82c48e5f23cc2ce471b8d0e1fc2389cac91565137e7ee84df1fbd1c2e1d1839906051c1e05683028e0b2c746488b248e072cec5de46ff87fa042c20146f985e6130a37bcbb50e2a094c37ac72106091bbe0fe81ff05fd1bb61b18377177a128c24d814701820c0a375c0fb06051b6e43188671766010407546d58dee2eca369c1930d8305740ef81b88d7f09ac0ae824e80b7016c5db46bd977a14a4234849a8d77135426b83028d73120423f82fe8d6f14942978bcc8d6b2ee41c0838517d6112c5da4321978223d41908bb884a72ed438a82530e211ace255835c8d6316bc23385a08d5f2a145de46ad84da0c0a355c09b01d11aa639d873d179d1a9e55e8ab9156e2aec18287350e6e2f3a352cfdd157e3f7a34fca0d18da283a34dc24917de0932295c52b17811a4e190851a8d232efc17584d5098f133460984c68d1f28e45228bce8bcf175c2f344eb89d6145a344cb8f13161b8450246858f821ef45e7467d8f7e1f145e74679976e2ee4303854f0bde0dec0e880fb014a0c0a2c1c98b0b0519d63c187e5109d19ce4c488ed140d19c6364898b140d19be43e87dd10a519b65df85470a3519ae434884e8cd317041e546679822075a332c6c31726214a32fc833179d19661bf8bb88caf384c71442719cba09c472f4629977e1dcc314464b98b61c6a08bc1171769032606480cb0489190e5e084730a8e187a31ec5490c3d16ce5ad85b28c5f19e42ca460994461822315cbb703b6304c2b04629977e2da429f8627955a321c55846258a862f32311c7610eb118865e08515188e146230fc51517811876806832d201d183e511860e8c373da42098f6a8c333f747ef8ac915960c1230bcb2119022c9a05bc0b70d4a2ed230acf431ea9184e7d083111f45181681786048c232efc46482b70bfd183e36288e9141a183664a859c8c171b3c5c788528c131b3c5c788e91411181e5dc854f06fd17962f290388c0b179481b460395722adc5e7444b94a2112c5dc460196c22d5c5e745ff955e2efa2fdcb8b16c222045d245f98d7e19da2fbcbb90a9e0e022f9c6cf171e282a2f8c3cf185a0f422f7cbb70a9e158226ccfdd09b23f7a2f4d0230b8640922f3c2010b411796819833b206916de2db8bb48bc7288c2ce45d58fce1f9418045cf8a7e2c722e3c8511902215a2dbc71118c61c4a2d9cb65179d169e3f187e10601167e474858c83b7076c5db459d8d8a166e5238a088b3325344a78bce8b2f0bd45df459593161f8c36486768b27132461884ca8b1b260451f8a0e8b0f1f745b488108b072624180438387062ee22c0c33b0bd115ee5d98a230d9e1bc22bbc45f0a3515ce5de849b0946030426a83028adf2edc0ba854907ad13ce18c84f28adb2cf458f4569882210341814565881e1734200456395e215860ea8bb68abf00245c48aef16c22e922aecb2f16ae15122adc943190e251a2accb3d16820f2a2a2cb25192a2c8229fca7314ea0c02291c95112960c12288c4610b41142e37a8bb289ff28dc5208bce89f7286c5098bce89eb) (ReplayFast.packedGroup 6 0x18a2317c3090d2e18ba324ca570c91198e52b86628ea72bd445e466195ea198232ecb990cb91d465cc896a8c3b2e5c45d45e1972e2ba217ec5e105f90db61b68882877b0db46bc83bd0ea63642213c36d084e1d446bd45e98c3a17a23adc75b0bd121de30e887691831d6c43b48bf9fb63faa45bcfd91fd522d67ed8fe891673f647f448af9f6e3f22455cfb71f8d22a67c2848a91473d9c7bc48a19eca3de244fcf671eed22767b28f7691373d0c7ab48999e423cd244bcf231e6922567918f369127116c78543dd9d060f72448ce8507b9223e72d8e6e911b3964737488b9cb639c2444ce311c89221e7198e468017002c71048858016387a441cd79084d0db6441836d1a9d220e6a58d64884340f42104465a076108222ad03d208110f681d904083f707ec70443f983f6381a005c1fb0016382a1c9c3f91bdd07ee441843d08ca11540fd83931b71220e1fc8df291030fe46f84421a07e10822f2d0310bc917a681085e890ef407c2f447a5a03a1e923bed01b0f4918767fb861c8eb73fd430e47419fe61d023aacff10e8112367f7848c89173e4c24544859f221212309cf8f0c261d547cd46138c263e9a22dcecf08b51166766845888a73b2c22947579d8e11421f1c4830eae1d6c76283e31da91d6e3ad8ee28eaf1d5c77843dd9d2a0f72214ce930851105674884148ebb3a341fd448390ea120c3ae8e8b0efa3a6a3aec75d1d5121d673a88739cc221c6725886b9c6e215e71387619c22115e6fe8445833637a2213cd8f0779066e3a9819b08ae11146d88d8d084d066e0cd8ddc8ea735dc3a8cd4b1ac10dce66f8372892333741b94421892210843a8904a88431084829449189221d4c3a890488ea71084828461d8c3a402c3a990008c3b187480a47418e8240243a98ffe8e831874809448d891a401c3a98ffc891b1874808448b89161d547cf448b8c263eaa242c4850eaa3e72242c6131f5111e623c87551f3111e63098fa488b7116c23c83e31db911e63ad8eea88b71d5c77c445988b2116c1f18eda88b71d6c77444598eae3bda229c45308b20f8c76c44598eb63b9a229c7571de91146228845307c63b5a229c75b1dc911463ab8ef287bb0f74228877d1d4511463ae8eb088531234214877d1d4110a63ae8eae882b122c20a877d1d3d10563ae8eac87f712141fd877d1d390fee3ae8eaa87f30fe422d81fb1b6a114a1fcc19b1bc10ef61de845908a210a46d943bd8336377a1b9c4150e820dcc1fd83bd07f21d82236c479177e11b45358bbc8dd7400c2a59004889f3e2421c8f8a8897112c2278bb4858b00041b183770dd60b12332c2ab0cc9053e185819d02de053a389cbbf11861c4a424c00111e2232444e4847977e1fe43fa8aa8810f0c2404780868edf2efc2e9876e8e63000439846a98612033c05780868d4f2e3c3ba45b3967216ca311c30b0c4517ee55b8ab90d521a9a231c001059a118c16245f9861217e22cac3090b29002600485fa86370c5418d83eb1771210e59c8a6d163d10962128bc09083100c6188404907f1b843e883e6907b101c5fc84009077281c6358a0e831b0c3c26b816d03be057c0c64839836a30240db40cd861a0332261c4c3177d20de003888e9067000444e482d865a2c02413ca87177920765558bbe90272acc5df47ff955a2efa19dc33b17011ff600288e48ff72aa45df47f395622efa2fac93f17710d0e1a185f481db03b45d946f18de22eca379c6f31765157e522855e8fd70004162455b8ab62ee23f4c94917711f8e4a38bb88f8b250c5dc449b89362ef222ec30b029d0c46188845c8f030c3c3c047c18612021a073c0e7176503c60788bb281d303a45d940eb81d62eca077c0ef176500c6183803083af075c5db4313800a0c4a251c4a31779126624c8bbc893f127c5de449d893a2ef2250c4a117791efe2628bbe899b13345df44cb89962efa264c4c9177d1ef6187818c8acf0cb42b341d383a62eda03bc00300ed147628e8bc08a2f145c5e0451b8a362f0228cc51917811d6618587588577001c15d437d86fa2ee228fc51f17811e8e5448bbc8e332a2c5de4717951a2ef238ac343173d0e161c28bb886f70dec5dc471195062ef2088c1111769043e0878bb48cef1c5c5da45fd861219da270c7111769136e38c8bb4885b1c545da4419801217f21cbc4db09c22f320fdc42d03f6364c6ca8d8b1b12040c20c81fb1b26040c6c48d8b1b2a1c9c6ba8d791ac60e5c6a386d11a9110665d98123176a35cc6bc8d63072e351c36f8d4883f71e8c20c8d751ae607ec20c8d730f7e1e8c3de83971aca352c20a874106e60fec1de876107f233745f28cde8f7f10646b987a31766357c6b187bd072d07ee6ae8d6303f60e5a3decd4701a635223dcc8690ce91ede2018569081e102c0f681ef17991ed650e86cf07dd0c7618e831f05fd1ec65b487dd0e091ebe5df85dd177e05d41a947ad976e06740b783d68f5728146458a0a8aa32f0428e851b172a15423d4c46b05fd045608a8bb486ff2ee41bd837f05d21e9e03183028ec31d846784419883235f22f4c5e920511e962f490268f4710646bf437386e634723a0c7411a591e8601f806506b9093e1258c0f049d0e4679283911e4d1e6e72e88271cbd1e5e7b489d91ed51c3e155844f0e1e04423c8ca230ce6281c47783008f1f0d6c097835c8f17))) (q (q (ReplayFast.packedGroup 6 0x7ee37581fa90e31bac1b988708e771bac1b9873a88a30dcc375845095170dcc37587611ced115e375837308ad111637583730889109e3758373084d040e375837302051a5e37583730d2e394a444c00b1111221e00588869183124446045e9892217a243bc49110ed1d0624887408eab12443aa48af945e22ba455ca2f1155121622784848917113c7c3848a951328bc7d946cb945e3ed2363c6c70d960c02543ca350e2903c65d9811d007603c20b9c17308b92a1636b898b1409013e0d9804f0371165e5df830512a6230c2ff42f785ee165a076c0ef17c203b2541c54902e20f5a53bc41702620c0a538c1d31832076a535c0410526242a1cccf2507323c9a20fce5d0512397a20bc417083e2f32533c09b0b820f22531c7dd16d62c72530cd8b0e4e36221b6cf490c360db252fc95314ca189a52ec7dd0cde21f463a884c94b73f947f386a51f9a3f4252ccfdd14023f7a52bc29301d10e2e1c5838d1799295651f8a1094a728645034a51976603ac5f780ee949b2f042988a4b8326146a355cbb3008210dc3554a4182ea07624e1c5c1138528f65dc83911e61275e2488fd713ae22fc43b8755146f17943be8605145928ce55f84e9177d28c62258a4706f52216434809b1765002e37588850016272c6fc400b87f2002a517cbc11f5a11b47d746eb9b5a05946d744918dd62f021b9c491008a0dca516d043084128ae5df82f3144f151c2614a15806a14a40b181b294072c5c58a87fa86a70d4c5df4a0195aa2b4c1824431886210ec5e6493383be24ca4ffc9cd105e0c0a4fec0b70d4610024fdc44b1486101a4ccc999177927e6175840d107927de6c581231b1127ce0298057176a27c65238bb880ab0154392c03500611c8e3918725179d27be050868d0be127b65da83050c9e1bda4f5cbb50e3e1a6433b49e98a9214822fcc69d0bf114ae570852b1779279e01c803093cb232418049e18d76164a395c5c90b461682394c72b0e522f3a4efc5290a2d276e26184cb05d6031418148a39e7e3d4c7b088a293b3024435449d79fca3f9c26c8fcb1fa1270e04d89c290632efc0b684d70b250ef672e88311cbd0db67a68f5d1edd040e1b681030779275604b890493a73c0c78c47bb9c1a1eec70749d19fba2b547ef49cd812e10442f849cb9c1a079c70744239ed2108c7b549c98606241401d8990938f3efc7e849c59c6a38f24e1c163048d26fe08e8bb4906b397441a8e5e936f04e418149b385e2130a054c0a90199134e26989b29147228c46e88a91f0222ac24289b6904b207c41249bd937a2efa09ecd8b1b1204dc09e8302937b0bc426345538aa61062412c825179d26ee7b08f72811302243e049b99d820b64761451f8a8e147a4dbc8b31f6a26d47e18fd51fc926d646087550bca1df421e860508c926ce2688bcc9363208c18249af9c7a39424a0c941178126b633f85fc8e0714a41c045c58b8a1c0a4b0c23b046e1bca4aec96112ba2f3a4b2cbbd12a625922abc55b0aad096612b825907ad26ae430897d10b1269e2a585189347285c51286029343152c2a785f4933f14c4020835a93370a840ec49998ed22b5438849978ba6177c58e499383be0e622e1c5af0b8526460da8c0b037520be16a840d07a520a63c78905036918f60c9863c8283148c4178828827f050409f8bcc931f213463a88528e3b1a6438f871c931b0a5c4294987832e0bfa4c2c0b7016a1382313c627177d25f63c28783060125e631b834e92e3055c3e2c17108b9155e5df81750bba1ebc3f187c505ee155c261496b86ba30ac1b04967861e15a2311c7830c4525965de87170e3222b43b4830492b72854510860292af299c5348300914b229441949558d32208c4a1c81b18e6205a0f6ca67128507a60f481ed0ad1254e55d8abd06092546236845f08e62ef459c8b1e92930aac429494783c600fc41c4667976e199c2b049458b6a170e2e18b1e9287229c42449418a2e306428f47a988d21ea2355cbb305261aaa49fcb69177d0a8615082a7179924f648a8905012e17c242ecbbd02c614e416b8409188a12622e3c87b10ba171a49dc2cb0fd524d617887ea9267057c0dc492b8b6a024c1e5492597660a4c04780e8924700e44814921859e1faa48fc2ab1099246e43d885b10a524560ef81e30ad1243e0ca884c853f0a7c429447b88fa11ec17f490b8a72058c483c1b1182a06ca482c1df03c60c0a481c2d70a720d6a47fc5af0b4123de484890d0d5d131e2638bbe8b872cec2e18bbc91eb0a5c33748e7807e078c0db48e58526055c0d948e394ca13ac2938bbc91c300dc0cf803091bf29b4537830090531664414852291bb3dcc30d48db976603c45f880ea91b3149c18a851a91ab3ef47e948d39f7a3f3a23ccfb11f1a11e2467cf6d1ef923167a58f5e917b3d2c7ad48bb9e523cf2441ceff1e291d7677f8f1a8eaf1d743ab48759cc639da439ce631cf921c634b8e4c90d738e472648579c72394a22bc4571c51066e0cd8e04890737ac7024451833637fa1fdcdeb1bfd0f8e1f183fb08a2120c76443e387c63c021fdc85707f621d474748578ec221cc73c47618e7621c4732473b8d2e21ac72746978d2e215c71d469788ae1d847154457888a115c70a44458336111470043798612004c1d883788337109c0cd8dec87330e8c4ac896307321cea314c18b030e) (ReplayFast.packedGroup 6 0x1b3c1858ad51766055c16d86cf032e11740bb8b6d0616218c42f886f10da21a412380a1042619141718bbf1302160c55d8abd09fe17ec37a82e10d662ed227fcbb30daa18d429881b284271b3c0cb845d02ee0c2c4268bb7029e2b3440c8b2905ba160c27f821314112b564278b7d0b0625d410586f101420f3c61483cc959721a456a8acb16511ace4638a0285b7065c22e817716162c1416d8b3115ca2cdc367819708720f4c5568b530d66263c5bd8bbe95cb17cc5be885f05c62edc27fc44b029e1f144088bbf016e2adc27f840285c71b3c1f78bb9140e0c842f9844b032e0aac32282e3177e180c51d8bb5176e2d445724b7d8d9e0fbc5dc8a07064217cc225819710a62edc1558b510cf201643378bb496f721e443f89a296a31b3c2f98a0707de112c5a84b79977e15242614b77977e15242654b7189ce2afc5df4b6d82ae2db217ac5710b0a162c17a815716db2db45de836905ad2db60cb8a6516da2efa5b7c6e30dc20c025b6c64508b92d8e0878bff02211f160ce87c496bf10e450c83ce96bb1b8c55a4b5982ca1c42465cb6b1651231e17b883c906723c441988c7119620f25abc403185e10025a9c1970a620b441818947176d2d461908b12969723c45144b4787a62fc41e64b4185aa0c0a17ac5850b160bd4582853102ae065c22e81771682189c5dc83150fe6152c28d4b43886e026c1e7466b92fa19aa17ac04f172a15e42c585890b0a1f7417a4b3f81f620f255ac189030a2ad217ac19702ae11740bb8b3f13022c545a08bbf0ffe0bd441e8401176a02dc5db814f10fa20425a0c171176d2cfe22e8b29159a2eda59dc0590c0d2c8621c8a0696332edc5728b1397722edc028854f0cb201942f74b0d90c61a34378428f8a620a3a571ca0100060c0a56acacd176d2ad6430897d109d2abe3e98b3d1651297e5578bb68dcb1f745b48b288d67191422e428f808206ca0b4c3150d6504e60a9826b0d3502760b884c2809f0c2c5ca85710b0a162c02785310dca143c09c86df01de15a455a809d02d104e6372850f0b0a162c56a86e50a62013c2f585ed0272143c2f585ed051e143c5ca85eb0bda15c42c28b0d061621a4565800316262edc2a78add009a2a0c2a18bb901ea0fbc3da8439146a0b6452f8ae2962721a43ee884e961b29745da428f807e07cc41c4139976600f421b8bb70a8603d409c828f01cd2b165de82d70dd905a6562845c813b02742b4816901761282584c54301e92c1e59c8b2896030fac51f8aff91e61d3a57ecbb302720a3c0734ae383d2076a52fcbbf176e05dc04e8acd0742297c532862f109225f249fc3ef17711b96298804f172a17ac2f685710b0a162c5718513127d03be36786e5137e03ba57dca6d0f0d2be65db81d717d2076255ac15308ba02e4124493f95fe24fc3e98863155a182c2b48afb10fa2ed249fc93f176600ec0f988670fa62ad45d9803b013a06dc57e8bb5023a2be437280ee95f31f4c57c898e956b2ad437289bf01dd24fe5628569127e117257fcaf502ae2ecc22e8249048e02e414b85690d9e19bc5da87dd15f52bf636e866e95f7182c57cc2ab0e8d2bd60ab8af18526091a574c6cf1446281a572c0590cf12b8621b899e914b056c24d478791da2292077cbb3007a10dc07741f78f0e146a0f9c1f303ee03d255acae110a6218c55a886695c7065c28d4ae18556076256ec2ab0fba263a565cb1b0b061e14427493f82ce2eda0b4c7d3013a2ce45658b290ad205a449f4ad5958a11742b48167176d2b360b8893e956b00ec5d9404f8a62013a557c04d0f230a941eb463f8dba2ed2027c5850b162b345ca8aaf0c7e22140cb804e8c7f0c2c3c880a101362ecc2bd86cf0c7e19044278bb7032a2ad2566caad0ad12b2e22e8a65177e05a42b44ac582a215a2560ca6516ce2ca2027c297009d2ad60f188389567214c15581da937f1b3c36e89bf1765013e0ab804e8f231f9c58d809b17661b3c3c84aaf8b0a162c5578ab30a2614341e083c30b0a162c55a803f06b201940258ac110de22140da4ac18fba2ac255acaad0ad12ace04d8bb290cf218443381b49563182c1558560955f0f041e1836306ee05141818aad832e054422e8167176d2aae04c83ce8e3f044c039810e8dbf1b8c2c143bb8e3e0eec37f830281a7034c36f8bb495533c3c5dc8f2d1e5e1de477d8882954b2da458e471f976a046c055811483f303a403d80ea83e3383470781f103f20c0a37ac71f0de9156659c855915430b5c5de4a9f836602f40da44db976a10b463084da953b23a45118a089537091c05f824a95330b441b14a97823e04845e64a9587520bc449d405d82920c0a02dc05d00b62ee2549cbbd0a4e10222e7cb690b9d25e6081842713ee35ca36cc6d90f0a19444bc436186b230d41b04a35946a0f22548c09b14ce170451acc3b079528be1d585b5079528a652386dd140926d621c844b141d228e5db816d03be075a375c30f060912465148a35179d113e248844f145e3ccc7a08f2d11450e4e3758dfb176e379c4e583931c06385a454c49113691d6e248875a9103113c4544479945e113c23c448d89221232309c44f0c251d5e375888087c726e43ab43738dd626e41b983e31e35114e4dc84528ec31bac1b987611cf911664dc8458912726e444943f98dd60fe2546c6eb0725066e1b986eb0335)) (q (ReplayFast.packedGroup 6 0x291c3074c438a9e188239ecf1f0e7931061d783ee8adb25d42b64c3f971e260458e4087840a0edc058808689432ef40b084d709412716735877b0f3627125c5c7dd17162d945914c3d96e228cc181446d88da2f023e1ce0d0f86383a4b1cf2512c63c9a571ca3315c516b62d68342903b2efc3fd8c971039305e50c88e90d3d190e7f08fe30d4a3eec469451f9782147c60b864298730a5c3784c31887228644cf4c2f971e061c0c286e3160130b6002830495c72dc45714c27812a03ca513cbbf144e151c266c0bb099930965de83690a4e3082611c0a10de1308606084a2815302540544a27944e2efa60fc11b012a039a2fbcbb9095617da60ecb8f0dc909be5df817516f109a6137826917991f563ea87d7060130665dc855500b20dea5ddcbb302362eea3acc7730eb1304e1d78b1c981b17142d78b24980f3a2414b8e8683f707ec6fd8e028d933cec79c83ae87cf1b241f347118e22325c35747338b8a2cdc1e7472d8e5a1ccc1824c058d862ed22b5c5c50ad62c920b9c1fd08ee05ca601cc1d0489300650c843916be04c41e542e785ce1faa5fdc527059a0d6a28fc4730a3d01560cc805497f32ecc21b80410eed2fde2c2800c8e332ef44138c830e312fd65db819307ad2fce0f281e117992fc65d58baf178603321a9cbbf06a615541798c450f7d2fbe7a88fe51ec23f547b98bc904252fae6f384831c2e38644e58df907f52f9e43e86c30ced2166361885897cb026c1234b0992ea2c220f7c099060507ae0f581ef0ad12f8e4c08a4314092f1e72e82851cbd2eb61e88bf507a52d462df8342968b112c5a84b27977a2c2659b8912911f2d1419d488b911e222c72e8e5f1caa30947244a11977a2ce435749b9875e1eaa4cdca1912ea284212ac6f304aa1bc2489cb1f18fe2c9a31bc9130c6618dc5358bb29327153458448af81ea2f342dd83cc91571dac0b28769132606da365cbb7081e102c48a899a8917122c3654453891622aa20ac41508a50fe61fc8e1a83f707ec70e46cb8d9622ba22dc6cb1f89116622c89b908b63c325a7c4591e112c4e22c8f06890b3e0c24249db93b62efa33ccb130cf118460d48bc685db0c7417f87a905d90ade15b88c90c2231cc4094aaf92ea2aba171c2e317812d0e2e28b4280ab034402a4a83833a2a0a31ec63d178125c60c7897091c32cdc5328b1e91b323645e044ef863223821bcc4ef17790036006837895f717145a7472580a61c9254ac31708ea2a52375c9590e16258c3754a7193122bea272cfdd1fbe137c27247c588ee1f12262ca71176d051e5df80fb028e131245cc7cf0ebe1e0c3ac41ed92e607b21fac2d907e91f2e16c8bad1171120e3ab8482896b1f2c25a4bdf96ce2c9a5eecb3d16452f6e5b58b2297b311d423b82fe97af1f4c58f4bd58fd60bfa557cb8f155d2f4e2398bbe97a313cc3f54bcb978213cc28bc5270a2d2f267c08484978f2f1c5de453b80ae00c229ac53b068513465de853509a2128a5e3c9530ed2209a373c7630eb11b463e688ca88df11bc23882fe896b1a0c3734117943a12d2069c0d30da22eca08acbb5022a2fa408b4881910222aa392c0d103221c925e2c6a5177d111622284570cae272c6fc405b80b62eda5e1c07100ea092a5ddcbb3012a0ee2544cf6f0c272a247bf8612959f21a44284727959e3f7a33ece0d0cfa383a093c1270e4e2ed25d7c07f010a092a5d5c07b0102092a5d4c87d10b12e4e5c9870e974f15245df4ba58872287416b83c897471f6c3ec83008153008400f80190d5a02a252dc021003e362c6c4813d024e2ecc5308bb4945b2ef47dc8fbf1fae22fc46085e5145a18143be8a5b0ea92e8643e8bb4973f0a5c428c85118fa213a5cec4d90c322efa5cdc3411e49233e7928c391e4d11e64678478973329345db4b9790a60aac43e8bb7176a01640884b9380b22eda5c6c87910be214a270cbb5148e13825c4c1bb17ce06e239cc84d18ca2152091c1230e722eca33fc6c90cfe1f2c37340ed81da2eca0a2c14506052e0e123807d049928f6724879b1ca2399a264cbbf0a9213246188b7692f32ecc6af89788e7b1cf451e47498e922eda5c0c3eb18ce16325bfc03b16fb078c0de40a989e202a2356c26b0d592dee5d980410526039a5b6c5b50b41132e2618125099525fe4bf898306011b9e4c186a10bf9191632286e696a700dc1ad4397823e04841cb84f08ef739b43bd8e491ca12d465dc831507d11ac61d585d70d612c165df8a6512a61fca490cbb906d630bc32c42ed85da0ea44904a5392ea294a57fc47512692b961de8835060913962728bcc95ab25d450e8a06959b2bfc5024acb86be30a41ae45058a0a13f42b0405f80be018c07346538872287432947a181621f022c2c0cf01a20bfa027c04f177a056c2c2804f177a149c1d0404f82ae013a31ac78f0f420c0a17ac4391415084e3658fc2809f16242b8804f04260bd45ca858b0b0a2edc31a87c5177e325c3728975086e026c1e74aad816a2d5a437c197051d1c562a783d68deb219456d87148dab026c5af46b385a20c0a31acb371685084e17a804f172a15c42c285790b1616243ee821289ff10e437842db98520f3a109c213177a056c10982da85c7153c46c42db977a0da416b421397661b3c0cb8b6d0616055c22e82db042610e450e83d3155a2b2c5a942139766) (ReplayFast.packedGroup 6 0x16b45da42b9977e230c15c881296c72efc55d88c31025070e05a82a516c506ae0e681ab0386165a3bac87d0ee9340e0f08d029a77116c7ea4d2b808a1bc21f9c05b07e51df67928f2712c61df2119c2330de12aa66f38bb71bf6272c69548cf99d2233c5544d399e3234ba662cd1904e2399a15ec04119890ae615e82b89a6f39fc6334d359fba30f47ef4d338f8e218c429414580ca0512683ce1719c90ede1db8d069a632f247b782130c2628b2697cf2d19d134b650c8b6f07dd34ae1fd86569a53080c10282fe9a4f01d40428b569a4b112c34f4d2385d220f2189c3890625341e05883fc904304a408845f98fb617e23c0cd071fbd0ca63b88abd0ed220843c043279e4a0e64193832903be06da690c2491812092a68fc6571c7d3476482883885f30bdc17c486b8cae21aa383c5690e0d0d561ab83550369346e3d28604910f3c1478c444f9e5a33a47a64423807220e220ecbb905d20e241c143dd9bce2a340fd8ce7084e2fac6728e4318b239fc6338b131e3a221c4458c651126226430a8f5907ba113c211841d1e3207c478186971901346671f8cd09a2f00e40d94cd19c9228f47288cd09a2b3d745444707880e100c17487069a272cdc5944d119cf61052045c08b0f8131262038c4900b9343e45982131faa3f94686c755146d342e05387c09a130aac4c64d0789ee13e41814d059fba28047ef4aff876a2bfa681c291036934060558114936f014c06884ee826704cc4db4cff8cba191a398c73105fd33f605882fe8b5b02d45b14299853210fc2d648a5977a16c44524cdb99b62ef267dc883117533e65b18bb497af2cf45eb415b82b611724aecf2512ba3c9a67ac68119e9127e24f8bbc99ef153c5db49ed98e627b2506ca47141933d64f689ea846708cc2854cf3943a1bc2678c347107133be130830499db108c181841d9ed210747b549ed8356070c65749eb93d627b2675c1ab13d91fa618689048d0306a40e08cae8bf31a042fc42b985721fa20b9c15702e532c614b886919ad0a1672e82851cbd32be5df89531026189c4618771060932560ab845c980f1dc431346cd8d9a18cc37847e99772130462d87e88efb2564182473189da1cc2321cbbf1f963f4432145a98efa18122d1c5a30b522f32364c297109d11166578c9508890f763648cb107b928b66588a2c93af32c44eb444f8d9232c422748bb8d9222ea1b9ccaf192a301c1b94761992a32bc3b0489b8d92226a30ac6c90c29066e64a819a90e3325465788708e773254657873a88a332542284a8b992a32bc5454457992a32bc22b4103992a040a32bccaf0cad1a5e6578c950d2d22266578888801732bc0058e311c8d179665885e48c0b32c43024ce98d923cfa673ccaf1c5d33966578e2c99c71b247a04ce1851a07840dc464b8c9619da66fc7730ff526c641089b099bb056422e4cdb82c616c424d4a37996221dc51b4cd984e2392266bc15d17123356061824c940330f41868a0099a7171404d8a3499a339a471a886a999f0eac609426f8bba09ba666c2811799332e2e585d917e521ce4398414998f01046634cc996722f5a663c159198b14e40d94cc3964632646094cc18292031c1814cbf805e01843154cbd8106018c0a24cb5996e32d265dc0c5018206ea65cc53906b132de4ba8bdc996b25d43828b230b8a32641238163177932ce78788cf1e2132c66588bbf20562dd48164cb1a056177c8164887995e38bc4434c599cae1dea59dcb3b177107ae155885283d307a40f580f48b8716bc2e285c319362c8a144c50b18b213d2142c289050a0c0a657ce230fbe3892607cbc10a62250224fc4a3181e127a656c12d0221093e356824e9497153c5254cab807e0e3c5654169807e05a2654c2131fa9327e47888f306012b260e181ab12a62b245de8527193d2d4e21b8b52994f2ef416b8368930f06644c3487590ea0f8a652cbbd05ae16bc251436385ae0d8a651c8bd08f132862028bfd080d327e2d782d708ce128a548c437152132760af81b68a3314cc28c4c979772112402c8bb90a9e0c541bd497982b6053a213cc95084e25e264acd4701a635223e8cb131e391f3e3e787d106013246255827f0715109e213810314c235d2647c5310a3111ee5dc82e9088e0e121cdcbbf08f60bcc04e431182ca058c357412b82560e6c1884c8d809600b41af4a9185ae2a422cac0b70b2932265d9811d18ad2d065a0856919120c0a645c41101562102644c6bb0625321e17b84c08e173c943858f26990b02d46384c81882a399c73d46eb9e4a1bac7934c7d81a610e41f74c7987520bfa63bc3ab18d531c61fe8c3b07fd31be040830298db0db43094c6b8ad227e42018bef81560c0a454c159093510a61e5807f07a51056603841487bb301c4458e5707ba39ac4498e7f113210a430a8b13113a3c744408f3111663d045f788a887c7301c1f14c67980e10a2448cc071121319660383dc98c70c0c2b482d107a131862ee80ad0801317e2938bc098bb0b943f540a5814a027c0dc49d587a60f3c16889d48b572efc179876f0176130a1a1c5ab0685315e5d9803b11b527ee22589fb1892051262acbc108e6146a465c9811195314e5e0845f18a314a428d4c4f84c6097c1eb44cf82ea133a037c06d00de0ff2625c0b906053126203807907f9311e2e985df1649311664a8a0c8c1f)))) (q (q (ReplayFast.packedGroup 6 0x135e4be8c68893b058426b849c871f289c1c78d8d1a8611b422f87b1177d0fa622483e897df2cdc5f74d43871e153c6284c219ab62fc2578c16315e12fbe46f8b1e944f0e3c233819305c524c6610849a8eb314fc3ac46598cb203ec1bd485990d235522fcc2f712620dea143c2ab050d0e3e5de8d8d1b220e3c2fc8bb500b22874367897507de35f41f48d8514ca2efa2fcc38f1b1a2ef46c8897510fa1f742fc8d430f0a21621c7cbbd1b2236541c7846d1b090e3e5da84490a9e01646c68bb31aa62efc179838707120e3c3ee8b371b0a25d45368a6f16462dbc2ef8add144e2fbc67c4d958dba363452e4d878712361a671c97519c5364e30a889c9b23153c6c88c4d149936462a785aa853317ac14c438b87120e3c1c54d8f8fb2161220cc2a9083107760c9890503b9015602a82fe9b1b0c545ca854f0b550e2e141838a9b0f0ba41c2415b9a52056a6c2cb8f1611360e3e98b8f0ad936063e98d7f967a35625f8c6ad17e20c0a5edc3070ba925e60fe897890b321a442c4b778fba2f6a0a1cbbf02ea2dda09dc1431afd04d609a813b060535fe07c87be9afb112c2f94bdd8fa62f726bdc19318a5134e0608244821f134c0874d79809e0c726bbc2a50add12d637084b498a3064c6284d7194861b743d54d61833e35826b7c0bb018a2be2143c17707ad0a0e1438283060535b60b5826692e3080c4b84d6b9396341a2d6cbb500b20a942d64d699fda1d526b3c16d16ed1c9e3938fdc86d703e4097836a97e302545f84c8f82621ab23e7c5d11799003e523844b0a9e2efc00783e88b57064c64744ed90c21f3c427400f977e015c0288a470ba60bcc00785ab0d6a13b44fd43818a620e0214cc52d053135960ce820302e2056a465c7dd11be232a6adc26b1ab516b65da84490b59358e028838f124135860ce82fe9ab7058434d4c698fa621846344d599646326c58f4c69909e31a442a4d5790c63556367884e9aa729943d84d519cce2a0a6a7c15d060531ce08184271aea168c6af45ff902631cc2ff4cbd997a210267fccff07e51da60d4876917ed353643c88189a1f2ed443e89ea93ab2e3c65b454b8a962f0239ecf3111350e8e7dc889d11022ef4781873d1e3227545a28d2f1ec23c9479389631ee60e8c5e48d051a1d352643a879b024121c609088711a91352e3bc8efa9a931e6c43a4d4783be2e22230c293051d0a46230829101d527567dc8b451ec2228444089d49a8b2ee478883911a71350e46f8b089a8302ac6384ae58a52058c2e084a490372b94001828488ab1a6440d442188aa1082686c53f183908261048207179533de0ab814e877b0ef439f4cf1969e3c72673c03b10711aa610486a886870a741a14ce58d721cc2671cb37030105ce0cb81728bcf16d41d585e6999b1d8c38c4cc58602255c3b186ae941b1b145064c91953e0c0a632c0d30dba2eec5da4bf78f8e26c43f849ed966e3072232cbb5177e2da40d5887d0d0227aa21ec43d08c906ae5df89ed03552f5601c86b891972e3c59b88ca947b28f46884b3f82060fea3b6cf311689092e2da809b049516de39282fe83db104c20141c9875603d420141c78b6e20f20c0ca651839044e5e0850709fa336c5fb8bbf178217ac283854b09fa143c2868181172a31945d98c31176e153c5dc81ed07de034c36e8b6f176a0c2c3b9872518ce13b43b688e91a4a01041498bb50e4a06d454f81c70392044c67c84f101620bfc1728bd48edb267c3b6804108660a4c5da81b5153e2fcc0e381c90b9203f42788cbd167d319e5df8b7311a22072632c7b519ee2ee242bce351c7a215c662446188c22ef2120c29304820a3a5fbcbc10a922eda5f3cf631ee52f563928bd487c702d408a41219c6a1cec43a8cd907c5047e08d811f023a04821c5cc9104fa0e2a516ce5d1cbe0a2c66649d59e9a33c21cdc45b145a3f5426c8fe5117e3432009c43713a9003e009800f07352246009801517ed116644884589763319422c48939122224a2f2cc65112511562f28454887b179421e489b99c6226a5bacce31ea52d166718f5087f30fe467341fb83f6339a541ce8118cd29a670c8ce48bbf177c5ba8bbe93f7290c4fd42b985722ee2366c6cd176509be1378bbe8c232f9c5da41c183821842475ca4716890ade15b8bbe85130a245d941eb81a607aa043c0cf010d164e2c98bbe8db323ac36c47d995062eda311c7d914d21dcc311465580b62ec432a43f785ee0fda660c085198134c601d811d03c6013403b4a8b811e1aa2396cd8b1b121cb409e408b8146022a0c8c191031e0bfa1f1ca8b07c533c67b98f5d1a612c3604c80cc8f0321b442f86028ec31e047ee4345868a33c220ac761082920565868bb28f931dcc3e488149a7f195c42b4d3d8c26084c7df8fd51fa23f947f086058eaa1812644cc890ad10aee14882a305752f860dc8be1036d0e4e1c98ce497d72fac6724ce99e5e33a23d2c9990a45168e361887d1a65134e155885488c3134c3d2412182422ef423085a30ae531863cd8e669817104463049c98d2227224feccbd09e20bac41e45b785d60c0a203c83d080e27f422585b68f4b168c509412d9b1604b46c446058bd212342f287a508aa18142104a13977a128c605849c941f284c51c8a0e8e6f02443d046199fba3f7c30c84f909ee1cda396c0050e59070e0e18bb48b5b) (q (ReplayFast.packedGroup 6 0x28469545b7887224aa1f6cb950ae2162400883e117661b3c1f784390852013c49582fe87c32edc00885890ae2162c5ca8b4715c21044474804f07b22ed436e8a47141210e404d83ca87b31614392873705fd02fe5db87d3002216242b88c4d172a26041ec8c4d017d0f665df8bd1177a14a424d815907b228fc4c086cf0c120fb407243d997662b8421b8d7107962ed404885b681cb10a437640e3809e0bfa008c2cb00222efc18b8afe817f2edc2a48a4c802b0aac43e874d1769004618b8b95189a15c42c480e301ca0b2c2f685eb00222d1c20787eb07c20f645db8193002a034c36e8115176a2a5c29285430a3500565ca8c4d0ae2162407180e5059617b42f58dab00222d1c5db81e903262b844748015162a2c5c3f582f118ba0bdc3e9884d172a31342b8858901c6039416585ed0bd636ac0088b47176e064c0008c5d002a262c57087eb082223a420782f105ee25f45cc854b09fa2084501803b04f60c0c18080bf041a2ed452389a0909b213c426886110ca216c15589610326103c20885eb0bda313427e882100760c0c05f8ba092c307640bb87fb0ffe0b846288bbd0c06256c4b04b9382ca1dac0dc496194722822410c4fd1a06264a162cbb7032631440ec8bbd02ee1fec3ff82c1058900466d58011002a262c3f58c5d0fa600045d986cf0cd625843e98bb30d9e218c42982ab176e064c17882f707b20f84207840b03d220845d98bb710c61f4c6ab80010e6120862b488130a622e64646854b1042076a4b0c3cd07a6028421c8099187120860bb8a0290272edc0c9860f176a1d1c026882113251cc61878bb30d9e064c4c58b15162e2e64612854b0a86280c5b18813179a05dc13d80071566327c180814b00b6082c4d184c104aa25841824015802a10a439880150796026a398cbb30d9e0fbc51185310dda2ce40c040158fd60bc462e8001087231f41f786cf0dba2dbc5d98bb5176e2d1c1ec83e11726045459c862909e22ef427c8a128023005c00880150e6136ae00b8011002a1cc45dc4da98a9e31425e8cb3915811b2e0b586ca95832604560452b8a56146a2afc7d310c62ac2162cab911d22ce43e9814b0576256c50486f50d1d0aee42d887910a5052e43f855e817f064c482851b17c2150c4c980bf152e0aea072c2cb002e004400a8c4d1b52038c0a5809b17661b3c2c48579189a2e540728bd107de26042068c5d05ca20f41908da681cb15c4321814b01362ecc3678099014200042c48c4d172a36ac17b80e51b5a10e4511853106b60b140228bb703261f746d7898b0bfa33045c6880705e22efc5328bbf100221fc4d186269b5f064c5d985310d9e19ac3608297131a13d41598b991866152c5df887f14ca2da44d188129b5b2ecc367800107de262c58d866b187136ae2c48c4d062e1faa6d4c7311771221604c809b17661b3c0508bb7032624142a78059115e22145584da78b3a2ed25e8c017002a10e45d6810b17a133064c7898d0d8130e65d986cf176e22be48281930a62251c41c8303008a30e4369414b81c616242b8858b189a2e5469088af0b1615c469080e30b1217ac2f68c4d172a052a457c2cb079636641e688af0872005c00080150a6213cc21b87eb1766042c36783ef13162c6c3358bb7032624144a388390606011461c8a9a915f005c00880150e622ee22b3c8e90dba183c5238a291766282458b8b0b16be0a4c2088a9b048e0c0c188803b03e614ac56f81b503262eda1a3cbb70326153c66a42518d9e034c5d98293153603c4181414b802e000400a853109e60b2c16d8da50fd60f2c085814b087210dc5d986cf0ace0e2c1a38bb907de094458d866b176e064c68e45678d9e0b2c00b801509e61fac08585310002369c1288b1b0cd62edc0c98947120a0c0c660827d115e150c2b34da78d9e005c008801507de1cc45dc4a578d9e034c52b8bb298df2ecc1498a9b1a422dec02f8c6e8d7b152c5cc40e38d7a0b340718c4d177a2edc6198ce3177d30ce2a48a4c972729d460e46bd8b1215c46268017002a13cc321893519c62efa34dc2930d5a2fc40ae869a8c872ef40b186bc8c0b3f2c7e08fd10c863f9c302499b91d2266a26dcb9310a504fe619837c810704fc54b84da80e301fc038840280e7020c039840285b70b6c1e64da5810a0b6c6cc4da38eae2edc6fd8e031ad5368671e8e571389367e00f8019015615a42014d9d80e201e41e64d9b97661a3450e850a9b33021403e83cc99bb1044055811b01990f5616b83d498c305c466e4c4993b62be234bcbb5015621040418110898f31242634415884e1d5c7018d071c7e1a5c630841484df2efc178847504dd365e7f28a378eaa28da391cb8f12ea2c7a308cbb50e46184231ec63d177d34065da811b1a01365602982fe9b230b544824d8d976a35d44fb84509a5b2e3c696482b905605026c2cbc108be152428e4a3790ee28dc2d48b95087930de5dc837d186e0e0a1cac3950acd2de62398b788f83024c3e04aa58fba2a926bec09f017a2be26aac7dd163930fe5b38c3e9aa70ebc2068b469a8715a45a34cd98806112c2fa4a158526285266ac1e300a2199a64ec569122a3272622cc45153921ce5d9809b05262fe232bc15d19aa06f21cdcfcd07362efa20ac4270eae380c68383fb0cae215c71a873b082a33644394a278fbe263a1c7c315071d) (ReplayFast.packedGroup 6 0x3c9479389630efa2e6c4ac88ab13621c6a162cf31168a3d847b98bc904263f547f287550bd2108468d848d1fc23f447df861306da34bc78c8f031a223344356880519ee099c31382ff039e268c1628a0881ff0b5c5de8b3914ca3072076cbb3055e02fc17f8403009e112c07f8107012e03b450443238642146a076c43901d908de0088371176e014c0718bbf00de00ac3e985890ae215e42c585eb0bda31345ca83ed1aae08dc2a58b690646160c185827b05fe280c17b88c718e20f0c08387a08647047c16b8bbc846f218c3e98d570d9e2efc29f8bb7009a014c02d81931e1e2ee416c84c712ea262458a85830cd60c2c13d82751bce0bfc31382af1aba109c55482c50c1214c416b8b9915922ef4508832106460cc455b8a090ab6289450b8ae715d61d444b4823b046e13d405082db03d212d42b444c785ae2ef459c8180896b35f40db42c59bf62edc4e583f9151a380c6838e431c7e395c3bd800b111639cc69b8459055e35747f689751e922c545f4804d0326186c7e58bbf1eb23dec2258a4707fa367c20186ff1aea0bdc48283030786280c0ec836101761e8448e8e491a323f7407b8f271a22362444c8b4f10e2185478e8f05113a3cc478c8b451a5e3d841b688dd0c262f2422d848b1faa22d43028479117a22ec4418efb06660b121f6c01106e2038c2c485790b162ecc15780bf05fe100c02780ff020e025c21b80ec86e301bc5dc802b189a2e545db8371176a0fb436788728963025c07643ed947e26043e98a05064230cc5df8bd1177a0b5a1b8c7d30dba2f8c1908c33177e2f445de82d686df13c4008804f0606161462b406f976e31341db400d8a9e064c2c485790b1617ac2f683ed182212c45ab841103d2013c0eb831d06de0dc4037800c896302cc0568d7887db0d1c2a7819306c21c1c2b4837116ae1eb4059831c87d7064c298804110ce0f8648a801280ab0c7402a436183be0d821dbc54f062a2932015c02b17720c540158bb9176e153c6268a4c86c305ac0ec40a3976e1b2c2b4408981460222148cbbd0a52098e4548bbc823f2ce446f8b2881c702ac05880e280ff2ecc08d897501a61b845b780ed11be229c03f883282032ef40ac8368817f162c157841101c500ae5ca80bf12ea1ed45d9802b176e30c41f786e10dc62cf46268d0d18662efa015cb95017e25d41908a29176a1ed45d980110b1215e4131802b01a616145ff80d507d6013c225807116f500ae5ca80bf12ea0c845148bb50a061ed45d985890ae2162c626802b19c62ef424d815909e6023c3d0402b84c62e5405f8975064228a45da850d0a061ed45d98bb7032616242b885790bd617b46268bbf0056112c22180d5182e1a24371804106c2047c4658291020203fc0e889fc85232ecc0208a5080572efc1318b95017e25d41908a29176a143428187b517662cf45db8193002216242b88579189a3404027802b185e0fac36884b511be0f842b9402b977e2ecc5db87d3076e2be40b6802b00761d1c15583e110ce214a08fcbb309a2047c14843e1976600ec4df8a50876f2efc0ef81e3076e2412131cb95017e25d41908a290a1a140c3da8bb3167a2edc0c980110b1215c42bc8c4d087231f44da858d07de340437186e1009e098c0ef81e3120a34341f04263976e34045da8b3d12ea2be41318bb5176e26fc01d804d064a01da131c02b1afa05b424d8181177d00ae57c8177176e0c0c37f80b70162098c17f802b0ac20aac2c383e1977e0ede17584c6855f02c444840bf976e064c00885890ae215e45ca80bf0642140c28682af076e0f843e988630d9e214c155832117022edc21c83ef0b3a19c45048989176a112c33587471b3e0c0c4828d7d066e06da1f0c429009e24142af802b12560bfa1dbc5710b122ecc04d843707950abe1db80050fa61b3c6ab8863170210345a383d3055e10e44fc8da6876f2ecc2068b46817f2edc3e985890ae22e5405f8005076e313461943b7876e16242b8840d168d0ede5d986cf1aae218c20682ae817f2edc0c987d30b1215c42bc85eb0bda2e5405f83e11766218c30582ab0b462ed41db805307da15243a688a30c560f5c3a3883d120a31ac2588d99088616045f943ed876e2e541f08bb30d9e2efc5b485b7162e29941f783ed177916de5ca8c4d0ae20f845d985a3176a0edc3e985b7177e2edc02987d310c6182c15586cf0326077c55985050ac605dc05d809f0ff6284c4648b390302262c3358039036d16de5db85890ae22e5402986cf032614c401c89e70b6e1b3c4c4898b0cd6251c39245b787de31f4511835a855f0f341e980a108721bc4119850b07de082c58b8b151616160c13d82750c4e1fc41578cee87db10e45118922876f2e5462685ed0bd615e42b8858900222edc05f83e11766168c5da87d310c6182c1558d570d9e064c1f68b1713122c542db86090896367c027890505fe02c41db840305ee103c205874d10262efc18182c50a9e1cc22dbc3e117662e541f689890fa61b3c4c5866b0ae216245db81930a621cdc05f8bb707c22ecc5ca83ed13121f4c367898b0cd6355c6268b990a9e150c6198bbf0a6217b42f5858b0af215c42c480110b462ed44318193003e077c02782ff0b6e1bb42178093079a1e8420780f50e620bdc1db810715660a340524737928e1c962b4830301320f32376c3cb06b6))) (q (q (ReplayFast.packedGroup 6 0x2edc201819319c224544c98af8804f2ecc149809b0056021c57a8a9b0622261c17f85850a662b7c01a802719120f0c6a940bf93f219ac0c989050372342403f4089977e1a944c089750c363d647a480151c6a040c3ab81fb1c82262c5ca86cf163626243358beb1b4222244458e731a6e116444c8615113a3dec4408fcb1166379c0088abb157a1cfc5db8dfb1552272c42b8fed1a222d3c78e8f31168a3d847b98bc904263f547f287550bd2108468d848d1fc23f447df861306da34bc78c8f05024235744db80be801b001c5da85790b1226040078bb90c12112c6cf804f148a262c5ca86cf163626243358a2316162c5458b8015002215c42c58c4d0a52058c015800d052e263436482ab176e064c03f8bbf0112182451c8a4508961b3c4c08b0b16362c5458b85890af22e5456b8adb14f6189c13d8583171a1fd41838bcf01c607b419d4089950e022455f85fb15ca1bcc16a86411a3902265118a8f0c4e09d415685830c66022431b400d82c614a4006408984aa148a03fcbb7032615244fc8747011d003e62683b7176d00361238093130e0bfc01c81b2800f2c2c58b80150b1215c42c585eb0bda31345ca8bb700de00345dc800f172a2edc2a7801500de064c62680070a56058c03f400f8622003c03f8da8801f2e5436e8b0b162e00542b8858b06221c5c0158bb30c1e288c50488f5147629242258bb90b1615c400a802b17662c6c5db8193002231341238b830126013c18e82ff001e015c3c086650cf1003636e8a470c1e28245d9809b1802159a003c533172a2edc56f80150b1615e42c4898100de1b4c56d8ad703261b745858b170ae231342a7852b00fe05940ab8719063a024c6908d2701da2e5458d8bb70a9e1b744c08b150b1215e42f585ed189a112c5248a3b0112001c43d885310be0ad45d9800d102e02dc34c8b5703921edc57183950ad103b65048a2318022ecc48280db99ce0c0a044cbcf0c062b443b7407f8ae2162c1238b83012635e2037c6dd11e900ae1498be4802b14c4015858b002a1b745db86cf1766034c0378bb9002216242b88579189a2e5406d8d0101da1b745da86cf1766034c04481930dc21b8c4ba89b705fe0c2c6308c9f177a26d403f40ed8822025c21b83ce81b7005436786dd176a2ecc008804f01b6005436e8bb5176e1b3c4db8bb281b7021c17f408f976e2414181816d15f102360ba82a504cd009e5d98a9f061d00560468bb500560dc40378bb90fa616242b88579172a2edc0c98549002a2edc0c9808d176a00ac1b8806f177200442c485710af2162c5ca88631766009c4318bb3052e2edc2a4811b01b625d41f7843900821b6c073858500e205c4083810917e9009e02782af13f20f6417f8905004e219a00ac85305561d243a380ed087200545db802b0b162ed40088589136e023c5db81570f89023e2c282ff011e1e8200acbb3046e27e400a830301320f3a076cc6b18aa112c1908a08811b00ac0378bb90b1215c46268b95176e064c2a4808d12ea2edc33780db90c60fac5d9408d948e1542015c06f177200ac2c48571172a02345da80db011a2ed45ca85a281b72ecc5db8bbf05b20b5c0768bbd14ca036c36e819302ca0a3c14b866e81db2efc5de8a651672291c36e87d31236284441382c9157203b41f5866e81db25d45578b610835036e5de8c690f3e02963b58a10811b2edc0c98bbf06e201bc5dc802b0fa600442c485710af217ac2f68c4d172a03b407f8187030a0c1c3718ab511e6038c05f8bb31aae218c3058531046e0834155808d00220dc407f83070dc601bc5dc88f3017e2ecc5ca82370b1215c4027841101320b6a046c2ff011a0efc20881e90abe2acc2b1850d0a8605dc07a800707da1c3c09480db01490fb65dc8bbf0c122b345048ac5162e2c543f9814b134502360c9883d118e100c07c844b1342157c04682da814b02942b4408d811a241205fc0e30b1215c42bc858b172a0abc05f82ff0806013c22580971412035421c83ce81ff2edc5df802b0022162c07f8bb3055e0b5c4db8bbd05fe2ce4532830b0b063072187c4f111b5047e29f83010b06212207fcb9500de2ee411b8bbf0af200ac1b88bb70fa6218c07f853f1aae1b3c076819305b216242b885eb0bda14c416b82d1177a2ce4187841103d2157c2a180f5000e047c5db87d30d9e26243358322823f21241f7811f0602289450b8b6104ea180c413430f8c160aac5df88c705b634342c1827b01320c3c50143c381f220f2191c9471a9e3382187c9050ac50b164a38302846f25d43da40ff93160b5c5de8b3914ca3072076cbb703260dc400885890af2162c6268b9500a603b4184898b0dc20bfc0278d9f02ae112c22e8531140a073c19140ed80220dc45db805301c601bc5dc85890af2162c5ca82370dc623cc076806f177208dc47986e300220dc45db805301c6013402d8bbf1e1e00ac3e985890af2162c6268b951aae218c10580ff058a1824511844b07fa367c20186ff05ee0c0c05f830f04aa148c26083330d790b165df82d7177a1a945858b1705b207047dc8dfb176e272c1fc800b0fa61b8c55a8de7151a380c6838e43111639cc77d85e505a22c547f688f315aa3d2429888630c162fa402680530326186c7e58f591ef631cc0a582bb155238fc72b877b1a6e2c4c78e88950c2a227444088b3058a) (ReplayFast.packedGroup 6 0x17ac2f68c4d172a00d40088d21008e25d411b8bb907160d7c28d8113035a06bc12340478b1615c400a80111a4200d4015800f0d9e00342c485eb0bda31345ca82db07963664217817d0872011c36785311312262c58d866b081a2edc28d83230c49011e1f78a0b1772112c1c58b3b176d004601a800f0d9e00340038531002216242bc8b950126026402782ff00722b2c1ad84390782011c1c480fb177220f44c083ee806b00ac007800d00222e5401a82d10126026402782ff0a6200e404c809b01421b3c0238a25176e01543ee86cf176e014c482883910d221644c78add15661e7443f862b02ee13d45df85fb14ca2da4313405580a624145dc85ef15ba20e201ac2d90056003c0068531002a16242b8858b0bd617b45ca8d21006a04bc1a0838b177208dc16d8da505ae05f40a68055003609f45db8625007501563ee86cf171a05340be838b17720c0c0a2804b073e20e45e687b910b2263c06587990f0a1e7c43f862b0b062efc1f78a6513461e8a01ac0350056313402a803f0b1615c400a8d210056003c00685890bd617b45ca823705b63694168830304fa2edc01d854301e901565dc85310a36153c5db40478fba026404d80a10d9e22145dc83ef1312262c33588af176d00ee5db8303120a02e457c4035800e14c4565402b83262eda007cbb3001e00542b8858b009e025457a400f97660034008800f176600344db8bb6801f021c17f400d800e14c400a85710b162ed4006850d001e007401f802b001e0064003803f00362ed4006850d0a1e1b742988b95006a10e431a8a5d107100d601f86dd0a6232ac5658bb900ca1cbc1f788390f72160a015cbb3159610dc04d8c6e801f2e542f685eb0b1615c400a80070a622ed4006850f0a1a003c01580350a962ed436e8a4707de2c5c5db854908c900d65dc854f176d00ce04982da806302646d28d2080571b745d9804100561e3c21b402b97660104149865706062eac04a8d2116f62974141827f086620e40bc8bcc801f2ed4006850d0a1e001c29880150ae2162c21c800f0f1e0d740188bb5001a14c4007802b1772143c36e80150b1215c42c58b95046e009c47a865680632ecc6378293012a195c181400f80562ee45da800d0a1e1b742c48571172a01045d98237004e2974007402b976a00342a78bb6801f1b7400a85710b162e5447a8cd6801b001c00a85890ae215e42c58b95001e3134006400f8fba1b74298802b0dba2f8c2988315176e064c0078a5d11ea251c66b830317862ebc5ab402b9772291c06a8a09176e064c0158a5d128d00be2988019003605a2015c6dd004e21f46604027887215a416d83d301321aca007c38905d2003c52386b4801f282421c8a98801b0c845268bb6800f001c4748bb9064231342988a4b176d001e00a8b95000e2ba45d98293002216242b885790b16026c54d800d01a61b745da80f1001e00545ca8ae91766026c14980d30dba2ed42c5857115363222007cb5f1a4a003c04d8b5f0dba2ed437080d30dc62bd42cf8bb900aa022c12888cb168e03e40978c3700b22eda007cc6b107a367c5df825119c603e45a3400d8b1615c400a8b95000e2ba45d9802b02ca0a4c04d8a9b1386092c2c485eb0bda294c3d58a071642112c36a8c01079602140be836f06060b645da805f007628a40738afd177200bc0aa80610d6e2f3461b8541072a0bcc1bf8bbf0a26299455f883915be1e8a003c0150b1215c42c585ed172a25d44c4898b1636001c16c800d176a1b740378bb70326003c0068bb7189a2ed430783b71771003e5d9809b0496354c5a38a9b145e3664207840b122a0c0c21c803b1412291c5dc854f0eea01444be85611072032c35b400d800e0b644c080110b1215e46268b95001a1b3c5118a090896003c20689f90dfe20f407182e9024a03ec1838bb91e1e2b947928583148e18a47dc8d750111003e2bc89750b12260400382d9001a288c5ca86cf1412112c6cf804f13162c6c4c4866b002a00442b8858b0bd6003c14b8293181226341558bb7032624140188bb7120a064c1468229079a264c3a380268063348405080930de20bfc32080530a0a06da007c5790b12260400382d9001a288c5ca86cf1412112c6cf898b163626243358015002215c42c580350126261c00785790b1226046cf804f0022024c17f898713162e543678b1b131219ac2f585ed0066011c01881e3176d00c641c85250a0600c45db8505054604140e4400f860605741268bb70172030c00786d2806b25d44c0800705b200344c58b950d9e2c6c4c485790b12288c504844b1b3e00542b8858b0bd617b454d8a2f079a0c0c0f9803503262eda01acb950d9e19ac1aa402798962be2007c4fd15f100364ba80150b1215c42c58bb30526026c1258d53153636641b74007930225d45858b17002a00442c485710af2162c0038bb5004e003c5dc8007176a260458d8b150b1215e42f585ed172a1b3c304844b1b3e003401a89f9017e2edc03f81930a92241415582a3054a2e3457c885302ee21b44088819016e0b740e4832d0d1d02fe4c08d9f0d9e2c2c58d898b13122c5c38b87190a66059405f8bb6806b00347dc800f17721824225898b172a1b3c58d89890cd61de478780071aea2ed44c08b0b162a2c5c00885890af217ac04487170e32189c299816502ee09942c1830701c6)) (q (ReplayFast.packedGroup 6 0xc121f0c3e103691aae4d98bbe8d470c842d546999312262c4be81ec8aef0aac5db804d197e1f6467e870e8747001c2bc425d8b8a2ce45508a3484b70b6416b8bbd12a629944134259987e2efa12bc951177d08762368217893a2efa0fec31503fa2ee210acc73155107f61908a28804b2e3c36e8a5d004a2ef45db81ff0dba2e3c0c9835f11ea1a520f7c53103be20e20ddcfd5116a365a012c6991bf60fe40058bb703fa07fc2798201202e1b745c78e730fbe3bec3518f5903de1bbc6b0825b1b46390c44585e505ca34dc5898025171e1b745db81ef0dde07fc6b08699040229743ef8b8f0d522edc36e8531007220e448a87df154a2da447a83af0212241c10d82da804b2efc7e68549042e2edc5df81750a921bbc0ff8d610dba2e3c1d7897504ae15bc12880250cde297414b81bb0a62085210bcb1f19922cdc7a4861b043a34447818f1f112a185412c8f7b042d08766d1825d10ad085e7878bb91df63fb41d185270aed085610e8907042e085416d421d8436087416d42e59bf60fe46d18e4318b238fc12eca5d155109660ff8bb71ac2153c377805704b1096e08184271ae626dc6ae41ef8d461a645db82010dba2e3c3ef826f0d520ea413787df04ba096c3378a5d16d20a5c08485310326251c360856908020b6c17281ee8d5325d447046a384022e3c4c081b68d332edc0fe81ff09e611b4532849d177d0b0e2fa82c30fc5027e5db8bbf02ea152413780ad1ac2027a336c46d14ca19b234ac5310f52058c68b4053976e067c02984648d13256c66645118ba614420ccc1990632279a343ca65199119ee58c8bb88ccb2f0418e861e8caf2edc0ec8bed03b5190e5da86a3148621f436e86768c831f745d4463f930216222ffc5ff177d07e60fc87a712d518ee175840d080111860c9846083772edc48a856903ae057401281ba8c6f237c664463387562c7a312c97b17dd17e602680fc8bdb16fc5f9450d8a6213cc28645db8a5236122e6c5430a9a2f322e4c5790a3a152c3fd45bd92ea2fba2dbc53100821e3a2b8c5c50ae22c922d5cbb908920bcc60c459f977e117c4f0459d971e1b8c0c381851601162e1a88776814b02945de458996ce2f7c63d8b1c8b0f184c30d8f6e87eb0fd457d875316a90f1e0568b0c81e30f1c07882da8b0313cc0bc457997821524239851c8ae71f4c431894880132bbc0044567948e266a2b1c05b114512c65d984f109620c0a004ca4f001115065db8549148114f617b88d1194114ce18c89228a570a4c4e145138b921f3a0afc15f03be2f82287c67b0d2a17f2286c19313d109262e08248872b0bcc1ca44a1803e00641d7856916ad10265de84a118561022282c84f10a62edc1558059032a0f5a281c5851aae2eca1fcc3f91c1a07ec5468de71836383a27ecbb7032a1e22276c53d15cd0fc602283f08547218c15144d1998a2ef2266c1870eb1115e4318cb080c3115c03044c7839a1da2261c97513d90bbe177882a896b2e3c529449d98662f02232cd77176d118e66a8bb688772de45df44339b522f021b0c361176d10ae6c38bb887d30fa45dc441b8a9235ea20acc511781102624e8bbc87ff11f46b243fd8b562f021c0c31507010fb66b18bb8868710ec1a143eb8d9e31921f1c54b15e505561d98154824b0c8409243c3812e33721dbc3b717810f062358978877f112c2fc43bd83fe2a2a1cfc09905b50e562ee83fe87170104472438585a210345d64383931626b21bfc3e317690dee5df85dd0d210dc6152863f12910dbe2ed85cd17e50d8e5dc85990d1e156a025c38500960dea1afcbbd02c614e4204433b977a299459c8964865b169c2e7430f8f261e5437842e785ae19a216ec32118be250216ac321181d0b3e4be84ec8263026c1e583cf153604c45f842c9977a17045de82cf0c85077602681dc858f001c2338702858b14bc5a842b584d6077c3de418d84d60632156c45f06061aec16a8ae4854721a465882c4851f1f4c59c8b24850f0b2c1e5405180a21582124c099049109962dd842b155501e6042807904cd09460ec804907ad035636e8a4701a9093614381d3982a074a125c8630de6142c31d868712a5091e04c823788220f3a114c2f108c507ce06986cf0d5504fe5dc855500b204fc60c41ed971e1f4c5ae84ec83932e3c4c081b796ee326453141b397821d9c23a82fe835f2cdc39141ad97820674240842482f32f042938467128105a61d789751759055604886a8829b11b4212414581220f42097cb8f046d04a621b803d18c5049617b892906f5044e2938362821317142da8b24820b2ee422586b517da0e0a07fc44b141103e626684c28173003412280c301721312078c9dd13c62f3a076c871077a21d2071c2f711a21002065c7cd16d2151205fc4350b7a0b5c1e9409f8ade076402489da811729945de4089858e0b9a037cbbd06060b4c2b94065976600f408e80ea80c31054688405f889628fc2014055977e0c0c35d8d66809f327c5144047871e286449f40358fa62c1a015c26b1ad9005621c83ee80233654559400f977a0b5c612400d813e02f42624007989a001c5de852919b60b5a003c0070022003c5ca86cf000e0c8456a850d0056003429880150b1215c42c58d2105b636942068bb700761d1c56e89468023024c04c804f09e5001e015800f000e14c400a85710b16) (ReplayFast.packedGroup 6 0x22a45e040498dae01221d1c3a31781106e4c084a084bb2cf412e4137875604da1e8cb490de90b1614a82c4871b068c31243658c962ed21a5c897176d07e617481f885cb106c5e041eb91d22952051c34b08da2f045c780a308ce11cc5de8bbf167207cc0f586e481471d7c77d80a30f7a2e3c5e08bb705ca0d2c23684370fa62e3c04883ad0ab22c9458f8215114a203442f42e586ca26dc5da86dd05c90d965e0834b171e1cd20f5c6990429028e5c7834b08da2f045db8bb9062a153c0f5875f1df62edc5e0834b1772153c18a8b8f0fa611b40208531032620643b788a719920ebc21b83ed0146121c24489208147085456f80a501360b6451a836507a205fc1c680a3114907ae5de845f08ce2efc1f681eb075e2a920f5c2150fa6119c2368d8308be2efc2358469171e21840f585c5019507ae16b8437176e153c18a83cb13fe02446b082ed006e015c29d81eb03a1248604d83ca86972e3c10a875f176e0d2c77d83b7177223a45da8b8f10e607cc34c8ae886971d7c5db8bc1171e0d2c36e82e59bf60fe46d1893f1ce60b944b0434b9df6040c3de8d731772064c18a854f00b2146c1a58920914b39cc6fd83f91c9222946398bb11b4624ca10acdfb07f20e4c49f8e73176234dc10a895492d32e443b74821911620824b1c46d0a7e085a4b0cd37176120864108bb0926724cc69b475f8ebe37ec1fc475f80161d7c720888b1ce617924acc1030ead25567218e3f18b11d7e71a8e730bca24fc6d18c73171d0d4e0ba83528d4739243cd86a2899b1f1c0c587830ebe13324a6c1fb127f002c721888a9267390c72a89c48e6b11b45ec87a9177e1cd45de492b89e203ca452ce4900162234445879b1c6a39023bfc3571df501ce5da80ab00e604420a3c14702760d6239dc73b1a9104562258114849b2edc1558177049911c623888a4831f0b5c5a94159977a05640c782631b222f82096ca5b025a1dfc39f407780ee0c0a494c569118d248e0038b951b012476155898e89872f042a483fc88bb11b42618bd31611059e36e8b8f0acd054e0a9816709021172483c3ab1a85240e168853119211be62e986f886772ef459c8a6506760c1464181c091c311b421248db8d862972467c7c710fa2552465c9cb176d22ee6a288cf1a5d0f1e1368411078d22e600386b08f6f2efc13787b6915f2edc5f9819315f122b62da88ab800e11cc2d048839a5e33a46598882909321246944669812619a23fec8ad0ffa104a2bccbc1032615e20a0c1411a9a1662454c1931885229e33681ae914701642f748978326008c00f801b0a92023a44ac481192922463678ace8d7f0a4c35f481597661b3c40a48859b06326c4ea487b8b8a16bc065853e90bf1a6445c86de90af2efc5ec8a2a8b4f169c58e46eb82aa1ae2091cd8b1b12296c09186ea8e4b0eac39241d383a60f5a426cf1117720e4444c41bb842606ea424c437050d20ce2198bbc9057160c2e7463d832611b42758529177a299431e48278236309a206c3af081a3282412c3af080a1042306c60d141920866d08d368f9b2ecc36787cc8ea31d445df481997821dbc62683b68e2b064c38a450f948e2a120daca230ce101264c5850e805b00b402481b4873f15a41cf83028aff15fc6384817862a0fb228cc51917810ece1d9892a88fb11f44b84813912a225c6598f1c9023174c63b46659782153c33243fb884e0fea32fcbc10a6215e2070c0e101f90bbe18b83191a5105064a7894d05de197c0a047f58d9e34ca3c8cbc10a62146a10fcbb702ea1e4210cc21f0432241a3f5ce031a0d1f9616889048fc70eac39b47df94ca30fa3e7c87f10491c6e59c85dd177e299438d457f8bbe0ebc2bf8cc2862709444ed81d883f3008c00e831281d703ac3c781f8880f20f42038bb48f9b33cc5d947118e222ef23dec103084e35d43078d5e8f6f05cc17f46a39caa39aa1a5c34b1df512de5c78ad4810b2e3c09786a315a901d603a8085080512ce25984b707ad1c8e3918bbc8f5b2cdc66944418882102c65047a7875e0eac66147a38d72179a3d0c3ab0b6a0b6a3bdc1a70ef51e56165899e8f271a3437d4789901e39223c0c86d170a2a1a3bdc1a919d51dbe3b78bc08ef31f74592473596d21cd2300c601179e2cac59444a1815a12823b7c54f062a0ff23b4c7850b051d6625583868257110c0954753922a2d5a3a8c9530bfd1cde2b4830300e20b6a189c56905a20c4a398cbb510fa10b2392c5d316d91c8e0b28b5919321e8a38dc5df0bae2c922eac8f10ba91c3e5c78be28e0f00fc0f181b48e072efc5328b628db72edc02c8bb702e215541eb45358b7e14d2143c09b0b6a0a1a36ac7e5187d1b465048c93140d095e2368c3f171e260412b456b8bbe15aa35bc5390d6d1b2e2b482da8d7b2edc2b48251009a15340f484c48d6f24cc48a8569007e264235ac54b0a391ace5da804d195914465c787830f0a160c57441378b5e144204bc137012e039a353c4370082240a2cdc0a117491486293854f0a4101465db81e300a109a621782688b1314fc2c4451791d2166a271c03f16f9129628b8bc0874316bc1d082d7157e12921cdc2ab054a1a9c5da43979792184c245839a85070e5c26e84e3152d09fe64f8a3f0be909f6141827f050609f42e6427f8b9a09fc1814253988e31aa11bc097046d08ee129842d0476))))) (q (q (q (ReplayFast.packedGroup 6 0x140c1e28225033101ae5df8d590b061d8c5d682d10fd2096a034c00d00262454031806916723054110800709a601ac5df80a50a96153c5dc80bb05b20b440e08905061a06ac18240bb922a2eb2052c00d0026245403181f500d2305400384d3014a2ce40358bbf044202ec16c82d1120a0c344a9825b0e2e1d8c488858307e2191c32e83f303fa0ff205dc00707a615d421240a58f662eb416c80a480d7001c60a865e80d30b5c5d64063802624545de82d71759004e5e081930a6200340228d570f3a20e2007ccff07e10036035800d0486004a006cd57041a003c06f800d16721fe4033400d80b60aac6ab819503b61584431806b01b21b3c1218bc1177a0b5c29c82ab00b6135c0068bbd05ae14e405082ab00b600fc1bb83590a12018c14884f300d20402006c569001a02ec24c410181fa024438084f480d7003c06f825d00d624542f88bbd1aae08343fc806680d7003c12e82ab00b6355c0ca820d0c562efc6ac898b0a7e032a033c28f1646262c46f400f801e2f0202ecbb905e6112409f400f801e16d4009c91501be0ac43678863079e0f4c00980a105a21bc427a8905142e08ac3808261024e1d143a58d570cc208341f9400f801e064c155805b0c562efc5328193001e016c15581bd177213140bb80df0ac2152c31587f90fe62efc15886cf10fe211c4d18927125e2822007c5310d9e0aac4318bbd05ae16bc19d846709ae20bc0808429001e028406c80e500ba13cc01f8069012201ac0338cb909ea1c0424941bd832617ba06fcbc1037a1b3c06f8915175a0b5c5de821701be24540f181df175a0b442da839e842f1f7c12b831b042d037e0c981bd0556016c3158bbf0446064c155805b0bde2ee431585610a9613140bb8c6701bd088e3ef825706bd037e5de846706bd036651186cf0556016c050857b0df6036406f870101f906f65e08d5700b617b45df8925037a299459c80ca837b016c1558d570d9e17b45df89250a62065443183850b6a091c48285610a9a150c38882d905ae0b2c1628323079e028404d8093044608fc11c86f109c606f4013803902a60bfa388c3850b6a091c482853110c628bc050823917261fc459c4323832a1e6407a83230f3e1c4459c42c58bd60b123ccc905032a1e645c98323052a03d2492c531032a2ef416b8bad122a0d7c0b182e70cd208e43d48039037917b60ca82ab0c56078c0ef8915175a21f41688bb5120a0e7c645844d088609942f641998332342c17f433b85ae16bc1e541cd839a0cea472cbb311ca249417f407980f202a24c3cbc1000e119c16e8a0483d726040f5497f85fe261c50a497b8b820f5235dcbbd0d7625ea318c187031218c2498ca65126123364ba8b2891570e443b6427184e232020ddcfcd0eae3d8430d81ba913f3d840ddc89f1ee622045e481ba8f2f04f403047939c6a25c212cc46d08be09623c3c7971eb23d7226bc3d3168e0f345d980a10872218c37840498092135a0afc52902bd167e5df85490b3d1c4e190844b1409128e1908439140d10fe431879287eb0c044bf88cd0f0d0da614981630a52064c5bf429d88ce1482079c041087e0a7407942df971e22520f5ca2303d50ade782875c80032ee40c481a3034a047c16c88f10b062edc00088ab03e62e3c3ee814b1a1a1bf41f782df087226944ed836914fa1eb459582b717662bb45c68bce86d32ee40c481a3034a047c16c85831a1a07cc5c783ef134a171421c8a3511562da453988c9000e2ef423389a505be171416c852712120da435a84a30bfe1c4c563823f07e9276e1d98d60915706240d2858314e622ac2e28c1c91572edc2a48473177206240d181a5023e0b642c18007000207cc5c78d0d07de269421c85d3075628d4455806b1ac210924eac52919b5273e0b889c5875a31e24e1c3211411134e2368a65084a2e9c5e040c7818e134a267c549099d26d604883c8834306845db49b3832614c44a349ad9fba2b447ef477d8efa0e445dc49a98e7a267c3af49a185e617742248c8490271db4409899f99663c624cdc9a91e911c3e36e870e8227149c0898acb087234aa4c9c2ff0f520a423e0c0b3075a1f022fccbb5023a17e24bdcbbd08be127a419c46d14ca20ca213c42714d237ec1fd41d383a62eda4bcc5391071169e5b485a692e334fc64086d712d709c444b4961976a35cc530845092ab272c683493f939621aa499cbb9063a16aa498cb3712ea1b92456cbb905e6325a0d6cbc10a9206b2363c3ab0ba634a445646318d8e21a431849218a0a2e8442948cb87f621aa454c1190f69229e4be889083b32edc0ec856102da01342b448a3947e260c4e7489b947e260c50248979c9221aa44ac6dd0cdd0176652893100b90d4e1a98bbe8207040c5348dfb167d22264658d1e9043222441048258906192c44586a312c118065328600833725640cd48139e662d123decf3316e91d7e799889a8eaf3cc45ba4735969e204a38acb4f1e3d1be658988128deb39a454146d79cd234421fcc3f91c81002e1fc800a83f707ec720464b83f6390a241c1fb001511162228e3e884f109c2414625884e1d5a081c1030905092e1258bb2813f02cc04f445d971e1172290c3150a4116062c08bc08ab31ae439a4153833a054a29dc6f9177d12864c0882489131c545db448791462eda206c9810819065e0cb889488d3) (q (ReplayFast.packedGroup 6 0x2f0210bc2171411090e2f8824307a509362c18b390301092e4db86ea844b1f4c5c78bd0801b1f1c00641db83b6092a111cd2f0f79076e15981da8443223c5e7421d99e222aa107cf03027d07d668f8d3e83db1dcc63341e18a9e0ff20edcab7157217ec24883d083a72efc2ee8352837b1cfc43841919e1e34e20a6c1931781049e5da80ab024e044209fc71510250496739827082332f045ec849c822f14fc3d840e1944a285c28a40df9016201440e40739df635d40818073176901ee59c8699030101ce409876d1e06048c2228a3c806b2f042398764801b1b3c155886300b6003450e803500e60c8447788e911da2f045dc819300f62efc44280df177a2d3445880e10e021c2421f83e711f21342070cbb9176a1124092867a81bb2f0423389de80e71b3c00684b6806b00d4006807307560c84442821d1b0501ce01a800d171e0ebc50e86cf140d00d643e80350d9e003450e80730d1a0aac431805b01ba1f340fa83f30cb60dd41f8879d01c22f041c78bb911e207b2070c00d0d9e2e3c56a403597822e3c43e803480e708ac110843e806b2ed400686cf032201cc1908bb50a62218c006868d00d61b3c155805b037a14c4431800d0d1a01ac039832106b60d743c78bb5006a083c0c98a1d0d9e112c221844d0892045c5058bb912ee04644968917027e2efc07081e303be07940f083a5074e0bf40e98179029a17ac28941d3977a2d344ab8763108e1fc20dec1bd03be049431a41bd83260034155805b037a2ee407087b4832322140428bbe824b02ac67c8125022105360bc8bfb0bd60be453b883c81c325dc29888630d1a01ac36780e0827f152462a4125824e366a070c9730cd620e2039c00d0d9e12da035c041008a1f32006c6cf10c6016c00683af171e01ac03980e1086e0bd421c84a308961c346208a07083a2ed45dc820f120a1954055865b09b60dd46ab81270de608843ce83f081c300345c782ab00b6003c5e0407387562e3c1d786cf144626e43398ae918821c3419088ef17722ed42d58bbf1066169a007c3af07520eb41d5800f075e0eb44a887d909e61272007cbbf0d0e35642e2800e80d700341d58b8f075a0ea40c883af0d9e0aac02d862b177e1a1c6ac85c500d62e3c3678a2318822ee40de8bc080d701ac21c8c41177206f45e0406b87520eb45e0800f977a0b5c2998992801b01ac155805b001e003419088ef11d22f045dc848902ee01ec5df807301c22e5442582d508d211b45de86e70cfe0fd2070c05b064223a45e0807b177e2ee45e0883317a230fc1638bbc80e7016c60a832111d22f0403d8bbf1772153c155848902ee23bc419887d00e5037e5e08467086501ce5dc8bc106420aac02d8bb50caa11243318679024a2bdc03985df0ffe1fec16082e107c501ee1f48ba0801b003421a842f001e0d2419c806b08721b3c02d8b8f036a2ba43688a0908961c345da80e11782181c4978937029a04fa007cbc1001e2e3a01ac2f7124e325a007c531001a10d4614842f00d6245460a81e103ca077c21c86cf0556218c02d887d176a003c190820f006a001c03d83210a9222b40e983ef149a260425981da80f72efc5b480bb177a085c03d85c3131621ea01ac20f06422ed4298805b05aa13ac0cc8bbf16d200d45df8b69041e0c84298805b08ce3034552807b131624b4493813e806b2ef459c8ac1017600d428985751316231c03d892d027d003e43e8bb5001a10d4614842f00d6245421c86cf0da2281c33880ff01be001c0708bbf16d202ec5de814d0b0621ec266800f09ad085e107892d07de249c104c98b027d076e25c883c83330c84261400f8442003a0a6c20d1aad03860ef81e3199631aa06fc1db001a10e433886cf140e282421a8c29085e01ac48a8c1503c2077c0f18937125e037c2a485cd177e2da409f81f509ae16942dc819881bf1b3c21c8a09125e24dc43e8bb501fe1b4402d824d0412016c12686cf08722824497893710fa2ed407f86d10556037c2ef814d0fb2117c0708840829b05343fd40df80b609343678439141224bc49b887d176a03fc3688c6b080602c406f842506321562104cbbd1672134c1298bbf16d21fea0edc76f1771066605d8bbc827f2efc5b485830a7e337a070c0b10a19037606e80e0820311b460740df977e18f45b487fa80d72f04080805b0556037c5ca806b0c562efc0038b3914ca032a06fcbc10202003402d82ab032618ac5df85610a9613140bb81bd177210e43678b3909a62da4065881d124e037a087c46704121ac2080cbc10556016c0808b9500d61584283835e80f72ee45da844900f504065e08bbd0b82016c15581bd17722e3c03581db02ee18ac5df85610a96003461484390d9e218c43e8b6902020c84493863d0ff504065da83ef13162efc5de805b141203fc49787fb08da14fc47182911796083418b80b10a06043a03dccab083a1b2c1818d9d00f62e5a06fcb8f1412281c4978a02801b00345c740d989e6303a05dca65051d029668d8fed091901ae0ca8d56801b2f040064069934e313428d40638c4e1ffc17b8c9680270b5c2d783d2801b004c48a800d044207d40318b3900d201ac155805b002630540318b39001a07d4034806716d6177c48a81df03c6088436787d90a922a5443e8bb507e627e404788ad18d6196c1cf844b06ea2a741f8879d175a) (ReplayFast.packedGroup 6 0x2da47818201176a35d478c8f6102463dcc1b68bc90c26122c22d8fd5117e181423c89d502c622f453287030d020c9c0de8cfa83c7049c5dc8bb3025d076e5c781db17661b3c5e08007024e2ee4474819308ce078a0edcbbd14ca2ce45d986cf1782001c3e981270002218c3058bb91446064c0a586e503b6197c4c586290e320c043f686cc83c70eac6078ad5067a0ce4009891512f1076e0ed8bb282a318645ce81e304aa011441c412797822ecc0c988190a9e1f4c431860b055601444428b8f0d9e06ac3378b6912422ef45da80590892121c0e88915024e2ed42248b8f03562ef45b487d3110a2f045d986cf14460542093c2e3062a1dbc16b846d182615c436583d3014210e42858113024e12aa0a8c1770fa6064c171876f05ae11b425d857102a2304c47d84d682a30c5402c854f140e28241d783bf0ff60f4c49c83491675053e17f86b902a2053a080c7bb0f8604020e3cf59038d09e66978c6c838f23740e38f6084ef3d6444e861a838f1d5c4cf87bc82fb05f413b8279038d0dde39389ad179d0dd639a83650c2a227a1b5c5b506d5048e7248f0f17720bbc697812310e10dae14982bc86cb3c3c5dc8cf10401069e4408f0f0fa23d247e68bb91eb208047818f611e323dcc1cb8bc906da084c6978fd50032069c45f8d051b2d0d766f3835d1e922ecc0208d5f0c363f347878bb91eb2320439a8cf1040218547b0889d1ee622041cb8bc906da084c1778fd5117e28dc7f288731fba27446b98cbb0e5a21c21aec87317690d6e056841116ad0d661528c050ae5038e5dc80e319b104360868c6a84e72ed41528bb30bf202d418183bb06b20f0c1398279089a10c21accbb3176a17e425843538d9e02121a3c91510a6213c155819503b10cee2aa80590892322c4fc89050abd0cce1d7863286530ebc0708c4085df3c1478c88ba858f245442042bd80820f82157c93d132109865df81750cce0b1c2c941bb9a5e06ea0d4c02300421c2a0d3c1a703521df200cc01900361c2a10cc1931781085e5df8b2312a2177c26542018eda352c107413d8fa61a1c4a887ae80db2f0402d84651769012602487d3027a2e3c38d8b3900b607240d58bbf00da1ebc2aa846d163e0ebc10b406d827a01245c781ab177e1f4c59c805b17723c3c5e08549040221f436e864f0ca2316c2b180671bf611945b2880f112a35cc1b28865055e01b2100cb8f03562efc5e0805b08ca2ed209ec76f027907c65df845f139a272209ec049171e06ac5df81f110fa1f4c5dc8f0f0c9e194462d8dfb027a07c402487d3171e2ecc36e887d053e06ac5df8bc11766130c3b3820117f104f66b98bc10a92158c130806d9fda357c3128e031ad62ce43e98b8f00ce2d945ad85df00ea3d245d986dd10fa0a7c0d58fcd177e07247bd879b202e0104269853109861d9c2798b1f1b0a0c8418c89c5061212f44c485831f72282403689ab0ec623dc739891b112a18ec6f38efb10ca04f44ae844507b9080604884f283e321cc5da41ab96d202ea03ac7d309a606ba024c04904021dbc03a4101985a07c203ac2bd17721944327804900ea2f040c9803480eb2f042988bbf1772064c03a862305de269c08081aa80eb2ecc5e0853100820862038c07100ea033206ccbc1136e0362191c2030762212218ec41305b50bf6311824c857b2f045d98049176a26dc5e08203040a036635c80d885673d2430d8ca2856328841e842619a0a29640f182b304c10abe7ee8fdf0e4e2964568872884c3208c22a4097812e2eca0d5c1ab136221f43e388cf12861d4434e89e48383125415e404980920704671422d969a2fdc41c868b03ce0ca418241e197820c540f0422b8fee1fc20e0cbbf1782064c01a41459a3e37ec228404980921dbc5dc864f10e62ed2024c261045a2ecc0a28bc10ede2ee40c9822b086e016c32883ab0d622ce45c7804903fa160c18584f30126179c2ba8509146a08dc3f2866680932f043b7800114ca2e3c3e983ab0dba064c01a8bb90a62010421b894115c216dc4d3857505b208dc0e0890510ce2acc0bb8597009220e2130c873176908b61168bc1032600d43b78bb906b108b64398bb484572f045df81930069060654a82fe828b2f040a28323177e338a0a2c22d06462efc0a2818111d22ce445c86dd0ca2316c3e9822a845b21cc5da422b971e299428780091236145c344874e830305140c08bb300b608b42408575045508b60a285e684572ee42a785d70756064c333834703be24544838b57015a02cc482831d06d5085e3338c4f0ea506061918bbf0449051619181450a96153c5dc82610c9a08b411582fd177e2ce45c781f30302052c1048583125e18a44ad821684c305142a78bb906460d644398bb4828b0cec5d9805b032605143278bb5055e109423f84810d721614277414586a6119c240847f08da0eac0c9833b06462ecc1ad8bbf1766233c13089531906146415888c312961ff421b84f3066605121adcbb5055e13cc1ec435996722efc0c08651119e160c4a9862886a7064c212433b8ede2ee2130c8cf04c10c8e5e0819300690bf642d8879103e20da17cc6e111350b8668f8dfb08a10b1e0f18a00858b2e3c2c18a068583003443187d30c150ace02d817703ad0ac65de830516720702130cbbd12ca2ce212dc8831e9907360d481cc84a7380c4aa41e183c2))) (q (q (ReplayFast.packedGroup 6 0x405c0c98bbf0a92218c30582ab0e921b3c22f8c53063201844e78c4106661e9c2648a790ff2123c2cd87f080c32efc5e0845f1e9233b44318f5900c239cc51e837b00f50186781820f1e323d847b9839706da34bc7928399064a27bc26340539f72069c51e806108ca014c37787b71b1203dc3e040cb977a117c1af40bf8b462ed203dc5c1073d01ae22e851a801f2f0400a8bbf005622b40c98bb30a921f4c431860b05561d245c786cf05e60c5402c8449070e12ac33780ab0e3e1a5c2508c7d001d01465e08193177e14c41d1402b971e2ecc0158bb911d202fc0158bb911d239cc6ae86251bce109c32589cb176637ec1fd8d1f18b234dc5e08193002a2efc2a487d310c6182c1558749042a01ac7dc8bbd14463f343678f590e8e03fc6768051202e3dec0978ae91e920ebc6358c8b1fda1c6c69a807a817f178c5da407b947a0dd2028c8e900f500ae5d98015005623a402885e3176900ae5d980150fa6218c30582ab1782064c5df85490e92288c36780bf0db600aa05fc5a31769014647487d310c6182c1558bc103262efc2a480510e921b3c224850515d20ebc19d8c8b095a07e4181407b9782064c5df85490e922ecc51186cf0e8e03fc408406b9782064c00a8bbf00e62f0400a8bbf0a92117c4188bb31446064c36788630fa6182c155806b177223a45748c450bc60ebc2258bb519161d1c1564073972a176a035c7d310c6182c1558bc1177e152422f88310a52288c0c986cf05e61a4c028866f0c8a2ed4224802b15d20ebc20a8c8b06ce2d02015c44900b20bcc2a485ab06fa24cc4e1878b0162136c1d78cbc802b2ecc3678bc1024e2ee40158b8f0fa601ac34c8d590d0e2ef429380150fa62e3c6ac8aa508da08fc2d94015802a0972035c06b00562e3c0d587ef06be11b4065406b978200ac5c781ab177a14a45d986cf10c619bc5da87d305762da47398d5d0c4a37ec7018d6b0c96272c6f383fb1a3e316469b8215110a186c7a48d570326182c0938bb91eb201ac77d82d70df2185444e80bf00e620241c1807b064223c447982e50226258c196887b182627d437886ed008a10bc21a834506de037a03dcbb300561f4c36788630c1601cc4048383100a049c5c78d570cde0aec44281ab177a0b5c5da887f1782064c5dc807b060e082c0918bb310c61bc421c82d701ba03ec35b407b977a0b5c2948b690b9e21ec29f83af02c626cc42e849900c62b0c27c856900f5048e1d789c50b8611ac14840fb84720b9a039c02b0fa6221430d8f591e922e3c5d982151ce635743128dfb1c0635ac32589cb1bce0fec68f8c591a6e01ac77d86f90c2a22740938f0f0fa206ac36788630cde35d45da8fbb177228f40398f031ec23c647b9812308a60db42428213171e06ac5de8fbb202e3fb44eb8fbf1ef6184a05fc7d3110a2e3c0d58bbd05ae2f042948bb51f7621fc6fd82ab1766064c5dc86cf10c635747ac854b15da1d1c1948141016a20241b083830ad202fc06e8045041620e443d824300f610bc190836f0226100407d839e82832ee47f686251c0635ac32589cb1bce0fec68f8c591a6e3c3c77d87d11aea2ed430d8f49202e28f40398f031ec23c647b9812308a60db4242821313ae3efc7bd861281bb2ecc43186f108722eb203dc2d70a7e090c0658439141228e4316406b978200ac5c781ab177a14a45d986cf10c619bc5da87d30576182c43f8e731aba18946fd8e031ad6192c4e58de707f6347c62c8d37001a0aac0c981271772288c47486cd0af60a241198c4101fe01140a8807b01ba01ac2ee8bfd10121acc1c18c9d03b6173a035c6cf17821f4c0c988630c16003443f8b8f057606ac5de8529144601ec3378bb911d203fc6208b69055639cc51e806b070616544c588010d66356464e8b35165e10140a08c8680d71b3c5e087d30326218c305800d10fe2e3c15d81ab177a14a4511807b177223a407f888518823eec5b482150c363d2480b8f590b9e14fc2c1806b129e3fb426088c31ef626c41ba87c9107206f47e540dd8556367c03f80df0b2a037407141db8a7a08220dec0b7058d037e2e78209118e037648a883880f72ee447487d315da01ac53a82c480d72ee4474855d01962cd41b1402b971e2ecc015806b177a1b3c03d406b80562f042d7846717660eac36787c711222d743c180070d32093416e8a07194e08fc329402b971e186c7ac8d5d0c4a37ec7018d6b0c96272c6f383fb1a3e3164241888b1ce634dc22c81db1df61be40358f490c2a227406e8bbd0d4a3ee41d581271e1e1f445e0853103262ee45d986cf0f8e168c15d87f510fe2ed41558007167229945b486e51fda0e8c7e58f7b110222cc0de85d7100a02d431389a301be03fc19088f305aa269c1048591136600ac49440df816a20142eb83a305560eac37f8c7105ee037c2e4854b0aea0d843a387e2837b35d45da8f491df63c3c5dc8f59147a01cc7818f611e323dcc0918bc906da34f2035cbc103b603745d98a1d10c61b3c346823300d62ef45a688150a62064c428820b07e219243c684fd053609d41bc822c81bb186c6ae86251bf6380c6b5864b1396379c1fd8d1f18b2120c4458e731a6e11640ed8efb0df2049c78787d1178214c40c98bb917661b3c4318f5908ce0b5c0f18f490c2a22747f68f7b000e0e8c35a810f01ba3f2c7248a3d0cde) (ReplayFast.packedGroup 6 0x43a028cb8f0fa601445df8a6516722f040c9800f0666010421b8ce3048226cc1c2802b83de0e7a00bcbc10a62003c5da89b714ca1f4c59c8b8f0666005438d81930b5a02d415280070496014c03d815500561ad416a801702de081c071814f0d7901465de8a6b001d011e0918bbc802b014443082df00a2218400a87d3001e2f045da8047171e2d740358b39136e2a5403886c7178101c60338071010b15240c9869912a21092038c6e10c6e237c047406b80d62f0400a8bbd008e176a035c1931781011e5e08007172a014443080150fa62d740358b3900ce011c23689511316023a023cbb500d6011c5e0800f002a01445ca809b010a001c3e98b5d1672019c2ef8061136e15240388303176a2f041a58014811f262442f897d10062152023c00f008e10dc5e089b7002a0f0c11a82110462091c3e289c4810b2a545da804d01de2b746c785f880e327e44e784ca80d7003c0238a911779011e5c78bc10fa600544ba8951008e15240c98424808f014443082df1782001c5ca8b3d00a21f4c4ba8bd7008e210c537806a808f2f040078bb512ea248c0038b9517ba177c3e9801512a22ef43488549106213647dd8e731aea25640288dfb1c06255432586a31a6e3f344fb88a5202e0e3c78789cb00823dec1a98d5f028a28f439a8cf11fda29340388193176a0e3c5dc8549182e011c195844b01a634c4680808e80e33bec78189a91e3209dc44088b3146e3f947ea82131792071c6978f250e160a4c1928c1e80d71dac4308b5d0b7a2dbc07b4051971e01ac05b8de7151a2f040c989cb002a1e6c724800f1ce6028c03885a30726192c3518d370dba01440428071178200540c9854901f5021604890171fda176c3b78f7b177a3ee40428e511bf60d72048c193006901c65e08193001e14c40208d03014601ac05b8fcd1bce2a344e580150a921f4c7398f59176a35d44db810301ba192c68f86a3147a34dc089901702323d2430d8a9501fe2ce42698c47066602fc4fc8fed0bb610943b787671ef63ee40d9858506ea02447ee8fdf00e228cc27880f281ff01ac07f801482332f040c985490fa625d44a8842482272f040358193006a0052038c43709be139403880f5025503fe5e08193177a14a46c2406b816e379c5468bc10326272c00a85490f3639240078e73172a001c80b806b0b460e4c32588250d4634dc29880411ef61b7444a805110ce03ec48a8fed01fe2f04298800f032601ac5ca80150a921f4c07d86dd00a20edc4a883af04820af207fc0ff010a3944089843703260b9466381c105ae26d427941139f7237ec1ae40ff94d62ef207dc7d312ea07f44a88790810b168c6af8d1f1bf60fea035cbc1002a2ed4456800f136e39cc6f38a8d1aea040c32586a31a6e20940039017172a02dc7e689cb0fa63d6406e8d1f147a1cd40358f490c36185444e80fb177a3ee459c8fed1ef60214298819305e60c54224866d01fe0462042c375034e1c9c4d68efb0fa6021443986cf171a1a3c30440ff988e02c463840fb94d6003a035ce731bce2a346ba81030c961a8c69b882513962e543e980dd1a3e28f439a8bc1002a2ed44568531000e405c05b81930a923d6459e8975196e15b45c5895116b601ac535800e80d72ef47dc806b108629bc7f683b7064234b45b78f0f1ef63bec15d8a070fa23c0c50d84fb13523c644ae8727037502de05b8bc10a62064c00a8b8f01f600545e08193016e00d207dc1ab1b0a2ef205bcbc1001e01845358bbc80c32e5400381aa802b0054030886105bd018607d80b700c103ee5df8b8f022502de5df80b701fe2efc0f08bb9002a1b745c7811312ea291c4c340b799c62ef200ac0ff177e1f4c0078bc1176a26dc5c7801516ba13341268583177a149c07d81f308ce064c56e8521094a147400083170e260b3c18484f3152220fc05b8cf9039e056a00ac00f1782064c29880ff176a2e3c5df801514d6003a00acbbd002a06aa089c0fb001d03fe5df8b951782001c00780fb83562ef45b487d3196e2a42070c0e110e903de4c78683045620fa070cd8d127d037e0608be080e33f7426f84e51a6a0a0c22180ab082e01c206ecd751bf62cfa06ccfdd1fbe2744274872c8197016c2b740bf889a1062042cb87056101ee297834280c3003c5e081930a620eac1b5405385820122028c7c710fa0a7a015c155086e13cc3ca82fe802b021c1c580d8801f2ecc5c780530056003c5c787d316ba2ecc367869910c6182c00a8b390c6e2c8c4038382802b2ecc3678863171e19bc6ba87d30c1621fc15d8bc1002a2efc0078d570056014454a861b1e9222b480b8d5d0c4a120c6fd8e031ad6192c445869912a23fb40c985491f9a39cc7ac8bbd1f76136429382e305ae07dc2a88f0f06420c647bd83ef0dfa2ba42bb8a2501c23bec17d85e512ba19f444c8615113a22044598a371fca3f541098bc91ee63d843b687d11a6e31641708a5b0d75014e2d18bb480a32ecc50e868d196e2cf418787f90fe100ae5e08193002a2efc0038034801f2ecc5c780bf1782064c5d98015177e15243e988630c160aac3a4874719da3d647398d5d0c4a120c6f384270c96222c0158efb0bca272c6fd83fb1a3e316469b86f90d9e02147a48615113a2e3c1a38a951ef6003c78788ad00a2405c3378d7501963fb40298bc10fa62e3c0288b391fda)) (q (ReplayFast.packedGroup 6 0x44e2398724821f13645e2410d9e9203cc1b2861501cd03767e884211fce0372073cf590c3622740734107948e1b144f541039fca1d0207fc44d0aa5039e44080e6805b00b45de800f01fe2f0403d87d281ff03fc0168bbd1782064c2a788d881ff00b45de8bb90206003c51f8b8f130203fa081c32111d21a9a07fca0503e5038e04880e281f7272c3f5405f9396017a06fc8b701bd039e4dd80e681ef22dc05984d91f9502b67df80ac81e73c3c5dc88991a961be2073c8b31792024465480e388423f9406e40df81223f9421e80dd8eaa0212065c8d31fc502fe22d88b4816f116c7eb40b3842622d2056c2131fad02a67b18f7481473d84450409f8906223204bc4831115002e005888a8123405c460408fa02e21da042d0170b51020605085fc80d3152c034407d97fa027a03dc46704b101d63188bb280e711c45de40718406054a036c1a111c101ae101819680cf06241c64061843a0d9202fc19b1a0d014e13f8bb880a32704447404995ae20b2023c6dd10fa263a016cbc1001e0724003802d177e064c32f402d801e0892015c6b50be9005e21b8c62802b03d42178012801f2f043e9801500a200ac5c7800f08da117c239895110be2ef4406828e801f08640288bc10a9210943e9802b002a2e3c5ae80511782001c007846d08be254442f8bbd16722034033400f9782005400b805102ea17742a4800f028600b40c98bb5099635bc52f84f1078e0c0a016c02b10c20b7a015cb8f178200b400a802b004a1b7400780410a62014c59c8193002e01440ba85dd0a921f4c0238193000e00d2023c0470dba01042988b39032605d42a487d305560d641528949123e0a7c4338707153e07144758437028e0c0c04b87310cee08344078066808f09442b78749008e016c2368951164a0ebc21b810d028e0c0c20d887d101e13845dc40478dba003c0208bc10326005c00a805102ea17742a487d3013e0c4c43e8267010201f43fa829f086e039a015c00f00a62ce45e08193002a01442ee8bb5008e134c024807512260ebc4fc802a809301440238bc1032600d2023cbc1000e00545da82a5032601440ba85dd0a92003c1a5874715f2079402383af12ea10dc03f83c318d608dc0be8443089a05fc0304047978201442a48bb5002a0d2c00787d300a62ce400b826f02ea33244218951042e29bc24e84f116de1c4c1bf81730b0900b60298b391bce2f040c989cb002e005402881750a921f4c0078e731ef6017c1c986dd008e3ee40248bc1001e1f4c00a8051002e017c0238fb91bce2a341c9864b0dba3dec0298193139605d42ee85491ce6001c80b806b1e92186c03683af131626246fd821500e22ee44748a470c1e145c6af83fb1a3e316469b8fed00e6140404282ab054a0a7c6b9807b0952302c01685dd04be18ea016c90501be00b203dcdfb1bce272c2a48e730da601ea024c04902ea17742a48473087614ec16a82f71772143c5388a4700e6145a024d01700d601b47a483af1316262410a8049075e2ce40c981750bba152417987af08c60d6c22087bf08da30f438c81650ec6160c183885701662d5c2b28c71122a15a42238be109ba14bc0304049977201244748a470c1e145c6af807308da2c947f6808505560a9440784e0805b0c0c482802d0ccd0216546864b1bf60fec68f8c591a6e186c2ee80cb04a215bc3a48569021a35cc03d84a9080221f44c2407b9f9a3d647ee87bf06ea0bac3cb407397722ce40c985dd0a92050c03982ab054a01ec02d864f0ca2098418088df199901ee5dc85571296240447e8999047501ce2ee8143177205d42a480cb0626155c186890111fa1e92038c3af1672064c0ba85dd0a920bcc3d7846306b61efc2368501187a1c640b2876317c2160c48a830716ae02cc42b406d8dba014400a8bc1027a27c43d5405f802a003c2d68bb900a22f0403683af0bba2ed44fc80b5054a064c0ba8549043e0d2c3a38af90e9a31ac0f2805f020e1824139406d802a003c3e98bb5054a2f040c9801700a205d42a489510bba1d34054831280d7014400a8bc112ea059c09e8bb880c3064c1508bf30a81014e5de8a6b001d011e0e98bb9148e1b742a4845f106217740c9817502ce014c4dc81f1139a0a5c1b88312802f011c0288bc103262e3c03080170ede2ee40248a47006a130c05d8321154e2a8c2fa4017976a0184028806b0332003c5e080150b5a02d41528b8f0326011c5328b390bba15243e98333002e02ec0368aa301c624540ec406b802a003c2d68bc100a215240308bb5054a2e3c0c9804714ca2ce43e9833300d62ee447480b50bba087c03f874d00b60c3402f855b039a148a035c1930bb501860238061178101265e0819300a2005402483590195011e5c78bbd001e2a44023805117821f4c442800703e60212023cbbd00a22f040c9807317822ef400a80510fa6003c035854902ea2ef40388047176a1b7421b80410326314c03d82af127a0a5c4a48540808f2ef416b84370326057c15289b7008e27340ee830280f70c8436e8bbd0a52117c1d78c3b075a28a42e1871317720e5418f82ed015a0562038c45f0bba0bac26a84ce80d72f040c980510bb62f043e98007110900ae0208193048226cc01540538872145a028c051177e1f4c5c78b5d05fa2ef400787d3177e014c4428a9080a700545e08193000e) (ReplayFast.packedGroup 6 0x565e08543002a173210acbc9041332a40e941c1979221d4654813d03a63d740e08a89087a271c10441b383663eea005c3f90015057e2da80930d96251c197815e82cf16d41d58166842707d40d3c271034d04967398125034f225c36b40198352006414241999e1e2ee40cc81a71a96274a0cacf0f1772221c0ca41b5889206d439b4211856e096a09ecf0f027908364af882c841713647e589c6839b07347f042099fc202920cac2231a9606520bfc1a102fd081e4e380ca833f2edc6fd89cb024101765e08bb7177e152402e8473152a1b1c18c819f0f2107c61da8228830f10d414a853482ff2e3c0bf4151830e054207fc2a90bb203fa07dc62501f62eda0f1cbb712b2094a047cfe7011d07867f38d6883bb3f9c3a041db9fca023a0eccfe50bd1074e7f28d68839f3f047e841cd9f7e23520e3cf050e2902467f6809083833fb43ad40a38ebe028a0dec6150145069e39e889c83331d7c44e419591061ef20c8c8831e9d05ae14b884e82d305a40b54107820e2ed20b7c93f176d05a602f8888827f017c6fd8451111204fc5db414588b203ca0a1cd37104203ca09fc9cb1a7d040604981ff020101765df805d0392050a08cc3210e1d043612b8193063612945de405f80be2eda073c01f00362efc0b6859e81bb1bdc4b384068167018408c820e80bb2efc5d98bb701ba017409780dd1aba18945db8dfb01f6192c0078e351b4238f401980971eb23f345df8f490c362e3c0a28d751ef62f047f6810d176e003c5df80dd0fba2ecc3678b8f1782064c7f68f7b1e9201746ae86251bf603ec3258e351b4238f40198f591f9a39cc5c6898f0f7222444108d3710fe1e142c183ef01be288c50b8a2516b6202c3fc8efb06ee25747248e5f0df2394464086151e0609dc10781bb01ce02cc7dc8c6d03320642086cde71366272c1a583fb02de39cc4b884590e6a185444e810d14b6107c39d8f05027e06ec0598c6d05de22ec78781a706e504365df810d055a3ee2086cbbf0a923f3469a830305d604340a3c44900b20c543ac408d8dde02320a2cbb7001e2efc06e887d17661b0c3ee805d1aba18946fd80fb0c9638d46d08e3d0066025c7bd860f1df6224c73988db0cde1ce469b8de7052e06544e583fb178225c42a4834b136615a40a28fb918a60b5c48581fd066e05a20a2cf49041e1be430a8fed177e01747e681bd01ce0bcc22483b71fba34d42538d4081bb2e3c5db800f006603745d9812f17722c2423683b681bb2e3c30d8f4917662ed45308dfb028a35cc6ae8625176e03ec325800f1c6a368471e80331eb23f347f68e73104234dc0b587350c2a22740a38de713960484782813f037603720a3cbb3176a236a06ecf7b028e037208cc1191e21051e5d98d451176183c0a3408d8d5a02320dec61b1eb23d2437c8615113a3c3c7e68bbf1e06083c0868f1903763f747ef89d1016613a41cc8278821f2edc6fd810e83773d6430d89ba831b236c6ba416b93961e4a087c9cb1195038e7ac82b281bf06ec58e40dd98da02ce5e480df0916043c7dc80b280ff2edc15285dd00fd02de5988adb0f0102ce7df80b701c602cc35280911f9a03720a7c16b029d023605a85dd011904ae0b1818d02560ab20ddcc991645037e5e4848b1a76037c5ca80e28373003c5db41b58ad2348a0d9c10f1f7106ae462858682ab186c5f3414f82ba0ad2080cd21079e323c1e54063977e2af4603403f883e0402019cbbd00660d7c22f8bc080672efc0d58bb3177a00cc1af814f0a7204bc2e0816305ae12643678f7b00c63bec5db8fbb1aba2f045c7803f08da2efc5b487dd199e06cc7a486251c6a05540fd8de7084e36844498e731a6e1be430a8e3d1f96272c2338dfb07f625c41078fed01cd06ce2e08fdf0ec213e404c86ca83572ecc1af846d177a2f0423381aa829f053c5e041ab90d22e3c367867511221da4552414f971e30bc0a7419b8ad20f340138c22829f2e042ea807a80c700cc5d9860f00c505365de845f1525018e0a18bbd176600cc09782d70b8223a45c781b514461b3c6208673176a2edc5df8bc10a4e058c0a6835f093211b40cd88e700c60b5c2e080930cd20f341ab8c9c80c71ea40a7830700720c040f7827b073e13dc5b48062834f2684724419b971e229c5d941999782117c17140338066050a0cbcbbd0a4e1aea0afc335076500ce5dc8033032e2edc5c78bbf1766057c3628ad5064220cc3d8403397822ef45db8bbf02be065c5d986c5171e0d7c0c9846d0b822da452e88f51aaa1adc34a83af0065065e5dc8819176d040641a810082ff1f743ba417d8756026420883cc807f14e40b1803f11ce242c0ca8b9e82df38d40b7417387560e7a0b7cd3f02810596174840c82bf2ed45df8bb717662ef45dc8b8f0fba2da45e083b70ede206423685710f62304c0b28bbd0a72058c5e081931772153c18a8059195605bc0ef815e82df2ee42248167883a0e7a0b2c2d703262ee42a783150a72058c02c84490c0e19641a48429120a057e0a98ab082b7064c171415997820c540bc415583f6025a0a9c29710d206e20a8c18b0fc2173a0a7c6950f522f6c36441479df61d720a2cd5d12c22eca0a1cbbd0b8221720a0cd5112d61bd209ec2ef1e9904ae1368248824f299455241239f8202da08cc60f1df5038e05f80e2816702cc45b86a51f99)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c5c6814b166225740da89f91e1e3f2c4e9844f1eba2a2400a4011804e2f045d98003171e06e4019805d024e262c4c488a70a622edc3ee8b6914ca1b3c00886d30696053c065898c8023009c7398d5d0c4a2ecc00181b91c6a07ec5c7803300ba049c4c58989114e1f741c98da11a6e2edc4e58de71bf60fec1098bc1136624c430d8a6516d22c942e28f4918263d641cf801113760d94224816480232ecc013805d000606e40198a6516d22f045c781271316262445387dd182624c45db89b3164a1714365809900fe018c0968fcb1ef6186c7ac8f491c6a357431281fb1ce60e4c4108da11a6e272c6f38dfb07f6084c39a8d930d4a2f2424588b30022067c6ba80b501223ee4009402780ba000c5c78bb3037200cc498861b1eb23d2471a8d5d0c4a07ec73981271316262445387dd072620846d08d37176e272c6f38dfb07f6084c39a8d93178214c44d98a6516d22c942e28c130d4a1b3c5da8d7314c221f447a81210da63dec30780b3073e009c77d89bb000a18341088bc9020e0c847ae848b00c60b945448fb9017e01d2008cf7b054a3d245e08193136614c402e8003176606e40198a650d4a1b3c5c780ed0ad60e7c36581a905a20e1421a842f06de20e424380450efe3c3c09e819b19f6054c07181ab04360042076c5691ef6186c7a48003171e3d64556813d1eba2a2400a4011817e048c0ed801108423f2c042812b02063ee40e640cb957e201431340b79e1e33c40cc4019889e006443a40a197923d7405040b58b8201740018a6516d22ecc2a28ccf163a29fc5408027131618a4397811e811f003c5db40399eba2a2401c8b950029004e00984208023073c45b808f00221082050ca890916005669d88b7012200542104075812202b4210806b83a6021201ccd3b116e024421e8015810a074c0f081b3138d004e1048084802302140ee8fe10366032a001cbc1000e000c0088bb902b22eda008cbc10006149c233805d176600445db803900262edc02e800f0029004e1d5813711fe177c367800f10d22e3c0c98033053a1ad4532870300c600040bc88a7061218bc279830500e2004a01cc2050406160200acce3006500460018bb700220814101858080232edc00181631782149c0c98ce108ce017435a85b100220d7c1d582d7030e0e8409b88ff14ca1cac0be85df0ba2085c3f9801502ee0292008c12f1765000e00180110b2100c65e0819307022f540f7401180062edc5e08203040a13cc60740039782086410f85b5176e00c40018bb9192e0c54224854f05d20fb40b9801f17661b3c5e08bb9062a2e3c0c98add0cf5000e0018031177a2f0402e862317661b3c239846d16d21f745c7814b10b22e343c28583183a0fbc5988b2b142e268c3008ad915da17fc46483010c5e32bc342820c800700c45db805d043e2da41d585b5177a2f045d9872514ca004418a8c3500021b3c31187dd171e064c35a866b061218bc2798caf00e2000c035401180ba2ef4532872500622edc5b48bc117661b3c3ee8b8f0296064c212854f000201d410f85b5178201745db803104322ecc3ee8193084a153c00089410a5a2e3c43486cf075616842e88177007219ac4c783091316200404087a107be07a449d801080eb189c3358b8d1316268c1f7406b8d96009c0508b8f17661b3c1f780750b0500e60bb821f178201745db803104322ecc3ee8193084a153c00089410a5a1b3c5c78add00e21af43d0866b131e262c400808080632edc10f83ab0b6a08645e089b30326003c0188039043e0eac2da8bb7178208640078031032626cc0358481016a1424279815f0126008c01d8d20816b08645db8bc100d611cc0c9853100ba2da45de8069016a207405b40399772325c18a844900b20e0417481671676120448281ef068a0d0401c83b319c902de5e081870a6226cc1d5857d118e102c20785690da60a342e683fc816b05dc5e0806b08e63f2c02e8bbd0d4a3ee410f8bb704323dec30d8f591e9235743128de7084e192c0078e351b4225344e58dfb07f607d40a084591ce6084c39a8d93110222cc0c389b3075615f41fe85430a9a08ac05b83ab0b6a00c40c380b5054a099c1348100816f153c7248365021e06ec0e040a59782064c57c88af04522412035cbb71782003c71a89cb1aba18946f384270c9636846fd83fb03ea05044a68bb30d9e064c298805d043e2da430d8f49177a1a947dc8f5907020b5439286b50bce3c3c0a28fcb0e06392453287dd171e052c6c9810f00d605dc40e862715722adc7bd8881116639cc0928b8d00c2268c0dd860d14122f246ba868f123232a407680b71e4e074c09e8efb03b23d7467d843d1512038c10380a480d72edc5e08219001e064c10f818713660eac2da806b045a13cc0af80930046077c3d08d2115f2102c13e422d981e2eda115c285145a08a62178384843f01745de8ce2843b0ba40a34219976a08645d9886905bd08665db8bbd043a2f04239848108da064c2988bb3176a1b1402e8b690b1e1dbc5dc8a470432269c19084f30c1a287421c815f07660cc40f7421d976e2ef410b4219976a21f467a421797662f041c08bb9176a1b14523853100ba064c35a82d516d229942bc82b900c6343a080cbc1032614c44d983ab0b6a0e14080890508461e8a009c5af07562ecc00186390d9615a405084ff0025) (ReplayFast.packedGroup 6 0x24244868b1116060c4201cc00b176e2f045b480270bbe019c5b4805d00162edc5e08193177e152406780d117b200e2033c9b300ba0a4c03384370082209a033cbbf17820d2c04b4039978214c45e0851b071613ca013c013171e002c5b4805d176e014c5df8c7f025e25d40d78067178202cc5378b6f0a92064c1f7843900821184298879102ae07f418c831709e62ed406788e480272da45db800b00ba29ac5de400b96d2017400580a3171e31fc0238bb5002623a4013887280272dac005861b1e922edc5b48bbf17821524739805d005a38d46fd83f9171e02ec6d08d3718fe011c5da88211ef6014c7ac8fcd16ca2d6c2ef8efb00721be47878d930fa221cc43488910d9e182c3c28783171a202c3fc8e491cbe26bc64089d30b06004c1f78a2512b9028e5488bbc804f2e3c288889080172f047398b6900ba2edc0168e351bf60fe45c780bb1b4234dc63f8047176a27dc6ba8f7b0016014c5b58f591f9a2d945ad812f12ea0e3c6af80b31e1e05146c6816919e202c40d7806714de2dbc696898f07de3bec43c80bf1436274c0ca895d014633ec0c880271792122c00a800e81632f041c7805d008e2ed47ac8fcd177e177c5de80e70d2213c45de84d91f763c3c0238bb513ee357c0168e731aea36340b48cf11782186c05b88811166024404c808503a632a45e489bb032a02fc4c780d3177a170404d8527029a03bc1dc806f044e0f0a04bcbb700ba26dc21b809b18c6025c4e2403980ba26dc5df82f3089231c401c80b1028e05b442b40bf805a38d440587f91c92397c07040bb81f6078c0c68d5e816b2e3c02340b380a62da45df846d08be2c9a04fc61f0c4211745de4097976e2efc2a4847702e206746244093813e025c3cd8e3503f5023629880410361014e5db8b6900a62f045df8473000e0b52040cbcd17e614dc41c405380a62ee45878b1514522da45df8bc1000e01745da8087176e00d46b08a94808b0ffc02282fe80d32ef4164897e80a7014c18a8bc080a72da45df8bc1000e147a019c005006501465df85dd09961aac046402b80ba000c5b988d117661b3c4c187db0d42020418e88a2801b1b3c5d9400597661b3c5e0853101662ee40018a3f00ba2ecc0158b95000a00ac5e08c4d001a0d7a002c0050c7e26042ce831b03d611b45398a6505ea1f545de853305ae170c13189c501c900365e08bb7032600ac6268b950a6202cc5dc8003147e01744688bb316e61f1c3fa82bb10fe00342da8051093a11f419084f307561b441618093144a285c4d180f10f9e0882028c0b317662ee40018a3f172a2f043fa800d10fe1f1c15d867f00ba2dcc62680530a962bb4034855106421b445128a1713461f3c0288bce80a7000c02e8bb911a207b4029402b976e02ec5e08bb7032614c4059805d000602d41128bbd1772000c51f805d11a22f0423382dd005502ee0018bc100ba2e3c11287d3021902d65d982c0816702cc40c8bb681671f4c5c78bb700ba000c5b380bb177a2f0412b815a8153074c10581e0814b07cc25a40a1947e25b434f406b80d6026621e8b950841023e50f83ee809310dc5de8527009101fe61f82f9002101d64438391089d018e020890280932ef42d78ac5031e11ba022c31703e100e6055857f1915003e7ac861b1a2900164ba800f0b3a0012013cbe70f0e02a2008c59d0a7d003e4ba8d7e800b1f5c2c440038006023c0198b8f00ba2da43ee87a7178200445dc8bb70a9e0c541f68449085624c45328109073e01645d985310326077c0ae81531561000e0018033001e2eda001c003171e00145d98869176a1b0c02e86410fba188c0938785131620aa002cbb500222ee45d98bb712d200e45e0801117722edc2a7831507da14c45da8bb30d8a000c4b488f50da615a402e8b691066064c01387dd10fa049c0848b250f4e262416d8b31073e0e1404c800507120ba40fc8b7108f610d421785f7020a016c38e842d01ba1bdc39084af02f61dc45828bf30ffe0d545c483f702c6235c2f0861d0f961c8c15f84ec8073168c019402796122e543b740138c363d6411181bb1792122c22780388023000c7ac8d5d0c4a2f0402e8bb31ce606e45c786cf1c6a00cc0fd87dd1262049c7a4898b1312186c4538bb71bce37ec1c981930a62272c1fd8da11042084c69b87351b26009c7bd80111c92043c0098bc70da6077c1a58875131a3f2c0e382ab0402121c4dd813d0141004e5e08bb300062e3c0dc803300ba049c4c58989114e14c43ee8bb7032626cc5328b69164a2cac59885c518261b3c5c6893102960e7c1c280131df61dfc3048599107228e434781e70c062bb4024401380ba000c5c78bb3037200cc4988b6914ca1f746098127131626244538bc1176e26cc59285c5073e0e1421784350d9602640a586cf171a2cac6f38d5d1c6a0044724810f1ef6009c30d8f591e9218940fd8e73072620846d08d37139637ec1fd82130e6a364c598895d041e004c4dd8045178201742a485d90b9612fc052404597923f2c245801515123d74108844f10ea274c72e8e5f05163c3c14085cd0439004e02e8003171e2ecc0dc80331262186c7ac8f491c6a049c4c58989114e1f741c98e73176e272c6f38d5d1bf60fec109862503f6368469b820f1376208439a8d931ef62f242458bc113662da45328c13164a17141cf80271656)) (q (ReplayFast.packedGroup 6 0x26ca05eca65015a02c4024401f9512007a048c003012a02442e040338dde0b2a008c00305fe27144ec4003806602a4001400180020042016c0010059009e000802680bb000402e407f800201fa05dc00101bd02e60008126816f00040a840b38002045a058c0010fbd02b600081ae815300040e440a580021aa2051c001036d02860008d80813f00046ac409d800232d204cc0010b9d014e0008052812f0004382408d80022c8a025c001163d01265488002808b2414046403b8326000c04d804103de26cc36540199c6a05bc02589d300320112008cbb9171e00ec03b801080772d9c4b786170b3a012401d811f193e2694050401f9f762ef405680f70152007a048c1630526300c578408982ba351a043cbbd14d600ca042c83b140e1a7c0698114810300cc1b48bbc80ef2ee40c2818b115221cc023cbb9176a0354478804680eb2d2c023c0d511e6011a031cf5906ca06ec0de806280e7125c39140718896291c0e1406f826a04cc040406d9ce63202015c3af00562d0c357406b8526055c43740698312068c0d28b8f0e9d011e5d1804680c722044598215003f007c0008090800f001c019405d801601aa029c00b0e85012e0b48bb680570ebc015403b971e00ea024ca750da9011603a813c806b0c5c5fd402b85b226545d640139c6a004a00fc099010a000200bc32101aa014a000c001178100362c2892a800f046c08e806e800300045da80071766000c0068b8f1302290c3218a0b0dd20b7a003cbb70136001c2da8001176a21f43ee801702fe2e3c02584370756091c517898f1366018a00bc0010dba2ed2003c007002e00cc3ee8001176a081410180b500d1005e5de8033176e0014295400792ea00045da8bb7000e005c2c882050406338c5df854902fe2e3c04f8665064228a45dc4017800e044c6718bbe8003000440c8bb6800321cc01a800700021f745db81930d9e2e3c04d8087075616d44db8437013a1e8435c82ff064608dc1c28071003e168400b84f1016a2b741ed83e5009a0442000c03507562edc2da87dd17722ecc02e8003006600345c78001029628fc61780b1130200ac5c683010be6268c31440359772011401a83aa808b04bc5d94035886e2edc04389750fba2ee40058007171e04bc01a8bb7010e026c0228bb7000e119c16e80a4808b26dc022897b0a4e0b5c5df841119c6012403984f2806b2ef46718097166e11745df88cd0ba6152407f8a6f16de26dc14c81ad006a01b417f84f3173e26f4044893505e21aac4a08283067e028c1a880f9039606fc04a80768163001c0c9803481470d342c5403f977600fa04ec3b5050d019602d80b8807f2ef40328409007d025e5368d12811b0a4c0c986d301b5017e5da8d7513ee017a045cbb90a9e205a035c8df03a9016600a87a7079d014e18a8bb8807f149c037401383ea004a01dc98b0fce2c72018cda1028500b60058778804f1f740058975171e037a00fc5310715003e5db8005001e2f02002c02d0009003e2a78b8f001e2ed402c87dd0046007c0058031001e2ed401d809b171e003c3ee800b002a009a018cbb300ba000c0198193002a1f7c003803f0062077c298820505462ac201fc6cf171e2b740e8403b86962efa013c54f176a008c00f801b052605740c9803b0489003e00780270066000c5e08bb30d8621f43ee800b171e064c3ef8015000e00fc5138205006100fe22b82de804f1f74016809b10fa2e3c36e804b0016003c00a8027007e05744878b88807f1f745c78046802b17040458108801f003c5df85550fba002c5c780530fba21f402e8b8f0dba012c5df816d0aaa00542368593018203145e080b5011900563ee887d171e1b740258bbf178205fc0078b8f0fba15ac6238015177a17642e583af00ba00b404d816d004e02d4360865702ba14bc29280c901ea00fa029cbbf132e174c23680df10622ef2025c29710a500fe2188732804f02f401f401581ce2f02007cbbf05e601740168bbf02da155407c87bf171e11b404d87dd00160424063829705bd002e5b48c7f16d62efc7e6805d1eb2014c0058f11012e3dec04e8e73171e028c5de8fb916123d2430d8bb71bf600b42d58e35176a35cc1fc80b503c6379c6d0882113962cfc69b8213109a01846c981bb11022f2465488b7001e006c00f8d3503b601aa007cb691f9a028c7dc8f7b16d6025c5c78053177a2c2430d8f591e92002c02e8bb7005a38d47398dfb07f22efc04e85ab1ae6078c4108da11a6e21346c988811e2231fc5da80b51396379c59f821300c206ec5e48ca9116e0b7c5dc855505e62d945ad85df178200540488027001e02640258075010a074c7ee8fdf0e4e03642738ad30e76206c6af887510da18443c4886a81472edc04e8b6905ca2efa025c44b020a28c44f9804b138a27ea04ec00b17720c545e040979782002c5dc8b6908da2efc2a383151731019e21b82d1070a1eb4199403f8186091201ccb8f0dba145a013cbbf0a9211dc04e40139c6a354401f814080172dac013861b1e923dec0098b8f1ce62da402e8bb7005a38d46fd83f900160e4c6d08d371042272c6f380531eb23f345df8bc100722ed46b9887d0dba291c59f82130e6a364c535846113663ee444080671df6083c0dd8bc9002a32a400788b70422024404c808503a6036468281210ef6357a033c5170f56) (ReplayFast.packedGroup 5 0x2f0463a8531000a06840208839086e021c14b808908c20a9c34d8905047a002c05d809d075e09942df806f078d006e00b80271779005e001801117722f045c7852714d62474016802f12ea023c01a803d0006006c4ba8b8f178217e43da8567002e03aa01ac003005e2e3c0088bb912ea023c016800500122f0422f801d07de28640288b8f12ea00445dc8bc10f6a00240128bb50016009c01a803e80a3002c61080358b8a0232017ca91000500b6001800514d62f041e0800908be149c0088549003a00b40018436805b00b401b8043007a035c12781ff09e607dc5488bc108be000c5e08b8f177225d41f78a19004a2ed40ba854900a201dc05b80b3159a327c1a7805b00e100b60018b8f14d62f041e0801117722a444ba83ef143200d42c280751769008e2ee80088023000c004801d1782004423089b302ba0c0c01185dd0835008e001801d000a2f04008806b0012021c18a8531032610dc230815d13660c0c04a829300820fac24e8475001a2ed43368b8f128a1a6c377802500ae23ac3d54011800602d42d64009803a2f04004802d001e0c0c0458003003a2efc01180090b5a2f04008802f0dba291c5c786d90f56188c2c1402f805a10dc0178302805b000c5df8023171e029421b809b0822002c02c401180062efc0118bc1171e029421b809b08c226cc0ae856900160162004cbbf004629945c780090b8a00b2004c003003a00245e08bbf004602c45c780a5086e026c00883af1316262411b839f025200ec4be80ef02d602d4019404b90b21dda019cbb50cd61dda008cb8f177e02e40114009977e008c5dc8b8f14ca00245c785c5005900260198003171e2efc01180a5086e02c4002809b146a0b645328011176a291c5e086dd00d2002413583af131600ec35f897d004a05ac2e3803915be09144ad80728067002c05d4011800600145c78bc1136e00442e2802c8023000c21b809b146a00cc16581390021008e0018bbf003a00145c78bc1177a29ac2e08023071e011c4db804b1ab6019c001852702c22e3c2e080bd09361ea403d81ff019e02bc1ce80490142356a025cbbd178202040254067859a1bba025c00501220c0a011c00315222ef200ec003178200740568bc10a9205d40618067000617740258436803b2efc0628067177a149c1e082d3018e000c00e8067177a29ac0628b8f015a027c2e2802317820e3c023809b0ad226dc4e283d4818f0124533807b0292127a062c003086d02b600184370181019e0018b8f014a2994033404b80062e3c265813b08da02b402585c501360f240a4810b0f7d030e010801d177a0b4c0cb40c1875e25d41c240bf923a))) (q (q (ReplayFast.packedGroup 4 0xc0028e35001239245c78001009225d45e08a6b071e2ee43da8d5f03fa017c4d7862503f6368401380e70fba002c04b846d177e02342e28527176a001c19084d901863f340498f7b1f760a141818d51015611640798085133601b403140119792007a000c00317821f745c78981014601ec2e080010642046418a831b176a2ee406986cf00fe16345df8439052600fa000c003178229ac00880011522000a000c38f000100461728bbe80131f740018bc100221b745da89b70012006c00b8a950ddd006e00186dd176a2f041d786df077a0c2c0c04017971e005c0018023001205d400886dd176a0a9403c8bc1003a117c36e8bb50dc21b8c0698b8f1782026402a89bf009a03f200bcbbd001602ea008c0030526000c0088bb9001205d45e08549171e005c5de801b013610dc01081ff152a1bbc6b08307136e00dc5da8a47004a1eac01c860f1316160c48680e911be00a41eb81d7073609d448a802a8043000c00d8437000a026c00b8bbd004600240ba801d171e2f04010800b01760ebc4c58989005a000c5e08b8f007a26cc05a8032805b1ab4098826702120054236807c804300245c78bc1017e000c5c78bc1054a0e6c1b88bb503420a5c4228c750a62010441c81c511d610dc0168021018207f43d58828805b000c1cd8b8f06e2) (ReplayFast.packedGroup 3 0x160008bbd004e1f740058b8f01760ebc0548bc1002a00ec00380030fba002c5c78001177a02ec4c4898b000a0ebc0138bc10152005401d897d0c461b7c0b58a6500a6026c21b823715ba012c094800f1772327c0018437046e026c021812900ca0d3a003c0b51769000600180090fba002c72480051c6a2e3c5e08a6b00023d640248975071e009c04b808d17723c3c7dd8b33165a1ed47bd8d5f0c4a07ec00380b714e6052c03b8047193e013c5b78d2d1ce627dc5078d7500be0fbc6fd813f1df600c433e8da1133626742288019034e004c0308f6b02aa3d740de84530021001e5df82e5000201245e080270102)) (q (ReplayFast.packedGroup 2 0x2ec01380a9075e262c056809b086e00145df8a95001200045de8007171e1f7400580bb1312262c4be889110e62ed2004c46100d626cc01d853100820a4c0c98a5702ba08bc2e281090b7616fc022883909a615a4006805d08da07945da8307076e0bfc5dc80a7148e194442080cd0306020a003c7dd0169) (ReplayFast.packedGroup 0 0x2edc0018b8f1782002c3ee8001177a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800000008804000000000000000000004a020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800000008804000000000000000000004a020000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800000008804000000000000000000004a020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 85, 87, 90, 174, 183, 187, 219, 234, 243] 0x804000800000008804000000000000000000004a020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1538f6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x10f1ab) (leaf 0x15369f53c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2bd)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x6604c)) (.fork (leaf 0x1ce2a453887) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1161fb)) (.fork (leaf 0x1422744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0x11b886))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b46686d)) (.fork (leaf 0x13623c4688b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235469895)) (.fork (leaf 0xe21a428831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ae32463887)) (.fork (leaf 0xee19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10817b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213424845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1c21842e859) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x10e1f5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x9a11406805)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc216424819) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x181efc2a8)) (leaf 0x1822e454899)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131d1)) (.fork (leaf 0xe21bc34831) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c62ac51883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23d46c879)) (.fork (leaf 0x1722844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1e43b867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1722a452829) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x10b13d) (leaf 0x2023f47a87d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718c5)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1722d44c895)) (.fork (leaf 0x1161b3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x158880)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1be1842f85b) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4e01c)) (.fork (leaf 0x15a29442825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822e450841)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13a2644a885) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c23045089d) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d2394648a9)) (.fork (leaf 0x12a23442805) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1842e85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3185309611021c41006) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc36869) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ca32462885)) (.fork (leaf 0xda19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x14226410819)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1be1fc2f84f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23a468871)) (.fork (leaf 0x1422444788d) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7c078)) (.fork (leaf 0x1722c4548a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61b435863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722a44c889)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x15787e)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10915d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x103133) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15626c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023e4788e1)) (.fork (leaf 0x16a2b452885) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x19231c43847)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf21a42c849)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f841)) (.fork (leaf 0x1c21842c821) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1181f5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21dc34859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1f43886d) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1822844e899) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14621c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1847012aa)) (leaf 0x3703e0600b916c2d04c038)) (.fork (leaf 0xfa1842e84d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15222442809) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b434851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c31827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e45c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c68861)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0x1c21842f859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23644c859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10a20c02803)) (.fork (leaf 0x1722c454829) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3346584d)) (.fork (leaf 0xd618c2582b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722d4548a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 60 5 (by decide))⟩,(low h 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f84f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a27446885) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462849)) (.fork (leaf 0x1d21e438869) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10d1fb)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x20230450841)) (.fork (leaf 0x1c619c32863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x3105208c11021441004) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x119802)) (.fork (leaf 0x1ee2dc53837) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x18e23c43883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc37867) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x117195) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x16e25c1b817)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x63e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x114a27)) (.fork (leaf 0x15e27c4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x73)) (.fork (leaf 0x1ce2a453827) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x10a169) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a2544681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a25446885)) (.fork (leaf 0x1762dc59893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(finish h)⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13623c45883) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e21c428831) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x2023f4788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce32463887)) (.fork (leaf 0xce18c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x19231c24847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5c841)) (.fork (leaf 0xc216428821) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1141f5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc3a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e21c07807)) (.fork (leaf 0x1762bc568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c23045089f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12621441803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15587a)) (leaf 0x1f23045c899)) (.fork (leaf 0xfa1842e855) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2c851) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c899)) (.fork (leaf 0xfe1e43b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1722c454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1a23346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x14227c4d88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1f23645c899)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be1842f857) (leaf 0x11c888))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1e43a855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5a034)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d2344648c5)) (.fork (leaf 0xf21c434849) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11519b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fa1f43683d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822c456831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d62b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1c437867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x180efa2a8)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1742d84d) (leaf 0x11a884))) (.fork (.fork (leaf 0x102131) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19222443885) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e238468851)) (.fork (leaf 0x1e21c43786d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a31442845)) (.fork (leaf 0xea19431825) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23d474879)) (.fork (leaf 0x1722644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14224447889) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235464899)) (.fork (leaf 0x10a175) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22e4548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10313d) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x18c7112ae)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f85b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x10b133) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1288a0))) (.fork (.fork (leaf 0x109145) (leaf 0x10e201)) (.fork (leaf 0x16a2b452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43683d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc21742884d)) (.fork (leaf 0x1622b454891) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0x380400610b816028020) (leaf 0xc458123c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13a25449885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1422744c821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1d239c648a9)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ea2d452835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1857032aa)) (leaf 0x1171b9)) (.fork (leaf 0xfa1842e81d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19e32463847)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23645c879)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c50861)) (.fork (leaf 0x102a03) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1141bf)) (.fork (leaf 0x1c21842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1a62cc4a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x9211404805)) (.fork (leaf 0x1722a444829) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1822e4588a9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2344280d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1d21c434849) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1d638c35863)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1322540c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1c43784f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e22443883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb0559232)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x17d6f32a6)) (leaf 0x1722dc54899)) (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e23c43883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32462845)) (.fork (leaf 0xea1a432863) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc748b9)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13225c0c817)) (.fork (leaf 0x1131ab) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2bf)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e23c4580f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x70060)) (.fork (leaf 0x15229c43827) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x107169) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744681d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x19231444885)) (.fork (leaf 0x1762dc598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x188709610)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c434831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a2a452825) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae32463847)) (.fork (leaf 0xee19c31827) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1c21842e821) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1f5)) (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc3a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x6a0940a805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(prev h 61 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x181efc5f6)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19224444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1e21c437869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xde1a433863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d45c879)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe218428849) (leaf 0x15229c14827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea654a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1c236464859)) (.fork (leaf 0xfe1e43b857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x15229444829) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3182b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1822e450899)) (.fork (leaf 0x1722d459895) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 59 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x158900)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f857) (leaf 0x11c808))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1e2304588ad) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045c841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f21e434859) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1c43786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023fc708df)) (.fork (leaf 0x1722dc59837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1548f8)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19231442845)) (.fork (leaf 0xea19431845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a22444788d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f07e)) (.fork (leaf 0x1722a453889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1d232454889)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1578fe)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x108133) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x128820))) (.fork (.fork (leaf 0x107145) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x20238450861)) (.fork (leaf 0xfa1d43685d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1c218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43b869) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16a2944a835) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x184f022aa)) (leaf 0x1101b9)) (.fork (leaf 0xc21742681d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1922a448889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434831) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc788e1)) (.fork (leaf 0x15a29451885) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a45c879)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8a1)) (.fork (leaf 0x10117b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfa1d41e835)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1101bf)) (.fork (leaf 0xc217c28821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f236464899)) (.fork (leaf 0x1ee1e43b837) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x3205404805)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ea2d459895) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x2b7)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x43)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d234464849)) (.fork (leaf 0xe21a424829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6785f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1c437867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x119882)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x18e29c47887) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1aa32462885)) (.fork (leaf 0xea1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x13225c49887) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc216410819)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1be1fc2f857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23b468871)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf3)) (.fork (leaf 0x1722a4538a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0x2023f47d87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x1762cc51893) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x188f0a612)) (leaf 0x1762cc5589b)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f4708c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce32463847)) (.fork (leaf 0xf21c434867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238468861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe21a428849)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1822fc50841)) (.fork (leaf 0x1c21842c851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f21e43b875) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb21240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744c891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14621441803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1736df5bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 61 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1558fa)) (leaf 0x1f22e454899)) (.fork (leaf 0xc21742a81d) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1151c5)) (.fork (leaf 0xd219c31847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c688a1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2c821) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23846c859)) (.fork (leaf 0xf21dc33837) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22e4588a9) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61ac3182b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622b4548a5)) (.fork (leaf 0x1722d459835) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f84f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1e43a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xf21c434829) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x11719b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20230458841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3205c0a813)) (.fork (leaf 0x1d62b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c230450899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1922a444887) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xe21bc34851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c62cc558a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462885)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1151df)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc217c2e859) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8c9)) (.fork (leaf 0x10c175) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0xf61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1422744c895)) (.fork (leaf 0x1141b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x18c711620)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1131c7)) (.fork (leaf 0xf21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe21b42884d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0x380400610bc16028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xf21d434859) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12223c0880f)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18a25442883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(prev h 62 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x15687c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2a452885) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c236468861)) (.fork (leaf 0x104a07) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x820fc1e83b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x118a2f)) (.fork (leaf 0x1c21842f821) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a626c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11221404805)) (.fork (leaf 0x1d22e454829) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be1842f81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x64048)) (.fork (leaf 0x16e2a453827) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1141fb)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf21d434865)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1c43782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f418821) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1141a1) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63b4758e3)) (.fork (leaf 0x12e23c44887) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3e1648c9a806700cc167c2b3191500ce1658033806631ea165c2c705970b2c63542c7858e0b3e1668c54858f0ac4163c2c718850ac615782b18562309a157cc1f055f098c610411b8236333a009c013055f0b24157c2b3055f00cc157c2cb055f0b34157c2c7055f338c157cce5055f333c157c027055f331c157c0e5055f32b4157cc9b055f322c157cc7b055f31ac157cc55055f310408dcc3302372da461a40e5999e039664f80e596fa3282013cccf004f32d4013cb83196d004e01380138596004e01980138592004e1598013859a004e15880139996004e6668013996a004e65b80138236004e62a801398d6004e63d80139916004e64d8013995a004e6578013993e004e64c80139912004e63c801398ce004e62980138026039661380e5987a03960728c328027307c009c0131841046e163811b8562046e620811b9886046e61a811b984e046e08d8c20804f0abc013c2c9004f0acc013c033004f0b2c013c2cd004f0b1c013c2b1004f0ab4013ccb1004f32cc013cc9f004f326c013cc8b004f31ec013cc69004f31ac013cc5d004f3154013cc41004f310c013cc33004f30a4013c027059f302c60842cb859a0b2e1658c56859b312c166c26518990abe16482af855e3272164cc8f0593000c64842af85660abe1578c8c856731fc159c26b19010abe01982af855e31f2019c2cf00670b2c019cc6d006731bc019cc5d0067315c019cc4b006700cc62642af855e0ace1678c70855f0acc157c2af18b50ace16482b385663122164c2cd05930b2461842cd85a20b361668c1c85a3410c168d04118110b3e15782cf85963162157c2b3055f0abc62342b385920ace1598c2e85930b34164c2c918350b3682082cda07e301a165c2af05970b1c62242af85660abe1578c2c85670b24159c2b318310b2681f82c9a07a3012163c2af058f0ac461542af85660abe1578c16856740f4159d03b18050ac615782b1855a3052157d03b055f40e460042ada0720ab681b8bfe854b0a947f942ab854a3fc2153cfef054b2d147f6400b80163a82151c00b1d3d0a860058e9c853f002c74d429d80163a6214bce9700172cec74a40098012002e5de800a85170024145cbbb0015001e00480079772002a002c005000f2ed40034289800a0a265d98006850b0014142cbb1000d09de00482779722002a001c00500072de400340018002000e5ba800284e70004139cb73000509b6000826d96e2000a135c00104d72dbc0014265800209965b5800284c70004131cb65000509865a38261967a2d5a12fcb4504bf2cec5aa425d967a09765a38b5284b72cec12dcb4516a10966503800a84af280c00542559402002a128c9ff0015093e4f1800a849b2784005424193be002a11fc9dd001508f64ed800a84772764005423993ae002a11bc9d5001508d64e8800a845b273c005422b939a002a114c9cb0015089e4e4800a844b002c112c9c50011087e005821f9386002210ec00b043b2704004421b8016086e4df80088433002c10cc9bd0011085e0058217937600220fec969000d07ee4b3800683f3258c00341f792be001a0fac937000d07ce499800683e324c400341ef925e001a0f6c92d000d07ae495800683d3249c00341e7924a001a0f2c923000d078648f800683bf001c0efc91d0009077600381dd923600120ebc00703af246400241d5800e075648b8004839f001c0e7c9150009072600381c9922600120e2c8f50005070e4798002837b23c400141b791da000a0dac8eb000506ce47480028357239c00141a98f4a000a0d3c7a30005068e3d08002833b1e7c001419b8e26002a0ccc7110015065e387800a832b1c3400541918e16002a0bfc709001505e6382800a82ef1c0c00541758e02002a0b9c6db000505c636c800282df1b5c001416d8daa000a0b5c667000d05a6332800682c3198c003415f8cc2001a0adc65f000d054e32e8006829f196c003414d8cb2001a0a4c6530005051e3288002828b193400141438c96000a0a0c649000504fe001813f8c8e000209dc0030277190c00041398c52000a09bc627000504d631080028267181c001412f8c0a000a095c6030005046e2ff800282271364004411189a60022086c4d10011042e267800881fb133400440f98996002207bc4c9001103ce251800881e3127c00440ef89360022076c4990011039e24b800881b7125400440cd89260022065c48f00110316242800881630024058c4810015029e00480a788fe002a052c009014b11ec00540a38012028e23c800a81431004002409f87fe001204ec3fd0009026e1fc800481330fd4002409787e6001204ac3f10009024e1e3800481230f14002408f87860012046c3c10009022e1de800481130ecc002408787620012040c3af000901fe002807f874a001a03cc00500f30e8c0034077800a01de1d0800680eb001403ac39f000d01ce0028073873a001a038c00500e30e6c003406f86fa0002036c37b000101ae0fb800080d307d4000406783e20002032c1750011017e0b8800880bb05bc004405b82d20022028c1450001013e05280048097028c0024049813e0012023c09d0009011604d8004808702640024041812e001201fc093000100f60488000807701e4000403380de0002012c06d0001006e0358000802701240004011808e0002006c03d0001) (ReplayFast.packedGroup 6 0x285c246c7b30f250fb61f68b3e89171efc245c7b9050500d6597803596c200d601a8b2e88f711ec7a8448988f63d3a23cc4791f61121e23c8fb2890b11ec7a9448388f63d52240c4791f6911fe598847d8d461b2a23dcf4b08f70a247a644799f5a11e61458fae88df0b7413d43f58ee20fd222dc2dd08b50ffe1ff8f6888d70ffc7b3446987fe3daa232c3ff1ed910f67bc843d887a3dea22ecfd508bb14047eb445b8aaa09ea22bcb3108af1b1c22bc6cb08af07a422bc14d04b9115659884558876115612e84558d3a1b22227c6f5089f1bac083444b800e1242224c4f5089313b412f4441906e2cda21dc66f087719f412e4429850a10a629a83b6884f2ccc213c793084f1e6c213c25507e90d061a08b3e824b1a94092c125166d109659884258dd61b2a211c52f08472e54295441d91fe26b2208c6ab08231abc12e44039666100e3c984038f36100e12a8403943a098219ecb3f067b0cf4201cba706810f461ed83d187a2096a200c3d708030f3412d43ff9ec60ffe0028f6487fb14fc1fdca5d16690fe650f8ad687ef2c241fbcb0707ef069c1fbc1c5169d0fd63b48260810f0104043c3ef010f021c23643f381e2097a1f8c63911c1016602c83f18c322cba1f7c0e507df11b41f7c08f07df025412d43c994420f262758b40878f11cc1e3cbad01c90f1629683c5975e14a21e1c96d04b90f0639e8260877f27ac1dfc9ef04c10ef61848b9e87772d0c1ddc96d13650ee648583b987322d0a1dacb43076b11b41dac41d076b10641dacb31076718fc5a043b18a6e0ec629f8ade875f26bc5a143ad8e420eb638b82608757255c1d5c9550757253c1d5c0ff0757018459f43a98516097a1d3d03520890b8e1718f24874b0b8c79143a385c63c821d0c2e31e3d0e7e1718f1c85b70b6c6ec439d85b6375a1cdc2db1ba90e3e16d8dd2871b0b6c6e8438585b6373a009c0131ac9049e0938d4e8707049c6a64381824e352a1bfc1271a910df60938d4685970b2c693437b859634921bcc2cb1a450dde1658d2086cf0b2c68f4033806634521b2c0331a250b1e1638cf686c30b1c67a42b1856233021afc2b1197d03060608ca486b7030465142c9859232521abc2c919250ace1598c84869f0acc641412d825a31d2094c12918c50d0e0948c60859b0b34628433f859a313a157c2af18490cee1578c22855b0ab46094337855a304219ad03717f90cbe5a38a5e86572cf44674329967a224a193cb470f950c7e5a387c886332cec193403980722cba187c7b9061f1efc140430d85a60a02185c90716850c1e39983078e760982182cb39057d0bf606b82fd816e0bf61e9810485f72cdc17dc6a305f72aac41942f9967a0be659782f996820be6192889085eb286c17ac4b905e31d84177c73905df1d1413042ed967e0bb648182ed921a0bb65a082eb862a0ce2174caa515b50b9e27982e789f6097a171cf1905c7000478d42db9b960b6e1398dcc81cb11bc5a14033858e00ce67d803380660392163c2b1058f0b1c16d4033858e00ce0198cc885630304158c2b1194d0b1e15882c7858e32aa060cc9f0183328405dc0bb01832cc4060c67b0183030459742db998a0b6e66d82db99ba0b6e0138cbe85630ac416dc2c9192d0ac615882db8566321a158c12d05630ac463b412d825204b60968c6482533174094cc5f010b0214094cb31025319045994085810a04a659781298c7a2cca009c1270027004c6a841279a86049e13b8d448027004c093c033024f0b1c093cd3f024f34ac093c2d5024f049c094ccdf0253331c094ccc9025332d4094cca90253038c64f41278596049e0098127825a049e15881278566049e16381278592049e69f812785aa049e6a081279a4e049e16881279a26049e67c81278252049e632812798ee049e09382db990e0b6e64b8caa85ab34b416acd2b05ab2e2466742d19a5a0b4669582d19a020b465c78d02824f04b4093c2b1024f0acc093c2c9024f34b4093cd2b024f33e4093ccfb024f339c093cce9024f336c093ccc5024f04a4093cc65024f31dc093cc87024f325c093cca7024f327c093cca1024f049c168c6b9166104a6674812999ce04a669681299a5604a662e812998be04a609482d18d762cc2009c2cb0027004c69442cb9a360b2e1368d1c8027004c165c2c7059700cc165cd1705973464165cd010597340c165c2cb05a332a4168ccc905a30394168ccf9059f339c167cb8b19d103960728cde8597340c165cd010597327c165cb81194100ce1638033806632ba163c2c705970b2464c42c7858e0b2e1598c88858f0ac4163c2cb18f1004e0968012856304b4158c2c718cd04b609682b1859a314a096c2b1025b0abc096c2ad025b30f4096cc3f025b30cc096cc35025b3094096cc11025b302c096cb5f1819004e009812d858e04b6165812d806604b6164812d856604b667f812d81ca04b666f812d99fa04b6674812d99ce04b6633812d98f204b6644812d993204b6657812d999204b6654812d995604b664f812d994204b664b812d990e04b663b812d98ca04b662e812d98be04b609682cf8d7a2cc2072c03301cb0ac4072c2cd01cb0b1c072c2cb01cb0acc072c2c901cb009c072c0e5059f046c167ccad059f30f4167ccc7059f314c167cce1059f319c167ccc3059f31e4167cca9059f322464c40338066)) (q (ReplayFast.packedGroup 6 0xe2c293466791c22d02332c0bd0cc7015c07f4661920e292a32fc9f10cbf27b4130465d80b2197630b865d815a2cba32dc0cf0cb7035c12d4659850a24a232bcb3f0caf0fa4175c38905d7015c175465385a6194e59b8aa48ca30254328c09b0a49193e169864f966e0ba2326ca330c9b28d45a7464b969219262aa857a8c8f08fc2c54645901a2cd2321cb430c871064320c38b08d918f63dc84dc855b0ab461c45838b06377a31ac5831bc118b62c18de28c5738dc71d46299c6e38f2313ce371c71189672f8e628c47397c73246219cbe398216bc2d71ce5186616b8e748c230b5c73845818b023d12305c5811e85181e7b78f728c0b3dbc7b845798af23e9a301c5791f5115de2bb8fba8c0315dc7de45738ae63f122ffc5731f8d15b62b68ff88bfb15b47fd4137826e400a2fdc137200915c62b890188bef15c480d45f58b0637922f9c5831bcd17c671b8e3e8bdf38dc72045eb9c6e390a2f2ce5f1ccd178672f8e688bbf397c73545dd85ae39da2edc2d71cf117662c08f468ba716047a445cd9ede3dd22e4cf6f1eed171e2bc8faa8b8b15dc7df45c38ae63f222e0c5831bd116fe16b8e7a8b7b15c480e4033806635822ddc56d1ff916e609b90068027004c6be45b58f6616d63da85268b5f1ddc2d7c76d04c116a60be85a9830a097a2d3c38b08ed16961dc85888b470f9c2d1cbf10b47105c2cd45a18176168633b85a181fe168602a8b2e83df07ac0f7c1ef160d15ee2bd8b4887cf254c1f3c3e71685167e30b859f8c3e167e597859f816a03fa2cdc575169116664078b348b2b08fc1304593847e164e0ca82608b23030c12d458f9686163e4d8858d8d8e1636365858d83f210ea2c5c17f04c116265a1858982ca11b22c3c6a30881161612b826088e31384238c5bf16150d960a9844082bf056c0afc15f08810d2e599834b8e3e0d2e31b8128868b1a741a2c6a304b90cde2fb8b2e85ab1b3416ac6c705ab05cc24e42d188e22d0a166cb1315b50b2e29282af868a0abe1a58b4c82531e4c59941279666049e3b48798822f045c12d411b8236335a009c0130067049c019c2af00670ac4019c0c100670b24019c2b3006704b4019c12900670b34019c2ad006730e4019cc33006700cc165cd3b059734ac165c35f059703a465a42af855e0b2e16382cb80660b2e69d82cb85aa335a157c033055f34f4157c37b055f34ec157c2d11a1d046e08d82af804e0abe1af8cd88237046c157c2ad055f30e4157c2cd055f04a4157c12d055f0acc157c2c9055f0304157c02719750ab615782ad855a0b2e19a82cb97f60b2e5fc82cb866e0b2e60582cb96b23032019c2cb006700cc1b2c36106cb33a41b2cce706cb0d942c2cd010b0b2e2c68145839666160e6ee85838f62376a16bc58505af2cdc16bc58305af2ce416bce6f05af0b5c73645859cde161642b8e6c8b0739bc2c1c2e51cd9160679f8581850a3d022bccfa30af3001c7d245779f7215de20b8fb68ae73f042b9c0091f8515c680b8571954e40522b6cff50adb15b42b8cb490ae30ff47fb456d9fea15b65298ff6826f3ffc09bc4e1200104ae09b812b82562d3a2b5ca6d16111586751856191063a922afceb70abf3ae42afc8a90abf22745a7455d81a6157606a8b4c8ab70ae42adcb370ab71dc45994551969215461f285768a9f14ac2a7c0cd0a4d12f606483b68973359c25cc73f1ad1105e25c8417897a105e5a4841793f22cfa205c40b082f105c12d454d8be62cba2a5c4e11611152616681288a8f2d242a3c3e50af515167518545911a3a922a0c8e5168114ce29f85338a6e2b72294c907135914965a0852586da14965b0837289d32104274c20f166d0ece27383b389d20ece1d987928a3f10b428fc43304b514660b28517815a145e200851589c6145606b81008a272d0c289c8fb0a2725e44d844e389b2138e07f84e396ee138a286c5550aed0b96172850d90862cda056c0cf015b02b4083450b9672142e16e83088a132264284c8a10941141e4a18507929a0972282cb250a0b285456b411f823e1416092825a86d32d0c1b4c9b106d307ac4d64025968200961b48025804a0dca281cb2f0a0717ec281cbc30be914061b48b4089ff0f945a444fd835a097a27dc6d1166113d61ee825a89db2d24276c0d709db033c276c25b09db14d4276c3dd0af513ae05684e3817e096a239c4731685138653884e18ab62d2226ec27f09bb1efc26ec223166d136608084d996b6041226bc57b09af2efc2bb44d58aee2d22269c71d166501060228041808209fa268cb33099f1c743c944cd943e2cca265cb4109970c841b4436b96820dae1b584cb975a0dba264c945099324ec12e40b9966202e636680b9978a1b2a055c0b9015702ac12d44c7843e131e10b84a2898b0b74262c2d3098b0b7c262cb37098b2a9458444c3954a130e42084c3962a2c2219cc339167d130659984c19662130624e84c1969e130636484c182721e52256ca2b095b289413044ab935a2d0a252c4e7094b13ac17444a39476128e520826089431a5c250c6a1169d127e598849f8876127e12e849f8d3a1b321e0c73507811276317849d8c662d3a24dcb33093718fc24cca1f0f25125e48384979216149a24acb43092b26b424acbf31369124e59784938c72124e44085f289230e24293448f8ee220e2246cb33091b) (q (ReplayFast.packedGroup 6 0xdfe156837e86ef0ab41bb447b855a11ea240c2ad09010ac615682b08e730ab439c435f855a0d7a3bac85f14d11d9e42f88d28ec7264444b46b593221ad23aeca4512211d4e52288d08e8f291444a473f948a1e0a2cecabd14c5113655e8780865b113419642c795761f320d8c59d0361046e08d82c68e77046c678473982361cea1afc35f0e711cd61af873488f711ec6764481890233b2060c0c119d91cee23d8cf28e7312046794735818233ca158c0c10561181e30390268b7b16f481247158c0e4092152cfdf05491c4e7ee82a48c0b3f7c30246199fba181223cc4791fa518063008fd288cb119430c45ff8bfe1862388c4651f0d1c3e2ff8f8685c73c0417145fd9e0217f2386ceff0bf918d67678ee68c5b3b34773462b9d9e3ba2005c00b1d6917960058eb28b9b1794759438f8b9a0e3a2e4c5c9071d17762e685dc8c5317242ee46279c02386a312ce011c390b6e6d682da890b36bc16d4013802636521bdc0131b250d861b0837a858f0b1c242447b88f6334a060c0c119a5120606084808c4740a4816433598160cd2310cc0d06690aae60582aa8c173034155446b88d63f42234c4691f9d0ffe1ff860a8c330ffc7c4461187fe3e0a1cec39d1efd182e1ce8f8487370e6c7be40c1818232ea08dc0c1023511ee060847a8b7b404c2de4607a02216f22fbd00f0bed15c68068570854b3fac15246059fd20a92153cfe7054d180e7f282a6826f3f8c09b44799f3611e2300cf9908f1119679a84648bff3ccc23242e39e2e0b8a2fecf1505c50e9678983a48bf73c441d243a39e1e0e8a2facf0d07450e8678583a08be73c241d0439f9e0e0e7a2f8c5f11de117be2f78ed88be317bc76a45eb8bd63afa2f7c5eb1d7504b60968eaa8bd704b4753400b9d26002a2f2ce9100150a8e74782a28bc33a3415142a19d160a822efce8905410a7e743829e853b177c14e42979d060a72096c12d052d177e0968e84871f39741c745dd9cb60e3a1c6ce590719176e72b838c870b39541c245d99ca60e121bece5106f9174e727837c85af174c16b43679c960b5a096c12d06cd174e0968e4c8b9b38d42f545c99c6617aa2e3ce310bdd171671785ee8b8738b42f845c19c5617c22dfce290c5116ee71386288b7316e4315435b9c4618aa096c12d06b516e6712812d825a38222c1ce0d025b04b46f74581825a37ca16dcdc705b50d5e6e283568af3370c1ab434f9b820d3a2bbcdbf069d0d0e6de83428ae736ec1a1433f8ae60cfa19dcdb7067d04b6096833a8ae736e4096c12d1b3515b66cf812d825a36022a4cd85025b04b46b544899ade04b60968d56890f04b46ad43839a6e0e0a1c0cd3507010dfe243837e859334c41bf412d825a0b22243c12d1a650dee688837a890b343c1bd43799a1a0de2241cd0b06f10dde24183768567341c1bb412d856604b2241cd0905670acc67542b1856633ba08dc2b102350d7e1af811a85670acc668448199aa0ace1598cb888f70acc65e42ad855a15221d3d031074d0cd65fc833485572fec19a42a5854a16e2153c2ab0bf504de1538136854b0a942dd42ab855617f2153c2a70ad911e623c85c288d711ac2ff446988d215ca23cc4790b8911ae235860088d311a42bb447988f61202235c46b090d11a6234847888f73e842e3446b9f3e180a234cf9d0af1119623285c887ff0ffc2e6439d873a181a1cdc39b0c091196241846487ff11ec234439d873a0ffa1cdc39b08d5120e2418f6088f711ec7af439d873a3d721cdc39b1eb5120e2c1848288f71604242439d873a11ea1cdc39b0911160e79e85d28b033cec2ec439d9e7216021cdcf370c150a5e7408296871f177c2df438d8bc2176a1c2c5e50bb90df6311861885af189416b43678c220d9e724862086b7388431342db85b617021abc39d0be50d3e1cd85f486870e3c316433f871a18d219dc583067736d41c242c99a5e0df2096cd0506cd030609680c085670acc1ad412d825a0b22159c33b06ad04b609682b286770d3c19dcc7306770d0c19dcc37067d0cd619d8335866a303a1f1c3e30d030f9c59f4673a05e19ce81883a68b1f163c59842f594160bd21f7c3ef1685197630e865c897b0a1425e45a18ce616822cfc61d0b3d134610484d0810f021c5a142ed920e0bb22bac0bb0d0104ae0ce812a89af15d45a44471954e11c201cc4d7169100d601a8038880b001420240a9800602a203dc26500f5136e00484da82f709dc0bd42a985522cda385c83b166d09ce13987a68e131e6459947078f2a2cca382c79716651b7e43d8b3884db09b436f470390662cda380c835166d0dbe1b78b408dfb15d45a446cd8d9a2cc237bca9f16911bd641c8b368d931b2459846ed93622d0a36ec9b716851b6e4d98b428003000447b46d9800a25aa36bc2770e2919a600186688dab0a2c4f246d3851224e2368c8c1167d18261318608829709b40a546cf918e2cfa003c00713a5094e1298b3486130c2459c457d8afa2d2223ac47516851b2e3cd8b328d8f1b2c59846c58d8e2cc22fcc5f9165d1b0e3f88b34827b04f4598436d86da2d02236c46d16850ede14283b686e70dcc5a0437186e22d0232ac9ad168500de01b8b2e806300c4597426b84d6195235ec8c5167d1ae645f8b3e8d27230c59f468b917a2cfa323c2570c8d19fe59b867f82fe19fe0c888388cf7) (ReplayFast.packedGroup 6 0x282c479c30711e71274479c73711e71d0442148f18d8a23c60a686c691df2cc4477c63711df02e4477c6c511df07e433648ed97b21b0a475c6c511d71b1c475c14d11d707e426448918a9e22462958891895e2242474c5d10af5239e59888e78c6e239e33b86c4892312d424848e5868a1102471c61911c33f5c470c7c91fa91c4676587119dc61c4677d87118bf61c462fe87119e621c4638888e18eee238630088e19d5a23867ca88e1853e238630888e18ba6238679788e18b7623862fa88e19c1e238677b88e19bea238676f88e18ae6238676288e19b42238675c88e19d6e238645387d691a3194c468c2d311a1237e20b88df93ee166a467cb43119f3e2c46748db9e52236e1dc8f26810f021c0804657967e195e25a86568f931f24173487b882621ea462c8c51685236675c88d9974a3ada46bcea311af0c9475248d5868a1b223f5c0590fd7185c3f5c7eb01fd234e67488d38d4a339a26bc5d309af368426bc4d70b751fbe6b487ef90ee359a26bc7ef1c1d111e3b084479536135a222cf79088b3dec222c447088b111412d48d18b2a234633f88d1898a23461268260919f0dc43bb48c9996a232606c8cb6918f3bb4463cbab1dd523164be88c58dc61bb243ccb4110f318ec43c48c39d46230e4458ea491832d0c460c0e11183132436e48bf9dda22fe77588bf86a622fe1a38b4c917b2f84361423b84762c123cdc79b166d08ee11d8b069177156413f48b39ad222ce1778d6686633ae4198c3311d6d1a9e2ac86a781ae1a9e3538100915f199459f48ad8ca62b7244cc67f04c1225e2e988979e5e225e14f88978bea225e75688979df222567608eda8bcf14f418842ab8556179e2f383348e471c8c599489397b61d822d7c3a90b5d033606688918222097a447c3e9167d2236207888d8842096a2cac67f0b292226776888986a23baa441c65b020920e60bf8839832a20e243ac73710eb1d0413046a780b21a9e178827a88df196c237469f8d4e1a7a19cc1870673060c19ccb2f067318dc19cc8750171039e19c80e781ce097a43ecaa515b921ee203825a90f32d0443cc8ff0ccd21de177887780121f2a306c2d70c1b3b84306cefd0c1b17ec306c5830c1b3b74306cef90c191a7e08f869f8d3e21de144825c909f061c427c183109f213c0944875905a1c1a1c8ca1f0723288c1c8cb4107230e4421144bb89761242437c8870cb121ae5528ade86e33de41b8c97f1ef503e607c837090d30214094486782ca2d0a431c0b9165d213642686c690bf2cc442fc0bb10bf02f442fc6c5109f18dc597484d8f1a1c0a3e1c3f50f871f0c37a484b81c22c1a421ca0b1087286c130483d87ea1c02221c44302950d36776834d869a3baa1edc3db062120ee445868a90731c0c41cc6d710731cdc250466d8cda20e633c825c906f06543b048318d3a20c64188344906b20c412e48339ef220ce7bd8833886220ce21a825a8ccf2204333483181c220c65368b06905f2a9456e4825927a20964a38344900f0854403c20f0e051ffe06a87ff81a61ffe157865a89ef194c56e44ef89ee13be277825e8fef04143fbcb67020d1fd60b486cc8fe70b4c59b47f18d4e1fc634f825c8d371a5434d47ef8ae637d23f6cea30fdb0c5c752469b8d362d3a3f5c0bd165d1ed63da8b3286270c4c225477d861a1df613f877d80221df60288b4c8ef31df43bcc77904c11f961c587e5872212aa188c311076d1f7e59887df8c6e1f7e33886c48fbb2d0c3eec0e10db51f5e6cc87d78b5e365a3e6cdeb0f9b088c6f643c39fae0f0e1738fd4833f35a40cfc19f1acd03864b983c281bf038406fc0df04b51f2e0d284fc8f9309dc25147b981de097a3c0c7090f03049c3c0411599d2045608a8ce68f6f07a43dbc25d0f6f053c3dbc1530dad03ce13f80f381e60a0a3d9c1790f6705dc37a47b18e361ec639784ac8f4f2ccc3d3ca0d0f4f1dc438247a5884e2cda3d1c4a70f4712bc12f44d7882e135a3d0cf790f431a1c7bd479f9fae1e7e2518fd4893318ec24c479b84c21e6e3dd879b8ed21bd23cbc2610f2f12b43cb4799943e2b8a3cbca6b16111a1e4c386868f2b024c14147939fae1e4e51b8fd48f130c8c225431b8636112a3c1c8a50f07226c5a747818ee20982343c98304b910fe343825c887310e421fc43f16991dde76587779d8e1dde38687779dc61dde76f87779df61dde77b87778bf618362fa860d9e621836797860d8e221836308860d9f2a18022f8c841166d17be2ac857a825f2cfc097c60d025f1af4097c12f066d17ae1f585eb92ae2d222dfc497072f0e5c59f439f873e3caa2dcced71de9163e76b8eee8b073aa475e42d79d523b0a14bc2d7052d0d9e1b382968b03382c2df435b9c160d6a19dc33b1be10dfe1bf8d9c8adb360c6ce45499b06368a244cd591ad90b266ac8d72855b0ab416442b385660b2214ec5f1053b17bc096c5eb025b04b414ec29d05af0b5c19fc5b9067f160c19fc581067f0cfc243c56d06ff15241bbc37709110da61b4858e86ef121c1bbc37f055b0ac41bb40c1855a030239ac2ad0e69046e156811a8e770ab439d45f1855a17c22f7c2ad0bdd17ae15685ea825b0ab4096429d855a0a7216bc2ad05ad16e615685b88b070ab42c14581855a160219fc2ad067d15b6156856c8a930ab42a44489855a1222243c2ad090d)))) (q (q (ReplayFast.packedGroup 6 0xc1e23283078c222742132c8a71d71079e59881e79436079e50581e7860e079e33f81e79086079e32d81e7849a079e3a081e7849e079e39a81e79602079e02981e7809a079e4c181e79316079e21a81e79312079e4c381e78872079e12d81e7893a079e13281e78006079e5a781e78a0e079e12e81e78dce079e36881e783ce1b1213dc93504f5277e59889df8dd61f7a032c065006909ee5a1827b88da09ee209827b84b609ee1f7827b8ab209ea4eec67504b9274e5a48b0e8867274c219cb430867263c219c4010865274e4e98b42810f2d0c043c059010f185c043cb3f010f0f84043c08701fd1f0e3e1826093b7059428548a7914e3ada4ecc93d13b3251c12e49d7929e275e0b28b4293ab0b7c4eac8650611274e20389d3885a0b424c7cb43131f096c4c7c401131f104c236432996860ca65a083298ca2263a18bcb3f062f2d0418bc3170651235e2ea8b0491ab2cc446ac66d11a91fb646b87ed8fda2cba059c0b304b527467ca8600939f0ad459b49cd8de20c224e5caa51095272659a89c98e52272633b86c293271b244c9c441132702ec4c949c78b66271e1fe8adc8f9b131c3cd43619bd60d866f683618f9a0d863df8b36865b3664196cd9703c71dcc0f1c1e3166d0c66101836083270bbc141418f9116063e017818f8632063e0c78193865a064a4e2c525138b0db44e2c373138b02144e2c54d138b222c5974875966e21d63b08875860e21d648288758d9621d63818875826a21d643a8b4e9387129c4e1c5570af9161611d85858b0a2c124cdc8ff1335123e16f848f8ca6123e169848f8f36123e2478b36938312dc37e49bf9f2a26f630289bd9f2211aa4ddc083027926de7f089b788ba1862003c9f1000f296400349b59d7226d64518eb693671e6c4d9c647136709345804149828605260a4812893632e3418449af943e2d02219c43301c926b634e89ad8d46141a4d0c7b9134314dc56b499b89ce2d024c9c21504a5264615a8991859e2cda4c7c40705a1263631f8b32930313944c0c4af0a4d23f647e8b4e92f70f2429343f380be0fca4bbc47f12ef2cc44bbc66d0d89233e273867a9187015c28a477790262ce239ac0bd02111c8e5368723930e1c465528b068c1b1c8c306c8c30c19187e461861f8e46233a243c723090f230c3bb43ff91860ffe39187108737230c1ff429d91860e6a031c063053b187c14e412d8c3e04b6031812c867f187c19fc063067d0dde03183778c3e121a16dc61f05b7018c1bb401380260b6a242c0130909030603180c08903018c39a447b80c611ea1c1c06309010ac603182b086bf018c1af42c98c3e0b22156c0630559046e08d83828e77018c39d45ff918617fa232c8c308c911e639184788913187c24446018e461802235c72308d511a639184688e1f230c3874611918618421cec8c307390dfe031837f8c3e0dfa14bc063052f187c14b49758c3e35724b8c61f1abd00ce0198d7a92df1c7459a453f8a7e25be270896f9502151a4b5c88706892246448852687d70fac340441d883a2d0a3dcca530f7314fc5a4410b82161ee24b4cbc90fd5259e5a489678a7a259625a859a84d309a4082430d87820c36177830c92c7155c4b1c0f105012586104870890af215c4b0c8410611257e598895f868a1b324aec20312bb0e2c1b0495b8ede256e3b28b4e8b7f105c2dfca490b7d20ee59f883b8c2e20ea1f9c11107e5256659b89598e0225665f18702863712c418d49578be6255e1d0837b918e163a1b0c4b70a4d0b3e5558ada802700cc009c37b002735fc009c013059f359c167cb931ad1046e031811b82360b3e68182cf9a020b3e1678360918f3c0c463c8c71e09230e7ab88c39186255e59f89579eb2255e4ab89598bd62d0a4abcf5712af0f8c7ac48c39eae230e1f38f588e473f34391c3c91f9500ce019861f9aa6187e3918d5480c730d4031c0630c3f2cfc30fc61f1865018e61a806380c630ca009cd7900250d8639d836082f305e438147ed8fda230e4618b3e846f2cdc11bc2371611254e1f484d4925f282c497c843125f0eb4497494d87ba253629e864a924b2d0c492c3e51249252e30b854c92932ea42be4933842624ca06fccb501bf037c65b431d9d460c7618e8ea48897062c2254943821a097a49cc3c112711fe63fc893990ee0a0249bc3e90df924d610982829267033c13f493183b62cda447cb49111f105c447c9ed111f223c37e492f82fe1b2a496c56d06751ce643b827a86bf0d7c39cc0270e7124ae023827e80630c5401842f18e460bc22fcc5f91257053c2a64929968624a61f18924924f2d0c492c41b0c81248e2958923974e14b22dfc5bf0a4d1aae67486ab8d56339a11bcb07046f08dc491c0e112470fd4490c701124305a437a491f82c2247e0b58440923b09dc224491b966e246e1fa86f492330e2c2c4471b94361c6e213871b8e36210a48bc0ef0501234650d88d185be234650588d08f6328ac3d8c7b1084d245618b8b3e8b7f2d0c2dfc5bf0ca9244e0c089138422094a488cb3312231c1c488cbd70e0924364028b4892172d0c485c8fb121725e436e49058f0e24161fa89058ede24163b289058ec224163a08b4e9207054c42649018c6e2406394812886730ce459846ed96861bb6376890197de1b6a47cc65f0ec123de45a88f5916e1d82479ca1b11e7) (ReplayFast.packedGroup 6 0xf84236467f8cfe2d22120c23d048309045844965969225961f489649317361c4c5cd89131735fc4c5c19f09111e5e58b879693132cc44c4c6f10d890e665a18399873211b24b5c08512d7020c4b5c12912d71cbc597496980b20402045c6fd0117022c2be496780da15721fec3fd12cf29442be492d871224b625a852e88cb1c34232cefb08cb17ec232cf3108cb3bdc232c5f508cb3cbc232c465125b3bcc496c5f3125b3cb4496c39b125b11e4496cf9512333e5c48ccf8b123310f41ce48038ca2096a1eac53d07ab0f54401c413097b0c8425e47f399d21fce67387f391a61fce08f8b3687531f5c1d4c32d07511f0e2e987c386fa1f0e72387c386b61f0e21c892c824b33a4092c12519cd0c5e301827b9f22079e2358fda82132cbc084c6210213006430540d1996a03460688cb681e30e044ba4043895e010e29d844a80832854020c7c30083079c020c0410087274c021ca99008721cc021ca1f0087282c021ca1b0087288c021cb4100872c4c021cb4300872574021c38b00870f94021c16500871624021c31700870c24021c305008725a4021c0e50087101c021c20900872cc4021c2b500872cdc021c04301e31a44078c80301e31a34078c7df01e3217c078c6c501e31b34078cb2f01e3196c078c08501e31e44078c6a501e309ec078c10901e30bbc078c2f501e3111c078c76101e314bc078c4d501e314ec078c23301e3197c078c0f10fe702343f9c2770fe7263c3f9c25f0fe702a43f9c10d0fe7007c1b54043966e010e4b480438cb6010a3e1c9d30f87287c3e1cb410f872cfc3e1c6570f870e243e1c3e90f872cbc3e1cb130f872d0c3e1c5890f87106c3e1c7c30fe71a443ef47c3943e1f0e5a087c393a61f0e59f87c396261f0e5a187c387121f0e1f487c38b121f0e0b287c3880e1f0e54c87c380821f0e25a87c38dfa1f0e12487c392ce1f0e32d87f68eb705543adc1670d8d175e3e18b3685b30bd413e41e7942a079e50f81e79682079e58981e79686079e1c581e79446079e0f382d98a4e0bca0f3ca1f03cf2d040f3cb1303cf2d0c0f3c38b03cf274c0f3c3e503cf05940f3c0e503cf175c0f3c58903cf101c0f3c92503cf0c5c0f3c04103cf28540f3ca1f03cf282c0f3ca1b03cf288c0f3c9d303cf0f940f3c16503cf12d40f3cb3f03cf25a40f3c41703cf2d040f3c95d03cf0b7c0f3cac503cf0b640f3c2d303cf196c0f3cb3703cf010c0f3c69103cf1a340f3c7df03cf1b140f3cb2f03cf1e440f3c78f03cf1d840f3c59503cd010e5988043820a010e26c80438176010e0578043965e010e12d80438e3e010e31b80438512010e2a6804392d61b22020ca150083287c020ca0b0083286c020ca230083274c020cac500832d04020cb3500832f64020c80d0083010c020c417008312dc020c4b5008312bc020cb3f00831d6c020c0410fe70b7c3f9c2dd0fe70b4c3f9c79b0fe72cdc3f9cb130fe72d0c3f9c38b0fe70f943f9c1650fe716243f9c0e50fe724943f9c4070fe72cc43f9c65b0fe704143f9c4d90fe704043f9c0bb0fe72cbc3f9c0590fe718dc3f9c54d0fe71b243f9c8870fe70d143f9ca750fe7261c3f9cb010fe71f243f9c5950fe714ac3f9c2090ec101063ad804193a601060218041896a010659f8041896e010659a80418ff60106406804197b201064398041943e01065a0804180821fce2b487f38ab21fce58987f396861fce1c587f382ca1fce2c487f386121fce20387f384121fce32d87f3931e1fce08287f38cba1fce02287f385ea0a0a353c65b04fd01063ad804193a601060218041966a01063fd8041901a01065ec804190e6010650f80419416010650d80419682010602086a786121a9e0b286a796862c4a020c4b70083105c020c20900831484020c2ff00832c4c020cb4300830f94020c6a700831624020c4070083196c020c98f00830104082475b93a61d6e50f875b96821d6e1ee875b862e2c4a032c05b00c90c5e5a1831787160c5e20985888087274c021ca990087287c021cb410087010c18bc3dd062f1bf418bc081062f2c4c18bc9191685010e50a8043943e010e50580439436010e5118043959e010e4e9804380860c5e59a83178ff60c5e406831797b20c5e54c831796820c5e18b875b89aa1d6e1f2875b96862c4a18bc559062f2c4c18bcb43062f257418bc38b062f0f9418bc165062f149c18bc589062f249418bc209062f101c18bcb31062f196c18bc25b062f040418bc105062f136418bc059062f02ec18bc045062f2cbc18bc761062f1b0c18bc637062f0bbc18bc6cb062f1b2418bc283062f209c3f94043966a010e3fd8043901a010e5ec80439532010e5a080438eb6010e3ab80439312010e26a80438ab2010e58980439686010e1c5804382ca010e2c48043924a010e20380438826010e59880438cb6010e12d8043820a010e26c80438006010e05d804380860c5e0228317965e0c5e36183178c6e0c5e47383178d960c5e36483178a9a0c5e0b68317832e0c5e09c8317904e0c5e32f8317863e0c5e3e783178fa20c5e3a383178d6a0c5e18b898b839e1ac24c4c3e513132d0c589444b8646112a4a9c38b168524d625789358a7615f241dc68b107720ec192c325165d068644481a1917e06860d0825e914f227c369467f896a254a21ccd9908731dcc6cb43079e62)) (q (ReplayFast.packedGroup 6 0x29264d48a49817229263638a49909a29265978a49842a29261298a498316292653f8a478c5e291e3c88a478286291e50a8a47872e291e1e48a479692291e4cc8a47934e291e5858a47836e291e3e48a47969e291e4798a478a5e291e20b8a478ec2291e40b8a478c1e291e3328b3e81e73bb4079ceeb01e72224079c34701e70d4c079c25f01e71574079483d966e20f611d883d906220f2388c8510e2129164d48a458bce2cca51acb43146b2c7c36e4239847228d6126876094671384519c41714672a142be40f981f214020b3c1671665094656b825184a22b72518cec1146317d4518cee11ded0fb620b83ed951a1bf21f3c3e707d9135e59b84d79c8a135e21c84d6944f289c598491780b2245e02a8917922e28c65978a318e52124a4e9c28313a72e7413e466587c219924c6c98d16810956094825584aa1b2a047c09d011f023c4e944979336125a1c3c38708d925ae02a80fe8107020c4b5cb2f12d702144b5c71b12d725ac518c3f50e09247620b891d877e247648e852e922f19dc48bc055165d0fce1f989168be317c436f400b9c3e002e08d800b9aea002e019800b9b16002e6d5800b8af2002e6fe800b9c2e002e2e2800b8bb6002e242800b8c4e002e314800b8bc2002e0058a319d6228c639d8a31890628c60788a319ae228c66c38a319b4e28c62bb8a319bf228c67098a318b8228c62ec8a318bbe28c67578a319d9628c63158a31818228c61598a31891228c62a48a318ae628c66fa8a319c1e28c62dd8a318ba628c614f8a319d5a28c67638a319dca28c62fe8380945f2c9c56d492b92562cfa516c3d7076d28a65cb825289332ccc24cc71f0931289e31f86c4872f0ee41cb46bd8d7a289e5e586ce8a5314a45a1448d9666123631f848c944b06a45a74a239da6288e46c8ed094032a8c56d49fb92ca2cfa4f3cb3713cf08744f3caa91235264e59b89938986264e4f2899394820fd24c8c23d0d9d261653a8985930a264651e8b0092e313044b8c60f0cad161e59b85879556161a1e5cb4907970f2c2f7442f885e24162158b4c8167032405945538aa615ea061c8390187030c482c0af120b196c482c401020120e607f8839820e20e606784008e632cdc398c3f50e630d14398c70b0e632fac381470787ea1c1a1e8c0ad07a111a62348fd887ff15841ff472d93262cd20bac175107116fe3c58904831f032c0c7446b8b7e1952152c46b054918162358604806700cc6c846f38066363a08dc11b12e10636111818d841e1b0a0b3c73102cf2cbc0b3c18d02cf1cb459a415982b2059e59881678de6059e0b38b388f631ec459947f989c21fe238dc71b166518561608a00810f1854043492f925e2cca097c12f165d1e063c08b3280c301540304935926a2d22489c2b5167124061608990911f27ac447485f92262cd23f5c61d0fd5179e05b885e87b30f642f34391942a0e42393c9011665126624c8b32800f1c9c003404389ca010a4d8c9e71669262e4d88b3890d31ed443442ab85562cba4bacaa50881232e76d88cb9dba232e4fd8ed288131024465c4150cb5018602c806180c2232e2498b3e8c932d24324c3e50c91225e2aa8a2087031cec1c0c48307030e0444bc975112f387c44bc8c9112f170444bc0c1112f176444bc2b3112f177c44bc2c9112f262c44bceaf112f368444bcec5112f15cc44bcedf112f37d444bcefd112f383c44bc5fb112f16ec44bc897060d228e77688a39dd6228e75c88a39d6e228e46588a3914609724edc80913b507b634981ed83da1a2a510ca5114430fec2bd4a19965e286633b8a198c2e124a009c0131433189c50cc11b143325c450cc0331433363c50ccda9143315e450ccdfd1433385c50cc5dd1433173450cc73b1433120c50cc381143325d450ccd771433362c50ccda5143315dc50ccdf91433384c50cc5c71433176c50cc5e114333ac450cc635143311ec50cc2b314330b2450ccd871433368450cc573143337d450cce0f1433170c50cc5d91433177c50cceaf1433121c50ccead14330a7c50cc5d3143316ec50cc5811433387c50cc33b143312e450cc8c906fd21fe2aa84ec800f2864003c87f000d284e7628a139d82284e76f8a139db6284e77e88da8b6b18e436245618fda15862b08b40845b08b42dac22b0a99082629382098b6a08223dac7b50413082459c47b996621ee637586c487f71ee41fd4a0d873a3e5a503ca07141b2c7c506c3e5169128260208b32940f0f94503ca0714132ce4504c8131691281e1f28a079692281e5298a078b66281e5008a07901e2cd2502c7171085280e5118a03942a149a500c2b5140320bc59b42678afa099e133825293ff37ac4ffc2151bd927f659882ba8d4f083c3534881910217e24fdced113f723642c148db9df2236e1d288db93de236a495c6d112572fb435c404f809e24aa46dc9b711b7236c4fdcf2f060d16a650f8ada86cb05341b241178b52279a087c10f022d27e61d289f9860e27e679789ef8bea27be1d189ef918e3bca0c3c183030f061c4f7c499165d27a60ba89e982fe1c221d4c1db0751279e5bf8252886b10d44f3c43113cf1a1c4f3c00304b5279659b89e5954a1bd21f5cb4907d70fac37e49e39662278e37487de93c32d244f0c3e50df90fc65a083f191020fc24e0c9c11691274e023825a93a32d0c4e8c39313a3) (q (ReplayFast.packedGroup 6 0x147e0b988f288c32b8c230cad708c32a94230c2b9166d110e43e8b3685e31ebc094414b8f9609f2044c2f10113052c044cb4901130f94044c0cb01132cd4044c9a701130e5c044c9db0113134c044c7fb01130b74044c5550113225c044c6c30113022426e42f182960bc65a482f187ca0bc606582f1966a0bc64d382f182ca0bc605d82f18d1a0bc63f182f1820a0bc61cb82f193b602265a4808987ca0226103808984020226599808985ba02262aa80898c920226067808989aa02262d98089938e022628d80898a2202261fc8089954e02262f1808988a6022621b80898a3e02262ae808981120092165c413148d052e065814b901e2cd2065c2cb01972d24065c0cb02970f840a5cb3f029723fc0a5cb410297052c178c9a705e3204c178c91305e32cdc252414b82ca052e0a582f185960bc65a482f185e2110e409850a85e30594178ca4505e3052c178c2cb05e3032c178c46705e30f84178cb3f05e30b04178ca0705e323ec178c90905e323fc178c46105e30f34178c3d705e32d24178c9a705e326a4178c7b505e3080c178c9f705e30afc178c2b505e32cdc178c44305e32cbc178cb3305e32d24178c83d05e31c74178c90d05e3205c178483d8a4a20f6103883d840220f65a0883d907a247602c891d8c3a24763ff8106907b080c41ec7b5107b224c41ec817107b203c17844439662110e59984438e3e110e1a584438172110e31b84438c2e110e36584439436110e34b85be85e30ad4178cb3705e30bcc178c2bf05e32ccc178c20305e3081c178c20105e31ed4178cb4105e31494178c7ff05e3041c178c05905e30134178c61505e32a94178c2e905e32934178ca0b05e3110c178c25305e30bc44e94443966e110e5988443842a110e1098443909a110e12d84438d4a110e22182ae8a7f23fc59f430582c21b5a065c53f01970e5c065c2cb01972d24065c14b01972914065c9a7019726a4065c16501970b74065c83d0197244c065c50b01970c14065cb3701971ed4065c20301970b04065cb3101972ccc065ca4901970f24065c4cd0197282c065ca1b01972d04065c42d01972a94065cadd01970fec065ca510197293c065c0cb123b085448ec213123b213448ec697123b0d1448ec289123b096c48ec413123b0c4448ec3b7123b2cfc48ec321123b242448ec8fb123b1fac48ec9f7123b2cbc48ec71f10e9032e21680cb9692032e12980cb82ce032e065891d923a24e652a89398cb624e252ac817020924e62098939862224e623b8939967e24e62e789398fd624e649c87608197062c065c0cb14ab2cbc52ac9df14ab041452ac65b14a7104c1db4a49934e0ba2523c321076d20f6165883d90262d2229fc53f107b2854599453f829614fe165853f920e14fe59f853f969214fe0b2853f902e14fe409853f8cca14fe285853f860a14fe597853f8f6a14fe1a58b30885b101c216c42d08ed11660c08b2e8597269c165c2cb08b30fec30a431b872e0c62165c9a70597052c165c64905972a4c30a42638d6a1f420a5c14b04c7269c131c99904c7098c165c2b505972cdc165c61505972a94165c53f160d098e0b2826384c60b2e42b89ce84c70b2c131c24504c70b2c131c16704c71ed4131c14b04c70f94131c99904c7269c131c9a904c70594131c2c104c70afc131c2b504c7098c18dcb3106372cdc18dcb330637126c18dcb2f06372a9418dc61506370ba418dc8550637286c18dcb410637060c18dc3ed063714fc18dcb0b0637195c18dc1b70637242418dc7eb063716fc18dc447063723cc36542cb8f6a0b2e0a582cb87ca0b2e52282cb93320b2e4cf82cb934e0b2e4d482cb82ca0b2e13182cb965e0b2e15a82cb966e0b2e5f582cb90820b2e42a82cb860a0b2e16082cb96620b2e56e82cb8a660b2e56d82cb96660b2e1f682cb8a7e0b2e11482cb899a0b2e10182cb94160b2e58582cb96820b2e0db82cb8cae0b2e48482cb8fd60b2e2df82cb8fce0b2e12982cb842a0b2e43a82cb85f60b2e1d682cb8f220b2e11e82cb88ae0b2e36282cb8da60b2e34682cb81b20412131c2b504c72cdc131c84104c70c14131cb3104c702e4131cb3304c72084131414b948a052e4cc814b934e052e0b2814b9692052e160814b857e052e15a814b8c2a052e598814b966e052e599814b87f6052e528814b949e052e526814b85d2052e552814b907a052e42b814b85be052e429814b90aa052e3da814b8406052e100814b840e052e524814b868a052e410814b94da052e529814b84a6052e109814b82960b2e59782638c6e098e38f86ca82972a940a5cb49029729b40a5ca53029726640a5c9a702972c2c0a5c1b702971a940a5cb3302970e5c0a5ca1f02972d040a5c3c90297282c0a5c99f0297098c0a5ca4702971b2c0a5c3ad029708f40a5c6d30297205c0a5c0d9029704140a5c107029711640a5c461029710040a5c04d0295098e3528263872e098e5a082639692098e4cc8263933e098e18d8263967e098e48482638a12098e25082638da6098e40b826384c60b2e06c82cb820a0b2e22c82cb88c20b2e200814b82960b2a529cb3314a7059c529c6cb14a718dc529cb2f14a7062c5234a49966e29264d38a49933229265a48a49966229265278a49949a29265528a49907a292642b8a498f6a292642a8a4990a629265288a4987f6) (ReplayFast.packedGroup 6 0x182c007c621001f003c00ac01516992a0e16b8a839dc22a0e3e18a819dfa2a06171874694f71e7c30c43179f2a0c5a53ccbcd0d95045608a825c94e312d45a44a6f9de629a62f989f894c72a8c2d44a5f9fc2297e2dd8a5f8ba6297e14f8a5f93fe297e7608a5f9db6297e77c8a5f93de297e3a38a5f874a297e4ab8a5f8c32297e4a48a5f8c22297e7eb8a5f9faa297e7ca8a5f898e297e3028a5f8fae297e7c88a5f8ada297e1ce8a5f8676297e4fc8a5f86b6297e3f68a5f86ce160a52ec5d914bb29241ff4a558bb229262ef89988ef336643bcc7791b2d217659f885d9da221762af885c87fb29441fecb4907fb15541fe488b99d2222e0878ce690bb3b7c445460d8c1a217616b885d94462176770885c948f15cc50348cb8bb2232e2e988cb8bbe232e14f88cb9332232a522c0c105650ea66cc83a98752365a518c55509a9286614f89fe919727fc1834545822a339a267c56d06750d862aa83fc863b2aac56c4089966602263d784ce80170224005c36100171514005c31d0015135e1b084d680270224009c31d00271514009c36100251f0e18e88ca81e31514078438186c20e062a28381863a0e06044838088cb0224232470f86c21f0a306c31d0c1b0224306461f8112187a1ffc36107ff02241ff4063863a018e1b080638a8a018a096c361025b1514096c31d02590cfe1b0833f8a8a0cfa1bbc54506ed0b6e2a282da873f02241cf42ad8a8a0ab2159c5450565179618e85e48b070c742c145ff811217fa16bc31d05ad189e044870e86ff15141bf429786c20a5e2a282968b9b0c742e6433b86c20cea242c4850c4f0d84313462586c218962428624940f0d846fa49ff863a3ab24fcc0891e5900ce0198da88237046c6bb49db806636aa4d3c3611bf1267e1b08dfc93330c747574975863a3ac24abc0891e5d25260448f309273046c6ba48ab9d7222ae4558eb6923b3b7c48ecec110bb3bf442e48d9882e15f22c8c9b511290c964a4857a822b33a408ac1150649121e0578590860f0224183cecb060f3b1c183cee5060f3bec183c5fb060f0b8c183c307090f121c46ccf2f11b3288c51848ad8aaa0a0222cc45904bd1e563ca828091332d0c44ccf8b11330dc43a3488b9d82217676d874781121d1a41ec24f11311fb62dc89568fc31f5c59947479df227e2397cb330e5f1e04397caa907591bce59886f38c7e1b22357ca150d5f2c8c56d469b96661a6e213869b979a1c22346c3f50d1b22944ad4485806612166d884848067046c019c0330d1b35d4346c6f30ac3067c6bf436186c215864ff8b34863b158418ecb3f063b1fb418ec31d1681046e08d85459a5a15160ac8d2a863b151418ec31d165d1506810854186e215062fb8541873a0c5a28fcb370a3f21444ba44619416110e5548ada87730e5c1dcc38b07732d041dcc63f0a810e5659783958e4a28620d3c1a70ce50c963578b3685ab3b2c16acee305ab3b9416aced105ab2364762427b8c2209ee1ce827b9f2a09ea0d3c5f7204105264458324828718dc058c72f0251029605880a5814a050e31181438e2a050e1e18618819704a4065c1770e0902267948089872e3c9a029c0cb00a72cd4029c80f00a72d24029c3e500a70224029c9a700a71184029c0cb00a72cd4029c80d00a72024029c08900a7269c029c9a900a70f24029c14300a72cfc029c3b900a723fc029c05302932cbc0a4cb330293239c0a4c2b702930b0c22140539682014e0b2805389b2014e0d3805388ee014e32880538a2a014e32d805396b6014e029814986420526214814982920b5645682d584020c220d3c413034f101c32d4149968201b623b806d8a4a01b603681498ffe05262ae8149864200920a1c3c90287032c0a1cb35028720340a1c80f028702240a1c9a7028726a40a1c16502870e540a1cb330287287c0a1cb41028725940a1c5b3028721f40a1cb3702870adc0a1c8e702872cbc0a1c8c30287101c0a1c65108ed022604481438196050e59a81439332050e4cf8143934e050e4d4814382ca050e1fd814394a2050e5a4814393c2050e1f281439382050e1fd814394a2050e5a4814387da050e510814389c2050e0a481438fc2050e3f181438faa050e4048143901a050e0b981438612050e3da81439442050e270814382e6050e18481439666050e0db814387f6050e52881439692050e1f6814394b6050e52c81438286069e50581a79592069e58381a7896a069e0d481a7967e069e48481a7834e0b563b082d58a3e0b5611f82d5925e0b5615b82d48a3f2ccc28fcb370a3f215443a42d58a3e2cc20d3c59f034f183c0d3c2d51661050e270814282e70b7c0b9c653160d050e0db8143896a050e2688143967e050e0a1817392c205ce3238173834e05ce3b081738b3e05ce45881738c1e05ce4b48173966205ce3668173898205ce34d817381b205ce34c81738da609720a4ca5102932d240a4c7e102931f8c0a4ca5b029329640a4cb0b02932c0c0a4cac902932a940a4c2df029321940a4c9d502932cdc0a4c7b50293080c0a4c2b7029304a40a4c7fb02931c240a4cb33029305240b9cb3102e7239c0b9ca2702e71b340b9c4b502e718bc0b9c1a302e72cbc0b9cb4102e705cc346cb3f0d1b2164346c8fb0d1b2174346cb4f0d1b25c4346c7470d1b1d84346c2f90d1b04cc368451f8d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2bc493993b615e208dc11b1b19247649c8d8c8913046c6c542c99272362a159c2b305910ab61568488874b0e944a443a38746255a151c2a312e90a86150899886af0d5c4cf45798af2267a1a7c34f134d15de2bb89a690eb21d45994175832205d2487ca1b15f1063e0c78b3e915f2554457453f87ca14fa1e7c3cf16910fce5188b4882e70b740b940a381460fca475c8091671231e4098b388c2b2c4c30a42198432279a45dc94d169121be4ca88ea8fdb0e5c48746fb82b21bea105c7b50415108659d8b38818f1084063476796422ce2192c32516910fb61fd83ec8d7b1af459f432f87f60cba3b1c40111051d7659f875d9da61d76198891c853f383c14fcd87053d17ee7bc85fb886a3dea278c4f104bd17d677185f585aa3b4a1a1c343140d0c5e77b83178bea0c5e4ab83179df60c5e2fd831792920c5e22e83179fc20c5a385c5fb129117862f089748dff3b6c54043d991120c1a063c0c707b104ee4f7813b8fda04ea00acda1002b2bd400a46ab8eba1bfa23dc97d08f725e423dcb4f08f7068c1fb411599ce0456355811487072aec2b6402788f6009e01383828d6f2d144ba46b381ae22ea354c34d0cb517f64078b348be71d8c53345df928a21ba171c5fd05c70b8c2efc8c71df516465a085919e0a1c2a00dc01b0ab90ebe5a183af92f20ebe47d83ae8ae71e842c8400191f600021bcc7fd16710a7e6d08a4684f70b5c13dc7c304f73b8413dcef904f73bcc13dc9ef04f717cc09dc957027727e413d40f19b6203c66bf80f1916603c649c80f19b1603c659980f1887203c66d280f18aee03c64d380f19c2603c62e080f186f203c6078813b9ae204ee6c3813b9b4204ee2b9813b940e04ee707813b8b7604ee1c2813b8bbe04ee4cc813b9d9604ee26b813b853e04ee4ff813b9d8e04ee772813b9da204ee76f813b9dfa04ee59f813b93b604ee2bc813b933e04ee70b813b890a04ee2e2813b871e04ee2e6813b8c5604ee782813b8bfa04ee722813b9a0604ee5a1813b86e204ee7c5813b8d5204ee52e813b913204ee09d86b3827e1ace3b286b39dda1ace76d86b392421ace38086b39d821ace0fd86b3936a1ace19586b384ba1ace3b386b3850a1ace35b86b3821e1aca54dcb2915373be454dc7ed1537252454dc5f515351a266d8868996661a262a48ad2887f1a2421f48298e1220a641486c2915f0f9c457c94f115d2bce1078af384262bce7228af389ae2bce12d8af38bb22bce1508af3853e2bce1a68af2802b2cdc00ace45002b1de400ac5d300292d162ed85e095eb2bd42dd4b3d95422b6a59dcbdd0dbd2c960388b24965b03845a1453f968614fe1f3853f87d214fe29f86dc8d5b0acc356c29f0d5b1224356c9ff0d5b15b4356cec70d5926f61ce89bc96572c2c595cbeb16052ca62fd8b29874a2ca64638ef68063015c0184b2587a6220a591caa515c524fe49f87dc96432f4c36f4b1796822c5e7828b17917e0c1a241c48301e12be65058af99592175a562c6cf158b2f0c35c470b869a0c1a1bcc48106f10c5e23283179de60c5e4db83178be60c5e38a831793f20c5e339831787360c5e810831786e20c5a274c21509d313a44f2414d829a1c2e0a9870a90f32d0443cca1f10f11ab65628a828d532cfc354ce450d5324e4354cd8b0d53276c354cb370d5310e4354cda50d530d5c354c99f0d53385c354c5c50d53176c354c5e10d5325d4354c4810d53120c354c0f10d5335c4354cd870d533684354c34f0d53269c354ce130d531704354c5d90d53177c354c9990d530b54354c4850d5318a4354c5cd0d533b44354c6350d53135c354c29f0d5327fc354cec70d532a0c354cedf0d530d9c354cefd0d530d6c354c2e30d530cec354c56d0d531224354c2b30d530304354cce90d53339c354c6ad0d531aa442e46858eea1a121aac3550ab90c5e1ce8317862e17da522ca4509112bd65238e0e958b2b141b345918e8e16462c8825c95e727fc579c9990c3d2ba657786ec952f152454bc573152f281c54bce0f152f16ec54bc385152f1c3c54bc5df152d2b9677e889883b7076c12f4ae196862b8607086ec95a715cc569ca0715a7383c52f4a2f943e28ba566cb3905852b1e07086ec93a7084c4e94ac195820d9a562c33b06b52b06267835a957f03c41bcc48306f30de455fcd03157f234c060469b8d362cca55ec5f512ad2aee159848895732d2455cc4b713c110a61908428956f2a8c56e4ab58b822972559c3851491003e242800f8e76003e241800f81e2003e08d800f9b16003e4ed800f8af2003e4cf800f9c2e003e2ee800f8b9a003e765800f8c56003e060800f8566003e164800f9b0e003e244800f8a92003e2b9800f940e003e707800f8b76003e2e9800f853e003e4ff800f9d8e003e183800f9dca003e776800f9dd6003e541800f868e003e1b3800f801e2ace1ad8ab386ee0cea00ac56d002b0a7c00ac33b002b27fc00ac35b002b3b1c00ac36700291a6e1fa869a879f15641e7c3cf09a92ab63238b0a952f266454bc29f152f3b1454bc9ff152f3b7c54bcec1152f3bf454b4a79966629e63da8a7994f2258254fd0210ce5272e58989ca9537255c54dc9f9137f18444dfc39d137d2a5e76d8898952b0a7c54ac9ff15173b1c5414a8794f21c22542ca07150b36c42b940159dca2a0a007cb2f001f) (ReplayFast.packedGroup 6 0x45e1ee81178aaa045e2e4811780b6045e10181179cfa045e703811786ae045e21c8117942a045e6d881178af2045e70b8117890a045e59a8117883a045e3da81179692045e42081178dbe045e50f81179682045e20781178ece045e4fe81179c8a045e2ee81178b9a045e68181179116045e39d81178906045e7c5811788ce045e7688117967e045e66781178df2045e372811789c2045e7f081179e0a045e50d81179416045e8058117a03e045e1d381178c46045e2618117954a045e1b881178e2a045e2ca8117960e045e6b48117932e045e4b9811792f2045e4b681179ae2045e56e8117825e045e08d81178c32045e6d281178aee045e70981178b8e045e2ed81178bc2045e31a81178aae045e46481178182045e55d81179b12045e6d08117948e045e70781178b86045e2ec81179492045e3fe81179c3e045e1ff811795e6045e44481168bd72d242f5cb350bd70d5c299caa50a651726174835689e31d743d9441d966a107659c82be80b713c402dc41d00b7016c2e4c3570b932ccc2e4ca1505d113e6291857c89e32cd4278cb39057d129e1e184a784be129e1ec861888cf0fa4233c4b50df910763fe841d966a107659c82be881f1bc436f43a18b0616e21bdc661167d0d5e59b8357966a0aea17ec3a305fb0e8417ecf9505fb0e6c16cca6905b30dec1ab42d5883a2cfa13ec39704fb119c32a41c58bd61a0209ec27b0c05043e1cb810f872628d2078c0531371016e5ee805a818f13bc063cb4d018f13e4278405b966a016e05b805b9c3e016e7f0805ba03e016e1d3805b9c0e016e59a805b9666016e6d8805b8c4e016e4a6805b8872016e2bc805b9c2e016e2e2805b92ea016e408805b999e016e17e805b9192016e15f805b8576016e73e805b9c8a016e2ed805b8bc2016e4cc805b818e016e172805b8dbe016e463805b8dca016e37c805b8de2016e805805b954a016e517805b9682016e782805b80b603c627080f1973a03c613880f18a9603c658380f18c4603c63fb80f1838a03c64b980f1932a03c64ce80f1932e03c64b680f18e2a03c623080f185d203c656e80f1845203c6078810f8b2a043e097861880b70dc402dce1f00b7381c02dc43900b715e402dce1700b7171402dce4500b7176c02dc5e100b7121402dc5c900b7173402dcd7f00b7232402dc48100b7340c02dc48300b7122402dcda500b715dc02dce1300b7170402dc5d900b7292402dcecb00b718ac02dd00b00b72cd402dcfe100b7407c02dc3a700b724d402dc95700b715f402dc54700b719fc02dc88b00b7129c02dcf8b00b72cfc02dced100b7030402dc2d500b70acc02dcd8700b7135c02dca1900b73b1c02dcedf00b73bf402dc70b00b7016c087c61f021f3bdc087cabd021f1844087cf95021f04f4087caa5021f0994087c10f04fb103c13ec88d04fb118413ec2e904fb196c13ec21304fb197413ec3ad05b1016e59a805b869a016e444805b84b6016e32d805b84be016e109805b84fa016e02d82528f67096c3d9c4450b21031e4cc80c7966a031e15f80c79cfa031e70f80c79c0e031e6d880c79666031e4a680c78872031e2bc80c79c2e031e2e280c78576031e72280c78bb6031e2f080c7890a031e2e480c78b9a031e31380c792ea031e40880c7999e031e46480c78902031e17e80c79afe031e7f080c7a03e031e1d380c786e2031e42080c7954a031e36f80c7918e031e51780c78dca031e37c80c78de2031e80580c79682031e68180c78906031e24480c79b4a031e2bb80c79c26031e2e080c78bb2031e52480c79d96031e31580c7933e031e44e80c789c2031e2aa80c78a96031e58380c78c46031e0e280c792e6031e4ca80c7933a031e4cb80c792da031e38a80c79f16031e23080c795b6031e11480c79166031e2ca80c79ae2031e6c380c789ae031e50c80c7825e031e30c80c781e2031e2c880c7818e1ece1f48882825f2a94097c841025f2ccc097cfd5025f1e7c097c8e1025f264c097ca43025f1da4097c7b3025f1edc097c7c7025f12bc097c043025f1c04097c6cb025f272c097c6fd025f04d4097c1e5025f0fa4097c12f169d227670f889d9c0e227621c889d8af2227670b889d8b8a2276722889d8bb622762f0889d890a22762e4889d8b9a2276464889d89022276681889d89062276244889d9b4a22762bb889d9c2622762e0889d8bb22276524889d9d962276315889d9e0a22765a0889da016227659a889d9fc2227680f889d874e2276499889d92ae22762a3889d8cfe2276446889d9116227612d889d9f16227659f889d9da22276060889d869a227616a889d8566227677d889d9b0e2276385889d89ae227650c889d9d8e22762c8889d9dbe227677b889d957a2276308889d9f2a2276087813d9d8204f676d813d862e04f6779813d8c4604f6534813d937a1c52087ceb9021f3adc087c265021f2274087c8a9021f020c087c95b021f04f4087c10f0e01267e5528adc93332cd44ccc94d1333189c4cccaa50a6525d64a6897582b225d60aa8975884221024abc3dd12af14f42bd494d966a253659b82ba8c4f204c5a4403180622cba300c3fb0c03105c300ca8d0af906b60d682808bff18442ffca69073f2834300429d873e0a7223cc5ff08f118063138478874317fc3004357874227e2019c03306ad25264ed83568af3)) (q (ReplayFast.packedGroup 6 0x33c1f740a79666029e50f80a78c7e1c12035c53700d70fec035c2870f9900fe59b803f868a00fe12e803f95561c02004c009007f0bdc01fc2e5007f076401fcb150841002629d800980be0026066800983b200262b180098466002629b800987f6002658a80098f46002607e8009822600263fe800984fe002659980098f5600261fc80099682002614a80098f9a002636f800981da0026004803f8a0a00fe4e3803f925a00fe577803f8dda2cfa004c3fb001314dc004cb3300132c54004c3f900132d04004c011001301ac004c0fd0013029c004c009007f14ec01fc0cd007f0e2c01fc505007f268401fc423007f224401fca1b007f00fc0d7c2ef035f082c0d7c1af036306c41064295856a1f32089c563022708cc089c7fd050103b60ec80ed8ac603b602f80ed846603b612480ed8a6e03b629e80ed8a7603b615a80ed966603b608980ed84be03b6076829586f20a02089c7ab0227158c089c111022703f4089c113052b2c5414ac6df052b2f9c14ac281052b12dc14ac7ab052b2c5414ac6df052b0fec14ac3f9052b2d0414ac56f052b204414ac0ff052b220c14acad7052b016414ac505052b271c14ac2f5052b24b414acaef052b1c7c14acb3f052b1bb414acb2f052b0e2c125c4070a49076631d81d99662076637481d98ade076612481d982b2076608281d980be076629e81d9966607663d181d983c607663e181d996820766067889c83a702a412d412f8c7604be598812f964e103a02fc23300bf14dc02fc3fb00bf04bc02fc56300bf017c0e9c1d303b31ff414041d3850e1f32097c537025f0fec097c12f03a70a1c3e6412f849604be703812f9b6204be599812f90d604be6cc812f8af204be70b812f8a6e04be02f812f8f8604be5a0812f9ace04be13b812f890a04be119812f849204be31d812f9a0204be598812fa03e04be29e812f87f604be2b2812f8ffa04be440812f9c3e04be140812f915a04be141812f8f2a04be14a812f856a04be149812f852204be0ec812f83a604be2e2812f8ace04be0e0812f8fe604be723812f9cfa04be1c7812f8bb604be805812f962a04be38a812f8e7604be2e6812f8bc204be241812f9ae204be278812f9b4a04be2bb812f9c2604be2e0812f8bb204be524812f9d9604be315812f902204be667812f8cb604be464812f81a604be06a812f818204be55d812f9b1204be6d0812f948e04be707812f8b7604be2e9812f943204be215812f95ae04be1b8812f8a0a04be1e4812f943604be7f0812f8f3e04be30c812f8b2204be7c5812f871604be203812f8cf604be454812f88be04be01f812e915303fc454c477115300f4482442b8cb610ae5a1842b871610ae203842a913b18ec44ecb31113b056444ec6f1113b2d0c44ec38b07dd10ae5a1842b88da10ae23a842b82c610ae32d842b885615722b2c05f0acb08cc2b2c565113b1ff414048818a6e22061fd87cc90d71dcc49840dd8b22037658b80dd81ba096a41fcbe70dbd17d676585f48f9b2cdc3e6cb15105d1f0e59987c38c761f0e59887c3943e1f0e31f89108f6f104c5a046e196721b8637087b790921b7a3d9cb39056912fe5a484bf897e24da2a7c54f0f67250c29542f1942a0bc2239c68708e7038423947898f7a19a23aec7150df30c5c0e04359872e0d66483852686ab0d641aa468f80b21a3e34780fe8a97152c37cca3b0f9907460c181d08c6329142b646139b42184e55d8d888ae32a1c599426b8c2609ae318826b921209aa162c57105890c665a48319896e0c66438831986321be613e86fc8dcb157c52f466387d2198a16ac1c505ab0fa416a468d92162d3a047c08f020918ee404805a870716ec1c1c5810707387c1c1c33b070712e41c14595965e165631d859483130624340c4e50f11199e1728282815702ac441462780b2030a311c1970d85187e1fd861f94a21bf21d3cac5167d0b1681186728577088c59b405b966a016e02d82bb96720afa0abcb4102af18ec333405b80b6055e5a1815782ae0aee1d382bb96920aee02d82bb96860aee1f282bb966a0aee15d82c5966e0b16162861f9666187e30f86239682188e50f8623962a0ba230fc05b124d0b5e16b835a81b71bf406dc0db0af517ae38a81c08b930e2c2e4c97b10d50e9e59a83a7857e231a052c0a5074d070631183a6837f06fc0e0c1c112f50f5e1eb84348b2b2cbc2cac71f1101154e40a8b388a673be417e452d9b4a2522278cd71023511161e98552865b2aac56c42fd8b720bf20edcd9903b7365c0edc32d03b5016e02d8b1284fb071413e405b966a016e02d82c485af0cec16bcd0307050ab615682d795820b5a018c031168110762fb8606880b3b4c202cecb080b3b8c202c2e3080b3b1c202c44509e10ffe1cb83ff871612521abc0cf13a5061616b87c280b7107402dc81300b504be3ff8404822f20fc1ff408b8d1a022e44d83f480b7016c045cb49011712dc045cb330117016c045cb3501172d24045c117011715f4045c4e101171724045c3c90117022c097c12f030b14b40c2c357030b10740c2ca1b030b15540c2c4c3030b1f240c2ca41030b0614299c3f50a6726c4299c20f09d1119e0a4854c87ff1d94139412f942a2cca08bcb35022f2d2408bc3570a65022e599808b9692022e2f5808b87d6022e2be808b8116045e37e811793c2) (q (ReplayFast.packedGroup 6 0x59c058cb310163126c058cb4101630e2c058c3e501631bf4058c41701633c14058c1770163153c058c88901630db4058c52501630dcc058c08501632cbc058c149016304a4058c18f0163185c058c285016317e4058c44701631e84058c92f01630ad4058c24f016339f4058c69301631b44058ca5d01632fbc7c6401b9666006e5ee801b816e006e0b3801b8c76006e598801b8936006e5a0801b8716006e1f2801b8012006e062801b962a006e0be801b8306006e25b801b909e006e597801b8dfa006e2bf801b8792006e50d801b92f6006e31b801b9002006e544801b902a006e297801b92ba006e3e4801b838e006e0dc801b83fe006e102801b8d96006e085801b89de006e261801b80be006e0bb801b966e006e086801b841e006e1b6801b803602c617280b184e202c200dc2830037006c154417b87be05ee004817b896a05ee40986fc829b204c324412f825e05360a6817b966205ee378817b962a05ee5ee812082ef00240bbc0b702ef03140bbc0a304bd0536404805a825f04bc0a6c63b166104be5ee812f825e05360ac814d87ca053605b814d82ce05360a6817789362d020a6c38b08d9050e1c5813d87ca1622097cb1502410316062812f90262782090c2bd02430b042f8411d8b7e0476307895a819b050c59940b7962a02de40980b7816e033659980cd87ca033600480cd8a8e03363d580cd9022033640480cd84a6033607680cd972e03360ac80cd82ca033659b80cd90821b7a05bcb33016f02dc066cb31019b02f4066cb2f019b18dc066c0bb019b0f94066c009019b2f74066c813019b1c7c066c34b019b2784066c3cb019b0f24066c4b5019b121c066cb3f019b185c066c493019b1534066cb41019b0524066c38b019b101c066c501019b0dcc066c09b019b26240664113896e2782088ced11db503f62da8b3081db09a412940cd86c603361ae8474818f16f4063c367027902c636f80b182b20402051c0090147155c051c8130a8d004e084801281432cc4050c6750d89023e23e8b3080df19e42ef406984fa254a028c3c900a319ec028c97b00a309f45a1404f84561b42025cef700972af4025c3a500972264025cef3009720cc2ff4047871614c201ec641168500ee0588b32806b029c01ac17709350046598801183aa00460ee80118cd6257a004c53700130fec004cb1500132b5c004cb1500130024008c233002318ec008cb31002314f4008c0ed00232d04008c0fd00230334008c2e500232104008cb370023271c008caa700232bbc008c2a90023004401acb43006b1bc401ac6ed006b1b6c01acb3f006b2a7401ac4b5006b0f3c01ac11f006b02e400bc657165d00461f2801181da00465a08011814600461c580118466004607e8011819a00461728011908200460048011962a00464e38011954e00461548011966e004659980119416004615a8011908a00461e48011848a004612480118c76004659880118a7a004629d8011809e004633d80118a5e0046034801192c6004600880178ab2005e00b803582b200d637880358dd200d604780e4802f2cc400bc11f002f2d0400bc38b002f0f2400bc0b9002f1b1c00bcb2f002f021400bc791002f005c01ac36d006b0dac01ac407006b0c5401ac25b006b2cfc01ac047006b046401ac04b006b047401ac283006b00d401dc00d0077016401dc03d007706fc01dc0c7007709dc01dc1a511f1005e597801780d2005e08680178076005e03780178142005e12f801784b6005e00b805182f6014608c8051806a01460068051807a2d32008cb4100232cc4008c4d5002309fc008c2810023154c008c01100a30144088c6b302231a9c088c11f02230484088c0a10223101c088c8a902231494088c15910c5013e5a0804f8716013e31d804f9662013e29e804f8ac6013e13f804f809e044644e81118d6604463538111823e04460508111880e044605c81118a4a2cba07ec7ab166503b650f8b32819b14dc066cb15019b0924066c63b019b2cc4066c53d019b0fec066c0cd01db2cdc076c2b501db103c076c6df01db1d9c076cb4301db0564076c38b01db0f94076c46d01db0394076c10501db025432d40cd962a20ba051c3fb014714dc051c505166501ae59b806b927601ae264806b928a01ae0a6895e801314dc004c3fb00132ccc004c5050011017e0f185ae80130fec004c537001314ec004c05f00132ccc004cb1500130024035c76d00d7078c035c25f00d70a2c035c84315ad00261fd80098a6e002631d8009966200265998009962a00261fc80099682002606680098a76002602f8009801201ae03580a38f56028e11980a3908a028e05180ed81da03f629780fd925a03f61c580fd967e03f65a180fd8de203f657489c681db2ccc076c53b01db0f24076c4df01db1c24076c3b101db097c076caa101db0a2c1d640a38222028e051825e819b0fec066c537019b14ec066c05f019b2ccc066c0cd01db1db4076c1e301db097c076c28b01db210c076cad7162903361fd80cd8a6e033600480cd966603363d580cd8c76033659880cd814e033606680ed968203b615a80ed860203b659b80ed962a03b630a80ed8b922d0a066c249019b18ec066cb31019b14f4066c12f019b2d0c066c0a7019b2d04066c38b019b2c54066c6df019b1d9c066c159019b0f94066c105019b) (ReplayFast.packedGroup 6 0x3404006ce07001b36c4006cb33001b0f94006c103001b0414006c059001b0564006c163001b0544006c165001b1144006c463001b111c006c121001b1084006ce7d001b3de4006cf8d001b407c006c2e5001b2104006c49b001b0a0c006cb37001b391c006cb41001b3c14006c7cb001b0034009c2f500270684009c1db0027101c009c41300270294009c34b0027096c009c7f3002500b6599802d87ca00b6246802d968200b620c802d880e00b6209802d910600b632d802d85e200b650a802d82b200b60b2802d820600b631b802d8c6600b6317802d95b600b6210802d8dc200b602c802d965e00b6172802d908e00b6576802d888e00b602b802d850600b6525802d967e00b63a188fc8057033c015c0d7005721ec5a0402990260f2a00dc0090037053400dc0b700372ccc00dc63b00372cc400dcbdd0037006c014ca1500532044014c1670053126c014cb41005304a4014c63700532cbc014c3d50053204c014c3e500532d8c014c18100530e2c014c08500530024014c17700532784014c0f9005300ac014c1030053196c014c349005314741b6401b816e006e0b3801b8c76006e598801b97ba006e24d801b9682006e004801b818a006e051801b803600a61e4802989be00a61a584588037204400dcbdd003702dc00dc167003718ec00dcb310037126c00dcb4100370e2c00dc3e50037006c014cb2f00530604014cb6300530f54014c525005305dc014c3490053196c014c103005300ac014c0290a01006e7f0801b8382006e097801ba03e006e00d802d902600b6805802d8e2a00b602e802d9faa00b630c802d801200b6599802d97ba00b60bd802d967e00b605b802d82ce00b631d802d966200b624d802d968200b61c5802d87ca00b637e802d882e00b62a3802d89c200b658a802d8c6e00b61a5802d8c2e00b6365802d943600b6223802d833a00b6323802d925e00b63a0802d849e00b6058802d807a00b6017802d805a1402058c4c301632cdc058c63b01632cc4058c17d01630ad4370403d82f600f6768803d967e00f6599803d8c7600f6598803d8c6e00f600d803d97ba00f61a5803d8ffa00f6004803d816e00f60b3803d893600f65a0803d871600f61f2803d8c2e00f6223803d925e00f6132803d9c3e00f6404803d9c0e00f66d8803d9afe00f6680803d902200f6667803d919200f6240803d890600f6244803d927200f670b803d8b8a00f6409803d8a8e00f6270803d8d9600f650d803d8c8e00f6261803d9c8e00f62ed803d84aa00f6459803d9ae200f66c3803d9b4e00f62bb803d9c2600f62e0803d8bb200f6151803d9d9200f6771803d818a00f6051803d966e00f60ed803d9b4200f6523803d9c1e00f62dd803d8ba600f6150803d9d8a00f676f803d9dfa00f6242803d871e00f62f2803d8c5a00f6171803d841e00f637e803d85ea00f658a803d9f1a00f60a1803d807a02c623a80b19cfa02c60ac80b1943202c621080b1848602c676080b185ca02c676d80b1850602c63a380b1819e02c67bd80b1906602c64c380b1930602c61db80b18cda119a02ec00900bb2ccc02ecbdd00bb02dc02ec16700bb18ec02ecb3100bb126c02ecb4100bb0e2c02ec3e500bb204c02ec6fd00bb031402ec51100bb043402ecb2f00bb0d2c02eca1b00bb1f2402ec01b00bb35fc02ec12f00bb18ec02ecd0100bb204402ecccf00bb1ff402ec8c900bb120402ec48300bb2ccc02ecb3100bb2f7402ec0b700bb059c02ec49b00bb2d0402ec38b00bb002402ec0c500bb043402ecb2f00bb0d2c02eca1b00bb18dc02ec25500bb22cc02ecd7100bb361c02ec17b00bb2cfc02ec3e500bb185c02ec44700bb24bc02ec24f00bb1d0402ec26500bb1b2c02ec19d00bb202402ece0700bb36c402ec48900bb24e402ece1700bb121402ece1f00bb171402ec38f00bb204c02ec6fd00bb105c02ec54700bb138402ec1c100bb407c02ed00b00bb1c5402ec0a300bb3f8402eced100bb3c1402ecb1500bb3f5c02ec4c300bb186402ecb3700bb391c02ec1db00bb176c02ecda500bb179402ec57700bb384c02ec5c100bb176402ec2a300bb18d402ec2b500bb39f402ec6e100bb292402ec5f500bb0b8c02ec0b100bb01740c7c335031f3b140c7cda1031f0ac40c7cedf031f291c0c7cabb031f3bf40c7ce0f031f15b40c7c70b031f05f40c7c5bb031f0cec0c7cf8d031f174c0c7c35b031f28640c7c367031f06140c7c5830a6505f631d817d966205f631b817d967e05f6378817d84d605f64c4817d817205f6478817d8cf205f609c817d81c205f65a7817d961605f647d817d954605f626483a6821b0604086c54f0a49042e55e810b8b72042e17e810b94d2042e7c6810b8736042e1b8839e8163006c058cd7f016304bc058c63b01633404058c8110163333c058c7fd01632324058c4810163120c058c009016302dc058c0c501631fbc058cd710163361c058c17b01633b44058c8090163381c058cdb101631224058c9390163385c058c4850163387c058c5c501630e3c058c8130163151c058c4e10163130c058ce470163176c058c5e501632ccc058c0a301632cdc058c1db01633694058c5770163384c058c5c101631764058c2a3016318d4058cfe101630704058d01f0163402c058c71501633f5c058c61901632f74058cb3f0163)))) (q (q (ReplayFast.packedGroup 6 0x1ffc1254233966208ce31f86c4841f0e5c107c38b041f26bc1f8420d94520836129820d966e083610a820d954a2392009c01319d1082e598820b893a1b12102c1390d9507fe405800883c724f40f1c94711a907663838b32837f2d040dfcf0507b1005659b80158fde00563bc80148377333c0ddc8c906ed005655d8014837333a40dcc7f119cd002600481b990122cd20dac2630d6106c676481b19d8206c677186fe835f0c840d7c0bf076d06861f28896831f2d240c7c4b707e5061e77081879dbe061e5118ec08227044c5a441179686045e59a81179662045e376811792da045e070811792e6045e21d81178fea1b0a006cb43001b2cc4006c8ff001b18fc1b4400b95621102004c81100131ff4004cb4900130034004cb4300132c9c004c8090013381c004c11700132184004cb4900130034004cb43001301ac004c63b00132cc4004c6f100130024005ce7d00170484005c84100172124005c84700172cdc005ce4700172ccc005cdb10017179c005ca290017059c005c49b00172d04005cf050017061c005cd7f0017002c0c7c417031f06840c7c18f035f12d459f418f9662063e5a1818f8dda063e289818f95de063e437818f95b6063e479818f831e12720d0cb3103432d0c0d0c3bb034319540d0c6db034306d40d0caef034325cc0d0cadb03432b740d0c8ef0343115c0d0cb2f034323cc0d0c49d0343195c0c7c60f0ec1002e80f800b9686002e1b8800b9a02002e598800b9192002e0ce800b999e002e7c5800ba016002e5a4800b8afa002e37e800b8aaa002e1f3800b87d2002e1ee800b8382002e1dd800b8caa002e36d800b967e002e768800b8fe6002e38a800b920e002e484800b95de002e57d800b92e6002e7f0800b95b6002e56e800b9fae002e505800b9436002e22b800b8c32002e459800b8c5e002e3c6800b8abe002e6cc800a830f2cc40c3c183030f2cbc0c3c637030f1b140c3c8f1030f12dc0c3c679030f061c3ee41179692045e00681179686045e03581178c76045e59881178de21082035c87300d721b4035c86500d721c4035c80900d72cd4035c05b00d72cc4035c18f00d7204c035c81100d72d24035c00d00d70024035cb4300d70c0c035c30100d70b04035c2b500d72ccc035cb3700d7179c035c1a100d72d04035c1af00d706c4035c1b900d72cfc035c6ed00d725b4035c97d00d725e4035c97300d71854035c4a500d70ba4035c8ef00d7115c035ca1500d72cbc035c8f300d71e34035c85f00d7062c035c06b022f11ac08bc7e5022f1d8408bc52b022f183c08bc2e7022f045c24e41b9969206e6004896483632cd40d8cb330363179c0d8cb49036300240d8c2b503630c0c0d8c05b03632cc40d8c253036308540d8c587036306c40dccb3f03730fa40dcc0ed064906c659a81b1968606c616081b1966606c615a81b1966e06c602d81b18dda06c64b981b18c2a06c617481b189d206c63c68456835f2cd40d7cb33035f179c0d7c2b5035f2cdc0d7c2c1035f2d0c0d7cb49035f016c0d7cb31035f059c0d7c71f035f094c0d7cb2f035f08540d7c663035f161c0d7cb3f035f1bb40d7c973035f18540d7c2e9035f1e4422b41a1968606865a481a180b6068659881a18936068616a81a182ce0686076857a833b2d240cec3d30bdd063e0c7819d90262d220c7c809031f2cd40c7c873031f0b040c7c2b5031f2cdc0c7c2e9031f20240c7cb35031f00340c7cb43031f2ccc0c7c009031f21cc0c7c3c9031f28540c7c8130631061e54e83ea82f714a40bdc31b0ca9057e59b815f923e057e0af817a82fb209c365417b868a1e220bbc821166d05a659b816991a605a621c814280372cd400dcb330037061c00dca1f003728a400dc01b166d058e273898c82a32cfc0a8ced102a30994509414d8e760536241814d891205366d2814d8aee05366b8814d9b0e05366d0814d948e053670a814d8b860536708814d867605364648630828739140a1c73b0287120c0a1c489028714b40a1cda5028715dc0a1ce19028735c40a1cd87028736840a1ca47028738540a1c5c70287176c0a1c5e1028718940a1c5dd028717340a1ce0f0287170c0a1c5d9028729240a1cecb028718ac0a1c5f50287387c0a1c8c90287135c0a1c0c10d5904be3d3812f966604be1d6812f8d3604be10d8402821b11d4086cb8705a103163428574816f054c05bc1690d9102c65a180b1871610ca051c36701470df454a405f9f22017e302805f854a017e7f0805f8f26079a02ec66b13b900f6435805e805700ac598402f8a420392016c1cf12bd00ae1a286c6805317cc197401b814e006e4118ada80271a7c673400d816e0036599800d848e003602d800d801a004e0c18013965e004e4f18013845e004e121801387ca004e58a80138026006e081801b820a006e0dd801b82b2006e0b2801b97ba006e41f801b8cce1b7a009c00d002702dc009cb330027006c009cbdd0027061c015400d816e0036123800d80b60036598800d803600360b3800d97ba00360068013893600aa006c009001b204c006c0b7001b059c006c01b001b090c006c247001b016c006cb31001b2044006c7fd001b2784006cb15001b08bc006cbdd001b0534006c417001b00b4006c4b5001b3b44006cfe1001b028c006c029001b0314006d00b001b333c006cd7f001b) (ReplayFast.packedGroup 6 0x50620b814187ba05061f281418842050644581419f1605060a0833981820ce62af833995761a2219bc277066f016c19bc80d066f259419bcb3f066f1ed419bcb41066f249419bc371066f2ccc19bc71d066f0f2419bc74b066f1d3419bc195066f02ac19bc1c5066f0f9419bc6db066f242c19bc14110e902ae4b280ab967e02ae0ce80ab9e0a02ae5a080ab8b3602ae06d80ab895e02ae29080ab894e02ae7c580ab883602ae2d380ab938a02ae28080ab813602ae0a480ab81560cde26583368473249411cc21f0473223c11cc26504731e7c11ccec10473186411ccedb0473226411cc3e50473106c11cc5a704730b4411cc97f047308e419cc761067308fc58542bd80ee0af644182bd84b60af60e282bd86160af61f282bd80060af659686dc841b2d240ecc63b03b32ce40ecc2bf0bf9073631d81cd9672073602d81cd9666073602081cd8fc605e631d8179967205e615b8179966e05e6161887c82ef25e411d41219666048659b812183b204861fa812182f2098207eca6d1615029e59a82b48037294400dcb3500372ccc00dc177003703f400dcb3900370ad400dc1cd00370bfc00dc01b014f2cdc053c0a702432fd4174401b803604865a081218792048650a81218976048659f8121929e04820e6ca51039b2cd40e6cb33039b05dc0e6c5e7039b03f40e6cb39039b0ad40e6c3ab039b0734090cac902432944090c05b02432cc4090cb370243293c090cbf502430484106c6db041b1f74106c973041b1a74106c90312bd073652881cd966a073607e81cd9672073615a81cd966e07365fa81cd814e0ba20bbc0fd02ef2ce40bbcb4302ef29440bbcb3502ef0ad40bbcb3702ef029c0bbcb3302ef2fd40bbcaa502ef048456d410d968604362c4810d87ae0432090caa502432ce4090c1650243006c090cb4102432944090c05b02432cc4090cb3502432934090ca4f02432fd4090c3fb02430f24090c20302432854090c5e702430e2c090c3090243215c090c4230243280c090c5d5024312cc090c1cd02431f24090c56b041903f60358776814f2944053cb35014f2ccc053cbf5014f0b04053cb39014f1eac090401b94a2006e02d801b9662006e59a801b97ea006e07e801b9672006e00d80a79666029e31f80a78f56029e36380a78dbe029e0538177857a05da00dc0fd0037294400dcbf500370fec00dcb3300372ce400dc05b00372cc400dcb350037179c00dc7ab0037006c36f40fd94a203f602d80fd966203f659a80fd97ea03f607e833982ce0ce624d833996660ce63d58339943e0ce61b5833995b60ce619c848d8f662cda1b5ca5106d72cd416040fd94a203f659a80fd858203f652880fd97ea03f61fd80fd80b603f659880fd891a03f659780fd8c7203f605c80fd81fa0dae05d836b86d6124e59b84939666124e50f849395b6124e4168910891b016c246cb31091b2cd4246c0bd091b0dac246cb37091b2ccc246ca1f091b18fc246cadb091b1b1c246c82d12210d3e2bb834f869e12366d9848d8872368223ec10308fb2e1c0834475830a2a6a233c35908cf2c4c1cf44638aaa18f222fc7bd0865116609484598452109a228c7b508a31eac184443391da2cd2215cb3308571c5c09340a38af2028e39d80a38906028e06080a38566028e08d80a39b4a028e2bb80a39c32028e16d80a39b12028e6d080a3948e028e70a80a38b8e028e2ed80a38bc2028e31280a38bba028e2e680a38ada028e19d80a39c22028e2e180a38bb2028e52480a39d96028e31580a38bea028e14080a381460cfe16d833f8ada0cfe19d833f86b60cfe19f842b8972387a057c075015f01fc057c0af110502c650f80b181622d02123c2b1048f2aec123c56d048f0cec123c35b048d10862cd8421838a1f72207cb37081f2a94207c2e9081f1e3438044038616195215dc7bf05750fce36583f384aa162a1c3cb43070f0f841c3430b87ca0c2e1f4830a87e306dc51243e78212096a1f1c35b07c70d9c0c241a59ace06960d28d688437086c1f1c22511650f6610b83d9843a22ca1e7cec7030d0f1e59b83c790a22792185c30b167d05d60ba8b3682bf19bc0af40cd819a2cca1d8c95716910a7e0e7829e87432a9c56e439f954a0e7e273839f87922b6a18fcb39063f0b7c42c4223966e088e111831e864f2cd4193c215064d08361068b3486fb016c39641758e6605d20afc1d502bd0bc61788b3286f314345a44373878e2d0a1b5ca29166904360868b4286d3056434741898966062203bc07716490d8e02088d086bb002440c434989022afa14fc1d7053d0cd6409800886332d2418cc3e90b350c0e0b285a086032cd4180c7190603188c36542f78136096a172c9b505cb099439842d5967e0b5676882d5936a0e82168c3e50b3d0aa624387f6854b1204152c483054b35c4152cd87054b3684152c549054b365c152cabb054b0a44152cce701810a861cb80e4853f151414fc1b9166107160e2829f87c62d0a14ac619052b1c5414ac6730a810a1e2e082878b860a1e70f82879c1e0a1e25c82878c26291a140c2b305030a7c1c1426b949a09ae5078ade84d32f243b041ad8aae06b2131c5b904c70e8c131c2d9137d092e539824b9282229a066ca1b019909264218249967a0982123c367048f0a5c123c8d31c8d09160e082458d121c52121c65b0487)) (q (ReplayFast.packedGroup 6 0x2cdc0ecc9cb03b32a940ec42ed9f1a06fa161c055058712dc161c2c306350bae0e282eb93ae15ea16bc05b11cd0b464d6815c85870c2c17642bf80b60afe2c6815c856f13244fd403182ba00c604280318c7e00c20e8c20303a108e65238239868608e66d98239887215b2078c0f10db508de0e2823787f608de25b823795221bf2115c7db088108360e2820d87f60836270820d94fa15ea0ecc1dd02bd074e1b98b40839b0bac59f41a189d6074a0cacb13168505e602d8d0082bb016c59841578c16009a0aac22b0115049e59981278e32049a0a0c0bb02832f440824135921204d647d84a082631c74599408380b6020e5988083856a020e599808392de126a02dc05b010705e4041c05b0107020c098cbf702632b64098c63b15990456589884a816b36c42bb40ab94a202ae5a480ab896a02ae1ef861e80b718ec02dcb3900b70adc02dcb3700b72ccc02dcb8d00b7016c055ca5101572d24055ca590157296c055c3fb0157020c055c0ab016b105c05aca33016b0d8405acaa5016b02d408acb43022b2c4c08ac237022b0b7c08ac451022b134c08ac88f0f0102d602d80b594a202d65a480b5815602d61f283ec8157016c055ca5101572d24055c0ab016b0f9405acb43016b18ec05acb39016b0adc05acb37016b0b0c05ac083016b2a9416640ab815602d65a180b5810602d631d80b5967202d616180b5856e02d659b80b596260ba2055c05b01572944055cb49015718ec055cb390157187c055c4b501570adc055cb3701572ccc055ca5901570fec055c9c101572e34055cb3f0157167c055c2c301572a94055ca2101571384055c0ab016b020c05ac115016b114405ac271016b04c405ac2cd016b203405a41318c7604c659c8131924e04c620d81318b4e04c6589813192fe05ca08acb33022b016c08ac71d022b0adc08acb37022b2e3408ac781022b1d8408ac24f022b24ac08ac6b9022b2d0408ac053124d02ae31d80ab967202ae02d80ab94a202ae5a480ab810602ae0e280ab944202ae30f80ab8ab202ae0558115962604565a1811582ba04564948115896a045659f81159666045608a8131931604c62908131901a04c62368131816a04c6067840a822b016c08ac1c5022b09c408ac80d016b041405ac4d9016b04c405acb2f016b0e640ab40ab8c7602ae59c80ab810602ae16180ab856e02ae1748b36810718ec041cb3901070554041c20d010718ec041cb3901070734041c3c90107016c041cb3301072854041ca1b0107287c041ca0b01071c74041c04101070764041cb4101072494041c0ab01072cdc041caa50107020c05ac857016b262c05ac491016b1e6c05ac179016b0b7405acb3f016b0fec05aca5b016b1f5405ac23b016b067405ac9e5016b110405ac973016b038405ac78d016b0d1405ac411016b058405ac003016b140c05ac88d016b02d44dd40838c76020e59c8083841a020e59980839436020e50580839166020e02d8083901a020e4648083999e020e0558083966e020e1a480839ae2020e3fd8083954a020e21c80839c8a020e50f80839682020e4928083857e020e7028083890a020e70f808383b2020e80580839e0a020e02080838e3a020e50a80839b62020e73f80838f6a020e10180839afe020e16480839272020e70b80838b8a020e1c780838b9a020e2ed80839b4a020e04181158bc204562bb8115858604562aa81159b0e04567098115a03e045633f811582f2045626b81158b82045659f81159da204561fd811594b604563ea811586c2045644b81158342045650c81158bb2045631a8115833a04561ee81159f1604565248115911604562fa8115879e04560608115822a04d61a68135862e04d676d8135830a04d6760813586ce04d617282d6822b155408ac25b022b11bc08ac65d05e902ae15b8b38810718ec041ce7f0107016c041cb3901070834041cb3301071fec041ce1f01070afc041ce05010736c4041ca1b0107282c041c8b30107080c041cd7f01070b24041c9390107385c041c5c501073914041c5db01071784041cb37010710e4041cda5010715dc041ce1301071704041c5d901072924041c5f501072034041c8c90107333c041c349010735c4041cd870107135c041ca1901070f3c041cefd01071214041c38f01071734041cecb010718ac041c2e301070704041c7b50107287c041cb4101072494041c37101070764041d00b01072854041cfe101070104041c71d01070734041c3c901070b0c041d01f010705e4041c71501070fec041ca5b01071f54041c96501072cfc041ced1010708e4041c79b0107020c055c26101570fd4055c42701572154055c853015709dc055c70301571afc055c1350157340c055c2d101570504055c19501570cdc055c0ab022b25cc08acafb022b0f9408ac11506733f5c19ccf8b0673050c30c41418d7e05066818141826a050636b814182c20502168c59f05a30b4419cc60f0673186c19cc1c50d1905060ce81419b6205066bf81418592050649c81419c2e05062e281419c8a05062ed81418bc205065998141966e050621c81419b4a05062bb81419c2605062e081418bb2050652481418bea05064648141869205066b881419b0e050626b8141943205061e781419dfa05062428141871e05062e681419d960506315814185c605063b08141888e) (q (ReplayFast.packedGroup 6 0x2d04077d01f01df1a34077caa501df20bc077c37101df2564077c7e701df381c0b440699da201a619a80699cfe01a615a80699c8a01a66d88069966601a659b8069887201a62bc80698c4a01a62c380698e7601a62418069844e01a650d8069941601a6459806989e201a66d280698aee01a670c80698bba01a62e680699ae201a659f806993da01a61d680698ebe01a66bf80699b0e01a66d08069948e01a670a80698b8e01a62ed80698bc201a631a8069943e01a65a08069879201a61fa80698d9601a627d8069965e01a632f806984ee01a650a80699e0a01a620b8069889601a61e1806993ee01a65a48069946601a62be80698dfa01a619a80699cfe01a615a80699c8a01a659b80699b6201a65998069858201a680f806993c201a65a180699f1601a603480ef8a5e03be07782e788920b9e173844384be110e34684439112110e5528443905e110e1b884439612110e3f3844390a2110e70384439c3e2ad2113c2b5044f2cdc113c2c1044f10ac113c22708872cfc221c4430cbd089e15a8227966e089e21582278582089e11386998d321a6e5a4869b88860efa113c22715ad1a6615a8699966e1a66160869992ca1a664f58699951a1a663978ade8d2f0ad43d2425984c20966421825984b22b7a34acac90e051a4e1fd869393421a4e5fb8ad88d1f0cd4347cb390d1f1c242ad468da0161a360e0868d8e2a1a365a4868d8c321a3632b868d93ea3f82342c743093919f6584867d97e62c02170c20105c30b84184467b95b219ee5fa8ada865b0cb433dcbf5059d19e61d585308cef142435c425984b21e7217ec3a305fb0b6417e44319ef610c67bc8431886219de5a1837084d709ac3cb4675966e19d61a2867584ba19d61b285308ce7161c339c73b0ce7120c339c4890ce73b44339cb3f0ce71214339ce1f0ce72324339c6290ce70304339c5cd0ce70acc339cd870ce7369c339c34f0ce72524339ce190ce7384c339c5c50ce71704339c5db0ce71764339c5e10ce72924339c6350ce717d4339c2e30ce719cc33ac5d30ceb286433acec70ceb0f3c33acefd0ceb06c433ac85d0ceb099433ac77b04c119ce2c386738e7619ce2418673856619ce6c386738b7619ce70786738ce219ce2ff867387b219ce3bc867387ea19ce6d982808ce3152411c466f80aa145a267c35b099f009c267439b8bfe15b217ec39b05f919b65a1866d8ec619b6038898e89970214265c4fb09971434265cb2f09972d04265c38b09950dde16d83779b620dde59983778a920dde52383779c1e0dde2dd83778ba60dde50c83779d8e0dde541837786ce0dde1ad837786760dde2b6837786ee19b61ec87d6899f17fc26742fd85fa19b648c8478870f10641c3466b904619ae0d1877e8853035c214c65b085313ac214c3dd0853107c21446679666199e38e849a8c831cf4320c7450c8321fc22d463f913618fe45284a0856f0eac15bc399056f153c15b463d89d618f602680fe8c772cfc31dc60f0c7722844954639872e18e602985888c6f29ac31bca6d0bcd002e59b800b8756002a319c58b0a2518c6307849c867f13ec59742479686091e25d824783ba24fa0bccb9f08a105760bc815d848e057209ac13502b9028e0bc80a285cb05e419f428182f20a02105c2e502b9004e009815c80b7016c10540cd819a0572143c179050d083e107815c802b05e400a423380b608ca0f1c05b03c50a960bc82a486070c0c0ae41bb82f206ea317c7f102b902de02d80b68c47245c0ae411780b6045a02ec05d02b9058e0b1815c80df01bc0ae401180b60042050c05b014100d601a815c8c27016c366415f82be0572015c05b0055023e02d808e829b05e40a6403f807e0572302c05b12bd05a60bc816982d205720a1c179028506e60dc815c801b016c006438382f20e0a2ffc17915750ace0bc82b2890705e4241400f82f2003a1cac39502b90ee61dc815c8bf3016c37945f380b6289a2f8c05b0f710186030815c870305e41c045ef80b625c22f3c73102b90496092815c8bbf27240ae45c980b6277a2dac7f302b916be02d88d48b43016c4bb459f80b6257a2c6c8c502b9162e479815c8b0f234c0ae457f80b621322b7c05b11e115ae34f815c8acf1c9c0ae434b869605720bac17502b9159602d88e68ac720c40ae455380b61f7a2a7c82502b9018e0bc8062825b05e4096437782f20dda16dc17905b50dfe0bc837e852f05e414b454d869605721a2c34502b91426284815c823f047c0ae40b980b602e21d9c3b302b9127e02d849e894312840ae44c180b6130224ec49d02b9126e24d815c88ff016c23f442580b61092227c44f02b9115e02d845688ab016c22a443b887605722a2c63302b91506317815c8a77016c36645338d32057217dc2fb02b914c602d86c88a3b1bbc0ae450d8c7e0572282c63902b913ee31b815c89ef1b9c0ae44ef8cea0572274c67d02b9130e371815c89771bac0ae44b38de20572252c6c102b9124e5e7815c891b19bc0ae446f8ce2057220dc67702b91046352815c88171a840ae43df8d2e05721ebc6bb02b90eae351815c87331a740ae436b80b613ea1b0c05b0d8d0d2602d86c486871a540ae42638e16098a19ccb1309ed0cde0ae833796860cde33a83378cd60cde49f805c805b016c016c1d700590bd60ae82f582b227320ecc15d03b3) (ReplayFast.packedGroup 6 0x37600980dd956e037609180dd966a037673f80dd9c8e037670f80dd9c0a03766d880dd9192037645980dd9afe037666780dd854a037652380dd9c1e03762dd80dd8ba6037650c80dd9f16037680580dd82d603763e980dc82d70b240b5c93902d7385c0b5c5c502d7176c0b5c5e102d712140b5c38f02d717340b5c48102d7120c0b5cd7102d7361c0b5cda702d715dc0b5ce1302d717040b5c5d902d729240b5cecb02d718ac0b5c3cf02d717d40b5c37102d728540b5cfe102d7286c0b5cf0502d72d040b5d01f02d7000c0b5c0b702d71f040b5c16b048b096c122c78d048b1e7c122c60b048b0d34122c591048b3664122c619048b04b4122c2ad048b1c54122cedd0df1037634680dd84a2037656b80dd9436037645980dd8be2037632280dd999e03761fc80dd968203763da80dd89fa03765a480dd942a037610180dd836a037646480dd95ba037655280dd966e037600980dd818203762ff80dd8cae037603580dd9cfe037670280dd9b6203766bf80dd8592037649c80dd9c2e037670f80dd8b8a037672380dd8bb603762f080dd8902037624180dd9ae203766c380dd9b4e03762bb80dd9c2603762e080dd8bb2037652480dd8bea037624280dd871e03762e680dd9d96037631580dd85c6037615280dd948e037670780dd8b7603762e980dd943203761e780dd9dfa037655b80dd824603767c580dd86e2037617980dd85fe037610080dd840e037659a80dda016037680f80dd84ba037646080dd8992037607080dd936a03761cb80dd81ba091626c824589ba09161f482458aaa0916768824481bb26d406ecec101bb3c1406ece0501bb36c406ec2c901bb24e406ece1701bb171406ec5db01bb178406ec8c901bb120406ec48301bb35c406ecd8701bb369c06ec57701bb384c06ec5c101bb176406eca4901bb17d406ec3cf01bb3bf406ec70b01bb121406ec38f01bb173406ececb01bb18ac06ec37101bb285406ecfe101bb286c06ec3c901bb2d0406ed01f01bb035406ec65b01bb1ffc06ec0d901bb037421bc34d086f3bdc21bcabd086f184421bcf95086f090c21bc843086f1f5c21bc301086f066c21bc085086f182c21bc36f086f04b421bc323086f3b7421bc8e104b33bcc12cca690529090e53a88a6836b1fec59a412389fa048e5a481238be2048e34681238c8a048e1f2812387f2048e5a0812395ae048e1c5812385e6048e17f81238792048e59a812389a6048e1008123840e048e56e81238f6a048e03681238866048e09181b58ff606d615d81b583aa06d614281b58d6606d655281b5823e06d659781b58486136208fcb37023f2cd408fc4fb023f159408fc301023f1b2c08fc531023f130c08fc223023f04e408fc11f036901b61f2806d968201b61c5806d887601b620d806d828201b6144806d965e01b6067806d90f601b2091c4fd02472d24091c5f102471a34091c64502470f94091c2f302470bfc091cad702470f24091c3f902472cd4091c4d302471ed4091cb41024710cc091c7fb02470aec091c6b30247048c12cc6cb04b313ec12ccb2f04b3136412cc0cf04b3065c12cc87b0b4d065e27d8197965e065e5a081978716065e22981978ca2065e265865a82471a34091cadd024713f4091cb4902472b5c091c5f102472cd4091c7fb02472a94091cb37024710cc091c2bb02470f94091c3f902472d04091c38b02470bcc091c2ff02470944091ca1b0247134c091c2010247081c091c7b502471e34091c19702470d24091c53102470964091c0b70247130c091c99d024704e4091c25d0247088c091ca7502471f3c091c7d102471cfc091c6b502471ac4091c2910247048c21bc56b086f1dfc21bc66b086f104c21bca3f086f11dc21bcb03086f173c21bc4370ef91a365a1868d8be21a3659a868d89fa1a365a4868d8f6a1a361fc868d96821a361c5868d866e1a36269868d8c8a1a360b2868d87ca1a3609e868d95ba1a36072868d88261a3604a868d85e61a363fd868d8cb61a3655b868d954a1a3626c868d82821a3659b868d965e1a36219868d831a1a3627d868d8aca1a3605b868d8d661a36180868d8d961a36298868d823e1a36111868d82721a360b681b48ce32ce415a45f1866a17c659c85f195ba17c615a85f1966e2a920a4c149122913f619b84fd901e13f659a84fd856a13f659b882e827b04f45a1444387120822015c50d005504be599812f8a1a04ba19bc33516710b9e2ec82e7870a0b9e72382e78b760b9e3388e0e834b35a40d2cd67034b069427e42278a1a0d820aac3e5020903be59f80ef8d1603be0aa86b880a30144077c757044d01a65a180698be201a62128069897601a61d5833680a30144034c41700d32f7c18c40519666014650f80519682014650a8051882e014659f805193ee014637e805181de014603480518f6a0142077c41701df2cfc077c9f701df0b04077c2b501df2784077cb4301df3e2c077c4bb01df333c077c9f701df105c077c57d01df2ccc077ca0b01df197c077c27701df27b4077c3ad01df286c077cb3701df0fd4077cb4901df0cd4077ce7f01df36c4077ca1f01df2d04077c3c901df1d7c077c75701df35fc077c6cb01df13ec077c3d701df2cbc077c44b01df0f0c077c55501df286c077cb3701df27b4077c3f501df27dc077ca0b01df22cc077ca1f01df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc091c3350779047e06e811f905e273a088c54f0223078c088c75b022322bc59740dd866a2ce2040c0bb010302f4040c33f06d5002627e8009810200260048b3881031a34040c25101032b5c040ca1b010322cc040ca1501032b74040c5f101033814040c48501032cd4040c4fd0103402c040cb4901031ed4040c3f901033c14040d01f010301ac040c2030103134c040ce7f010336c4040cd7f01031914040c2c90103333c040c93901030bcc040ce17010306d4040ce1f01032324040c5c501032adc040caa501031204040c38f0103048c040cb370103391c040c48301031734040cf8b01030a94040c5db010335c4040ca4701031784040cd870103383c040cda7010316ec040c5770103174c040ce1301032864040c5c101031764040ca49010317d4040cecb01030f3c040c62b0103020406ecb2f01bb13ec06ec5df01bb159406ec41b01bb1b2c06ec53101bb02dc06ec2bb01bb130c06ec30101bb04e406ec6b301bb210c06ec22301bb047c06ec7cf01bb1f4406ec28501bb1cfc06ec75301bb1ad406ec25d01bb038406ec6b101bb29d406ec8ab01bb0a4406ecec101bb1dfc06ec66b01bb04fc06eca3f01bb0cac06ecb0301bb3bb406ec55501bb0c5c06ec67f0221020603580819cfe02062f880819c0a0206346808195ae020650a80819b6202061288081943602064598081840602066bf80818592020649c80819c2e02061fc80818f6a020627e8081969202063228081836a020670f80818b8a020656e8081954a020672380818bb602062f08081890a02061c780818b9a02066678081919202062408081890602066b880819b0e02066d380818aee020670980818b8202062ec80819492020676580818c5602061d08081966e02061528081948e020670780818b7602062e980819432020655b8081824602067c5808186e20206179808185fe02061e48081966a020626980819fc2020680f8081804a020606e808189f602062ef80818836020605b808185760206359811e804b0804012c207004b402c012cb49004b01c4012c073004b0f74012c4d9004b18f4012c0d3004b2c5c012c02501030704040c71501031864040cfd501032384040c511010314e42cd4025968200961908025969200961ee80258402009610380258aaa0096325802586f2009604080258a42009628880258a4a0096012816b92ce178a06ec5f101bb1a3406ec64501bb0fe406ecb4101bb2b5c06eca1501bb13f406ecb4901bb195c06ec06b01bb39fc06ece0501bb36c406ec25101bb286c06ec8b301bb080c06ecd7f01bb0b2406ec93901bb385c06ec7b501bb06d406ece1f01bb171406ecadd01bb2a9406ece4701bb176c06ec5e101bb121406ec38f01bb173406ecccf01bb232406ec48101bb120c06ecd7101bb361c06ecda701bb15dc06ece1301bb170406ec5d901bb292406ececb01bb18ac06ecb3701bb0a9406eca4701bb383c06ec5bb01bb174c06eca1901bb2adc06ec12301bb3e2c06ec37101bb0bcc06ecb3501bb134c06ecfe101bb402c06ed01f01bb03740b5c4e902d725140b5c43302d706340b5c65902d71acc0b5c16b048b0914156c619055b1c54156c1c1055b2bc4156c555055b1b74156c30d11ed09162da82458bea09162c8824587ce0dda0b5cfd702d71e7c0b5caeb02d706440b5c8f70db903762f880dd8d1a037632280dd87f203765a080dd95ae037650a80dd89fa03765a480dd8cae037603580dd9cfe037670280dd9b62037612880dd9436037645980dd840603766bf80dd8592037649c80dd9c2e03760da80dd9c3e03762e280dd95ba037655280dd9c8e03762ed80dd8bc2037666780dd9192037624080dd890603766b880dd9b0e03766d380dd8aee037670980dd8b8203762ec80dd949203762fa80dd890a03761c780dd8b9a037676580dd8c56037617180dd966e037615280dd948e037670780dd8b7603762e980dd943203761e780dd9dfa037655b80dd824603767c580dd86e2037617f80dd966a037626980dda016037678280dda03e037600980dd818203762ff80dd81ba05ae0c6816b844205ae05d816b887605ae331816b80ee05ae4da816b9da205ae12d816b9d8205ae344816b9db605ae1a6875c81bb1a3406ec25101bb2b5c06eca1b01bb22cc06ec5f101bb191406ecccf01bb0fe406ecb4101bb13f406ecb4901bb285406ec20301bb06d406ec8c901bb2b7406ecaa501bb2cdc06ec01301bb030406ec5ff01bb195c06ec06b01bb39fc06ece0501bb36c406ecd7f01bb0b2406ec93901bb385c06ece1f01bb171406ece4701bb176c06ec5e101bb120406ec48301bb35c406ecd8701bb369c06ec57701bb384c06ec5c101bb176406eca4901bb17d406ec48501bb0e3c06ec5cd01bb3b2c06ec62b01bb0b8c06ec2a501bb291c06ece0f01bb16ec06ec5d301bb286406ec3cf01bb3bf406ecab701bb048c06ecf8b01bb0dc406ec2f301bb0bfc06ecb3501bb134c06ed00b01bb3c1406ed01f01bb03740b5c6c302d702ec0b5c43b02d7198c0b5c9b502d73b440b5cec102d71a240b5cedb02d71c540b5c1c102d715540b5c31702d71aa413f40dd8d1a037603580dd8be2037632280dd85e6037627e80dd969203761fc80dd84a2037656b80dd9436037610180dd836a037635980dd95ba037655280dd966e) (ReplayFast.packedGroup 6 0x5561b3815581c205560c281558db2055636e8155862e05560d581559dd605562df8155868e05561a9815580b205562ae844e80c72cd4031c33500c72ce4160402d955600b659a802d866a00b659c802d858200b659a802d866a00b673f802d9c0e00b66d8802d966600b621c802d8af200b670b802d890a00b6722802d8bba00b62e6802d875600b64ac802d9c3e00b62e2802d8bb600b62f0802d824600b6381802d900e00b6380802d967200b616e802da01200b65a4802d800e00b6782802d968200b614f802d8e7600b6241802d83be00b60e7802d8f4200b6002802da03e00b61b5802d865a00b61fd802d97ea00b6526802d942a00b6505802d9fc200b6459802d88ba00b6278802d9ae200b66d2802d8aee00b6709802d8b8200b62ec802d949200b62fa802d824200b60b3802d80a200b640b802d999e00b6464802d818200b60cf802d8bfe00b626b802d943200b61e7802d9d8e00b677e802d8e1600b6016806382b2018e0b780638612018e170806388a2018e1018063840e018e36580639afe018e27d80638a82018e2a280638ada018e59780638676018e0c580638302018e1ad806381e6018e1b380639dee018e0c28063957a018e23280639de6018e308806390a6018e4db806394d2018e38a8063873a018e54f80639f2e018e2fb80638c06018e13d806383ce018e7c580639f26018e06180638cca018e14e8063803a018e59f80639da2018e31080638abe018a016c335005b2ccc016cb49005b0cb4016c167005b2fd4016c3ab005b2ce4016c1df005b073c016c005005b00b40aac0b902ab0d840aac01b02ab2cbc0aac57502ab1e3c0aac68302ab0b1c0aac32702ab06440aac76102ab2a3c0aac05902ab14641dd4121966a048612981218176048633c812189f6048605e8b2e810713ec062402b961e0372003cb33000f001c015c3351671001e0158007966a001e1608007800e020e5a180838a0a2c4a015c50d0057075c015c1cf00570cd4015c08300570484015cb37005700ac0aac0c502ab05640aac30902ab0b7c0aac7d30015048609082b88107020c0aac50d02ab287c0aac7b5025104860038121968604865318b128107020c090c50d0243001c090cb4302430b4c090c2df02432cdc090cab10243002c090c3ab02430314090c70102431f64090c78b02432cd4090c2c10599020e00380838242020e0aa808382b2020e22880838cce020e04181fd966a07f659b81fd87560fe20aaca1f02ab075c0aac1cf02ab00ac0aac23302ab089c0aacb3702ab07f40aac2b502ab14dc56c41218582048638e8b34818b0eac2984007866a001e59c80079666001e286800783be001e0028007839e001e50f8007818a001e23580078176001e15c8007966e001e1d580079556001e047800787ce001e0ac80079072001e16080078b6e001e59a80078966001e597800780ae001e33380079222001e0da8007967e001e3da800788a2001e2ad8007800e0486285812185be04860aa8121824211ce587847388e608ea0aacb4902ab13f40aa446b818a11ae19a846b967211ae599846b8a1a11ae33c846a818b2ccc062c335018b2ce4062c499018b0eac062cb37018b0b4c062c0c5099b133428bc2330a2f056404144cd97a2029a24ccb330933287c24cc33509332ce424cc50d09330d8424cc5310933056424cc0bb0933124c24cc0c50933194c24cc67b09332b6424ccb4909330fec24cc3e50933041424cc2710af50f4602b83d187a2230a190ca5101b90c7628b831d89b20c76461831d80b20c765ad831d819e0c7606b831d8cb60c76345831d8cda0c7643d831d86420c764d1831d945a0c761fd80dc818b0cd4062c4cd018b0594062c1cf018b077c062c309018b1ed4062cb33018b126c062c50d018b1264062c083018b199c062c721018b2cdc062c31d018b0cb4062c679018b031419744998f6a126229bc7e9166914162d4850583fa0fe21f3c3ab07cd13f613884ec89671414259c41b0a6111ae59b82b888a72ce4229c50d08a7287c229c4d108a70c24229cb130c9d10de6bf8280833f361c0cfcd89033f35fc0cfc19f0bfd0fe65a183f985f20fe625983f996720fe61fc8437966e0ad21fcca1f07f30b3c58943e78a1a0f9e0eb83e7839e0f9e1d0802a8107063404143a1892614c21bcc53716910dde70383778fce38121b5c11f0673010456c42f98a1a0d82014c235005300a417c430d87f60c36349830d8082047a183c82b0a750c065898ada85fb2ccc17ec7e705fb0b0417ec0dd05fb010417ecbf715b10ab66c38da6852336942bb42518b720bf2044ca17011109161e7824583620916451830684470eac36c41e389421c020dac80f09fd06363da818d8f560ef20b5c9ab069104fe214813f87ca04fe0b284d8824718ac091c6350247288c76441179672045e0b2850a81bb2ccc004c11f00130374004c12300132d0c004c33900132b5c004c3c900132cd4004c71d0013002408bc3f9022f2d0408bc2f5022f0b5c08bcb2f022f203c08bcb49022f195c08bc117027f1bb409fc1c9027f251409fc4e9027f25f409fc2bf027f05ec09fc495027f11ac09fc659027f18cc09fc78f11e9045e08f8117966a045e091811785ae045e59781178e3a045e1fc81179682045e08b865682470374091c16502470024091c82f0247)) (q (ReplayFast.packedGroup 6 0x4864b08b38805b2cd4016c335005b2ce4016c02d02432cdc15a411f94d6047e5158b0a805b4024016cb49005b00b408fc1c1023f047c090d01f02431c54090cb3502430cd4090ce7f0243381c090cdb102432ccc090c439024315e4090ce1702431214090c29f02431cec090c48302430cb4090ca0b024300ac090ca4d024322cc090c4f102433694090c5770243384c090c5c702430e3c090c5cd02430554090c8510243387c090c5c102430e34090c5e10243048c090c8550243214c090cd7102432854090cfe102430fec090cb3902430f24090cb0f02432ac4090c3ab0243001c090cf0502432d04090c1df0243073c090c7a10243075c090c05102430ad4090ce4502431764090ca49024317d4090c2e3024304840abc21502af084c0abc21102af08c40abc22f02af201c0abc57f02af179c0abc76902af1dbc0abc78d02af0a2c0abc79f02af19e40abc61902af124c0abcccf02af23240abc0c102af067c0abc4d702af28640abc3cf02af3b1c0abcefd02af055c0bfcb4302ff3e2c0bfc51d02ff129c0bfc85d02ff12c4189415782b2055e1fd8157966a055e19a81579672055e00381579682055e00281578ec6055e31381578802055e20981578622055e31c8157876e055e547883a82432cd4090c335024339fc090ce07024336c4090cb33024310e4090c29f02431cec090c48302430cb4090ca0b024300ac090ca4d024322cc090c4f102433694090c5770243384c090c15502432144090ce1f02431704090cb3902430ad4090ce4502431764090ca4902430fec090cb0f02430144090c5790243385c090c4850243171c090c38f02431734090c38d02431784090c12302432154090c85302430b7c090cd7102432854090cfe102432ac4090c3ab02430014090c1cf0243077c090c17f024313ec090c54102431514090c78d02431e44090c78f02432cbc090c2fb02430054090c12102af062c0abc18102af060c0abcd7f02af361c0abc4d702af28640abc15703573e340d5c0e103571b640d5c19b03571fe40d5c58b0357070c585419b84d2066e3b0819b80b214620abc5f502af0f3c0abcefd02af3b1c0abc02b02af29340abc8e102af18640abc2e302af2c3c0abc33502af2ce40abcb3302af001c0abcf0502af2d040abc1df02af073c0abc7a102af00140abc4a702af21740abc28b02af015c0abc24902af14640abc19104d1005659780159d96005659a8015866a005673f80159b62005659980159c0e005600380159e0a00565a0801583be00560e780158f42005614f80159f16005605e801584a6005642f8015831600560c1801591c200566bf80158c3200566c3801589ae005650c8015894e005614580158492005600a81578336055a0bfcb3502ff0cd40bfce0702ff36c40bfcb3302ff10e40bfca0b02ff29340bfc8b302ff2ce40bfc2b502ff0fec0bfcb0f02ff01440bfca1502ff3f840bfcab102ff19e40bfc08f02ff02ec0bfc15902ff124c0bfc25302ff333c0bfc16702ff05fc0d5cf8b03572ce40d5c2b5035728540d5cfe10357282c0d5c8b3035739fc0d5c1df0357073c0d5c7a103570a7c0d5c309035711440d5c20303571a5c0d5cd7f0357087c0d5c14314f505fe0b3817f999e05fe59a817f866a05fe73f817f9b6205fe599817f9c0e05fe0ef817f839e05fe3d0817f800a05fe061817f8c4e05fe184817f88a205fe0e3817f8ec205fe365817f9afe05fe53f817f82fe06ae32381ab8f3e06ae58581ab8c3206ae4b681ab9f1a05a20aacb3502ab2ccc0aac32d02ab28540aac02b02ab0fec0aac33502ab2ce40aac3c902ab29340aacb0f02ab2ac40aac3ab02ab001c0aacb4102ab00140aac05102ab0ad40aac40f02ab1c040aac67902ab023c0aac76902ab1e2c0aac78702ab0fd40aac15902ab124c0aac58502ab29ac0aac96d02ab2c240aacb4302ab131c0aac23f02ab0e2c0aac62702ab108c3b0411f966a047e19a811f96720b02031c191064d00b659a802d866a00b6016806396720ad2016cb35005b0cd4016cb39005b0b74016cb33005b0eac016cb49005b001c016cb41005b0014016c02d00c71da4031c77100c7018c08fc32d023f010408fc11f02ab286c0aac78d02ab1e2c0aac78702ab14c40aac3fb02ab023c0aac3bf02ab02ec0aac15902ab124c0aac30902ab080c0aac1550357189c0d5c38b03572a3c0d5c7610357224c0d5c2ef03570d5c0d5c763035719b40d5c413035728b40d5c3db035726a441d4155966a055619a81559cfe055670381559b62055659981558872055614f81558e7605562418155805a05563b8815580c605565a48155865a055650d81559166055627881559b4a05562bb81559c2605566b88155967205561d581558f1a05562988155811e0556249815591920556667815581820556143815585ba055650a815582b2055618481558406055621b8155870a055652481559c8a05562e98155943205561e781558af2055670b81558b8e05561c68155854605562fa8155890a05562ee81558b9a055609181559afe05562ff81558ada055619d8155840e05561708155817605563b48155877e05560208155823e05565558155a03e05568048155800e05567828155968205560ef8155839e05565a181559f16055626181558a3a05565478155921a055670f815586b6) (q (ReplayFast.packedGroup 6 0x10e50c80438316010e42f804382ce010e0168043a03e010e003804383be010e0e780438f42010e02180ad968602b67c680ad815a031e48080c78cf6031e58880c7a016031e7f080c79386031e12f80c7837e031e05280c782ae031e5a180c7966a031e19a80c79672031e59980c79556031e1b580c787f6031e01680c787ca192a056c007015b3c14056cb35015b0cd4056ce7f015b2ce4056cb33015b0054056c077015b084c056c157015b2aac056c36b015b0fec056c2b5015b3914056ce07015b36c4056c439015b15e4056ce17015b0a7c056c73b015b120c056cd7f015b1224056c2b3015b067c056cda7015b0d3c056ce13015b171c056c5db015b1784056c287015b1764056ca49015b17d4056c437015b174c056ca19015b0f3c056cefd015b1c2c056cec7015b1214056c5dd015b1734056c123015b407c056c02d015b2d04056c1df015b073c056c7a1015b0014056ca15015b286c056c041015b282c056cfe1015b22cc056c8e1015b0144056c5ff015b066c056c56d015b0d8c056c877015b0f04056c1ad015b0cec056ce1f015b22b4056c25f015b129c056c35b015b0704056c889018d010e59a8043866a010e73f80439c0e010e6d880439666010e21c80438af2010e70b8043890a010e59c8043802a010e03b80438426010e0ab80439556010e1b5804387f6010e15a80439c8a010e2ee80438b9a010e14f80438e76010e241804384a6010e06d8043965e010e0c180439afe010e24480438212010e01380438566010e0cf80439b4e010e1a780439c26010e2e380438bb6010e2f080438246010e14380438bb2010e52480438bea010e1718043886e010e2e980439432010e76380438316010e42f804382ce010e002804381be010e80f8043805a010e00380439e0a010e0ef8043839e010e3d080438d5e010e25d80439fc2010e6678043815e010e05680438786010e172804387ca010e02c804386ce010e7c58043808606563068195a016065658981958c32065656d819580a2065638a8195943606563b08195912606560e0819586c6065643b88ac81b72cd406dc01501b701dc06dc21301b70cd406dcb3901b72ccc06dc15701b72aac06dc36b01b70fec06dc25301b7059c06dc02d01b7001406dc4fb01b7031406dc46f01b702bc06dc65b01b7071406dc3e501b70fa406dc10701b72d0c06dcb3f01b7016406dc4c301b7147406dc0c901b7033406dc6cb01b704a406dc25501b71da406dc08b01b7197c06dc3a701b7072c06dc8fb0b7d032659a80c9866a032659c80c9966603260ab80c99556032615a80c9839e03260eb80c983be032622880c985be032601f80c98f0e0c02021cb3500872ccc021c15700870cd4021cb3900870dac021ca93005900560ab8015966a00565998015866a005659c8015805a00560218015966e0056551801586d60056549801480872ce4021cb350569005659a80159666005600a8043965e010e27d8043805a010e0e78043818a010e04780438176010e237804382b2010e1ee80438762010e082804384e2010e13c804388a2010e0668043865e010e1ae80438eea207200ac02d002b2cd400ac53d002b2ccc00ac335002b2ce400ac157002b407c00ace7f002b36c400ace07002b121400ac007002b3c1400acb41002b0a7c00ac73b002b120c00ac1df002b073c00ac7a1002b032400ac3d5002b029c00ac85f002b2d0c00acf8b002b2cdc00ace45002b0eac00ac439002b2aac00ac579002b1abc00ace17002b3f8400ac5dd002b010c00ac5cd002b005406dc42501b711fc06dcccf01b7056406dc8c901b70f7406dc0c101b725ac06dc2b301b7067c06dc43701b7046c06dcda701b70d3c06dc5d301b7384c06dca1901b7171c06dc28701b7176c06dc5d901b7178406dca4901b7048c06dc19501b7402c06dc8bb01b7036c0e1c1c10357129c38a4195966a065619a819596720656599819582ae06561b58195952600b200acb35002b2ccc00ac335002b2ce400ac157002b00b400ac53d002b029c00ac007002b2d0400ac3d5002b2d0c00acb37002b0eac00ac4fb002b39fc00ace45002b381c00ac485002b36c400ac439002b15e400ace17002b177400ac5cd002b2aac00ac6af002b3f8400ad01f002b0a7c00ac73b002b120c00ac301002b2c4c00aca1b002b282c00ac78d002b22cc00ac959002b201c00ac2fb002b13c400acd71002b387c00acda5002b171400ac577002b176c00ace13002b178400ac5c1002b048c00ac5d9002b292400ac015032b06540d5d00b03571c540d5c8bb0381065659a8195866a065659c8195966606560ab8195805a06560538195966e0656555819595260daa03bcb3500ef2ccc03bc33500ef2ce403bc02d00ef055c03bc00500ef096c03bc1ab00ef0b7403bc2d300ef0b7c03bcb3700ef0c3403bc3ab00ef01dc0cac155032b103c0cac3cb032906ae19a81ab967206ae0d581c3966e029a0d5c02d03572cd40d5c33503572ce40d5cb3303570eac0d5caab0357029c0d5c1ab038701dc0e1c78d038725640e1c8070d6501de1d58077805a01de062807786c201de05d807782b201de249807683572cd40d5c33503572ce40d5cb330357055c0d5caab03570dac0d5c3fb03570cb40ce417f966e05fe1d5857e82af2cd40abc33502af2ce41604121866a) (ReplayFast.packedGroup 6 0x24e4007c625001f081c007c015001f0804007c06b001f39fc007c2d3001f391c007c007001f3c14007cb41001f077c007c1cf001f1e84007c005001f017c007d01f001f018c007c3fb001f0ddc007ca59001f385c007c301001f1774007c3c9001f282c007c5cd001f22cc007cd71001f361c007cda7001f02d4007ce13001f01dc007c5c7001f0564007c4bb001f176c007cccf001f1784007c8c9001f0674007c2a5001f048c007c7fb001f13ac007ca47001f387c007ce0f001f1704007c5bb001f1764007c5d3001f2924007ca19001f17d4007c3cf001f003c026c025009b196c026c25b009b041c026c109009b013403cc1bb00f322fc03cc33b00f30f8c0164077839e01de0ef807781c201de589807787f601de19b8077802a01de0038077968201de0028077901a01de32b8077833a01de078807785fe01de570807789d601de0e280778596220a031c33901b9017e19b805f966e0ae2021c33700872854021cb1100872b6c15c402d9dfa00b6385802d9df200b655e802d8c2200b67ca802d9de600b618b802d94d200b60e0802d873a00b602f8714802b0cd400ac015005b2cdc016cb39014d005659a8015866a005659c801580c600564808015962200560318015816600568058015966a005619a80159cfe005670380159b6200565998015887200562bc80159c2e005624280159672005600a802d80ee00b6109802d82ae00b61d5802d955600b61b5802d87f600b615a802d9c8a00b62ee802d8b9a00b614f802d8e7600b6241802d80f200b6056802d84a600b6021802d82b200b605c802d965e00b60c1802d9afe00b6244802d821200b6013802d856600b60cf802d9b4e00b61a7802d9c2600b62e3802d8bb600b62f0802d824600b6143802d8bb200b6524802d886e00b62e9802d943200b60c5802d90be00b617f802d805a023e003808f9682023e0ef808f839e023e3d0808f9fc2023e4e1808f84be023e26f808f8922023e59f808f811e031e2aa80c78892031e17580c78a560ffa047d01f011f0294047c30105d9018e0598063966a018e00a806380ee018e1098063866a018e59c80639666018e0ab80639556018e1b5806387f6018e03c8063815a018e12980638756018e021806382b2018e05c8063965e018e0c18063811e018e17f806382ce018e15a8063805a018e00380639682018e0028063839e018e0ef80638792018e50a80639436018e02080638f1e018e3c6806382fe018e2488063865e018e028806392b2018e59f806394c2018e5708063858e018e031819a81672cd4059c33501672ce4059cb330167055c059caab01670dac059ca930059010e59a8043866a010e59c80439666010e0ab80439556010e1b58043805a010e05980439526010a059cb3501672ccc059c33501672ce4059ca1501672c444804043966a010e00a804380ee010e1098043866a010e59c80439666010e0ab80439556010e1b5804387f6010e03c8043815a010e12980438756010e02180b3817202ce59780b3830602ce04780b382ce02ce15a80b3800a02ce0e780b383be02ce05980c79f16031e7c680c78192031e18080c79626031e50d80c78f1a031e0bf80c780a2031e19780c792b2031e0cd80c794c2031e0c880c7858e0c9a059c00701672cd4059c015016701dc059c21301670cd4059cb3901672ccc059c15701672aac059c36b01670fec059c079016702b4059c25301670eac059c043016702e4059cb2f0167062c059c85f016700b4059c9c30167097c059cfe10167402c059ce7f01670ad4059ce450167381c059cdb1016710e4059c5790167385c059c29f01671cec059c4830167060c059cd7f01671224059c1090167009c059c2b30167067c059cda701670d3c059ce130167171c059c5db01671784059c28701671764059ca49016710dc059c5d301672864059c48501671774059c5cd0167048c059c1670167407c059c1df0167073c059c7a1016706fc059c0a501671554059c2dd01671804059c32501671144059cb3f01671974059c893126502b600280ad817602b605980ad867e0312021cb3500870cd4021ce7f0087381c021cdb100872ccc021c439008715e4021ce1700871214021cb3900870054021c0770087084c021c15700872aac021c36b00870fec021c2b500873914021c5dd00871734021c02d0087407c021c00700873c14021cb4100870a7c021c73b0087120c021c1df0087073c021c7a10087094c021c0db00872cbc021c1090087217c021c18b0087060c021c027008735fc021c43700870acc021c19f00871224021c5d30087369c021c34f00872864021ce130087171c021c2870087176c021c5d900871784021ca490087048c021c043015b1ebc056c451015b0324056cfe1015b0b74056c2df015b3e34056c1c1015b0554056d00b015b270c0d54043966a010e19a80439cfe010e70380439b62010e59980438872010e2bc80439c2e010e24280439672010e00a804380ee010e109804382ae010e555804386d6010e1fd8043856a010e72280438bba010e2e68043853e010e39d80438906010e129804381b6010e59780438306010e6bf80438912010e0848043804e010e1598043833e010e6d38043869e010e70980438b8e010e2ed80438bc2010e0918043850e010e2ec80439492010e21b80438ba6)))) (q (q (ReplayFast.packedGroup 6 0x13619a804d877a01360b2804c802f2c4400b404d966e0136551804d80020136021804d866a01361de804d82b2013615c804d809a01ae5a18b12809b2d0c026c6af009b001c026cb41009b073c026c1df009b2b6c026c3c9009b1244026cae1167d010e19a8b3880432ce4010c1ff0029005e50a8ada80030cdc000c20300032cdc000c33700030b4c000caa30003000400bc021002f005c021c043009b0054026ca51009b402c026c377009b1214026ca59009b0fec026c06b009b39fc026ce47009b001c026cf05009b2d04026c29f009b1cec026c483009b077c026c1cf009b1e84026cd7f009b06d4026c489009b187c026c64b009b0704026c04d00ef285403bca0b00ef2b5403bcfe100ef22cc03bc7fb00ef407c03bc20100ef081c03bc0ab00ef12bc03bcd7100ef387c03bc71500ef36c403bcb3f00ef3b4403bc3a900ef238403bcd8700ef18a403bc93900ef203403bc61900ef368403bc5cd00ef385c03bcccf00ef291c03bc5c500ef232403bc14d00ef383c03bc5db00ef030403bc28d00ef176403bc38300ef178403bc5ff00ef292403bc5d300ef048c03bc56d00ef17d403bca1900ef0cec03bc2e300ef0f3c03bc35b00ef3bf403bc36700ef1c2c03bc18500ef3be403bc10b00ef2af403bc58300ef184403bc26500ef11e403bc26100ef3e5c03bc27700ef0e7403bc0f314dd013656d82b880870054021ca5100870cdc021c7b500870104021cb1300870134021c567165d005e59b80179546005e00080178042005e19b801780d6005e73f80179686005e1008017840e005e10180179b62005e58980179c8e005e1bb8017890a005e14f80178e76005e24180179afe005e24480179272005e70b80178bba005e2e68017966e005e00a801794b2005e15c80179546005e56d80179416005e45980179ae2005e6c380179b4e005e05a80179c26005e2e380178bb6005e2f080178246005e5a180178d5e005e80f80179f16005e5288017a016005e1fd801785a6005e00380179e0a005e5a0801783be005e0e780178f42005e0708017802e010e26180438a3a010e25d80438526010e1468043999e010e6cb80439192010e4b28043829a010e15280438182010e59f80439da2010e2ec8043948e010e2ff8043886e010e3fd80439492010e70780438ada010e2e980439c3e010e2fa80438676010e50c804385c6010e1ad8043879e010e763804386ce010e77e8043830a010e5418043805a010e77680439dd6010e4668043868e010e1a980438aba010e13f804389c2010e2aa804388e2010e08a80438382010e0d480438dca1c5200bc2d7002f2b8400b4021866e008603182b8801f2854007cb1115c50006000800f901e0052000c3370003080c000c0150003134c000cb3700031ed4000caa30003001c000cb410003003c000c56700030b5c000c41b000313ec000c0cd00030104000c159000314c4000c6cb000307e4000c2b90003271c000c06300030004010cb4300430e2c010c1b50043021c010ca210043192c010c447004313845564001866e000603580019cfe00067238001853e000639d80018906000610180019afe000624480019b62000649c80018c4a000659b8001802a0006007800185ae000633880019c0a000670b80018bba00062e680018f6a000606680018ace00065058001916600066b880019b0e00066d38001816a000670980018b8e00062ed80018bc2000609180019546000620d800189f6000615c800180c6000680f8001808200064e380018a6200060fd800183f200062998001839e00060eb80018c5e000626980018d9600061e48001808600067f080018b92000628e8001999e0006464800192ca00061528001967e000652380018ff6000630b80019c1e000670f80018b8600062dd80018bb200062e980019492000650c80018042000628180018332000613080018cbe00063b080018c8e00060958001849e0002010c33700432594010cb3f0043185c010c19d00430b4c010c1590043001c010c1df0043073c010c7a100430014010c4eb0043017c010cf8b00430094010c65b0043096c010c10700430884010c0210151017e0ac805f802a017e003805f9682017e002805f836a017e4d4805f934a017e1f6805f815a220a007cb37001f2a8c007c043001f0cdc007c015001f0b4c007c007001f2d04007c005001f073c007c1df001f2cbc007c079001f017c007c063001f0fec007ca59001f2c4c007c301001f0384007c077001f0f24007c159001f12ec007c965001f0674007c4eb001f1fec007c08f001f003c059cf8b016706d4059c9a901672694059c3ed0167220c059c369015b20ec529408f800a023e275808f802a023e003808f9682023e069808f89b2023e083808f838a023e0da808f87ba023e36e808f84b6023e1cb808f8442023e08c808f84fe023e054808f89c2023e2aa808f8ad2023e00e808f9616023e297808f8d021f2203cc01500f3001c03ccb4100f3001403ccb4300f3013403cc80d00f304fc031404d802a01365a1804d836a0136003804d968201361c5804d800a01361fd804d87960136406804d827a01360b2804d89d601362098882801f2cbc007cb37001f2a8c007c043001f3f84007d00b001f0a7c007c73b001f120c007c337001f080c007cd7f001f1224007cdb1001f) (ReplayFast.packedGroup 6 0x8e2a680238c2e008e4e2802384aa008e281802382d6008e11680238ec2008e04d80238b26008e1f98023849a008e32080238572008e59b802392fe2caa00fc419003f059400fc1b5003f0e2c00fc477003f134c00fc7b5003f203400fcb33003f0ecc00fc201003f081c00fc4d9003f0ae400fc13f003f035400fcb37003f194400fc09d003f026c00fc42f003f29e400fc07d003f1dcc00fc375003f01ec00fc023003f007c07f40b38f220d22056c1530afd023e5a1808f8a76023e298808f8986023e27d808f8a1a023e24e808f965e023e5a0808f9216195a041c76f01070fd4041c78d0107191c041c74101070d84041cb0b0107147423d407980020972004cb330013002403cc80f00f32cd403cc33500f32ce4160400995320026549800880ef295c03bc8850cb1017e3d5805f8f6a045a027c2b9009f0cd459c403b89f600ee508803a80872a94357403f84ba00fe07080fc804b0cd4012c2c11671005627d85a0801717d4005c3cf00173bf4005c431001701fc005c07300172d04005cf0500171014005c34d00171c2c005cef700172af4005c611001500060008b3280173e5412c400797a2001e25d859e80030004003c335167100165a1800596260082000c001000b002c002cb49000b0014003c159000f0054003c007004b2d04012c165004b2d0c012c077004b2cbc012c657004b2c4c010c1cf0043077c010cac71685002e4078014800b002c00240198eca006642987008017203400a4005801600165a180058002001600a8005800e00165a08005800a006603b8019965e00660da801983fe006626c80199672006632d80198826006600a8019968600660da8019800e00665a0801987161622005c00100170eac005c01500170014005c043001701dc005cb2f00170f44005cb3f00170054005c0010017002c00ccaab00330064010c8eb00430c04010caab0043018c010c78d00431f8c0624019839e00660eb801983be0066010801980320096169802585be00fa00cc0150033002c00ccb130033000400cc0dd0033294400ccb490033008400cc2cf00330f2400cc07700332cbc00cc3ab0033010c00cc00500330064012c66f004b080c012c237004b0bd40bd4019802a006638e80198016006658980198002006655580198d5e006606e801994a200665a48019804200662288019800a00661d580198086006603b8019965e00661fd8019833a00660278019859e0066230801989d6006650d8019879200667f08019a03e00660e7801983be00663fd8019804a006620b80198b4600661f680198cbe0066365801993c200662108019921600661ee80198f76006626180198b16006632d801984b6006638180198dae006611080198532006600c80a8809f0164027c65d009f13d428a40258002009621c8025853e009639d80258906009600a8025875600960218025919200966678025818200961598025823600962968025833e00966d38025869e009670c80258c4a00961bb80259c2600962e38025871e009670f80258b8200961c680258bca009645980258bfe00966bf802585ce00961518025824600966d080258472009670780258b7600962288025800a009603b8025965e00961fd8025833a009627580259692009638e8025800e00960ef8025839e00963d0802583ae00963b0802583fe00963ea80258fc6009617780259cfe009618480258e0600963028025949200966d8802585360096147802580be00963878025850600967c5802594320096012865a80172c4c005c01500170004005c3ab001707fc005cb39001701e4005c04f00171144005c2df0017002c041cab101071c04041c78501071f4c062404f802a013e000804f8756013e0ff804f80f2013e38e804f809e020e4f8808393da020e3c080839556020e4f8808393da020e1fa80838e06020e3dd884280f32ce415c404f802a013e000804f8756013e021804f80f2013e5a4804f80ee013e597804f800a013e003804f9682013e214804f89b2013e1e9804f87ba013e12d804f8cba013e275804f820e013e02a804f83fe013e59c804f836a013e0e2804f8e3a013e0e7804f83ae013e0ef804f8ec2013e15c804f9562013e3ee804f9216013e02780838986020e28e80838faa020e381808392b6020e3a080838266020e2f38083846a1b42027c015009f0004027c3ab009f010c027c079009f2d24027c077009f2cbc027c005009f001c027cb41009f10a4027c4d9009f0f4c027c3dd009f096c027c65d009f13ac027c107009f0154027c1ff009f2ce4027c71d009f224c027c761009f0ae4027c083009f06d4027c1c5009f073c027c1df009f2ac4027c0e1009f1f74027c90b009f0af4027c6dd009f130c027c51d009f0e5c027c99b009f013c047c0ad011f0b7404740ad956202b623180ad815a02ce42980b2809f1d84027c6c3009f1c0c027c4a5009f256c027c129009f04cc027c04f0b7d02ce3e980b3891602ce34280c4815b002c056cb07015b138426e408f802a023e003808f9682023e16f808f85e6023e005808f960e023e582808f8a56023e4c0808f8576023e270808f89e6052a041cb39058101e6407801480ef106c041406b883e06ba026c341009b03e4073404397a2010e25d853a80030004021cb490087203c00a4001966e000600080438086)) (q (ReplayFast.packedGroup 6 0x162c084cd99021336c4084c1ad02130e04084c109037718640ddc8970bd506b607381ad858606b63b081ad8c1e06b645881ad893a06b651f86d4831305ac0c4c0f90313387c0c4c5c1031317640c4ca4903133b140c4cedf03133bf40c4cfe10313407c0c4cccf03130ddc0c4c3fb03132bc40c4c1c103131c540c4cdb1031318640c4c68903130e040c4cd7f031306240ed41ab8a8206ae2a281ab8f1e06ae3d481ab8eaa06ae3a481ab898206ae3c186088353077c0d4c1dd0353115c0d4c50d03532d040d4cb4903532c440d4c1a9035707140d5c3e5080506a619a81a981ce06a658881a9942a06a625681a9969206a61fd81a98dfa06a61f681a98cae06a629181a98f5e06a633081a990ce0ef20cac1dd032b12340cac1d5032b167c0cacb37009d0506073814182ca0506204814082fb03e4465417b82fa14c2079c0a701e72cd4079c0e70581029e07380a782b2029e59b80a7954a029e01580a797ea029e59980a7802e029e23080a785d2029e50f80a79682029e78280a78976029e28e80a781e6029e06680a7814e05ee3da817b88a205ee42b817b8e0205ee16e856281e703e4079c16b01e7333c079c02b01e70324079cb3501e722bc079c37101e70ddc079c48501e73914079cd9901e70fec079cdb101e715e4079ce1701e71774079c5cd01e72cdc079c58701e71cec079c48301e72934079c8b301e713c4079cda501e715dc079ce1301e7171c079c5db01e71784079c12301e735c4079cfe101e72ccc079c0bd01e72a94079c0cd01e7407c079c00901e7059c079c71701e70eb4079c25301e71e7c079c3bf01e72434079c21501e7387c079c75101e71d3c079c9e501e71c0c079c8c901e71704079cd7f01e7214c079c34501e70304079c5d901e7361c079c8ab01e717fc079ca4901e7135c079cec501e715b4079c5f501e72864079c18701e70cec079c2e301e73bf4079c35b01e71c2c079c36701e70614079cef901e72af4079c61101e703cc0bdcf8b02f72b940bdcf9502f700b40bdc29502f70d340bdca6902f70f4416a40f381ce03ce33280f380a603ce33b8b3e814f039c053c0f9014f05ac053c4bb014f333c053c51d014f130c053c371014f00ac053c377014f1214053ce45014f3664053c0c9014f2fd4053c3fb014f36c4053c579014f385c053c5dd014f1734053cb37014f161c053c73b014f120c053ca4d014f2ccc053c461014f22cc053c4f1014f3694053c577014f384c053c5c7014f176c053c5e1014f048c053c2e9014f287c053cf05014f2d04053caa5014f005c053cfe1014f2cd4053c0bd014f0564053d01f014f1b2c053c541014f0f5c053c805014f103c053c703014f0064053ce1f014f0b7c053c857014f0854053c8c9014f217c053c5c1014f081c053c201014f080c053c253014f0304053c5d9014f35fc053c18b014f03fc053c5ff014f2924053c8e1014f03cc053c4d7014f15b4053c5f5014f1c34053cefb014f2864053c33b014f1c2c053c3cf014f0d6c053cef7014f0d9c053cabd014f0614053c611014f3bcc053ca69014f0e74053cf97014f11e4053c295014f1864053cf8b014f1c54053c665014f2a7c053cb3f014f3b44053c5f7014f157c053c603014f160c053c1e7014f163c053c29d1f25006e073801b8056006e365801b89f6006e597801b8192006e5fa801b97be006e59a801b817a006e384801b9416006e402801b814e006e000801b9592006e1e4801b949a006e066801b8a1a006e5a0801b803605ee0bd819583ba065640b8195951e06563ee819587fe06560b28195832a06a619481a98cda06a60cd81a9842606a606781a985de06a61b18282832b039c0cac97301e105ee59b817b84ba05ee0bd8195868a06560a987028223039c088c159022322bc088c33f022105fe2228b4882f7293c2cf416ba01205ae004900a82bf10c42c841578a8612f20aac97f08ed052e599814b82b2052e252814b88a204a20a4cb4102933c0c122413f927204fe70b813f8b8a04fe2ed813f871a04fe723813f8b8204fe21c813f8522384a099c8bd166904ae073812b9c0e04ae17e8e0480973c14025cb41009701cc025c07f00970d3402541199266096a08bc0f9022f15e408bce17022f171408bc5db022f178408bc2c9022f369408bc577022f384c08bc5c1022f176408bca49022f17d408bc485022f18a408bc5cd022f048c08bc35f022f120c08bcd71022f361c08bcda1022f291c08bce0f022f16ec08bc5d3022f286408bc3cf022f3b1c08bc1b1022f2a0c08bc9b5022f0d9c08bc1b9099d04260e28109836a195207fc2b3033d03f658f832081f30cd473f40e7866a2ce2051c37f0147158405140df82921b4206dcb3501910336527802a81932c3c19040c78176031e5e88106818b2cdc062c9cb018b2a9404d40b9954a0c0204ec0e1013b25cc04ec3650b3d026e0ee815e80fb0e342f0407b891201ee49c807b9c2e01ee2e2807b8b8e01ee70f807b9c2601ee25c807b8aee01ee6b882ac80470594011c4d90047035c011c0cf004721ec011c5891625007e269801f8f6a007e00f802389362d0200fc01f0047203c5a4401f8832007e0b2801f836a007e1c5801f88ee007e321801f9666007e269801f8f6a007e1d9801f8406007e004801f803e008e5978023872a008e27d80238836) (q (ReplayFast.packedGroup 6 0x286409bc56d026f0f3c09bcec1026f0cec09bcefd026f3b6c09bc35b026f1c2c09bcef9026f0d9c09bcabd026f160c09bc5b9026f04ec09bca69026f1c4c09bc39d026f3e4409bc155026f096c09bc34d026f163c09bc29d026f3e3c09bc469026f0a9c09bc5f7026f181c09bc2c5026f070409bc13702b715540adc4f91fc105561ee81ae827b03e409ec335027b039c09ec377027b369c09ec949027b385c09ec485027b387c09ec5c5027b0e3c09ec5cd027b2d0c09ec4bb027b056409ec3bd027b081c09ec201027b080c09ecdb1027b35fc09ec13d02ab3bb40aaceeb02ab0d340aac34702ab0d4c0aac25b02ab13ac0aac55d02ab0f74082413d81ce04f607c813d82d604f61bb813d9b4e04f62bb813d9c2604f65a1813d962604f625d813d999e04f61b8813d9f1604f61fd813d9c3e04f615c813d827e04f62e0813da03e04f6124813d8bc204f61ec813d911e04f6132813d824604f62ff813d854a04f6764813d8e1a04f6542813d85ce04f6771813d952e04f6707813d949204f62dd813d9d8a04f6387813d9dbe04f650c813d9d8204f676d813d805a04f6256813d942a198209cc335027303e409cc16b0273039c09cc1d50273077409cc1b902731cec09cc4830273077c09cc8c90273009c09cc02302732d0c09cc4bb0273333c09cc0c102730acc09cc11b0273294409cc3fb0273259409cced102732cfc09cc37102733e2c09cc71d0273042409cc1590273000c09cc79f02732d2409cc3770273121409cc45502732cdc09cce4702730ef409cc7fb0273080c09cc4d10273387c09ccdb10273199c09cc25502730bc409ccd7f0273210c09ccad5027303fc09cc19d027304fc09cc62902732d0409ccf05027322cc09ccfe102730a9409cc2650273407c09ccda7027302d409cc5e10273173409cc5ff0273291c09ccec9027318b409cce130273383c09ccee30273170409cc5bb02730b8c09cc5d90273174c09cca970273292409cca190273186409cc3cf02733b0409cc71502733b6c09cc1c1027300b409cc64b02730d3427a4023866a008e07380238e3a008e0848023804e008e0ac8023891a008e001802383be008e0ee802383aa008e52880239692008e1fd8023836a008e37e80238af6008e2578023901a008e0118139877a04e628d81398a4204e63338139968204e60b0813989a204e612a81398ff604e636581398a6204e60208139827204f601e813d879604f6325813d90f604f60ad813d959204f62c2813d82aa04f20adc33502b705640adc16f02b7056c0c4c1a303131dfc0c4c31f0313113442d41619682058627d8161965e058626c81618126058643d816189960586401847682b7039c0adc2df02b72d040adc1b502b70a3c0adc45502b721440adc6b302b702140adc87b02b70db40adc4cb02b70bdc23b402381ce008e52880239692008e0da802387da008e1fd80238dfa008e25a8023967e008e406802383be008e0ee802383aa008e59b80238f7a008e1cc8023954a008e04d80238e06008e42b8023803e008e29080238cce008e22a80239682008e27d80238f1a008e597802380460ba2084c0e70213009c084c15902130634084c45102132cdc084c2df02132a9404d402794a2009e0848027804e056e5a4815b89c2056e1fd815b896e15f2013c0f9004f0424013c4e1004f0754013c1dd004f06e4013c73b004f120c013c2d7004f1234013c53b004f0584013c60b004f009c0adc2b302b7046c0adc59f02b7391c0adc8c902b7000c0adc79f02b729440adcb4902b70ddc0adc48502b70fec0adcd7f02b720340adcd8702b7333c0adcda702b702d40adc7fb02b70b6c0adc94902b738640adce1302b7387c0adc54902b72a140adc5dd02b7171c0adc5c102b7383c0adc5cd02b7176c0adc5d902b716ec0adc5e102b729240adc5d302b7048c0adca1902b715ec0adc20d02b706740adc3dd02b7096c0adc3e502b7039c0adc16b02b7077c0adc1dd02b7115c0adc50d02b712340adc1d502b7167c0adcb3702b729440adcb4902b72d0c0adcf8b02b70dc40adc49502b70c2c0adc59102b73f840adc61902b7013c0add01f02b72c4c0adc0f102b71c540adcaf7038104264068109866a0426073810985ae0426246810983be04260ee810988ae04262868109968204260ea81098b3e042659b8109965e0426001810994a204265a4810987f604260ce81098212056e4f0815b82ca056e1f2815b8716056e43d815b89b2056e1de815b827a056e2d3815b8a36065a084c0f9021305ac084c37702131214084c48d02130754084c1dd0213167c084ce47021306e4084c73b0213120c084c2d7021314ec084c1610213182c084c02702130acc084c11b0213077c084c8c90213333c084c2db02133624084cda702132524084cb37021302d4084ce1902131774084c5cd0213384c084c5c70213176c084c5e10213048c084ca5102132cbc084c195021306a4084cb4902131c74084c7fb0213387c084c5c102131764084ca49021317d4084c2e302130fec084c9c302132594084ced10213115c084c50d02132d04084c65702133f84084d01f02133c14084c3430213056c084c79f02132d0c084cf8b02130dc4084cb1302130924084c51302131bb4084c88f02130994084c1ab02130624084c30102130f24084c78d0213) (ReplayFast.packedGroup 6 0x39406fcb4101bf0ee406fc50d01bf07dc06fc1bd01bf115406fc1eb01bf18ec06fc95b03c501e6474845080bf039c02fc09b00bf056402fc08f00bf2d0c02fca5b00bf008c02fc4ad00bf2c4402fc17900bf114402fcb3700bf0b7c02fcaa500bf017c03ccb0900f32c1403cc1f300f1026e047809b9686026e0da809b811e026e073809b87f6026e528809b8af6026e5a1809b82ca026e16b809b965e026e049809b88a2026e138809b901a1362049c0e701270cd4049ca5101270fec049cb4301270594049c57b0127166c049c80d01271364049c2710127033c049c30901271484049c667012711b4049c7b707dd023e52d808f8046023e528808f87f6023e589808f81c2023e04780938136024e4b28093967e024e00084c8811f037c047c023011f2944047ca5b011f023c049c09302130fec084c9c102132d24084c965021315ec084c3ed02132cfc084c4e10213039c084c4bb0213130c084c51d02130564084c71d02130384084cb1302130004084c17302130974084c4c90213199c084cb410213042408dc843023708fc08dc24302371d8408dc0d912d1042638e81098212046e0a5811b8ace046e11f811b947e046e51e811b965e046e2f7876081bf008c06fca5101bf296c06fc08f01bf024c06fc3fb01bf038406fcb1301bf037c08dc159023712ec08dc965023715ec08dcb3f0237138408dc0010237097408dc4c90237192c08dcb0b02372b2408dcacb0237159c08dc24902372cbc08dc2430237036426c40df87f6037e52880df94b6037e07080df9626037e04d80df92ca037e59f80df80021322049ca5b01270384049cb1301272944049c3fb0127024c06fc09b01bf259406fcb3f01bf0004264409b81e2039a049c0e701271ed4049ca5b01272944049c3fb01270564049c57b01270bd4049c18d01271384049c5d101270b7c062408f81ce023e049808f94a2023e011808f94b6023e070808f9626023e5a4808f838a023e0da808f8fba023e36e808f82b2023e1cb808f8a7e023e5a0808f811e026e3da809b831a026e228809b9302026e59b809b85be026e552809b873e026e295809b8f92235a047ca51011f008c047ca5b011f06d4047c1c5011f2c4c047c3fb011f1f74047c965011f2cfc047c90b011f2d24047c0e1011f14fc047cb41011f1b74047c4c3011f1474047c093011f1c74047c09b011f128c047c08f01bf042406fc9ed01bd0426130810984ae1c2206fc33501bf039c06fc15901bf1c7406fc23f01bf28fc06fc0df02130e7c084c567021304a4084cb3702132cbc084c4a502130ef4084c5ef0213080c3b040df81ce037e1cb80df8e3a037e18d80df8a56037e3b080df8c621342047c90b011f1c74047ca51011f2d24047ca0b011f210c047c391011f197c047c23f011f28fc047c761011f1f8c047c60f011f2d3c047c49d011f0814047409b81ce026e528809b8046026e52d809b87f6026e0e2809b9626026e4b2809b967e026e070809b9692026e04d80df9416037e56480df9086037e32f80df8ff6037e00080df84ba037e53a80df8486037e44f80df9616037e06c80df8daa037e177845a8137294404dcb1301370fec04dc96501372cfc04dc71d0137026c06fc9ed01bf197c06fc2490d1d026e19a809b81ce026e528809b9692026e0e2809b8046026e589809b94b6026e0da809b8fba026e25d809b87a6026e1ee809b8b6a026e39d809b8906026e667809b9192026e060809b8566026e08d809b87f6026e4b2809b967e026e485809b81c2026e29f809b9e0a026e5a0809b9da2026e36e809b872e026e261809b8a3a026e0ac809b8136037e1de80df8ace037e59780df81be042610181098492042650081099afe042610e810984ba04266c381098ff6042653a81098486042644f8109827a04265cf810981b2042636a81098442064a06fc0e70571026e073809b9682026e59f809b82b2026e38e809b966e026e174809b873e026e04d80df90ae037e42980df8b6e037e26880df90d2037e09080df893a037e28080df8116037e30780de81372cdc04dcaa501372c3404dc0010137097404dca750f01024e52880938046024e52d80939626024e5a48093895a024e50a80938f5e024e04d8093836a024a04dcb4901370fec04dc6fd01370fb404dc4b506f5024e0e2809381c2024e18586dc804f2d24013c02701270564049cb4901270f4c049c57b01270234049c09301370dcc04dc4bb09b1009e12d8027883e0552011c0e7004703e4011c16b00470ddc011c1d500470774011c1b900471cec011c48300472324011c0270047008c04dcb43013712ec04dcccf0137030404dc2b30137046c04dc7fb013703fc04dcda70137252404dce170137121404dce1f0137171404dc38f0137173404dca5101370fec04dc19d0137259404dced101372cfc04dc37101373e2c04dc1090137056404dc00301371e7c04dcb4901372c4c04dc139013713ec04dc50d01370f5c04dcb2f01372d0404dcf05013704f404dcb370137391404dc43901371ef404dc34f01372a9404dc5db0137179c04dc20b01371c0c04dce130137026c09bc5e1026f0f6409bc62d026f1e3409bc5c1026f215c09bcec9026f17fc09bc2e9026f36c409bc5d9026f080c09bcee3026f16dc09bc4d7026f292409bcd7f026f0b8c09bc381026f))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae09981ab86b606ae2fa81ab836206ae1b381ab9dfa06ae2c182628353039c0d4c20303530654467400980121bda0d3c5571691068e2ac8b48833315a45a441978aaa2d220cac4b71691064e29a8b4883130f745a4417987d22d220b8c4af169105263d08148807700ec3d8416f93862d220b6c7fb166905863fd8b3482af107c0ab402983ca00a201dc03b166500c627d803082b7203459a41478b7a051a0aac16b0839051e0b581a6828b03e40a2c38f0b9904fe07c813f8bba173209ec0f9027b18a42e641398902120a09bc73b090501f607c807c826703e435b411b81f22aca07bc0f914a9037e16080e6815710cc055c13309b9022659980898a1a022204cc6510133149404cc0990bc5026e5a1809b96261f72036cb4300db001406f403d966600f652c803d866a00f6073803d823600f601e806d8e3a01b6528806d969201b61fd806d836a01b637e806d896a01b659f806d896e01b61f6806d8af601b6011806d815601b610f806d84ee01b616f806d8f4601b6184806d88a201b607b806d840e01b6100806d806a01b6000806d833a01b6036809b813604de365813788b204de1f98137869204de0cc8137966e04de3b081378a0604de2cb813789d60da208dc3350237039c08dcaa502372b2408dcb3702370ef408dc11b09a100f652c803d866a00f6073803d8e3a00f6528803d969200f61fd803d836a00f637e803d896a00f659f803d896e00f6257803d87da00f62bd803d804600f610f803d84ee00f63d1803d815600f616f803d861200f6228803d840e00f6100803d8a2200f628d803d806a00f6406803d800200f60ce803d80da00f604d803d8d9600f61f9803d869200f601e8137833204de3b0813789b604de281813786d204de4b4813786aa13aa055c3350157039c055ca5101572d24055c02301570894055c21f01571c74055c3fb015706d4055c6fd015712d4055cb3f015712dc055c57b01571384055c3ed01571e6c055c3bd01570634055c20701570804055c51b0157126c055c0010157192c055c06d015702ac09bc4d1026f1b2c09bc3f3026f0d2409bc531026f2b3c09bc76b026f1d8409bc16d026f051409bc60f07ed02ae1fd80aa82370fec08dc1b50237294408dc6fd023715ec08dc09b1665042627d894a8157039c055c1b501570bf4055c5fd01571bf4055c57b01370cd404dc50d01372d0404dc4fb01372cbc04dc1b501370e2c04dc80d0137136404dc2710137033c04dc3090137146c0b0405f8042017e59b804e8043026c010c05f00432cfc010ca5b00432b44010c0ab00432d0c010c02102131bb406fc973093d02ae07380ab82ca02ae19a80ab804602ae3b480ab8e3a02ae05580df8612037e56a81208157039c055c02301571eec055c21f091d026e055809b81362cda055c0e70571026e04d80ab843e008a04dc7d50137026c055cacb1235026e073809b87ea026e0ac809b8e3a026e16f809b88a2026e213809b87ae026e3818bea812725b4111408781ce021e07c808782d6021e39d80878906021e10180879afe021e24480879c3e021e09f80878bc2021e46480878182021e6d280878aee021e70980878566021e1438087886e021e1c280879492021e2fa808781fe021e26b80879432021e1e780879dfa021e72280879692021e1ec808784ca021e2ff80878286021e76080878ada021e76d80878676021e77c808786b6021e1d2808786ce021e2c180878b72021e09d80878746021e16c80878e26021e30880878e2a021e7ca80878382021e14a80878aaa021e7f080878a4615f203cc4a30cf9017e528805f87f62592022c2751c3d008e04780239686008e0da802380be008e04d802382b2008e0478023804601165a18045808a01e60558b3e808b039c022c71d008b0fec022ca51008b2704022cb43008b296c022cb49008b1bf4022c57b008b0fb4022c4af008b2034022c093008b2cbc022c395008b083c022c087008b2d04022c589008b0394022c7d5008b1fec022c761008b104c022c407008b0234022c687008b173c022c877008b096c022c65b008b220c022c04500f30a0c03cc2df00f30b4c03cc65300f3086403cc9b30de9017e073805f87f6017e528805f811e017e04d805f82b2017e02f8079968601e65a48079836a01e603c80df8f52037e0a380df94b6037e01180df831a037e22880df8156037e2bd80df87da037e59b80df85be037e27080df954a037e06f81098212046e1a2811b8756046e09b811b823604e62508139960e04e60f781398c7604e634381d28237039c08dc16b023703e408dcfe102371e7c08dc1c102372b4408dd01f02371c5408dc61902372b9c08dc16d02372cdc08dcaa502372d0c08dca5102372d2408dc1b502370fec08dc57b0237138408dc0ab02372cfc08dc2df0237391408dc3ed0237270408dcd7f02373e3408dca5b02371e8408dc3770237097408dc1370237046c09cc2d10273333c09cc275027319cc09cc7d513c9042638081098f0a042208dcb3f0237142408dc11b0da504de4c281379472098208dc33502372cfc08dc509023705b408dc4a1023718ec08dc60f02371ae408dc43f02371fb408dc6ab0df50426115853081bf2cdc06fcaa501bf056406fcb4301bf06d406fca5b01bf2c2406fcb0101bf2b3c06fc68701bf05c406fc37301bf) (ReplayFast.packedGroup 6 0x28659980a1803a02861fd80a192ca028600c80a1967e028627f80a191be02862a380a189c2028602d80a182ca02863f580a1850a02860f080a183ca028634580a1872e02860f580a181ca028604a80a1811a0286243888280b72cdc02dc85100b70a0c02dcaa500b7014c02dcb1300b72b6c02dc67d00b7272c02dc90f00b7078402dc1e51321006606f8019a03e00660e0801983f200665998019803a00661fd80198386006659b8019954a00664b28019967e00665a180199626006656d801980a2006600c805b8506016e428805b921e016e120805b82ee016e53b805b8476016e33e805b9396016e4be805b947e016e0f0805b83d2016e0f2805b8d9e016e368805b932e016e307805a8033070c00cce4500332cdc00cc587003304dc00ccdb1003303d400ccd7f0033037c00ccb330033007400cc377003301ec00cc133003310e400cc0110033333c00ccb4300332c4c00cc46100332a9400ccadb0033286c00cc8b30033053400cc0f7003317d400ccd710033361c00cca1f00333c1400ccb4100330dc400ccf8b00330fec00cc0170033259400cced100333f8400cce1f003305a400cc8c90033135c00cc6190033083400cc8e100331e7c00cc3cf00330064050c2ab01433bf4050c15d014304b423a4069917601a60cb811880bb08dc5a1401d81ba00765fb822c802309d4008cb3f0023070c008cb3700232ccc008c24f002303d4008c011003b2d0c00ec4bb003b254400ec203003b2c4c00ec0b9003b242c00ec3fb003b01a400ec6db003b014400ec791003b1e3c00ec97d003b162c134401982e20062008c4ff00210066272844a80232ccc008c24f002303ec008c22d00230fec008c1130023068c008c1a70023070c008cb3700230004008c27500232cfc008c61d00231bf4008c4170023004400cc2450033104400cc2d10033007400cc01900bb1a442a9401987f6006637e801982e200661108019965e006600c805d817a09fa00ecb3f003b2cdc00ec245003b0b4400ecb33003b093c00ec22d003b187400eca1f003b24ac00ec911003b1d9400ec821003b028400ec675003b227c00ec509003b1eb40974019965e006605e801982ca00661fd80198dfa006620b8019844200665a08019805200661c5801989be0062008c16500232ccc008c24f002303ec008c22d00230fec008c6fd002305c4008c4170023044c008c1a30023069c008c22100230004008c27500232cfc008c61d0023070c008cb37002313ec008c50d00232cbc008c02900232d04008c0bd00230e2c008c85f0023097c008c4df0023004400ec411003b0b4400cc68b0033014c00cc22f00330ca400cc413003321ec00cc65b0033084c00cc735003302a400cc01d04a500462a280118a82004659b8011803200463488011967e0046008805d8a760176283805d80ba06ae34581ab8da206ae0fa81ab914206ae0f881ab836606ae5a781ab90aa09b2050c76501431434050411381f6044e5998113849e044a050c4ef0143295c050c0a1035717e40d5c3f5035713dc31f4183873606aa089c54702270fec11640fb838603ee59b8aa481eb03d407dc3fb01f70de407dc0dd01f72ccc07dc04101f7070c07dcb3701f72a9456c40f5835a03d608980f5968603d60e180f5966e03d659980f5897e03d60ca80f5938203d61f580f58afa03d613780f582b203d607d80f581ea060e0c181d189f6074600a81d18ade07460e4809a830706540c1cb2f0307060c0e8c1d104cf0654133c26705271f9c101426f852609be1378b2e85272cfc149cb430527070c149cb3705272ccc149c4fb0527185c149c87905272c4c149c46705271b74149c05105271a2c149c96d052725cc149c8870b5d09be10c826f80aa09be13781d08523333c0b4428d8c160a362f68620851713ec2d74283966e0a0e1cc82838f8a147a0afc11b02bf1c3c0afc20d02bd09d6127827584ea0a0e1fd828381ba0a0e102828397ee2b6213fc85f04bd09d640b827584ea09fe53886fc84eb205c0bc42638976098e02e861284b3122412cc5611239095e0b2838684ab2d0c12ac16513a1093e06f824f901a2cd2126ca71088509260f98249841a2a2a122c3a106c108e627d82398e521b2a11bc4ff03cd08d62b681aa846706ec119c197061d03e620b80f993ea03e618c8b3e81cf0d6c0f940a381f2028a031c06301cd007e00f80e682d70cd4229400b82d6002a118c0e704630cd41de402d82d600b2117c63901cd08b603180e68337066c073418d831a039a115c0e70571088e19a867084430bf4073405180a2039a10cc335061108560738215866a0b820e8c1d101cd03c607880e682bb03e40ae410d821a039a108c30301cd083e19a891282d303e40b4414381f2050a106c0f91431081e07c868880a7014c07340a582d602920b9c17301cd081650480e68407185407340418082039a100c9d501cd07fe16f80e683fb080c07341fb8ca6039a096c0f9025907e60b5871483ef03e414b41f381f20d9a0f5c5a501cd079e2c480e683c7131407341db866a142a0e9c20701cd071e10080e683870ad4073416582ca039a0dfc2f301cd06f65cf80e683770b7407341af866a0c220d6c20301cd06ae07c81ab9d8a06ae76f81ab9d8206ae76d81ab9df206ae24281ab827a06ae31681ab9afe06ae03d81ab8676)) (q (ReplayFast.packedGroup 6 0x4fc034c12300d3005c034c3fb00d3407c034cf8b00d31bb4034c4c300d31474034c069010f0d14043c3ab010f102c043c2b7010f26d4043c8c9010f242c043cec5010f0304043c32b010f3b7c043c281010f3bb4043c5d3010f05f4043c02d010f083444a4069966e01a61748069943601a65528069888201a63808069881e01a63b48069823a01a61fa8069811601a605b8069864e01a651e806994ee01a639e86d480b725b402dc97300b7038402dc67500b71e344904045966e0116552804582b201160b280459686011658980458dda011657f809c80530064014c0df00532ccc014c01d00530fec014c1c300532cdc014caa500532594014cb3f005303d4014c1c90053073c014c1e1005307a4014c1e5005300a4022cb13008b2b6c022c051008b011402dc15900b7059402dc0b300b714ec02dc3af00b71bb402dc45700b70f7c02dcafd00b72bfc02dc54500b71e3c02dc78d00b7162c02dc27300b71d8402dc60f0941011606f80459666011600e804587f6011600880458386011659b8045954a011600b804592ca011600c804583c201160f2804580520116589804580a20116230804595b6011652b8045967e01163f3804586ee01166d88045a03e0116667804581ea0116022805b9f16016e485805b80b601a630d80698c1e01a603480878b1a021e36e80878d7a021e045808795fa021e57f80878e02021e41e80878942021e3d4827280d30044034c0df00d32ccc034c01d00d30fec034c1c300d32cdc034caa500d3005c034c96500d32cfc034c0f500d3333c034d01f00d336c4034c37700d31f9c034c01900d30784034ca5700d30794034c02900d32c4c034cadb00d31184034c05100d30114034cf8b00d3242c034c05b00d30164034c61700d32cbc034c0bd00d3041c034c60f00d3186c034c08d00d30854034ca1f00d30f24034c1e900d30a14034c17f00d30e5c034c8b100d30254034c57d00d3021c034c1bf00d3074c034c51100d301a4050c85101430f04050c5d7014329dc050c6d5014328fc050c4a10143103c2984069968201a603480a18ffe026202dc3c900b7117402dc96500b71a2c02dc6d100b70e5c02dc05b010f06bc043c5d50a55016e4b2805b967e016e484805b86e2016e768805b966e016e552805b8872016e2c3805b8f6a016e02d8087810e028650280a1908602860ba876080b7016c59b4095833202562e5852e811b037c046cb33011b0074046c3fb011b192c00c405b90a2016e1e0805b8bae016e449805b847a016e452805b82ce016e3c8805b8f16016e139805b826a0df2022cb3f008b13fc022c053008b1fac3454029967e00a65a1802982ca00a627f80298a8e00a646f80298fd600a62e7802985421a2a00cc0df00332ccc00cc01d00330fec00cc0110033259400ccb3f00330064014c165005313fc014c8df00531fac014c19d005302bc014c029008b0a14022c1e1008b0794022c25b008b1a2c022c397008b08bc022c053008b02540724029838600a67228029966600a659b8029887200a607a80299afe00a606f8029803a00a61bb80298b0e00a609b80299b6200a60088029999e00a602d8029919200a60608029850200a62e98029841a00a600c802982ca00a627f8029815e00a61fd8029833a00a600080299c3e00a65528029802e00a64b28029967e00a63f5802991be00a62a3802980f600a609980299fc200a63f38029808a00a60ee8029873200a6014808d80ba02365a0808d943e0236286808d8b2a023617c808d8bf2023633a808d817a02360ff808d81da02360b3814a80bb0e2c02ec87b00b900a61fd8029833a00a6000802989fe00a60b28029954a00a60298029962600a656d8029851600a61e48029943e00a65978029968200a6014808d8716023643d808d88ee0236328831c808b0fec022c19d008b0004022c4e1008b2784022c165008b2594022ced1008b2cfc022c377008b2cdc022caa5008b36c4022cb33008b407c022c25d008b0114046c053011b2c4c046cadb011b1324046c0e1011b07b4046c173011b2c2c046ca1f011b1ae4046c451011b00a4046c23d011b13ec38d40458002011612e8045936a01163d080459c8a011659b8045887201166bf80458b0e011609b8045891201166d280458aee011670980458b82011607b80458bea01161e780459dfa01162bc80458c4a011670c8045827e0116091804585c6011607f804582e201160b28045838201160fc80459f1a0116022808d8ae6023602e808d814a023643d808d834a0236781818280b7004402dc0df00b72ccc02dc01d00b70fec02dc01900b7151c02dc4e100b7070c02dcb3700b72a9402dc01700b7259402dcb3f00b713fc02dc8df00b7278402dc16500b7407c02dc1c100b707e402dced100b7391402dcdb100b710e402dc57900b7189402dc0f500b735fc02dc58700b704dc02dc48900b7369402dc57700b7386402dc13f00b70ddc02dc07b00b704cc02dc12300b73f8402dcccf00b712e402dc28300b7053402dcd7100b703dc02dcd8700b7016c046cf8d011b0284046c0a9011b023405cc0450173017405cc0950173121c05cc279020901161c5804481533e34054c0e501530dcc022c521008b143c022c1af008b3f54022c04501531864054c4d7015308340a440a18022028606f80a18386) (q (ReplayFast.packedGroup 6 0x36c4012c579004b1894012c015004b04ac012ce17004b04fc012cb37004b161c012c137004b0f64012c4f1004b3694012c577004b384c012c5c7004b04cc012c123004b35c4012c217004b087c012c79f004b0044012ca6b004b3e34012cb33004b009401bc1ad006f35fc01bcd87006f368401bca47006f383c01bc5c3006f03dc01bc037007f3dec01fc11f007f2c2c01fc711007f3f8401fc23d007f387c01fc619007f3ae401fc4d7007f05a401fcec5007f083401fcccf007f061c01fc275007f3b440d84037802200de0668037802a00de5a18037871600de09580379f1a00de0e180379b6200de5998037821a00de2098037802e00de2fd80379fc200de30c8037810e00de40b8290804b0044012ca6b004b0874012c21f004b0054012cb43004b0594012c38b004b070c012cb37004b0864012c857004b078c012c26b004b2904012c39f0a55006e00a801b9686006e0b2801b8002006e599801b8386006e59b801b8022006e00d80258f6a0096012803790ae00de0668037805600de526803787ea00de490803784ba00de536803783de00de3918037960e00de1b9803783e200de3aa803787c21ae200dc01500372d0c00dc16500370e2c00dcb330037070c00dcb370037004400dc12f0037037c00dc02b0037293400dc3f5003700c400dc45900371e0400dc01b006f13ec01bc843006f0f5c01bcb2f006f103c01bc703006f064401bc3c9006f0ca401bc19b006f06b442b4031966600c623083ac802b070c00ac01500630044018cb1900632cdc018c587006304dc018ce45006336c4018c57900631894018cb3300630704018c031006f077401bc1c9006f075c01bc289006f29b401bc973006f232401bc835006f00fc01bc1ff006f214401bce1f006f04f401bc03700930144024c06900930024024ce170093205c024c5c50093333c024c13300930304024c12300930acc024c0ff00930964024cda700930d3c024c4d70093384c024c20d00931704024c0f7009317d4024c3cf00930b8c024cefd0093037c024d01f00931abc024c301009303c4024ca0b00932934024ca1f009307e4024cfe100930564024c8b300933c14024c5ff00931c2c024c2f500931144024c1ad009335fc024c56d00930cec024c35b009307cc024c18500933be4024c0490097087c025c8ab009708f4025c79f0097160c025c6d300971864025c10b00970364025c04b009b0aa476840499666012659b8049940a0126024804d867e109a024cb3300932cdc024c01100930fd4079403797be0042018c031006f004401bc0df006f033401bc00104b900c61b88031802200c658c8031838600c659b80318b0e00c609b8031966600c672280319b6200c62bc80318c4a00c60e0803183aa00c60ef8031873200c61458031919200c61318031965e00c66678031818200c61598031806200de0ac803781be00de80f8037805600de3578037860200de2308037814e00de1418037949a00de0fc803786ee00de7f08037943e00de3c380378f1600de3b480378f1a00de70f803787ea00de45980378f3e00de70b80378c3200de5ef80378a6200de07f803784b200de09e803794d600de2e28037829e00de6d38037869e00de26b8037810600de09980378c1600de7098037841a00de091803786fe00de2e08037867600de07b803786b600de2fa8037879e00de0f9803785c600de03d80379dfa00de0c280379f1600de02580378cde066a018c1c300632cdc018c1d500630e64018cb3300630044018cb190063167c018c153006315fc018cadb01bd005659b8015802a00c60088031966600c60008110802b004400ac955002b253c00acb3f002b2cdc00ac54f002b251c00ac93d002b071400acb33002b089c00ac01500630204018c59f00630d84018cb4100632cbc018c085006300c401bc389006f073401bc315006f015c01bc03700930604024c18b009312a4024c33d0093040c024c25f00930134024c09100930124049c4df01270dbc049c09701270d44049c25b0127024c04ac157012b276404ac0ad060102365ef8010810f2014008407b827201ee060807b81fe01ee6d0807b814601ee523807b867601ee707807b8b0201ee1ad807b8ba60922004cb1900132764004c25d001329b40044069901e0042028c01100a3203c7034045879201160b181288067161c019c1370067171c019c07b0067385c019cdb3006710e4019402f954200be5058ae280530264014c6510053027c2f14019965e006638f81088023070c008cb330023037c008c01d00230fec008c96500232cfc008c019002300a4008c04500230044017cb13005f2d0c017c4ff005f151c017c9e1005f1744017c5cf005f00bc10c4011802201460e1805181be01465998051803a01461fd8051966e01464b28051967e014600c80518052014676880518fce01466d88051999e014607a805185d201460288069943601a6197806994ca01a653080698b3a01a63a98069858e01a640d80698c9201a65a1806980d2021e428835c80d32cdc034caa500d30ba4034c05b00d30dc4034ce4500d3161c034c13700d335fc034c01d00d30ddc034c07b00d304cc034c43900d31184034ca1b00d322cc034c14d00d303dc034c5f500d3287c034cf0500d315e4034c62500d31224034cda500d315dc034ce1900d3) (ReplayFast.packedGroup 6 0x1262ae804981761fda00dc0110037000400dc8170037199400dcb2f00370a2c00dc87900370a24026400b8022002e402800b9c3e002e110800b9c0e002e015800b8b0e002e09b800b902e002e667800b9192002e060800b81fe002e159800b84b2002e6d3800b869e002e709800b8b82002e012800b963e002e06e800b949e002e00a800b8376002e599800b8386002e722800b81ee002e6d8800b89ae002e106800b879e002e49c800b9c2e002e2e2800b8266002e2fa800b9dfa002e242800b827a002e091800b949a002e230800b9166002e2ff800b9d8e002e21c800b88ba002e7f0800b8002002e1fd800ba03e002e59f800b9da6002e024800b82b2002e17a800b88a2002e0d6800b83a6002e6bf800b8ada002e19d800b86b6002e0f9800b830a002e77c800b874a002e01f800b9ef6002e087800b8096002e4db800b828e002e552800b8036002e301800b9682002e00580518b06014609d80519f1601463328051809a0146597805185120a2a005cf0500172d04005c01500170854005cb3f001717d4005c3cf00171174005cfe100170044005c81700173ae4005ceb700170cc4005c33300170134005cf8b001700b4005c00b00a322fc028c48700a3034c3fb404d8022013640b804d802a01361f0804d885a0136057804d890e0136441804d90f60f6a025c18500970b8c025cb3300970044025c0010097205c025c01500970944025ca830097160c025cf8b00971994025cb2f00970a2c025c8ab006d01260088049805601260128049963e012606e8049949e012600a8049966601260e1804981e200fe552803f85d200fe57f805a80632f7c00840258022009640b8025802200965878025968600960b28025802a009601280318f6a076a012cb43004b0044012c015004b00ac012c20f004b3914012c221004b381c012c485004b0124012cb33004b10e4012cdb1004b15e4012ce17004b04fc012c587004b04dc012c03f004b0374012ca4d004b22cc012c4f1004b3694012c577004b384c012c5c7004b04cc012c123004b1174012cfe1004b00c4012cb3f004b3b44012cccf004b10f4012cf8d004b407c012c04b004b35fc012c14d004b03dc012c5f5004b0b8c012c025009b10ac026c8c9009b0984026c0c1009b0994026c5ff009b10dc026cec5009b15b4026c5d3009b3b7c026c33b009b0834026cefd009b0544026cec1009b051c026cedb009b180c026cef9009b021c026c3a5009900965a180258022009600a80258056009610780259c8a009611080259c0e0096242802582ca009602480259666009621c80259b6200962bc80259c2e009609f80258b0e009609b8025807e009606e8025949a0096459802589e200966d280258aee009670980258b8e009609980258246009666780258062009659f802593ee009602580259afe00960a6802581ee00962fa802585c6009622e80259fc200967688025887a00967c68025a03e009650f802581620096782802581a2009606080258bfe009621b80258ada00962e98025867600961068025879e009677e80258e160096012805184ca01460a880519d8201460a380519db6014630180519df20146043804d8276013670f804d81ce160a012c07f004b2ccc012c015004b0eb4012c037004b0094026cb2f009b0d5c026c2ef0335012e0b2804b802a012e0d681da80930044024c02b00932ccc024ca1500932c74174403f805600fe554803f802200fe599803f941619ea018cb4300630054018c16500631994018cb2f00630f84018cb33006306ec018c0af00631144018c0b1069500ae59b820e804b20140084015802a00961118025954a2cda00acb33002b0054012c439004b2cdc1114015802200565998015811a005600a80259682009606f801b961e006e50f8ada802b004400acb0f002b005400dcb430037004400dcb330037070c00dc16500372cdc00dc0df0037033400dc02b0037293400dc02500370fd400dc01b006329b4018c63700630d14018c001006300c401fc701007f097401fc857007f1f1c01fc8430241006e06f801b8022006e015801b949a006e0e1801b966e006e599801b804a006e00a801b9686006e0b2801b803600fe1c5803f807e01265838049961601260ff804990aa012642b8049836e01262288049835a01260188049825e012601b80498f0201262138049965e01261e480498b160126194819a807f037c01fc011007f00ac01fca4d007f0fec01fc1c1007f407c01fc1f9007f033401fc015007f2d0c01fcb33007f070c01fc165007f006c01fc38b007f088401fc12b007f3e3401fcb37007f161c01fc137007f391401fcdb1007f043401fc413007f101c01fc461007f005c01fc67b007f232401fc5fb007f10d401fc8b3007f3f8401fc8dd007f0dcc01fc4f1007f3c1401fc3e1007f0f3401fc401007f369401fc087007f2cfc01fced1007f121c01fc817007f000c01fc577007f387c01fcccf007f384c01fc001007f030c01fc213007f030401fc5c1007f097401fc253007f03fc01fc5ff007f03dc01fc9b5007f072c01fc4d7007f35fc01fc20d046900960e0802581be009680f8025804a07e201bcb33006f13ec01bc71b0a99006e0e0801b8022006e587801b803600de0fc8037a03e037a00dc08d0037006c01bc0df004b070c012ce45004b)))) (q (q (ReplayFast.packedGroup 6 0x146376805180362cfa026c00b02b5012e022804b966e012e0d6804b82ca08c2022c011008b00fc022caa5008b0114025c1bd00972ccc025c22d0097296c025c04b009b2d0c026cb13009b07f4026c01b009b0bd4026cb3f009b01b4376404b8022012e01f804b954a012e599804b845a012e1fd804b8192012e0da89c0808b0044022c03f008b2a94022c0c9008b012c022c195008b0114026cb43009b06d4026c61f009b2b64026c011009b00fc026c1b5009b187c026c20501b9011601f80459626011602280dc80971384024c011009300fc024c0c900930654024c4d5009315f4024c1b500930fec024cb43008f2c4c06e40458022011601f8045819201160ca8045835a01161fd80458036011652d80458c3e011655c8045967e01160e28045968601160ec80459626011656d804583fe01161e4804585ea01161ac8494807f004401fcb33007f00fc022ca5900bd010e00880438e56010e38c8022807f00fc021c1950087010c022c5b30af9010e00880438016010e0d68043807e010e022804382f2010e59f80439666010e0278043966e010e38e8043808e010e0d7804384e2010e02180499682012628680498c46012606380498866012629880498eb20126413857080870044021c1ad0087011c021c1af0087013c021cb37008700fc021cb330087065c021c85700871384021c19500870114021c17900872cfc021c1c50087010c024cb43009307ec024c0c500932c4c024c00f009313a4024c0770093152c1e24047807e011e022804782f2011e59f8047835a011e02180479686011e0ca8047892e011e0e2804782b21252022c03f008b16cc4e040438022010e01f8043808601165a080458352011620c804589fe011659980458e3a01160b280458eb201160d68045832a01163218045831e011602280478b4e011e10080478aa2011e023804992fe01262708049946e012658d8b0280870044021c24f008700fc021c4ff00870844021c16500872ccc021c71d00870184021c101008706b4021c195008706bc021c2710aa100fe407801080630044018c00b0063123422f402b832600ae0c4806a8037006c0084025801605b200dc3fb0037294425f4019890a00560058e0480232cd4005c0df00170044005cb0f00170044005c0dd00172a3c005c01100170094005cb1f00170374005ca7f00170094005c02b0017002c00acb330085002e008800b8056002e00a800b804a002e58f800b81ba002e527800b9666002e0e1800b80160066078803e80170044005c02b00170094005cb1f00170374005ca4f00170054005cb330017070c005c03f00170054005c011001706ec005cb3300170564005c451001700ac005c02500172c7c005c46100170374005ca4f0017070c005c00100172934005c04b00170d14005c25d0017002c00cc3f50033098400cc42b00331f1c34a400b8056002e012800b8022002e58f800b81ba002e527800b8062002e000800b802a002e0dd800b80160066599801982b2006622880198032006e00d804980a60126024804d965e01360e1804d949a013617a804d835a013628e804d89860136174804d814e0136077804d823a0136045804d8e96013651e86d4809700ac025c02500970044025cb1f00970374025ca4f009700c4025c00100970054025c1bb0097002c025cb3300970564025c45100970064025c01b0097014c025c04900972cbc025c0bd0097205c025c1c300972934025c51d0097130c025c2e90097029c025c3f5009703bc025c24b00970164025c0d908f901265998049851601261d38049913e00da00dc01900373b4400dcf7b0037004400dc8050037387c00dc2210037381c00dc02b0037161c00dc1370037205c00dcccf0037232400dc0c1003703fc00dc2b30037096400dcda700370d3c00dce130037170400dc02500372c7c00dc0dd0037293c00dc015003706ec00dcb330037070c00dce45003703dc00dcdb10037135c00dc20d00370f3c00dc9390037385c00dc5c5003704cc00dc5f500373bf400dc4390037293400dc461003722cc00dc5ff00370bd400dc1ad003735fc00dc56d00370cec00dc35b003707cc00dc18500373be400dc3a50037147400dc4c30037002c00dc485003704f400dc12300370b8c00dc45d00373f8400dc001003700c400dd01f00373e2c00dca350037236c00dc8fb0037051c00dc2e90037180c00dc11d003704ec00dc0a70037160c00dcb2f003726d414540199ef600660088019804a006658f801981ba006652780198442006600a8019900a00660dd8019966600660e180199c0e00666d88019805600662c38019826e006640b8019999e006646480198182006607f80199c3e006626b8019841a0066722801988720066526801988c2006645980198bfe006617a8019835a00666bf80198ada006619d801986b600660f98019830a00660e9801982b2006610a80198a3a0066261801980160066159801984b200666d38019869e006670980198b82006607b80199272006670b80198b8a006609980198bea00662428019827a00660918019879e0066018801987f6006680f8019821e006600d80199f16006651a80198286006647f801991f6006645c801996820066782801985d200660168019823a006677680199dd600660538019868e00661a980198032) (q (ReplayFast.packedGroup 6 0x21e48580878b66021e36580879436021e46c811c80cf00cc58940639626037202ec00100bb00e402ec06900bb065c02ec1bb00bb00c402ec05b00bb00cc02ec7b500bb0bd402ec67f00bb2cfc02ec4c9013500e60cb8039966600e60298039837600e60198039816200e6055803980720176276805d80c6017602e80679056019e3da806785ea14ea01cc1bb0073065c01ccb330073014c01cc0ab0073034c01cc0d5007302c401cc0db0073004401cc03900cf06bc033c45100cf019c043c05d010f0194043cb41010f139c043cb41010f1034043c1af010f2cbc043c1d3010f0abc043c525010f16cc043c5210af9019659980658a1a05ea02ecb3300bb037402ec06300bb0104051403980ba00e6058803981b600e60dd8039832e00e6599803980a600e60558039802200e60ac803981d600e6071803981d200e62f98039807201965a0806580ca021e043808b860e018a043c033010f2ccc043c5f3010f0004043c031010f2cfc043c4c9010f2d04043c4e7010f06ec043c011010f2cbc043c449010f0ffc014405d832e19fa02dc0b900b7016c02ec3fb00bb0324325405b8172016e599805b814a016e325805b8b660072019c1bb00672d0c019c0b900670044019cb2f00672ccc019c0530067022c019c16500671364019c4510067035c019c0cf00670124019c49b006701745a0401180b600460dd8011810e0046019801182b200460d780118f6a004659980118022025627d8095812a03965a180e58172039632580e587f6039605880e5904e14c204ac03f012b06ec04ac087012b00cc04ac159012b2ccc04ac4fb012b06bc04ac7b5012b004404ac09501cb065c072c07701cb016c072c4c301cb1474072c53101cb209c072c0b101cb0fec072c22901cb1164072c32501cb192c072c88f01cb2cfc072c1c501cb185c072c11d01cb23ec077403381262cca00ac0150065037e00a815e802308e400840db84660042005c00b02c100f601e8010811f023c008402380460042068c141002101b60368010803f007c008402180420042044c08900210336011801080bf017c00840c994a20042063c0fd002102ae00580ab8156004200cc0190289031600a81168187006409f40bd82d6004205dc015086d001e0038010817306d400840b7857e004205ac127002102ce09880108163002c21940af802a0a1a056c79b002102a600a8168814f187c00840a5801617f2051c00b1051028600a8206813f0e54008409d802a1c3a04cc7fb002102562b3801081270b5c0084091802a0d6a046c01503ed022e0058644810f002c2cc408389a60042040c49f002101fe21d801080f71eec00840778e4a0042038ca5b002101ae52c801080d313a40084061891a004202dc41b0021016600a8e0e80af00547094055802a385a029c71d002101463de8010809b1f04008404b901a0042024c80f002101165ec8010807f004401fc045007f00fc024c19500930ff4006403f801a00fe0d6803f807e012606e8049837601260d7804982ca01265a18b12808b002c022c03f01b5006e008801b801a006e01f801b8092006e0648196801b0044006c03f001b407c006c1c1001b0324006c1f9001b0114006cb37001b06f4006cb33001b012c006cb43001b2c4c006c01d001b0fec006ca59001b0144006c04d001b06b4006c195001b2704006c01b001b0bd4006c1c5001b09f4006cb3f001b0034029c52900a7149c029cb4100a73f84029c4e511c501460258051968601460228051966e01464b6805183fa01460288230809b00fc026cb33009b0074026c04d00a7006c768404d80320136008804d802a0136022804d9c8e013602680538ba6014e1068053807e014e59980538096014e5a18053803a014e52d80539192014e6d8805394b2014e0118053843e014e3f080538af2014e70b8053827e014e10d80539626014e7c5805380aa014e12e8053848e014e667805380a6015e09c80578566015e0cf805789e2015e6d38057816a015e6d080579c26015e52380578b8e015e70780578266015e2e180578246015e07b80578bea015e1e7805785c6015e77e80578ae6015e00d8b3e80ab006402ac00b00ab005402ac01100ab00fc02ac04500ab2cdc02acb3300ab012c02acb4300ab007402aca5b00ab232402ace4700ab36c402aca5900ab008c02ac21f00ab1f8402ac57900ab385c02ac13f00ab086c02ac37100ab3e2c02ac1dd00ab06e402ac13700ab35c402ac4f100ab369402ac57700ab384c02ac5c700ab04cc02ac12300ab015402bc0c100af067c02bcda100af291c02bce0f00af170c02bc0f700af17d402bc16100af387c02bc07b00af0a3402bc2d700af07f402bc15904610156005805582b6333a026c00b009b013402ac15b199d013600a804d80220136599804d9b62013601f804d803a013652c804d8046013610d804d843e01363f0804d9192013609c804d9ae20136026805580a601560cf80559b42015652380559c1e01562dd80558ff6387a028cb3300a300fc028c04b00a32d0c028c01d00a32c4c02840538022014e0228053966e014e5998053807e014e02580539686014e00e805394b2014e011805394b6014e58980538192014e15880538182014e1558053824a014e00980538372014e02a805380e2014e0c4805392e6014e271805182b2) (ReplayFast.packedGroup 6 0x6670f8019954a00665a18019962600665718019943600660178019916600662ff80198ada006619d8019812200660f98019830a006677c8019802a006609980198bea006677e80198f32006678280198e160066000801980620066264801986e200667c58019801e00667f080199272006602a80198032008e091802385c6008e02980238382008e12e802381c2008e3ee8023936a008e01980238b06008e0ff802388a2008e2d9802392ca008e76880238142008e0aa80238c06008e09d80239fae008e7ea80238f3e008e263802380f6008e2138023894a02c200dc0110037003400dcd7f0037161c00dc1370037122400dcccf0037232400dc0c100370acc00dc19f0037369c00dc34f0037015c00dc0150037001c00dce45003704cc00dcb33003710e400dcdb1003702bc00dc0bb0037046c00dc5f50037174c00dc20d00370f3c00dcefd003724e400dc0550037006400dc12300370b8c00dc1c10037407c00dc02700372a9400dc071003701ac00dc023003707e400dc3fb003700f400dc0170037086c00dc07b00371da400dc96500372d0c00dcf8b003717fc00dc20b00370f1c00dced100370dc400dce1f0141001e59980078052001e03580079666001e014800787f6001e064800780e2001e0088007801a001e5528007831a001e6bf80078b0e001e09b80078912001e66780079192001e06080078566001e0cf80079b4e001e1a7800780ae001e00a80079b62001e49c800780aa001e00c80078872001e057800780fa001e09180078176001e08d800780a6001e0008007800e006e0e0801b804a006e70f801b803600ae459802b8bfe00ae04e802b841a00ae066802b843e00ae13b802b80f600ae3b4802b806a00ae05a802b806e00ae020802b88b200ae5a0802b9e0a00ae1e4802b942a00ae56a802b965e00ae042802b8a8a00ae2a0802b9fc200ae80f802b807a00ae0fc802b846200ae0b7802b833a00ae5a1802b9f1600ae14c802b851e00ae0e3802b83a600ae1b8802b894e00ae0b8802b864600ae37e802b8afa00ae0e2802b89c200ae485802b805600e62108039918200e60708039939600e62618039872e00e658580398b1600e6280803986de00e61f880398dae00e604b80398ffe00e62f481a080570044015c37100573c14015cb410057161c015c0c1005704dc015c00d005735fc015c48900570acc015c19f0057369c015c34f0057015c015cdb100572ccc015c439005702bc015c0bb0057046c015c5ff00570274015c20d00570f3c015c015005724e4015c05500570064015c07d0057048c015c5f50057000c015c28d0057096c015c08d0057037c015c34d0057061401640298456009e552822c80372ccc00dc22500372abc00dc0cd003708ac1164007800e006e5a1801b8036009e0258027813e009e05f802782ca009e05c80278056009e0248027820a009e0138029968600a60b2802980e600a620a8029832600a627e8029805211b2015c165007900a64f080298a4206ba013c01d1665006e003801b9686006e05c801b9682006e209801b8716079a003c285000f001c00dc0290037038400dcb130037000400dc4c9003703c400dc2850037001c00dc0290037004400dcb330037008400dc0010037097400dcb1300372a9400dc79900372d0400dcb230037286c00dc02f0037038400dc159003708ac00dc033003707fc00dc451003716cc00dc0270037012400dc88f003729d400dc02b0037006c597402780ea009e0398027806e009e59780278092009a019c23b015900860358020805300c4014c06b0053017c59940079626001e1428007818e001e06e80078312001e1fd80078af6001e46f800789c2001e0008007800e00a65978029803600a60ee802985162cca00dc0110037003400dc617003701dc00dcaa500372c4c00dc1150037038400dc4c9003707fc00dc0f100372c2c00dc2f500371ed400dc761003708fc01b4007850a001e00880079626001e06e800787f6001e0638007801a001e0c480078af6001e000800789c2001e46f800780d6001e5528007817e001e003801b822a006e070801b8992006e12e801b83fe006e42a801b90a6006e078801b85ea006e0ac801b8976006e1b4801b8f6a006e26c801b9666006e06c801b80a6006e066801b807a006e121801b884e006e3b0801b8e6e006e485849c800f0044003c00d000f0774003c061000f0144003c399000f00e4003c0070037056400dc3690037136400dc0d9003709c400dc66900370bd400dc7b500372ccc00dc053003720dc06640118066004600d801181920046599801180a600461fd8011832e00462be801182e2004620b80118c9600460c48011837600464b28011967e004601f801182fe00460088029965e00a6035802980be00a602d802988a200a60d78029817a00a628d80298a4200a628880298052017632d805d84b6017632e805d8ec20176449873880b7016c02ec01b00bb032402ec3fb00bb192c02ec07100bb071402ec15900bb026c01cc1dd0073077c040401b814a006e0cb801b8cfe006e019801b8072006e59f801b80c6006e018801b80ba006e599801b8036019e00080678066019e2648067832e019e02980678376019e033808780d2021e599808780b6021e01980878136021e26180878a3a021e25280878296))) (q (ReplayFast.packedGroup 6 0x6464800182de00062e2800180ae00061528001826600062e08001948e000607b800180b200062fa80018b7600062e98001841a00067638001879e000677e80018e160006000800383f2000e0a380038382000e301800388ba000e0cb80038c96000e2be80038312000e0b880038026000e12f80038182000e44480038bfe000e13d80038ada000e0f9800386760242000c00700030014000cdb1000301ac000cb330003023c000c21f00031f84000c57900030154000c00b000300fc000c00900030564000c0c9000312ec000c18d00030064000cb3f00030264000ce1f00031714000c1330003086c000cd7f00030b24000cda5000315dc000c05700031704000c0f7000317d4000c8c90003333c000c2a50003291c000c059000316ec000c5d300030834000c3cf00033bf4000cec70003030c000c12300030b8c000c139000335c4000cd8700030fec000c16f00030674000c0010007003c001cf8b0007017c001d01f00073b44001cfe1000700d4001cf0500072d04001c27700070dc4001c4a7000705c4001c0a700070624001c01300070304001c5ff000715b4001c0a100070cec001c9b500070244001c25d000707cc001c003001b0614006ca83001b096c006c34d0059002e003800b8012002e261800b8a3a002e0ac800b8462002e599800b831a002e021800b9626002e50a800b80d6002e047800b93d2002e065800b8a82002e064800b87f6002e00c800b835a002e07c800b967e002e3b0800b8c1e002e326866080132ccc004c00500130024005cacb0017407c005cac3001701ac005cac900170324005c3fb0017024c005c01900172cfc005ced100170dc4005c00f00172a84005c08f00173e2c005c6ed001722cc005c21f00170384005caeb00172bc4005c7e1001736c4005c00b001b0a34006cfd7001b0704006c00d0023387c008c1f9002335fc008c0c500231864008cfe1002303e4008c7af0cc10026007800980020022007c16500790026599800980d6002602f80099626002656d8009819a002604180098032002659f80098dda0026289800992e60026070800992fa002622b800980fe002602680098a7600263c680098b160c12002c0051c8d001e59b8005954a00160078005800a001e00b8b32800b001c002c00500132cfc004c00f00130054004c0891681001e0028007967e001e00c8007801e001e00880078112001e5a080079666001e3d78007800a001e59f80078012001e0bc8007800e006e018801b81c2006e58d801b94e2006e33f801b839a006e270801b965e006e585801b89f600ea004c00f0013001c004c0c900130004004c9f3001300c4004400f801e006e024801b800a006e59f801b8032006e023801b92ca16ca007c005001f2cfc007c00f00330fec00cc0c912c9003e599800f80a6003e002800f967e003e12a800f9686003e1c9800f82ca003e05c800f804e003e1da800f81a2003e052800f8162003e0bd800f92ca003e538800f8b560822003c005000f2cfc003c071000f2ccc003c0a5000f009c003c00f000f001c00cc255003316c44b2401584ae2d0a003c005000f2cfc003c049000f0044003c069000f02c4003c07b000f2594003c67f000f1384003c045000f2ccc003c007002b2d0400ac50d002b019400ac531002b1ed400ac827002b207c00ac5ad002b244400ac923002b287403c40079666001e0028007967e001e538800782f2001e034800789ce001e1268007839a001e19f817a800b001c002c159000b0594002c005002b2d0c00acb13002b01c400ac06d0dd90016003800582b200160b28005802200165a18005801a00160188005954a001600280159626005626480158db6005625580158a2600563ee801595c600564b9801592fa005603480158cb200560598015816e005645a8015916e005659980158b1600563c78760800f012c003c049000f006c003cb33000f014c003c015000f02e4003c0070033190c00ccb410033027c00cc49b0033136400cc451003309c400cc5b30af5001e00880078172001e59980078042001e5528007800e006658980198f3200665718019805e00665a08019943600661c580198832006623b801992fe0066019801990ae00662d9801991be007a00ac011002b2ccc00acaa5002b003400ac01b002b008400ac00f002b3f8400ac025002b387c00acd7f002b161c00ac137002b122400acccf002b232400ac0c1002b0acc00ac19f002b369c00ac34f002b015c00ac0150033001c00cce45003304cc00cc439003336c400cc0af003302ec00cc11b003317d400cc5d30033083400cc3cf00333bf400ccec70033070400ccb4300333e2c00cc37100332c4c00cc79900332b8c00cc02f00332d0400ccf050033286c00cc8b300331c2c00cc5ff003302a400cc56d00330cec00cc091003307cc00cc18500333be400cc019004701a4011c06f004702c4011cb2f004701ec011c84300471e7c011c26500471864011c58300470554011c603004704ec011c27b00473b44011c34d07a100662c38019999e006646480198182006609b80198022006600680199afe00662448019856600660cf80199b4e00661a7801980ae00665998019887200666d88019815e006605d80198236006600380199c8a00662e98019841a00661e78019803600660108019804a) (q (ReplayFast.packedGroup 2 0x6004800182b2000659980018192000625d8001831a0006667800187f600061b88001811e000610f800184ee000610d8001806a00063f080019682000678280018af2000602a8001801600067f08001807e000602f8001801e00066bf8001a03e00067c580018592000604c80019b4a000670f80018aee) (ReplayFast.packedGroup 1 0x38001809e0006000800396660072000c07100030004001c00f168500060038001800a000603580019b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa000000010000000120002000000000100020000000000002180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa000000010000000120002000000000100020000000000002180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa000000010000000120002000000000100020000000000002180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 61, 113, 128, 169, 185, 188, 220, 253, 255] 0xa000000010000000120002000000000100020000000000002180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

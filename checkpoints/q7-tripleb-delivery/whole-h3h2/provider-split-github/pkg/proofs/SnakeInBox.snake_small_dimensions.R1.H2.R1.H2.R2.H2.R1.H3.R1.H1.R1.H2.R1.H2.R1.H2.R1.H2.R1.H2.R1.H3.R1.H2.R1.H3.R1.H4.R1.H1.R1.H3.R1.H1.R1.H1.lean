import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x10d1ab) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12b8a6)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124818)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc53837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4581300)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11a804)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x123816)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x106e06262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ba36c668cb)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe5dc4250)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1308b0)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbcd722e2)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12589a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10ce12422)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdedb624c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e8ac)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xea5cd252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd1d9c244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x105603262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf1ddc256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xfcdf23e2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xee5d5254)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd55a3246)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a264)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1be36c6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d88a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x15623445883) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12681c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf24e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1131ab) (leaf 0x149862))) (.fork (.fork (leaf 0xee1d439833) (leaf 0xf0dda256)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4d62234)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xed5d3254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd45a1246)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x132834)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1025fd260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10d613424)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef25c)) (leaf 0x10d1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x128820)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10c611266)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629451883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd5da4346)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10960b414)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16625449883) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xced96242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c53867)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc157b2f4)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8569236)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10f1ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf05d9256)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x124898)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4561234)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xecdd2254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x123896)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x107607262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be36c678cb)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe65c5250)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x101dfc260)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10d613266)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f23c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7506a)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfadee25c)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10c16d) (leaf 0xeadce252)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04262)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c124e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba56d236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf25dd256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x15224444809) (leaf 0x133836)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12781e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12f82e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xee5d53a8)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10960b264)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xce595242)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbf57723a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12689c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e82c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x151872))) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1318b2)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe3dc024e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11f88e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeddd4254)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x114a27)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc4b837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1328b4)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe6dc6250)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11d80a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf55e3258)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef3dc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e639471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12a824)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd2d9e33a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x104a07) (leaf 0x106605262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14585a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1288a0)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b45288d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12c8a8)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10ce12266)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfe5f525e)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1141fb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd65a5348)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcf597242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c438882bf090d130e351891310c906560ca8986832306444c344c18b4a24cc2f544bf8f0e0e7a25ec389131912ee1d884870d5a1d0a22cc08108b2262225cc98301ee0d4c1f8447d841211f225bc91711fd12d629f839e833306644e48194892b125433f44b385560a9c1d3449f91aa127609789828937252448888cd12c91266004894d11a624b44b64497931a2434492848c892b183c249c60d090d124632a865b1331123e39f8a2b0e8512364c68905147a2402245c85110a60e7a243c74f0e920ec216dc2db108e0e7a242c4110e9e1c4a241c30309030e8c1c2447f8f7a1efc1d8447d840a0d8a03ec07d0b8111ee1d2838488f30e141cbc26904ce0d8a12dc3970b81095e12d825706c511de03d80bc88eb25f417380810179097e12f825d06c5119e7028e1487f30fe4631446387f2318222ec3f918bd116e1fc8c5c88af0fe462d43e387c62de222ac3e316ed11461f18b74889f0f8c5b9444b87c62dc21f3c3e716d511261f38b68888b0f9c5b3444187ce2d9221fc3e716c50fa61f48b4c887b0fa45a5443b87d22d2221cc3e9168d10d61f48b4488670ff4575443187fa2ba2217c3fd15cd10b61fe8ae488570fbc56443f587ea2ae2214c3f5156d0fde1fb8aaa880f0fdc55443eb9536101c1f58a8c884f101c54441eb92f207aa0ebc97503ad03964ba80e4811325e4044405992f20162212c7f914661ff2211c77f10521fda20ac4a912a6190a132c26506c5104e27f85011331103e34f88a910d1103634f88a90d9910261e1844d0eea110a1ffcc750d7631da1fccc57000231621f9c5f90bf617f42ff83b10ec21d8c4cc43f1825a260a1f6c07b00e90fa65a083d116850f9e5af854116c10f965a789bd16a10f8e5b683d716dd002e0058b1b1655002e20483e707fa2bb41fd8adf07f22b3c1fa8abf07e60f941f483ed07e20f8c0058e131c22293a005c00b14b90f8e1f18a6a87e30fc453a43ed87da2a0a1f4c3e915250f961f28aa287e70fcc55843e787fa0fec1f783f507ee2c045818af115d62b6c56e8ad315962ae455583ff07d60f9c5458a8d150e29ec0af8a7887ff2a6c1ff8a9688132c5c5834407880e29dc1de8a78880f0f9c53d43ff89ba25fa1fecae107aa2b8a1fdc3ef07f22b321f7c3fb07fa0fbc1f583e7153a2a7c54b8a8b151a2a1c53d810b14f10ff61fb8aac87f70fd455d43f987f20fdc1f98aae87f30fd455e43f7954a000c55343f595660f0c55a43f387ca0fbc55043e587d20f9454843e987da0fa454043ed87e20fb453943f187e20fcc7088e0f14990fce0058a5a87e30f8c53443ef87ca0fac54743e587d20f9453f43e987da0fa453843ed87da0fbc7078e0d14950fbe0058a5887db0f8c53343eb87ca0f9c53e43e587d20f9453743e987d20fac7068e0b14910fae0058a5687d30f8c53243e787ca29b41f383e91c12381c52243e98016294a1f3c3e314c10f961f283e71c16382452343e7801629521f2ca6307c725e452f400b92ea2942004c00913de002a1f0c00913da002a1efc00913d6002a1eec00913d2002a1edc00913c6002a003c009139a002a002c0051352001a1ebc005134e001a1eac005134a001a001c0051346001a000c0011342000a1e8c001133e000a1e1c001133a000a1dec0011336000a1d8c97b12ee26521d3c97912ea264a1cfc97712f626421b1c97512f2263a1b0c00b12e200221adc96900150d564b1800a863b23640054317907a002a188c83b00150bfe365800685fb1b2400342f78d8e001a177c6c5000d0bb6361800685cb1b0400342dd8d7a001a16dc68d00050b66344800285a31a1400142cd8cfa002a165c67b00150b162a980068587154400342bf8a9e001a15dc54d000d0ad62a5800684e7151c003426f8a8a001a136c51f0005091628c80028487145c001423f890e001a11dc485000d08e62418006844b1204003421f88fe001a10dc47d000d07fe23d800683f711e400341f988ee001a0fbc475000d07d6220800283e710ec00141ef8872000a0e6c435000d072e2198006839310c400341c7885e001a0dfc42d000d06ee2158006836f10a400341af884e001a0d1c425000d0606211800682df0ff4001416787f6000a0b2c3f90005057e1fb800282170fd40014105800e0fcc0024103800e0fc40024101800e0fbc00240ff800e0fb400240fd800e0fac00240fb800e0fa400240f980060f9400040f580060f8c00040dd80060f8400040db80060f7c00040d980060f7400040d780060f6c00040d587a20022069c3b1001102d61b0800881670bfc00440b183f60012057c1f9000902560fb8004812707d4002409183e60012047c1cd0001022e0e5800080f307240004073838e0022038c103000901be080800480db03fc002406b81ba0002034c0d90001019e06b800080cb0354000406381a60002030c0950009017e049800480bb0244002404b811e0012022c073000100f60388000807701bc000403980da0002019c06b000100c60338004805f0194002402d80c60012015c061000900a602f8004804f01740024025805e0002011c02d000100860028027000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe3c4e483888a3314644bf438d871a26321c2c38513191de61c7898c8b8b17144c245c38b8626123b7c5c9130909ee13d89888edb0004347476b87ba238a1efc3df128d1b3600286cc87a70f841e940c1818225f231ec63d130d18e631c898689130f5424447698f42262224cc82d093102262398088839f00040e74437800610da3b2c3db10811d8e1e880de84f309e44c4427d84fa262213fc27f13110a0e141898886030f6c1804281850226222aac3d70aa91d861e18074817702ec4be40c5818a25f205ec0bd12f902fe05f897c8187030c4be4035877a00d2098c131130507f600281fc823f047c4c041198232260208dc11b1301047608e8980866f0cdc4c543318662262a19ac33513150cce199898a8a4b0f4429245778aee26022b8c571130115e62bc89808ae715cc4c0475f87c2259239bc90113191cd6482898c8e5f00244b6472b91fa263231fc63f130d17062e089848e4b240c4c6471f91fe26321c3c3871319065e0cb89868e3706644c344e789ce25fa221c3c3088513ae275897e89c313844bf44e989d225fa271c4e312fd1906320898689cb13944bf463b8c76261a21dc637130d0f6600483d8885f28c43894417918e1784432404f809e105c4c043f7887610bc59c8b0712fe2c6c5908b0b07ee1c6657784ad15e110be58d842e822f045c4c0470b841608441b146f9930603c41f846e98fee28c43fe469193160cdc19a895913ae1a42373c98301da04dc09a46e3905e1b443a146e18f921f3c4cc46cb93160cdc4eb83348d0b1a1454c442f885e2c9233cc6791bb11b2633c8dd68ce319c45624227844e2b52363c98508a61b164c285fd0b8909066638241199118065ff860118011b0e68c87c11a351b0636e820d0ff11afe00283a68d7b30f42698c3a8d5730345ff89cb18011aa6663875119911a7623980870bd51a4e25486368d231b743fb4421884225fa346c98b060e1a2e1a9832e8cab121c32a83b0826704cc4c1468981e6260a343c911121a2662197c33713a60cba240c481131919d61ac833889a719d44bf4431930e068429d4193930e06840c9842b82ba056c1b1440188e213821fec3bd08010fee4c285c9142617121f7c985122a14bc2e0406b80d6023c1b143e98a7a17ec2f743e78eea1dc41cf43e585520a944cb43e38ff628dc3fb400b87ca1a1c1f183e707ea2d741f484310856002c1f783fb07fa2cf459f8b0709a62bbc5968ac1014e25f2269cac915ba1a245788b2f15a6134c4bf468995d62b645748aff16262c6c593442b88562be45838b0e88632c1c2188b131652002c59f468796f62e121f2cb99172e1a1c5c383e517111a1e1fa8b590892115421ecb7b17050fd621e8687085e2ca41fa843116291a1e59d842f16362c92217c3f5161e2c1a1fbc3eb15e90fd61f5842b15f50fae21786870d120fd41fb868507d51a263388ac68d0f089c56b468592fe2a542108a968d0731240038c4a8d03320c0028c848cff324436e8c928cfb25fc6a688391a9d19ee6d588c91b5119e66ea85e11ba519de6fa83e11bed10ce6fe80091bfd10c62158aff0866089c1fd8ada885710c433b8671085519de1138ad88ce32b044c28ac308b225f2336c4bf073e1b643fb4663930a2454330c5370b81197e07781370265089e568847315a504be6608cd519ae331c6648cbb13b232ca096c983025a01bc09742239312089c11182828cb3263448a85931209195e0f1820b039d0b7617282dd10c5195634e87168ca71784473838e8ca317f42fd84868c97261429b8985122a19742e346478b8e2612315c5370b8d18964bf846509c608e42f8462190d228a443546118496183c264460d8f3a26222dfc5bf1309092e3088615090d091e1258247074d099604283a684c30984132438b87162632304c29901260a7a2f1c981068604622f0c9231309177e04b809b06c51776187830d06c5176e19e8341132d17563af8765076107e64bf84e503f213822e9c79f131117466c688ad1b1d16ce3ff8a0d100116b64c5833713aa0cc22d5c821105a26622d4c1e105660a6a2c5c9530f1212bc3fb417f97fe05fc60045878b0e160c4cc45858b0a162c4cc44bf8f1212fa2d3c9870aae16bc31c4037806e25f22cec6d5073d15fe3c386d50ff115d64c3866b0b4a18f22b0c9bf0261156e30489988aa72ed45e54551905e200a2a7c4650be1148e29f85228a9b27dc275454b93160c0c2a4c3510a35151e3d389888a8b262c181854386a6146a29dc193130d14a6499853d0bd617cc23582c50a45149e4c1813513821272291c9330916148644d8a2b113d0afe15f89808a3f155c28ec52d0a49146e197898a8a3307dc10d84e68a2f36f41ee8dbe89db07dc10d84ec8a2327140c9450f8da21ffa286cd19055a346a285cd8d1b1e22cc45a83b08a1309441c5447388e625fa283cceb1a0114066ac83db1ab513ce6ef84f289ff0c0c1c244f793ba0e3227ac9530da21fea268c4d11bd113ce2688de689e3229c452899889df24b4492899889bb0bdc17f870c8637260c18d83130261136e2fd85f489b3253c496866f12d90afe15f82b50ae1135e4c18359093913563878a2f0e1913466f183df1bc9133e2d885af073d04d609a8982899b17d451085ec899720bc3fd44c98e961d344cc417997fe05e460044c78e7a28bc39d44c59302) (ReplayFast.packedGroup 6 0x170410f8646923b22c446d491982c605a41f849118d4e0a62487c6f30dda21b2486c099013a0d8a485c64911d2190a483c8d50665241646a83590e75240e43588b1037607242b8490182b2055c3dc485b90b604ca47fc53d0be523f623984e08f6723541994607890e181c3d948f781a2033c4cb48f58876285c31e46a788e6138234ac6950d4e1db2479c6670cde13c2476c1f909ca072c45848e98ab2155c1cf48e788160ff2472c0f30ec5238e1eb84b291c3262422689210cb507ee0fd823909cd237e49086a310cd14762ab851c8cb72624351865a89b714f426d48dd8762121c357874491b721b4435869f11b314d41d842f790d60bdc43248d7900a203427848cf8a6a170a466c845108e0e7a460c6990ed922d623285fd0d3717d450a85f0875f211434d4147874a0ebc39541418282051c25948b382a2037a458c8a911560ec2457c98310b612e2347c6990d1d0206040897c9147134c0da863c8ac3260c2b0849c90bf081c04e882c8d371a6c347485b836606f44cb485983a6073a42bc03f013a00d2032c06700ca0e1242ac98d074a0e14428c15902ae0d8a427c4d3036a10ea420c6670c8a18f241fc137027612ca41ec1a1035a18f2185c0f10ec50c26185830906c520ee09b813b074d1c06380870710c920e60da81a1033520b60208034904b1284221481b85d6206c4c447b9842608541b147b7909621341cf47b38992180c24346b390961acc3b647b19a4e34a42868d0d19de33e232dc9891012174a24dc80d07c2196c24d40c592fa03144d780be8f4f35cc6c1445b9ad2351422d47a59a3e34c23d1ccf51a1d1e8667a8d088f3f333467143ff87fe32da3cecca3196d1a0e6518cbc8cff1a0c33f4795980a306a3c9cc0518411af62258bee8d032f6c5f7467b97b62fd221fc43f179510d621a8ba68cf32e345d34677886a2e822b2cb8d1741148e29187b91a65148e22b87b71a41115e22b87b31a15115e22b87b119ed115e22087a719c9110621486bd199d10a61ff868119710ffe1ff84290882115c63643ff87fe3292214c52308521e9461945238a3e1e8c60e451f8a2a1e84603451588961e7c5f8444b88961e745ee444b887e1e545e6443f87da1e4c5db43ed886a112c5d1425f8786004c12f83ec886b10fc21a8b8e80eb0f0c04b807b02a601d2203c0dd01b2148a1e7c3d1109a16bc28f42fb91ae15920e2c95d0a29039e0e280e680b7071402d408d85f602320f6c3cf03d90fae1f58b21080e19ec59a443f87d610fc33b8b228a2f145c33c47c58a2e1f123dec7bd0f8920866c58d98903f362c6cb481d9b12365a40ccd6f1af9205e6b78d7a902b34f423148139a2e34b2407cd151a59202e68b8d2a900f3454695480199d6340a3facced1a011fce6618cd88fdb331466c47e99986336a3f1ccc519b51f862288cae87f3309c1fc47df98520fe23edcbfd18211f665fd8c108faf2ff460947cf97a62f9a005c00b17851f260058bc087d71f241f58af68f932bcc58644339bda10ca22acdeb086511266f68df0887b37ac6f843f587ea2eaa213c3f51751002e1fa800b17590fde2138b9087eb1f2421e845508920fdc1fa8b5a8f93109c5ca47c7884e2e4a219cdef086513466f084d08cf3374433c47c59b9e19e2364cdcd0d911f066e586c88a2f369c28b47bd9b4a145a342cda30d0919f66d086848ce3367c33844639a96118a22ecd4908b914066a385010cfa354a280c5011abd1ee668e87b79a0e1ece67987b199c21e9e66586bd996a1a061ff8ca088a331cc228444f98e2113a222cc6f088919fe635844087ff115c33f868118d20ffc63c46818d02321a33fc67f19290fe661c83f8887330dc21c442d986a10b2341cc310851115e3d284570d0630bc35e8c3e8d071a0c62647a598321e8e60187a197da1e7e5ec879d97921e565d98793973e112e21a8b8a887f2ccc20344358cf61e4c225843f16a62cc421a479396f62df233dcb1f0cef2bcc5844227950e089a233ca85044d10ce23384330cee37ea219c4331c05119e233867b0cee37e233dc4331c01145e28b8dbb0cf636c228bc5171b891a163428db90cf636ba342c5171b8519c63388db70cf636b2338c5171b81118e231867d1aad118e2808d6288bb117433e8d5488bb14046b0445b88b619f46a8445b8a023572228c45108b60ffc640445b8d02323a228c67f1939113e227845107fe31fa228c6811919113e33f8c9a888b111422783ff18f9113e3408c8a888b19fc64c4441888211141ff8c7a888b1a0464444418cfe325a1fcc3f908821af462344418d06315221cc46308721af462244398d06314a216c45d085a1af4621442d8d063142214c45b08521af462044298d06313a213c42708a20fdc5ab8444884f2dec5c04407880e113c220843916a9101e5bd8b7e844f10b411386710852101c21386848a7314e44c247919b6623546da4495907225fa003c0070c8a125223cc98d074211e23c6c98d074a11e206fc3d101e2037a347c0010db21ad434746578002195a28ec3d10a391e161e1808700e913761e1807b04a601d226cc3d101e6037a004c00909b1070626981c084d72634135847a881b0014206448389062632217c2f705fe10bc26e432f865e262a3bdc4af0b3210222e4c05f00960a722e3c7f9141620021c7c9850b9227f42e34389931a))) (q (ReplayFast.packedGroup 6 0x24cc518897e81030efc1e0898712b20ee41bc837d010229bc54f88c9154229b43e4898315562ab40018987130a24543278aa312fa011c08f80e30b86283c47c82f710d60b142fe83b0941f283c3744aad954e1d8c07484b2953f0f044c389810f920204550866294db23240408987153e1d8c4c18985122a03a45368aad000612ca556c84312392aae09c883b057a0adc2ed4a9995322612554c4a912fd29be04083c1130e0de41be8aa115520f044c383b3077229bc3e48981130a25f40238a9b029a053c1f24a6f930e2a840408aab153e198c5378aad016e25f2556c11b0276260a555c98715420204331898095532aa44c087c90cc52aa65538763096603a44c14aa781c212ca552c84312622422551c4a912fd2a7e4c280e3153d02fe4be86490c9e260402380be9543166c4c24a9f922a170254ec53902352a6e324864f02312a662cd8662952f1e5c22c827e952b12c425f4a93895a25fa548c6a919a12a3e38b81c705fa0ec249bc4a3126d278e4c383c9013e278a546c98d02aa11ea545c24d013e0bcc5034a89822e01c408c4a8792fe13944ff84e8950b093c0f388589507260429b88cb0ae52a0604384dc94ff2c6c1f54a7d894a156420f88e694f71a6420b4279931209e44ed827a948f20bc25487f681df260c07781370261258e1eb83b092af18fc50686408f231e446c3882114b6255a40dc7911036291c66b8ce919a2258a1fbca45173a260c4c08b89134e0fdc5d28bb894f31e444ab48159036205222dca471036116a338c7910ce1140640d85008f8f29143e3467f932a19fa222c9950889147e52282270a3e3082227c995089d1f864ca87e0884f29142134a77948a0fda21ac227148a10d21faca4507e910a65228995044e10a21ffc227148a26541ff46bd948a089c35e4515948a089c28a4457844e265452284568883089c52289950882338a33bc227148a19da21fca45044e10fa1f6ca45044e0fb21f5ca45044e0faa225ca45044e112c5fa47cf80161f3a3dec7910f79145e3c885168f8b1e443e246858f221a1233ec7910cf920665238818902f291c40b445d90361172231c81b1a7e118a53aca471ad529ce5238d6c94e3128c3c487f694df045c017811c8c2f2f545ef46138c2e184c1d84a6d930a16342fe83fa94d70ec445886af1139030e46a851a8183030c4d580c094d30d4c07983f08e6f24cc489873694cf262c1ac851a88b311644c24a65931a169449a872a937b2624678850d1379298e45888430a4118de4c385a5130e15d43358a170c6d298642188b110d5297e4c38a5d836a065a52dc5d11b2522ee6c688bb1b1d29661138a45173a10fa52bc8291005295640487f894a7106420183fc94a3262c1a183348483090465d8c9f194d293e26887c109e628d2526c5ed143217aa4dcc66b0b4626e2525c5210d7213c446988968b2b16544c24a318bfa11942f747c98c922612005ca450f92292c5cd8a491462002a525c427001529264d38b86948f35944248d66948b2d3c29c8b50844f089c4be481b903625f251acdf3086528c61fb83f4945f128c2358442945b069c23385c0917b23e4477889680a7262422987d30c1900de0298037006922ee45e88bb076107de4c285fd0d8a07dc2f84a2985c60ba44cb44b592fe119431285eb083e12d2512c97f094611ac2754a2388e611c414e4a1d892a20ac1514a0f905e25fa503c2df05ad07ce34c886482bf07cc0af839e940b07a417982a29403128c253839e93fb00fc01a49fb835e072427149f990220b7c3ff49f582be042c27049f389ce068c27048db8762236c34f82ff0e2d27c64c285350b860b144334051806e014401a49ef930a03f4080853511b60b1432348cf930a17ec46749ed930a17ec29a8646856b170415a85c483cb07940e749eb808600d24f4c6b5073d01de041807689f713ec27c899893c7261c0d0819493bf10744bf4967890e259c1d8496399ce33fc688896293bb121c1d8869f0e2d1cde421873693ab24cc47f499193221c5a4e6c987036a06420a5cbaf02962ec24e2c5410be527065ce8564937b33e46868d22937726142e18a0f0b89153e24386510a9d26e623585ea87d72c1c1f549b7922a26124bdc07f1075119e0d0897b1309089e233804f044d26c65d78581176126a6060802d0179269e5d7813f1761269621e845493472f5c5ef460b97fe182c60049a18be209cc2f545d38a8e08942e9499f82a2054c1b1499d883a1cfa4cdc987034206524cacc650d4a319a40dcd411036350a4c9c1a5033e265a4b1c8130f62205469c881708ba258a4bac5f912e926464fa8714931f14d4455886291ff17ec47f497b8a6e2602315c1a11302069c315898492f3116405e40c9965e2cb406480cd074d25de292839e85770aec32346ad8d5a1eea4bac5ff133125ce6888d2680ef01dc3b0497193160834493496f80ae215a4b6c1bb0302138a4b5c487076225a6356874492cf1a7c38949658a5e0e7a0dfc573037e15e24b1c81d1ada255c4b0cd7712bb36146c949578f7a19f426887c1087a13cc22a4955836e072c271494f8bfa0ec24a6c1b9132d25263888a250e25251e4c583530a35251643282bb10d9250e20283fc92831a8c0e3c70f038e1c5a493c927131524de2368442925f261c0cf81b10e35249e1ac851a924b1bc437d886c9247) (q (ReplayFast.packedGroup 6 0x6564c38511032929ce49d872e856b0ad41d84a6d895a12fc3fb4a4589a606d42f846c39a4634943618d050f41052612a87731311050e0a181490965272e335843a92e3262c1e489708fb7246c1ef47d78fb61f5c5ff8c0117ee272c5f54995878217741c24963922a21924abc255049a1ba2488c8090ee6200a479c985122a248a442c1cb036e13a243fc8b5091e121c303853d0be6221443f84c691c7247445885e114262484434840f0d4a0ec4471828290b70d5c536481992fe23cc476481793060aa4152883f10b5148e27889991236219a231c3a512211176231845c888b118c40b442d885a1112213c42717790fd61fa8bbe88bb29cc40c445b94e635e2228c45d1a3e34da113c45b132a089c5228522889f113c4ca8451196119762278cac8a03113c655445d8a0229d2052cd3b08b9028e05180a4895b12b44bf41ad8cba06b44be465d930219744c244ab895625fa49bc0fd159921064ab898688cf0d0c54141a78342069c23385728e6f1cdc4c645438a86262a3c1c841130d1ace3c186b28d1f2114347482d841220b212fc00d04bd079610581e48eaf1e0449b42478eae091c3ac8962829b1e1c0a641918322261a472c30711c92b7e04d89fc88c316442238461088523d647a89868a4b165c29585570a491dc62cc845f088e20921d7c771075d19e63e38678940b134c335871a8697093450240e781ce0d2a56ec9170e492b6e49a872495b30c14183836295af166c38f4ad583760ec2569c5dd039d1ea635189210f5102863ff85b3032a02844be41e5860a0792568cd3908b92b3e02b8034814b02941b14acd916214d44334acb8a5e1492564c8a90d62226a50cc98514321702516c9850cba14dc50c8a2c902b205440b4ac79a462b1653a8d350a011b0640486c08b0b2ebc2c28bb09587168c2d0839e94b71a944344a359ae235d46c388210f7a134451a84f30f82296c33e4ab9957610944048ab8958319ac4bf4751998e1d4466449d9998e276466447a58f4a116a55dc77715752af61f18abb84a2262255cc2511311167636b859c955b26341c389e107192a9e55f898292d320a44b443c7878e25644c34aa392fe20bc2704a9395262bc453f40c1818225f250cca190b7d2a5e5f5860117e6302252ac67d12c329cc4b0465f8cbe260a4dbc82f12fd05fe48a886c82f305fc0bc89968e0326142fd89ba8dd71df43c0839e8d571e0423784428c270034104804103d90de6254834686b7303c3558beb17e506460cb89b503210d1e3bf882b0dd1088e3b98a5483db0d8c2ef803483b30f4423e41d797fe184c600410f9302068408c40e386461272040ca731aed018e031897d01020f441df83c1130e25641b4837b15722aec42180e3136e261c55685390e022b04432898513021bac1a380e1009a1fe43b98989135e0b9c0ea8a97074e170454d813b1305038e55e84bf0ee626244d7822303aa08844c28aa31302046c41d898280c725f40718081077e0f044c3895906d20dc41bd8ab91576210c1ad8063155a14e4560898101c2261448a886511920de44c18773135e0f4425f86d70efe261400b8987154e024435d83a703ae20ec0ec810f03da0d4c1ac81ea954f0a8c4bf849510821fec46b88d300110de64c289150fa6261a1adcabb01c602041df83c1130e25641bc837106fa0dec55e8985130e2ae43b1835b130e1f544bf884111ae234c004435b87a212fc55385410dae1dfc47589870ff6125415186bb117a0d6c4bf882310821d7c2784ac18a72231c432891513092afe1ac83f08ebf1934461875e957b0f044218abd122a261255ec98712b21f4c4c34abb8782261c254897e9573166c4c249cf939e09fa071c84301c52ade25884af073d2ad6408880904fd2ace4c384b115452ac60238a9a955f14e44314aad8d4a1a8c4d740e38782261c07184a912fd2a7e49a890893a30a7c4e8829c81c72a7c07183d1097e0f044c389590fa6261a4d7c989050626bc13e4a9f922a2612071c0e3122a2612071c0810782261c4ac837906e20df41bd89850b362a8c4c08a9f01c6219c513886a953f2a7c4c34aa381b6035c5518986953f1d8c2a08a9f0efe23bc553889b0d760a744bf84731306037c555c66b0bd52a9e0798982953f24cc4844081953e0efc04089890ee60f044c389591012109222cc45912f92a864c0834315412a8e32488e90c7128464338a1110d91f4e2d289331211000e3e988b100060acc1d34aa1809a045a54fc08113120f044c38959096212bc24589850ee6261c2cd891712662422537c6b70ed929b61a783e481d32454484408181020f044c3895907660ee41bc837d130e2a8c074898114da26120a6c84b029d03a64c280e912fa261c023814d153629bc4bf40e9954e12cc074876294df261c2548574941f2a6c491414f8daa23020a6c14d029e0f92087c98714de18f45078a9a810302041df83c1130e25641bc837d0646043a537c4d30265043e4c2810f1302261c1e888c9122a14dc53684b1095e07ce1cf87b703e529b648a89870b3619241e886390ab2210c49984bf1211193e408880904f503a60748982821f29b44648987130a043c0318541130e260c06f864e821f1d8c087810702222a8c098802912fe20bc27a897d05d602ea536caa70ec612cc0748982941f011c4be464f922a166c0018843123a) (ReplayFast.packedGroup 6 0xc2642685af01b211644c283ef122a14bc30d897710fa21aa088c97f0cd612ac0c7818b031a027c04d80970f26212c05489430ee626240c2897f105e276c27a82eb06121b443c48787073e29f44c0877f1612260c4a3898b06a6197c08889850b3623245868aa308e62b5c20a816513021b4422c80ad15d60fec4c285391426194408f86e30e2620fc35d885d13be0a72088c773131202ec0238111096613641d6808b0bbd2b5e368882f0c360ff437a848e93b7063c4c5832f06a6260a4a1c97f105e12ac374484b931a0e8455c83848f2725fc4178953131a262c1d083a9070a26245868b028d1b2cfc38c86770aa6292421f45a98832250a2bcc68107b31e4c2164349905e2c0a144c98d07520e8414489888613262c19b8353130503964c5833706a6260a054c0e5131a210c072898d130a24544c5818f0566260c1a983371192251c4a980a90156029c0c68223075a1a9404588650bbe14e44724223931a245456b40e792a62d0c4ef40e5831602a405580a712fe027c04d8097031a063c25583d912a6026c04b83090742260c04f898b128e0d4c36e8337065e2324111898904a20a041c8808b072a177c0798b19026614e403880b5020e0d2407380e487b30c241d08983070a0e3423c8b0d04a217840798b19131214e44c589470d1a0d4c36e8133066e0a2440488c9020e187431989810af21a8c2c08b250ba62a3a1d6cb0d0ee60a021d4c98d074209444ca42858bc21a8c43641db8e4a290457a40cf85f20f62054c98b01520d4c4c140a993160acc255818f031a025c04d809f0152033c142897f0a36076c36e82891312276c1c286dd130a166c417866b0dd2162c1d441db930a263436e897f095619242c6866b0c8615642ab882f03b50ea63c3890a8513202411185c715760e12142c953131a262c1848995071a276c2f089851312260c4c58353066e232457440eb88d61b62067c4ab01520eb41d08b4312fe19ac4c2898d12a6245432c872510961e2448540a981520eb41d08b43131a254c07580a9019e2612075cadd130902a6255809f012e02a40c2818f0316063404d80eb050a25fc41789530dd21dcc4c4898b05120d4c4c1428985122602159c307060a177a144c0611306197c41d84b30052149a143c22313161b742a44285854e0acc4c489130ee61a8c59240eb930201844c68309070a0e3423c8289050a276c55d82870bc203ac4c4865b0d4620242a385a9074e00c408c811f119214e43cc40eb81d603843b140cf875a0e844c689530cb20e844c6895316860ea41d68989054e0aa4054897f030a12ac4178915109a033c39280d7097d033e4c08061016625fc3db898b083e2a1c06680cf074e176c5444add931a1dcc56e4b43874216944c649d993b232ca5a0cddb127e37720a1cbf906b505060a0814307c90aee16282ba967f2f142ca8bc6967b262c1a183308f2b02046c246d98db21b6c1cf467f915221b2129c7950cfd01d6043825300e92cee4048714967322a450849b3854226cc15147b590561ed42704b3791920cca3b6c39f0dd61db253fca7f0e331c644bf4509874a142259ac80907ce171a599c501197d2cc65688a549657021c14c4b298b2e16641cf4a378bbe10c23b4c9890c1a28dc3b44b2793160f045904b25931220242a34b2388e21eea590c34306652c7e47b84e496330c2426c4b17809e013438a4a83885a302460f4247998e091c66446038c061552362c29913b60a6a15ac6c5056910e613d805f050510b6577842c844f2bbc11343f995de1f5c5fc83f9181a1f8461187f30872141c2808807197e205466a881d19d22a0c53c467f95de19fa58acaef08711f7e57787de96272bbc1fc442995de10a21ffcaef07fd1106577844085eb093414c829d05ea0f920edc09f14d907564c483a709660754140406f83b6073a036c06f00da04724bdc28304fe07544bd4b1187260e5409e4b0f872a0f4a3cdc98707821e6a062c97d008e0312586c2550eee2622585c98b06060cd254fc4a505ee0b141d841758efe2a7a0b8c17502e20fc2022c0f7063d00e601c804505312c2620f86d1105e29b24efc3a1075a1cd24b0c48f13be23723facca7198204bc3f18ce90fea33f44038d11102a349c40e8ad112c229e2582c52b153912de4c68773096d297e4c689530efe1caa4d1cc0d06b618044d14949930a19441c74655890e19542088948936b24544c2489993160d0c198479b930e297c4da89cc8f331e6451f88988b132ebc2c48bb08eb3331c3ac8cc88f331e6c3cc886291331e6c3cc8864912f225c51f88989607202436885b2960328041cf86d70ffd2bfe4c2844d0b3e1702287c8090a1d2bf622c85c295f700141d84af986a20c7a57bc9530fa50de64a983788a1f20a428745d5998e17546644af5931a05243954af3834226044908a2c95e324ac2ff85ee95df30b40d68c2a87eb0fd45ce8ba495db337c66e82550eee2622575c985122a17024bbc7b712ed2ba629b86a315cf218c51f886489fb13f428183b095cb17841b3873495c711c44f940938122024c1404ae1816202bc140447792fa0d8c4868476959b01fc05d80610501219e36b8942894b219c513886a89431284252839e827b04f409c8996950733f46c98d111b0a349c568808094eb2e2433c898117722eec4d38b9b0ac914464c3809f0342)))) (q (q (ReplayFast.packedGroup 6 0x120a22ac91315ed10f621e845482fb25dc0be4ba3814a2dc2075c97f01d62a8a595c3a516552e8654b8b0889fb2cbc27e8b2c93cb27941c34b9f87d615925cdccbf1733335427a475984c61d6252eca5d130d2e5e02682e101792e5607385c28f3b2cbc47b8b2c8eb30e841c2452796ae149c3ac879d03ae094a592c98517aa18045924b938f5211cc15689d09723327c5bf4b8f84a20f9414f4b8d90862bda5c5c82916052e164c583c1130e0efc1e38809084a12a44bf4b83927a1ae444b4b819a26349a5bfc6830d522d5a58ccd8d115a363a589c45b0f25155629a855492f72624173897a959b25f456689888fbf056c0098b188c2700440078612889f1f7c22747e19626113a308c7df0fc1134658987e088931344224443d89a210f2249c4930c212d2e2498cfe89eb124c67e4427884e13d21fac3f509e92c566128b1489b32eec26c49cb9396261a144c9bb05111ed63da897e932b26544c646938d26261a0edc1db13190a1646482848a1314244c644d58686232435184d4926f040449b4aed8eea2d2a53ec84715d91b4e3698a7c94d329a44c1451d8b42211c29f851c80b3108402c47cf8f9e26f25bec53f15552d9e5978b2d16ce0322555c47115552dee30a899895eb20546938af48d43305458446438b1a190a28fcc0907b111fe23f88b10d420ec2216c51f08592de629f858f0bdd2dde52684e10a7e2dd60b3839e96e7201c68888151a4e2b445b8cd7f1ae217444ae479f8a9a19ea358cd2315a22b140408d751b0a36046c98d910cfa19c43cf44f3810235d46c28d811b26364433e84f28d431ac435086cc823704744d5811a87ef0fdc26c480190021fd253aca7509b1149e669852696a7180460446c9965e2cb45a980c889e7145c33884d10d92112427984329397163425089ca96df22d447f83b096db27fc1f44b6b94620ec25b4c981169a24845774b67800a13f2577c11f0a722192535c98703221c6c04d842a85cb1abc17288a091b322a435788a08d7f2364310417d820a03fc0818a6a82f72ffc60081d702fa05ec35f4033806602f2349c66b0d2504e609c8aee95db163c5764b6593062e744d38514969f2e244c08983173a269c5a74b63930e177c2184a919522149a5b0c987013e10c25afc03f12f91c6665d8b568d7b140438c42ff99661aa435e42e585fe0b925aecc2316292d6e6c688ad1b1d2d665dc84d8965709a45954b4b889a2d2a5abccd10a4d2d56026810e96a70f5c27e4b5190122adc2124413882622c25a7c5650a992d36027804d0e1d2d2e2c88a2e969314f445585350bf615525a3c54d17c107ae30482990d7607aa5a2c54d0d012d0e1268b418966099259fc6c909e52c9634082528d7b32ec35e42eb97c22fac54b8bf305d50996151829f03ba0992584cc1f08592be60f1829895eb2b4440e80811b0a364c33e80a892bb2074040895d0ced1f3e67d8d0d0d861f3c6914aef83520462576c53f15952bae250839f1097107c1fe42898b8a170c0d6884a8497092c1444ad79252228232bc65706c5197e3ce865e94f3163c2c8839e94b31a844374661930a24843304a4f92fe20cc23884e688f7098c23d4a358d4618324efc4d30321276e4c289210a6e28624bbca1512ed26962158384904f20dc41384f08f3f145c364879e906b20d4397497781fe040c42e496181fa040442e494f81fa040429a8a6092871a8433f42e585ca1fd242ec8b111421484357853d0761110622083b0833b06744c343ff87fe197a425c5390239206e2438960900323fc2a747f58e8227dc3a2419d833a06c40cb47cf8a1a33ba3e0c5fd0bf625d43aa83b08f3f134427989a48caf0e5c32b47998f8213ca38ccaed16821fd2113caed0e322cfc11343f995da2d041fc4793968228d23c8cb410f211af65768b4110351a2659f871914b119de5a08a788cbf2bb43cf451f8e322cfc28f461195da2002283caed0a0d10d638c843487ff1c6459f83fe8b5f1c6459f86bc8a2b1c6459f851488af2bb459f871915de115a2a9c7190ced10fe38c8b3f087d0fb638c83ec87d71c641f5454d967e154a225cb3f0e32112a2a4cb3f0f9d002e59f800b17a62fa2268cb4109a113ce5a084f28a4f2bb467344f5967e2f4226ccb3f179d124e5768ce888831abc46e89f70e8110a62a684e6875320cc20e896a861320cc159c41f0e750a26308849309910a1e4c68779138e0e1a073c5fb129d039659f8aed0e3210a43cf89d9088102a65a087c5149d00be0c7802f0152039436e854913150396054809b012e06340c780e712a603944c68479155a262c46483a10bc20ea41c28989161a2024351865b0a8e0c24079898281cf02a44bf809f0136025c0c6818f0956262c1448287136a210c07342878956063c04f80a91316063404b809b12fe0a2426c84ab031e027c01780a913160d440c68097013625fc14482871312146c38581e904a20e442f088430d120aca26cc8430b4a24cc4da848c86131d8c29c879885d7302c5eb868085672be43b18111915a14e425240a98566262a017c02f0566262a017c98302220f442ef84ab031e062c0c6809f0136025c3c9884b0152250c3b9898912fe20bc27a82eb0f0e1e24586898b030a251c1a9808b066e232418480bb05021364210812d0a4e00bc25944d992fe20bc3688985109a14bc4b186ed091d) (q (ReplayFast.packedGroup 6 0x11cc406880513e2260c41d8c2b11aa0c8c1448bc1160200245bd4c2b92fe12a461584210cd613822b5c91503a21a944c3859b0da225fc2548783105e291c4be87fb11f223bc4068805156a0aac156898310762f042b5866f11ae148c508817f0a72232408d456b922a2f04402880d130e166c31e849911ae15ac2914c3181da205a552c77f154930be4648334985b05fc46483348ad716d42b54665930e1914332863c8b93261c4bf84a9068e28742e489d10dd211cc477898310760d64615866b17a130ae09885410ac230463358a4c9793260c1ac805496a30d4c5284853877e1dcc00083c1130e0f1c4c2891716a2214c57b4b538da2244215dc92305760ec257fc98512422bfc3db49cf9792263244cc953131a0f1c4a982868cab1b4432a43f393160f0444c40c798221d6c1f9406192fa01fc17180c70175017e4c385df16a5012e02f804b053d0176030805d053d06664c381a1033109f64c489cf04f92f9e3e38983173a2e945f34c2997be2fe44d14b53930e068438d4145828a260a039c42100e515be29c81ad009e15bc08b444b94fe1f1c5d28b5917c2112c5a98984860b0c1c182890c827304e44c04c279b2602a633e80a8984b21dc6bf4c2392fe22c4209841d09c930864c5834f183f0cf41994c1d869e0cca5e3ccb30cba2f1a5fdc6dd0e29297e4c08983171229dc1fa89a7173a2e945ac8be517aa2f7c5fc835b162a2e9c5a78b1b07d5046e08d898085ff341417f46058c0a181a4f1cc9f13c502a63e280a90f32256421e48e193121dd447048c18d6a23020a5cbaf1762260c0a58bfa926326344988a5e9837052415389ae983312cc4d74c13853e125439d4055827601542b04bed8d7220cc39d4687930a24542e1456b8d0e2fb22b4c56b0ad21c3a608c9750eba0fca607c4a90c852f261d184bc899f23a45e44147899e051a5c5c767171501ce03983f097d3134c5f446438cd6190a605c8fd09b92ee63b98bb8980f23dc18040d181a20c02602c77304d520d649c88348f9f0c3c3e74c038ece2fba600c98512422ba2330c44d0cc114ce29988ab0c4125360d8894c8b671b7440485b29327248457445319326066a1c7c531071d2ffe29f852497fb03cc534807380e604c225bc98d0b36254c25b4ae9918e2ba2504c4e503f2104a271c4e91412138a2c2cb2f165a14142c24adb931a169456d4bfb828a0e9a57acca7025e330427a87e31a22124c4098af497eb018c3854bf1905e1b641f14bef905612a43744bed87be26625f4c54107e12f9e4e08bdd94922d6250fc5ed143e17ba5edc533115621a25ecc5e110c9104e45288a708252f4e1ce80ce97a310842704bcf92422eb2022c3a300892f36404859d0ffd19d61a18674938319e44e084d8880319ac20047cf86b2146a279cd050f9e1ec456280a509e50b5e17982d69793166c3248bc8974f2f545ef8ba713092f2e3928a430e3d2f2631c8a090c7d28566048b14913b228450a889c8487090c4324b7d927a2df25cdc50117352f1e65f8b559a0a2d5235ecb150d792f1629f869c913f211c29f889e976f1b442c68bb695bb26344a98adc8ba708542e94b8599aa124a5b4c2530c0226122d7c9850b5e1804129499b930e027c4cd4b55993e1aa46538cd509260bfa592cb5513012c5e4648343151f1a8c38749f59162237a4f1ccb30d52197a3a9c7530f8125e64c5847d1131257e584884b97be2a5a224cbeb164910ce22484328ba7084c2e9448b89162bda3b5c1c90ed51a3e36e83308c3f121c23f45d3930e10ac5b0455d88d613822a3cb15089d14a649b848685f7174c5478546832b1a8c4c588d5170a2604404898306b21b44347897d0a52212417d8195130a248449b897f095220bc580880308a62da43d48b290c52187c0ff884a85f70cac187830d10920d6436886a311aa260417d890d130a248449b89e30b1a2edc4bf42fb91aa0d641a9898505f62c0c417897e8a5325f44c586d110121a8c5c28981130a248429481950aba098c2c68b6912be084c10a885510862bda2aec98110121b440ca8b03105e25fa294c985124225f44c5898306b21b4440486a311aa2e144c085290aba16344bf84a9105e19ac40188b514e6252c4af82c705aa2c0446789ed11fe06b4322892b162e25e2425c9f510952ede417866b116a2c024f1c9e3032604ac4fe4551895215425b4c9210da2202422987a912fe08ec0ff823f095220bc27385c50c32200a58bc4c9162d2c06243895b11b9257e1988bb71192263c243495b883a123a2aec6d1130e278c5b0815b02ba134c4bf85950f7222d44178331103623244c74529931623544c1835906a626144be8b8505f62c0c417897e85f71a3c36888090d4626044c381a112fe171c4178aed0ffe028458084a709a6049453e858f108e22d42ae8b6910360bec46188ff0a52257c49d895a9787348c0524bc1917e22944364bbf840e2cf25dbc331167a2eda587c65d197d14462ee8390832b261c0d081950a2226da0d5c1ab161d2ef62ee865686230c442704a7392a220c45394a03940617d25ddc8cd029e0e7a5d1c44517452ee64898b8c976f232438b4bb58a0e13d45b94bb38a5e12924dbc4ad136d2eb61cf88cd0a5e21925d5c5e112262ab24dbc9b70ffd2ea621581a103350e3e2c680e7071d2e9e33d8b528907055c241497782b2) (ReplayFast.packedGroup 6 0x1b744c1820d040e2fd461589890a1a33c465986a917aa15245ce8981134e109c5f187d7193e2e2453b8ba516b230a430887f30a0e201c4c289150b360f445fc8ab712a60b4c26981b5114630544bf8b1b0c9a2d7441783eb0a022d3c65f8ba719aa2c2427a8ca71a2232ec6938b57137a029422e8c33061e0c1c6ce8dc716e130ce06f8539185a30c64bf882f1086126461184a4985b07ec28c8686828f254c25f81469857254c3b988090aa225fa5fcc6b502992fd616a86dd0f7225fc4a9882f095224444c48a8112f92e8e25989b296f713242d5848e95b734445ab8ada96eb210c48a891c8ca724fc3294b258bc2196a56dcd7115b518e64c386490b1a18e2478c595127e23c41c24b0593e60ec256dcd050f6226f45d14ad38dba13ca560c7b712c523ce4c288db0a5e23ca552c26d16e92a66352827a828b2c1c4be8b1b12fe15343448baf176226c40a28b6694df166c48a87349437108424e402b826600ac1f8463b895220bc1f1443b8c76286c21d4a65855609fa528c54107e129064c083431649288624a82f30dd127f629b891505ed27c64c689530efe2b6c5208a649357262c187832e935326142cd89850a6e1924479491795a60d8a429c849065d210603d82808e0b116454c46f98cd6234c53946638a6e245443545d994421764323466192ea163434d46579b2636140408ad10ad7143469345258cc22612279c8c9066110962f08915050d0df6186830f07062d8a1bdc70b0a950dc634c8a6e86d316540aa848c86b71aec35c829c868f26342c9893309190cb622c827e8647112c584428f8db2291a011c3c1130e008c4c2891517190a2622c87c90b8103a62cd80e8807326a425940238782261c01189810f0e1e2447488eb11f623e41e389851566192425f88410a5614942e686468047261401c80230d4a0f044c3859b077e0f1c4bf84a90f0620bc36886e90b161fec47c88eb012a201440687870da220bc5e088d70a4621b4487852f0e0a123c25f816715d50256337849880c714dc4b14039930625f401186a50782261c1bd8369182a0efc69783b30772279c1e389a706460cb468283470ee623e43c3878911d62624678850d12fe2c6c25483eb173a1f1c2138ba500162d645f287d706e21b7419482010ff6367464f8811101a20142688b070aea06b43248b4f17c22fe41ad8b5d0a0200e41758b09194e04bc66084f50fc6344428388131a4e2b4422e837d0a1a349c5688c15134e0fac3e38ba516b20bac5848ca7130e18045f58b890952166c3c186a5012a050408c8d71008e2d6c14480810966207c14788a900122f5422486c910e603945bf806286fb09fc03d807f17e90dc64bf898706e215ac1ac83351192258c297859d08490dc64c384a90ae90d1e19183c1077e0f1c1a3897e80c735fc279403986b20dec1b8837d07660ee42e489bf0cae2744155814100c604c4385822f046600e412f4657810e02145fa45c997920d640608b41096608cc4e886f9010e1c2a2b5c9890686013454d848b907e25ea212c98712fe12a41ac859b0cd61a4c19a8c2d1192258c297839f02ce05944768712868f261c25486e8865b0efc1e0897f06f2261a191c82f12fd0a3e09b84f1122a0a26252886d11920472060c137018109c629784be81c70d641008a50818303b4099407993060d645e48983186212ca036c9410761009603d80c080470f044c383bf078e008c3b989171012109425884af0915008e1e383bf07820da41bd8983004a0ca44c489870b3601b44be89af107e0aac03180e311d601e413d845900f60d8c1de8023097e2a6c58285c081c71b74523897e80f31b744c3881112fe12a42654025804a25fc1e383bf0782261c1b484a9105e25f44c48c1b0dd100964be898913060f044c3859b00da0dec1b483bf07660ee41e389af02820aac368806312fe12a43c1882f148e1fec47c88eb10222034402827b08b201ec1b183bd007e12fc03c80250a5e0d1c252856b01c501e601f897f105e12a436889fd00a22b3c21083a707ae25fc24784870cd607e2037c66b12fd01b61e383bf07820ee41d9836906f6214c4c28079130e01bc194832d00da20bc4bf406d93061b742cd898912fa26bc15382ab028209c447c88eb00da12a44bf406d8ff62044406880504f611641a389ab008e0e9c08e85c10c92191403684a50ad604ca138ca4712fd01be1e0898700de12a44bf406f878e0f044c389850b3617241e389e7077e0f044c3836906f6214c4c2807912fa26bc4c48983000201bc138828f0f12073c155814b0da21aa41448d0503ce35fc35d8cb3182a34bc474832311aa22f4136839f02ce25fc41789048b9310ec1e08ac1130d15ae27884d30931047629c853702390d1e2cd8a9b0b82198c54e4323931214346788a7f0f8e0fd45ce8ba516b22f945a78be117f20d6c00587d716ba113c3f98507100e36745288d71193e174440a8501103a32fc66a84f51a22349c56880811b0a364c33e851708662cfc3388d911b0235d456289bd16ae32ec6538ba716110a3e4c3891517190a2614789af12f909c600b8011002a195a0e8c915154901e61e0898510a626241bd8369077e0f1c2b5885313120f1c1df837106f609c403c83c1130a07442e4897d00fe1b4422c89150d4a261c2cd897f09520d1c3c18a1d148e0a743fd88f911de))) (q (q (ReplayFast.packedGroup 6 0x17f407285d5115a1e846c68451103e36746ba8d871b2619f428b8433167e19c46c88d810f4e35fc11383a1128e32cc1058a66984f0da43cd4643947a1e243c3897f11d219242548642983714dc3044bfd804617625fcc9d916ad2fd65ea867b17a729fc5a744cf899e261a5e5c6dd040e291a5dfcd85103e309a5d8cb9d084e2f9c5f2814317c218dc5a74a17942e15c218ec73b063a1d0a57ac98919e2143457a4b9787820f1c4c384a911e92d46500859d0ff52c8646b8bb295ef107c1384ae98bca14824f5c97f1066083a27fc3a109fd23c610489ea8beb25fc254882f03f117b62fa88f10bd9088e4c688430445277e06b859d0eb1122660889df149909ee4c5870b124d02ae2298488814f02ac053827a8f7f11a43df87ba954f22d447f854f08812a6e5db866b11fd2a564c5870b0a35010604d8041159d26b64c18133135a04d2539c97f08e220ac33584a909cd299e215839087770eec5e94a3b82aa212e4c28bd510950f4e0d283d2890316542cd84809173262c1df830f040e0cc23e5c9210bfe1f2c45c83de946f0784501c2a70539279643688c90665273646488d5066d1db6352876c938723242d649b7927e24d402d499f930a2f542bc499d8dd60b1a473c0e7130915e65f586010af11c7e128871e8c6b11cc52646318dba1512316c8c700c5179e002883a8963239c4c6448d8c5a18c431a899d02aa12c42578985131a1edc48a8223091a2a542f38aca933b267431686310c6a2614257898d09621edc48a8223091a2a542f38aca933b12ac1e0883912f925de1a78357132d25be3a7848e9223178425248e786060f041098215085602fa460c4a912fd228e6ce85d916e100e601c827e8e6f26340a4824d0e6e262241bc8731afd1f7e3a7899c8fbb2024547441b84b20efc21244038806106c1fe47cf980207c44c04677930a24541a3465799f2344c4098815103a195c33b4437882613c42c184368f9325fc269847109c11eb62a08aa68f17143469147598ab2239a382c98d13ca0e2a33ac54101ee17aa31cc93f074214fc290460d927e0e8444b4609930223a42b946059316084453345d993160d4c181833689c7234c27145b3905e2d4a2d3c20703e513de21080ee89c720dc0044443888e117c221448382ae056438544558206040427e897e8897112c1878383061a008c22a884912261dcc57b4455946e261a225c9811326261221fc87510e2131a21dc487091d00ae11d81ff005510b63b0853f0cd61a72213c427175e0fd453b8b89170e270c5d84255931209543c54401885a10fc22543718ee6306a191c43f06450d865fe898286571dcc22a4327931a09641df838485ab1f2438242d386c21812167cb511315015602a89828593211446042c7908a0dc213bc7cf131508b610685b2841f10044bf41f39642262a0f8c2010ce906ae17481aa83d72e5c4be416d8cde29ca071c97713190306241898c817f1d644c64095813e26da033cbbf1315016e4c684f7070901664c6873514761c7a025c43b130d00c6071898a805b280c2f9402b89c625fa014c20f12dd009e00787de803f0efc4c5401b8042007c0a540038006262a00cc983045e08b40ee883b0261000e4c182d305aa084c10a802b041a0854109898305920b4c16782d50006019c0b480268007263442a83a512022124193832b0bba0c0c1c580870ec2178422c802d0032006c4c2897d1502262432d880915d21a8c3b389810c1a0a7c09d8047000600a2016c98d074a0e2c4c280870ec20e9401684590bc2260c4048ae90d4609dc4c0860d0cb61eb4025860903d620ec0f8856100b60162016c989150225f2015c987133e2732014ca9d0949009e03389850b2a254c4c182c705aa02544bf84a9004e228c05f8031005a00a454d83250ac1009e10a821300ce267c4c1809512a625fc2548595130a2454480802b064a2f2c3c48639130204ec09a8027153615d204ac97f00ce05b44a986dd095220bc4888067059e0b244808985012a16544c484b3122a05ac4a9829f0efe24d43924095841a08541098067133e07cc4c08985120216544a986dd12fe12a43c18163105e24544c1895301821b9c46a84210e7e02544218bcb092e1f743af84c883e708541098067130a19244cf89010b2a254c2ec87b907862acc48a88c70a6e1edc38f81f30fe2169a31cc9530f0e1fc447486388bb3261429b80670b2a0854109899f12a6261455983d1097e192448089150bb21c92033c95300ce26142cd81d09553132424744c59552228a231c9151309019e5fa83d1040e1b744c2859b122a118c4d486490a6e231c32384c513062fd41e8820d17f22adc4c2859b12a6118c32488a3122a14dc36e82cf059230ac4c48289118e03c416382d31086019c195830f005603041118865096630ca262cc350fba12fc20584c4986b210c32489150a6e254c2ec80e898671a941d64463930a24542cd86dd059e0b241068bf512a60b4c4c08c331086019c18789330e69019e4c18843122a166c1e880df0a72129445288a9114e118c3f284bf00ce25fc337841f0cce123c5bd874f0c9a0aea231c843122a2bda033c91507a2260c5fc8ab701e214e40338843094a22ac61a8843122a166c4a986bb10ea03a424684bf08c6107c4bf4c35986a23540998107066d30d629c859b0e8a30b42434c339a0a) (ReplayFast.packedGroup 6 0x19ac1134451836e1d12224c44908a2027c4be44518956254c3688422885f210c46c435193160d442174103820603fc48e88c90b5911260c6818f062e26341d2805a8873107c3758371113d10be106851a88330ec407384690bed089e539882b04722c120b7c58d1309028e051858d1309028e0c68419031e0c5c0518989136e25fc33584711341028e5c5898b0832062c255897f13d6108420f82270b422b0c00080a314d214f40b7422788e219ac49e89a082df22ac0b7893d119a089c1cf441992fa25fc04f837912fa027c18b818f031a26345c58989074a016a200c8cd09490e8e4c683a300b50fbe4c2859b0c8d0f4e09f858113010eb61cf859d13390df634f83b0862f261418b898a86e3108446a83f086d321b4509886886ab1fec51c87f8862f0c5c2cd898d061e0c342ef897c862f25f404d809713161774424893085cb232448e42cb94a22b2a162ccd517690ad61798b4284e724fc5724271931212cc13e426d933e1af2122c8d5066d089e35b889a83ef1b44265417f8d7224e446988a082df11b4335893d0b462682097c8c710c503964c286490a49023e5688ac508ba2c4a03ac98500461dcc4c488eb11f223bc47d87870f1228f40a481a101ca260c03a808f06b20cdc199836d07060c3c1be830d0e16177c460862312fe01ec12f819b04f209fc23986a5107e29145bb8bc1023a17e441888230faa1d7c291408f81ca260c5fe80e5130601d40d08985004623e447788fb0f0e1e2451e808f0c360df4368812f11aa0cda097c97f105e25840be82c50e7e04bc256809f150e07e43fd83170596072c33983550762039c278823b0fb61322097c97f140a153a047c98300ea26140118773131223bc3c38789147a25fc417812f11aa1ecc19b86dd011e0e0c187837d0bbe23043118b7708e613742ee87b9077a1fec4068843122a12a44a9859b116a1f4c1388c30825f25fc47d88eb13da06844c288f911de1e1c3c4817d058a1b4447c817d12fe20bc47d88eb13da23bc39f812f140a27fc256888509d20ec410d82b4825f25fc4f6854f1309043e4c4807f14c9011e1d3883b008e043a03ac0230ee6262447588f911de23ec1b48075184e123441c897f0c36188c017809b0bba0cdc2d686d111aa0b94417812f0a3207ec2e2412f92fe04bc1d8841d03f21cfa097c98501fa14d453182730c8d03965ea8549171229dc1fa8be30fae0d0c64f833d119205fc0b7869f16360fac53a8c290c2225fc6b881a10046089c3b989890a1a33c43bf8d0511d623e447788fb0292260c5ce8b4f174e2c5428080e5130605fc0b7869f12fe261401188eb11f223bc47d87870f121dcc51e836f07060da40ae815b04f21b4422c88cf025e186c13d83ef056a12fc20c874f105e123a097c245105e0b1424786ed090e153c51884d304da266c5a840e581ca23241a1869f12fe008c47588f911f61b7c376882f06e1039666487ed0a0e201c07288c10c36188c4f7812f11f223ac47d88c111de00bc04f809b012e1774368897f130a28f441784990ff620340fb85410a4221844918c2283ef2034421891509c6166c254882f12660d1c0fb83ad01f627cc6118ae8875b24742fa8af7185907de48a894f108622d42a78c2316ea21b420e86a503ee129429c876283ef2ef4247412f9072066c0fb81b903620ec41f289af075a0d9c22c86d107de12fc0b381650e221f544f98473144627441e940e5934e2c6c5ea89850046089c3b989890a1a33c43bf8d0511d623e44778a3d0292305c0ce8c2703222d84584844917d606e46978ca716fe18041f28815025e2d2c4de89af1a222b142b583931aea2b443ce8b07010203946c387a110422d6c3d28d930f4e3644342851708662cfc6ce867087a71aec37143b58c8e14e445989c50ec50dc651e83711182186c31189ef03f2059c0db88f3097d0dc62188b61095a1fea162caa5083a2daa122c15b02ba2ef4385805715bd05be0b7898282ff1a944c1816f8f120d0c47588c911f22194122859d097e059438787d5101a20144c2817f085e1c4c0b3816f128a0b1431181f8858b23ac47c88ef11f6309c4bf8a8703960ec431284f90ce613c20fcc1f909ca072c1d84227930a1dcc4c4822713020b14011898a85d3122c08c42c583560d044c542278c8628f43c4878712fe133c47588f911de260c4c58c2716360fac3e383f500161e243c388fb11f20b142958be717ca1f5c3008beb17ee30343218c1716ba113c5ce83d1147a25fc267877313120e5417483b507a6232c2868cf10efe3414475814906820cfc5c38c9f1ae2018c4fe86630aca1404352827908720dc422c807b02961b242e1870117aa15342fe8b07080211242ea88ad01ca329c5bf87ed1b1a33ec3d0812f169626f42838d130ad6114440580a5088a116c6ba881f1b0e364c6ce867d0a2e10cc59f86711b2236043d38d7f044e0dec65942c58c86305c58d83eb0f8e0fd40058a3d0f121e1c4bf84cf0ee626241ca82e9076a0f4c465850d19e21dfc68288eb11f223bc47d8149131612fc1a0833f077a2e1c64f8d7100c627f433189c10a6e1a945f28983173a09e421c83710fae159422c807b0296180436484d10a9a170c5ea85dd174e0b146148b1516122c1c2808ca70a2a330409782530fc6124c27a8b7f100e34444de87b1014a11140408c2717d6)) (q (ReplayFast.packedGroup 6 0xbac4a988430142262c35a86af031e0634255844910f221d445583cf12fa026c04b80f512a623a433686d9080626a41d840f581ae16c43c480f512121cac2f082510a211126175884300ea231c331898487b30bac4a984ab16a50eee04f897c876b09345d1407580ea027c4be407580ea25f2162cc9f0a020b1203ac07513150c2e33384e680eb0bac499895310860c2c17580a11456210c017893312c225fc33589530d6a1abc4c084ab0da2162c52387fb130a204403a8a7d14da2bac20f8a870bea2b52185ca6f13090bae0c6818f12fa026c04f809705d6262c4c683a50bba0c2a175c0a10d6a1abc53f80a312fa00bc6bf897f013e025c04d898d1ae2063c0c684ab0cd60bac28e898b0bba2ab407583b5083e1074561839f08d6239c34d43b58bc214744bf866b09c217d423588e9073e294c1d889850b1a19244f642eb8da22e74213800b17ce2f943eb8beb17ee268c5a782eb162a113c4c086b514561abc4c18d05131636744c685dd155a17844bf866b0ba226144cf858d116a19741dd86330c3a29f44f683b113e6107423583b5150d0eee2c6898d0bba34bc6e4863b157a2bd44ca8c9f127e07c454d43b583762baa0a2c565028903ae39480ea85df0b9c4c488110ee61ff2050c0a105de26344c5830f061a177c4be4317927e2dba0a3c14713150c4e6788d05193e1aa46538cd5197613d456d42c59ae232cc3548cbf0fe60b12177c97d0142025c4a988491316026c2ee8985126619620a3c359040207ca07ac9530cda03d40a341fb9092235418988a0834722c444e418b941225fa0c2c4ff13190286050898281e326344c584ff0eee068a069c98d0742016a050c2ef095603c44c486d107c6254c0c6818f155a37244c682ef01e22624404818b095606141f180a10c5e2c3460283851802034c4c040f185de03c40c7818d095607ec4c58d9d0b5a249c3688985062e260429b8649118e254c0a6858b0ff6182437f840b15810c5e4c68dc9155a016c18b80a3127e0e540c58359077609444c28201193e08d411b82310f5a183424f80b50282112415086270c6907ee0c7818d07b207ec1ec82ef01e2063c2558953029a1ba44c589270da2082c3fd881112fa177c4bf83d108c610e453641fb931a3724556805b130a1634069c3a1073a24fc06982ef01e2063c4c58d9d0b5a249c3688031067a082c64f84490c4e18744a58951193e03c40c789c3130a17841778a931a5e028c6828d71031a12ac4be8b070bbe25fc58d83b5018e2f9c23385d11afe20245ce81fa88cf1c5c388869f16de06040dd8a868893028c1d085d11afe0e740698a931a5e34146b8818f09560f8c4be8b0716362f9c5ce81fa887326144a988430b4a24cc39a866b0f12040c4858b6f00ea16a21ecc0f1031e063418b83d9122a26121ecc985031a063c18b89531086166c16580a3095606340c7831712a6255c0c5898b0b92249a18bc98d151a278402d42ef92e203c2168c93f0a8205dc4dc41e383c62162165c93f074a1cd2136c0ed026e26b2121c539022d03c60c784ab131625f404f802f12fe03c44a986d104860cdc13686d30a3a29b2136c8c912fe027c4a984ab03ee20442c586e9029a210c0c5898105a223ac47d807504da1bd43768aeb10ca14bc4c2426d8e86108420f8a6d05962612121c9530b1607dc374884311aa09b43a286f30dda0b4445e88eb04850b46421867681d725fc33580ea84db19b436c841f120907ee53f87c707ea002c5f287d717d62fdc4d18611131233c42868395130a2f543ce8bdf0d1a2a5c13640f18956062c0c6818f1ae2028c4be809b013e29fc0178d7f1a5e03c416888d503f626344bf80970da20c2c3ef87450cd61be449f89e10e961bdc37e87fb0c5e18cc30e894b08cd07ee6e4898d0f8e0fd400585d112fe34bc6ce8cb3193e1aa4368830b0fbe1d1433583a50c1a2e745f3874917d614f45f28bf711ba13f43eb89a308ca07ec308869b0fe6182c5f5842717ca2fdc606858d17ae2f7c5f98c09162a2c6c5e383d90d021a3458342d1931a25fc28d83370dba232433582d1084210741f88541061624fc0bb89e11372233444d88b108ca07ec2f642d1891e1d2455685e112fe19ac0fc84e111da11ac17788cd17760e7c16889448617016c1c289890eee2c0a078cdc90f8e0fd4005897f1b3a262c659841f0db624145f3832f066e2f9464f87d70d521b4c4c08b4f17c2050c30887f301e217446b882eb162a267c5e340f181e21e32177c98d07a2211c1cb8639070903c6078830b020e04ca116c47b1319089e20e896e82df23345644049809204ec08c40a3814626240b78b8a8347262c116854a82df027c4be40a3895606340c7831702de26dc051818b12fe27ac21089830cd611c433a83f106a6262a051c449031a063c18b89b702de062c255898b12fe19ac2388aab01461eb44158bd08147089c0b78449031a063c18b89b712fe2aac44488810a8219ac23885f1108628fc42388450146062c2558a4f106627ac11c81a3083e0ec41cf84390d562ab43dd85e105de0bf44c287450b762b4c431446793160e1c4c285e108ce1f0419883b508f9089e4bf8227031a063c18b89b7031605bc224882b09161ae4450448b955615042558371041d089e224818d031e0c5c4db816f014612ac454897f0cd611c42f8897f08e2) (ReplayFast.packedGroup 6 0x19e653f86788d9f29fc3e343eb87d619e235ac8c70dfd0eee16f83ba8ceb19d44c54025802a009214ec29d09490dee1bd898a8ba7275c2e946398c7226221e4c20d07910d361a6898a89472afc4c1443988722632221c4a308850b0e16189868d1b29bc4c64683923e1d7a2d3c2630e6d080e2d3898a8083080c02045a381b2277a214c42912fd151e21084d309c912f6269847309d50b2625e898c849f11ac2d1882483d71b3c164414592fe260c383814503d626343468a7f0f8e0fd45f5868317ce093c42585468d1b05544c583c10e0a20e20a2ca7f170e2e743e383f513821a344c081450d6a2e9c2a345518da220241f385508e0f29fc5f38c1514fe1f1c1fa868d17ca1f845ae8bd518511c16417802e8dff14dc45886a3124221ba163c6d50efa0b1a366c6d114ad07ae3668915171a07ac3668953173a109c0058bd517c61f5c2cd87f10f0e1e244bf8b1b0cd60fac4858be714be30a422746cd8d9a2f9c58d83ea83d725fc5ce84270dfe254c53f8be717ca1a3425487050da220bc0fb8579148e00bc38487070f0e1c3c5ea8c290a8e2e9c0d081eb05aa2d3a387c9810c92306a382cb9d084e2f9c3468c1517621b0a37fc6ff14fe2f9a37fcc17173a109c3468be50fc22d745ea8c288deb210c1a3414594fe051236fcb9d084e0fdc3468c150fc22d745e986b48d9b305c5ce84270d1a2f943f08b5d17aa30a22d0c7d70b411b0e5ae87e08b4316843f046bd87d61f1a35acbe517c2050a350cbeb0c020f42346c00b17ca1f5a127cbe517ee268a0f1c24f03c51a0e5f5800b0fb21f5c3008bd717c50c5618a89808597210c165467f96da2a9a28ac51516d119de6598cbb152119d61a183328cdf13244cc88d10e89199e254897e8cb335fc41b887b0e89193e38987110d4a193a321c7a30d850bbe26485ab0e8907ae4be804d03d60bbc05e463f89a606d447a426b8ee609aa1ecc95307b118e64908a348657212419546358952254c2d9462f9312094460c46279a0a26f2312c63f141a1902311c9a51319185e67889890f461e2a306c985153a283a305c91510862dd41d88a27126d00964be890d00491146228873a8c1321241974607930a114c4ed45ed8b1a19ac45a45c1928a0bea2bbc8790fe914b64c68263077e1de223fc6d10f0e0b2218dc9850b861704326824a82932aec0a4898c8027005c0078013131a17742014319897a008c1818390860f24f459140838dba0834243848f0bda181c0418306862b285c2bb4307860e10744bf4307894a260c4eb83b1081e23242ec898d122a2612130c9150e09095e34f86cd0f9a0ab44c440838dba0834243848f01061cc4580897e81071b741068487091e020c20e897e8107083436e84870c12260c1a986070bda123c210821513ae0ec4002869f16721b3433f898111920cdc1838319062a0c6c56c883b04c20ec4002869f0c121b7410684870c0e2ce44c08983091e10841a9867f1192275c19b831b1076085456c831506320c1c1568257010608544c183530dba0834303869f0cfe23244eb833715b2123c1e185d9131a1acc4c2852f073e107c4bf4261931211fc3e6826101050a762968a110d320e7a041c0830539182650989848c0f222c44187448bdb21ec4398744857b35c46ba879312b21e4215bc2bd056e04f219cc207077e0ce2033c98b077e019a25bc98d096e290c56e43c987922a2a2e4c52f11bd10ce4c080db01ae231c2058608879b10f41e684328b8f234c3378951106917160408bbe869b0d3460f45b18bbe16961b1870b007e2b3a2d0cc2916b916065ea8c288aff19245af8980897b0e2c4f384bc8063262c0a389e7006115e64178a7088871e24221456b8bc224545564565805e20bc4bf455d8d4620244c782fa8ab70e941288b4084db09b44c1404980922602074c84301d115363f187ed13b232fa23dcb1b07d629d45a7847a854f09441538a228a572f54614452781ce1a6a292c363072e2be228cc69f15cd14464c583591529143e53f856489ff081410484aa85a71d343a582d30ab6181a27cc213042a12aa171c98900fe0ae4171828089d3191437043f98c2e0fe21d1c3a31311133e5be86ea8043008400e8c191311132e34f88a906d112d64c38c1714762c22255c42b0d42214442544a1974a2d6224fc97f094215741cf448d87ce2c0a245cb5d162a28ec60a40918122280a23dc98517aa2e9c584857902aa3052233cdc90706371a231c98907ca26ba224c205039d10e61df847a88471ddc13185c68587055452e426f84de0b0c29040c587ca12cc0d480cb0189100e4c683bf10a211ea1eccab708450b6634182d887a32fdc60643a3931a0e84128838885d732cc354871885b32fe4293418f931a05541d140f5895a1d9c28740eb8d8a2622050c8e1175901d617882a5136500be4be80a101ea1ad451586af05d601d42d28933108612ac04f802f031e0374075858a831f25fc3358961096a217420e81f90da2123a07ac2eb00ea16944998843130602840c784ab13160d641ec895312fa025c4bf84030a362a5436e83d10b161fdc53682d90cd6254c2d289b501ea261448589808807026c04b89b50bba1cd21ecc09f12f9076e0a4825103b50f3e2ee8926877720443fe857f0f122d4207ac933108616944a989090da21fec408843880eb0f644c480750776))))) (q (q (q (ReplayFast.packedGroup 6 0x211c5008983018a0f1c41786e881af1b0451080ea818b15144c6403d92fe0054466822d02be21144238a011086212401e897f045a20bc0af8015119a07d41338987018a25fc116882f11161b744c18843131a21144238a0102be005446681f50fee0f1c3ff88830fea0e8422f884904a21de44c285e10bb2232458086ed131d03165818988807b260c417898d03ea262c1a986e9078e146a00ac97f1116211c44180f112fe099c4c389831316210c4c6801507720f1c1d9822d047221144238a0102be20bc36b83e3157a25f40628559130200f4194898908e6035c23880d481af26244c3847308e227fc1d081e914461b144c282ab028208cc2c680ef0c7a2ac41d3403d909221144238843131a057c116897f04ce00541e38883111a262c11c8a01130e035c4178b510dae2af41f1880d100a1ba41dc83b3110e28fc0b6855902ce26046178335067a00f20b6c9cb130903c641782b281ab0e8451b40c59396261201ec98912fa261c4bf8473131a11c44ff846502da2a1c12a83a10f1e27444c281c5055201e42c68665163e17cc28980c70ed625d200ac97f105e25fc00a898b1106211c44582b31092210c4c68267130e08e4201820102be11cc36b8471007a15640b289811306176419e834113860d843ee8988807b220c423888b05662124421815f108a280400b898d0dae22341338987077a221c2d489c3007a21444c2898713fe16342f9864116de16e42da8518807b034c0788988802b25fc4c5823902be2124238851b1092210c441888d02be25fc13389871116262c11c884705660a3c19786d7002a0ef406b8845140211cc4c68887147e0e841cb847903d221543bc89d1130a165401e829904ca0be411989ff02da260c2f985d91386035419e840902ca03bc3ee89890189102636b89870b521a4c5b7894b018e095a1b0c1e90742094436289d105f208cc1b083e4880715144c142b381ae1b64159428f9092220c445898b04720ef41b186d70a36082c159426782be262c421898d110e220c51f88490782099c235815e84cf23341de823904ce26344c583c10dba251c4c1426787420a3c4c6898b078209441338397131210ac5d5833711921a8c557802713050a3e1c28a8d0c4620bc2ca898513fe119447f828f04162c02147c947130508b64c5822d0426085410686dd108626341df815f1116221c4418849017e100c4c2859512fe27fc40042659302231c387423986a6260a116c98b108626341df8849128e260a0cbc98b0782146c2d682110416044c21581970aca066a0c7c4e102ce012a0afc98b108626340af83bf0782261c422884712fe28044178d2f07720f1c1d986c31b92222c44688871106063c36e83e3157a1fdc3fd898517aa30441168987130603dc58d86bd07ea26242868cf107422e744bf8a01105e30546ce898b09a62a8c4f98421083e04c459486eb028218fc682898117120fdc36f89a701de04ec5cf8c2917be1e7c0bd8b5d150635c42a686a90a0e201c40a82390dba1bdc10087f48473327c6538707173234446938ad101020af456289bd16ae32ec659823504c908b625c8421046e1cea0c7c843131a262c0af83bf0782261c423897f078e063c0a48251051e26243bd8984831f210c4c68849108e221c446897f02be21144c583bf14020f044c38983031e26241d0822d05920e4c2f08985182203dc41783b9078e0ecc361888b110628fc19a84090842107c20e84b90262233459484d30c7e213c26280b50f06139c39789810abe06b432688af021a158c4be83db00c2071447b883b0da2144c0f08729047208ec03a83df0cdd1026421898d108e25fc0af8845131628041e08987105e19ac270422d9316210c4c6815f0782261c4bf888d110e211c4228a01130a3044361897f0cd624642108aa2831f26344c583bf0782261c1e38bf10ef626120afc6c31092146c4bf818f108a211c1168a01105e1b740af814910121ffa0afc6dd10862634443888b12fe063c4228847140220bc361898b111a220c42481850b2a261420488cd02be107c4c3873b090630420c7c97f105e1b0c421898d111622344438883109226240698595130a063c4218849131a26244c280d312fe20bc361898b1116223444388831822260c2a286dd09061cec2108918831f261c0c7815d02b617bc51883e90a360dec36e845108831944220422d8d86210c42484b10d86212428d884312fe223444389851822262c424822c8963261c4c584b10a3508b610a8213131a0efc428822c82bf1b6c06b898d0742262c1e0815f131a262c1e0859502ba05540ad85ef130a17f42fd84870e8a09ec4c1415f870a016c05f8aad029226242f08337065e23243ee8bcd02be196a11fc50f1689087e10f823f0ed11c3e205870e8e6b1d4c07347318bb20cbc46486510e571a8c40487168e5320a43c087f68d87262c1a989828c071b74100882908a115f6455857d0c0515d64c384a90ae900ce01e803287d70fac26c8b9d173d026604c85dc8b4315242d0461580161a243eb86a10d85183e3078239047e18544cc85ab0ec90316062897c886b1af421a44f599ae13d2384ccd71695124e66b84928cbb33545a5454d8cba1532383c65d19811406280854c8dff14046604427884e2f8a1fac3f517c51a261fa8be480170fd4005467b8d1219ea340c6890d01) (q (ReplayFast.packedGroup 6 0xf0c16887630e1503e603784210d7224f414788b101f2212442e852102fe1c8c4688be90a7a0ec4265840d11861f0c3d7866081f3108449e8025020e07ac2c68337119225fc20f84a916fa11c4375839f080628bc07c8aad0b76084a1bec58d0ad617bc16bc25104260e1a147c58d08d217f414742138bc22b9c4f6892306f90436009830d0cf100964be898904b2108401283a512fe05b420f841d13ee0b5c10a810d0952000c21c858d09e611fc5ba8443073e14bc3358c2c804b009420f897e804b00941ac88d513120964109897e85af26244c088c70a6e18fc57383270d32212459482ba817f25f416f82150a361584199830d061e02fa109c58d083a17b43358bb7153622c429a84db127e11ac0b68400804b084c012841f12fd00964c4802512fd084e4c08649118e14dc0d7897f118e262412c85ed042621240844213916214dc324858d0ad604bc34f80e70c8d0096210897d042a0b7c12c841d095217b437c866b04262124186830f0bba0424486802504be230c45f84730852141433042138a361b2c2b58213119224745ba88cd064e0f0c168875306c50266106865b01320b5a18ccbb3073d098646b868309e105de375846082e705cc0bb83f0845b171c25484cf0cd611c449e86cd15362034402817191a21982086c30d061e19e2084c5ed0b1a19ac18b40d58ee21d5c1d8845915322f6a05fc109021a11da037c98b00de02fc40486a30da205d41588b030e42173438b406f931602fc368898904a209842c6818507de08b44c4825107420c641c9839506a6108403780150bb211bc0b880d5081111be128818504c2254c3e9893308de16344398a9b12fd11be252852f097e107c4bf43ef9302192446385371352126c0d7843313da0fbc3a183b10f6e17fc2fc869f0b16218c45b85aa88130cf41a98561115e20ec084810d00c101be128818506060d4c1d0842103d2146c11a82a3053220fc03784730dbe1584260422d817e041c4c589890606034a083c6d1081208b408343d997fe053a116c84d07b1080e257872882eb23242ec41078b1a24544a9817481f311bc35585b7080502fe10189810a6e192421988c71316041c07c86a312420c0c05f88e10f6e2192101c1070d46262c1a982030bb22324181851b0dba03e449080bf0ee6238411687b71012170217bc015123908b60858809162d03e6083898b060603e44c08649118e14dc21980bf15fe130a083c98904b209842c680f9045a0aea07cc98b08420c0c1a9897d0bb2146c10a88c90dba084c083822d12fe15844c583530dbe108418180bf04b209842c6866b083a107c09880f301f224341e184dd08e61a7426688ef0bfa039c54f869512c90aee4c08649118e14dc0d784a505ee0aea083c97d05be041c086810911ca11da3a9c763020e04c23a1c4a505ee0aea10ac21510ad1cde21088d507e10b6612982d880cb019401347198bba1ee442b470f908e172237bc1b5034215940aa819a8dd324cc55346df8842150409846db82fa132c46489068db30b7c486820d05ad1186230839e8d871e7c0f744a388421504251468b87622dbc3458936862f2474265831702d9139e07e84e681e32e9407846c1927a23fa35bc8d506b21d120f5c77d03d5028e0aa80a310710e6e210813f0ac1040607e8101123907ee0fd833287172c4409e839b071517ce2f982528c831c8c39c86408d6712fc48a8b8c8d1b248c17241d18b36254c0e8468b927e05b233cc90d1502177232dc20d0961195e5998b0f09fe327a326c6a3179d190e1b485e115311906664864084832c3c120438d994e0e320d7c1af030215c2320ccb30e310e36383838c8c7f231c4d48b748c2f2c3c6548677173217c22f9cbd5168917c64c48cf10cad17be25f8b8c8b9f262c39c873306b2214c44e45cd93160c0c34545c58292200c3ff895304c626322dcc353161516d64248b3c8aeb202c693881515a2228a2b1c98d07420c0c3bc455f8a6a129228cc47d1679144e4c688430d1913d62e685cf01ce1abc44b405d80ba20ea273c1050c1507164c2892107f626ec0e285c2818b210c06242419732090427a44d99a22202c693881515a2171223cc7a308f234a405284450b8913161cc8393071112c64c583590a350a864c5820d04ed053e1cf86eb0d6e053a14dc29b13c20a821d1c5e1124224541d1449392a615d207cc7b90a89003e007885101bd036e07c80db097e07aa23cc6430c2d11b64bf882b095219ac5714451980200a44c042618bc20982204c6990d65100e2f88be90bdd099e1df826686730d0c19c43b5970a0d84249438d973213d41b0c9d919750cd60208362865306b4324853a856b0e94131829e85631dcc0a48184855f14dc48f88c515cd0a3e2f88be9143d099e4c587b90a89095633c84d9173a143a121c4550a2907be0f7898484732d140facb9d173d07be3008a82838b06b4121416d8bc224541c5415f876222c452c401f9086007c4c64141896609fa078cb5914920faa00ec2f3003a07741da40eb968a292434040d7827604dc15a4071948201c455040c592261dcc3e9403d90760abc158813c802b057c239898b108626344468887108e2114424897f1402099c4c38015119a07bc0fa846d13720e8401e81e9018a120c06b83c701a62c941c640c5908626344bf822d002a23340af81f5108a) (ReplayFast.packedGroup 6 0x143468888071a4e00ec4c48251095216544be836f12a60b5420a88f50aae06240c1818d077604b401c403b9b921de46b885e10c8e248c22280e70ca222ec34f82dd025e1fd40b88ad1014a34bc31384f9007505c632c895c80cf18045f58b4717e6147c5ea8b448077329c32040338d9e25fc5ce8ba513ee107c20e800b17d618043ec866b001216544be8421134e2d6434483270a56113c1e9803307a626244bf841d131619ac00485950606176446485ed002a24742658b6f04a2194a019c17f0df217b41d485ed116226244c5897d06860c6c0b882c1040e085403380331842241c2da85dd06e606a40d1803b05e90b064c4850d04a234144c583431b9217b467886010d9e2e944d38b590d1214ac0058beb0fb20c9c2278cb31b3a25f469782c10c9214dc28e82470fe6141c4038d71102a2dc45688d271a222e6432b89070b6a0b5a160cd2f13121434682897d19e218043678ba5134e2d64344852b00162fac3ec8327089e32cc23d854d161e141c40386a9173234446938ad108ba0b021d4c6d107ce11c4267893d045a1b041d4869b16de1ab44a588d107dd0f9e6788c9f0a02141c6598b331b9226244c58d9d0b2a3414128850d100e0fe446482c5062634bc23d821509f2192429b84ab04260c3406183e70ef10fe66828cf1193e140428389890a1a201c6598b331b92262c6ce82c5062634bc10a84f909560c3419843ef8f8625d217ac6bb05e90f9e49f8a9a848f26241738595048e175408785fb0bc2191a1e9c97f083a051a1e7cd9d1b920b121c5c98b02ba0f3a170c51d0d650b064c48251131626040268343063604e41608dc911450b064c4898b07060dbc198832f0432216c4d74033931625f4026834305c222e403380330e3104f64c4813d162220ec03f82c104fd0e1e406868286fb11cc17d43459b92189c562845b05790ce65a48b66864f1a24295848a86370d140d542fb84a212cc4e842f995a20b6e6e4895c85af05f4073866b0b1a17b434d81a308d627a2147c6b90c0509ae3528462843f081c69741fb8a1a36746e483f882e319ac37c858d13161ae449e8471099e2dbc18387c305fa07ec36e8bcb12d2252c0b841fb83f60cc20b9c3d31691043618183388013262c004841d12fd03e61ac8c0113021a8c40480f880130024135800912fa05cc08681d112fe1b441d786a312420d2420f863b07ce0284594894b12a214bc38788bf1162114c10f876909d2172a135c9931301074647083a5075e1a8c490842112fe098c10a8635083e0e140098b29073e0c342ee890d0a5e1c3c3c288b108b2087c2e1410d8842264c4c081d1074a25fc10a8635021a0c9a0e8c97f0da20ebc40486a312420d2420f863b0f2e1dd416d83e71652252c4a88bc10a5e1c3c18d85c30c1e22c20dbc6a31242270c4c788090d4609ac3e786d113860bea0b9c173083a25fa0c0c8cd0d6905ce004897f028f0ebc2f6841f15da22c41cf88cd0b9103e60db818101f2051c38640f9828e2fec59b406f8f9e1b444e187dc801300244c08649118e14dc0d7843301f2262412883a502da2b9c34c8b2900de2124012406f874a231c02d89a916e900960b687428013002420e897e801325fc4be806f1312009407c817300121b441d2825102da12a420f89f7005e07442cd814c83a32624682850d19e232cc4d383a500b621246e4825102da34bc6b886a90d9e2e745d28b590d1230545ea85a10fe6141c403881518522d745ef858d020e2e24287879f03de2c3c5cc8d111a4e2b446ce8b70829b254c421857909c61e0c0fb8b210cd9002637b897f13ee107c36884a9074a09440b684210e721ccc0e88009029a166c4a988430af20e7c3c18b2103ed0746284839506b209442b08bc9026e156c17882f9071505ee22189530cd6039c5c689330d2611942fb8787154905ce0b9841d12fd05ce4bf806f051e212420f817311aa07ac25482d082e70b5c0378025083e0a3c42480f91b3a34bc210839b0ac204ec0bd8137173a25f4414802f182a269c5838b4902e62d9c65986cf00162e945ac86890fae07ac5948d710d5207446e48cf1131217446bf8b1b0aa62d1c0a18b5d0fc21fcc283825102da2f54083879f17122a0c28a861685af01bc0f5841f09520a3c424873905a100be017883885a324f45c1885d0a7e05da147c1d101f226241d2805a820f192446385370e8503e607c841d12fd03e607c806f020e05fc4bf4107931209441ac88d50b1a041c424817d12fe17b43358109144e1a2a083c9890b1a016c49f8a9b12fd03e64c482d101f210744bf40f98b1a262403780f917121924463853704a20a3c16b8849021225fa07cc06f01f237240bf897e81f3041c1878849131203e41288d05134e0094697806f12fe262428686cf04aa1a24350800b0c022fac3ec858d19e225f42f6866b02122e744588a27166e143c6ce868b168e1abc3a4825702fa2fcc39c8a15089e0b14173847d04322102168c9810c92231c29b851d035e10cc128837d109204244bf428f92fe05fe48a8b8d083e17b425f88b1080d041e4c48251020e210c19b88c9021225fa083c0f90ad626242868d050d9e095434486a1001618045f587d9004a34bc678806f1b92016c5ea8bdf17e62854227897f127e163420f85ed0cd62dbc458869f1b3a0cbc28d8337058a23241728aaf119a))) (q (q (ReplayFast.packedGroup 6 0x262c2ca897d084200e44c48cf10d521fcc283809310920dfc233836b061a177404889010e320b7c486885f006a26045c382bb193e013c2bf8537118e143c48f891b166615cc2ab80bf1a0a14344038b1b01660c4a048c0090042024c2338849084225fc20e841f13ee2e740398039160e1b3c5ea83f502aa30545d28033196630a42458d9d1a5e032c4bf84a91a5e262c0498009004205642ee836b08ce0e0c1bf88490842107420f89f7173a01cc01c8cf10d9e2f541fa8155182a2e9401985a119662624614848b01aa25f44d384a91a5e33c43678bd507ea055460a8b9d174a00cc2d086a90fe6141c4c48c290916055c0ac8d9d131611f433a8343063620b446a83571636024446384cb03ae02944d3898917aa2c1c3678b9d174a00cc5ef8155182a25f4541816902c61e7c37381350aa6027406440a5961e2e6405281eb05a102466b886a919e226242e88d7f17aa055460a89c7160e25f45c4847b161e2e642f88b57197632a428a8b2d08aa05ac0d186db014e1ae404886c881ab14341e78d0503d605a40b1873705a1032e4c08b87163610742ca81071236247c5ce850f095233c43678bd507ea2e9401985a10d521fcc2838989083e02cc5878b99017607ac0b4816306e20b4205fc8c709961bac06a814e817735c4682850d16e502ce5ea8bdf03de1be43cf85850cf502966b88d050a1a34442ba409d856e25ea049c421001225fc010841d083e27dc5ce8073007226243678bd507ea055460a8ba500661684614848b02ae05644c5859512fa0274210800912fe008420e841f13ee2e74039803919e21b3c5ea83f502aa30545d280330b4232cc35487f30a0e2624614848b02ae05646ce898b0b2a25f44d38089193e2ccc5cc80a51202106c10a82df04b202fc19884f318420d5c1a080dd0c9214dc31f8289022a044c5738923050e02ec352869f07620e4c48b8281159a0f5c04980b3074e032c2ed40dd931209644be8c9f1ae21aa467885d11afe2e746598bd502aa30542ca8b07171211ec6538cbb16ae33e4689881301ba10744218b75099610740bd40dd9b920a1c23c839313c61e7458d8514813b26043248537118e0374480841b04b2146c3238ae712461a9434f83b1057e013c37786e50d6e1aec48b809d006903764c088c70a6e19244c48d9d0b2a029412884250c8e2b9c491869f0e060afc1d840a58d5233c46598c9f16662e646b887f30a0e26242e88d7f02aa1654697808d1b9217c45ab8cbb194e11ec3248537118e09441098286811b1b4425489150299022628c898a807317446bf86cf17aa0fd40aa8c15174a00cc2d08c29091632cc0ab81591b3a262c2ca897d0d521fcc01c8b070d9e2f541fa8ba50066168465986a90fe61a8c49085d11852122c6ce898b0b2a25f423e8d71132602244c08b8908f6212423385dd134e07cc10a8b0f126e23546978b8b16362e1436882ff1602090c6544039993e2ccc0468981014a1c6401c40a58b2a02344c086a3124217446bf8d9d1316029401c8901042a13cc4288ae7000214bc1cf845f0ef502963518921131622c4387848d1202030c279898f0da22c0201ccd2f171618d46e48038811b2484324853701ca248c0c0408992422cf419889810c9214dc07288cd0d1901ce4c5835300420024210891880d312341d780dd0c9900e66b8899308f62d52019cbdd04a900864bf841d001200cc2ca897f00720084335893d16de17b445884710d362df439c841f05ae133c42488cd049e1a7c4e185bb0b7a218a033c51b166e2124265403992fe107401c897f006617b4010866b001225f4458898904a2262c1ac859508421cb439c87270e66107c2e7889d10922334302851b13860f0c235820b046a08c41b1869b09b610ac03480e713ba01cc1f8825710220a8c14d839d06ca07040878089011a070a01cc97f1316008407c8146806725fc00480210bb223242e6854b0dba19ac2ca87270e66107411a82310e5626240198471002a1a6c26580e6806716541d0825105461b141568473081a149a010c97f0cd600242ca841d083e27dc37c802108e2133c49e86b90d361eec5b785f90bfe1f0c368822d129619ba010c97f083e00e401989810a3a00ec6788989083a05fc6e485ed0c021b3c5c382550d120024295800b17d61f64193844f173a143c29b8649196636742ca897d1a0a094428680670a3a00ec4c4825119e217b445886010d9e0954344852b00162fac3ec8327089e143c29b86491966262c2ca897d048e1fcc28388c7025e029410f803b13120b9c1288dc90ba235fc659898b0c022fac6ce8595014a35c410984ff040a086432b820905fe0084087842b1952052c60a85f280cf327c46385011666141c40381a91a5e0b7c189821300ce043c0c641a993121434678841d02fe0f3a0c6c9b102e32bec0a5412f93120b9c1288221042609e44d7845907f6039c32886af04ad0296483833110920b5a01dcaed075e0e7a01cc6010d9e00cc5c382550d120024295800b17d61f64193844f12fe260429b864913ee1074659898b0cd636742ca83530a8a17342ec86dd0cae327c46487e90d522e1401c85450dba262c1a983030b2a24843988646807300e42f6893d0d8225ac4488aaa80731b3c1938cb30cae1aa46788b9913121b7418185370c9227dc20e866b0b2a108468283a104a2) (ReplayFast.packedGroup 6 0x17a42f2810b129636740c580bb0a420e34424847b00b5042e4c584a90cd62a8c2f285e90df220bc1ac838703161484424860510aa082c28d40e5868206aa06ec98d04a20bcc014801301ca1b64186843881af01b44c6803d131225f44c5898119e236740548d2f193e30541fb8b8914ee002c3008beb0fb213446e486890d422d74280850701760e345d08bd517bd02a6128802905be0262036c98d12fe00f41e3898b077201b405480ab905e25f44c482e7131626041a18251009a12a42c6814f00922a840498a89023214e42f08b1100c207541d38459000a1b442e180e70ca2256a054c98d130200c4036cb8914ee2f541fa8c9f182a18041fb8c2917be2d7403686ff194e2fd4541406d8ba235fc6b8898d13160efc697803d131214346828cf1182a327c5c48a7700162f541fa87d709a20fdc6148b5d0a02141c4038815103a37240368d111a4e2b440408d851b26367405440a186b226341d283b904a2120c11b8231059201d4588856080db1aa45cc405397422f545ef403d92fe262c4c0897d007a0d0c029806d006a02841d7882f0952260402689210d4620243688b0303ee123c3ba895112961bec3a786fd0e921934125898f07620ff42298629038902864c0898b0d4601b401e82070b6a014c1a18907006a25fc41784a9124224dc5e086d10e7e2c04492874b01ae0e1c40c406f905e12a433581f90da2123a036c98b12fe05344c64053807a2604018898c807b058c351892112fe25f4404814700de20bc3688053007a3674404806f0da225fc254882f0b8a26340a383a502c61a8c49085d11ae235fc60a80031a5e0fdc0508849126e00d424780ab090d00f601e8849126e01b401a80aa807b252c4a888090da212a441785c5131a0e9435189211316260428d858d066213cc061835706821cac4c78b4d15ce2c04125853907aa114c1fd81ad0c32047c01a86a7007a029a06bc4531296254440484a90fde1ea4370823b03fe0c2a055c66b0be902863548cb3193e2e2453b800b0d121f5c26887f31b9226341c28bd508f630a45ae8bc680a7202403786d112fe12a441785c5075e051c0b186a31242262c4c0898d12fa0f8c0098003014221241868937121a01b405588d50642014c1de8857007e2ca4093860c80a703ec4c5830d0da20e9440486a31242177442880871502074402980a681570ebc404882f09521b44401877507c6000c3518921166e2a3c5738bad0a5e05944e540a1875e202441784a90da2200c3ba83e3000617144c683a50d4624844c58287070a0cc427980c309aa263c5738bad160214bc1de82b30216114c42886bb039e00ac13a863880db01b446a8b0080df26340a383a51012058c351892113160d6403786dd0daa1b5c59b864d014211343ba877b04a22e4a037c98b06b226340a383a51012058c351892112fe163403789511296031c4248bc10156262c0b18147131a0e94063830f0e1608d41188b2a815701b44f285fd08ca229c27d80ab0dc2191436340c786b2263428d848300b606da037c58d131a0e9440484a90d4625f44c583870cca1a4c06b842302d20f8c075883104c21c3c59a83bd02ca01bc3ee87150bba22fc06380871332037414f416993160d64351892108a2083432d809900da177416f8053010e0ad20a3c1630d4624844bf898b130217b43358aed028e25fc57681630d4624844c5835902d21b7436a86d7166e2eb20b4c98b06b225fc576866b0b1a17b440484a902c61a8c490898112fa01b4106817112a2252c0b485ad109224dc41784870e2a05ac4248c230b9105ae24681650b5205aa0b8c20d101212a40fb4147905e1b4437c8171129605a40a38245109224dc243848f006905c637c86d1105e19ac2c685ed070e00d4247887f0a51051e37c86d1105e19ac2c686a312422edc3ef8937028e21fa0b5c6250ade27d20b4c58d10121a8c49088c9162e1cac4c7894111b60ec4466875d0eb605943128645133224ac3e5406d8d46248459b8067131e01b20b1c97f131605344c6414f8b1a19ac41e414d878e0efc368863a82972e2458e83eb17aa2f7c60a8bf51505050e12682f3179209b45a0413b9242250c45886be826b37244c48cf10a1a044c05f412f8a7a15f2089cbd50d8504163ed8b7a81c30e3405d40df86c6177407080de81f326c42c48170819b2cbc59684550a06033447140eb904620143fd40c99a0a0322072c3a502b205ac29240dd92561f443ed40d7892a0bcc1f140c98f62032468840d59a0a203c4038d110a1a33bc1c640cb87da03aa064c65d06c21c2205fc54d0072141c26c40b38c9203f4082838e807332cc5878038811f32cc5998cf11a0a00e46538d111976349c04789bd0d522d5a042c0850556274200ec2df049a035c09d813704e6043c00e40a786b6304a052c661062213aa04ec1490e3d007600e83a6812726244c0804d05d102464c689150b36254c3bf89350e4901ce6b88b070d9e002c34487d709a21fcc67885071a0a201c40a897d0a1e2d1c0a18b5d16662e646888d2715a2020415e8ac50c4e2d5c65d8ca706720c8a003c66f09f6001a01cc6a9173100d6004898d12a600864c689330a2500264c58021001200d41ac8421123100d60398b070d9e00240108bd507ea055460a897f173a2e9401985a11852122c4fb841f083a32cc0ab81591b3a)) (q (ReplayFast.packedGroup 6 0x231c304882f1846127c34c836880d3001c4c6898b002625fa01ec24b0dc500960038993131214dc4bf806f007a1b4c01285950b322ca428488cd14f500964bf8025000e01bc03488490a6e231c207882f0da2037425486490cd61be401a848f0e9e194408383fb123613b4264812f076101a600389931312009401e898d12fe094429b806f0c921094323882f0da2194401a848e804b25fc01e806f131a001c4c9898904a2262c29b88c70c9212a41d2835900d201cc186884901ba19ac28e86250c7a00d42ac895100ea1424012816d14f603ec252839f0826289203ac85100ae2462039c98d04a20e9402d84250c0a055c0ac80a715cd01be4c6898b000e004c4bf4069918e14dc32485950b2e1664164859d0bc22b9c34c8b2911d21d64132840b073615ea009c58d002500f6003898d12fe00f4030c8c70a6e262c2c6866b172e17b441786f90da2037401a848f10fe1d3c3a68487123a04bc48d8b7a807b00f45c38255131625f44c6897f0cd6001c2c68b9700c2262432484a90c7a18942ab8559007a2e1c01a80691a5e36746788c15193e18045f58a7700161f642688dc90d121a845ae85010a0e02ec1c68ba117aa2f7a034c25105421f9c36c8001093d0186003897f0da619ac2c686490c4a202457686d10aae0e7c34b85691292264201ec03d006a001c28e88c712fe19ac2f6858d0c9212a431285a30ace15b45a486d1105e121c3898699093d014e65382ea807b1634003898d131625fc009c66b172d001e4c6898b130200f40038353060625f44bf805300260ee41974013931626041a180130952053c4c48251012617840268a89009212cc1738aa10a720464335858d07422c44030883b03aa00140f082a708b228744f98b9480a70d4c086834300260c0c16786dd0c75004e4ac85d8800f262c4c6803d06062e2453b800b182a341464f800700a635c40098d2f00de25fc00984a9000e262c4c6803d06061b4402981751012176403480071316263401e830300a60e840634069905e07dc2e28899105e0054034828501b221ec43982b280df2624678850d01a611ec0ab815917aa329c1fa87d709a20dec65982eb0d521fcc2838807102a36741a28ad101922ccc5ae83f71851004e4c6803d1316001c02982630026038c133405392fe263401e898b000e01bc417807312fe263401e800702ea18c43518809038e014a039c98904a2158c2f081750c6217b400a8035020210ea037c06f1312262c01e8007131a0c0c1d0825112fe19ac25481e9006a2a8c2398299046a251a037c03d000e25fc4c681750da220244a080538bda005409d40079316263401e8dc9078e0efc697805301ba01bc03a86d1011e12a441780eb03ee03f42698b1b13160d4c4c0801500e61d3c3a680d701420e6c391871d10ee229c458872f000d01ce4c4850d182a327c5c48cb30d5209544c583531302269c247839b09ee2e746ce807281fb023c03a898d078e262c1df84a903ee1b44075882f00a600f406e80cd091e035e00a88190141033621084b881431bb43798368811f30545c48a77131a01bc4c4898b17aa0fd458e83eb18522d742868d0519e2327c00587d709a201d465986a90fe6141c40383bf1a5e0f1c6e48601029636740474075982a327c5c48a7700162634037898904a2262c029803d17aa0fd43eb84d10a1a33c46b883bf1a5e0ecc1dc83c706060d4c4c089a712fa34140f4897f00ea00542548b1b07d630a45ef8b5d0a02141c4038815014207dc6178b071022132c06683ed0226329c1c68d111a4e2b4404080d716362e245b2898081af37244c68d9d0b721e4c19e8ac502f20b644de40a78d4a2ef2007c98d0606005c00781570a7224444e7406f931a262c0a6897e80a726344c58053131205344bf406d97422f545ef405380da262c4c089a71b3a35c44c683bf1a5e14346828cf1182a327c5c48a7700162fac30087d909a20fdc34486a116ba14042838807102a37240298ca7071a34446938ad101020af456289bd1722094c58d8bd503ea2d12036c98d131605344bf403d971229dc4c0803d01ae25f45ea83f5028a17446b88d7f134e305468280fd00da34bc6ce8b1b07d630a45ef8b5d026a2e745cf406d92fe03f44c6806f074a262c01e80d7131209440368035040e029a07ec98d130200c406b406f931a25fc01e806d01ae042c60a8b8914ee262c4c08343131225f45ea83f50d422d740268139028a143467885d11ae235fc6e48d0500de34bc6ce80bf17420fdc5ef406f895219ac2c685ed13160d0c4be80e5006a081c55185b5120e11cc0be806f01fa23fc0d1893f18420bd2085c0311301035e0368035007a25fc06b810b131233c464f898d074a09446bf882f0da2123c0a389890006029a0a3cd2f0e9e1d240eb8b8914ee2f541fa86a9196617446b8800b182a34141fb81fa8217035c4bf866b0b1a17b40368035095220bc36886f9091e1d3c3a5874d0e92121c5b78b49125603744cc82cd150d029e25486d1105e123c3a580dd10321d243a6866b0df2194454386a703f22a8c29e8b490bd20b342908b7b10921f6c06182ad014d03764a5838681af00f46788c15193e2e2453b800b131626244c680d717aa0fd43eb84d112fa260458d83eb18522d742808507074a25fc0368251095200d46e4866b01ba34bc41786f91546) (ReplayFast.packedGroup 6 0x23fc0fc402b931a25fc00e800300562a341288075131100ae06e801d131a00d44bf86d1118217b42c6866b00562544039898b000600744c686d1138612c4302820b085615ac02a89811316007400185ad068215944c6897d0c0a12c41058ba903720cf421589711a5e270c6ce8b89163625fc335858d0bda1b443118185127e0e6447f87510f3a01e447f8a77001618045f587d9193e0fac34486a10c2237245ea8bdf17e628542808b070196147c6538707076a02ec5cc8cf10a9e1caa03cc989090e1caa039c82f184621fc2478487014214d447f85c500f1015612881490aba2622015c97f0cd616342f680dd003a263401a86d1118200ac4be8b8914ee002c3008beb0fb2327c58d83eb0d121a843088dc9131a260400e898b000601544048b07131233c40728251098a0f245ea8d2f17be2fcc50a85010a0e01cc001801d131a056c0ae851080e7034c02d839d1b3a16b405d833d071a1e74039402b905e1be4015887f091e308c243853511fe01e632984a480e7032c28f4055800600744e1897f0bda263436880550ad601cc4c5800312fe25f446083c903ed01ce4c486a30e56263c243405582b60574288402b8b4e2ae2012c3bd083e302c1b1401d9316000c1e080a7131900662c6882f0cd6089c5b78749091d005e5ce823e800f25342984003811e001c00189530b3625fc2548783003a210c48a801901ba00ac4c5897d000e166c0128019000625fc25489530f06260405489891086245404e801d09c620bc0fb86d1006a235c487807306a601541d5854b01ca005c11a8b4080e7144c449888f0e8d00ae01a882f03ee1b44042890f091d007600380a71315000e003895312fe25f403c89891316006400e8073006a00ac00c801d004a000c2a1402b8606144c4178893111e131a00ec0070b3625fc4c580190046144c43b807910862454012897d094a14e401583b71312260407b83ab06a600741a5811b067a205a015c4a90f0600aa03cc00712a601e2042c87b10e6209c2634079818a001a014c6af0e92103200cc97f0952001c4a98019000e18dc4bf401992fe001c2cd895309521e0c06e84e3105e1b4400c800712fa25fc4a984a9131626042cd878301522624368882f09c62454421809d004a0b2c0148a47011a07dc20f88d700420d6402a802301ca23bc00b852116820bec11e8be90d4d0066113801900571b4441784e301ba210c48a89530b36088c28984970992123c20f84bf0a5e1294452887110ea0bba00cc007122a262c0118035091e1d2c3a4874d0992092c40c860b09de00ac1ef401786b203b413681370262015c00c808702c2177406f80170a21006604289d100f20d3400c82330d8900a64c58359000e24542cd884312a625f44bf84a90152262404e80250596037400e80290446144c3f2892d0286158426981b3037a108441e86a70316274425282a50552176c08e402992fa0b7c01480071316008c04c40ab90220b7c0fb40a98952254c2d9408f800e254c2cd8ab305c1009601280070b36254c55982e08107327c65986a9173501ce126835105e608341828a06804b001c4a98021004a01cc2e6898b014e001a039c0070b3625fc33589d50bda262c05385d1108624546b8808f131214346788c150c022fac5c48a7700161f6464f84d11302269c01283531a0a12a45c6834707ee0c0c01a8175160e1a2428d84cb0d422e746ce84fd16ba143c2808b470a0e2e844038ca7071a3444693844500e61f9404140739a5e2b44040881f163616bc5c889bd158a35d46c38d930cfa145c21e8b3f0ce236443d387a50f4201cc4f140a792b2008c010408f9772001a012c00712fe00943248492804b02a4053898904a225fc012808f0216001c333898b130225f41a18953029e02ac049835706da0cba054c00712a60082053cbb9000d023e04789890a1a33c460a860117d62e2453b800b0fb2327c268898b1302269c003859b12fe19ac4ea8025126635fc4be8d0512a60fdc34486a116ba140428388071ae217440748021006a2e746ce850f168e2e84653838d1a22349c222881d014e1f943f580a90a9e123a053c5d11ae218045f58d051a5e2b440408d851b2619f428b843d167e19c46c88d811aea2b144de8b7f04a62f545a2408f800e18d44bf406f905e089a034c8d506b22a6a012c9591316001c0118020800f001c324898b131a0094181806f13120944034808f090225fc25480dd0a6e158c2f0864701c6030406983530cd623d441789190a22146c4a884210dba0b4c247408f800e26344bf8013131501d61318777069101be4c9800680d3263401280690b9a2634003806f04a2264c4c4406f92fe19ac4c5802500d2001c4c6830300de26241a984a9006a146c0308073874207a411a86c508e62a8a037c02500d2262c2b185e10b1a001c32480b30d8e231c404865480d326344c58007002625fa012c58d00d200d4012806f1092001c4bf84a90cd601cc47a891f12a220bc55185f5184617a45744073800e192429b80251246191c037884912fe12a4034866b0bae23d401a84eb12a2252c20988c710d501be012898d00de2624003864912fe12a412880690a6e109432380350cd6175c551406f9326001a012c98d000e25fc03080070b1a25fc33584a911ea252c4a886490c4a1564034898b006a14742f6802506b2)))) (q (q (ReplayFast.packedGroup 6 0xc4bf882b000a004c00440078c8621aa002c97f0952083a001c0070006262c181898d122a21241a34003800a000c4c4859b000e262c25b844b12f9000e001800500aa25fa001c003000a254c0104003800e262c002838106da2604001897d03420cac00b83430125005e002859b0006001c4c5830d061e177c1c18023107225fc33589d5122a2e343c485ed126606840cd803507020db4460884901ba005c2d2807704be01ec2168c0b003a11cc25e86b30b3a20c441184050cc2072c45f864e802f20bc368848f0e9207e2006c29104f90016003898b131a001429b864913ce212400188c7132626244bf802f131a163400280071316000c4f3803512fa25fc3358017000e262c4c9898904a2000c186830f0bbe14dc32489e7006612a4001800713160c3418785df13ce00d442486f70b4a00340ae802a806701840aa8838802f264c4c48849118e132c29b8649061a005c25485a30cd6231c29b8411062a072454388311046037446385370c9206fc2088633062a07242c18587144a098448d829c802f005c0c48155085617b402b83b102e6135a017c0610da220bc0aa8227002f2634128858d0212084c28440058006262c4c088c1000e26344f38035061a0c3c4bf866b002e0d0c4be85df03422904038813f169200140188980800b20bc017819b024a048c593882d0dba11f41cb848f00ee07e40028046805f26041a1818302ba10ac23e88f100860ccc09385e2802f25fc335898b000e26344f380350bea001c4c5898d005e25fc4c0866b12fa00344f380350da220bc2478cb3124226241288b8914ee37244248487169209bc1fb893f0d1216040b68d9d002d0036003898b124226241288a130bc2000c186830f0bbe037446089e7006a212437b85a50bda00340ae825f175205b46058473097a0a4441880a5082626bc45f8a5a805f25fc335898b000e26344f38035109200cc001898112fa0684003898b131a0c3418785df12fe19ac460858d13ce00d442486f70b4a17b4134815d00ee0074032861b0c3a29f4433882f0aa200ba032c269078619ac2c6802b0a5e1674417874f181613944c481bb0d462cea019c82f0da2089c24785f51162157c243402f98162622015c0dd094a01f4452876108e623f441880a4803b22c448e84a505ca289c08e85e70d15005e4c4850d1a0a33c45c48a7700161a243eb8c9f0c221aa43f98507100e11ec2458b0f0625001e00b801d006a001c17086670b45005e00b8993000d005e4c480070b1a000c00e898d006a005c00a83a1074614dc324825101a6191c032815d128e0dec36e84a50ca221cc43d8740802f001c00b89931311005e2e88d7f1b9226344be802f1a5e00746b8898b000634142868251098a2f54546858d0a922fac30087d9160e1b3c1fa83d100662e1c12a8bdf17e62854227802b002e1784490856b071233c40ad815d073a11f40378d9d065e0cc405f834f067e147c3ce8b1b0d01005e3008bd50d9e0fd41e885490fb22e1c12a8bdf17e6285422785d1003a00d46bf802f1a5e001c29b86491316191c2fc85ff1b3a0cbc46a835900e6147c00b80ff0d5e13d4034875505da0abc39a85ab12762544397401781ce162400b40739ae2341405f899319e100ae0198003003a26341288a8d17d616346e4802f1a5e001c01580730ad6056c0ae851080e7264c678860117aa1b3c1fa83d10a921f645c3825517be2fcc50a844f193e140428388c70a6e19243238ae70d3e039c5ce85890a1e2d146ce851f01c101be0f1833480d31cf45198740806700744c6858d12fa001c29b86490006262c0d08033009a2cf4102820908562ab44bf825b0e0a11d2019c003003a26341288a8d000e00cc2b5818900d2000c4c5800706b2065a034c06112fd00ce003899319e200740018bd50a9226341288a8d0c022fac3ec86cf07ea0f4464f8611131600bc4be81a10b1a13142868dc91a5e14dc6828289173a2e940198bdf17e628546ce82c506b215940cb85ad037206c419e8115145202f202ac9530c92303c2ac82e0805f001c01785370c920154001897d000e264c4c4802f05aa0b7c00e8035013e23040d080bd022a1a3c3ac82e080ab10cc170402f800e000c4be801d131a098c546898b132626241e4802b800e01844bf401992662a9c4e68b74800f000c4c0801d12fe001c417801900560074001815302a225e2015c02f12f900664bf801d1302262c00381f1105e0d0c122802b0b361b44460866b006a2754247873b0d5e07e2003c02b12a625fc4c08021000e00740018155105e00bc4be40078b3600744c586d10bda24cc034833700aa262c00e859b126601a400188c1066e0cf428d86d1000e007401a89330032254c010800302ba056c00e8510800f254c5dc898903b6008401a85ed09ce24545c6866b108615944e1810316ea25f40d080e50792066c0dc81b107ca001c3ea84e1150e07e423981bb13a21c4c1b3826a800f26240dc81b107ca1fec0e384950d4a118c1b38393143a2e3c0038a290452034425e4055919201bc5ba402b92fe00744c08003131a20bc0158155005e25f2015c97f1302262c015882f06862634460805504a205244c481950d2101564bf8981005619ac2c6801d131607c4368882f131a00d41a182450e761abc39f88c100aa0074001815b02ba022202ac385127e) (q (ReplayFast.packedGroup 6 0x20bc368822708fa231c29b85950b9a01e404f871b035a084c29688490bba1b6c3a1885f000e247c48d84210cd219cc55440119a5e000c4c3898b078205740ad899301922624128850d12fe20bc368822719e211f446385370b2a17346bf80791b3a029c36d80e70022305c5ea83f50d422d745f586010016113c0388507044e32cc2e88d710b2a0f5c00d83b1116a19a43398b9d094212d401080771a0a1ae4009874b0de2003c43240118196004404d805114d606b410980cd07f5033e4c3898b07821de419880c30bc2084c1108ae7035a1bc453580cf0fe903462ca893f06e6030c55340cf8d761122066c45904e1032e0ae815b08fa0f0421585dd03a611243bc80c30d76105c37887f481932624128898702ba262c0ad847d07820dcc1ce8365065e0cc41a7833f0442118c4d7819f051a112453540c78136084456740c590562b8a051c471127a028a060c95f0719021e49e8086817f26ec3808440815f0d7c05740b98006029c3008beb0016305c26885d1131214346788bd507ea1d4435087f316ba141c5998807173225cc222881d00aa10f4025867d1b261e545e18d0d19f22d5c65d8ca717422f7c58d80f0801b0034164404f916a013c4178a01073e11ac26d89f312cd02de4c4825109a6281409680b701720502039c98904a21434678847308e234144e888070556205407c881d0942015425a843d071a01ca012c82f140200941cf4007916a039c45883fb08b2001a05ec93d1a0902ee2fe8447137502ce2fe88b50c56281200fcb1b003d02c622c80a8815f06e406740a993120f945148280802f1cd400b8974814f2c6c35e40a587b6124202cccf1182e261c0aa8bd5084e1a845ae80830a6e18042ca81ad03421dbc5c385fd14ee143c4c38bd502aa2fac02c8c17193e13443548cb30fe6141c40589c9163203e425084b5168a00141298cf913c62e043d18080814714f41f48595091102864c583c102b6057413d830d0b6102160428a0116ed02762568a01140a14fc5264099930e0f145b04089931209740e98911135d014e342805280df261c0ae815b13160f04044847d164e013418681ed0256017a030cd9d00de015421e804b1ae2018203cc98702aa1e6a029c05300f1024e2f08afc812327ec4b68570811f20cc253841f0f9102364c3815b032101d65878ca701aa32ec40a8b57103a032403a40878d7220a43df4085918e069c53e840b075902062228bc305b501fe0e6864e80fb1a943174079809610f200fc3eb1492007a03bc80712e6205417c406180c219f203ac05515a210f452a804a80e725cc598804a80c3364c6ba806080e332cc35487f280df116c40f406988b6361a032c081103d01860408d868017002c3ec40598a921f6202acdc90f79014e6e487c4809737243cc40078c42001a023c30f0e3100762b0801c808b27241c54043808e260201ec251098900de06c82b2806b0ecc0724033842200da017c59f0885008612080388007000c4c5401f886a2d62004c94511b5001664f8052800700140048003077e26342cd83cb122a007c02c40098006008400480908043000c4bf84a913d5004e24783710e89003e48d891f0cdd00164c586d1000600844bf8013005e0de44c6804317de1df43c084a9006a134c025803306b20014001897f095200841aa881100660d64601898917de1e040a4877d06f226340178015060600f40ef8045115a2b8405780b1001e01ec0f2828306c617841de8318807b000c009802f12fe0de44c6804300422fbc3be8781095200d4269804b0292300c4c48033002a0d5440880eb037a0d645e480dd007a004c019800312fe0084254803509a62fbc1ac80ef08421ed201ec3a700fe00f4210800902ce15841d98b29073e04f43c1852f05c60ae43528ab50bc22f042e38522807b25fc25487b4800b00141cd8aa512fe12a4415858d127a11b4238866b1692063c0b78418800b25fc4158004806b000c019897f105600d4001897f105600bc0668004806b001439c84a3170500ce4c5897f0952008436880eb00062fbc3c0877d06f22634415802f0026037435c85c7008600cc46a835306122ca446687830cde098456b4033800600844bf801317de1df43c084a9005e0de44c680430da203ac02a84d3009600cc0178055137e0084001897f17de00d4269897f0b8e1ae436884a9105603742108547063a2fb401e818b1546018444787ab059a041201ac131000600844bf801317de1df43c084a9005e0de44c6804300aa134c00a85c70d721b44075882b01ba04fc030841f16520e7c3c1852f0cde098448d84a4806700d4552803280c31b444bf882b044e171c35c84a901ba2fb401e818b0bea22442aa84ba80ab000c010897f00262fbc3be8781095200bc1bc898d00861b440758055000625fc25486d101d607dc41580dd019a035c2474055806a00cc2a0842107e1010e1e080a2806b25fc2e386b90da212a441580dd0066107c59488cd0f06292c494866e806725fc4158004805f008400189f112fe20ac5f780050012262c001858d12fe12a4335847110560f040c784ce80572f5422b4021800600844bf882b0009008e37d86f1065e21241b4402192a626344ac8008803b04c424e854109a62932009c01300061b4410189810c9214dc21988cd07b1005e4028990802726044c58953131a) (ReplayFast.packedGroup 6 0x1541e6804b0cfa364c0208794802325fc001898b00f222d44588d71130e262401e8007118e14dc2e88c17014e2f541fa86a116ba09443548beb0c02002c64f84d119661fcc1e08d9d001a1e741578ae710d20e8c3298b071afe2a9c00f88d311a2220400b80108027001c3548003014e262c03c8beb0c02002c60b8c9f09a232cc3f98cf10a0e26242868987078236744bf85d9048a35fc0098b008037001c3548003014e262c03c8beb0c02002c60b8c9f09a232cc3f98cf10a0e2624286898717aa0fd43508b5d0106056c0ae87b91a5e1b746b888c70a6e17444bf882f044e165412883c11b3a00844c482510a1a261c1e081a5072a29ac3bc85630116006a010c023000e231c29b8003182e262c03c80a7130e2f541fa86a116ba26242ca86a917d618040058c9f09a232cc3f98cf10a0e094428683c112fe0e741ab87790bc2084c57381ad0d3e1c6c58380e7095a170c010891d076200540518d05079d008e02c8d71000e231c29b85d119e2000c60b898b00f2029c5ea83f50d422d74041897f044e1aa45f586010016327c2688cb30fe6141c4c482510a1a261c1e08d9d07ba0d3c19b80b500f6119445a8673093a04cc2108541091e28c4578874b0ca6008a03dc07b044e028c50d84ba80f73414020807680b301640cf8a6b011601ec001898713160f0458d815b1312057449784ad000e1aa4053807917d618040058c17193e134465987f319e2141c2868bd507ea1a845ae808310161ee469786dd1ae2205429b85d10b2a36744bf85fd116a024c5ce832501e212d40028cf917022b440328055079a012c33e8d930f2a35fc1d185c3160e0082049c5fd08ca17446ce85d9048a35fc03b8d050d7224f41848bed058e2de426f817680f701ec4c4850d0bc20e8c00d877880f72b9c48e869f002a0ec46bf801280b3261c4c4803d145235c446385370dba089c2ca82510a1a0f940068ae70bc20e8c231810f04fe35fc0458459173a0164535406193f228f4055402d940205da00bc017005901066bf83a305ed008e2488922804335c429b85d10006305c4c58079014e261c5ea83f50d422d744bf882f0b2a001c3548cb3193e0f046ce8455116a02ec10d801f150e12d4210841f17d2233451884a5127a309403a401b9afe26bc03b82931a090036352869f01ce0032009c07701463412006c463012602a2003c0031316261c1e0897f000e064426981b90362003402083590402249c01885dd166e0ccc00d8849012e09a429b833f0a760ca400989210a662bcc303815f08b2240c0d78761097a11cc5058090801b264c006401393120b9c1f2807b050209fc3528bd8801b25fc001898713160f04003819109a601e40068593116a275424c81b10372262412882e7122a004c4c580db12660f042e680211316274c10282090782235412289ab0bba177c1e1825f178a0092010c8430dba24cc417842f10ba1074247895503f211cc2568a0109ba0762009c01b00260c34187836d0bbe14ec0d28a2d07ca0cb2009c9151086262c4c4853705ce094427983310cc6018c19f88a5114e1a941f2846305020e4c22c8997014a2862006c993001900465998751170a01d45d08bd517bd00364638003130e262c1e080110036001c009830d061e177c29d81a51312094429b8191036206e400685e1072628b457384590d4a02a2006c003130e262c1e08011000e0644009830d061e177c29d81a513160c3418785df13120f0412881b1037200344c5812b06660cec1108462801b184c2ee807b001a097a00dc98b06763072009c0111312001c001898713160f0412885d11ae214dc2868cf11966064458d81b1037201e43008beb014e305c556832f07e613cc2b5803d072a0d3c0928b9d170e2b9c5ea87510f3a2ebc2508b9f0d4a0fd45a2861518522f7c05482530fe62d745d08459195219dc2838021145a33e4405853b160e2e0404f83ff088a34bc3d18ad1158e0182008c989000e000c4c3898b078209442e88d7105ce14346788cb303222c6c2e68d7f00f23674053897f182e1b741048207040a34bc0088849061e17742ef8b63078601ec5ea825f170e0fd423983eb0d4218545ef8b5d0ea21fcc5d08507004201dc68286b9127a023c14a8489050214fc3b640119316081c69789d30dba26240038003130e0f0412885d11ae214dc173850d19e225fc4178cb3032206c40dc84d30b9a35fc03c8d9d014e305c5568385065e15ac01e8245072a0d3c0928b9d17aa25dc3a883e5175e12841fa861518522f7c3f98b5d1742141c01080771a0a1ae414780a3011e2e0c14b87450a7e09243758301060e23dc17e8a4f0762039c2568225065216fa003c98b0006261c0ad815d08fa001c0208044800f25fc0018987131620bc1e0815d02b611f42ca807913261b444c4822704a20b9c00388c70a6e1654421893307062454316866314c228c406186f10aed001e00384d3037206c40c388b501a200444248779065e0cc4061803d0bc20e541a78221016202fa008c993131209440ae815b08fa231c29b80cb00a2238a003c003130e262c1e0815d02b6264c064898905ce09444bf882f0da2089c23e88c70a6e165403c80cf10920c342ee80070bbe184c0288541084204a44718a31091e10fc01140078022000c4c3898b078205740ad899301922624173825112fe))) (q (q (ReplayFast.packedGroup 6 0x134c4c48251000e01e44bf800b0b2622d40008849061a0c3c1ba836d0c5a2d8c2ef816d144e14dc29d8329123a28b4208845900fe15c2000c98b0006261c1e080010b5a23244bf800d0322134c03c800b0b2622d4003849b13aa121c24c800f0822107438888050a6e245442184370949003e0008003130e262c1e085ad119225fc006819109a601e42c988b516e9002e001898713160f0400681911636134c0008989079234bc128850d19e20d64053807917d618040058c17000e327c2688d9d12fe06146b88d7f0ba214dc463801b1316000410582110006261c1e0800d1312094446385370ba206146bf8d7103222c6c26983c91a5e143467880a700f22fac300800b182e001c64f84d11b3a25fc417801f061e17745b185df07862e1c5ea832909ba0fac1fa800f08e630a45ef809116ba2e8400b8501071a163c2838077075a341200fc97f1316000c4c383c1000220bc006898904a2231c29b85d1030a35fc6b8819109a60f24697850d19e2029c03c8beb0c02002c60b8007193e13446ce805b0ad62f5449f8ae707ea1a6434f86a116ba1404283800f14f2005c47f841d09fa2c1c00f8bdf17420e3403b8d0508e21f24244853f1401006e13b851b061a2d8c2ef8b8717aa14ec19483eb07ea30a45ef8b5d174214041c6850700ee34144158471127a0b1c0488489002e14fc2c88084802333e45c0400f97d6180400584d107ea1a845ae85010a0e2c6c0478b9d1a0a03c40608076801b1b444bf8003131601e400089890b2a261c1e0800706b205740ad870b00ce09ec1b98045013600cc02b836b159e02dc0068cf1014e2fac300800b182e327c2688bd507ea1a845ae85010a0e22d42e883bd1ae20e0c1bd8d7f118e02845c383c91a5e14346ce84850d32013c12a853f096a2e741c6807300ee02f42f5400d916a2dbc1d8893d07ae0df426d40019326000c4c58079130e0f044bf80110da220bc11380010322134c00789330b261ba40068b6e801f000c4c3898b078200040c884d3000e262412880110da225fc41782270a8a35fc4638cb3193e01e46ce8d710a6e006a006c8d500cd0006001898713160044368897f105e089c1e088c700f21654000893301b60e0c061867f160228c4009803710f2222433140018022000c4c3898b078200042e88d71000e1aa400180a7131601e45f586010016305c64f84d119661fcc6788507131214344c38bd507ea1a845ae8083101605740ad859500221b444bf882f044e0f042a28d7f118e3674424830d06d6177436d85df00a2039c00684d3116a22c41d8836907ae01f2006c98702b6177c2ca898904a20f042868cf114d6017c0d68b8707f6116412a84b5000a33e45c08445103a01541e6804b0cfa364c3ca8ad1178634bc6868a0705be008468240018a360d5c29b8003130e16544c4825113160044368897f105e089c1e088c700f2146c061803d069e000426981b101a22a9c3bc8653072a003457340018022000c4c3898b0782030c2e88d71000e33c460b8079014e2f541fa86a116ba020c2ca898904a21b444bf882f044e15146bf86a917d618040058c9f09a232cc3f985070a1a36740118003130e262401e801113160f0406185d11ae2001c6788c1700f2029c5ea83f50d422d7404182510da215146bf86a917d618040058c9f09a232cc3f985071b3a25fc23285fd001e000c4c580790bfa25fc23280071312261c00886d1078215146bf86a9014e2fac300800b182e327c2688cb30fe633c4283850d1b3a067c4978a6b013e12b40008d2f00ee341435c893d06122de40bb400f801e06941ca80350e3629ac3bc8b87013e12b458d8001127e0fac6978b79096a01d435c830902ed003e4bf8003131601e42ca88b50ce619a44c380110782146c1a7853713120944368882f044e231c4bb800d07b60abc57384f10ca6003c43488891461008e58085fb014619fc682865300ee18ac697809f0e350086145827e8023000c4c58079130e0f044bf86dd0022064426980230b2622d441782270041008e001898713160f04008819109a61b744c482511966001c64f80791b3a25fc0c28d711afe14dc463882f044e006a010c8c716e9006e00b85910b1e006c186830f0bbe00941638d05173a02e200dc00713120944001898713160f044638537030a35fc6b8819100f2327c6598d9d12fe15ac573869914f2023c5ce8d050171005e45a801710920c5a00bc05b0ad624fc573869f16dd004e4998465005e17f45bc839e80231b744bf8003131620bc113859500f2231c00880db06de210c00986a500c5004e4998537131209444d782ad0052039c5b7864b0d0e27fc04e845900c209e2008c007118e000c60b898b00f2029c4c38bd507ea1a845ae815b02ba1ee469786dd12fe20bc11389890a1a33c45f586010016327c26883c100222124035830309960f3c1de80e71a0a11c449e80a3058e2de401683b08023001c46385d10d52000c053898b00f22fac300800b182e327c2688cb30fe633c428389890a1a261c5ea83f50d422d74041880b02b605743dc8d2f0dba25fc41782270b2a0f046ce8d71102a006c26981b9036222d458d8013002235c446385d104a214341f083950ef2158c49f8d7f16de2a9c03b84cb0d3e234c4688881002e3412008c011067a2e1c1f584b5000a33e45c08ad100ca) (ReplayFast.packedGroup 5 0x12c428880a10b5a00d41ac808d033a0e4419e84d30726253451483e516de0bc406282a3171e0774117822908e60c0402e801c802700044c08003130e003400588430022025c4c4825103420e741cc837706ce06440ce8915131614442d6803513860cf423183e514521a9413f8963015a14e457781210ec5002e001898713120034000898104a2004c6788003182e029c0008b8913022c6c1f58689130e068416186a116ba18544c48bd517be2e842a68507002217446b8803d013e34bc00684ad012e002c6bf850d073a262c6ce84b10a22028401885ad006a02340ce8c9f067a176c269838d07ca28a417880771a0a08ac6038a4e802702841c240118006261c006800113020684050853a801b000c0008981130e0684161800b1afe25fc354800d013e34bc41782270022164c6b885d1000a0644269800f916a0062002cd9d19e2000c60b80a700022e244c08b1b07d61a244c381a105861a845ae861500e2141c65989890a1a269c23d806f17aa00e40028c9f101633e400788151702207435840118006261c04f8d2f19e2305c05380011712260458d83eb0d12068416186a116ba185403885070c022fac6bf89890a1a269c5ea8bdf174200e44058d710ba2205440e8d9d00aa10f40258b9d0cfa2e7c6c98b450f2a094c5688ca90cee0042006c003000226044c381a10586002c6bf897f0a762814417859517aa22d4113801919e2000c60b80a700022e244c08b1b07d61a244c381a105861a845ae861500e2141c4c4850d08f600e4405850b0d5232cc4d38d711b3a01bc64f800519f22e0400780808017000c4c3800b0782262a005c003130e0e84005835d03d200341d18013012e0dea009c01501e6009c088831e801f18045f587a30cbe08e4129400d8006261c00683c11315003600189870002260400581a1014214ea005c003130e002c1e0898a801725fc00189870016027c4178227013600044c081a1058635c400a83a302ea132c080891d001a24cc2c9847f1462004c44a8891006d00364bf8003000226044c381a105860f5427e80150ba233c465986a9182e029c5c48b1b07d618543f985070d121a845ae860117d634bc1d0898904a214344d3862300da2f5401c880b102a2e745cf8b4504a632a433b8cf917022b44032800d03ce26244c081a1009a2a140e9821d042e01245448117008612cc29c81fd115a0222006cc9f13c61e8c5638d7500d2364c0298d910f4e1e940158b068017000c4c3800b0782262a005c003130e00044c08199036a134c0d0897f0a76165445a882f044e00541d181751239001e2ef81928003264c3688003130e262c1e0800d0322)) (q (ReplayFast.packedGroup 4 0x164c404800d014216b40c888c909a6250445a8b74801b00140018001130200243b9898703420b0c2c9880912fe20bc04a8227140a003a004c0030002262c00289871302068400484b1014216b410581910a762ab446488090bbe17843518b4d15ce14e43b18121023d00260018c17014e00045c4898116360fac4c381a10586185434486a116ba002c64f85011b3a262c0028cb30d522ccc5c28809001a000c000800b12fe20bc113800510121aa460b80a71712260458d83eb130e068416186150d121a845ae8c9f0a0232cc5998b851b3a165423d8d7112421a8c2e88011002a05d4436800910ee21f451840119afe0044002800300021a8c4908595131626044c381a1058625fc04f85d3016613cc061898f1035004669780750ece028c043861e801b026429d8d2f01ea02541588d7f1ae2174403a8ba117aa2f7a005c98b130e002c4c04007800e261a002c6d10009002e0378a41032204941974005801621244c482510006261c0008981034225fc4c583c100f20c0c186830f1afe35c453585df16c628142e881930b2a057405088b50d5220bc00282271a5e0b7c2e9804700a204ac59b88e28017000c4c3800b0782262a005c98904a2000c4c38001130206844bf82c3001a004404b84ad001624cc2c98843002602bc48a81031316) (ReplayFast.packedGroup 2 0x130a25f44c18001131a245437a40018da2002442480050006261c000898112fe262c1e08079061a0c3c00385df077a00fc0638921001620bc01d822711621722005c987016616542184007861a0c3c00340098006261c00483c11315002636880030002002c4c0898703420b0c002897f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800a000008040001000000000000010008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800a000008040001000000000000010008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800a000008040001000000000000010008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 100, 156, 174, 183, 205, 207, 219, 229, 231, 234] 0x4a00800a000008040001000000000000010008000000010040040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

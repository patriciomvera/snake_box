import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd219431825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1422741081d)) (.fork (leaf 0x1722d459835) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104177) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43683d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a62cc49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2bb)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5b036)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1171a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52835) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19626c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba15426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bf)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161f5)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63746d89b)) (.fork (leaf 0x13a2444688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2d459835) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x115195) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18bf102ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10915f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104151) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bd)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c841) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1131c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b9)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1962ac45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43b859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462855)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c23827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x63e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1101a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1101b9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(finish h)⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe65898b7285eb27244e88b7e85d725ac17542f3858e251c175c96f03d50b6637989fd0d990b5e3b28c190ebd0b4e08d811d03d10b465ea87be859f2c4c5b642cd920e242c0f342cb96ca08f45de8238858f2dac4a18195128d0b1612f82bb86c20d740f242b9867a0d0c0f442b7a05e40fa118c2311cd50ad61188e68856708c473342b184623992157c2311cc508161028d80855b08146bf42a5840a35f2151c2051af50a861028d78841b08346b9428d841a35c2145c20d1add0a261068d6c850f08346b5421f843e3552142c21f1aa50a0e10f8d508503087c6a7427f843e353213ec00b1a8909ee1148cee84f308a46764277845233aa13ac22919d109ce0768ccc8447088c65e4271844632ea112c225195d08b61128cac8417327c116820b192109be1168c8c84db2d7444a426b96ba1b82134cb610c11099e5af82f4808b2d6c022426595d617b43df426396de2c4c4558a4084c324245b6425f87820eba12ec76518061d8a129c6ed0ec5092e0888b62847f22bc5b642319cbe0004730402996c604340148112836706cc39c402d96d20c64016832084571cdc5fe8734844f3314663808d8bde02345b542218c0a2db210fcd4903e2352a106cd671ad2058e37c86fb16ca058c5b742099aae2edc6ac42079b061c646c242059aea07d46bb42018c6a2d9a07bcd351a662ec468440f19a3a03dc68f400b801634bc68e8d1f01fe002c10782291a5e03c466f8cef1a02002c11480ed1a5e03c46988d151a2e342467e8ced0462337207fccf3175e33d2078cd1f1a3a33545d08cd6801708fc078822919e2083c671822719a6088c66180ff040a081c104820d0402002c81e903b18a5002e0058c6084030804637420d843e31e2104c20d190d081e1048c96840b081465340ff844232d2078c229041e03b411182251a0a341c6798cf519de337c6708cd519ae333c65e8caf01fe082c1038c8f1922322c63f80f118f903fe64f8c99193603fc115423f8452083c0768d191a3634241178d0119de3384118cccd198a2e6c663422f9a1233cc5d48cf4845b08b463d81ed18f908b61038c7e84571a145b1422999ca07cc673420f81da089c66840ed845208ac107820b040e32846518c9b191e32446458c7f01da31f2115c225196108a61118cbe844f089c11282211965089e1118cc0844b32a40018caa844732dc0f78cb8844308141078ca4840b08241028c94841308341048c84841b087c1068c76843f087c110903b20723142110c00b18bd087e1008c6c841f08141058c92840b08241028c82841308341048c74841b08341079039206e313a107c00b18b908361008c6a841708141038c80840b08241028c72841308241059037206a3132105c00b18b508261008c68840f08146388207041240cc8188c488413002c62b420784023192102c205040e40d48198c4a840f002c62c420598ce08065af8c6280172d6c62a400980122fec00541ff80122fe400541fd80122fdc00541f980122fd400541f780122fa4005400780122f6c0054005800a2e3c00341f5800a2e3400341f3800a2e2c0034003800a2e24003400180022e1c00141f180022e1400141ef80022e0c00141ed80022e0400141eb96c22d745bd41e996be2d6c5bc41e796ba2d845bb41e596b62d7c5ba41e380162d6400441e180162d5c00441dd80162d4c00441d780162d4400441d3969a002a0e8cb43001506fe5a0800a835b2cfc00541ab964a002a0d3ca9b0015069654c800a834727b400541a193ce002a0cfc8c3000d06764608006833722fc0034199917a001a0cac8bb000d064e45c8006832322dc003418d916a001a0c4c8b3000d061e43b800a83071c3c003417d8e1a001a0bcc70b000d05de384800682eb1c1c00341738e0a001a0b8c703000d05be380800682db1874003416b8c36001a0b4c617000d059e30a800682cb184c00341558c22001a09fc60f000d04f62e780028277171400341398b86001a09bc5c1000d048e2df8006821716f400341098b76001a083c5b9000d04162db8006820716d400341018b66001a07ec58d000503ee2c4800281f3161c00140f18b0a000a076c583000503ae00385810009039e003857f0009038e003857d00090386003857b0009037e00385790009037600385770009036e00185750001036600185730001035e001857100010356001856f0001034e001856d00010346001856b0001033e2a68008819b0c2400240cb860e0012063c3050009030e181800481830c0400240bd85fe001205cc2fd000902ce17d800481570be400240a985a60002053c2d100010296167800081470b3400040a1858e002204fc179000902760bb8004813705cc002409982e20012048c16f0009020609e800080fb04dc00040778156001203ac0a7000901ce052800480e3028c002406f81420012036c09f000901ae04e800480d3026c002406781320012032c0770001018e03a800080c301c4000405f80de000202ec06b0009013603480048087019c002402d80ca0012015c061000900a602f8004804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x44c5b142538ed2094a2b8c2d70a1e1db40f5456f9306261c5bf44af895e2dc22a3c547193909de13b8d26871f0e3c801456d871e40022b5c2771a51089e1138cc88a6b14d466c405d96d200f402e831a89fb09141218b6903d20b8c27e83208ad3085c5dc821a8acf3b3c1a28ed08ac7381c3f78e088ac33c8c4b88f248abf2da418c80bd0635157600281e88ab339141028e428aa7385470b8e071c1237ec5eb8df28aa31f645b2454f875a2e9c1db431d863a2da22a6c85f1051152e31f882889bb2a3426e8b6e8a932da413ec32117220c7213cc2e716d509ce5758aef16d60b9c225422f85ce14bc225422992da25a45bf421f85c6121c227420f95a608364848b6a84132d94120823a840b218c5b340f58dee1d6a078c39b12e22daa076c1ed0b21002e1048549040a08341118d65043e09e4139800b01da083c1148d451a66351c679822f01e233d469a8649198d03c66668ce101e233d46798d351a66335466b80f50cfe2d8a078ccef19ba33b46818d1501e234aa139c27319fa09f407b8d1084f309f407b82791a2a34b40058d468a93081c6c742099b42367c2a482091b2115261118d61051a0ab4142c2071b19088e142854904ee34b411182791a2d15266a182771a4e347468f8d411a6a2ecc69942778446344c688822f044b082c67c4223841609cc67f420b84ee15242a58223044a151c105454b844e332a2a4c53519b5151e64c85b11935150672880071ca50f9e74580051d190f5e1eb8b631eba0f9c7af43d79eba0f5c7af453f9fa611dc7ea438f871e2dca29ed01f03fe408213dd027001240a213cc2731a0609ec29a820f19bd09ce13c853d044e09ca29ec53519b914ee5b68e7d115a39fa119c23316c914de1fd831484b7381c12d8e088a6b335404b8cd68a6334cc69a86bb0d6a07aa294cec91dba3b7c7678ed11d862f8c75d45278b2e19ca291c1eb0a4307cc0f4451f96e6244427c451d8b321ce228dc6ed0ec1145647a85148a33179c3df451794ca292a24acfb3092a3ed228ac8fb03d5144e48b85e30bb50d561aa8b6882771d7c287813b03d514465b5851118762522288c94116d5143e3ad816f0ebd14361ab834d03d1142e43386f10eb514265b98acd18762b5211ec23d16c9141e03b8073042914165b884d90961140e1e48b688a032d8c34a84b509ff1a840f544fd96d20904121824703d20d242738b7c89f707640ed81e489ef2da4190802d08a6112c06584f689f32b9c4f88ad689ef026c0f444f5896e13045be44f391562592277cb71098a061425444ed973a0862275c243029a086a274c2d303d200ec07944e796d212dc1a5832089cb076c03c44cb816a2d8a264c4bd080a112a263c487091207a225fcb6b128e30bc4a444b596c61a5409f8690894f0ae418d44a592862daa251cb6d12ca0cdc4ad44a1848608ea249c24503d1124635b86b916fd123e52a8a51149e294c0f586b10d662dfa246cfb314ae3ed2240c985131207aa23cc2151732086223bc4bf16e111ce2548b7088d7102425442519c0e094470444678bc619ca196c929065911965b3871b0f4a20aa21fcb67108610fa1c7cffd1ffe0e3c5768b6a88c32d9c42e879d105d11664c0897b03d510fe5b387150c4a217c1be44398a5e0e22219ca5914be2dfa218cb1302ca2592217c369159900c60188b68885b257c5b644259b76374220dce070492382220cc965180e257a08ac11516c5105e5b38715106510564a58b6a881f2a3c201440d92ca30244b1440b89362df2201cb71094e2fb425543fd894e2dc21fccfe703f23fa21fbcb31169d0cde0b2833687eb3ecc7da8a6514ce07aa1d2cb6d11562c4c1d24117822e2d8a110c22116c904465b18b9f02210fce5688c2d15ad099e1d88be5075908865b786f704cd025e04b822116c50fc67798f0887df3dac0fb8f6c87d340241f443ed8fc62d921f5cb670c662cd441741fd83fa404a1f4c1fd20210f8e5288a4f16fd0f5e4f08b6c87a31c4c379830e879f291c5b743bb962a1bbc52043b396622c344328b4e82eb1ccc0ba873087572dbc5218c47148d0e36589838c87030e045b243a98c42176a1d2c36912b50dfe58f837e87431c54429839d8ed61d8a1ccc76b0ede2dfa1cacfb309163ed21c7cffd0a623ffa1c6c8ab12b507f680681fd201d0e2e37b8a4086f70dec5b1437796c616bc1bb43858f4e1e940f3438385fa2b321c0cb1506ff1bdc3ec436992460da21bec82d185a20ca188cb6516da246c1888b1706261f7c0b881ea86f71a44605869286ef2d8c42f86250d210dd60b681ea86db1e8c3d081e686d7210c312867286d324840f343678eb630743ae426796ca2dbc58a8a8b0fb21e8c3d082fd03ce229c520423f84ce08fc5b7416b82d607aa1b2c731183a1cba1afcb07161e2dfa1a0c8a511cd0cfe2278be108a10ce65b68963187e257219bc19f03d50936703824d1c110bce1798b6a866b2dbc17e82628667217c416432d924e079a195c79d16e50ca60fe8552812f025c5b2860716d90c9e204826316e50c5e1fd84ac862b112c229809b090e07a2189c95b031a2582188cb65162e1f62187c1f10f2a1b4c366430d82c211d2184caeb159d0c1e5b2815904790c16379875a86072db4454895a86032db4589890912b50bfe4758c3311dd0bf64fd89fd03cd0bee5b6836312b6) (ReplayFast.packedGroup 6 0x3d522acc5590c5a3cfa2acc5590c523caa2acc3e70c463c521f3c3e70c423bfa1f3c2af0c3e3bb2157c2890c3a3b5a144c2710ab23b02138c3e704e20a241578e7487cf0f9c75642718c2609c430d8e3a8c27184430c8e248c23155c30b8e0e8aaf148c30a8df88a47148c3098de28a470a843088dd285430a1c1508dbc850f081c1438da8840f09fc1038d96805f07b402b802e86af0d5c47c8903069a148a2aacb670e42217c31d88288a7f21cc372453d952a225a1fccb3714f90d6e2ab835a853f155414f420b84161952116c20b1a4608b429f8d3a84ff082c13f853d1a490e3e1fc838e8ca30fe4328464d8c9a194234dcfb11f851a667d78fc28d2f3ec47e046959f5e3f02349cf871f351a467c38f988d1b3d2415a468b9e3e3cda344cf211e691a1e78f8f348d0b3bcc78546839dea3c2233fcecb1dc119f67668ee08cf33b347714669854a3ada118ce2f0461198e71882308cc3381470c465f9c06386232ece051c35196e6ec8dec8017002c6e446598016371a32acd2304fd082e32a820b19f5195667b8d0e84f7405c13d42ada02a09ea146d01720350a1680a901a816f02dc6d8426f816e36ba005c0b7001636ca111c26f1b3102de32a8285055a0a3405b82231ac519561378d9c8ca709bc6cd427ba03209ea0fed00b03f90e3e7fd838e8ca33fe41c7456d9fee15b2327cff50ad90fe67e883f88c9b3f3c1fc45479f9a151a325cfcb0a8d14d67e485348c933f1c29a46439f160fbe3208f7c856b3d6c15a42b39eb20aca1ebcf5707de0f5c7b243ef87de3dca320c6350c823d441eb8f608c830fbc7b746359e7618b679386299e22188e77d86219dd2187e769861d9d7a15661f38ea8854b39ec15242a39cf20a8a145ce77051514ee739828887cf0abc2ac83e71ce214ec74043e787ce3a3a2acce991d3508c67208230850338fc14042759c7a09d22a0ce3904e10abe30d82af0a8238dc2ac8e468a83150472a461b9c42186670586179bea18566ef86139b9e18466dc82a19b4a0a1e1038d9284ff34e411642078a7e081c15082871ab634dc13f4207840e361a29fcd210a7b33dc68542279916089a15bcc89044d09ee15b827b0a7a409213dc27b20590ade15b853f0a7a408a29fc27b20550fe61fc8fe50a7e3f6a1fcc3f91fdd151e2a38fe30a7e3f622a3c3f91fd914d629a8fe10a7e3f5a29ac3f91fd50ad615a83d71ed10ad61f78f7685670acc1eb8f6685670fbc7ba42b185620f5c7b142b187de3dc2152c2a5056214ec74442b187ce3a5a152ce991d450a8e15182a50a763a1a152c3e71d290a8e74c8ea085170a2c151853b1d090a8e1f38e9285173a6474f428985120a2c29d8e8285170f9c74842899d323a72118c2310512156472742898a823972140c2b50502156472642818a82396a13ac2b304ea156472542758a823962138c2b104e2156472442718a82395a137c26f054a02dc6af828a84df081c6c5422d845a0a8c14482811ab908b61038d88844f09d429a822704e208b413785468c1f3f7426e8fde8c1b27745b6420f8a6614bc10744e583de0254272414183e2063c0ae81408a2f2dbc45085168a97000446388a71111146e3b4851a8a3b2d9c42f854a84f32ba45778aeb04f2114a057c76d0a3901e60f780af012a01e2289cb67166a152a139cae904e513e60f7851289db090c0a684ed09d512860f784e4892313e45b9448f96ca056425043f7949e2944248848e801300241fb44678c56119a1d4c1ef07510c365898b6f162e2c641868b64864f0fec19343b380120eca16cc1f105b1159626f800907be15922adc675180a19ea0ffc3c703fe13042ad460990de002454889e3169d0446088811486270c4c5b643d193fa0f421bec37d16cd02b60f980ac88eb11d45b746078fc22d92302c7df16c917de3ed8b648be7001c43c438987122daa2f8c001111117be5218b6e8bd7292c5b745e1948a2dba2efca4116dd176e5248b6e8bb307fc2ad45d7905e2d9a2eac82b16cd174e4a48b6a8ba325745b645cf92ca2db22e6c94516d509a604b826885ab000416a45cb928e2daa2e3c0030b8d17260fb89ee8b8b07c40a04387870e2daa1c8c39116d5170e0fa87108b8307bc03c431986322da2278c1ed005d11fe23f8b6e88fb11f45b7447b88f62dba0bdc1f502f507e60fc84f0895312a45b844ad895a2dc2255c4ab16e116fe0f886cc846f08dc5b2423984722d9211ac23516c90b2600382c8847708ec5b2432186422da218fc31f16d10c6e18d8b688b7b12c45b845bb83fe2d122dcc96116d916de4ad8b6c8b6b2b445b945b395aa2dca2d5c009169d16765668b728b2720c45b3459195ae2dca2c7cad316e516365678b72821f043c5b1410d821a2d8a2c5c69716c516260f785da8b0f1a6c5b145858d222d8a2c1c69916c515ae4198b6685071a545b14277905a2d9a112c82916cd03fe0048564808301045b440b7850602dc69e80f71a6634d469f86a71a3e348c686822519e6080467a40b78ad609dc68f8d1d01fe09dc68e856b016e08946878cf704ea14d41138271045a151c1378c891726322a07fcd091a1a03fc11240b799e602dc67a45819e461164792457f96ce20ac610882e8afb2d9c42184648af72dcc58a879d0a1115e606480c503c915de5b688ab060115d66da87711b6d15ce20381e48227))) (q (ReplayFast.packedGroup 6 0xadc3c74559905620b411387c30c1e1562346c82b0d190ac6416882b0561192615b864887df183c416882b044e1f0c1f78fa887af20ac1eb46538c1e194a29dc7c30a7509c630787c3044e09c4762428b8f860a2a308c60f044e184471442a38f860a8a334c7c30cd109be307826e8447183c1114207844e183c10340b78c1e02da1f3c2270f86183c1f38f128513183c3e18227051118d6113860f0f8618d2310c60f044e18822abc60f044e155a157c2270c1e1f0c1578eea8c33089c30786188c27183c11386129113089c30786111c450a86307822705410a1e3078227050d09fe307822704fd03de307822701ed148e30782270a4637f232dc00b0cb5193615b864c871f0adc1c74651856e19422a3c2b70a8d192e15b864a8d2720b43494691905a1a42159c82b05650ad64158f4b0569221e4168f82910b20b47c248838c5618bc0f340ff8a86135c1f282c101fd22060af85c48a9b15345b3487f8f8e2db243ecb6f02c208ea43dc3fb16dd21e620d8e148a032d8c07085a30a0121c605785990eda21c22ddc9c50b7521de58a87fd95ce1ff243acb63016a044a439c73910e3305439943579d9e0d5c768486f8b5e2a2c473486d96d60224297838690d72dcc3ce8b170b3921a63ce8b6490cb17ec216486396ca2c5437b8606905334d43538d3288c32d9c3ce8b6708c2217460f882890b32db40f5889b0945207e7d9881f1f692156113860f050e15d4212485189522fc4255484d9192273c4da408b8112022c25247e58fca2db2424cb71098a06042564837810a091410d483382a200fc26681b690632d9c13b85930c760e12417c5671d863a947574827856e3eb43f7869b0ca2192c412c1fd0c9e0fa441345f78bee308c2a846598c1a273c133400b8c1e19644178da303962094005482f84de002a0e5c1cb1b2120b65b88f7908123dea307cd5702a6356215bc60f16e1089e113859b056d20ae7a783d51e99209e80e827a904b088c05b482389b212ca40fca7314e207aa31ec89d0be106460c885da8c7318e431e81e6903b015c352c03309e1162e2c581030b091a8e35186a516fd20665b582e90bda129220acc05082917f65b181eb0b4a1402025c031009613c21d4c5fd075120564558a4c90270b7c407c2f105a90f5640783d516d1203e4e38b6a901700dc2784807819a0e7c0f448038272048c338437b96c6180c1bd48018ed21bb43ae41918322177a3b2c7690dd61d923ffc7690dd609723fec9f10b691ebe3b481ea82cb16dc3d785cf02ca07aa3fdcb6d162e1fde30185b68fe73eb434d878f0fdf3ef47df83951f3a3e9a116c88b0be1082e70387f11c1103de10580f7045910f621e847c8fdb069c5bf47e79d5e3b0a0e5cdb5039636da3c5cb6d0f162d923b1c2eb083105f637685db02fa1d8a20cc41916d91f964b785f90b711f8e7c88fa68fc30a1415647bf81ea1bdc3df47df9b6a1df46db47dd939a2dfa1f6cddd1bc905e65b286eb0ec605e41f647db96ca1bac30381790ec5120670387f31c1105b679184811e4905a60b681690b951f660a8845082e318140b885508fa708a42e747cf812602b23e6c8eb186223b23e5cef91e011f266da87771b6d1f1e589854516dd1eae3d58b6c8f8739b41748e6e8f1717ec2dc816d0c091216242878a8f83173c0b285b68f7f04143b147bd8b5e2d8a2dfc5bf03cd07360e681f88f7307ac175889f12cd1ede78d8f308f6b18040f347b381c20374083813a8f630f845b146cd80b21b323d7cb6d113e173c0cd88f08f571eac17585b88f5b227c47847ab96da30242fd874e8f530f141d747999f2a1e5e7d58fbc8f2b0f842a740f181e207a23c7c64d0c9607f4327828507d20ab23c5c48316f91e260b184748ef337946fd46d78dae2dc23aac5e50b1105ae5b68b630c0616e4189816b0b151d2e5b189db0e951d3e5b682eb03d61d3644f85ce8e972d8c30185af0b09060e0c181730c0d1d262c38c0705051d1e5b884bd08e51d0e5b1869f0bf2162a388c8430e211cee48088fd16fd1cbe41e84168e5b02ec05f81e48e571374255472996d2131401f83188e4f08dc5dd82388e4b20f4388c71510691c3e20487068e1b1c8c11245d7844a307c2eb470b951603d2384c7210e3e079a383c72309511c160c281e48e072a143b7875e8e03239c475818902751bfe38e871b03cd100620083ff03c91bf618d8bdf063d1bee53c802c8df320f438c856a8ddf12ec36b46dd93e61b72372ca5314aa07aa371cae90b191b8605f86c48dbb223c2a546d789522f142de4573880a15ca369c85510720df2367c2db05a91b3601980bf02fe13c20e4cb69006e1b220aec15d0b89071e0e381c903d11b2e04483888d932da417384cd06311b1e25d846a8d8b00d40cb84f08d8718dc2c446c193ee27e40f346bf93ee22942f842e985d22da235ecef71e011abe5b38715107a164a356c4bb16e20fec28246ab897612b2158cf7f1ea60ac2354cf291e79195677e8f188c873bf478946419daa3baa31ac2711d7d18b67558ebe8a833aac762453b8a8214ea314ce0d1c45188e7068e288c43148c6fb461f9bc237da30ecde11bf90a861508dd0840f081c6d6461b9b2a36b230cc2071b4d185e6ca8da68c2b15647db86431f4115661f786431f490fbe1f785590c823e021f7c3ef1f1d15662ac82b10c6a) (q (ReplayFast.packedGroup 6 0x265c128878e86132dcc488830894672dcc59a891b0b3928c60a7848908a128b62b08f0e87db3854248856307d928ae5b9879d16622c442c749838a5e084a204c40916e11f6e2d3898282f32d940bc8c090fb5263e464898e94532db444f896b081928762d7885f0a1d286e76789031da1284e20d8e108e971d2c4338b62942323242d688e6940f2dbc2ef8c430bdd280e2d3890311d128067ce845d1f3d09f67d98fb514ce09f2422c7e50e9d20e641c884516fd27d6379833493e7169c3b6875e919f233c09d491f923e2daa4f7c08501e527b63b6859510e5277e04d845288e71c6423945858bfe161248fc91f05e511f6042847c911b2dac4b5888c8dab034c06b87130daa1bc44ef49eb848e09045be49e9812601aa3f4cb650486056c46545c38db21fa43b485c293cf2dcc449859c93cb1ac435b83f4910b38d44278e32816f221405b89e11b5502de05b8dc293c336d46db8bc91b4509f67d9827d1f69277e36085be93bb216c5b340a18426028410a488183b2104c44049d581120a4c109858b979608421dcc6030b150bb61dc83cd077e2df216ac2ed05a927365b484bb05ba0c624e4c18b103918ee31b863b03cd271e2f1858880df2db42db8c390ba1019e037807500ce02b24dfcb6907820b9c01649bb8b960f2e1e58b68906b189441a430396da2484181492592be23867968f2f0ac23c3c32146db8ed21b6c39b48ad915a2db2449c92516d9223644984148d272db417581eb1146173a330c3c716f90dee1e083b684372d8c4ed837a843308645ce821a8cbb198432e8e071c1237fc6f98bd71be1059e33a81670ce51a4625f88e08d1b1a3434942b5856a1a4a145c2b50d2109d613a828a84df09bc6e14885816e3712349c8850d250f5e4428f96854b0f5c7948f4285470a8c3e182a51d71221e1518eb490fb0a8c75943d787ae221a159cf47056506ce2cd81b28a8b2db4591854516c91d5606b875482fb05f45b7481386ba204a355c6ab16e11b2e5b5852f0d9521ee5b3885f11191f1e58b8b6516261f1c43e450181be1402419c29310652076058881c90ef2dc45498a8b10f616f23fec7fd16e51cbe43b8b728d871cbc5b346bf92421afa2f2c7910bca1b0a369c6d316cd1bbe3778b708963137425849658a662bfa487c05512c903060608b68912f23e42868903112d09f624f827c8baf175c5b346fd8dfa2da236ec90f0db91ab63568b7084db0ba4136461b8ca6186a4dbcb630126044a2fbc5f716c926ce589859093632bac2c749ad962e163a4d5c411082607924d4c7930b19269e5738b72934b22ac5b7499f8c66216c3ce8710881b10345b6499d96e6242458987fc933712ec2544999966a26d2407c411101d265e7a282b2932b15142c849938b5e1d6a267c4cf0bb1263e2d68700931b2db44848b170b71261e2cd8318930b24245b949838eda1d824bec3e1077125e6346869092eb3a9c7574965816205fc3524963891a2dba4abc95716da15845b5406b96c6044c5cb811680cf019c035821692c33cb44afc8871e820f5a393c01f002e2d9423a80930e4d25765358fb480eb01cc03b821680df01bc03a82168f5f1db43d7495b89b62dba23ec01f003a005c23a847c92af3c8c1cf8f24825334d4699812910522d8a4a9c277185217524a7c39507ea2dba1aacecf06aa3b421a8ced11d9e0d445b446a99d9e2f8c76842b18d520ac24a6cb670e2a216c2c945079f123e42063c0c70a0e07a2475c9d70b5e23aa3d6c9cf0f59252e5b189d70b0925264eb8947937a26d248ecb67044a30342c94755859a1d52038c21300e208623e7cb651be2158c3cccdfb1c21124e3258251910a1e62126c251049a2df223ec2d30f9d11d61218492817311d405c847c8ebb1bb4545875d18421d820b5cb650b1605c40b5437f86fe2d9248cc919123a079a4a2c0350631154e29782e50a6d124670b85531be237ea240cb1309210cce2d687170b2e03b2105c20b090207aa14cc29906662d9a205cfb31f6a1254205460596d20c745ee831a86eb05c430283750859250e5b484bb094d13f627e84bb16d109f6245849d16de07a4532827c9283157c02e81e8926b3d147d582b3125f22147ca491f8bd207aa355c4e30d55244e5b784db08f9191e323864503cd043e0868ba3021d241e04b85b691df2d9c32388ee91ff273c2db48f78ee20b5a477c0d501a223bc5b348f590ba154227ec4fd16d117865b785eb18321782028c051022113f637e803b09f923be41e86ff0ba9129e2538b6891cb050c121847891c3174c174814b089509f600181ea81830304063827c91bf2da417384f691a322a42f848cb96ca08ec5cf8236918b18342e748c38526084a460cb6907a61ca245fc3d3115d22f638c84ac91772d9c3c9883d0afd22e614c8212916f2d9c10282bd10d2175a45aca8b04c513ce4e784f28d5f2d9c42d86ae80d3092c034810c91673aec76d8ea70c5922c65b9887f16da246c2c741d5962a16720e7cdb51b6e073c0ea81e889ff1a7c27f48af96d20b9c25d83188133084c04c8216913b2da41708320824316bc141411f823e04845be472590be1c9244dc4bb045d0e0e5b98b150705226615d87a8866718fc199489783ea07aa44ac2010ad522465b58aeb103110565b584150b99223e5b38633166a15fa3f9c2b70fe52236312856a8f1f) (ReplayFast.packedGroup 6 0x22ce4598e108c930f041da456d9a3e03da097cd35025e34ca1f4c38f0c9207f42b6828d07d209ea30aca3f0c291e5e69981310f2d271e4e381e69167158c6f94521916614ea24ecfb31f6a0fd424f849d0a412c2615e810c94370f5c7d5434d9d9e23f476841cf91f20d3429d81cf11672bb431447e19d9e3b4450d87e08d47229c437467394b61a8a084c1090ce51aa655f86a911652c163e7841b1c210a9e0fa81e884132d941538208960738ac1404aff9f3e2804231844e95fb36fc55d489d867a227257cced9157d2bde1a489ea95eb2f2c11a4af395a63ed2246c9971e5a123210bc215176a085a578c4251bcd12364af848c95df2b541284aed884a187a541c56d07d11906541864095cb18b4520864095b33ac47614aa98c3e29f23bbced9157e3c02105c257000a082a0e7cdb51b6e073c0f987768f9f379c6f887cf1bf62aa256bcf1712c12b5671382748b8310946f38dfa80f701ec2e048258c9620923cbc13316f9184e309853a8a6b1e5c29a4ad3893a127c0f44ad190b61ffa3d6c2b11f251b1647c87ac8163015405886c48bcb079c2ff85e4959f159c75240cf819e2df2566c3cd0bb12b2e316864095932da41e48318821f043c5b14ac78762099c4dd45ab90c216aa561cb670f3a2532560c09303d11cee767873b1da12ac62cc86a10ab51986123824116d219842e94a658d2a0fc4532484596da276c42245a384a607ac2d18570955f27644e58398955b228447c88e88db31da436c873890cb2db44b7886494bf1e6c52f4a958eda16643994a658d0e25e2531ce1d14f91df66d1877c8213042433b43dd87ba0ef41d84a5f8c02271a3bec6190ef924363128633155d22161ea89bd07611df62ba84248ca33aec75885291d862ae44598f050ca10ea62f183a88eef1ddc3be81ea828f051c44045fd90fe16422c3cb6310be17f212bce0704ae3822280c4ff0a02168c60385868ca33c6c55f8f311e02194209bc103026e1d7a43cc15b02f521560a8878e905b2ab433b403180622ac231ac6350c8120ae52e8a6316fd209e35d81ea8fe716b43ad47ed94ca07aa3f0c8f903d5068e0d187ec8f87180c58f806e8ca33c5c4cb8f2d125e257c7d58f911f7a3e9c3288fb903fa151c3f0864f8c9e0fa23c7c53315ce112a128c90d152a0942246ca950919185654a87f28c1f2a54413455990f2297c42a4535952a1e3a15bc87914be24344428558844f243443c8a5f110a0adc307882d10561f0c11386150a690fbe486887914be22141f74641921a1902138c87914be2214138461194be21e43084685921a1a121f8c90d07e1081e52f820687cf243452f8879110a0f9a31aca5f10f218d2310ca5f10f218822abca5f10f2155a30cca5f0c31184e52f88790c25222652f887911110a8652f887905410a1e52f828681ef297c07b442590f21092291c87914be148a32dc8790cb5002e43c800b1bb237ba0feca9503f90fa654a83e8957f24347774abd90f2375a55dc8791ba92ae64868ef0900714cc2c645d3864200b406584748327200c17581eb0326174a55bc5b10f992ad645585ea956301242784aaf96c60f841d643b7875e2eb41db4a4b96de1bb452a8a4a955b0f5418c402f806e032401749b7820623b22e2c037146d04961548125136d055e0ab85c48e8715e41d645fd96c618944ed87430bf90abe5b483c90e510a2643c890d14be0a243208a97055d209654a865110492aae20d8df09553384c6ee861e954b2b9c0448b6a84ab09545be46238c4609d24d4cb7315d226a254fc14b13052a765b189d702410336066809f03d11c0625a870095372dcc48889b0953305444c14a978d523aea54acb6d152a2dbc8028b21200d2a568028545200d24367728a951dca2db44868ee6952b2dac1b18ee68f6338042484259840218943d8826684af096412b81e890f3372c0ef8dcc8f3f2d946f98dff10f1077e5b3879f03be2d92239c40908e5113e2298bb9089d2a4e23a85688087010c0f4483190be20c2253c57916c500f601e84a689273cc42494a8f925e3eaa546c8c71192079a4a2c3d312890c8e1e983228e0b062c3824a838c5a29f6314853a92872da40f4803b128529e61738320864700ec19143338c622324199419d831206742f04a7785ce1122127ce07049e3822539cddd083637943cc483782a220da0cfc18d033e178241bc293106d29c66168b6694db0f8405a83b08ba32db42168c3d0ba129463198a509233079c48c85f094d7052c0a04a6988ea08f213fc27f14bf33cc67a82009427379c6fd8a1294b321f47634493932e124a3ecc4bd0fb1295e4308a890b5520a60a7821484ff09fc07b88291a3d29464218276949f13142554a4b879e30d42ed4a4987b60efc1d84661877a1982172c1e905ca0c52523cb670f2615fa522cecf0a1a3b42521c2751c22389a520cecf112e3b4251fc95f1f2128ee01b81e492930cbc18e41498292112a1c8c5b100ae23b2039c38900e60e4213ac88504e914ee442853a850322141404663910a198a118c88504610a2644282888c6b221431a42af910a0aba313c627129112ce2b984bb096512367ce8b6f07ae3eac3f9869b1f221e3c7c4848d1f7928de064805509e11c064eb8700946b2dcc57589090b691a0e271840284a33abc76485290cf23bc43418f050d0e3c6c4bc8f310d2a)))) (q (q (ReplayFast.packedGroup 6 0x124425080970aed12465b68b1316ca1244301830282d705ac25080970aed17c62f88b73166a138c59f879516c6210c42f837c8be32dcc59a87950c4a2d8a2b2c7c316d913964e1839889672db458f88648923206c37a863a890303dc13f8d1d0f2a3422184cb730f262cd4184406788ea019c0f4442996261422213c1d914d5108e04280ac87bf079427d8a6a853b210c14e40ab908620d202cc71500b102865b9879d135901665b98b6d121202ac5b480a1084610241fd8b6f1626142421380a116e62db44848423081201641fd8b6f162616441ef442796c60af402d8b6d07f62dbc589840708120b7417483e10af2043404b80950ae607b41c288d111b60c0a1efc62516e62db4589884312120f7c5a4442396d202ac2118b73087d108e5b182bd00b60b741f084e50d55010e5b182bd00b6138c1f0857909ca092c034804303890f7e4ed88ab0aee1064340892b126219da1edcb6d1f663ed44a78a5d0fba1f9214ec8830ba909de5b98ae71086138c2c8858f109227e44fb8883070a09dc2cb874510e5028602c8d0904fe2da40558b7316da138c59a8c2d149e3ce47e28d9116860b9c16e86ef08061ab477b8409083e10a45b78f9d1f663e245898a3501420736684827f0ca602dc6f58ddd1bca3804248800b0cba387458182a316da15847868ff116e62d24753885d10fa37cc57740a196c6016c15e83e109c901665b480ab16e62db448484811626016417b82e30142102421184270a12077c23c83c904860f6a050c6ef16d101665b98b1309c62cd453883c900b20b8c5ef86ef096610242038423083e109c05d8a35053a0ec41d783df00ca017c0508b3b08f2084c122824708ea0a5c15c81cd16f912065b783fb16d22f7c27185bc87b709144a1430b8be20e1217bcb730f2626c215fc58b11710a7e5b9890909010a761ed8a490a9e028c396423f8a860afc2b2406b840a01aa055cb7316ca1e740558b35108618cc2ea40ab96da2dcc5b28b170f3a02ac51a84090dde2da2055cb4b09c62d8c1f0805b01562da416e86ef07f6101c21184270af21d0c1d88403149e0f2418583c7167a0cec02f8065047e084c05082f7053e0a725a5cb6510ba2dcc5a4c8430c4a0df2029c1e90572014c19d4b478e32100a2f2c7190aa50b3616685e4967b065c59e4b459f8a192a4aec95d1f65019e0428066949f060452747999bca1e6456a4b438c3615d457e4b4185fa234205ec14f08f2027c22840ab815602f419d49e996c6046c4f44b3b84862cea59fc71907f92c2e5858fb289cb2d8c0cb818f03ca15e4272474387c21d0a259c2dd09662cf60c781e49677053c23c416b96ca180c42e816a80b301643704b3992122db259bc58f188e1632597c6330ba91fae70882808a331fac28c43cf8bd6306c1e746f596ca2c7c37a407180e207a2431c27f10c507fe14a81fe95372dcc59a8a9a89bb13745b84acd9dba1a122b1ca7d0ac62512431c61b15f906462a881910c0d0e065b28b6f162a1bdc1c088630f7e06460aa819092970f241db486781ba05b2420c2bb10cd1dee175877b04511ef63ce85b48bb72dcc3c68a348323176c0c8818303d51d2e20284a88b731ef44a54593965621042c9428d8a562b3213dc28d04f516162dc8c310859142e5b185af13b616143a5850b0c751e5e3cb8d34965b16bc25a458590be1c7c384863b0b092ca638284a88a03037c2804b279e5a0aca380cb6310be275c380497d816a25f23adc85f0eb52c964438ec68b7f1c242df4b238af225f20a3c185028d03d638480f503cd2c762d389030f9903d62d6885b01e926664e78998956b2dbc5898ab4850b0a141564b1b96ce1e4c41f888e96331bb42f74b0596ce1e1c42d856a839f3a9c5b48af9147e3b3c76881cf0c591dd609b81ea8ee71dcc3ba8b7e95ff30c44324af7907e21ea55ec0f70c2d2aee76e881295733c34321486787820eda09dc13b11d1086e5b185af10ce086a492c655124918766ee8de50c3a2c1252fcf1d1e610fa67dc83e8928b37742ab8a7d155617121a7c9eb069e2bda412c0e301ba247a12dc62b14bd09567038e0904b6095234dc3d71f560e547de869b10491b5678682508cc7036c3d086d48547198c151423184620a8a334c6630cd124361188668851b07f4146428583fa0a12342cab90d0922ce55c8f0690272ae4782426f84de2af205bc0b715790a0671682808f9f370455d419383262daa3aac2011219096631982588d0725145b445538d062dc2068c0d10ea9006e00f801b0aa50a76427829c8c432bfc7ce41b382a606ca1ffc3ff102509ae0a9826a819b22cc3e7407780ee033229dc6210a75124e78d84929473125c24c82d291eb257c32a8f2c891b3c0478e8f310caa12323b1ca390ec51e6e5b2879b0c02216c1bf405196c6047402846f58dea23d203cc07f00f12bbe5398aee905720ac7da48f596ca180c47a4b119e623c3478d4889909e1752272c0950219023e04184e480f7023c03d45c5911214ea0bfc17f0b890f8e423883b07c52bce5798fb2961729747da45ab963616aa509ce110c4504960928b62916722cc50941238246156a57bcaf708e918467868f168a032d8c070850084eb184413a4abf80be084a29ac6950a6918a6212861c8c43188420d86288eb716a43ad45f796ca2c7c30188670dee17da51fcedb157d) (q (ReplayFast.packedGroup 6 0x96a078c0f11e4520ae5b483c10391206e4d98b72885f035406d8b73162610ba139c53315d609cc5b58beb14ed17760a8881a86031774180481b899a08ba3fbcb7107fa2f042de402d897600b23eecb71080a1bba159c2b31e5a3cbc2b08ef90c8518de42186368eab26bc3aa8b7316ce1e9c3d28a8c8f8727c44d942ef85de2dca3decb6d163e1fda0fac1f50b011e563d7825c8ecf21fc4588c450b391d565b3871501d1065e0cb8b728e8b2cdc5b942cf859e173a373c4dd11d11b464188b668b7f1b9c36885be8e4f14bc16f845e885b0f84216447f96de11fc5de847a8b07039c2c146f582a214bc2c58a988d03091434040f19e4a255c07846d3913e23a447c83208b072d8c27f81eb0bf2160a34dc843130e1cc2347cb6b05ce1b2a242c88306f901a65b183e100b601a219fc3fb090a0cfa10ac08704291a0604382108c0b131430245f58bea2dca275c1df0f3a1e4c2758b648cc3210c38a88708c6f1c5436d461d94d22d92307cb73166a246c2fac0a1188a21aa2f8c6c116e517963c985db95d216d2212cae7084917565b689cf162622ac48d87c08a0f2dcc58a87bc84132da425d8a7883373fc410483d7053e141c307418d831a066c47445c5810e085a2c4c4770951153e10282bd16ce21a448e454b8aea2bf2291c719095113d64bb897f16fd13ce42586d88993158477c44b996de2a2c50342d98f4a0b62066c0cd15a912864e7838c822f241c08b4341939e0d02248cf2f12bd0d4e26d89a4869f13cc5b6434b848609141a7834b06a607a201ecb69098a005c00c803c891f0bf40f3832d0a95122625e814880e701cc27b448396ce1c2428e448190a62184114414d89b62122033c29308ea019c0a6847888bf054426443ed9bca1e7c70083ec889b213c0ef85d487270b9c1c9442d96c607942bc805700d110a6263815d83d211d443c40cd84fe194c6d58afd1bce148c066815c8823104c208872c884b2dcc59a89110b190f7e1e2897c87b737cc2e243cd90563eca1dec9db0bf2259a1d6cb63012a2c221b5c4090b690d1e03f8276867728dc0f2431f87f6131c3ec430d8c6e175a185c57307bd0c062fa8588821b025c347810c83ab2dcc3ce81d485e32da41e088ae85df1e742ce42ab96e62c4c5194275917e2da212ac57716e508fe4848b6c847737745b28df308362aa2104cf9f0d362dba0aec27f0ca636ac57e8617084a18746ee855704ea2aac311406184020df202cc14f09121132029cb7315ce0822021c71505562d8c1f0806116e6095445b805b00b22db4484884316d2010c0298b6f162622ac4a98b650476102420284070a1216442bc810d012e02540ae842d0ae6236c49681ed061508ee5b484e3097616f2029cb6909760f8427183fb089e254c2ea8483090e12245b281df047e0584330823b0596024c02942c39676019a155cb73087d08ee241866108be08ea14bc85f0e210a3625c8297051909565b980610402095420483fb16de15ec5b2862516c6016c1f082bd16da04344848b131156025c04a859d0b2216dc21685730f4a1e9c49681ed03ce236c4684091829e0244224415d82ba2db213bc1511185095627185bd09762da2104c6c10b1907e65b982fd085107360a58478838b052c0f241b993be112a048c09d012207120aec8ab060103a64218b2e81732dcc2c6859103be1f1a021cb6d16c60f8402d8b7315ce0184271829f121202845b78b6502c20af405c8409082610442c685fd03be1c9c247804305720bbc19d40b996e62b9c4848061053e210c02c80b913ee27e444187150afe2acc13b40b996c602845b282bd16de08fc0b0805b10862dcc271858d0b2217f40ef87c7061a02e439382090466123c12382f101d2025402182b903722cf40ae81c502a61c543b887388373166c18e831f077a13d2055c85d0f3a02aa0cbc3850b1905ae1f88686821f273c54689b481d306040e381c481cb20f436f873680c71ebc3b3406182d6043c054840901d20394684827f16e6224c7e28b351e7230b45988b2b09c62db44ce8b131f122d1c2da8a350aa60fec203819703022cf47ce82bb1b22018c0308ef7168606e45b98b6d1626210c31286d3156207320dccb6300b60f840e0810c821f1bbc5b440e996de1ab45b440e596e605ac4498fc5166a3ce461684e304aa102405480e516e610fa072cb6300b60f8405a8a6d04ce29241e483cd1dee3a941fd8b6f1f3a154c5f68181167a2db47868e1d1b220184032805f1626043c08a8a350b6a0af415582c30372046c08e80e50a66102c04c821301d207a4210834703f10afe42782be84ab2dcc59a836b16c629b41e48b6881d3088c05b800b1a3e03dc5a18deb0cba24345b185611fe22dcc5b28df1162e176c6ff85b51bba0fb45738de516063e246fd887d04a22b547088255058603a4125436b96e6138c59f86251086217c1be416b96e630b45988b2b166a05ac24883db075a10242408fc500b217942a983fb17da06047ce8d9116862da45b68b730eaa1b4c4218ab11e7224244ce8b131f1228d42da836b1dee07321d6cb6307c20eb406480c50ae50f6e24883fb16dd07365b98add169221745b283db03990dae49f89390782261c1b544918dde2da20b5cb73166a30b459c87950a9e2db45b1860d0be2154c20283fb080e2cf43968b6f162601fc0b58b7300fe) (ReplayFast.packedGroup 6 0x19645458b13115616dc167813d0c5e303412c82fd020e0fcc299893302de2954376881482df2c4c5b483c100e60b9c25d898708a6112c5338153156a205422e816f167e1ce2162cbed0aba15ca0f8cb69040207c4449825e83e32a240f88b6916da08045b88259058a19645b688ab162610241fd8bed05e222d401286e90e56041a544cb6916da2c4c317862b081208040f38001114e2a245b8825f07f62fb420382f106c219640f28025116a1cac55a817304b2041a544c92116d928e62628a388f0b2a2c3ed47838f061e141144a8782e62ad2540c6f3116929765408a5d156929ee0f98af294f301f42254a23944622fa4d1c60d134605961e483b0820f041c0b240fb8c76079c5b180fd01f6293c4734563951627cc12981ea80132a1c00441178496183408b43db8ac60f6a2aecb6905ce1a0a02dcb6300b60eb21f7c129025e1574298409f813e11e215bc3ef056e3eea228c48b08a1238632a88e091b72a2c42d88da81eb2a2c07a4a7789b6177a061c0c308950e7e1cf838694e30ba41574a6b96e2136c418487196e6242458b83f281b7036c1b48870947f08041be498381c2037442d86f700c522fe020803f0e61224625e8181095d1fd677c8655117d16a65b185a910be1d223d1c2290fea0baa083c10711cd10c63068b6d074a22ac1b484308d531aa457c404d8112260a015c02b009a0442316c89316e5133e009800d0576097a1eccaf9147e2a5c316429b87b20a6c267468f96d60f4c347461596d6242444843a98f460ea22b6c56d1685176658985e488732dac04184388a5b14cc1f9445988b22db21e1cff114663ce430a42958a5a0a541e185d894d315cc3a3430996e60c246238a9a90570bf45b947f193e6305c3ed43159a6a34cc09486b514810c3e17384bb07f606e418a82b906450926378830e82931fc41248b6480e713345b582e702920f0441582bb00e529965b9890905ed047617181e88073047401c80f28d3b16bc34e495396d62b9c4a9446b830212f42354a4f879229b2288cb6b0a22172c174885493df046c4f7495392a61292524cb69007e13141e4855e89072d9c1c2848294731c142554a119b4615d40df42c787da2c0a0b4c2c702d21eba220c441088a2b221dec96f077927d65b789f5091d281e5b981f910e20e124f1c4d109ae2df24efc385052d26ee3be861e908f10242a283f2907720ec4238b7e936722a448c41f583ea03c24d8c59710e525de4558a8b142123fe4bb8f228cfb2db445588fe8cf319e433e8a971d8d04860908b628c2f09fc30b49af8c061a764ed869c928f2dc426284ac920b24144a342a7825204bc1538530837f36ac57e41a1837e06840d58b7e8b7f034c06b80db0f4a16fa4d6c9f1055526962978b3a920707ac48182088a7b2dac29e86ca9337137426d87150ebd264e102885b046923c64a985cc805b00b45b446eb89ba264a1cbcb6710be105a093cdff1c2902b609383970159082e097820a8b871bac2e140638e2a018a464ca4115f117ae6ee841b0c25065e464819688c7102426e84630bd523364668b7289db2da427684c5007a22740f44107820e23c20b8cb6510ba180c0b8497f8dda1d6a3e5c5610f9525f65b987a50555140642f85008e931d245b1430784860c1a4bbc4f51e4912e65b789310dda12e422947018b5e1c02115c153045520b625d88228d932da41e9803f0d910ca6194882c8eeb0bf4466415793362dc20a2c14502ad16e650e877487fb2d8c42f863f0b710a0e38c83fc827312d4141813903d525961558b6e862f12ec18b445f85ba117a303cb67166a077c38a851c8aa3231c1a041558c0e05542a8491f96c618fc4eb84b486cb054c0a88364841b039c06e80e30a6614bc48f820d16e5254e17482ae927f15cc37749398a6614bc5b589110e89167e3b6859f0ec1228e45189730b9d24c65338b18921717ec4b78966920f2dbc58f88ab0bdd15961d8860d0ac90f3e1e78b6e823f28e408f47bf83ce229448c45858b0a2db2372c581000603c2110cb6f0702088409e82fc8ca33aec763867914ca19421bfc6c1135105e65b2837f0bf62c7c37b81790f7e07ac37288a3149923e617e82aa80a72dcc484805291b71bdc03145a196e624440294595812e180c11b40ed8b2a168407647c796da1f1c2db46318b5a232431887170b2e03b2119caf50465233e0ef859c919b2c4c40d8c270b39230e4af88bf95723cba29ec2df061509b613689650a7a2c0245cca0d13ee281440548b796da17ec4b78b1712122bfc4c648b193ca0f32405c6ff0e61129e008800f0b6216bc253880a90ff216c20b467b80862dc224bcb7108260ff2182c5af15160c121d9ca8713c60eca194c59b0cf5091e123849706510856297821480b328c45ef80588a8b15145b78b2116d921e64dd82e90631083e1078b728943025c2508b6c84df09bc6da80b7044636445e38db68ecf11dc53d40458b360112216c76716e50cee2168b6285432cf419d40cd8542033214ec29d16cd21c606c8b4090d72334467486990862d9a1ddc3bb16dd05360a68b70852f189414b40e981d22d9a432cb4916cd20d657b8b669063293c5b845938b262d9a3a5c74b16e116ae54485aa904b039c41245b396e616cc61f858c87e70fcc5b942d98e3e0b62086c2050219109e203842680f3076c03c425b9216))) (q (q (ReplayFast.packedGroup 6 0x37ac32e411196da22ac16740fb8a660fca02dc71f00b5023e38f854c80b7217c182404993c616f2015c55707b5009e1b0808e804708045b4816f16d62dc401183c913460ebc2bb8b6d112604f458988ab0b9e009c25d8a8b005627ec4fe80fa80570fcc299892d11a2012407d402793e22b9c1f9402395162da45b8816f16d60984315862f05fa2db458983f30a662b9c25d802316ca15ec3ce88211022009c0118b6516da2da45b886ef0dee0c9a013c381009207c444182e901b5008e0b78b6b04020984315862f05fa2db458983f31156008c5b8816f16d62da4130862b0c5e0bf45b68b1307e624ec468802a8047008c49588c51109008e1008625004e05bc5b58b6916e20984315862f05fa2db458980230fba0c2c08888ab181a016c5b8816f16d62da4130862b0c5e0bf45b68b1307e62b9c25d853305d22344024888280b7016c2cd8671021600ac11682d900d61bba02dc02316e205bc5b58b6904021894130862b0c5e0bf45b68b1307e6009c3ee830b097622ac606831d00b625bc0f98b63057a0c2c27d80950b9e12cc183860d0a1a0ae455b83ac80b700ac06d892d0b9e183402d83ad0b6223b40c9806b0ddd04465b183e100b5042e4b7813f0b0901ae1fd8a87064d00ae130862b0c5e0bf458983f315ce12ec29980491105009e0b78b6b16d22dc4100862504c218ac31782fd16da2c4c1f98aeb0836342413f8653016e002c6ee8de90cba2b9c25d8f8915ba2b8c29985611156347c6068ef71d4e3ce47f88da3009236ac441854b01b608b41f682e9126e24b449d866902da1bdc3768df30a6229cc3be82810c3e21f43118f0d0b9e161430689d9139604443128b6316e218ac31782fd16da2da4100816f16d6098458983f30a662b9c25d80491106000401180db0216079404a892d0b0a0ba40b686ed127624dc455822d181a1c8c035872302de2dac5b48b7104021894130862b0c5e0bf45b68b1307e62bac20d8d0904fe194c6d18dab0a962b9c25d85330092220c06d82e902da1bdc6f98a731bba347c455822d0dda14c43be861f0c463a9c05b8de907da0a0443e800b0cba19a449d892d126e158477b8ff1004e07ac0f98431005614dc7ce8f891e720374218802b093a3f1436a406b863a166c338813f03d60b6409b86bb00d504460ab83fb1f3a2ad4088859b063a00ac08b831d163a25242014117893a3f1412841118ce204fc0f586b716fe29740d283650891042e5b5893b125a24dc25d8533080e1a42013c62516c6303410085a7163a0f8419881110d7619c40858585021a1d7a011cd0904fe194c05b800b02de2dac5b48b7104021894130862b0c5e0bf45b68b1307e62bac6ee8de90cba2b9c25d8f890a6615844558d1f181a3bdc7538f391fe205f42bd81f9140e2d946f987a5101a205c1c282e9111624dc49d841b1bfe387470a890d160621f433c83f1022e368c0b686ed1b5614c42a5877d14e608ec56a8eb10a820f6429488b30d1225e4011818b004a364418e85630aea07cc2188289005614dc7e2848c80472dc4315862f05fa2db40b78b6b16d208043128b6304c22c4c1f98ae7097605f450382e9181a22ac0fc8817070a222c49b893b022e05b4376892d101a1e942bd8b6515ba2b8c0ab83fb156a009c2cd80230ce2068c2b183e10d6a04420d1c8ab16262d8c16c84310d6a1ac409f811112ce0e444ec81a2804f08043128b6916e218ac31782fd16da05bc5b5826116260fcc5738aeb02fa281c60688ab03f2205c1c2888b126e24ec08b8ea71c3a342413f8653016e37746f4857b1be637fc5b2841b1c2a2c0c43e800b0cba24347c48ef71e7213c47868026822f00440068b6b16c6098459e8a3700aa153c0ab859b022e0fec193867100861ad455a817305b105f6008800d16e22da40b78b6b040218945b182610c5618bc17e8b6d16260fcc57384bb0a6622ac60680491106036c1748937127605b437686f716ca05f459e8a3700aa154c3ab82bd0b361f3408b86710d6a064a0bec16f1dee38745b58b6916e21894130862b0c5e0bf45b68b1307e62bac57384bb0a66012444180db05d205b437b8df316ca342413f8d1f0ca622ac11686ed0a62081c2a58a7315aa3a9c05b8ddd1bd237fc20d8e15160621f4757852910263ce40be818b1b2205bc5b5862504c218ac31782fd16260fcc5738f891e723bdc684827f0ca602dc0058aeb1bba37a432e8ea71c3a24346d18dab0a960fb4581887d0cf20fc42b0868912f215d47e28c2d1156347c1168531128a15041ec8f011e3a3cc44cb892f07863cb47868f1682fb342413f8653016e002c100862516c60984315862f05fa2c4c1f98aeb1bba37a432e8e1d121a368c6d5854b07da2c0c43e867907e23f144088821185a2b9c7c485611156347c7f8803102ae0fec1938f9d150208840be86f7110637cc1168a730a622b543be8eaf047614a42a083d910263c0478e86891e6225e44cb892f0a6a27cc24e42d983d6064c4db41f187f616f422e844e82db2c4c45a8815064e122c227404996260b643798a8102a620541938450804f18945b180570092009c2d88df31a1209fc3298da31b56152c5b28a7304c218ac31782fd1a3e3fc44068817070a387428788a7045a2b541c885310f661df40ab816d093a08ec1fd8f9d0ca105be5b881f116d2080412f8b6d1126) (ReplayFast.packedGroup 6 0x1a0a3f0c8e9186e23b2313c9110c4d1f160a889390895184e57c86130d511efe2ef849c8f7714ec33840638dda018a3c0c3150a751d6e39389988eb32b2c0a4824f06ad1d5e2df880d0c351aee69a86bb1a651d464ae889116fd184e68f8612887b00fc26682dd159110ae215843c8c270c54309473395da29f433846f98e762be2338ceb11d861aa2305cea71595052670481491c0d17ce010801f1115177e06e80df0fc1176607380eb0fc1143600b80191115118e5b989f10bb10fe6753894087d71b0443843cf96e2136c1fd84248777157c0e3434391162b2a134c4470631098e23186d6834b186408041a196e62c4c51a417387b23c02082cdab0eb5040e410842f0dfd00265b78b6900122dac5b68b7315d6242458983f308121bba080cdf30f022d92011cb6906861efa004c0090c561d643c8883f0ea215aa004cb6d16de0fac0b98b730eb220fc131862f05fa08045b788ab16e62c545b48b710f0e0f04011825f0cb2133c46e835d06c6279c00482fb02220f3c2ef83bb0a0e031441087c5066e14cc08181050202072437785f30e661ce416281a50f760684338426396d22dc40b987870eb21be4363817316de2dcc5b887590f0e1be44558b6909761cac1c5417396de2da41f58b7316e20f0441f875704021894317802304be133c17e8b6d11ba235c46c835d06c60bec5898ab504c614343e0826907e603140b988211656182c29981c9094623fc1fc81a50ecd1d5e5b987590f261be45b68b6916e21bbc20184dd0eae0c9a231c46309550fae5b98759107e1e4c1f549ad95e2194a482c9cf151a24124cfc619062a2aea4ccc0270615259e1508b6292cb3be455d494f802a21024a4caf90c3515ee2bd8580928b264433b49419d5e1222495c57515e123fe08281010e651e06578892a8c3f2bc4314457b8f0223fa244c57b0c3d05365b889ab029907265b482e703921222025c0bf009518163028b6892773a9c2ba8288872714bc1c9412190be048249bc4c70f99149e06980d50a4d14865b28df30836148235cc9e5129e1ae41e64931957a24b642f8d1e8f33106c3cc492b9bf6249e20d8a428feb1fd44af48c596ce1c645b98b35118a03a247cc3f3142a1782462cb7316ce07b41c28927004a23e44628b6c91f30bc45b548e188120fec4b248db8ac23c3c78b42e594620b92007cb710026003c0c284b48473081442d823886ff0dfc5b944178402105a468c4bd11a11dd63ba8b6a91a3062c42848cf8e2a2b42462c8c7137a18cc4cc48b58c2e2bb453e8ebb15960c5414448b396ce1e4c41a47bd96da276c3de44a587aa0f0425248a39d6215021c5cb1507151b0e5b387930d851fd647087f487732d8c4e9863f10ba0ee2371c6e316e50b560f282bb05a922765b28ac10c3908ee5b185af04760482375c6eb16cd22467d98a6f1f69222e5228b68910f2b3440685e490fb02ec44c42b996d207a415c87bf87921efa200c1e50802052c11748638aea2af45764829848620a22e2c2450b89204e07d83468c3f2aec30f880d952e3b0a3f9cf2d12be066a028cb6307c201423e3c4750c3a025c3e3448983ca15cc24447ed96d212ec3f645118bc614423f6cb69067a0b8c18e45a390be1c542d140d981ae03643d3829c89fb13f41a58b688f9b0fec2274449897a0544227844908120fec299881b16dd1f0e5b785ef07021fb213fc27f15fa1f3c4f086168f7f00ec37e47b39126206c5b6477d8c52290c2ac877b88361a123bac3c50d951d6e57e81cb01ed0afe5b586cb0a5e0b7c15f814b0e591c4e29789d48e0303dc21f8d1e8dd7210c20b46e992da1dcc3bd46d58e421d6a35bc7c10d251ad64f88b728a4f220c42185268adf15bc3d746b18aa61e7a037cb6d13b601ba348c61715d91a3e38487f28d0b37c4576467996e21314594465396ca37cc20d8dfb0fd508865b1863f044103de07b8afd0f9e278455e4651827e2842311cd910aea218a0b7c65b02dd05f62a785530cba1e7c0be461f9dbe204a30dcedf1165179676f86848b7f3b7445945b9910e19e22bdc8871d9115de43e86788503384c14045599c262b52137c26f1bd1155e1378dea801709bc00540b7816e37a22a9c0b71bd5153e05b800a8a9b156430f454b8ab2379a13fc27f0c3514de13f865281ef03dc30d41f183e22dc229ac71511b501ae204806a8a5328e45b8407380e62da2286c77516e512d65348b70896723e45b9448d951a1efa229cb35133d023e0478b668217042c5b6445193fa2a02004cb0d001110c625d8b68884b22445b842498e2609221edc7c316e50f0e26d86ea875b26b45b943a9884a2dca183c30716c90e4644e8b68871b228c5b642478a4a091a1c0c93116dd0cc645a8b6e818b17945b94027818a009a06dc0d501b50c1648b83a885b327e42df42c7819200c2128c409119d08ee25a85b884431c045b14207871a2db20fccea7022d068e213813c82df19740b7419393de06a4214417d960608c20b7c2c70461045e08b80b70ca603dc68f843f16e5045e00581171bd219744868e1c82db25040a881b6827f03dc329413d96d60aec34741179bba2d9c70e890d022e04f43c3813f01ee347c42e86250d8504fe3298b43142236445b98b7108d620c453584dd16da2dbc37b8262824f2d946f9841b024d04f66f98b650016106c32f41178016)) (q (ReplayFast.packedGroup 6 0x3a9c45a41f58b0207d437d86da899f0f5c3de4179951627c40bc437581ce03745b28b6d162e0da42fd878b18620dd2196c5310a9907ce1ca896283e32dcc5b481f116e22dac17383c1058e07220f8c1f116ce1e9c3d28629151a2da45b88333070a0cb42678a8d0e2a210c5b583fb1136054c05784bb05ce14bc1e089870e721da419084f703e62db40f588770d89133e25d8b6b05ce14bc1e0832116da2dbc453833305fa2a2c4e784cf16262c742518ab48c532dac5b482e707820b1c31481c916e118a65b58b691df2342429b8ddd016e281c1f6838f1bca07c45b3879d0ca60a8c4af83f11be637ec5b2841b0a5e3e2475d8da31b2215d430b8aed14260fe45b88a31072a0fec70e8b6916d612ec1738ef91bba34245038de50a6e02dc1f681f116ce1e743298b65083637cc6fd8da31b22185c2ba8aed14260fe41c782a312be0fc46168f891d763f1431487329463387429086711e02241a0e4c52f07821c9c0e449079f3a12ec79c82e716da3c34267864d1e2e25e43278997151e3f14495468181fe006a314c6210b79133e5b78b1311562a2c25cc06b097112465b782fd07172dbc545838a83e32dcc0f88b6704022dac421839710fe223c5b18b6516e20324013857316d2226c0a5884083e32dcc0f88b7088732584248895715ca190a163cb6b06c210e214ac64d1df228e446b8f010f6e2be428681f483e32da45b581f116ce177414a88e116d90a561e087270a5e133c0e441f196d23be46ee8d09140e379429b80b707da0e3c6d18d910aea185c314829508361fac151895f07e22d9c5b682c716da210c38a8b6b05ce12ec1e0898707f608bc0a987390ed214bc518888f16d615d425d82e71f123be479c8f0d0d0e25e470e877d07f21edc4cb81f0858f2dbc5b582e709760f044c388770e2a210c58988ab02ee223c5b78b1316d619647ce84bb10ee1c542ba8f891df23aec79c825f11263c3470e877d07f219344bc82c70a4219c47808f170c9e265c5478fc5125517be1e085dd0a5e1c9c47084cf03910cfe14b8b62858f2dbc45587f10dee128c48341f19f8a07c443e429596d212ec5b582e70a5e2d945b384530e2a233c42d825f0782224c5b688770cb22c5c3f8878b03d6227c36985cf0b5a1164528838707f6021c27b428f962e2a2c45586f705fa2932056cb6f11562c4c204806b156a1964251401b852a12f400d81470e4e054429780270e0a0794163831f08ea024c0438681051e02b419f417796de1bb43b485ef02ee1ce2528cb6516de1bdc5458a5094bb1df45218619025e095a528c79b066928c62c086e5152a11dc5184a4594ce24aa105cddd14fa082c0154a399e1a193478b864f11ad281e29b8a1093c32dcc58b89e093cb2dcc58b8a348f3f155c3cf49e19212163a43ecf9f16de3e241ca887c883b3ecc579841d137d24d649a892a93ab2c9444344939d763c342498b6c92571a643e782ad1f663ed4142849f1256089a497cf17056a2584345ca1b0f9d124e75783f91d86193449789791e021a5457c82ad0a1a177c13d81f509250fa6156868a856f2a3c7de864b0d1225844bc8f9107ae3e9c1f441fd856e07f20e5c1cb04fd26de2ba8aec935f0a947c8497587f21eda4aec9750ead221e4ba888680a32d8c05a805092571b944d740bb96e22da405d8b6d16e61e4c47086ee84f312ec13c48ff8d12297c145892a8f7b0ab447f468b8d1609ea2fbc68914be235a29ec8ab0f79072e0e581be817725745b680bb16e61e4c589890915d60dac3778b6881772dc45b580bb06c226da05dcb710bee2dac1e287a9017602fc29e47cf8d321f3a34bc5730ddd196e7c883d70cb61fbc15686968f0f3c0449745f796da25742fb895d16da2d9458f878713aa2dcc4848aeb06d61bbc5b449d596c602d45b88b6b0f520d844dbcb69058a1bba249c493044d26ce11382848cbb1a6432e83951f3926be4b0864b1f221fba4cccf910cb5257e753857692bb2dc45b783fb0dde2da249cc31303d51fee45287fa925f193478b89790a9e24ae34a8997055a2a3c47fc27b11db3ef434547339e723c3432689790d2a0ab413d82270c963ef454789970a9e3c5c78085750e6523763db88d792f2265c43ec695151e1f3e1568fbd0d2f0a14345c64b044d0a9679682a487af0f5c34b465f87ae3eb232ec92f0d2d196e4978fac8c9f3c74799464d9e361a2a2a7cf1b1e65151e32d865e871f153c32e400b80161972156cff10c99089e7f8864e83fb089c13782231b56185c3e78de50f622c0c52c8abb1e363cc44cb892f1f5637ec5218eaf1d862be47808f171e5a257c7c88fa71f7e151c541800b0cba19a42bb83f10d0e25e434c838f055a07f480e4817966a2dca15fcba7057d040e40b81028f6726cc0f346e992d21ba2009c01310f91e463d98b7281a31e4406842cb85962d9243fc87f16cd234607b892a919323445b8412182422d8a448ca5116cd036606c8b6687170e2c5b7482d87f620b2139cae904e521461ae86ce846708cc5b244c390a22dc2228c45116dd0a5626182948a9709fc2a545a590ba18942d247d78fae1f542c2482187e21a223bfc8c91e011d662ef8af88af716043bf857a8597025403282ca895b11dc25646a18bbe07d22d2c5a50d4226ba068c62b01a11ae675d8d1f0eb222d2359c8b10d661ae2406cb6905ce) (ReplayFast.packedGroup 6 0x2c941c782a312be221c34389791f8a21f40838d0916ce04cc59a8b2b01262db448483951d7637745038de50a6e02dc1f686531be637ec5b2841b1c3a290c592838f0546257c4438f3910be347c42988611f8a2dc46d18b1301f616d456e873b03e22dc41fd8ddd140e37946f98dfb16ca106c5218ebb1b460a945b883fb097a1f6422e85bc854b36442ba86170a423ac47618af9054a2da402c811c83e308541fc895d1dee07c41b742b79d7637745038de50a6e02dc1f686531be637ec5b2841b14862c946d182b681273aec6ee8d09140e379429b80b707da194c6f98dfb16ca106c5b381331c3a290c592838f0546257c4438b351e7220444028b2b01263e2442f8d1f10a621847e281071b462dbc7ce8a8b05ca2db4786856112120cc458988ab156a1a1c37684a3139610cc298861906de25743db88d6863f19c478042e587ea1acc1e685e9138619da099c10716ce04cc5b685611e1a217c68f850916263e7c42183951f12342429b8ddd016e281c1f6838f1bca194c151895f1be637ec5b2841b1f8a2dc475d8da31c3a223c5218f39164a221c34389790d2a0ab413d82270c963ef454789970f6e0ade1fc895d1dee07c41b2867082672db45b78b130a11024e5b3885f1a3e214c4308d090a6e377405b8a0707da0e3c6f286530546257c6f98dfb16ca106c7e28b71020e3aec6d185df0d761f7c30c89bb14262c944438093166a2cac79c8e1d0a423ac47618af912ba2db478685610c9a1edc0998395054a0852099cf391f123f145b78f9d046a235a049cebb1bba34245038de50a6e02dc1f6865316ca106c6f98dfb16ce217c68f86bb1376284c592838f0546257c4438da30c321f7c2ef8f8918423f145b881071c3a14847588ec315f225740498a8b16de3e7c1ca8b6d1e1a15843db80e91e72265c15b81331e2d0a965b2841b1be63774099423596161acc1e6822913860a92099cf011e063bdc099863481273aec6ee8d09140e379429b80b707da194c5b2841b1be637ec5b3885f1a3e1aec4dd8a13164a177c3ef8da30c3238742908eb11d862be44ae838f0546257c44380031f1230841028fc516e2041c5b68f0d0ac2242432687b710060a2c17287db01d2058c79c899706662d9418f8245012608d428443339b2224ec7818f170fe50b965b78b130a1108d62a28234854b23ec4e585c88393009c0e441338d023642098ca8b0dee0d9a024ca8b100100ae25d83fb1d763774338802b1a6a34cc08e813302620164292852b0091047625d8129025e047449b42159f122db478685610d0e1edc78b8979132e258432d41f59f6609f42108245042907c61fd852f0c2e18646c88129025e12f4172410796e6041c5b841798c4a217c2db410796ce07c40bc81f516da2dbc4f88a8b139e246c55a8a4b12ee22ac5898b3514ae2a2c2ea84a3020e169c46387e1070a14541f1888e83eb07d421f8b6283eb17e45b28b6b004e106c6ee8d09140e37946f98dfb1c3a290c0bc8b6716da3a9c7578b69166a18cc4e7891b07823be429b80b707da194c1fc838f0546257c1f88f0d0c9a07c42ba88430e2a0ccc21f846501b222447e281e7151a218442980010d7e26d417489c113721d440fa84c5028e28ec18c41f585d2347c75d8ec31b4634246c8866109ee07d430986430f6e3c0478b8b27054a0ad42678a1b1f3e289c1ed45f996ce114c0bc41d593e207520bccb6703e205e45b789f115162dac5b68ab51496294c2c38b6907822dbc5b68b1313e22a2c55a83b7112628641f941cf9d763a9c5038de51bf6290c7578ec31b462be40e783150c3116de2fc869f0d3916066d18d090c2e37cc5b28e1d1bba15d421f85210d710dbe75d8ddd0ce20d962ba852084172584105417982f22db45b58b69098a0d945b281470986062c420843f16c50d9626283c10436130c1db818b030a0aea105ca1b03e61f3a0bcc1f116ce3f147868ef91a1214dc6ee80b7140e38740b783ed1606257c1f88de51b46364430b85750efa0fe4326843f16c61c54421866116da3ce45b58ebb02f2009c5b483c1076e224c1ae836f0f6e265c15a820b0cb20804064857906fa26ac42d85210ce23c0478b89610a5e07cc25d82e7029616f422a8a010d15082e77c8d090a6e377405b8a0707da38745818de51b46364430b85750efa0fe478687b702de257c1f8864d132e0ad40f88b6716d2106c7e2843f1a3e3aec105885b1be614843388f011e2e25840f983d7055a0a14113864b09ee197c7de420b96d63be40f88b671b4634246c886171bba281c6f28e1d0aea1df429b80b707da2c0c1fc8f0d02de257c1f8864d16d21c54421866116da3aec1be862f0c561b0410586c10e2a2db43ce8ac3162e233c33185b516622cac0f38adb114a1f042db840d03d61f544b98628841714843388f011e2e193c4cb82b512c23f14421852f03e612ec1fd82e707ae16f44c382ad050a089c3258fbd14363e7c5008b1308aa0fcc510836482f33c3477c8d090a6e377405b8a071c3a05bc1f68b0312be0fc46f28da31b22185c2ba877d07f2193421f8d1f16c62d9c38a884303e219845b68f391d762d946f8885b0f3a233c3318aed0ad63f140bc8581041618bc7cf87b70ce20dd44cb8f01103e24ba32fc6430f5a197a362cf930cbd0dbe791836f03e918a61cc825c89ef15d46c88da31a12))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc6fd85751b46185c5768a13164a0e3c151895f110e2dc408384bb07f616f41ca8f391f123f1470e843f0a42347c33882b70d123c3410a87b71e02235c77b82e70c4107f632c86bc83e33ce47c485610d1225e47818a5f120e265c77b88f50335048e4dd8640821f18cc4de810e81b7182409140939f6a0fd451787848037006c5b8810716ce036c0498ae716da242433087151086282c5028a0d0c6e1cc4175859b05e21052049cb6901260e545b884bb020e2d9c5b685611f123aec6ee8d09140e379429b80b707da194c5b2841b1be637ec6d180db1b22185c2ba8aed14262c941c782a312be221c38a801b08123f142de887703e22d9c421888f1d7637746848a071bca14dc05b83ed0ca62d9420d8df31bf6368c06d8d910c2e15d45768a13164a0e3c151895f110e041c5b68561003610240498b6716e212ec2de82351f3e3c34343885f1a3e0e547c48fc51e72235c3db82b71c3907c60f889f31e7207f425d89090e2a27f44fd845d04a6220c3e682eb0e220ba41738aa1082908d610289090e2a28f462389fd13f611b42388785110608cc04b858509f225bc4b582eb05fa1ebc116c5ad0eb9024e0838b6716da3e2475d8ddd1a12281c6f28537016e0fb43298b65083637cc6fd8da301b6364430b857515da284c592838f0546257c443801b1f8a2dbc22889fb11061bac22888831f3a2dbc2b08ebb164a210c2ba8ddd10c2214c1168b3516563ce40498e1d0a4219c44ae868911ae3c343db422d88a2220c421857e84173ce442088d71dee25d206dcb670036036c10589f913ee220c375420b96d23aec6ee8d09140e379429b80b707da194c6f98dfb16ca106c0838b6716e238745218b25071e0a8c4af888716da158400d84090bba3bdc1fc86891f12036c7e287150fee247459a8f3912f2082c08e8f0d1a3e1edc1e18997147a21f2105cb6716de11444fd88830dd5036e5b4810716da242400d80db13f22d9c4fb888313e23e7c5b78ae710be347c1028b651c3a10243fb8f0d02662cd44de884d085a163c2d081ef0bc613e433c809712b208cc25f846f10a1036e5b48b6710be347c00d80db023a2d9c6108b3501d104760838409072a2d9475d8ddd1a12281c6f28537016e0fb43298df31bf6106c70e8a43164a0e3c151895f110e177477b83f91f8a3ce410a81cf1e01036e5b78b7116ce12f400d8409023a2cd431887c505fa0b7406d411d803610240838b6716da11445b789fb11063e7475d8ddd1a12281c6f28537016e0fb43298df31bf62d9420d8e1d14862c941c782a312be221c2ee8ef707f215843448f8910a630844308fc51e72210c14e8b2b1e1a1edc04988d681b707bc33c4093846a0b9200dcb6916da041c00d899d1f3e2d9c1d48f3901b6024c70e8f0d026610fc68f40939e1a3aec6ee8d09140e379429b80b707da194c5b2841b1be637ec6d18d910c2e15d45768a13164a0e3c151895f110e041c2b08687133a3e7c7e28e1d087e148468f867112ba1edc4cb82b504163c5c27b8f0280372da4083809301b6006c6c88b6d0ac22d9c0f88f391d7637746848a071bca14dc05b83ed0ca62d9420d8df31bf6368c30b857515da284c592838f0546257c4438b7107f60e547c48fc5097616f408e81fd9f3e3c3434388d70f6e25743388a62823b1c5425d887713e6242479c8ebb1bba281c6f28537016e0fb43298b65083637cc6fd8da30c2e15d45768a13164a0e3c151895f110e0fec1ca8b1304a6117407d844f00b20b9c08e8ef707f208544228f011a3e17ac33841f18c662cd4388401b9a1214dc6ee80b7140e0fb41c78de50ca60a8c4af8b6501b62dc40838b6701fe006c77b83f11be637ec20d8e1d14860fe45b685610d12242404981a796e20fec1ca8f891f8a1c543fb891d166a3ce40ce8f9f11ae3c343db419d87f62c4c22e80fb0fb1036e0838b6f01b626745b640db96de2a2c7ce80931bba34245038de51be637ec5b2841b16ce041c75d8da31f122db42b08909066211441558b1311562ad43768f390a1216d45988b2b15ba048c68f8f0d01b62da45b78b6716da0aac79c8f89020e15847868ebb1bba34245038de50a6e02dc1f686531be637ec5b2841b16e238745218b25071e0a8c4af88870d0e25e44848b1315162ad419886ed0a122cc42da8add0246347c7ce80931f8a210c20b85ef1dee073c1fc819c81b736442ba871513e6185c2518aed1396284c1cc875f11b2234c70e86eb1da2220c06d822d16d23a9c1b7893d0a6216041f38ef703fa3c0c32a89ae833b3c043db8f171269048e5b788ab151616bc31289db077a23a40ce8515034e13fc0f5883b0245024e083809316ce217c68f8d090a6e377405b8a0707da0e3c6f286530546257c6f98dfb16ca106c7e28ebb1b460ea479c8b6d1e1a15844ce8b6f1f3e38745218b25110e1a1c0998d910aea2da430b85210ce225743db8997056a082c78b84f71e0504ce0838ddd1a12281c6f28537016e0fb43298df316ca106c5b8814716d2158475d8d09140e37946fd8a43164a14dc05b83ed071e0a8c4af88870d0e3ce47e28b71098a130c0c588411dee0fe43db8997056a082c78b81cf1e01024e5b38133166a3ce40838d0901262db42b08f0d16e2217c68f8e1d056e1edc4cb8f891d7637745038de50a6e02dc1f686531be637ec5b2841b1486) (q (ReplayFast.packedGroup 6 0x3e745b78f89012608545178fc51f6a235c78687b6842b2dbc04986f30dda3ce477b8d090a6e377405b8a0707da3874581816f16ca106c6f28df31bf6290c2dc83f116d62db42b081af023a29f475884891b222d9c00d85671a3e2c4c4848f9d0aea368c1f98ae31f8a04cc75381c98a821ddc7c48a5f132e2a3c34489791c3a347c5b185f7125612740e4865482673f147c48ef71a1214dc6ee80b7140e0fb470e8b0302de2d9420d8de51be637ec52185b907e22dac2b0811d14fa3ac42448d9116ce210c38a85751b461aec54a80af04e209ac57c853f1e0229fc2fb8b0b0ecd024e70e8b65083637746848a071bca37cc6fd8a430a6e02dc1f68b031dee06bc08e8a7d1d6212240b785b907e23ce45b884bb0036159c5b68f89066210242de84dd16d62dbc5b3821510861c544fd89fd11060df443083a11212158477b88ab0756024c06c85e316562a84179821f0b95024e5b789fb13fa220c7e288430e2a3e7419a85971d4e059c2a0809315f204ca10fca5b0451085642187150b32167c23382fc835f3bdc68485371bba02dc50383ed1c3a2c0c0b78b65083637946f98dfb148616e41f88f3916ce2dc425d801b1a3e2d8c5b78b6d16262dac48485611f3a15d47c48da3031606140d881af042a149429580fb08121fdc7e28f0d09be134c34387970c32148475884890f6e235c7d98435043e0f5418c421f96de2db45898b6b12122d9c07d8fb5145e08341fa8b670e2a1e145b7421582a2117c3a181e509f62afa0fecb6f0e16238c24841f19e02265c46b8f17151e3ecc5228fb4825b04b45be41d1804a100208ecda3023903a65b3838501d1073e57988dc839304bc144401b80362dca0d4c8770fe21eaa0cdcebb160629641fc8abb148605241ab401b80362da2083c7eb0ef60a02015c88d03d5006e0838b6700362db44848b17033600aa0cec7f103d5066e42d86250b4a180c4ed85b7119e1ee2015cd1f0056347c083801b16ce2db412d879d10b61bac31781a716ce006c42d81070e2a2db410d879d108622542ba8d090a6e377405b8a071c3a05bc1f68b0312be2dc4262825b121215846f28da30bde21dc0a88ef703360fc426183fb033a06a410f877d14ba18646fd8129025e10a46f8402b9b22041c00d8b6716da096c3ce885b0dd618bc0d38ebb1a1214dc6ee80b7140e0fb470e8b031bca15d46d186170efa2c940b7895f110e2d9c00d84531e72216c083871516da086c3ce8843112a233c58b825b12122dc47e284bb10ee066c3f883950056257445b874f03fa08520d3cae707d506765b884c504361e7442d8fc51f1221dc0cd84c307f60e544648719030a177448e8ef7166a0fe43448f0d034e082c0ce8f9e83372dbc22886f701ea035419a41339e0217da091c2d903cd006e00d8b63087d036e4ec85aa80372da46848ddd1be62d9420d81231b46036c6c8861700360dbc70e401b81b636445b3801b16da3a9c0838c2d0f4e1e94484810f1e7215845b28ebb1bba34245038de50a6e02dc1f686531be6106c0918b25071e0a8c4af88871f8a25743448f0d0f6e265c15a819b1e2e3c0c2c040db820e2d9c00d80db16da30b414f8f9f0f4e1e94484810f03923874786843f1a3e04ca0cdc56112c2066a0e4c0db020e2d9c00d8c2d16de0a7c5b640db96d237746848df316ca106c09180da833b2a2c51e89fb0d1e0bf2091ca071bca37ec5218e1c823b36442ba869081b7041c5b380db0246006c61687a70f4a2b145b6810f0ac2067475d8ddd1a12281c6f28537016e0fb43298b25071e0a8c4af888716e2041c5b380db081212ec2de870f02460e5400d8c2d0f4e1e945628b6d021e15847c48b651f8a04740e488c9028e347c77b885f07860fe47868a3d0d123e7c105419d9b2208d2091cddd1a12281c6f28537016e0fb43298ebb020e2d9c00d8b6f1d4e29641c782a312be2d9420d8df31bf6368c0918d910c2e15d45768a13110e1e9406d89fb1106210c3d382fd0b2e156c3848f9d185a2b145b6810f1e7215845538f891f8a2dc470e858106fa0dbc781886112ba07c447f86b3012616ec0e8820c8247342429b8ddd016e281c1f6838f1bca194c151895f16ce041c5b28b7100361e943d381c91dee0fc46f98dfb0836387452180db16de27ec44187091d4e0bf47ce8c2d158a2db40878f3915663e247e288430b2e156c08580930925036e0838b6700361e943d38c2d1a1214dc6ee80b7140e0fb41c78de50ca60a8c4af8df31bf62d945b685611212043c06d812316e212ec1fd85bd072a3e2420d8fc5039223240a3819d1c3a3bdc7cf8a4307e20fe478686890415048e6c8823481b7041c5b3801b185a1e9c3d28b6d1212043c5b884bb10ee342429b8ddd016e281c1f6838f1bca194c151895f1be637ec5b2841b1f8a3aec6d18b6f06622ad4589881b0dda3a9c07d8add14b2036c152810716ce006c6168b6d12122dc425d8877156a2dbc58983310dda206c56e80db1a3e3a9c7ce87a70f4a043c79c85611f12342429b8ddd016e281c1f6838f1bca194c151895f1be637ec5b2841b1f8a3aec0e48e1d1dee290c0e783f107f23c043448a5f0bee25e44cb8fb30336145c24f89610a620d5c0918654854b36442ba861715da284c4438eaf1d86184c4ae81f10b0108d675d8ddd1a12281c6f28537016e0fb43298b650836) (ReplayFast.packedGroup 6 0x7d2099cb73162627c4573890907e5043e622858e81970d74407409394b23be475789410125015e4b084c900ad024e761809281232544373407b8e32247202bc65511850156308864e80872d945b7885b0dee2a2c0c8400380062dca014c4ff14c200a2001c43f000500a633984fe8007024400183fb16e1000e7ce8b6f012201545b38ea716d2015c68485371bba072405b81330292049c3348b6d162624245b1840901f6059c12888ab0ac23c345b282bd02fe3a9c5b88fc5080a101c02185730eb60a242ce8e1d0af23aec04a8ef70f4a2c0c183810f0aee29641f8868700f6000c0148a8b0c1a01ac35b407b82a2133403d805f042e084c23a81b505c60c74065844880f73ce403d888b03d22aec0e7416796ca0af40bf8b3510621f745b884dd09aa138427d84070ae60c9c2bc809502c60f7411e81ff13d505265b68b6f01221024455838a82672d8c0bf81d116e102465b486ef00ad015602a809107f62dc2048cb7100ae2da402a84bb09b616f2034c6ef07f62dc202acb7116da067c1558b69097610247ce8b6f1d4e342429b8ddd039202dc6c8827f07da19a470e8b030aee2d9c02b8f8916260a2402a80431212158415285091d7609445b28df30f4a29640a4810f1d5e221c79c8ec304e2257434489791e1a1edc4cb8a8f0d323f145b78167055a3bdc13d89bf02ed01565b38b6f055610240cf8b69026615cc0f68057080e2dac2978405167a065479c8f0d16c601547538d090a6e37740e480b71b2209fc1f686691c3a2c0c2bb8ef907e212ec4df83c105ce15e47e28069033e2d9c421879d129901a65b28df3057a0524757894102ce09c47618ebb09c601a40d7809103d1065658982890c66246c4e7834f12fa2a34246881b035606544da89c104d9067e5b68b67166a3ce47e28c2d0556101c5b184050af22da42048f9d16de3a9c68485371bba072405b8d9104fe0fb43348e1d160615dc02b8f891626085475d819f121215842da8f0d04ce3bdc1f8868712f207c45b788ab055610241c541f19be6052475789411d861edc13881f0833f342429b8ddd016e364413f83ed1c3a2c0c753805716ce30b459a8b690556101c5b184050af22dbc58982151d7629644558f391f8a12ec7ce81c90cd215dc68f8f8916d63be4099852f05ce0f044df825f0cb20fc459e8f0d11260b3c3958263015a177c35d8abb033e3abc76180931f66107424f8807053d09c668f8af90d520c5414382708557015c3778b68854b2424589825b0f3a14241c189fb13fa1c7414e429f810e0e1a14acb6d13b624843fd413396d60b9c09942898f4e248c2ce42719bba2d946f9841b04e10a061e082bb076909f65b28b1706d20dd449c4271936e29f2135c53d16d9099e5b689091266196408842598f8e2d920aec0210ee20572125c4bb126d067e6ee8d9104fe3794143824a82cf3e2432689791f3a059c78087b71e2e067a0e7cf890042007c07881ce849737742ba877c846b1434350409381261d6414a412d8a1a1dda095cfb31f6a1254579849b025604b20a4cddd1a3e03dc6f28dfb16c634240a48a430ab2001412b812f0a99052607b8de51a1237ec521855902920cb210fc2bb072508561f08b7100862dac173864903fa0f0416389e706ba102459e86aa83fb2cd41f0826683a32dac17383c10bba0b1c2b941c9816e0e3a0d7cb6909760b8c19e8320833f265c4b08a8f1f221a643f783e882ef06bc47641679f3a2dbc7c48f231e4a255c2b0898104fa3be43c340d781ae1e841c1413387820b1a086c4531be5024e3ab81f480af2dcc00d8b6716e2015c38a809304b210fc4218b6306fa216c5b2802707fe2da4178882d0976074202bcb73087e015a074c3e10af2099a02bcb6716e2024c00d82590e2a210c1be885b16ca08145b18b6f07c2009c09981c90812101420385730af207b402b82670496043459a88c516da03a420784f1162622a4181859b02ee17444c5819f0cea059c41341c980362dc404981c916d107d632688d714721f2c3db41c996ce096438a884306fa216c5b28b63004e081429784bb113616f40a583c105ce0c8446f832510a20cea099cb690bba101c09941af94f607d2099c727078204cc1b08b2282671c9c38285dd005e15ca049cb730126006c3568b68812710fc5b48092823b025c014409396da2dac4848b670e2a024c3198b3501b215f4087409396ce210c38a801b16da2dac049879d10b6096c43f862f03f9024e5b78b6d16262dac4848b6716e2006c04986c701f63bdc68485371bba02dc50383ed1c3a2c0c0b78b65083637946f98dfb148616e41f88b6307c23ce425d85671a3e15847ce85751b463f1425581570e96137c26984070e8615e41d883dd078e27ac08e802f096a13ec02f8216823b364408e8a7d1d6212240d78f3916d62db45b78b1312122d9c1f98ae30036159c7ce80df02661bcc19841af86621bb475381c881273bdc68485371bba02dc50383ed1c3a2c0c0b78b65083637946f98dfb148616e41f8801b16c60f8479c8b6710861c542b38b6f16da2dac2b08f9d1f1206bc08e8a7d1d62122404989c3138a22147538a3f0a8221844298af9079a3c047e285f681273bdc68485371bba02dc50383ed1c3a2c0c0b78b65083637946f98dfb148616e41f88b6b16da15840d7811d14fa3ac424486891e72))) (q (ReplayFast.packedGroup 6 0x145b482b70e5e000c25d883f15d6141c4fd870f09090ade48b891501e9095e12b8a7c832f2dcc59a800513e2244457386dd032e189a144cb3513bd09ee4cc82a905120e547ce427194361a640fb827104f504965818124855b07ec113428987ae0a22155cef704563c5c32789970d1a0854154ca1b0d3207dc1428271844e072e0fd820303961f8a0e8cebb14b21f9c1fc81d112f21a540fb8285044e07ec5478271132d0a964cb827f044d085677b822b1e2e0852144c1f703f626ca143c99704ff2a3c0fd412587f204940cd41cb83e63e22005c1cb001509f6137800a84f3155c00541cb8396155a139c1050aad09c63db854f1e463c944ab8f1713121dfa069c14f003a006426380d284db187c49386850ab1095e2f9850d04ad035e3db80550ac2035a10acef7042909964e885aa81bb03742c1424d9a1214dc50386b1160605f475385768497273c4bb41a79d76342429b827f0aa62da44af867f16060c540d342499d7606e475387e683af3aec56c81d6847306e40e487e706a20d541268a4282e7228c0b941af835e28b40e84215842a038c105422b9d760c7a10acef716d62584433820b9d7610e20f1c3951f3a1f8a0ebcea702d10576753817281af3be43bb402583ae078c01240d3803200740ae401396e6034c06b400d801a004a0e5c5370396281a082c651027e0412101cfbf168907ee7de8b4483ef3f1415641f1959a19320e8c5e50c99073e1f8864c83932b3434341b98bca1a1a0d7c5e50d11069e2a587b082df2bc43d8416987b2186a0afc3d91e05052620484a8825f09f45b6412b835e250a094c28916e502f605e8002824710f45b440e58022253a068c2a312bd0336581816f12bd024e44189c6800b00145b48b6f01262dbc3568b68812701a400d404796e62b6c5838590808b12b4115402585ea26e44da400596ce2dcc3c98b6d1f3e2dbc5b48d090a6e2dc47e282711e7238740028b6b1dee158410a8d1f004a3e241ca86ad0976093c75d87151b46281c43b8553071e024c0128b6916e209c45b788c904da0fec2778f0d09761ab443b8d09049e281c6d18b670e2a3aec1ca8f8916e61e4c41f82151a3e00145b58aeb0bda2db42b08ef71c3a3f147cf85370aea011c358817d1606257c1f88687008a3a9c52c40939b2215d430b8ea711a224343d88b0312be0fc40498b6b15d617b441f8793008d024e5b28df30202250475781f10bed011e58b885b0fe2105c143402596e600145b58aeb0bda2db44848b67107e1e4c4468715008e2da45b8827116de0fec27788c9097621dc5b38715049e055c0028b6d16e62dac57585ed121209b441f87930dbe06c4168802513ee27e4505809310961b7c4ff888d0a320742049c883094a1bac1db89cd040a0b2c0f2402596ce2dcc5b6800516d62424575879303922cc4595888d16d22dc425d85ed16de0fec0ab81b103ea073c41f86df05a213bc46486ad10ee1c54127826d13ca28d42a2895112b2255401280d100020b744e6831d07aa280c293812305d5011e33086df039209945958b31008d020678088530df1011e02387af0ff205a2023cb6b0bda20fc072887308ee29d42cd87a303e9011668485370d622c0c79c8b690416235c080899f0f6d00965b284fb03ca232c04a816304720972002ce1d16d22dc41388f391f8a09b45b38b730f262db47cf8b6f1a1214dc1e08f0d076e224c1ae8361042a347c14f8d910c461c542ba8553071e0a946d1861711a21ec458182a3000a10241ca86ad09760b9c4af85bd130e21dc27980251f1201140d38081008e0de4227844b08ae116c0fd82031195020638a8f0d107e2dcc3c98b1710b61fc409587ab008d01166848b69019a04a4097824a804b2834502869a800b342429b8b6916de2db45b3826d04e22dc41e083b706ba0d8414f86230aa62dcc3c982151a3e364438a82a51b46185c46887b1071e387458182a30aea3c3479c8fc51f3e0e5435683fb09760b9c75d895f130e13cc0028f89004a2d946f98101034e2c94023837903720d5c02240479d763a9c049404587de1eec0a4402596d22dc425d827116de2db45b3826d10ee0b9c1e083b706ba0d8414f898707f620fc38a82a516e6224c3c98b1710b61abc43f824907e6164c0958b3111062b7c13c8273114a122c0a987c1081a074439c8973073100165b88b6f16d209c425d83fb0b7a134417383c104da0edc1ae8361053e261c0ab86ad16ce2db438a8b73112620fc3c98ae90dc6031436f887316562cc42a28b17160e0bc44df820907322d94012804511fa07dc420804702be02041ad88cb06b20b4400285e70f5d0a965b48b71167a12ec261429f96e2131438284c2850f242445b88cf05d61d3c3068ac682d32dac272816884e32dcc58d426d96ce2d8c5b987930429093e5b883fb0ddd0856312885f0dd5084e5b9892113ee0fca0ffcb730f1a176a0fac8790b9907c67618f0115f21e0435441d582c208ca0e8c7f10b8607aa065c2db0195073e3b5876f0add07265b3871510862dcc2c6857f01b218bc36041b59356251a0d5c2050465069e75d89d480d71cac03584a8833f0cd418087c3089d065604b823282571c1c44a8658824b093c521411396c6102c09282a90256044a087cb73021e16720c8c1d516e505de5b9825b034d059e5b98ae710e105267868b6d0b7e) (q (ReplayFast.packedGroup 6 0x496369857081bb3aec5818a59000a2a2c5b68b691a122aec09285d9062a0c0c68f81790b45018e0028a8b16da2d8c06e858710be018a06ecb6d16c6276c06e419396362dca084c00507ea1664084855b138a270c45840e396da2d8c312850081bf037c5b340dd96da038c06e40df81be2d8c5b9883f0f261c5443d40df96e62c6c1f080df16d22db4002837b06c6118c06f8b6916e212ec07280e9080e055c03e822e81bf2dcc3c9883f1e1a00145b68b1316d22dc46848b6b1dee1584532813303422a6c0d48b3116563e244fe89fb1e7219ec35686c716c6347c38a888307c2368c5038f9d160a38740c9824d02d625e40d880df01c603ac3e483f50d2a07dc142822703f62a3c4cb81a50f6d06c65b68b6b16e206142f68b7315d624240d881b8832738746848a071b461e7c581853702fa37cc5b28b6d16d6158477b80051b22064c2ba8ea70b7225040b587b712f2265c13d8a8f12c21a6478b81f702e60a1429d82271a6a1acc0fd41a58f3e2c0c5b88d0903623a9c3f68941054e06920dccb6916e212ec5b58b6d03ea0bac08483cb110a27342bc41a996e62d9c41f87930e2a21ea0c9cb670e2a387417988351a3d05a60fd81e3040504ee56c8949159e05a209bc1c9105e06e2062cda3063102065b88b690cf2028c394405f86ca2dcc4498b6900be02045b884bb16da2d9c5b9879301761ab45b7830903422c4c527840908e627ec4fe8b630962217c31d82cd0b521b544bf81370ec502065b3805f16d620f45b483d316da0d945b988930f261ab45b7846316260f440408a6d05522d8c296839713f618ea040cb6716e61e4c59a88ef066a12ca02fc36516e6224c5b38b71010203145b58aeb00be216c38a82af107a064c1be405f96da017c4ed8b67017616bc42f8b69010200fc5b883c90dfa03145b584bb06ca2dcc449879310ee06a40d08b1311562ab438787e5027506a61c18b6e8327195c40c405f83522d8c05a8b69010200fc5b883c90dfa29240918f3900be3e245b680c516d6158477b84bb1e1a0d945b9889316ce1e4c05d887706a207445988b2b0326068408888ab0d8e25ac4b4896d12de280c38281eb03de1dcc11682fc83273a9c5b38b6903f2387405d8da31a3e19443cf8b030aee05ac4bc8ebb14b22d8c5b2803f16e212ec5b78f9f072a130c34a81f7050a089c0fd8a8f132e1edc55d850d02a20a4c0c941d196e202041578b6d16e62d9c41e836f148d06a658d8b7280bf2db4040836516e6224c5b3846316de0e0c5b6808106ca2dcc4498b6708c62dbc5b48b7116ca2d8c07f82af088e00fc220812307920d9414f829b00ca017c14984fd043903165b4803f05e22dc2040cb6916e212ec5b6836516e6224c5b3879301761c5441e81ff0102216c58b88cf10fe28fc4d181a881032d9c38a8b73116603147c48f0d1d4e2d9c5b481f91c3a02ec6d18d91044615d40df879f160615dc5b681ff0ac20b1477b816b05fe3ce44bc8b7315d61c5475d836511261e4c5b18d1f016a0bcc1a887e712821edc4cb81d102221d1413d896b12da25bc5988b2b12c2158c0408f1683a33a9c5b48b6f1f3e0e540e842ff96362dca162c1ff018a0d941bc82a996e22da425d880d05ce0d8415d82c514f20cca0ffcb6916e212ec5b5880d018a0d941b082bb058a0ccc03e889a818b2d9c41e80bb0e2a2da45b884bb16da0d945b988930f26118c5b783fb018a07fc42d8b17119e21fc45b8a3f0962268c4f9874e83ff2d9c5b9871511662d9c5b48b6516da03145b8836516e6224c2318b6f09762d8c17f8b7116d22d9c1b283fb0dbe20f438a84bb06f20bc4173880d06e626fc1ae8361117e07942c4807d08aa11f426340c596ce02ec1b28b7311260dfc79c8b6d08c63e7c36f8da31b22088c2ba81bf107a1c5475d8f0d16e22da40fc8ea71c3a2dac77c82f100820c9445f8873063e2cc45958a050eda1dac2bd81ff018a0d7c3cf834d160619fc52c816b15761edc4cb868d0552258478b87770fce0bcc4598d1e87072da45b884c516e6130c38c88b286ff2d9c5b98793166a23bc1bf83358c8a22ea015c7151b22368c55e8d1f143a19840bc802a85ff1b7c5b3883d0e2a2dac57d8b690bda198417f833500821b6417542ff96d617b45b3883d0e2a07d456482eb05fe18521bac99b0f1109965998264855b07dc156405780ae2db21b2cb6716d20d944a58b6310be0dd43618b7286eb0f2410083ae855b0ab4142436f96e61b2432b861486cf1c844c7436596362dca1adcb670e2a20f403083ae85b72da446082db053d0d660b98acf0eed0d562d888f68677246c19d43518c1a273c0b243118f160c4219ecb6d13960e3219dc8930f510cd62e68a2303e90cce5b48b71058a055a198c2bb07bd0cb65b884b709a216f2192c83d0dbe26a450288be8643274c2d78a8b11562a34479431f94ea1dbc39a42ff8cda1b62024c9d70b5e1a8c43788a10c7201220dac1b516e1012617f804902710c763018b170f710c666c8886285e737cc5b282f3124d0c5e55e826c8607281c6d186190aea1702180cb6313ae2cb217ac85707390bce3288da31b2215d455e85c085cb297c46d864e85b318c417e42d1862e2dc20ffcb73162e07fa165cb710d2e2da20a2c705028906d626c81b4854b1edc15242c79d762c9412442b796ce216c5b9879d16e2) (ReplayFast.packedGroup 6 0x2dcc59a8b6907920a4c48d80b509d218cc27589bd09f221342d041098036009c16d40df96ca051c00d88c901bd03960a8871281ab2dcc5b6891b162619f2011c01b0f260a4c0ef819300460b0a04ec01b16e6003c3c981df13922c4c59a818506622dac28f81930046006c1498a9300fe048c382400f803627241f08b731626246c05a8b351466163c1d6840913fa27ec29987f70e8e003c32384bd0e2a134c26f83310e1a222428e8b6b040a014417b885513d20a3406187d908ea0b0c0f4811f013a13ec24c82c901460bb2046cb7316da246c59a80dd097a102404684a88197052400989fb0c8e1c32046cb73166a1e7442d807a80b72db45b9805b16ca1e7405d808d16c60ee44e9885d01c902365b4801b079200fc5248293030202d44f781c71065016e00d805b03b2076c5b98b690c0e048c01f896680b703540a8801b00160234065805a81ab2dbc5358b6880b71c4c02d40cb80360a4c0c0819302a212f41e781c7036e1b5c5b7803302f9023600d800b106d020e5b98b35006d016e0998b6a806f04245b9401b96d22db4002800316ce13145b9891b0c6227c458983f3166a03344be848d142a22ac00d818104c5006e5b3800900362da45b68005000604cc5b5808d0196183c5b28147075a077c5b98b13123627c459a85910a660f04262803d072211d410b80830e0a079401b802f0012006c5b18b6d13a6000c0028b6916ce0ddc02d85ff06420d143028b6b032d02365b680030c1e2d94002813316d600241d681df16e62c4c48d89f1166a164429985c515c22da41e087a70f4a18cc132801b098a067c06a88a9007a0e4427688f90bc211d4046419f96da000c00283ad16e618c41c2408d909e085c48c83f7011a25120cacb69098a2d8c4eb800316ce0f2401f863f063606545b484c500060f2401f831b065e1b245b5891116c62d9c31f8b3509ba275c1fd84db0b5e217c38a891f131e088411d88c7132206342888482832b2dbc19784dd16c616bc42f8715155a08ec0c081bd1065064e5248002830f052407d40c3897a054406187d882fb000c5b384090ae62dcc0ed8b3516da2c4c48d88cd102502fe25e81510526231440e86cd006602fc5b181b70e2a1a9442f835482f315a4108853303be163a0a9cadb16e504965b483c903ca00d42af410b92362dca084c91b07b5041e0c3822882031c540f587af0b4e0dd412e40e596ca2db448d86030621038e004801a81bf048c0f2409f8c3e027a049c85b0ffe024c3d540dd96e602ec17740cd96e624a43d3859c81930fb4066400b8016002205dcb1716d902be07b8da30aea0c5a056cb6b05be1dd204fcddd0aea041a04dc7150fe1024e58b8b6c80fb02d44f7406380c61942035cabd00c7219468f40298136027a001c0090005002e05d8b66801300240058b6b16e609845758b67000a2db45b98b130c5618bc17e83f28017002c0318b6300522d9a031c0090c4a2d9a005cb67001218ac5b980050c5e0bf45b482e7032608045b68b131156196412f836305f614b41678a8b0bc2002c19b85a7019100260048b6680172da45b884bb000a2a2c5b688ab097100265b88b6916da001441f8b7316261e4c004813312122bac53281a106d62cac59889fb13fa12ec38386ef0b7a12c4031800b147a00a422e847108da113c15b837d05d2081442984150dd21d842d681950125002e5b6800516e600244848b6916261e4c575836b0dde06844fe82b716ca34245b6800516e600240998b711212064c5b48b130f262bac1b586ef1b46002c29b8a07034227f406f806b056e1ac470e8b0301a220fc25d870706fa214c6f98ea71dee3e745328b3116563e242f685611e720374410897900fa2db40028109079a270c412407d8d2a07dc142822703f62a3c4cb8f0d0f6d01ae5b9800916da00145b48b71026612ec484819316261e4c575836b0e0e1bbc25880630bda20fc45583c105ce03941db8329089e0de41b0810b0702112c33c8153029602bc2bc86590d25018e5b68909000a2c4c5b180e3143a2112004c00916d600a45b680df16c6276c5b48b6b07822dc400284bb05ce2a2c2d786d300c500a60c98b69078200145b68b71076e0d8c23184bb05ce0fec2de845d089d00260048b6b16d20b9c5b884bb16da037c5b189db078200140358b6b16d20b9c5b884bb16e6001406f8b6307662db44ed83c10f262c4c455840915161c942f085af02421b4c595802880d71b5c38385bd09ba217c0bc85af024900260028b7316d61e4c5b6819316d20f045b883b706c6118c54582e709762c4c45580090b4e16b405686c30ea6067a004cb7316d61e4c5b6800503262da41e08b71076e0d8c23180090e2a15d406f8a8b1a12281c6d182e709763e241b08f0d01ca3e7477c8b13107e3ce429b851b00d612a433c8d911c3a10fc43f86c31176185c0be81011a3e1ac44298861165626b40d383f9039e25e40648659139615e41e6807d0d2a112c0fb8371050a3c8c15240ad83262da41e08b71076e0d8c0728b6d080e15e405640c996d20b9c5b884bb07822db400280df11560692035c0df000a2a2c0c98b6907822dc41db836301ca2db445584070af219640568a03041100265b482e716e212ec0c983c1076e0d841b180e5000a2db458980df115600241658b3d01921cac0358659034b23a436987c11205)))) (q (q (ReplayFast.packedGroup 6 0x13ec0f680b1105617fc5b14019930a15140ac800b0486007400c88470a66053c1fd84bb167610145b784fb03b62cf4455826308061b8456981bb02f5027e0058143028223942998846813b169c4c140939bba027a003c0f703f2347a000c00101521bbc5b4400181522dc4000852309762da2000c35d0002000c5b6862d000e024c0658b6881272dac26e87f101262d9a003cb71015216f425d8b6880030d745b5809d06ba2dac4d38b6d01520004316800716e21b5c5b3847703de04cc2fa81671456043c5b7846b16d2136c06582831452096c0bb8597108626c44058175141207ac3c18414813b001404e8b66800f2da45b6835d16d6028c05d89a70c5a00040c985b50be218042c7823b0792017c0d8896f12da25a418987fd16de02a41968b710436029c0768b670c1e28ac1ee816507ca043c42d8b6f0f5e233c04987950202169c3f881630e06266c2588b7f08f6130400380ce81db02a438c815681472dc405d835d16d62db4051862d0e2e16b407680fd01f22da415781ef019628a43d7887300e628a43d78b6d035a041c5b6885703a6305c3b08a8511aa1f4a083c86b0eca1c0c3af81eb152223542e381070b9d03b65b483c90b5a028c1ae8b6b0e2e2dc405d8b6d047618b41578b670bea216c02f87650f5603b440489ec8437086c5b6423f813a00120fccb6710ba07e437f81c6847708044ee8b6706561baa057cd91015d089e113828480bf18344d083b08013017c004406b80d62dca117c43f16e501ee03d8b7280f301e45b9404980922dca06ac0d516e5024e0498b7280e701cc5b940bb81762dca031c06316e508b619d8b7284530c745b9422585b22dca110c28916e507f60fe8b72843b09645b9412f825e2dca10bc29516e508461c58b72840f1c045b940d981b22dca101c45316e507fe1038b72822304445b941f9860a2dca0fac9f516e507be45b8b7283c71b445b941d989422dca0e8c23f16e507362478b7280c301845b940ab81562dca0e3c86516e506e63c78b72836f2b0c5b941b1931a2dca0d4c46116e5069e2be8b72834b10fc5b9419f874a2dca0cbc36916e5065619c8b7283270db45b9419186fa2dca0c4cb0716e5061e4908b72830b27ec5b9417d95ba2dca0b6c26116e5056e4918b7282932c3c5b941458f4e2dca09cc9f116e5047e5708b72821f2cac5b9410d96622dca084cc2d16e503ce4fe8b7281bf1e945b940cd844602dc09383ed04d615b2065c9db09960d42062c777011d02fe5b987a7122e1d12047c08f16d901ae5b3893100d5029632a892505ca2c9c13889991f3a19741ca82ac813b2db40998002811f3c342b08ad6811b0cf4219408b96c6217c54e408193d615a203dc7011b4638745b380af04da347c42f806a80f3364407b8ddd1b462af430f8a13021a0312039cb670f3a216c112406580be0022024cb6316da0a54285403d824a07a201cc63316cd00de0ec81cc803718cc5b3400f96ce2da42628039006e2dbc00784090a09003e00d805f149200e45b483c9007a003c0ef8b730f3a2d940338533006e2dbc23a8b3501be023404b85fd046e056c41b81e8801f00dc5b7803900362da41e4803d00be13145248b73166a003c5b1885f0c7e037c3868823081203742c68b650a66181c03340378092019401c801b16d20f2401e805f1492037c5b98b35009206445b281df00ce14cc01b8b6c80cb0eb45b6405b80be110416140498036017c1498b69079200e401e8a4916e6003c5b1885f017e048c38a851303be1e745b28a9302fa20dc03f82b9028a079201cc06516e62cd402d800f16c6217c31f801b00e6104401c8b6f0eaa0122039c01b0526019415780a505d22da401f83c901be2dcc0078b6310be18fc54e86a70cce03cc045807f154a06542944065801e2d8c04680650bfe2db2032c05b001e2d8c42f863f0602275c032836716e62cd40398065001e2d8c02d85af10be143c38f8709151a0d045b6407380e6231c241407396c616bc4eb88eb11ce062409c406589ba1fda01cc7a5011d003e0078b7280670544149803908ea05e2018c245010a05e2011c29316d200fc4f7816c801f12f406f803316da003c011801b00f2006c5b48123053d003e011801b166a00c403c84bd162601940188b1300e604cc06f84bd001d01961258877055e048c174870513ea0524066403396ca216c0198b3501760bbc3ce80ca80672dbc261879d10b62cd403d40318046006c5b78b69024601e414f40239636006c0a884bd052601cc59a80b501be023404b805b00ca0424011840901520fec2b980dd0e0a2dbc01986a50062103c0db85b10e2a1dc43b0875f02c6081411985450a3e094407d81930585008e00d83a302120202007c00f013a061c01141098036037c05a80730746019414981db00fe00e45248a9280cb054425e8b3516ca1e7405d82ef0b1e1024299878f0146019425e84090e0a12a2032c065068d01ce59a80df02121e7405d82ef0b1e043c204853300e504265b2801b16d60a4c0448b1b0de9037e5b9891b16d9023604683fc81ab077c3ce87e8811b2dcc5b6891b003602345b280d516de037c0848b6b14e22b9c20a897108fa292408f89bd0115037e04680d516de2dcc06f808d01aa2dbc5b288c90036048c27d40df96362d9400d80b50526064c06f807f00f22a4c1d18038823f) (q (ReplayFast.packedGroup 6 0x11e40d98268805f14e4123402d8aea377470e806b0a4100966c882231b4615d40df81410b7a1374015401d803a1fd432183d705620624073400f801e080c5b2400f80062dac032802503be00b4007814b0886000c5b58b69101a04f2016c04d00062dc40778274804b210c40b80390afd003e0018b6d02161c545b5852f0112205c007814f0486009417c80a700ca20a40bc81df089a028c323402596d62dc45b783fb0a5e003c02c8b68801f003c38a8817007201ca007c0030836003c6d180251a3e09cc2ba8105005e364455e816f16da042c13c8b6b0a5e3be45b889ad0546019403c85b9008a058c01d82f916d212ec17383d310da00b41a780c1010e07a2022cea7128100ee00785751be6368c0128d1f005e364455e80651bba2bb420d807916d614bc01d8a7d1c3900ee0018b6f1f123c345b68ef916e2011414580f9008e3c5c01d8b2712ae03c444580511d76182a023cea702e5011677c8b6b0f6e01544ab81730456033c752403b9e1a3c5c5b682b301f100be0018b6b0a5e0224017806500e100be1018b64804b000c5b58817078a00945b582e716d1009643686cb004a077c14b40258006205c5b88715053218fc03783c50a5e022454f809900ea0aec0f688c5080604ac26e8b6d0b5e1544110400f96d22db40078b6506562dc447086ee8037000c25d8b6b101a0092007c00f01be2db400d8b63028a275c31f8a8d102e042c4da800316c618fc333808a804b068c001401b800600ec007832b005e2dbc5b689cf0216058400d8b6b16e202c415e81df004e26ac0128b6f1356136c5b582e105aa063c24b4025843a0094456835d0d9d00ee0018b7100362dac01d8274805f000c00d8b6b07a6022415e800f01be051419581df102e2a345b6810b05f218c4112881b0f66076405a853305d20c1c1c48387069e021c1cd82d303d2013c1d381188037003c06f8145102e2db400d8904804b000c0b082bd0656077c44e861d01aa025404f81e4801f2dc425d8b6d11c21b5a002c14b080e226a001cb6716d206945b1823f16d60f040178003102e0eda001c005000604e45b682f916e204a406d80450216003c3198083014e18c45468047023e073401288430e2a287c1cc8136808b08fc5b581a516c600bc5b483c1076d00be11f8b6b06ba03f45b881a516c60114071802f102e053420980e8829b03f45b884d902ce2da2017c00516da22ac17c8a8b000604e4316823f16d60fcc02280e3005e198438a88430392293408f815301b605341cc873d0e7e272c1c687c10ae1053611f8b6b008a038c01780030e2a210c5b888730b360bc2017c35d06c203f45b88b690e0a00bc0da4045847e2dac1b080fd16d206945b1804502fe0532022cb71047e2dac1b0835d167a03f426d800515162db4455800302720be431683f3034a2d8c33088430e2a072452686f70e822d94439859b146e0a844d58045110107265b6800505f2000c54581011156047c0a98a0f142e128c557873681fb0014001813916da0be445585e116ce072408480fd14321e4207ecb69039e06945b18b6d01fa2dac1e083b6839f2db400288ab00062d9c0e48145151604e417c810b0c6223e40fa41c9800a2db4455800305f22da407e8b6b078206945b18139075a07241f9862d076d05760ae83f900a900be0d28b6316e200bc5b441cb96ce210c38a819082bf25240af408796d6021c1cf41c9800a000c09c8b6d05f228642f0402f831600ba0e2c127016e04fc0d28d1e8387099c5b941bb89222dca0dcc28f16e506be4a98b72835b22e45b941a995462dca0bbc7e714b23c340bb80a880af2b2c02b407780ee0e1a0d0cb6b1dee250407d40c5818a2daa054cf0d0151057e0d78162828337745b28df30836050203bc07708a902a605482350f6d015e0af80568327286c34c81cb01cd05de6ee826d0fce006412b817683131b140fd40fb83122db2031c573113621440e2404b85f208fc0d080fb00e100f638a8da3020a24b4031400b847e01fc042813316e212ec3778407080a15cc59e80b116c6002c025803c82d33e244cc865d02d2039a04eca8b013901ee2ba807a8313158458840bd82ea2a5c05e417596da3c340ba407182a20a4c2c58276805300a403840678be61434033417d839e28b441040c59dee03120bdc9970d1a03e202bcf1700ad05de4a480a882eb07240f8856112c9059e25d85bc81f33e245b78f9f072a03e20b1cef91e1a073a035cd910e2a01aa0accb651be61e620a0c7790281050e5b5835d01590506509857515d904ee7ce84711f3d04de39b89b1144a1eca083c17d0312163a080c6ed14aa1ad440a40fd800a000c0998b6681db25e407640f98d2a03e2076c69501d903e613f80e681db0a1c07340eb930a276c114402583ba078401240e7844e07da070c0e701c203ac306874e81af0d6c5b940cf861e000a05ec137049102a606b8b6c814f03cc4be40a3830a10ba037c8bb16e500761ac822a803304ec0eb40138792022410f400b802622ac17c86ef102e1014203872d079215940378b65012e002c0ac801903b613ec1198b3d0dc2070c2014013930a004c5b288ab130a0be4037800b03be0072009c0dd002606a40c2863a801705640058243134a028c2ca401d84a20072051cb6b00321bba00ec4bb0016053c4c2859d0b1e083c0dc80bd05ba) (ReplayFast.packedGroup 6 0x2d9c0068b6b16c6347c05a802700222db470e804b1b22081c00a80af02b22cf4201830b0156216c0e5835303da18ac0dd401596d20254001800916ce010c0068b6b16c602d470e8d1f027e02dc0258d91040e032477c83ed16060fe40b18b6d00320f1406584bb05ce0054116887710da368c026800f0006010c5b3800d16d60f14173886d16c602d40b283e516da08b400a83dd01960a3400c8f9d1f3e0fec45582f903fe044419681670f82025c4bd89eb08da04ec4c98562809b013401680bb10b61ffc04d84590fae173c2c2825d113e17ec3d7404d811a01940398f0d16da2b6411580a91e2e265c15a819312c23c944c08ea70415012e004800d00ea2daa00cc71516cd00365b4809500a2387400681c5160500365b6800316ce003405a8b6310be16bc10081090e921c54332856a801b003c021800900062d9c0258ef7001a0064084825f00222db41bc899d16de0a3425d83fb02ce0cb426b804d07ba27ac01b880d03c901360d28b628097026404a8e1d00a237cc2a3823112be012c6c8820702b20fe40328009012a2d9c039817d00a238746c8820702b200640848b6d01f626744cb8b6f1f3e0ad40c9808f045600b40348da280970264021800f00e6023404a80031c3a01446f985470462257c1e48019134e0a4c53884c5007e012c0ac83f902fa020c5b78f9f028e130c0c5809f16ce18940218b67001e000c42f84c501062dbc261818b0e46051c00c8109032202b40b688410cd601340d740ad80062d9c42f85af16da19943a4409f96c602d40b6884113de2db407d8415132e25bc15a81931482031475387e681072d9c00c813316d9012e5b3801900962d9c535803c80972dbc0998b6c8033026404a8b6700a237cc2a3801900962da4004800316ce02540288b6d0032002c6d1826f024e2614065811112d6095404b82f911561f0438a80751dee12f47c480ad0106387401e8f9d16060564064804e80972dbc7cf83cf1b4609bc093804b01a2027c70e803d02b1012e5818e1c80172d9c4c28109001611ac025401980062d9c04a8b6d130a3e240288d910e2a088c05b8127003222ac17c8e1d040e2c0c0ac80c916d212ec065825502221f0404b897112d6020c7ce80ad00c23bdc00282e70d06004a056c06500062d9c4b588ab15161c540878fb316160fd42408a030ac6152420f86ee81070fec03481670ac611c423681aa8033014404a8073011a00245b38b6f1b22088c05b812716da158470e8207160605640648b25010605ec07d8b69003201a46d1802c8157136c59e840280a32d9c38a8050814f1c545b3405196da014426e8a8b16de0fec0b38b6880a301445b3885b03de00045b7806916d101465b3800f0fe2216c3ff81ef01d62d8c0288b68813f00247c48075072a3bdc030409d8c0606c204cc41b008502560048ddc811b3aec032c1a500c9022e0a1800280a715540294087828a0c32041cf0d017901e6001840904a2204c2b9404b8096010a027c3f9009d01965b1800f0006293c5b4406187f2013a02cc9970091013e039817d01f603b2024c073009d00065b3832b0002175c030818501e6220a000c0430006003c0248b6b00c20f140c2800101e62dc402c800d00ca0c2c0f68b6d0f6a067a032c06101e62d9c09880650b5a2db4300819e8003000c00080ac80eb000c072804280c3000c007804916d60f145b380bb00ea0fcc31680d7001e010c0018b6700922dac05d807507e618b41e2808916da056c0c386ff075e0afc030407596da2d9c19580bb0106000c02181a916ce0434087804916d62dc405d807516c602d4455802700f21bdc38a8a8b07421e540468a4c8107175c094891d020501e600780431156004405d8b3d0cb2100c0ff87d500f101d60d4826a8093003c03a8b6716e2020c26e8049010e1c545b34087919e01445b440818102010a041c6f716e22db4545832702ce2da203cc4dd14ed01d65b38b6d04b621a403a818501e61bfc441819080eb2da45b688ab00d20842039c00f1e7101be0968af2801f003c5b3405f957a02ac68f405980be08ea026c0030cae19bc2b54047881204e44ad84ae808701345b5804716ce010c5b18b7100b22da2032c18501e9016638a8b65119e003c028c0030976074405a80bb02ca21dc0f780e10339010e0288b6716ca216c05d832b013a1bac315862f1056010c1278b6880a32da40348b6e809f2db4047813302d101365b88b65009a2d9c195885b0e2a2472026c04716c62d9c0268b690006003c05a8b6d0cb21c6c086810f078a2d9419580bb02ca12ec1738015045a216c37888770f161e5412e82f5113e03843b785cf09ea21b2026c003009a2dbc0238b6316ce02d45b683c516ca0cac05d83fb16d20d440ab824f09760b9c11684b10e32233c3f8885b0f561e2c43681eb08b21d32026c003008e2d8c5b380b503fa013a00ac00301620132008c0030022005444c404f96da2d9419580bb10b61e6c37b809d02aa013c2d6819703ce20ac0dc818310b207ac46c81990c79013e0018a8b16da14d45b48351045a0634088404d8006003c006893e808f2d9c5b2885d038e1c6c38e8b6510ba0cac05d8b6d13b605c430185a5025d00e668f8650801f2db40238039001e205c48281a6808f205c38a80d8808b3aec7538aca8077000c59d87150a1a0d5c23a88430ed2))) (q (q (ReplayFast.packedGroup 6 0x7200cc0fb02f5000604a801b00e62d9c00c81df000e002c42d8205002e000417c88ab1f12001477b8e1d1b4609bc00780c9001a0fb458183f902fa25e400e80430006002400d8b3b12de2d8c05a8985097a0d1c00f84050e0a000c2818022803f00240018b63016a0a4c0a887d9018600a43e085850c1a047200ec009011a01cc0328b67003600b456c822b02ba265c024401996ce006c0058c21002a0be44c280a30b3a03cc14e400b80e60254001801b000e005c005896f1f12001477b8e1d1b4609bc00780c9001a0fb458183f902fa25e44c2801d03be006429985e911e10066021800900e62d9c00d80031dee019c00c8055132e012200ecb670e2a005448e400b80362d9c00b8007002a036c17c88ab130a1c54005832b0dee242c0db810704ba272c3b7883880170194039809516ce006c0018009008602340038715002e3e240028ef71c3a368c137800b001e032400683ed16060fe40be8979002a1584016822b014a24740e5865703be083459d8ea70685006604687771d4e1f9a00bc09500e6006c0038f89000a3bdc70e8da304de002c00780c9001a0fb458183f902fa25e4039808d00362d9c5b48ea714821f9c3bb8055132e0122000c09500ca000c00d807300122d9c046800715160be44558f89000a3bdc70e8da304de002c00780c9001a0fb458183f902fa25e400a8561130a276c2d7885f077a23a40008b691d4e290444b83c90fce1bf43bb803f014a00b4565400b80062d9c005811b026a2d8c4ed86250241002e04a8073003601945b380030012010c005806d12e2021400f80071b4609f400a800d051a001477b8e1d0ac226147c48f0d002e2c0c06883f9058e03ec4bc89970032006c00180051dee001c005897100da261400e88ab05f2044420c860d16c621d405a8205022a16c45b3801b000600240218b63016a0be47868085003e00542b0898516d20f2438a8033008900760328095003601cc0028ef7001a3874003800b12e2005c58183f901f63c342b08da304fa0344163817a80332dbc7ce88ab05f2044420c85850c1a2d8c03e8875016a0b0400c8049022608ac1df80330059005e04a8da304de049c1f6801d0071002e00180430036025412280071b4609f4137800d000a3bdc70e8f89004e11f404b8b631a3a276c328825507da2dbc7cf83950031001e04a801b002e002c5b783951f3e00340028ef71c3a3e241e78d91044602dc1c78019024e0fb410b8006804f108c001401980362c0c068804e802f002c7cf8b6f001a001477b8e1d1a3e025400d813f016e0e3c1ca8f89079e364400c82310b720182005c00b1f3a01a45b4400b812a023400d800b1b22088c05b838f001a001477b8e1d130a3e2475387e7019a2c0c0688027006201843bb80170f7d00c6046801b0fce001477b8e1d1f12009c0378060804f02545b3801b00e63bdc2b089851e1a03340b58b0312f2068402c400b8036010c004800305f226141498151097a06045b483c9001620cc01f80310775007600d89db0139003e01e8b66801b003468f822e801b025400d800316ce002470e8985001a00745b3832b001d00760ac86510302005400e8b6f05f208bc5b18b69121e20cc03c81bd109100761e78650801f005442d80a7123900365b3805b0656005438a885b12390016006800516e10036004809500ea3874006808f02b1003600d8b71001a002400d809500862d9c19580bb16e2387403a898513c2037449984090b0a1f44301807d1a3e2dbc05784db123a10c445e40058006003c00d807716c602d45b48005002a009c02e8b67003607b400e81c3017d0176009828112e218340454027811a0254004806500e62d9c00d807716c62da40138da31e1a158470e80751b22088c05b838f1a3e006411885b9058e2c94421805d005a075c07d817a804f000c007801b0086001405a8027130a02c415e80130502018c4b8860d115a022c20681950b9e2dbc04b854503a901de04180768117006c4c28110810700145b440778006006c4ed898500ee2da425d80830aba004c4b8811081072dbc5b383fb09761c1c421885f032101de3128b66803b2d9c00d898505f220ac0e183f28037006c5b181a48037010c00d808b003a13ea00dc04316d6009c00d808b03ca00760018b6b16e20f145b48035115d006e004804300062dac04483c516e20a342978b3b080e00dc0a580770006010c0048b6b0a5e00dc5b8809b008602645b38009012a01cc046801b15162db417c8ef9010638745b58075011e05646d1826f024e2c0c0168ad902ba2c946f9854701a20914445815f132e0ad478681f302021b9400e8ea71595026e0028b6880ef2dbc07f8b6909760b9c1a5832300ed023e6c882068037010c5b8801b16d1017e5b38d9100bd020e5b3871506562dc400a885b123901f602187d10bf6000202ecb67065600544a6405b812a364407b81591c3901460a48608808b010c004808d00e602545b380651b4609bc2ba803d00d605bc0498d9100f60fe43db8e1d019205f44cb82b51516094c1ca82d70e16034c016835715b2011400e404d8012000c0218b67007e0a4c1e4883700fa077c19f404b8006010c01f8293079220cc02e805a8033025409f80b701ee0fb45818e1c80232d9c008885f0032071a00acb670022217c00c81c68023003c00180950086) (ReplayFast.packedGroup 5 0x6b2006cb6700360004021800300122da425d83c916da04cc5b7800509b605841fd8913085610ec21b85d308f1001600d800116ce2db45b484bb02662dbc1fd85bd012a001c0328073001200045b3801b16da26140068da304fa09bc00a80a1024e15d4007800501a22da425d8ea702662dbc1fd8f9f0ac23c3426b801700322d9c00d800100860024001828d16d20f245b6813316de135c27e84bb00160fec297880d137e269401b81e503d2004c428806d08de11a411b40199dee00940d0816b132e0ad413882150059005e003800100860254004808d003601940398b6700062db44c28015014237cc006800f1b22088c50887791d4e15d40028a591b4609f4137812701a22da438a81331f3e1584786828d03be041c2d9858f1c3a01ac016807b141a28140a4823915da2b640bb8997056a09c402b82151d9e3b441a682f1120220e445f400f8012010c001800116ce006c003806516d212ec1e4801500162db40998b6f130a01d45388123028e1c14026803f03ca012c37e8415094e077c4b7858f112e0b444aa8090801b010c0048003000201fc0068071088a0aba006cb6700360004007800700060254046801b00ca01cc004800100862d9c5b68985002a02846f98d91044628443bc8ea70aea001452c8da304fa09bc09380d103b62da438a84bb0792002c0998f9f16de1584786828d09ae387403d806b005a08e43f38aed02ee265c15a800c801f2da425d8b6d02662dbc1fd85bc801b09c402b82150a5e00ea005cb6700360004021800900062db40998b6f07f60a342f9848716d23a9c52483c909760b8c273855f0182152401a802f01660d2423f89e309ba136c26b8291002a002c00d8009011a01cc0008b67000e045c33f8575000a29640ba8b6d130a02846c88223142204cc7cf85611e1a214477b802b157605043db87e7132e031415a8192801713ec005807f0101002e003808d0006010c000801b012a00245b3806500e617cc5b48ea7022e19fc5248b6d02662dbc1fd848709760b8c2a480b308fe136c00a8575000a29640ba8d91044628444c280a11be61de405b83ed0e2a368c14680c1005e0d244f1829104820f242af803500423e7c786812509f6052c10c8e1d00f600b477b819b0555001e00089a7003500065b68000800b2d9c04c8009012a1c546c88223016e28441f68da30fd6024c3bc805f1be500065b8809500e6006c0028ef71c3a001c6d1826f001e032400683ed16060fe40be80190006006c0028985002e25bc0008533001617a4478400b812a006c5b38073000e002c42d8f89000a3bdc70e8da304de003c064800d07da2c0c1fc817d12f2)) (q (ReplayFast.packedGroup 3 0x19404a808d000e000400d807316ce3c345b685611c3a364411180b7011e0fb45818985002202840ac80c9058e1c540998f9f03e6014442f808700a6077c75387e7001a006c001800916ce0004021800716d212ec1e48b6d02662dbc00284db02c2109c0058985011214bc178880d137e08244d2804100262a4c063884f085606b44ca400d8342265c15a8695001a151415680150426286c4b6896903c6031441c8ecf12023b4200acb67000e006c021800300022da425d83c916da2614050813316de00140b0828d0a8a150c4ca858509fa011c04b81c10479003e5b182bd01fe2da442180d9079213f405c85f10b2e) (ReplayFast.packedGroup 1 0xb7100022d9c00d8b6d02662dbc1fd800509b6109400d80430006001c5b38001000a2db40998b6f130a0a340088715001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000090000000a0002000000004040020084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000090000000a0002000000004040020084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000090000000a0002000000004040020084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 101, 114, 122, 157, 173, 175, 204, 207, 234] 0x400000090000000a0002000000004040020084004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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

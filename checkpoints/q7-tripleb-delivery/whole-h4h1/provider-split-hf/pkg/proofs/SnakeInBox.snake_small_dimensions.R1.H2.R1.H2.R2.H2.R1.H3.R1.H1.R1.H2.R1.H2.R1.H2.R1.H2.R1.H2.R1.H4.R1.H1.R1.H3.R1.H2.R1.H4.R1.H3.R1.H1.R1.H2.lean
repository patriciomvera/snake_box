import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xced96242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x103e00260)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5702e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdcdb224a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20238440861)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1cc2a835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c416)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758723e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c428831) (leaf 0x1458da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c4f897)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114621440)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd259d338)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x19626c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdfdb824c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11161b434)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbbd702de)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12c8a8)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd9dac248)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe16c2784b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12266)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcad8e240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda1341680d)) (.fork (leaf 0x12622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1308b0)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762726c)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0xda19431845) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1941a825)) (.fork (leaf 0x11e23445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0xd219c23827) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12689c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc33863)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619430)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8d6a236)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xfa1d42a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf15db256)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd7da8248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde19c27847)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120810)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61d439863) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2dc578a7)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x115623444)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233464851)) (.fork (leaf 0xda1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x3343684f09c1362484501a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd45a1246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a264)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3585b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c437869) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbdd742e6)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x85)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14266)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121892)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x18624c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x102dfe260)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31843) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728e3)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1298a2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122814)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda19416825)) (.fork (leaf 0x19226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x131832)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xde1a433847) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc32863)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21d42a835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf05d9256)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x124818)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xea1942a845)) (.fork (leaf 0x11518d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d418)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xff5f725e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec4e89b)) (leaf 0x114195)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11a804)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x123816)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10760740c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c436)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc33857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf45e1258)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12589a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x19e27c4780f) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613266)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b435863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcbd9031e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d40e815)) (.fork (leaf 0x18622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61dc39833) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xea19431825) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb1d5c2b6)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde19c17827)) (.fork (leaf 0x13623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04406)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1bc33847) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1021e434839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc758af)) (.fork (leaf 0xde19c2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xea19422825) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb9d6c236)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xda1942682d) (leaf 0x142854))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd8daa248)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x19e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1338b6)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x20220438841) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61d439833) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1368bc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb5d64234)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd55a3246)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722d41c835)) (.fork (leaf 0x19a2744888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10960b414)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc658523e)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12f8ae)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x114a27)) (.fork (leaf 0x1021c437831) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12781e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ba3544e895)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d88a)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b124a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x14224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcdd94242)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1035ff260)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c738c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1378be)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61cc29833) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x129822)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcf597242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x15226444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x103e003fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1bc34867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5b036)) (.fork (leaf 0xfe1dc2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb2362)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd219c32863)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1348b8)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xda19426845)) (.fork (leaf 0x11318d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10a60d264)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758730c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3785f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe24e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee35c5b897)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca19431845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb355f2bc)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439865) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1622b41882d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x111e1c268)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbc5712e0)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc60881)) (.fork (leaf 0xf21dc39857) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf3de0258)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12581a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ce12422)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x14622c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x101dfc260)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc39853) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11762744c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xea19431845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd159b244)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13623445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x105e04262)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1bc33863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdedb624c)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a268)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1b432845) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xea1942a835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf1ddc256)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133836)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433829) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13683c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233448851)) (.fork (leaf 0xea1a432845) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5563234)) (leaf 0x10f19b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd4da2246)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10960b264)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12f82e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021c437851) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de33c5788f)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x113e2026a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d80a)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10de14426)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcd593242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x18628c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x102dfe3fa)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec39853) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13783e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xe61ac31823) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe95cb252)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d639471863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1318b2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdd5b3364)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac33863)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110619268)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfa1d432835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf0dda256)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124898)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xbe15c27847)) (.fork (leaf 0x15e27c4888f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc8589310)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc2f83f) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17e2ec4f89b)) (leaf 0x115195)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11562326a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c48851)) (.fork (leaf 0xea1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb4561234)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439865) (leaf 0x159eac292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123896)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1328b4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021c43786d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13583a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1be27c4d897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf4de2258)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21bc3382f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdb5af24a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10d613424)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121812)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x14624c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc31833) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb255d2b8)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd1d9c336)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee19c1b827)) (.fork (leaf 0x19623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11161b268)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba56d236)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd95ab248)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xba16c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10c611266)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x20220430841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x130830)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39833) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec5b8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x116e2626c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6565234)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44888d) (leaf 0x15687c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x109e0c264)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c145) (leaf 0xc6d8623e)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfe5f525e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c434851) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12789e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11462126a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4f01e)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b1360)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c2c857)) (.fork (leaf 0x16224447889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10e615428)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xce595242)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c6a8d3)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a62d26e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11422ddc94f0db2243c47d45b986fe0dec1e6416982d225022dbc72b0b67202c40283d28b430fa4288459187f2163e29e85048b1b21442c64333929a0ef41d3833186620ccc1cd458d90aa0f4a149c2930735162e4ce86fe8b1315042824587903a20841d0432f865e0cb41cd42ff929620c417f8834863b0c7418c839a8b0b0f14191c07501750c86191832107350b9e17382ed0799160e6d78dbe8987130c6114581898630822bfc4c3183d15f62618c1c8af7130c60d446f88de2cea2bcc46f167115de2378b368aeb11bc59a457388de2cca086c10d165915c60868b2a8adf0434594456d821a2c9a2b5c10d164911d623a8b0e8acf11d4586456588ea2c2a2b1c4751611158623a8b068abf002c57f454f89ae2aba2a6c4d71559152e26b8aaa8a7f135c55444f789722a32264c4c914f913ce2648a7a899f133c53744db899e29b2245ca5f09b6122c52844ef89b62932274c93d0cf9138649c85e289bf24e42d043bf877e253226cc9410d52276c35344d386520e6a261cc17000230620b2c16512811306446888f074112d64a382b500aa0af2045c5f70116250a23acb0307b62c12086cb211646042e085867b021a250a085c10b128111c65888987162511be59783df1661104e5788aef13022b22005c00b15ba2bb2005c4df08e2135c55884d51546134c54984c91506130c2378475096a1304209800b1b7a36ec509400b80162882209c413145d13062608a38896b12d4523447588ea295a237c46f14cd130e2618a7488e3135c26a84b90992133c5628ac7156a2abc54f8aa1152e2a3c53e8a6f09b2122c2388a4f14a2292c51f82771479136652f84d914b5137e26b84d509722b6456d8ac909ba2b045578aa1151a2a144bc8a8689bb2b24559897f1569136e26d8a3b07ae28f226dc471147d136631a893e89af2a941ee8aa689ab12e42698a908973135426b84b9091611c45308a6314b6293c5288a4b147e099c51e44d7899e29c226ac4c914fd134e26984cf098629ca269c4c91501133e534800314d5132653b83d914f1130e23784b914c911be23a846f14a911d625a8475148912d626084b5146d130626084c31b7636e450844c38016287a260c413145912e6237848b14a511be23a846f148511d625a8475146912d625a84b91b7236dc50744b98016287225ac4131455122e2378471148111be23a846f146511d623a848b1b6e36d4506448b8016286a23ac413145111c62378a3108e211d46d98db1141111d60058a1688e3104c512446f88de11c46da8db3141511c60058a1888df289c209c93b1445002e49b8a14801300244e8800a881700244e7800a881300244e6800a87c700244e5800a87c300244e0800a800f00244d0800a800b00144b5800687bf00144b4800687bb00144b38006800700144b28006800300044b1800287b700044b0800287b300044af800287af00044ae800287a724f449c8956879b24ec49b8954874324e449e8952873724dc49d89508733002c49a800886ab002c4998008867724b40054339924e002a19bc8df00150c7e3d3800685ff1e9400342fd8f42001a17dc79f000d0be63c3800285ef1e0400142f58efe000a179c77d00150bc63bd800a85d71de400542e98d0e001a171c685000d0b86341800685bf1a0400342dd8cca000a16dc66300050b66330800285a3181c00342cf8c0a001a165c603000d0b1e3008006858b17fc00342c18bfa001a158c5fb000d0a962fc8006851b174c00142898b9a000a143c5cb000d0a162e480068507171c00342818b8a001a13fc5c3000d09f62df800684f716f400342798b76001a13bc58b0005099e2c4800284cb001c2c3800484c3001c2c2800484af001c2c18004848b001c2c080048483001c2bf8004847f001c2be8004847b000c2bd80008477000c2bc80008473000c2bb8000846f000c2ba80008467000c2b980008463000c2b88000845f00242b7800a844300242b6800a840b00242b5800a83d3159c00441e38aca00220eec563001107662af800883ab153c00441b98a9a00220dbc4dd0011061626c800882ff135c004417b87c600220acc3e1001104f61ef8008824f0f74004412587b60022091c289000904861438004823f0a0c002411d8502001208dc27f0009046613e8004822f09ec002411584f20012089c277000904461208000821f08fc00040e984760002072c2390001038e11b800081c308cc00440df8462002206ec22f0011036e093800481b3049400240d78246001205bc121000902c608f8004815f047400240a382360012050c1190009027e08b8004813b0454002409b81c2000204cc0db0001025e06c8000812b028c002409381420012048c09f0009023e04e8004811b026c002406d81320012035c097000901a604a800480cf024c002406381220012030c06d0001017e035800080bb01a4000405b80c6001202cc0610009015e02f800480ab0174002405380b60012028c0590009013e02b8004809b0154002404b80a60012016c051000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2acc55a80ab815625322a5cadd0a95284639e8944941f1514084846e941b2dbc35a8b7094170c442dc835294130fcc1cd49ff80b20f324fcc8ab13f6228a4cec99d14b9152e2a58ae68a3f147c6c149f58a3e36024b5c96b1511259e4b38a9893b704c409984d293af251c01e805b056d274614a829911aa228a418c94b0f2621bc41847dd8fba251a19bc8cb115a0cdc3fe49cf839a26240e849cd81ea036c0e742ef99160bbc64649cb97821c745e14857999e215c668411b928e0ad408d82b693831b0c0c783d3000a0f324ddcbfd09722fea4dccbcf17a22f045e18bb5133e2eb24d7cc8b101a323242ec85d12b51c263848942874b25341d2897d075d269e3b6873a934b09cc22d496f8212116215cc947057a25bc15c49a1866214422dac5b5127d257e45d894890a716cc4af83d282db05b44a0484f86220eaa3b9c3ab135e0e9233ec8d510aa228a2dfc2550a5610da2c9c853109e256a2c7c58f129d157e128846308751536061896f017d13de2a281ea89bb250c0fc81f289af250c2fa85be89ab131c0978496897325143b9893e87ab0f5449f84758bea18ea238c67d129d11be266892686f30f5c2c9410d928e1eb445c87e2815b0df41bc8958801711c44d0846f021a132458f84750a9a13dc00584b909aa135c57f8b0109ba157c5598aef015a2a122afca8d1542157c55a8af1152e18b449f455f955e2a745568ac315aa2b7457444f789ee2af42af841315a115362af84130a9a2b54575800b1601268659e8b4688e32d645ab89a108e22d224d0c4c9163615c42bc8567967a2d12264c5671342152c57584c90a9a2b5a4d0cafd0a962b74573454b89922b4c56884dd099f122c55c44c9891613dc55f448b8a9626844d284c9099e267424549a592d62a2a4d0c9671535267649f8a590b6a296a4c3cc09000e302a4c0cc43000a31124bfcc5112fe31446298299129925fe4a387b118a525e649f8cfb10fa33f2310cd53095e355228fc6211afe147c6be46218c42253a4b9cd9f081636822a7cda7001236a22a6c4f71586153c4b384d5153d13de2a6897312d613da4b9c967153925ae5428081150d25a661b8275186907ae0f58942842b2f0410a8bc292cf2a540458a9692cb321464b8c991916323463f89b518e9258e1e983dd079925864a7890d0da223fa4afc78f0fc52576435886912b5255e28f88e50a1d255638c87170b65254e000829112a3092c1214949915627f4452493b8d4224ea306c60d0b2e164a49ec7ad117222a2186c30d101a251a49dc7bb074d0a1e4a086a305c20a1c1e942d1929620bc5008836858b24fc16282d10c791cb6397872d0bed20be417894a85c3250434f82e10d451cbe39787330b6524e61878305079924d64a087750cf21a7a41dc9431076021c1e64865999e334436c8865129513a64a0869f0d46042c17084e89267063c0a1492d929e23e450088fe89a70c9426941f583ea250a285c50b129d24ae1b5811706e1249e13984509247220c44283a08d431eb44a683bd128d0cd619a894c85bf250416f82e90d41192e32583d29223064c0ca839a896b251c15e84b5087e10dc09080b70799237e3a88755007e02f246bc12f113f03c40b8814a912b07ec07881d08a4b14940ff81cc910f065403748558f6e1ee41d04851893a0fc421b440788c611941e64405880e10141cd42b1927e18fc158863a8143028406d8456908720c44a5483f83f607ca41dc1eb03e2028441cc1fd0799206e03f80ba9033218443383d28fe322e43d988a48397072c4ba81ce895f12bc46089468f8f03cc2f1469f8d3e25023dfc46501e610ea3dec46501e610f23d3c26b08c61e9622d898d08a91e8e1ef846501e6061c0944665862a19923c3c9450eae1e1a310cd7d1afe1884488894a8eff12f43bf47a1928a1da436f87408f3f1d5c39e479d8f6622344524787928a183c3b6873e8f0b262c0b547278e4e256a3c1cb7517151e065e0820117851dfe13982e48efb17ac387477b93b219123bcc74512891cae41c894a8d030fa434046039232180a389c94102de26340b446f78bee1f72336c66d0ccd1b966b383e31ad11b66667838119a11b063c788388d7b0c5428446b3923224742fb408b811624fa357cca919751aa646a87ad114d1a6e68383e11a111a4e46a88ae8d073624341467b8cf6251a345c94d064e0e92344c3f90a091a1e4dc850c8d0b1c4c4a144098812364a341c4091b210d3e1a7894a8d03146c287467d8a1e2664282467b8fe21fac3ee460b8c161752332c51b0a110e9e1d3894c8cc71484285434f869a26941a7466191aa229a313c6af0d66256a312cd3908ce34ea310cd7d0a5a35fa30ec9470fb627e43ec44099b1a10246c7461b917e1eb44534605927e16c430246198f7e1f1c3fd46078dd21b9c1d045fd905217f2302c93f0eda183c31d4603923a256a300c6e50dc60e822ffc9bb074d17f641383a082df05bc4a045fb92861c4c4f8870a8bf30e944a645f7900e20244ad43a9875225322f4c9171236256a2f1c43b134a10f22ebc7f913f21fda2e9c311075917463a189448b9f115c4d584588b9b22fc2e5c8d50b931eb445345c78dbe253a2a8c4090aa11716284894e8b870f4c2d987990ffd170621b843f016e118c1e6429b9282042425f816485270a6c14945bf9286247c38445bd8212) (ReplayFast.packedGroup 6 0x253c485888111f529ee01a8137005d29e630a85d4878f0f1c437894a94ef0a9c154839a9113222444583a08e3f17dc38f85b294eb22243cac79b0f11096612c8795128d29ce66c8cdb0db2330c6568cb294e325143a7874294df1a5c3a14a6d8426071a535c4610a6a116a51bc0c312ee02f2518c0cb145f01ec05f457f9a2e33cc2bf4a2d99a6338a4e0ccb1198926766588cc0930f323c651497f98ca31ea4b9cc65190125ae4c3897e92d32f1c5ed4967978e2f824b1c573176125465cd8bb092532e6c5db456b8ad62e2a187c30f16cd23765a68b668af70c3c5b0456f969a2d8229fc8dd0a7e15bc2bd8c2c91bb25a4633453f91ba14fc5188bf291bb21fc5178bdc90ff1b945168bc88dcb15cc4ce8bb28ae715cc4b98b9c8ae715ac4b58b8c8ad715844b38b768ac30c3c2b98b62861f15ac2b08b4e860b0c3c4088817060a258a364c6bb030e2702310c9450eda185c39d45a590fe16922f3c87f0bcd168e46e85a2845b24a436441a5845a0692245c48b146d13be2458ae309de254457b456b891615ac3728ae48a3f188428f49819302147a519c621146529a64c08a3294cf34dc6a24a659a6a3512531cd371a85298669a8d4294bf34746954a5d9a3a34a252dcceb0ce129666668cde94af332c66f4a55999a3372529cccb19b929466548cbc949f32ac65d4a4d990e326a525cc89193529266448c9c948f15f463844c397ce130a522cbe90985290e5df8bd294832ef45e94a3f977e2f5251ecb93174d28ee5ca8ba88017002c5c14a3980162e0251bcae30ad5122e51b848b157528de55b8ace8a9f365c2a745799b2a153a2b8cd971b35159e6ca8d9a899313245b544f389922da2005c4c900162db2267c4f316a1132651b85670af215c426784c9163928de2798b54946b13cc5a9454f9b32153a204cd8b0811147e6bd851e946735e428f49f59aee27d24ddcd7513e918866a886209303353c310487d9a9a21f24bccd4b10f921966a488648ce333e4338458199ee160234dccf50d3625e4680469b8d3634322becc330af915de61885768aeb30bc2ba497f985615ba4b4c57b12fe26046148969187126064c08c4692ff25fc62a44c397f2130a2b6cbf70ad9158e5fa8562930f2fc429f457b946215ec4c38bef13762ffa4c3c987181928c65ec8a2f978a28b65d7899d973225ce5c4896b96e6259e5af85738ac22d2a2b5caf509dd15864a889670ae615ac58a8af30ac1259e59e8b3e92a32b84372cab71595136e52584da8b07292426d454f8b06153c4b98da48a9f153c6d645838b061b944b98da28dcb153c6d546218dca35943108d5a8dcb1b946b7487d90fa358c3108d5890fb1b946b6486590ca35843108d5690cb1b946b546718ce225e468246718d3634422c0c58112f2340a2c0c69b1a1d15fe2bf897919fd15fe34d8d0a8afb15f42bf8969188115fe4c08c4e8afb25fc62e45778aee15f44b48c3e8afb2604626457792fe316a2bac5750aee25a461e45779302312a2bac97f18b115be2b7857512d230ea2bac981189115be4bf8c568987130c2b789bb180d15be4c38c148adb16042b689bb180915b64c38c128ac715fc2b189bb1805158e4c38c108a7f15f429f89bb180114fe4c38c0e89e713cc2bb84cf163215ba279cb3d168513be27785750ada158c58b44ef967a2d0226dc53f12ce25ac27984db09de2672333ccf1077e33ba088c87d127d043e08783db01ca044421b84510ce2042c333460d90aa0e842d6860c8f7700043d687bb12a2251a073c3db026a040c073485d999e3344432885c80df0f64039806e945722fc2e44a298a762692513c3db07da03b407346658cca253a498c03d126519b61ed866c910f0f6444347c788ca1f1a41fc94301fa20fa121c00104960fac1214009801224c2512c87d0d15182e1ec860a9243247c49085bd1285288e2ad88a68b2316444a74a218d76061c5788aef0cae032c4e0498386e226ac1b948e1811e018c1b7473380ce024c1b7412987be119407f817101e604a2304c14713060522286c5df07ba1ccc43186088a13253c28689bd0a111cfe39f8944814b0f7405246a38d462502282c505129d143e287894e8e231c444a1470d8e1a250a387c70f12851c2e38589428d4b1a944a046a78d4e25021a4c34912951e26000878887c70f8c47047a9800a1ea22aec40b0ab90ebe1d7894c875b0eb44a643ab875625323a0c74112891cf639e8944943f0f743044837906e252a419c833129528760008242906b20d44a547e38fc6251a3f0c7e1128d286e1ed80e6868f0d1c4a5434b8696252a1a6c34d12950d461a8894a87cb0f841f24a1987b201ba15ac2b5128d00be1eb802e82d705ac4a042b38566251a145c0050515285e1ef812889c70f8c271416782ce2502032c00300c928561ed866683df07bc4a141f183e2250a0f6c1ed128508d6003823483e707cc4a142bd857a251a15dc2bb128d0ade15b89468fb31f644a347db8fb6251a497c40b125d1f7e3ef894691ff23fc4a748f991f2253a3a1c74312892406480894e91fb23f44a748fb91f6253a283c507129d1906320893e8bab0f642ea46458c8a24fa31dc63b127d190e321893e8c7b18f449f47458e8a251231fc63f127d15a639f89448acb1cec4a2454b801215a2267c5650a962be457d841315ba2b8c56684cf1427))) (q (q (ReplayFast.packedGroup 6 0x8745464c1192960c442dc834e860b322c1828c8c981f0ef401a80ba981b251c01a8ab898172f041098bc298131b7c2e8438987060e244ac4c0785220a5c1cd4347929601fc2958346980b253c36f891f11f1300e572854518031b7c4a1484f929a0ee44274bff92960ee41a747738ee625325fecaf10ca22bba277c94b195e1b642774bfb9286151408481ec8e77251436f89450ed21cea5fcc07f0102210a4bac0bd12ea03025fbc07903fa07425f9c0f717e52fd601f83c510350b1e29582c697e700fc256814e97e325142b487430c2e181a5f7c2ef18fe317c63445d3929a0ee42e949eb881226ec3418be68e171c2c4f5870897d31eac3d783a091531eb44544b2d929a0a54595c3bd0bff17fc1d44a39917222b2005cb111472002c5aa8b5a801713cc0054b139a26224468a4b11962203e45894b0f9abe2c3c4604b2996522cb44a546678cce2cac4a34be79b3a153a5eec06700c602fa5ecca0d16912f5613984bd08a12f4e019849d179303dc0a24045928219dc35d86a680630114018802e8d03253c29d868089a3134425f88a6954305c45504bc780f62b641e64bc58ffa0b842d94bbf91c21ccc0614bbd811617d41b74bb389a212fc4564277851209dc1d04bb184e60f3c1ba4aff95fe250a492c91f124a143a5d7c033005d09f613e82830c792c5658a894c84cf09dc133863a974f253c48f88fc9607247c2a383748c9f250c2f58b028c9b1934327895a93bb27743954b9d928223542d882fa973724fc32485eb0c812e660188043005d2e5625f8496969722e45a54b8d8bde182a59cc91d16712e2e1e788d51649230646a89408fbb251c46087dc971309345c04b8391aa16c43fb4b8184de28725bbc037005d195620385ce80e3021403846538caa194c4ad4b75929a0a845b9c3cf07492db6228845904d62dae06c83cc96d32504356867709b12d9e08584d893ab27543f14b63854a20da167c53d0a21020e041807085830b04167863c96c3246c59c435b86b60d643d242c780fe2d02152c2c7054a18f25afcd2f1a791df607f84650b9d160e5e08725178513be6598cc319a9122e4a185b312aa1df2209c48b082613ba212c42508b1136e2c1804109b52d666348c7e80a302fc05d873300a20f325abc0bf00a202ea03dc94b00f60dfc1a74b5596de05e45b84b53999e0e346684b51879a2a245a7c03915b526fe2a2827306d626fc1bb49a988aa26a422c40e58736039421b4b4d9a4234ba394c72907a524de03c840684bb252c12c893704b92d2e2578b3a968f151c29d88fc968b2e5c5cf4b4380662b6a5a0c0f703912cfe28e85108b3f202c2cf4789911a1e2259ecbc10e522f0a40ccccf1032334259dc0f708792ce64688008966f22fc45242cb8e560b2c4214b3584e211423c4c78b0f112cce26889408a6b14d4230845496630a8c14e839a93ef1fec4fb87fc8d5322fc3544b2f96de1aec5b84b2d984a096c6134b2b99de0f1c6784b29984a09646134b0d88c22c3226bc04101790b8e48f85f509ae0b8c3874b2781160daa4eac9d50fc12c9608887fb0b6224fa360c8610d812c8e4a3879302192c865788aef163f032c06883cc963b28541d044e384e21e920c0c18109c52c6e6638cd880e301c450c4b1999b2339a13fc049154909e613f82790c792c5e2d983d30f32200258ac3b9074d2c3e6ae84d11abd2c3622f895896171c641e94b098bee1f7a4d8c94d075626c41d34b07973e2ed22cfc9470b3e22fc582c7dd13e61f7a581c7190e1d166e2cd83a09603117c25b845895ff1c642f6870e95fb24fc43b893f0bea16c431d45958b2a0de24f0c64513c218fa140c7db05021f8a57dc5210a0d2be624e84d495ef17c42ea48158006063c3634813902a204c4ad47798e9e1de257ac0a701520e6a579c947094200fc15a41f183de262c0f84aed814e02a45474aeb86f20e82574c1a1033e29da573caab02d92b9629d854711f117ee228836b0216022c2fd4ae3919622cc4564ae18072034405e452d8a3614b256dc147130a053256cc94b04a60dec1a84ad782362a240a347239596181a38fc5b30e461c7a56ac19d033629da569c4a101ee2b4c099814495a7128407b824b159a0512568c59906f12b3e4a181fb01fa1e12566c13107350bee3fb87fb05f60a1a565c59b06f12b1e1f683eb07352b16019881a957f0e6c4888abe91232244201894e9587220429d8470958303ac0828a1a9537029c54d48878652029c4434abf81d604ac50d4abd91aa228a55dc1090a8a283c3ff87fb04ea13442284ab9856e268c15d4ab7928607f4558c08703dd214e4298946955f2504555829a92f705d401e86088f0b250c0f9897b03e905a64a0878502d12ab6290852d8a5a23ea53dc295015229ea504c3f11411206e10e881a955708a41158958955300e420345bf81ee12b412a85bf138610d2553c24914392a9601980a9025a00ba551c27114391a06340894e954303cc0a54a93869e2a4c0a540998132025c2824a9f8ed2250a54ec1a1033e0e6a54dc21d00e602ea54cc24d14392a5e25c8564952b1d943a48740952705c40ba85b89523040c50d4a8f88020ffc1cd4a8d895a03dc545c14313220512544c17102ea0f32543c07f06912a164a38255095a0ad2541c8bf12912a0628d8510910f0224039888694ff0874075814494fb) (ReplayFast.packedGroup 6 0x139c47f4d3783260ff46184d3580fe08740e4814d932e071a016c04d005a0532695c9450ece1592191c39b15ea0c8a694c53d0b79349e30a8617074134960bb817312b134764408607120533be2ec85d499db33ac6768cef0149346e23784cd04e6270c229404b8096015c0b34d1999ce323a68bcb4911ba2de45bd8b5516b615ba1dfc3bf128d34563b4860f0e8d344e3b48d118c1e1d1a67fc69b19f3335466b8857197e2672674c8d5115d31ce195894c98df0eec4ac4c6d9a7a21f261acbc1041e2f0a521c90b120128fe3b48564880714ec201846e933f290c51f8bc117862ee45d6899f175524064a788fb13e224025bfc6150c2e130252fc0ab0e79284e56e8a13082529762d689f680a710ec0a5814500a6101a338c67114bd15d63388a5c8ac7158c2ba44f389e62df2594c4c916fd297e61a8a5e8afb30d469345778aee2ca42be8c72971315dc6374b338aee31b22c0cce90b01236e46d8b329587005467c4a8791222b0a18cc29d06322e224bbc81f12ed234e4a5852b150d00264698008946b25143b68a348a93247c4a1854918413026604894497e708745f94b25929a0f3c14783ac85c70b8c4a147898f661e2254ac3cf16491de63bc894494eb2a544a24827904e29d25b0c6d50bb629e2560c12b15812a661f58271153125be29e896e853f0a7c67f49f393e6252a43ac87516c12c16582894682430fac192827112a5045608a812108a52ae655c894689c3020427048dd92d623721b9c311079e09cc1b94d0f86222ec2385c70b128512a625484a312b1343648788fc9a17247c47e4d0987f60ff41cd4d078dae23ea682c59d0fc110162028a1c9a07242c4a74d018f26251a67fc3fb1701339e67385808b77253c44785ba99fb16c434f4cfb898223e267cca8f170133ce40f8cf299ef207c4a74cf58cde2852326c64d0c7d182e2ec860a9227244c4974cf3898225de48786d112ed199e1fa83f707350c363338a5c86130c24186895899e315842b5878316aa2d6a677c06300d20732672c0790a9930de66a869b986e339434d41f183e2250a676c08f012a0732675c06d01220732671c6dd0db60e8266fc021003e2c8266ec769127d27be2b489ef0e792c666638b190b010c36645830d19190c266468c8b061228b64d78946855b322c4d782ad128d26d664589b5191915fe516857e99a72514666c7670e85332e6978d1f1a411fee2d887fa8e9b25143b0874d0e8127a60a68971029527964a2856513ca1d0a386c70f13d21c323d8c465020226a214cc2990f62251a662cb0d0192033c2034cc1839202340e74cbd92862eac4e58cbb976a2f2a4d5c4bf08ae26ac64041d38a5601fc0e94cb180721dde0ba814e80131ddc004483983f620e2655c03f043a02e2654c31b194714842884c9d88a2046422c46ad877202a456246a792821ab433b86a697a3253c29e81970a1126e65e889b917562ed264dc3fb1545165e2cb83789923160c59e83d28e632f043988bc2831b06240c6895893af046c4eb83cc991f30d46924c89826231da643c4bf08a1320625f84588697252c129834a98fb1b7c4bbc91f12050d2e4a5835112ee0d2a63dc253079931e63b4870898ef12846324c718dae243c4814c6780060e1c1e64c65807e0512631c10508a1317605b845498b703ac62cc21d0391315e45f88ae98ab08940e44c53878a0d22628c053005a05aa627c03b07991d563aa894481bb037405647558ece29c20a3c74f0eaa051a626cc75192632544d78c6112fd312e4a3803f094e0ad2140c7e305020c7c1e94c49817601b405e4c4796de2dc40c3864b831e0f32324c6490c9502be0a280af028d277e49f863f13be190a622c1c901620732621c5b10c7d2a9e1898271154d048e09183cc988334b45308a69081234c469f897913761a0c5f34c3f88c6094421a4c3d812201b40e34c3b8772253261ccadd08252f8628e82ce863b253418e8b149597185c2d68aca868f252c03f83470a5626dc1a44b138a420d22588c94101fe05c40b54b0f87be0f4a52dc94d0ba626cc42749dd929627744194a358c1e1d12267cb1116ba25045a48b55099e2d945bc4981961e2602333c66714b515fe58986670afd219658788648d37199c34d496b962228d229fcb2912d5136e5888b2909b614fc6404575965215d243fcb1109b621fc5f04577965215da523cb29148d13ce58884f297b72c44267430f89b62c4418744c9962213224b1cb1109b6258a372cb1109b61b922bdc4db162215ea5dbc4db162221fc5ed456b9622136c2b545619622136c2b044139622136c20945739622136c2b98bb6947b002c51e4a3b801628ea534cb0f14d1147e587851e94672c3c519487d961e21f24bccb0f12f1297e5898a5e94bb2c4c52e45818cce1602338c66719da19c261bcb131a3130d65898d1a90e3184430983a084b721c4497425984b2096c4a54c338c22184c2604c31820e286a23ec47d095e229a617c39b09a630b6138836a98572514310876d074218542b24c29879a101c1298438984f0514029814a934f269c4a24c25879a101c1288438984711f425788a6984304240f94c1f92960e8460b878b108530763c08bce8e6b22c445b895a8e631cd439883d2983709cc1b54c19818225b405f49f3906627cc41a4c17904620941d04c15871204741e64c13807e)) (q (ReplayFast.packedGroup 6 0x20624ecc5d917191b0e3c988428d771aec36183d2904f03ac69b46498f1a209a322c26104ae192432289d9173538465e0821317850b6e4a085b10eda21dc34f82fb05b62152705c8551c150a0e193847084f709ec14186a295f7253c18d8afa8b3b2c142ce88528d4f0114353814a9c1f040450b4e0d81ee33c2705c9410b6221dc1588b9c9c13333c1c28cd09c0f25042d8893490031ff44ec88009c0b16bc34f4e038b5a2b426ddc81107a535be36c8cac937726ec34145138a26145c4ac4cf18a5e242c21b4c41844a1cf25dbcd85193e2e146dd4a4f9b0a327c3128d47125225445e58a4e975336146b74ab3970a2acc6784b299b0a31024c3cc9f130d136e5c28ab31652136a43fcab3170a21fa528cc9f14a11abe64f86ae861f2acc187496395662e144b146e595662e14372457b956615ea5c9cab3170a2eda2b5cab3170a15aa2b0cab30ac1104e55984128f072e143c14573970a2acc2b94a3d970a28f2005cb8500162e4c5d444099b0a1022341cd850d05329664f8ca497232e145c84b8f970a2e3a653cc9f194d37fe21d8dff00a53806297851d11f537fe2238ab6842f085c0b9814a8d2722e444087ad0d252c2e07b851d08811dee3bd86408e5b21dc2d687f68b6f1cb42db85f69337253c287899b0a0d1c5e38b8b0a9bfb03b450d4dfb81ee147421b4df990ee2e0a579c947077a2bca4f5cd85146627aa6fbc78117552a7e0cb8a9f0ac937d600389589be72f345cb89509be318a43ed48bb91762292632c8b9128e12bc45d8c649bdf242c03f894a9bdb15146aa4deb8b620ac417d4de9841625626f3c9410b622354351496792ce158a6f2c10b0d3d378e4a18a0f1281376601f8dd89bc31b9c4478bea9bbf010405c4ddd895e22926edc94f121a341a6ecc0ed1baf12b40a24dd5917222044524dd391fa281c5f54dd184e20dba6e7c2e7157137364a181090f0910ae213842b069137164a384ad056511ae07b846a980314ec2a28c01129d361e63a89b49b0b36142a38d8694772e145c88a3a93732eec4dc42138426083c1e64b87815624ea548c0ed15212e165c28199170d30764a18bad17723072370c94f0a360c6c2834199928a1b840cc89429b5f25146e28568938b253c4e28504931310fc4c4843a97cf0f1c4a348c7972e28f44b584c917222e8c4cf878117722f3c5228a47149a1abc5298be30ada2ccc6418c97194e32dc6638cd919ce19c45308a6908122f9c34189bb12f234fc6988c8f0afa347c34d88c71b5d372e02b83cc9b23330c6978cd51b2136ee5cb8a3d0f0229042618a47149a1abc529896b09922e445d18bb9179e2f8c2b68b331906325c6538cb7198e3364673867114c229a42048be70d0626ec4bc8d3f1a62323c2be8d1f0d3622ec6d7ccd51a2e330c5c78cb31b7636bc6524dc98eda2fc26e3c5411b4937163b6893e9b87323c6984dc1929e15043324acd82662b326dfc9690a7d36f612a851b087d15fe4ce857e956315045584dbb972e1e045cf8cba9b7314740e74db581ee36d26dbc3ef0a3a2cea6dac21d17ed26ce4a683ad13660eaa1a3c3c5068d36ce5788aef0cbe19744ad40e781de039a61ccc1712952ad661c8ab3956602ac55a4db197422ed46b248038b6221dc4014daf97be324c2b18b589b5b2ccc6414b3b893a2cea6d5c55b12991ece3d987b5074136a607b8d349b4f0e6c044836a9b4b0fbc2ad8327167d27164e2850a9b470c9c4a64da18da61b541d04d9f810201fc4194c63951e09cc6314347929609541a34c6f84a2157c4c4843e87630ec46374b0f870e21845874d9d807201340a14d9b808200fc3f04c7b879a094c2e0428b98f616e414583cc9b3325143a88a108517101c1454939991624e46464d978ac62f2c5ef4a4f92ce25a42b1853f171231ac5258965149d3656189839a9b27035c1e64d918d3634824dbc36b136e0db268cc0f90289293e6538a4f196e294c663830d19b23464620443581e6119421a408f8692023c1a845639652158a29fcb290a7d15b6594856c948b2ca452244c39652130a6c7c52b01ee10d44e184369b1b1514043836e961f2c3c1e64d8b958e101c2f14d898eda1a8a131c2631439360e46a88ae813b027c04e814a9b0319cc50a82e90d55028e1398a290146114251bc039146d1176084845c9aff042c33c8c87128135f61ba806b06d535ee29d854711fd35e64a085b10d3d35de4428cf49aeb03d4232843c9adf32cc6648a59061a2984534840917ce1a0c4dd89791a7e34c46478ce719b229cc6b6c857197d2d165e789b913962d126b5c88512bd35a6193850e88d714ac0e4446988d211ac1e64893895e224c44884369acf25042d8876d05c1205e6458817191935963c08bca95fb2bf43ba893e8a3314642ae4d638e961d644ad4d618fd20a1a6afcceb19c93576051845a9ab702dc21f4d598be218ea6abc88b0cd935560848c869aa707fc0fc89589aa3236c6944c5d820231726a7c7490ec61d0a6a6c8b3119a22ba6a5cd2116bd328650a810b0cf22504266845097db13346944beb98e623e25bec52f0a3623fa41bc78f10b220da594cbed044a2faa264cb29099226545b244c989922df24cacb6f16e22d744ca8b5a993f32846398c9e9a93184c5684d4591122c726a1c55b1a770c6c58a4d398a5e242c1a646578cae196c1e944e78a5e) (ReplayFast.packedGroup 6 0x317c5098ce1117a22cc29581b310ba32b45db4185927e00b470188db006e25144fc8d2d1d0e03dc4488e8f1d22223444786250c0225344a18545175a32fc6a38d2717ae061446d89f9111e223469388911d0e03dc4a184cd0f622504615876d1c161ba430385690f6616ac11288a71846362417084e9116626245fb82eb0cfe118c11683cc830b31d43d689af12e2229c7268c2319c235c4459852b13121efc6568185088a111c2318ab7079a205426584dd025604b40af8a1312b2134c6e683cb1c1206f46d388c712a6317a463cc9f170a361446348159282359c3b685b11b5e379c27482eb0cfe08b61168814805b380c46d8037128a27e4446888f112218044a18a3b0332265c49f80f71286151469389a7188215944a084b90f4e04a45fd8087151200b41e64a3b927e18044a1878116922f6c2648a3b175a29045eb84c3006e25147018e8701ee236c4fc88911d1e3a4468f8545197e2e4452788db13f2223c4468d2711223a1c07b89430a8a30ac3b686e90ad21ecc11288a7095e37fa527c94116ba133c25b898d16aa132c26e8b8f142625641848ba5183a1eb42b78e0917c625c44538e4d19c21e0c2b68d71095e14ac5d085771bfe32b40df8b97149d00b601687129cf331fc6494e038c0225344a7894307d214745e840d595e203545774971940a229c2578e668c0300dc4a28e850dbe3a1c07b8e791d1e3a444a68e95096e132c3d684d1095e10ec225844512e23a144a2803711b627e46198601127d25c610e8e971c0604ac096815f1322134c0a1803912e2101c1e5873312b2082411a4e9799ba3a4a74ac9451d0a1b7c01b88db13f2223c44689410ece1594693893e9d2702ac2b24e9181ee12ac29384369d1f148c23084389cf3236c44889f89c07087407b814b042e39e469246018f5a380c3004e8d9be61e045e54e8b89fa13ac0e44e8981561592743c8db110227e2742c037129e236c07b851d1c9a1eb2741ca891a4a0f2c6be4d798cf235e26ebc03f1bad0a0e4a7853b05053a060668cc49cff12bc4c4420f841e285a73ecb0d1cf333141d9893693b31e0c5598a2116dd1806446860113b21302739c4c113f139b666c830d19ce323c5944971888a110c2328e2c89bb250c11484dc912725341de8aed0bfd1e164a3803f077a39e473741b597c615b201bc93f128e253473f812101ee39b42258e7d12e2253c4a288db1146229c448888f111a2dfc4498989088e00dc4a787690dbe159201bc0370332181c55b8407007a3a0c739815f151a06d43c24e7392821db473985ab12621a8a01bc9431312111c6208037134e25040968a8d157e01047404e839312112c2238ab7080e00dc4bd8e7312813a061ec8a909cff39f446d8a049cfb253473682991cdd39ee0968abe806f250c07b844b028a37fc01b891092e339b446d8e6712e2281273cca9b180d39de36687510e8125c673682991cde25321ddc553077625c273acce30ed227926dcc0f71b7139c63b38e709ce708946d74e7199c62792737c947007e386a736c4ad128d30b649188aa865f14ec1cd832f185939ae04f845496f32de45c742c385860ad2502c8a7140a228a734c9231155369e2698da68897112c22189889487253c4408a429ccf0fa46fd46bd8a421af25c0c27309a62e046d346c98d922dc2585c4ad16152b0e1978ac30735398614c8e609927324c6524b2b851e2caa732c3df0cad0b0e16182b28c83034c3204e63853212bc730ce1b12990c061808d529cbf15bc3c14a0b80fe282a72ec19b033a0e6a72dc94d064e2dca72cc0a700e12dce5b9894c9caf010401f87da85330a644a64e55999e3344636838b070a06322cec86d0b39394e4cb81ec9ca31b7c4f24e4f8f062e82726c9f91c97224c45343b187620aea724c76d19f9391e3c1895090cf333c6688b5310cd19162f586449c8b2194721c9f50d052c3e6358c7e90cf219c5874e4184ea1fe271fcde503dd06de6498ca5196505fe0bf81b702951b0e48586c2992338440028c909c7b2dbc5b88c4707ba1aea6f9cba11be538ee0cc8197128638e64a28e378ece27925efc56317422f7c6f9cbab197a2ed46f94e35998630da719c90b120538c65ef85629c5f1e0c5d08bb49c5b0dd46be81229c5725e44f542bb8576251a136c26d143914ce29985150a1525c610f851885770af44b882ba9c53147407b84ad0cce10da713c4ad1bf5389613a836a8b3b16cc2ce4b6992821d9c5b4493792ea00e449b8c188bff17fc4a64d6f890e2bcc4a64cf9996a330c67c8d6f19a92a4669383a10b5a0de2397c19f152116de39785b68793088c1e485189c47349c7054e218742387e2f88b609c171db44d389ed0ad10bbe1778c5e9ab324fc4a08e0b0b6221dc6ac4e1d878215724c3c97f130d386e4a383bd0569341e4a7890f1a0d38664a286d70e79385e49f88770bea1902567cacf1075286e0778a1a9027322c4098c8c98af1eb462b4d158dbe3452306c3d70c19385633c8a148b130c9c2c445f38dba17ca5eccb5b17b22502677c6791aed17ce2f98cee97b315ec5ec47958db61b7442a8ce312461e363c68794973729846478b9a9c2721f44f54d3790da1e4c3ed4c6d96a60f341c3cccf070e3342633c8b90f5a22ba5ecc78317b22aca0fac1f903e92e6e6988d211a7e34bc63689ea971b333c6688b5318ce)))) (q (q (q (ReplayFast.packedGroup 6 0x39545a7417b82f612fc23fc17b08fe1d124e4c5ef0c7526360cb8ca88ecb259c3b28562918716bc6a44745961625344a087450d260a0a45bc2c5054a27ca165c10b1c090a0616582810e5522c65c48c828b5316a43fe48ab9186180a43fc5b3162e16a44fb482793c61a1240bcd1914291e5609888268e8b35bc0bd4591844a1d120cfc19f0b2106860d085908af3251c14a8af28acf159c2bc4745928a1b343b3874484f709ec1e946b9997a38c232bcaf10cae2bba35bc6b70d72256a3c6c0f91429099e49f85f510ee099c54842c395f6272416145079392141a308c291052e1842199caa50665198e441878c8c9b1d4451a4649980e0e9a2f9c4130add163e6418549992e2e3a226c19d151e06740cd8c0707360cc422643b1864e205a175c3310b1d0b0e18d866282f705ec1f48e8716160a0c4a641dd807e0ef405d417b91b6251c01f817b11020baa0bdc94d128a0ec40168b0b058605ec01688db128e00fc4a28cb70462253458587950a9105ee4a1853d11b6251c01f8cb70472065c0bd80ab01522bb443f847115820cc20bdc94711b600fc65b823b04720ef44ba8943032e251c1dd853d077a00fc46d8a0505d60a644488c4b05760ea449f8abf02f60774693895910fe263426e4549928e0ef446d8a051d2e0a642ff444d943a113423842c3928e25341de803f11b62c2c16184af1156224414143b1928a00b41d88945128e00fc01688db129a32dc2f98bd112850ec6485888118fa250c0cb8947129a0eec324853d11b6281445582990f72181c68e83b10c92242c68e891b122e22c445b893f0c1e1db443b85b10c990ec64a084b70996263426e83b10a9212e44f243b1928e07fc18083b08c931edc32448178a761412398cc93192a205c4bf87311b7d2c2e2418b0a9d1b317c73b4cff938233fa494cb97173e24a47464a5d89062c2a3e4c7ad11b627e4446888f098239ec3e48a5c9d0b332466c4e7b92821db46fc85b10f361a7c16e8e2296172c2c46d87ad12e1062e5b7818b16e139de4b98c93135d2f461f4851d17a138de36b8c331b3138ae5cb86e51b7e37dc5c94de98156374a68ac6cd1c6d32e62908bd0996f281417587b912452c2e46d89710532251c4a684ad1cdd2afe29885150a110c066a98307060118465478abe8be718442f9421597822f0c10a8de888870fa4585851d08861422653c3e91c4d1b263648b6e8d772dbc35d8b7098c715f469886251a7e299c715468b929a0f3c34545a78b4e1a8a5f2c3d30b1a287a04dc19901352a7e009800f18c529160558199153d1916322893e90d31d5c68a4837929621a441b4577948a15da261c4c30aed291e5228a468ae3130c5234409881215c22b3c4090acd29466538a509723329c65c4b8f994e32da279c4f3172113262648b908adb2f942b64b7b96f62e3a505c3b91415254e4a989449ce326d44a2459d8b3a251a736ce711289399673a89449c47388c4a249d993b22532730c1990e7937d66fa894c9c172f8c4a24d3b9a76253264fcc9f1299310662089448d871b0c4a545338a66253a6f9c7ad1cc11af635e894e9bc339dc4a24dd39c1625123c6c81d0f19371e6f0894e95632ac44a14d899ba6253a6a1c1971b8d33e66a1894c99df36244a0475d86fe151418883cf010e09cc1bb460187ce04bc24e8b94834706640d144b1844a1d72116c22d12890fde1fb8600844f154c11343bb89620eea565c6cf19dd0c661f5831895331ebc565478990461e22189c313153127ee4fd8df292d333e4277453f92d214fa396c72d1c41398e3d988a69cbf1bf437d89f29c07067403981c88cff2bc4577867f164137fe10e8b409beb0c6c1dc89b099bb33743a04c79928617d463c4dbb833e06846034db1825629fa6d7c12d1b0b04ac1cd4b93972614fa6acc1eb00d207ca5f1c7670d9a15924fdcbe31b610c06180883890ff250449f876d1ab1158e43f85628faf1f844fd87d88f871f5c3e188a6968314745a04d798f0624a24b4c9630f0225a2341cc8f1a4234c46978d3f1a7a25e434147c98f5a2a443e484d092db38246fa885c882f105c20e8149829625b40a444cf899e2e3a68bc041160926fe1e789be994b345c5c74c95992a32926b2c271073508b630787691ced026e0558af50e8a026c1164c9f851e2dca626c8df0e8531063078e0a9847253c2608d0697ef22441f48d0697c71d945e54bb7877a0afa5c0c54504e60f3c5c0829d1b4d2e164a68311076a0eb2595cb2b12992dde3d38b50949f301c5bb4a3b94a6331c7364a1392821dd46bc49f5910228e2397c7830e5e2dc24c2caf115de399459046838a3e219420489f50ae21a0c2a7443f887e261421c49d99662396a113c4ab0a2e0f04113855c936b1b344a949978b6a2a924a9cd27147d231e2f78b608f1f1e3c40287e0902b243c4a747bf929e0c9c4e2476593962eb2397cb4913b106ce0d9853e8cff001432b460182561cba274cd651285111e02e80ba85d722ac7318a04845b08946ec41bd8afa34c20d9ce4712d106566458c8d102e36ea0c2cb4912822d745aa8e5e806f32944da8c4c805b00dc30089451c0600b40c2893f17ae250c0cb8d71032a026c0cc88db13f234b4446888f112203dc312894d175a32fc6a38d27185615944a087710eca13344c6812d1cf631d43d684d304e2254c4d788a71c9a) (ReplayFast.packedGroup 6 0x23ea09ac135026e0f3c26984930749356e6ad8436871f0e3c1a946f7928e1eb437b40df81be0592536c07914d93aae08489429a231da436f8d109d530ef457a8b2497bb181c47d436d97ba3394049836c84db0c941364ea7843a0772752c089162d3a8e0cb8baa9c431abc5294d7f929a156c72d4ced8ed233b2497c759125d33b636e856498ab2bd41d34b2b844a3152579caf10cba2bba0b5c27508b5037e06f816a806300c4150894c80630f9c0184ae5907233b41e64031941e00c2073c19301cd190632189e70c79097e03c80a484bb0e6c48880e6834b01044068b048347253c4858af2806300c449f40e98eae21c2018c94d04e619044a789430dbe1da468884c7079e3a5c3be803104a20ef42c78e21088608945958b2519ca15642aa84d3018e032408280e8806319044a1894f0dbe35fc74b844308961cec11287590e962dfc01840e9961a115a018c3cf0ba6131c3be82730c82253c4a186df04b224044968e0115ca241448e8bd50f4e116c08284211d4603a419484d304ba1e14018825f079a06940d18cc09d47251c1e783ad078617dc3d689d49aff24fc320894f129a0f3c63989430dbe1da474983ad077a251c45f8641129e250c36f8a01104625343b483cf18e6096474983ad08861cec4a983c316fe09cc6bd8ca10d1e1872688c7571a21355e6ab888b1af635fa685c94f0dbe342a750c839019e354a640c109190121c6438873c9d3f047c74f41f5845207d2497c86b125d057606480cf079905460a8815d00c93a7e08984529a1b253c36b8d0c98ab053462a4e9d95ea0eb274cc11f02263a62497c909125d3a6e05b81c69d33042422b420d841a071a741c7570c1e1cfa710c3cd05ce011c1724b5f9a5a18945af45878b0e38823c2c1370f0927564ea894684231d3c3a1420d842208341e64ac183362b02734cb5516f1028e29d80a29c9b1d843a14df181fe32026f0c19d00dd3516671895299db01e46764cbb8b6a18ea610c2250eae02ea5d3c21901892c5e4a1853d021207aa585c9430a7a308254fcb9f197638c223ac76908e91906320894c950f04d40cd8105143529ee29d8a9e927700c41cd48ad81fe11944d4477383f61dca341ccbf12d229cc34d85810d051e1609a839a8ee703d40e546418542156c72d458f809229ea225c6d70e9e110a222cc7316e5110e39e89e70e85026604c894c87932f2c2b6409981321eb44a384ad150d07664368df083872244451409991b6076404c84830a3a03dc58b41ad838606b42e241d991b625144a7809909060f244128823140a229c25788a3111e224440f894d18e6076422189891d22087422580f708c211142318e8302860104548893e879302642218b0b097e2e9a04cc099079212b47254533911e398a226cb330b1d0f2646d8e4d013212bc45343358cea19ac6a242678c1e37820bdc93f0ed2099a04cc94d150e236c4a28943127e1da4221893b1c9a05ec4a683351c0a22b44a380990ee604441e589471cde0a5c1de803f127e132c25b821d05060f242268db10f0a2a3c299806f0c1e01cc4ac808b0c820312543c2990f5a39ba04cc53b01562bb404c8505044a066466e48ad91b624ec726817b1cd20cd445c8a8711590266053803f0132301c5518af4813304ac04c81449d2b00fc1de80bc9d1f1d843884e699cce24ea0bdc93b02f6399a5a7ccc318d62d3a72ac5f50e1d393625f84429c3b0ecc1e589b29277110c49d84af095a392c268493b8886250c4a28e1d129e2e9c4118825103e2534639893a9c971eb44a3493b81ee132c36f88db043a304c74b8947127627e47438b171122223c22585230a4e10ec3d384451d06050c0208a91127d2e9e46d8945129e250c36f802d174e3014297889101ee383425689470f5a393270ec4bf0885381647988a29adf23cc4fc4d498036006400e8b509a3b325c5284d19995a26724fac7ad13e91436286895a9a0336fc4e58e2a99a3253c1f4853b0b8932a67158963195132f64d78c609953272c6df4ca782e227a263ec7931bf52c5e72588a294bb34043ed49718f261f924b6c21d18ed09b614e826c88e731d44d789868887250c46d894512da297423981990dbe1b6c36e84430ab62532221c971129a1ecc221894688e725b452e8941128625143b388db08e625342ad8565051a25c414c87ad0f7239bc4a384af1cd2329a364cb3d18161b22103c2070306285a52eca5d08e625b419a853b07d211c252ec47312da250c46d88f71046278c49f496d88e6253c4a2882312861b7c46d89e3127d0e2e668838b12d9278e4a085b1126a254a2cec3bd164911ce239894f129a29741f4828288ff251c3d6859c88e7278c4a18b1708fe12bc23988db128225143b386df13f21e742b2888f1a4e24fa4f1c47f095a251a4e3c79b1bf111fe58b894308fe22441f48c05128911fe4e3894f08fe37ea4e3c9c708fe37ea4e3ce0d162e250c5d386df128911ce4f189c708e6253c7068ba70dbe25125e4c21d179122ae46288aa962f2c5c4a24b4f98fe06da58bc943005a278c4a786df138e11cc7068901111a223c4a08c2b127d110624e80f70a56110257ecc6d1caa2bee01c814295e722244804a358ea61d0a397c5271c39153e49f8add0e5d1026204854e8b5316cc2d44a1d928224fc2d88afd126a349a4f1c17b07de12746fd474598da)) (q (ReplayFast.packedGroup 6 0x11125f0c6df1a2515ae0cb8be087fb15ac1fe4cdd8ad63afa074c0e9128916a612085a883b307644a347e78fce3582390c0ab19b901f603e894a86ab0d543904077833a01da68ac2a11c31316662c89468897112c4a241f583ea250a676cced128911d623a893e997338744a64be39d062512543c401150d19363268944834306844a742c38586253a0cfc19f129d0ec61d8894e946b28d44a24abf9c6e2512501cbe3128927b668a8944925f2afc4a746879972253a282c94f0d0e141247dc94f11fe280c47d470d8e1a250a464c9ed1289209e4a188270e210fce464892e81cf0fcc07346418c8224fa4f7c9ef128909fe151827e8887110c4a24bd197a2253a70fc8211c3d3b1e7638bba9de7007400c8c469de3008c00f8c469ddf251436b875108853bb61f4896e82f705ec1d04eeb98c21f2c62f4a7f807e29fa774c03f15153b9e25c876903d516f646d85450b793b9602080ba9dc708943a88b569d9315143d34b6b887a2dac0a54d4f9a9e2512746c8811d91376e4408dda92af151c4ab4d939d1a251a662ccc512951e0e3c1894e97bb2f744a7416d82da01346c94dc99b922512339c8d518ad19ae339866b16392146295824d10a1384e12c843e931f34f46b88e1288af116c4c784569dc329dc67c476f8ede21d257ccad113a502361f78af880c7023403181ec9dbf094c21f4edd83f605c450b4edb83f604a2740c0f70a560534235444187ce0f34203825308811e36085878c96d7309c5b54e51929609544694cc584920d2251fc9450dbe02ac51f4ad1998a3a04063840693a728dc51784068cf739444a245998c262b442cc867a8abb15542ae44dd93a61f7a133c267128907de4a1819709b9073e0cb8d53039d01ae04a806b03ed3b6613a8452809b05b4026816493db15a44f685649323087407b8bc91322050a76bc99102cd01f603e837f06993b46768894e912b066436f86d7112a250a76ac8b9007e251a629c94b04aa01fc629424384e2090a769caf5181e0e6a45dc88111753b466858a0718091016444894e863f10141cd42fd85fa0c7c3fc4ecf999229641868a6114d210244dd89791a7e34c46478ce71d9b1b6466c4ecb8a5e148447f4ec9917222926ccc9450c1e3662763cb79141a32926aecd5d08a13b161ac8cce9d87156c4a64ec1853605b40268b6c84d309a41e645c1879a09442e04a67928a1b5c53849fb997e29cc6738d2d1a3e323c6988a670c4a1a0a494c9fb12513afe1fe8e3099d3130445f8ce89d7b302c6234df1879a101c6f84cd799ae1a6a181cb570b710c060fd81fd06020c0c18583cc90df04bc4374ebb80ea30626fbc17102ea2a241358df68e17250c3b4870a9d7334ac4a04eb78ec61dbc2c9485181ee214214fc29f129d3ad6049806706e11b3e3678e14977725ac4a08b5d16ca39a25a2cb9f183a2eec5a2417d8d6a05f44a04eb3815617e2550c49d01ee2a24097814890df1274550435384aa0d4a1dfc86f077d383e1e688391c1d3ac625788bf02953abe42a8a90866b08cc19a4ead879e3aa61398d7c9c330a641478dd5128d037e2da85b101bd0836291820c9bef38b43d243fd956a25ac5b28b79174215cc4fd844487f70ff41fd8af49b9709c41fd8dec9aff119c2e749eb9a7e25e44f54d578ab624b2682c94102da327454442e392861da41714cf1910e1e5453b4ca182ea00e456d4c6390de0ee4140438b8716333a62cc80b1a093156443825c8ecb1b943b24b93975a2e4a601c07300612f4e1f384071675286630a856484bb282412e47218e421c7a49dcc5f08e50c86366856480ef0034190807714311e0e36f88f88e5f2b6c0578dca8d1f253457a83b906220e9a2e2cc551299163e04f80d703d9158e10e8bd289ef2b1c3d244c786362faa24ccd2d18c5111655a896b16ca2de42b7878312522e5c37285631bee259a1b6c10b04ea1142194cb5f10f90ae661a867e805f00bc150894c853f14f42e2402f9afe253c017874f053e3862134c40704d2116a14fc93f1afe253c017874f13ce0a7c4118bf0853f2dfc683402f805e2532111c0f508ca10e2105c94f12163ab20d2c4c118ad00be017893e8347250c08484f6826b1dcc572402f87ce283c017404989321554111872e805f00bc6bf894f0e76250a017c3e7005d00c607b8c58805f24fc6bf894f005e1b7c5078942805f283c30789e7015635fc4a780311286069409a804903460ca401741a3898e35fc09a8943009202ac1e78e1d16ea15542ac8d5704e6185430b81a3041604d4222829f065200ba14fcd7f026a131c22283cf12861df430a8617034600c46ab8b75053e09cc055894f08f22dfc4c488fb180633c41b58e2d01de24ea105c9e7129e00c45bf802f08f217446018073131208942fd89cf04162c320d2c94709360ef415c8b7f0ba224b41128547123e22b417383cf04e60db2024cd7f129e22fc497894313ce185c055803118e6208c60b8a01053e2fc41ed8ea9079e0eb41e182731afe253c3a58b7f125a35ec48c891d19421a3c37b402f806209b413983cf098e22fc0558d7f129e2dfc6018bd5020a0e6c024858f05ca00bc3d681a49aaf250c4a78b7f180911166bf8943026a185c4a78031098e31cc2228c171402207c1ed83cf0efa09cc6ab8273053e02ac23c8b7f131235ec1b58e2d1277017c49d4ead9112) (ReplayFast.packedGroup 6 0xee42e2415b9492292c6c38c82816b310c49f405d9b56368a00bcb49127e2b742098ca517be061402e8f2515ba104c6528bdf128a061400b893f0eda06642b2405d972e065c5cf8bd712862eac5da8e311796160c61a867f156638ec564401780ba2b742098b49194a2f7c0c283e9128a005c5e78ac90a9e15bc5ad8ab315de02ac4a6827f1cba0cc40d380b3016a056c13641a7929a0a741e783ac82b7337c1238b21151203cc56d8a8b02b610640d38a1680bb2b742098b49194a2f7c0c283e9128a005c5e78ac90a9e15bc5ad8ab3127e1db40cc87431d12280c112894d0c5a251c01f81dd077a12b402e8a8b180e03cc51b462d8f5a235457882570eda066431686310ff620142d98955130a19dc7648684979f24fc3b6826697732f3c7518bb89b4704446d18f0e8f1f2ad42b7464790ee191a393c78f128d1c7e2a9855712b10d56404880706aa1c9c38f4017801e005c72e487f8f5a21fa7a8c419084205227a6c1790d553c960cb894289d313a47184f0f929a29dc1d24375822604741ba4ef596ca2de24e4c93f1a4e27241d04ecd97ae06d271fc89107f222925efc19717ae2f7a335c233047208f4373866a9067252c39583bf106533f620188a495f70084011801d0a363bf251bc0bd02363c3a46cca8b0286061c6f3472f83e238fa341ccbf195e32cc6648ecd0aea13bc2c08c8f14c61a0a391c8db097e1a8a381c5b110f623642eb45b9831e2bea056c0ad0b72086c0668a368b1302f4624872e88371e541cd40a58f2a251449f8703128202a42c480a5043a02ac053854507ce29dc269839b000204841388c9b128e106c3818945127e25043b6810b1282362220dcb3508aa101c21084190b62269c3d684890e46309a052c9450e06250449f876d01523d3410e8049014e15141f3808700f207f405280ab032603bc77a81d0814b29dc269839b04e2326c79280a502163d444a0876d07ce106c22b88db19f93d4607b81c69e9f236c67e40a584e201e41f38b3508aa12ec2108ad10836071c052821907113d363818945015624fc4a080a90b121b5c4d3458992821db42a283e7129e1624193855b054e09c464d899b0836115c22a88db021633f2381c0a70152372c12e4589929e156c54e85888d4b1a8c38186a49e9731bc41c4f49928a1da43a04a7b899a29ea7a3cbad0a7d3d165dc8bce9e8731d44d78e788d03253c18a868092b701a404a83708d8b2dbc5b886bf0d8a256a6c4c8d519f91d6e63983151b11096e3ad825a9e831b7c47f4f3f8a5e37bc1a44643927e18fc321808b1dcd3cf66008d7a994714ec65146898d12253a0b6c311064e0cac521894a809b250c084804d16162c5c034816c8a0b253c29e850485d70bac4a74477912211dc6ee4d379a6e251a79dc8db11450ad62578ed5056933164a5807f0a4233124b3c9630f02259a0f5c1eb03e601a454449e193c224fa784cf09129d139e2a384e69e7303dc6eb4cfd99fa2502797c3151e5d2bde28d85a0813b027432a45fd911e13042fe8af69e6f14bc28d88fa950b251c1e2803f150931e64a186df18f13cd6126826c95b3252c1888ad884c7091c1314f33954610642714777807a1dda618c0ef18611266673869b0ce2126213dcd6704f53cc61d08be911851e7e3cf89449e5f252c28d8bc6850b0ac431f828507a53a9675289429e5b089401f80ba9e57040422c473198fe324c3988c8c9e532ad40c249eb9a62298c4f54ec19282042425f8dcb010e1e147604c2f8a8a30ba793c3bd01893c96259845f08ad3c8e00c801d00721cbc51b4347868e252a790c7a7079920be16282a5105d11d649f887708e9168629d85a08b7b23544a082710b791a2629d86889e3f24fc2d882c49e3b0fa4586843c9e370f9c244845695030c6c5404f19820a173a78bc9450dae1d3c221893e9e2b110c49f4211928a1da436682109ad3253c2ab8d6883db019c04881ec987324fc2d888770eea17d431e45d5810201fc61c85d49e272504265810900953c460cc84429e1f31244ff8ab89e132204784487190e225120b6c16d01fe0f32786c12f12d93c2e4a583b918212226444894e8417253c411820a91132224784c90d11f53c1e4918c669e0b00e41914a0985520a9c5048a769dbf1f1c76f4f038982253a504c105141137f6055894d077217fa345c94d05421a2a181c303069928261cd8a091bf93c060b880f3029d3b86770894c8cab0f9c32a49dd929e146c1f4829e906720cc4ee80810175394e04585f503dd322e29e83e90f61204672981ea8e63324c398881119153bfe34d86d919a938ce0cc86d7058d25864a7888112c1198e48f8e328a171edc3314507929e141c2854e33903e22047194efd87d23b7e1e684071dbd1c2608581090e113bee3d68dd498fb096463e4ef989822cda77bc5451b4d3bd6112873e9d7f253c1fc855b050538de2da85b116211f8e2ac8e3689bb251c26e87e29d0704240264e7b8c1e24fa71bc3d10a950b1e10e82c69c3b03cc0b881489c33253c60b8d069ac335d44d182229a2712ec586425784c2095c32b893e967b1e0459e894295d709fc4a04993874216ac57542d582220b542eb47c98f922512279c4f316de13245ed8b4913262dc226fc04109bd33a673d894498c70ef463145998b32251a308c1090c210c863b483208ecb1eb467444458eca))) (q (q (ReplayFast.packedGroup 6 0x250c3b48564805302141ed8945103e14ec47b8c7309fa3b0c2b289e909721da44a08943162e021c0148085129a27a44a0894511ee15943b48943021213f425c8b171b9a154c2ab853b07960d8c22884b71aa500a66fb80b11282250c0848ea50a76236c2de8c9d02ce00a402640b19ade3814350894309fa37344a683db0a76251c37283ad107e0af2014c029073502164a2853b092e23cc47b894d18e602ac30789e70782021427e84f91d86252425780b1128a23cc0428ec3129212bc47b894d09d613e427e849713ce02ac1ed881f0a7623c463987a7082e0e4435083bd1c0a251c46d8dd508920d6c59a810f132111262e7878d0879105e40f853b010a13e43d3894511e63b0c4a484af129a154c2ab84eb09fa23dc30783c113ce02ac1ed849718e6105c2328ad1017e02f401c8033079a01c46b288e0882f138c0878a8b01f2285408585cf11b635bc70282991da102c64a08d890b62235455e86791ade0a6435087251286251c01f8e9518920adc08d8059079a23640588c5d06c61cba1adc449164e1c22087c4af007200cc76a839b0f7a01c41e6408598e6207c24b89451046280447b88f3010a250420b8949095e043c6098c5e821f2b740878ed51321043e24b8b4917b613244a2860f15922ad46528ba518e6207c4118a0111ee23cc0428185174226e4005899f0a7625041f487a7170e32fc5ae84171c0a236c3be8b2116aa15cc494856d0aee192c5c4815b1076252446888cb06b631a44b28a510d1625144798949117a26bc68f881f0a760fa43d3877d164218946a38b551a5a125c47b8ce1197e31cc63a8c7f19262e446638a5914e60c346738a6113f6323c2398d311a7e25e428f84091c8621945af8d210d36043c3d38b2115922d2442e8bd708861d24715410f99aa330c6598cad15ee146c5eb88f3129212bc56483db0a76125c5a488f7129a38ac087819d0d5a0e6a345cc13128d0f06112844286b7351c5a48bdb09922ad46528ba5174226e45c3800b133e02ac29d8d2d19c2253472d8eb31bfa17fc63a83d1195a2b741de83c1128e317c4d78dd5117a291c68f8a4d0c4a0fa43d3877d0d5e2c842b989290ada2ccc6418c97171e331c52c830d14c2192c6348c7f192632cc5398cc319ce323c6988d3f12f2147c2048e4310ca2d7c690869b19aa333c1ad845f0715192e00b8b3e882f253430083f90a763d92042cb8713ce02ac1ed853b129a16c446a8abd1b0636041fc868b165a251c04280ab165a251c34588d50b622e1c4f3894d090e12fc5128eb2810b2e7424a8a77082e1e9c3be8dc9044a2d441ee80850b662e2c71287fc882f0f6c53b849507f2235429d8de71b12284c08589430b9e32747ab8ae908ca105c038864a973b02ac59689470d1623542d88b8713ce25347598601144b37f45128b8b173a18643e2483b929a0f3c29d883b0bf23acc51f89e91bc520ee14e82a31cba2cfa15ec947077615042ab839d06020adc15e803d06ea20ea551ca8f1545289e0828a26892f23cc47b894d092e24fc22186971a86252224bc8f711e6250c7b08c73104a25147b18ec3129a3a5c5968947093a0fe4119876518ae250446d812f092e14ec7b2cad5167d3d8e4a2894914de1da449f4f61928623dc4118953127d3d7e6038a368dcb3a9460344fb8dca13ea49dc93b128d3d7663a8c7f006d3d6e578865f15dd3d6601f83229e272b444a089430456042478981ed080d2f9e2a68be7017d01de00980769eaf2ba41674d018ece19ea62dc07f0a422e4e0cd8c5a89f734045c943a9875a13ec1d444ff89f213fc1d34c5398a6251a601c015001a397460147d78fae251a2cec59d12993d564a683271d862dd23fbc6370c6a1fda3e2c7c5105d3d4e06d81ca9dd3252c1bd834a96d73ba45b54f2580022a72774c11f086d3b5e0cb8b3e9da3251c01f8a6f1d7728dc0798a8a8d23089407c86911dd1354625c8564918335444604ea396ba13cc00584cf174a267c4a08ab5030a2e844dc81b50aee29345288c9719062ccc6098c5e9d1f09643c985789cab25341e78a5a9ca332fc2774bcb9796253a493c53b124d392619385a09c532bd475d49e1927e16ac3b689e09c1b2514307873a9b572d544a04037806e324a20dcdcb0835368e4a7851d07d2065c14f4c958a423b0c1fc851092ff324c64a8d8712fd1cce39980b897db252c1e28e5090c309bc5f64829929e20a47684701833212e4380883a8f53253c28e8cd08abb01cc7534529802a092c71443b795aa36921c0c7910f5221841c0894a86ab250c1aa8e8f0bed087e294821f076e1572686c2950ab6125a651c10108ca11524f4c9450dce269a454c9e90296251c257849d1151310e05585648e4b0a641d642018e4a08044a14bdf862a328a5ecc8db097e28125e7c94f103e34320b2ced702c92f2e1fc850487df12741f74ac184a20f320c8c191071127ae64789ea8c1b22343064a7987ba2f4a306c4c1111e1832323c5b10c8d292e48f8e5485a3252c168883504b23832524c8811291285e3748a789363251c01f84a1077a0a5408d495592822d6c5068ef492a32d140da442f884e10bc70d462d9c92250225dc94d078626c216bc5b505ae175a259c4b3097625621f7c3ef18f9160e5ec8950883338b422d4119928225bc6948119009909b62008ac0841f05c4078820e834f) (ReplayFast.packedGroup 6 0x3dc24e8061825e32c202ec51d1d86392456a8ec31c92066c6a189431d8639245c480611ade00040ce8e5d063a24fc2d889450ece0c9c4a387ab1d8600045b4868f0b8a01744a583c300521e2c4ea85b31e3e2d8a18ecacd0ac5018628e89411ade3b0c7248061033a321a030c3f9128212fc3be832712960ee45e38ec31c92250400080611d862b5472440619b06003400980610639360e3c28a871b063972643c94707f214ec761878904ea321c0828a770c01360e57a8b989b0329dc3004ba5974a252a6b7cd6f1d86251436f8e97165919364a286d70c9935be6a189429acb31ac4b94317862e365206dc0db1d35117625f845c9a63253457a8b2c992f1ab464b42b1927e16c415880b49a1b1274613497b825e12844bd4ca5894234324b4ccbf12d128b629d8ea8927324e45164c9d9a3a32945134bf1814e0c7239cc94d15da13fa39bc6e90dce1cdc4a0893f16fe19f239bc93f1a62251c36f87370e72250c0cc8bf10c2e25340008887193a00cc2b7839a92ab07144aa8b489a6334c45bf893e9a631ba43738d3110a92ae61de8ab89a6302ac36f89430dd21b9c0cc867d128224fc307894d18262cdc6984b85970a253269ac9731cee2a8c6598d208fa31f443ea8bf89a63251c256855d007e08741de856f1db63d7a55acb5b156934866968ecf1751333e2a48aa3194b361c63f4c9d8dd21b9c3d98ef90f3a12bc4c84c99927e25141f3854517aa042c22489410eda1b92499c49d1265325e443839a896b28dc25a803b158132162608abc81d308e411d86e901d12dee0fe84071e9526561f3898891bb066425c8564838b23745bc8b7b132a1e3a0dfc1bf038a02ea183c05b009e0c1c5558166975332b44a58d2d1751320e3de85c082cb05944a04c31910e301a60fc2750ffd153e256860883cf24fc05d80c50c1e19442a741e583ca079c0b74c1b8d9a1d5255cc03b15712f366df8c471c8d2eee6bc8d9713ce1e044d14ba58772234a5d1cb5516f12e161e7828f17092e865aa8e46973b3a744a64b918a5634d25c7c94b06222f1a5c4c55b0a760edc3004b878a76306a5afce6103452cce4a7853b0d792c9e3c78e4693472eac7234439887a268c21c41239b7a356c0914af792862eb43c08bb5079111f623e84ad1c95111e03084468827104c5bc8b7b132a17ca55ac64b16ca2dec4aa8b490be528364b28e4f169228346d5483b947a20ea41fc96712d6267c20b883e9567259c4b5899f183a20fa341c68312950c3e325830e954732645c74a5199322e42513cc9914a1289664b8b9082b72e240ad4a1197123212504cb3302b528065998c848adb2f342b649e7979a38c2279c4f31745264e2798ba4801713cc00544c989922e8a4b5c4c91749259e264800a92cb2acc5d048dd956a237249ecab512d5104e20988dc87fb0ff44b345d584621752494c12f1411230e00a8aa29117005471441a7834e2532371cd27132511161fe8444866b1b8c19a47af897e3d3a15ac8b905691dee3a88f2c8e5f242c79f46d5832630c2367c31515ed082e11d820a8ad70fa42b545a9847e16a2335cddb129d15be0958a268a9f1dec49f42d791b60b5a294c0110a51147e445866a85ab236c16a435b8f5e230a158c2b104f50cce199894c857b24fc15e872f15922ad44b586cf129e0d6c630851f17763294763876d0e9e29c42b486cd0daa1b4c05589430a9e25342ad8b2c8a9f22fc3d988a71c7e236c4b78add061e2bc45778cdf01a2101a28fcbd7156a25ac26489290d9a147c3a784428a3f304c15ec72f15922ad44b584c912822d6c5b28ec7057a2f5c49484c30d9a06d43aa851f169215bc2a7472f8e5e183c49f472f97ae1d44397893d15be104c4b584c912521b34508493d97ae08b449484f318822d72494c2bd12511cbe49f8c4117762b7420946cf8d9e112c49f46cf8d9e1be20c2c4cf16ba13cc28f8ab503091be65ae84f3099e0af45eb84c3036a3ca428f46cf8d9e112c49f46cf8d9e2ad465246cf8d9e2d245ed84c917ae0af426181b50e5e147c37c80ab14051be649f86f9128a1b5c6cc46f9843a2b2455a8b490a9e15bc5ad8f0d038207744a646cf96922f6c26489450dae2f5c1ad8c61156a329415e84c3036a1cbc71c87671c161d0c05586fd0df61be45fa893f128a382c36b862116fe185436787b3183e1f54452483b933e20ea494c4c30e5e06d2432c7ad157920fe0da84c290772544261478d91aa24f22afc8911102157a397cba518390d6e1ad8bd70ae10d6e1ad8b4917b6132415e8ab519490d6e1ad84c9156a25aa1adc00b06b62e8c4cf8bd70ae11b966c489408d172a240a7464b882625aa28fcba5174226e224bc88112bd0d6e5eb8571057a0d6c55a8945172e1b343aa8bba88e7250c5d687811e8911260848d1a882f250c5d589cb1e890d6e5d6894300161e0452042bd80162e944cf4119928a04563b48266821f13cc5cb800b1746267a058c94b06362fb2026c31915e900a649f88f7104625140148d27009a12e42b24085822a3a7c159404d8052305c1eb882510aa208c47b862112a625044a1804d010a2a746e585bd1c0902160148c1707ae208c41288f712a618844a0804d1286215429d8ea5162e3b0470288db0b7a361408c404d8a023a94547402987d223cc01484af093a2522014c02918e6251404288f70ad6)) (q (ReplayFast.packedGroup 6 0x37544fc88b318d2347c46d869d10ba284464e8b5d14a632a41868d930afe331c4fd893b079e09cc37785fa921b0c9c61185ac91ff042458087a71a52328c3d284cb005a3d440ba8173151230546c648e182421cce1de803f095a376457a85888cd70fac2de44779c3a12bc23b84d10ef908fe5e182011781065611f8241032918ce00c801b127113b670e877d11b61722207c94b07d2028c79742bd929a213c0538f0e82d305a4097807180e2253c77d80710fd625342078bd716aa2d2465f894f121a1b5c44088ff09da31cc6b88ac9128e318415e893f15ba327c63a85ad0b62356c5ae8185191a06d45268dad1a3a18bc5788cdd18d231fc6498a51198e296463a8ac919ba31a463f8c93197e06d46d68a51198e29cc67088811a8e12647288969066618cc4c387051e8d18ce36b8973128518be3178633119113b6038866a881f253c24b43338dae33d460b416989da16d44a6816918f617120b4c333129625341dc8071129e13b42a2810912c231cc2da893f0b6205a4199834682d3251c7438e3702d205d403d8bc7081e2db22e2c88708350cce038894f110213b40848961129a24fc2d6890d182e19bc2e283fb1d1e251c45c83e70666225a2e2c071129e258478b84ed129a24fc36b88810b5a305c1e083db0fd615146398e291292251c2578ed5077a37142e28ad704e22384399496180e219aa3f9c549197a37da276c4ed129a01c44a187f302da2dd23f9c7f302da253c44087f51472327c4a344ed933a24fc2d8894d128601c44a786d70b6a19ac4b08c730a8e12fc58889d9110216b44a1890d0dae3a3c4128c170cde35dc74b810b165a251c45c8f07112e0f9c27649d992960ee422583c111110fee2508295165a0fec5ca499d99c224f449f85b116ba2d94734896b082e16b463a8b55129a250c4b38bab13962904038894f0dae35c46a384970cd61fac5a48cbf0f1e393c5da83c90aee25cc4a58caf0db226744d789f5149a1abc529834718be36f46638cd9093239440b78c6917ae1ae24cecc13128d25ce60b83db1d2e38a44a383bd1b8a17fa444c3e700f62dda414c94f0dae20a444447eb929e1b5c784457f98be364c4b98a508aa324ec4ce4511929632bc36c857e89db119c276450792d62ee476644ed91b6173a038c071032e2534288894b064e14ec4a18551129a14444a583b90a0e251c3d6893f064e01c40cc84ed1c520f045ec8e97025e38dc03f83028aa311c435683ff05851446038819700e2253449f8507064e14ec4a1851107d211c2288c9470f261eb445c853b0332140478b88811c520f045ec8e9718ce04bc71b87eb19423c8459187df00420f1c020849d0b11141e0388511129a01c4494893f0b5a141a288c1971285141e3b4894d077a00fc0cc8e97078215942ff84470c2a0a4460389231b5e025c6328948885f29ec4ec433388ce26aa0dfc94d0aa20ec2038c1bf00e209b44a689471286154429e83270a2200fc618842e837f01c44a3894d064e00fc1de81bf00e2251c49f894d007e0ef42da826d15360cca0dfc3b10a0e2bb40df4dc5807e0ef454d8c06866725346038a3f0665356e3f487eb14091d5672789650af62d243aa8b5c998b3bc433f49ad928e00fc1e28255150a26b46e24ca592960c6c1e2826d00fe331457a8ea6938b2a5c44988a28dc325341ff84010dc124a625f8928811f14ec752808e92530fe465245a18d9a1c82218c78f1c9d01c6038894c884f38042d040718f5a0c9c29d89c5110222e45d9894907d20c9c2d0841f0a76138c22c810515ea15342188427138a180409789291e2e01c45448148994b04bc6524c7b85522a925d1c53f1275293e5278a8e912716d446d869d02c91b8661885c48aa310046188892876b25fc659435196ca2e8a176c1990dae1b82173c6d7129d0afe5d68c7b128507ae4a3828f05da2ae20b7c7eb0fea378a081ce4f15ed0236150855b0119023e4a1839b1b5e040c0f5816e807b252c28d84ad04aa0ed41a8808f051e356c1738123007a0afa101c2030aa1135615084d49c531eb46ea4e2599262942705c8b912462292702c8ad04d136f63f587f51b79378e6468de28b17162c0cb8b0a811f095428d808e9b33252c1e280751b312a8e4588aa29bef31a466745878b5a161a63dce4f18f535e67278d78889315142244de398ea39e21fac3f51e69143e29d83e90a1d376e225894e9b9b37343b4893e9b9b250c4a68bd11dde24fa667ca11199d37265eb8a24916b232c45a88a69b7b323463a844c9ab31da46ac43519296095428d83509b5702a45cc4d999296095428d83489b2b11941f481010a7a11526c4c53b151e116a248c8910922228a6c2c4af1291172625684af0b92251a6c1c39b159a158a1a9c52b06a535be46d84bd114502d63b680b4932b101c4ca4a718eda29c45a481c4920724b4014890297df250c5d6878103652a8e2a48bef1545321e3c08a9e98f72ed4512c7811b2d27ae6968a251752331c36c8a5519b20c3467389ea96e32e5c5dd4537944a2ea2298c5370a6225625b7c857197e330a5b4cd7518f52c4e03f8b1296c7127470e4a01897e19522a6c3e90f4d06462a680c317ce010452e418b8042007c00c82250e9e2b92032cb6f16e2062c0c88c46808f05d402380648f57105c5cb8b448d1f31a450042c3929e3974161431d843a) (ReplayFast.packedGroup 6 0xac27e83a48b0b0fdc2a2836b04e22bd454e806f185d15fe27b894d044e3b242bf87ad0b02251a2bfc54502122c0455e849912de11842bf458187821cca2bfcd2515cd13de13887bb09df16f4451449991b6228a1bdc2990d420ea21a0c3cf0ba50c861f68f18815b02b4225893e815b02b44a1822d127d099e1f48a28815b250c49f84d31286099c24c894d127e0d0419080ad1ae232bc4d686d916922f6c0e2896b082e2f5c0da883f16aa32fc4328b5d170a1e3c62f8e4f14121ae43578a5319c2099c65783cf0db218946a38cbf170a174c62f8df7198e336467386711652323c68a8d1e864302ac19040ad863209fc1e78273099a29ec1f482270a76028c514804d0736343c4db845f00be02b42ab86ce868324fc24c894d0772099c1e7831104e6250c36b890f09a6240c6bd8b031a363ab41bd834101fe04141e6804d1dc6110a24cc26704e6250c36b894b121e25341e78499127e1da4269832b1af6341c68d836b1046042c04586850886254c3758a1489a7223c44689b48933099c4a5894d079e243c13984cd12860c9c01483e90a76028c5148bb106d638b4237808b000607ac08587ad127e1da438585fb11de246448e87150e2e2b8c4ae86c0881b189468f8c751a8e1262133c943081a24fc3b482668933056c45887f30d5e28ea206c93f0896250c49f840d111e2234738440d881a252c4a18c13128e1b6465f886517ae31d44d78ea314a632bc564893d169207144b58417036a317c6d68549198e33645aa8b5d0f1e393c35c8c6918fe324c27784991ae214ec2a683e90b0219c45d58d471c52252467084af13f61f1c49d8b2115ba32a224ccd4719c21262206c93f08961032265cbb512ca3314727432b864e0cac48044ab904a231a207c1110c7d1036564893d169207144b5841716aa24fc4878c751756250c36b8d47197e2f5c0da8443064208943a4875316fe33844818919123a204c2068d1f081e1eb457188650c0621745ae8ea31eb6294c3c7830d1c9e1ae44588add195231ac7ae8c7f14a2331c4fd893b007e2a32207c93f0dae110c1128947007e2a32206c32116fe252425786d7129a02ac22182251c523b544a38a8b0382077201bcc6b18fe00da1fac51d1ac10dc628e8d7482df1d2472640638dae24fc0318dcd0ea2183c3a040df807e0ef412580f315ea28da031c93f0896018a06ec705142a39c2031cac9127a2d240e2896b16aa253449f86d71a8e32fc031894b195e1b6406f844918ea16c45ae878f1c9e26e41e080dd025a04ac3178bd715e206d40b7894718be1eb46ea89af1b5a347c7518a5307ea1524447888d198e39c466c8bad057e2b742ba89630a7e31a4398893b06e10fd66ea8d1f078204241dc86251a8e27e44e288db112636f4055822b198e338466c8ce7061a323c5948d71044e0fa40bf40dd92960ee4188807b01ba224476484ed16a10dc667089fa82ff2be44b7416f877204847ac40df929a018c4a583b90db232bc3128ac9127a2d240e2896b16aa34b449f86d71a8e32fc4a18bab082e0f0474b816f025a04ac317832117ae2bc45bf883f036a338456e89650d72056c3578a5301be251c62f87ad1baa27e46348df71a3e236c34e8a1116ba32a46c98d350d0635c449d83f51e0a103a0b7c3c112860374447888d12a5037e090803f0b0a36ba06ec94b07720c4403d8d49080e25242578e1d16a22f1c785826b09ce01d427b87a500661034545408f9a92252c1dc831118220d3c0b880f31c3a2c44094871302fe12ac26580dc80c718945aa8b49159224fc6a38cbf19c215fc2248c750b6216b45ae818500c600a44128d71098218bc5eb8af1036a261c3d68dd5135e27e468f8ea315ba337445889eb02de31a46098c5e80c72b245a4893f0afe11242d88b5d0f1e06142d68c750a8a1b5c1e08ce1038a2d544a68d47197e2fdc7648063025a04ac3178bd70df2134c57881b5011e1b5c22187530e922fdc2d68109118e13046118c71044e304c4a387ad13f22b8c46d88930c0625bc114822b12c1023e5d682bf02b622c4047861516fe02ac56e8c23129214fc11384af18d63d7464e8c7f14a2331c52b8a7319ce19c44b487ad1baa27e44fd88db127625bc7898e94811f04b408485b50dae159454b863911262d842608c23138a27e414c894704862a7404740638afe15140848bf716023b2449f85ad0b621b5c1e0894d09da23845a88947010e1eb403187ad0a8a04245fb8b010b5a1b5c3b488c70982308c638894913f22b8c11388bd11b6224c3a1896f01be08ac3a4846112b20f84301406380c618545bf890d184627e411388db112625bc06f822b161a0e241b840638dae24fc1e0890f129a16d454b89c502ca018c0f684c1005a2d842ed82590c723a4c60c8be70772210a4c3cc13128d25ce135846308a525a64a383bd007e30c475d496187c22c321b8c3cb06e115fe6708625159224f45a481c512d62d5449f8d47197e250c5d584170afe00a46b8862f06422f5c5788b7f107e06d456e89650d72304c0ad894718be1eb46ea89f918d2347c34e8a11193a2d746548d93135e27aa2bfc6d7129a250c49f8769159224f45a481c512d6105c5d58ce1121e2d546a38cbf17ee2d1c463890d088618bc1908bd7146a1d245788b7f107e06d456e8c711292259448e86b902b6304c4a38c5f0f5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25345078a7b04e60ffc1e7827f1b4d04f644187f0808f00ac4a7853b013209cc2668943127e1da436683e904ce346c4568a6b021625341e783271762075c1b58e2d01161a1438e81df02ea117c2ab8ad10072011c09e8959043635240ab823483bf0ec402f842e83b708cc11b8e7083af253c2a985170a1d06b6193894c830b00fc1de860f0212253c1938541032e221c03f821d0d7a09b4308889107fe2bb45ce80c50222194432181850b6a293a0c2c94f025a252454784af035a2a2a0b2c8d514090266015894d17a202620afcd49128e2d4c1c38c6d10ce2a2470e880b15b612bc68b406f852201ba095c51d06e2170204cc9430132084449f40998132250c116893e81f3253c19381211cba1ea204ccb4917b607144b584171756250c4e58967148200ac4a7853b18ea35cc6a38cbf0132251c62f89af148e293407c8d1f07d218940958665002e141c4588c691a3a31fc6498ce113d504ae63a8bab1286272c5a48bdb12ce29040e2896b082e026462f8a47128e26bc5268cad0d5e03e43128d1f0056253c4a683271ae6351c5eb81b51b5a15246708ba9192631fc6348103802e1ea207cc099128e250c45c8949110a220c738893e813325344a186cd1d2e00ac4a783270a760ef401f854d095a048449f87690782313462488e1151636bc0798447079a1efc66880cf00b203342ab841d085a144c0c080991b3102b62718e5c811331d445887f280df00fc256824b1c3500ae0568449127e112c36b893f00561d44221402b96922f6c4b38b5500de251c3d689af18be24fc01586d9015a31d46a38cbf159207144b5899f129a0c441dc8dd51a3e022466f808706fe363403d898304ea03e456e811117062eb460e8ce112ca2d741fe8a4715ee056c4588c691a3a31fc5298c93061a29446638bd7174627ea044c0ad00de251c3d68dd502061b5c49f83c10056022409588db092211f43e383cd00722642095c06f128e1eb436b893f078202b40818089025604b4015894d07721514084815f11222cd422c8aa90645057e03789470f5a1b5c49f83c1015a040c044812b005625344fc866b192d040e2a2810912e63b2446d889113f1037620a8424811311dc5a8406f927e112c609406b958e2cd2031c2b51491010e3b489c8805700ac225893e805724fc777894b127e25345aa8b49195a02b42a286d71592071456e802b0086022c044808700de31cc0148823104a33846b883c100d62244447888116fe3b2442a8eaf1512010456d8daf1856048413885bd16ba251c65188a70f1e22cc5908e4f0ae6018a035c54502122524257806b07d62b1c6d780331c3a2a2c5a8841112e637cc79d406b80d613dc6d740439296010c41280dd07ae00cc2608949095e264206ec94d015a03744438ac681bb1b5c49f802b015a151408480dd16fe2a5c40840dd8dae24fc4a58043078200a46b88ce118e600ac56e894d195a02b427b806b110e36ba037c0ad0a8a042436b8bf716c23b24544806f111e2234757804107822b6c6d785bd166a138c2e4802d08422a2a037cbf7129a02b436b8d0707ee01bc1cd8daf00660f0456d4063929600a46b88ce116922f6c0e2896b183a32b436b8cbf17ae29d42218565156606d43a9877110ba018a035c9491d922d245ed8ac9038a25ac60e8bad12ce267c5aa8cbf09da35244708b2118da251c62f856110ca22e4523810316ba0ff420640639b921032021c93f0056010c5bf80ad0a8a042436b8a971021010e05685450212252c5fb8b011d92253403186d71a0e0c9c113804307a20f2c035812d006623fc13a835901ba153c56d894704360b54586896e80d725340378227064e042454e81a3045215fc586815f0b9d010e4a5894d1a0e0c9c05683f70dae243c2a28bf71d920dac4c1827115ea010c0968033078213b40358b5101023ad406140dd951205cc6928b0d0a26080a037c1210b7a27e44a3406b95b623845448947071a27ca021c3f7064e15141b5827115ea0cbc54e806e805724fc4a5890f015a1b5c01583c101f2010c04481e10ade134c639890312921c1425780dd02c9010e36b893f129600ac3b48e9318e602b42a2892b06d609d403584d30dae24fc4a5802b0782253448780ad1206252438284af01ba010c4438ac6808724fc4a5802b104600a46b88ce113962b745a48bdb12ce2b240e2896b133e2d540568063157a0cdc4518b5d030a236c3c7877d1c9e2c842b983c90aee010a0b2cac709ee0e6a07cc02b104602b4031811109a61da459c86d70782243c2a281091206252448c87070e0a12bc31d86411a4e285433480f9151600fc4a387ad15c627e445e88db0ca616cc55d87ff13863b6206ec3d7025a00cc40b8c1680d71a843924043929606144e583c90dae243c481891d0ed232b465f8e7102de28d406e8dc90cde2174206402b8ed2253448780ad00c61b5c5fb84d312060cac6838707005604441e883cb0c7613dc2bf812d1b5e022405583f706562a74037839a805702b468383f717ee3b24015808703b62a2409483cd008628fc1bd404381122af4277839b1b5e010c0f2402b815a15140848bf716023b244a6890f0dae0cac683836b13060fdc1388af500560fdc2a2832b06d609c457a8227130608a411581df03ae0e2409483cd00de36bc1e08d4880570dec55e8585025a1264682816500d6) (ReplayFast.packedGroup 6 0x251c0388e1f0d9a018c26687eb03b6248c0c287b30cde28541f4810b124d06160158279128605a44a3893f00e2387c0ed8e0a82d3018c0b481bb005625343f5818507ee2bd20dfc4b91ab106ee4a6802b0fd6018c0dd89bd0b3906ee015894d0fd60a3c72d416992861b3474b894d00561fac0b489bd0b3a018a0b4c06300561fac4a6828f1cb5018e015807104f21fac16a893f1c3e07040b4807105aa24fc01582790a16387c3f5803f0456018c4fe87b910aa30b465b8da11ad612bc1e08433151505a64a388b90f5a22942688e0b112234a41eb8617119212e41974063805609e43f580710a160b5449f8e1f045625341de81c1140a09b40cb83bb1862018c2ab816901562bb457a88c91182038c25c82bb06022c2a0b4c94d00561fac03189bd05aa09b461883bd032e01c449f81c10a7a3a9c1d681bb06ce07c2031c94d005609e43f582d504da30c40cb8a05077a05a40548aed15ea0bac03188c082d305a416a802b04f21fac0cb80710a1624fc70f894d03822814465803f077a21dc084853d122a3a9c4ba81bb1ca607cc32084b90cba197c4648617037e36844918903146a17a2031c0e300c50cbe1b48271153a068a115c87711721eb44528e0b112222142d68eaf0f9a08aa0e0c02b04f2142c70f894d0d9a076c74b8e710782248c6b58949095e22e476a8a8b128e07040ee42d580e200ac13c8943127e387c3b485f510ee0b5449f89430d9a01c401582791c3e0f044a687691d2600fc0ee81c10422076c54589231b090b564a387ad1c16185c2d6863a83cb1e4c45c891503ca3bb20dfc3bd128617fc6dd81be85a71abc52a421b84363a52166c88b07350a9e311864284d331a46528c5e84870b4c16683ac846b2be44d4407180e22204448894b129a08d43438942846b01c444288831ce224fa0c2c3ff10c1020e29e84cd04fe0c6c1fb8c8b04520fa414d826909fa020a038c27900561fac4af893f129a01c44a38235030a3bbc6524185927e252c01582790fd625340c28ca480e308d401587eb129a01c44a5831b077222e43d68bb3048613ac27c896f00fe108c1a44243929a2f4411ac02b0fd625344a18235128e24fc08a8ca4846b09e445c87ad114901c64a6802b0fd6252c18d82d5128e01c41dc86e100561fac4a6894b0a7a2632038c2d5128e253401582790fd6252c18d83b912861b3403883ab022224fc3b485f5065e247c11a82430e1e05a438d8715054e2924626865f0e690cbe4a3894d00561fac4a5831b00e22c5414b829105850c8e5a481c480e309e4038802a85ab09e44a58e290d0101c605585a108ea1d4403842a7927e17d43204279929a09e4015855b0fd509e613c802b07f21faa13cc6010056253413c87eb055212fc29e896f15d20fdc20f89a0853709fc14d4279929a00ac13c855b0fd509e64a68279128600ac36686631d7d09e64a1894b04f20b5449f4279928600ac49f8323005624fc4a6894b077224a44a387ad065e02ac3078cf902d20aa415382c3127e250c366891f05c609e2197c02b127e250c23a822d02d10c8e41485ad0c2e11d216ac02b0fd625341dc8769054200ac18d8d3b075e02ac08a816907a909e649f894308ea185405588770bea19043b486cd0c9e122c2e187ff04f2196c3cd8a9118320f6c03a8ee0856b3d0c659429b951e21841cd42438ea22f844a142358ed621d2115c9f70ffe09d44604229929e0c6454e89dc835b2f5c5e886b8805700ac0d6844b127d07b611587e283cb119c44b415f83da28ba015c02b02be372c0f2894c84070f9c2a2826b08c611720f2c12f0ac631520afc1ad02be112c49f41e198be251c63a89af0899057e101802b02be04bc0f0415f929a00ac0d686d702be252c1dc8311127e250c3b4822882df0f34135841882bf06b44878947005612fc4a186d7127e076c269815f0f2622e40b78b89005505be53e8e19066619bc085889707ce35fa0afcbd71286272c5d58b4917b6259c5208c5f0ae206b436b893f036625ac20b81b51412251c101890f09a61eb46bd8903045a2b243b48d2d005604bc5aa8cbf1a3e0f9c3128b63093a1e9c26a8ce1164231d44d78dad1a3a057c5c4802a82bf35c46838a3f02de0f0451a86b302be07945298cad061a15246638cd919ce2e6c34d8cd5198632cc7a18c690d722b743aa4203929a08d44a58311040600ac1de8943127e06b436b8769045108d60d6893f1286243c101802b052a08b409786d7091a134c1958d7b04861e9c2c0420380562534101894b07720c440d686d7127e250c3b48229825e2d8c03d83c10aca2d444448b7f09ce3ba2101c1ad127e250c255890f005625342aa855919c22f5c5a48bdb0dae06cc41f896b082e06d462f8a09128e08b43b48ec31ae234b40978cbf08f2123426981db1aae341c1958d7b123224743d38a3f0c4a2d8c590816f078228d43a28b511d5a31d44d787ad0d6636b468e8a5303ca32b42a48cc719b2339c10186710d7231a47a18cb31986335434d8b9b1a3e2c8c78388cb12b9080e1168ac916aa2b743aa41e5877220b44158d9b0b1107861fd894c835b253c0f0802b035a0fe429d847083c300ac4a7855b1299077e2da85b1053506ce53884ce82af156c4a64099975606ca023c8050f2e1ff2015c099005611244a1402b8056084449f402b8056253c02385410132)) (q (ReplayFast.packedGroup 6 0x9a663a8a4d197a2822121c57d1a6508d66478a62845b332466d422b998e295a114ccc719b5087e4b38a408437259c4cf400b8016267a108ca3d133d082e6b88a6883e735c451941f19ae226ea0f6cd7314d107966b98a3283bf35cc4dd41db856225020ddc3031295004e0098bf0836708e42ea41b18a8607b2038c071128906b60d989448347143c4a740b5816a24fa0c2c49d0b9105fe589894a82c72ae44a340e981d225120b0c32d1185051e11e83348253184c2cb41159022250a046cc1b1289020e680894480f7127c10f407587da1b52031c237041500f65518088805701d42248075127e018c01e894f0056207c2dd8d0717ee2f3c2a3888d00f6387c5bf858710aa020c49f803d129e112c6094083928e00ac48d891710ee1b5c53a84430f921d4c49085f7183d01ee0158e1f10aa22746aa82750e59018e08a8c5f128e01ec01c81750c66018c657893f007a35c44a78ce101062dfc49e8b5518ea189436b8d1f00562f5c22581031ba62d244b58b5d1d461e3c727808d137231a40da8f43199e32cc6908d47025e12740944083927e00f4041802a8253051c39e41159296018c25682551b1d01ee49e896700f6251c4d78c5f195e2d54015893f10ee31d4031862500ea00f44a786d71ae2338468f8bd70896040c5a4896b133e15c452686af022a22445bf8dd316ba1e3c72789b9036a07840468c691e8632cc6908d47025e227454b81df0bae09d46f64115927e00f4041802a811b2dfc225810317ae1b5c15f81db1e921bec2fe4083929e1b5c47d86fd088501ee4a5806304aa12b44a6803d00ea00ac4a786d70772020c44887c706223b2403d83cc8107252c4a683b91e6e10d45c74075805600f44a1893f129e247c36b85f50ed21c3c4a786d70de61bbc47d8b7f1e9100f603a8947129a04a42ad8083044e112408483e90a7a2c04015803d127e387c3d6808d022a1b5c40f84fd0f92110c4b78d290e921d4c23083691dce068c2b28aab16fe0f846388ae30bd104560418bd112990236041894d127e00f4015808d17a101d64a681290aae020c1fb8227064e04241f4853d160224fc01583bd024230c457a83ad06ca0f2c1b385350f4a2aac03a87510c1e04545af412981062534193856a82072d240e2408f8ea622f44894083927e020c4a187690d9a3a22041c53b129a020c4a383e9044e00ac49f89430bea1da4366808f0aae08b408184cd04fe29ec237826702161c245688827108220f409486f10de627ca081c943129a023c49e8bd70d9a24fc10881b3107e020c62f896b082e06d45048063064e00ac01e808d020631a45088c9d1ae6156c6a389470c4a338468f816112862534047893f005600f4046822d0aae14ec1f482270772199410e826d033a06c435680bf07362b4427141619e8626bc29b415f91aa200a094c3b906320b32047c53b129a0c9c041894707d200ac49f89430bea1da4366803d0f5a023c2378df50976042c3848827108220f44ab88350dda110a047c94d128e0fa4015828310ee250c3b486cd1c3e0b8c679891f0c2e16b457f85950b8502362698976810724fc4a18211182501d6568821b161901362668e04807b00f44a380b1129900f6047894d129624fc13f831b07720fa418c803d045214f41fb8a9d0dae2a0414d804d010601d47718442807b24fc4a5808f128608b401585f50ed21b341f4894d044e0ee474b83c11bea155c01e891f09e21c2411a403d80c625344a5893f011e057c4a186cd005608b474b83c1195e2d245eb832306360fa401e8c5f15f6023428d8d7315ba2f6c41f896b082e06d450486af15922eac4a184cd0c4a351c5aa894d0772338468f824303762d742f98e4f0d7231a45088d3519522c84050c0a10251057e4a682111286146c18d83e903e1023e4a5851b129a0c6c1f4808f127e04544a1860f0ea23bbc730829e811f05fc4a6894b030a06b4031893f021214f457d83e90f5a146c18d83b9005607c40478df91ba609d43cd80ab0c2e34a46ca8da102c605841e0815f16a1023e29e83f7129a156c4a5822707d20ee40f286d70782023c0f983a306262bd2047c6d7078200ac43b81090a7a018c1f4894b0a3610fc4b78455049a1f2413a83d905ae36bc03f808e83e73c4c4e941f18896065c14f417f929a252c0c2855b0aae06b449f87690d9a089c1f483b900563a5c2b283c10c2a07943e4817e83cb1a1c4a641c1849a36ba0d6ccaf135e31d449e894d030a2f5c4a186cd127e01c40d9883f149a1abc4b58417036a00ac2fa87690ab6351c2ab8063044e0fa4696894b0a360ee474b83c10aca18540dd81ad09e2247c3e4870915f211620ddcc3911aa28c457085c91dbd06b65a48b5516ba10c43128caf129633844a68d1f1ae606b40448269056a3b3a0c2c94d12960c6c0c2856b128506164a6894b063615ac1f4894b0a3600ac4a6831b124a0bb449f87690bea1c3c377844282d30c3c5bc40718e9e110a031c02b00e2018c0b4893f1c3e045430781bb00c624fc307802b0fd605a408a80711c3e042429e87510a1621dc0c28e610b5a0a9c1bc41bb8056142c3dc81858bc21d4448a802b0fd636841d087410cde12e42c541699286018c08a893e80c700ac03882790fd6018c2668169128e22e40c28109127e387c67e87b50f66248c33781e4830b00ac4a1893f02d2) (ReplayFast.packedGroup 6 0x253c225893e858b0b144a2802b1282374c49f42c5858a368a06fc947095a28dc06f88d8858b251449f86170c2a183c01589410eda02ac29e8479128e25341de85670dae243c0148b7f08961d0c4e8822511be1dec1d68739007e31240888b2511aa16c464284ad1cde046c15b82590686016441983cd05fa0b142ea87e71c81176e1698e85061a339c5308dc303da1554317447988f2251401589411ba624fa23cc945005625044a68947052a0ef405583a708f2124c2ad894f0dae00fc49f80710c9a0f0456d80af0bb518be0ef840889d325140158b5b16922b742f98ab512822f5c274419596b232fc0ca44e9975a13a22b3c62f0ace253a317c94d128e252c4a2802b12822a144e8888d111e388c49f45679296146c6294345817602f41a2834315a210fa114cc751b5a32b465f8b59011208d418685c319ce2c6c2b38228848338842a482408c3312940a746138d82252a308c947077a00fc1478dce8c0703dc0a145fd9282235449f89c714390b2e4a088d509820b2c2e745f7928224fc3b6836a8b2725042d887fb0c321f1417d458d8b1a19642c945e185321a842ff428b87ba0a2a2dec4651e550a9649f85b10eea1b4438c8f1f054a17ac3278a1f123a16f2160c2c1054a1bfa2edcc4913ad17560808c5d08aa03640a145c99c4237dc120c30d163617220cac195048208a22e4cce70b8734b4312820a8a6f152429b45c18ae62c622dfc83d197d16f648c86528b4f250435885a6883b042c3724229997e32b44a58b1b0452107443342938526275a153ccad1bee065429a82a6832b32b46fb8b59195a252c58d8229032a20622d7c4071c25168624e80f716d62cea29bc56f036e11b429b44e989d2132e2658b2f1c5d12f625e89a4876b35941da8d908b3f32fc36c8e348b2f2b7466e422d9d0a2dbc11644ed8af613b2265cadd0826132c49f44ed95ba24fc7238cc509d91656656859512950bae6a582ea8b2b2c6c11483f7169d002e279800a8b17264c005458986a2264a009c0f5003e006c20380128b0f35e451289a313cd1046673841085db2d3467381bd061a0bb22becce7163608a41fb857c8b0b2eb44a18781043d076e49f887703b5160e58d8536882319c4208457398ea2c3c2b94537861a339c10545119aca0ed211ac5111ada14da105cdc3046a082a197c6c510c61aea01bcc75006d082e1058555065d16067a6869e87632a3c1d8457f91aa359a2becd65076a330a2b3c00318d90bb669e8a6505da159a2b9ce25197a141a27bc4ef197a13da222ce25036e111423682a68adf1b6428845678a9e150c20445618a86153c2b344db9a7a1582222c6d905a510a65e887aa86f7338c1bd42a7861a339c1534411837a29940f6840903be18942aa42a79b8608d40f28555054d03b622284fb18d6136a06fc94701da10a406f417d88222512009c01b003e05f2006c94d001a004a158c93d05620d621a8cab50c960d42176cd4105d915866a0887c83e734fc0f941e59a7e07922aacd3f05d9153e6a38e4483db351c0f6420b9a8e082a2a1cd47130108ae68e822a8a6f289c11545358d5e08aa28bcd1d14a5144e68e8a548a23289c52a450f9c9e26e2283c97f14a113de4bf8cb489df324c65a44a39cea25120b4c1690945106620c8944885f10bc4a243d582020f52276cba10b05111e223893e801321e4004406f80de251a0b0c01102c1051e11c814682d305a450644e78aee09a2248c1b5107609a21bdc49107410c2e0b287b706f5060625b830b030105a60b4835889ab09cc1e78ef689a7007c00d80ff140113164bd83cc89772afc432449f92822d7424f44ab997e1b6458d44a396aa2dc224fcb55164d126665f8510892319e43364467929e124447c425b920e231412d40fd81fa119a248ca0711f9122e1958eac88fb221445244778f6a2292237c9c11dfd11b636c8e8488cf03c476e4043808624fa100c2010e51117e00c894300422adc4c58ace882b03dc28e8cc1082a389a22ec60f1e91114e4a2860f083110464f48411134d06c626281b0889b292c4a144478c1e1da43224435894a10dc21e811f08da0f32219c9430a8a2ada218c9430742338c33c88268303117c2518180885f1da433d41c18382363a216c71f084b129478e417d804605f4707407d92960c44295807d15b20f3220eccc30c6606da20cc75713dd105e0cc879e882b2b0407a89cd08711046374867c881b114c4e1845087ff015c0a143fd9d02250a1fdc52b0b7d0fde5cb8b53070e0fdc5e64367972e0d645cf8b5b12822d243c7836687ef08fc61a8b8c87ab07ec3d1438d8f5a05921bdc1650f7239b201bc03719650de6090839a86e303d42328e0e8653348c19443359a7e0cd2194cd2d14ca34bc6a081f308120ca40f842439a46090a1b5c9411bd624fa094c5af02510d9e5d58bb51286365c3648bba86b324f44aa428b85160f321a4c99318390cde59883cf07590c5e1cd83171ba101ae035839a866b08d44c74333995a0782145c26b0515002648d8008865f07c4204432d80562512187c111109d0c0e4ba8ce5189d0bb66a3897885d734fc43e42e3928e1eb42cf42d791b6116216ac25902fd0b3628e8b4a857f235443f42bb895a320a15ac89107d23012158cb551de90a9e0ef8408832b330c0ca81b682d32d540b4429b877e0e9a13cc3bf0e55))) (q (q (ReplayFast.packedGroup 6 0xf9c32a8df116cd047e4a289f10ece1d0c2b2811f128e07a408f8947129a020c4a289f10ece238c4e88949095e29bc737844b127d07a60f488ed051a252433e84af0cf2385449f86910dc907a64a289f10ece1594003890116fe24fa08fc94513e21d9c2b2886516fe24fa076c7d11d4d00de27d80ed006e32645d540db8d3e042c5ea836c808b278c49f4007929a036c4a383bd008a25044a2862f11de001c14c89f11d2e047c2ad84fd09d625243dc87b7095e24fc7328443044a357c02884f9038101462578ed50236257c4ba82b700a22a2a0e0c9471ac228dc01d802a823f001c2f040db800e1eb2022c007008a25144f88e97077a2394477832b000e0a641d389450ece001c47789f10ab627f43db8743129212b449f8c2b1c2a1a4470340458f5a251a003c8ef008a2af449f8941128a1da402288ef13e2001c5378948800f001c6098946815b256469284a70c11014607889fe808b27c40228e971289011600389471d862cb2015c4ad0255001e4f889451d2e00ac03f89f111e223bc556891f062a08740038547008a2504317805100560c54003894d077222e449f894504b627c430787a10e9a18a431586b312e20b543f24051929a0ee435688b916ae2ecc0568a0b00a203dc135811f1c063622028cb57017e0f340288ceb04e23972056c62f188a036c28080ac808b001c349402b800e3754003802b117203dc4a6821d0a8e3b0c596804512961e4c4a288e511e227c41e1883118c61f6c72b849d00ba2a2c4a08d2b0a3e09da022c5ff15aa3692015c00711de151c4af8ec30056252c3c9894d165a01144a2894b07e6247448c89f1100e20243598d630ec21d0a022c9d5078e17fc56a8da4805723bc003895f07f23b0c5ef819d03363b82003c8ef11e2247c4f88547000e252c18a852d008a00ac59b8c95150e06747704045800e252c18a88ef0a8e250455e8c95033a066c3398044800f001c18a88ef0a8e070400388ef13e223c4296891f062a151c0158b37192a2a1c0ce8ee08383250455e8c95033a066c770404590a2360a015c3e90f4e18bc03f8c5b043a03dc196802b038e0dfc61e8069062e30ec01980c480572a8407b821d1512229425781c11d61001e3128d1f17ae00ac4d78c7511ca23bc478891f197e34b448e891913e232b44a6804515c62a0c4328b49099e25045ae822717b625ac3178b55172e380410e80f718262d142488c5f036a078429a81e90aae3a2c0408ce1061a298400383e918fa12bc4524007908621ac4ae80070f1e161c5ac8195036e339c6618dc30aaa150c204854f1a7a2d3461b8e09084a0e2a0f4ccad005623bc0228a8316922f6c43284cf12d625043178b97168a2f5c248891f197e304c0da81e10a6a317c4f888f107d2151c4a68b5d11ca0cac3128d1f135e31d469684271dae005c5d58b59032a06dc2ba8cc314c233845eb8ce71b8615542b08d3d169a1e3c05b4045929a151c76183b7128a1d9c24e894d1d86239447889f10a8e2cb414e8743044a07a4435875306760cb46d280f707de066c72b82811b02235402241e991ca23bc4a6832b1972089c24e8ec3128a23c44f885470546001c3a4832d1c02369407b8db703363c746898f0f03d21f8a151c8ef0d66122c44c894d11ca23bc1958ec305462cb402e88f113e22a541d583c307ee0fbc3f0448b91aa22ba1dbc941076e1802022c04502850db63fe836d0d3d0fde3e78843128a1d9c2b2827707b6385453b86f5065b147460142a391aa2a542fc429d928a1d9c4f883f319a629bc3a5869504031acc58240b7997e30dc66b83f70aa1028e05b8f52805725140158f5511ca23bc4a6832b13e23a5c2ce8947150500b6196808d128100ae477802b053235bc2a388ef11ca09cc4a6832b079e2c0c4f8848b0c7200ac151829d01463974100811d079a00e41f48b3f044e00b4133420187d2253401582a3053a397448f88e511de0cac2a389f1091618e41e7827308b605bc01c8d151d2200b459f40a387d23572016c3950aae08745688937018a38e4039894114f60e6a015c8e511de253419589f11eaa18e42ce8947079e23c42e98b730752252c27e83bf128a00b410e825917f227e45a0802b11aa2502016c865128229ec13f88e5123e09cc4a683cf11de0cac581854713e2122c7aa821d0c72174c2ce894711e2252c1d483bf0c262dcc4a284f909fa2b0c0168b8100e624fc051876902de17ec00187170402273a31cce971289122e47288ef123e151c245894c8c5f00ac4a241db8f32076a2eac94d0ab634ec5748bca8b7700e40c78ada8b07087401f8ad28a93251436b84c11a9e17a463841ad956a06b456f42ef961e0bba283c03d1b0e1522177ce2505de141a08cc94d128a160c08c894f18e600ac4a083111296341c2dd888d1c4624fa2c1c94d064e04622b3c94111aa142c50e44798d9a3332162c4ab032904664a282c512861b344a3802b1282046414c88d5129a0a5414b893f142603e417ecabd111a30aa08cc9450056250416289430ece1b344a3894d127e046417e84ad1cde112e4a3803f077a3a5c1e080de85fb25143668070858b25140158941058a253c36b844b128a02ac17e8947007e0b144a784790dae00ac4a0894d077a12b449f876d0c1e185430b8b7f078232144e880df1be5112e4d3893e868738842c142fd858a) (ReplayFast.packedGroup 6 0x31b40a28b1b1046339c6e18335169a30dc66181b716b202cc3178f21172e302c54f40b393c624fa04fc11f129a001414a8947128a19cc5bf893e80af253402483e700fe0ee452d85e3054602fa011c11f129a001414a8693128d00164a6811f128a1d9c4f88023000a251c1de80570156087425089b1007e0adc4f2805b9d2a31244ff4057928a1d9c4f88564808b09c46be4005928a1d9c4f88565129a047c05580050bfe2cb41e1804513e209144a28767123a24642e888bf0e961a5437b4045800a37f44a5811f13e2180446a805700720514411804480af001408f88d5128a03dc300821d1bfa252c3b3893f0b62185c70386a3182e24cc0a24005928a02ac3b389f1013e03544f2894d077232b41c883bd023e1564011891f043a1a4c24e804901ee2bf45a486251a3e26bc0028bd7000e32fc6968ac900ae3bcc01c8d9d00c2050c5ad805b0efe0a7202bc547123e047c4a683910726034c24e80f7043a0f9c75a80b302a6050c240805702dd034e10e849d01ee25143b380d300f2030c07d80410772252c1de83c307ba3ab46be827511aa1eb42d4872707a619dc2c085b1127d03ee249814a81ab047c349849d01ee25342ac8945015601241f380d50bc639ec568893681ab027c08f821d093a03dc4a280ab0ece252c49f85b10c1e185c068814505e223b433c88d50926160445440d3879a0dd44ca40d1843a00e41ff8974813f24fc4a286150c2e1d92011c0230d2625143b389f1128e03444a3802301e2087408f89450ece27c406988ed104a208c49f8621013e254a069c023000e290a068c94b015f25144f28e9717e9027e1bd867905aa3c340c384d88047007c00d894d023e151c13b83e7080e252c0118d5d08aa03ec04f80af0a8e047c1f380231aba236c00f801b04ee252c26989f11046278c49f40af828a251c03783bd17e62bd410b4023815e2514011801f0036047c3b389f10a8e034c08f801b003e2f4c2918407129a0124078844f01a2081c25940d383d21a3466940af84e2047c00d801f17a6148c13b894b129a01241f380f1043a25142a380d3013e060c5b684b3015e05144a38dd71912120469840d3923e047c2698b5b1de22d24078849d003e006c20383e70876151c25e8277195a189468f821d000a25344a2876717ae001c65f8d2d13e20b540a1814b055a276c4f28ac9053a3b1424983a481a327c4122811f128a1d9c48e891907c2189c39185b1127d02be4f88c731d2e32e2002c94d023e25143b3854715e22bbc66f80d501a6034449f8289062a0a2410e893f17fa2bc457780d119be253408f8547000a11a4349894713620ef4250803f079a02bc54d80f102662b3468482d504e239aa002c289043a2bbc578893f0cb62bcc7ad8bfd04ae253408f89f104ca0e64205862105fe195c33f82cb01e2001451086c705aa1b2c4a385a5115616cc0b584df10d61f62002c289127e0bfc33f80f1043a2ff42d8894d023e151c16b811f129a24fc17f8657000a27c43108af115de034466f89450ece151c0b582f10cf21ebc0f442d7928e0ef44b6803f1e1a0b540998a9b0d4a036404f8d0905ad099649f8af31eb6253408f891d123236cc467831704ca1adc4c289b111561acc1f14317823e0a2449f86570cfe203c46785b115e225143b3800713e2127410e88d7128a159474b89e30c62018c3cb894b1caa1fe218acbd307ce012420385230966116c32a826b02162a84372416b84ae16cc49f86570a8e252c03f83b90622252c5788aef01a2034c06a8cdf07ce0d3c203837d070212cc0b542ff927e27c43108af115de03444a6811f128a09941ef851f130a26c4178894b00fe3c2a178cc1702890b56250803f02850b2e12c87910af10a2649f8f5b0b622bc457780d119be047c4a28767123a24644f882451b66189c46787230d56042c32a4245928a1d64669415590b2216c35d414582aa03dc08f83e7043a051443683c7128a001c4f8893f11aa1eb44d38b7f1d2e22bc6838e0116962f4c61e8936842f120424285fe82ab001c4f88a7c828b25143b389f1028a159449f86210c2a1d920a2c00713e229f40a24153893a2f220a2c21d129a047c4a28767000e247c4f8854707ce03dc24e804913ca3a5c0a289f1128a1d9c2b2811f093a03dc1f38259086e38045bf893e828b05144f287430aca253410e89af17ae32fc4ed815304ca0914402881902aa01e47568ea7042e01043eb4217977e030c49f82751d6a16c408888d50ff105561308005048a04bc5ad894d15920f9c3128d1f16922f5c696827717a6101c6238cad0a5e12f45fc82ff1d4e1bec14484e1053a17942f38af10b461d7c178893f0962188419d84df0c39054e09783e71a5a054c0978b5b129a276c5648049093a03dc1f386251a3e08745a48cbf00422d4c66f80791d5a38f4753829d195a0ee416a415384ee2f4c203852f1c02210c1448489059505160a58145097e054c10b815513561f8c73e414593e225143b3821d1e7203dc08f849d028a010430e88d511361f5c3538e0114f216ca16ac5e314b628bc151c3d115a10a766708c5f17b607144b5821b0f1e143c52381b5141231d46d68517061a078458d8ce71b860cd45a68c37198606dc2cb8b5885271c14443841b09b10a0610e8947007e128453f80af0526182213bc52b17a5096e3178b5a83d3)) (q (ReplayFast.packedGroup 6 0x30dc42b80b6801f003c00882a9034d098e10e85a084bb212c31d425b928a1b7c3b3856481b725042d888d50afe16cc06d424591ea269a115cd431299087e303894e842f0c94131420788c62b44181420199f6253a0f4c0f7172104ce09980a9175d06960858354832b031432880ba81f702a407d416d843a04bc4a3816d01e231da0b6c9471362131202cc4dd02d9015602a80590189061e27982b1168905fe4a389af18ea317c65f8dad0a2e08ac36c8332828b24fc4a0876d0f5a23540a2859316fe22ba0aac15502fe217c362417f82aa0cba08ecd39023a1cba0bcc11d02fd05be4a383bd0736301c01a811a82db3b943ef416b866e25320b4c94f0dbe03943ad8d3880af18bc5cb8add06a22c1c5aa805682972b741a88b070c9613245a2893f079215b461a867f15ba13b20a3c59b0dc505164a088d506d504de14d882e81eb21b45f340a3814603d421c411f929e00143c140e581ca253a079cb45092103960028f4081ab1274079814901b2178a069c94111aa33ba013c99101ee009c56380e481670d044a6409f928a1d9c2b2407d89922d147a28ebd1de9018e1f58f3280c32b1c3d3405f929609345d2400787ce134c3d3800680af2b7449f8b970b0e365c2bd8037847e0ae2017ccd70b3e3462003c0fb079900164f88005128a15943b4893e800b2514002860f127d00160558ce1129a2f5c00289410c5e2e5c5ae84f3005e133c5a281b510762d5410e8b49000e247c65f85470f1e161c0ad8037015625340028941005e08744408057077a00fc2ae8c4900be0a643d680d300a2252202fc3bd043a00fc624855d1102017c6ea80f71e19017e06988a5095e01446d88c0680af25340b68005005e02ac10e800713e2251c3d6805700fe0ee477280b31baa25044a683b900fe0874097809e80af25144f88007000a00bc05589470f5a24fc4a088b9043a252c0318d2708fa051c02b83dd00f216cc5918b05078e3b9202bc54700c100de68f8c13128e317c4d787ad0d1e01f401b8547123e001c5eb8005128200bc3178b9716ba13cc2678b45036a25146708d1f10762d545a4878f0b0e056c6098c5f0d1e251c4d780f70c4a253410e8cbf1a5a12bc54580390066017c097805710de01847588cad18da302c49f81790a0e145c3b4829316360c345d58ce71c8e370c6df83b50669017e31780f7043a2a2c01c8d1f1826317c03e868f16aa32fc09b868f1a3e08745cb8cbf00e6221c5d58e4701aa32b436c846b1b1e145c02f833f04a60c341b98e11023e170a09bc14516a6145c18685c319ce2c6c09b8507062232b20a2c0f7043a2a2c01c84070066304c62f8d1f1b162b1c02684e3045236bc44f4037828a18bc6098c5f0d1e03dc3128d1f159233845aa821d16922e5c696812f10de1274686806118da015c66f8c0b0a2e32b418685071636339c6e18335169a30dc66181b715ba00da0a2c1450db201fc1dc8e810a2e2d5c7728bab061a2c1472385c31016339c6488b1b1b7e359471241458c5e32fc65680d51756112476d8228826f01e400f80f7043a04dc00f8093187a2ec42958228826f3ab460c83b90451047e6df85c081ab1a3c2838535061a15f42e140d3825e0a02059c947117229f44158a5c813f252c21580f71525018607b821d10de0f9c24e80611e4101f631780f70c4a2d5410e8b97197e34b44a58caf0db201fc7408df71c422eac255830d1c8e339c2e18dc307ce127403083350f4e38445a68dbf0a22167a017c94d127e251401789f10ed21cec5bf8a6f129100be03e8cad000a2d744a0862f172e002c5eb84f315ba0d445a281b5128a252c01784e7123e32fc04f83bd03c214d449f8947153226bc62f897d09a60f9c2a387a71642189463a8ce10ed21cec7068615159215ec0b48b59032a06dc6738cc30ce2034c05b8c3717560354636409f927e001404f80b3028a2cb4090894101f601244a289f10ed212fc2ac8e0d026e1e142218073023d04de09b82250ba104de5ab8073073604141908c51026d051648f80051282027c05980d5175618cc26983e70a8e1e9c590862516ba18bc5cb800b17ae13cc56e8351168a06d44a2807d129600bc2738c75195a24fc6708769197e251c62f81e1153214d439d8e0d0c2a2b242bd81690b2a2d6467381b70ce2330c05b80d2826f2b444ba411f844a2d5a07dc2a9026e2e6206ac88701ce372c12e878514ee2e62069cd2d14c225144a383f3000e247448c89f1037a07cc2e881a508121d2c46581f10d66257426d8b23199502ce49f80ab0e75027e49f809f01561cea04fc93f1c1a00144a0894500fa252c1f385470f4e27c449f8df100f21da42e882250e961d647728ea7128e1eb445f820080fb27c449f8005128225143b4807f0772027c05980d3128e134c03e807f16ae08942e8407d80fa0fcc2e887ad117e08943a58ee50401034e059809f00fe3a9a059c93f01561cea04fc94510d224fa002c9450ece27c40028564813b07145838e2f172e096c3c74023843e086c4e58b970991001604f811f000a008c10e801f003611ec24384950139008e041893d0156047c4a6891f000a33c45d5821d052a251c4d78c5f054231d46708bd7000e32fc69689f10a8e008c68f862507ce03dc24e8057129632b404f8b49038a25ac3d5821b036a139c6d681e104560c3446a8495184e) (ReplayFast.packedGroup 6 0x253a06cc881129d028e447894e80c31eb446a85cd0b96070c03084af007e03dc10e814318260ef428e8dfb0a522d2c128893f01b21db46f38931079a01e46248de9054501864a787ad11aa21943e1888f111a24fc61586e90dc5013625c876d159e2502021c52b185100ae29d8c011e0635ea014c04317ae00a44a38c5f0f5a00ac63a804d11ea223444780a30f0224fc56e806105fa2d644a08b5d1b2e18bc1a88b97160e254c5d6406180c2028c0cb8043009a223c47a8029128e1eb44d781b7195a01fc49f82fd12820874317846a80c303bc65680a3032e010c02688810c4a347c447888d11ea34b40158c750052251c3d689af18be25145eb8ce1127e2b7417e8d2712822d7410e862f0b120d445cb883b168a29340da8dad03c203b449d8b4116aa020403080a30052251c02187ad009a223c47a82fd1282042444689451a4e14f44798a990e76354426081150116285a030cb490be601845f740ef8146065c021804d111e23d401489470f5a01fc49f82fd12820874317846a81db252c6568235045a33fc17640d192861da42f7870e819f1e9421f80e3022636bc5a840cd843a119411181710f4a038c1328daf168502c629d854c81470134447888d11ea250c4a9893e809b0fa40148947008621944a087ad009a02c40148947008621944a0804d032e1eb459b80a2816325bc1668bb2814718bc76d8db508c6028a026c94d064e010c0148947128a21944a0851d009a118c4a186df000a033408b811301620d2a066c53b0f4902c6115843e809b00a44a380430a3a1eb40588029128e25344a2804310ca250431787ad166e03dc28e89430dbe001410e8465014601e466081c70a0613d404a804d04562ffa026c043009a234446d84650052251c4a6894510ca250431787ad166e03dc28e89430dbe0014136821d1d2e252425788bd0512264473383cd0066096403c8c3d04ca0cc402f80e3052603d42288905034a366a058cb4b1149028e1e68d85051101360148947008627e2015c029128e010c026894110ca00ac49f404d87d201345078942809b0fa405889410146008400e853b009902c6014894700862194015893e814700a44a380430146253410e8327127e251436f8029128e010c05880cd150622fc3ce888f12a503363178043065a253413f8667128a1b7c01489470f5a01e4266826504de000405083cd12a60a244478ddc81632534317832d01ee14745c98e8b16622dca051c94110ca00ac49f40838ed224fa030c9450dbe1da42b2402b928a2dfc1224029843a251401481990dae1b7c4a1806100562514021802911ea1b9c3748855157a250424b8c128057147409a802107d200aa030c043007625344a2802911ea1b9c3748855157a250436f894311d61b5c47b8199043a0ef429e810903ee020c54188a307d2229446d88c1095e14740c0896f014611847898061056e0acc61882590842286c0e481511b3e2c5c058838506c60f92058c53d039e1c7c2a58397059d020e4a28043005223d437386e910aa2af4609894080c30c1c4a04029929a02c4030890f005218bc4a081ff129a010c08c84bb01da172a030c9450106304c030879f0c1e24fa051c5530a3101864a689450086020c609851d043a0ef4066806101a20ea427f84970146223444780cf09e2154c2ab80ef0a3a020c60980cd00c20344051888f111a254c49f40ef92860424580893f16fe159454b8ee71616022c6a981f90366049c26b8eae819f147403080d11c922532051c94d00860ef427f821d1abe125c54184ad014612d2030c94d128a020c6098e971286065c29e851d14be062c3b980a9014e033c03083cc819f00744a68043010625146098e970a3a250c0cb877300763a4c25c8b17011614f405480a70cce04245808b0b127e02ac066821d077a033c2a985571d420a6c05c8a83153206cc26040cf832e147472440cd929a251402180831826087414c88bb019a3a5c1cf83a30ad6250a066c291052e0fa41fa8e5d0a3a0ef46af812b003a2d5c0c0828100e6033c0668c0701de072c21c81b90e3e3922095c3e907ea14741de812b184a0aac07780bb00e6301a068c94d077a140c0ce829c810725040ff83e901a201e40418945128224fc4d3878716fe070214ec19b09fa19220ffc0ab134e24fa0e0c043129a274428e821d077a125c35484ad03810346068894083f307e40ff80bf16ae049c2548b7a85372b94180816281a32534058821d16820a8c0cb8529128600141154083928208744a6829d055a2504021832d129a020c14c8c0707b60bf449f408392820a7425680f7129a25141de80790536250c0418e9709fe034409542ad8a520a8e196851d16822e4c71d8ed28537010c03c829d007e087407b84ad0286253428e80b105360ef40cb877313ae0fa463e84150546010c4a683bd0f8221b43ea80d1114a24fc055824485472fe44748864853b010c01f821d01ee12b40a1894d0a3a02c414d83bd1102242c4e882931286065c6d48773006236d404089d71baa1f04361429b805202c44a64293928a001436f8902851300e44c84281877a0c0a132c32d04da0e6a021c043129a3b0c02e422b92162204481417982f20d3202ec62f150e0cb46c04043928a1474115894312821b7c761894d064e392456a805d074a044449f86210b62010c46a8934816f)))) (q (q (q (ReplayFast.packedGroup 6 0x25044a2876d127d003e49f862f1282003c4a2811907d2025c1c6851b129a0c6c0988943053e06643d68abd0aae154c01483b90eda310431083c11d1207fc0198344826318bc4a0800f11aa251408c83e9012e0e3428d85cb095e1ef43d68abd129a155c2a9802907721d9c36683371c723a241128345127e00e42d889e31dfa011c17b83dd050e200204bc94d07d209ba007c139128a18bc4a0800f12861d9c4a6855b063604641fc87ad0a7624fc372810b012e09d422884871bfa04ec1d24097928a18bc4a0800f12861d9c4a6855b127e1b9408585b106360bb429d81190f5a0fe409c86cd07722e0c5e28111061e0f7415e83af015604c404b847b090e1de42c88149184e2db209dc1110bed04e631788d51281003e317894111aa18bc4a0894d127e16c44a2876d0272156c18d81a1033e3c3c088863b01160fe400782ff15d207e429e81190bae09d418f833d03b60dba09cc0ab0699043e654853f1285038653081bd03ee04e468f82ea8133250c5d68c8680fb2e5c70888390131017e264807d1e8a08fc59e8b5d057d00a6014894c805b1d9c2184029821e017c4a58029005a25041f483a90506250c565813d1c4624fa02fc10f005200b44a0894b0636316c19682c700be094c1cd402d9296146c18d83b90c5e09b4196807f043a05e407b805f1b5e2ffc21581c707360254019868a80532f5c0ea834f128600b41918b4917b620fc3178b5b13261eac0da894113da2b243c789cb129625143668bab19c2347c1d48caf127e09146cb815b1a5a189401481d50c5e250409d810f129625141a789430d9a27b419b82251d2e0c0c1f485570a36089c18d83b9063201fc07b8e5d03a60a6c5ff833b183202540708159075500a663a87ad135e198446a8abd13c622c401482f716b23bac40043ab886a25621a7c34f0606043c1d4894b128a0754317894107d21eb455e893f03ff18bc4a0876d1ba6185437282dd07423c940ff434f83aa18bc4a08233046e388c49f43378c5e11e44a04303929607543178941127e310435642539c761ab20eac10f0276155c4a5851b044e0c6c1dc8c5b065a0b1c6d4807f043a03dc02f819912862ffc0e38af50736075401986ad018a38e40ac80e1128234944ac8daf0c3104ee0878303129504d64a282e70c5e2ad409d8ddb15bd043e1d8894b00fe087419b894501ee0c5c4a683b900be2e94129834f129604d4087434f92863a04488862f03a6250441c833b0156269c49f433b8756251209ac12b0146251418b8953127d043e4a5807f043a0ea44328941021e18bc740410f9296251418b810f127e25143b48564821f252c1d8834f129a087407b894117ae2fb462f810f0ae22d744a28ce1174a094c1dc8317127e02ac4a5852b00fe18bc0e38b9717561da43078b57127a0ac4708821300fa2c1c19d8134869f0ea43d6834f07510cde4a5894d0d5a087403f893f066e3bbc4a74337866e0ff21d8c94d0622252a1d5cee31e290ea64a583a9062225321d4cbed128d0e7e49f811918b6087403f8947078a00fc4a2831b15ea05945fa81950532183c05a8111173905e64a5807f0a420c6c1dc817887332f5c6cb41af914e28140e18e7e8327064c0d7841715ea07720b4c00502d10e5e4a38c131d7104d64a586d9195e317c68f8cbf079228242e48bd71b2d045608a813511f90e4e2958b57017e30f4021404b91b60424025438b80e6029c05d41f3877a25320f2c0a71bc1077e3178ce880bb156c02e41ad8afe2502047c86b011d04ee31781ac8273077c0f281f281af04ec09c80d713ad08a6114894a826f04dc4a540298a6e00a422242a592860a944a7404d8ed201320c3cb5d030d0bf617e894e84cb18bc1324245838a132a007c00f12990476122811d129d0aa622e894482670aa409941d7864e00a40eb43858a7200a46b4438194ce253a1bfcabf129d0df672f811886f716dc08c42ef85de15ca011c0230b090dd64a385830af10dce307841686db1eb445f88a686c700141b1436b864e25142e3836a83db29840f6855503bf077c204436b9d2e25121b1c1cf0f05043e5ae89410c5e043a0f8cb5d128218bc5cb84f283bf07c401481de845708ac4a743558abe253a12dc25b129d0016002894e86a300a42ed434f9baa253a1a6c0290ba90a9e01482a6869700a41d843418052104219fc0290851079601481e483db00a40f6417d82fa253a19dc44d129d0cde217894e801300244a740f9805203e219aca49129d0cce714894e858700a416141a38052068a197c737129d0cae0148b3281d303a44a743218c1a253a18bce33129d0c5624b894e860f00a43d442d185a2253a181c0290d010c0663c894e85ff00a428242f180523afa176c0290d110b5e01489dc85ab1dbc4a742cf8cf6253a166c895129d0b2e51f894e85733a344a742b38eca253a14fc029053d0ab6688894e855700a4668429d8a66253a0d0c0290341067e014819e853700a4497429380522f42141c0290d0d0a06739894e84df00a414142459bde253a0ffc0291b8107e6014899a83ef1a4c4a741cf96fe253a0e4cc17129d070639d894e837330244a741b39866253a0d2cb39129d062e3c4894e830300a42384171805214220a8c5e9129d04d648b894e825722344a7411791ce253a08ac905129d044e484894e81df1ba44a740ed9046) (ReplayFast.packedGroup 6 0x1eb4149894310da00040c28599094624fa04ecdaf01622d4202ec94710da1eb423f8c590c3a09842ee85ed0c462f92020c62f00a60fa460989470a3a009c046808f00c6215c696894d05262eac4a1822700ba317c5cb8b4917b6132410d8bd70ae225143128d1f16aa071404e8b45036a282467080cd01b632b40208221040a08bc10a8d971bee0d442888dbf0b96127a020c053004e033409880cd0082009c031894d00a6089c317832d07d214744a28c13128e087407b801d0512352401c84a51b5e02f4000829312863a5c36d86dd0f6605ea05ec0bd0a6206040678461017d04c605883cc817b0ecc0ae80bc81b7087407b807f058e0ee41c981991d2d03363178053065a0fa428e853b0199035601c85af1cad010602983271299009e317821d01ee014c28e8079038e01a404a8063129a0a4c13683e9011e251429d83270346009c57a839d04e20dda013c3270c5e087407b851d00f2071c04a8209003200841098cc10332083461e8943065a304c4a380f5127e1da4413810b16021c7c3d683b307960f9406283ad101a01043ee8026817f155c113842c812f209c0858b010e3e0ecc4f280be80c718bc029851d129a087407b853b064e068c0318079187a071c04a806912b60dbc1ce839104e20314019826480c718bc4a680530a760cb4193830703320fa428e80cd01620e140d182931286089c4a2821d16a20f340678daf051200e45688e9700c624fc1ca876913ca25d2029c9450c5e087407b80d50332171c4a18db5012e12fc097849d07ce2a8474c8052812f251406a85c717ae2d243178b97026a347c4a280d519c2025c656862f1826317c5cb8b4917b6132410d8bd70ae2171c23981b51412023c0cc89431db636d409888571bee0b4c18689390892170c63a80da826b2b74209809881b7036c67341318c5e2e5c5ed84c9043615c423981b51412250c56e8413013204c206ac62f1826317c5cb8b4917b6132410d8bd70ae2035423981b51412250c76d8097129a023c4a38d1f038a0264070812f0ac61712070ccad01c204c62248ce1045103866fb885719c20b4c18684490b8631d467389af01b72d640db822c81ab023c002892d0256028c4a9893e812f251418b808f0c5e01fc10e8e811286001449680a30256254c49f408f929a2514317821d01ee252c014807f058e3a0429583b900ba04bc24e831d07ce054c13b81c70332250c21b8c3d012a001412c8bff098e371c1b5812b113622845178e570c5621c2046c4af16960a242034047825e098a017ccbf127613dc661802e805700fc0f3400f927e25140468119008e003c4a5815705ce18bc4a0876d0702023c1e0823907ce188440a87ad0926120c6f386e50056036c2dd810b07ba1952047c00f0c5e252c0468047128a055c4a082e70c4238640e78dd2808f18bc5ad800f1296025c4c9858b17ae25144a0811918ea17341c688d50f5a023c5a48d1f114e27e406a8ac9127e16c43b68dd3129a06b437281df19c2038430a861705ba32fc1d08d2d008e0bdc19f86250cae1c0c4008b83178a1fdc0da84e706f63bac31885df143e0a9c56e815519b9038631789410232073c43240d5823218bc4a088d513f20dfc4f6894d0526250a04bc62f16b60ac2046c08d129a0fa4137408d928a18bc4a0808d02321eb41738abd01460bf449f408d82321eb4317894111aa0384007894b012e20544a282e7129a18bc4a0893f0eda16c408c8a35011a2514173862f128224fc3b6800f129631cc68381cf0ac902361d2808d02222a5406a82590f1617dc17d88091a4e0a9416083db0e9e326c4438d82811b0e94088808c81c3025c070800f129620544a282e70c5e250449f876d023204dc0768131026a151451a862d05ba159409c848f090e353c6a686310c6e21cc43d850d01b504e60a2894e826f18bc4a282e7128224fc3b681370c2a159209bc00f1296251409b8237184504de007894b128a04d41198c22826b2514173893f0c5e25043b68d270ac904c649f862f128216c44a2876d05ce250c49a800f129603b4693856481c318bc46a894081ab18bc4a08945127e1db42d882df001e04640888a950bae201414285b3116e0bd469382d90c59025e178894c811b18bc4a08945127e1db42d8800f05f617dc0558136801f251400782e7011a025c4f2408d9592003c4a2862f128204c4173893f0eda0234749830e811b31d45eb862f16b6003c4a28135011a0d240da89410232035433984e911620b9c49f89a70c2a18843b685b115ba1eb446a88af117a2d246a688650b16139c5d681f71a3e33844d787fb05f6201c77587cb1a5a0f7412b8b590c4a04e4712856f12760c34277846d19ce03842cf846f195e33dc2a4894e81ab18bc007894512820b9c051812b185624fa046c62f1282003c4a28a03011a073c49f408d928a003c3178941066e08941738767129a3a5c04682cf000a04640fb88d5030a0ee40988865125a2fac5be8b15092a123c06a8f23178d04e65eb862f16b6043c7798ef1088104c608c862f128223543d6813b001e251417381310aca04e40e7893e827712340e14139801e04c44a2862f12820b9c744894d0e8608941c089e511aa04640fb81850f8e21942498f2302321eb4317894111aa251452d893f152a06b4406828b0b6504c64a2862f12821db449f40978c5e)) (q (ReplayFast.packedGroup 6 0xf3463783ed02dd00be4f2832f0e7d00b61b981bf17c5007e01485c7000a07040e7892c803325340178327005a007c0228197128624fc3b48079043a03dc0368209012a01a428e8a6d187a0064010820d033601341ee853b07d2068c05f83b3079600c44c18377027209c457a8096805b24fc026862f1282003c038802c809b00bc0148199008a18bc08c800f0d9a1b4c4a0894d12860c9c03e875d05563964558852f020e24fc1e780871c462e1c4df8b3100021e2c40e82791739011603c8dfe805f01140cc802e808b24fc01480451286001449681cf0381011649f894d00ce24fc026894103fa007c043862f004e36d454c8a831e06073c676804480cf251c08c83bd1b6a00c403c821d129a251c037805d0326304c4d38940809b1eb417e80a310c9011646e8bfa805f0b9c2e38db51285007e017894700f2253449f805d009a00bc4a3811900f2253401f821d077a24fc02e8327008a06640338091073a007c0498067129a02441ce802f128e046403c893f00ba01140cc83270ed21b7436d810d01ea2bd40008eaf0c5215a2049c10d01723ad42728cea809b04f44a181fd010e03640148d031e7a013446e817d17f62502026c0210032117c219804d0839007e0cc8021003e00644a180cd010e07f42a08701013502464a6806701520c9c017894700f224fc02e8045033239641a54067929a0c9c0178947023201e401f821d077a24fc02e804503323964062809100da03ac60383a7129a0c9c0178947023201e401f821d077a24fc02e804503323964062809100da03ac6038ceb0a2a032404980c700ce3a9c1dd80210032155c272871f009a312c0f38131007e0c2c2298bbd128202b40718dae8263033404dc1ef02161b9202ec0ab0c1e3a9a022c02f128e00fc08c821d129a0ef449f807900ba253449f8327134e2504066810d0a762bb4136826f15ea0e74022405d818a0244033809300da03ac4d38941005e251c01f821d129a0ef449f80cd0ed20c9c0f28c0700f214ec04d836f04e204d44cb805c821b00bc04d893e81eb087403c80eb17260744272895a80db071c4cc81d0805f253407a893f005e2214441838d12820334036819912a501b6036800f043a01e45a040f585721eb2036c02f110a24fc44188910a7622e4036893f005e220c44280f5033204346158aea821b00a419383cf145a24fc2f8882107b200bc13988851106349c3c988b90332066c0cb8c2b0c162cc4561894312821da420184cd0e12211c65d82e5101a0abc08683bf026d03d6193830680db398c46d8a2900da066420f817080db30ac4a980cd128100be017809100ce024c0368143001e08744e7899901ee30f2017c02f12821e3203ec069012a050a017cadd0c9622e423b8bd7064e14ec49f8b5300420064014862f16aa09b40668b970ed2302c03c821d099208440a681fd042601a404a8bab1e8a06d40a18c7509ce1eb44d7838d12be2ecc5ae8b49099e17cc670858700fa22c41778b0f0a26051407a821d00f234b400f801906ca09c40988af5026a0d040198f27005d03d61b7850b19c6209c07a810b15da11420a6c62f043a01e44e7899901ee071a0a2c069012a1eb4193853b127e00a44ad83770a1609c46718af501e9050e193853b04e60f3c1bb40f580521e4c45c80f50322395c15480c5077a076209ec02901b2340c072413b805233dc31782e71a0e387c4a086211e0504e64a085f50ed21eb40d686e511aa16cc33c815f0f361e64693827b0c8d04de10e80790042007c70b81370042007c3d68e1708ea1fbc58f8ddf0fbd04de58f8caa826b0cc40f2839a813700a42858947043a01e40f9803f0ed217d40f380ab08ea16b467187691d1100c608c821d00f2251c01f806f01ee035c0188c3d128606640628cab0ed21c843ab809a826332fc6368b1a820737dc16940df9c4a08d206bc0f7043a053401840d596b206dc01e8350819f0a5c6d540cd9286065c2a0845e817b253472d89bd0b39017657a8b9d032a103a016cdd3128a2534055860f017a00b428e83e9195a0ee418c8ac51cba14ec0b8402d929a14741f4853b02e206740cd8b31023225141f4894d0a3a374c30a86170526250c36683370dde14ec0b8801700ba382c68f8bd716922f6c081883f12d60cfc0da86251a5a183c0558ce1043a00a404780b316a601e40ee8c5f141237dc169830d03da370c6738b1b197e17d4016870d103a16fc1be40bd928a374c08c81cf13f22352047c0bd129a023c1d9808d01ee087428e822707d212bc5a58461080e00e40a18385031902f602e8660811f253449f8327011e0f3c1d6409d81ee08742578b4b0b72101a047c945148a0c1a046c94d00de087408c8947182625041518079007e03dc2568143077a01741f4816507ea275c14b80f880bb2534149894301ee08744a2829900ba02ac3d68947023201bc1de8c131e7200fc2568941028639bc3b382a300f2035c6dc8e3b01be24fa02ec299129a0a4c4a187ad01ee087428e894702320e5c1de8f39007e12b40cc81431982035c6dc402d805a250a029c07f078a0312020c0f1194d009e4a680530526250c1f4851d011e304c4a38063004e0234020809d07be03fc2328223041e096402e409d811e25343178053128a0104609894710da0fa428e8027011a0cb410e80f70f5a0354545809d128e) (ReplayFast.packedGroup 6 0xc0a8404f80063c0a026c003022d012e0018814808b000c08940418006171a01dc00301dd00c60018cf6805f000c076402b8006036200bc8f90007000c4a64015845a11b44a54003800602a407c80148007000c00a828f01790056193801505e2251400b80271282000c00c8307033a066c598808e802f0bc44a289470526250c45f87ad07d2000c014832704de0c1c51181990fda2c1404186950e8500561788947071a2504001827f14f61334317832d04ce2cc42118ac280070054178800f005600c4193803b128e0e345ae8d2d005226bc5eb802f05262e5c5a48bdb09921eac0da80f302fe000c65681e118be32fc5d58c7519c20c1c00b8b59058a06dc1a08cc30f1e02da01dc01500560bc46098941071a0232018c93f05e200a4015850b043a0a4c4a18945003200c4055860f0c2e1854693892307b6252445c8947077a157460380510acd00c61498943128a1da417880290056142c01887b919c61592018c94500560bc414989430ed200a428585650db61b740bd401585e224fc0158293128600544a2895f110635ac69389ef1a8a08c44fe8695152100be49f82f1005600bc149894305622d7446a8014805f2d240e2402b87d2147402082f1001e25140158c75128e26bc5eb829317562b74325802318be15c45268199128624fc3b486251a5a347c5cb800319c22794564802f001e31d44a389af17ae0a4c5d58add0c96008c62f8571149a0bc43d6893f0c4a34b468f8943000632b45cb894519c200a442b88770bfa009c05885cd00be2d740da8030805f32fc02282931286251449f876903320bc4007802b13ca2b24193802f18ea251c4d78bd717562b74325802318be15c452687ad0c4a34b468f8003195a2e5c6708029001a17343a58a2b116a25045ae818711a2015c0da803a808b005c0138b5b035a052c15340418a7605c201dc85d01a900c602b80d480570a4c4a18945127e1da41f483f5077a066428e832703ae03e401783851d1200d411289e5040e00c421c4015928a257c6b58a0511061ee46a2400d928a1d643a1400387d224fc4a282f1065606741dc831b002a066c0b5800f000639740cc85210506250c00689470f5a00ac30786170c2a382c06d824d044500ae4a287690ac90056001826f06560e8c1898e5c8007003403f8521128a0bc418d83b9015200544a1802b07d224fc019803b00063084017403b806624fc01583e9002a250c054800d0a422514178801900520ee45b484af007600cc4a2893f015201fc18d83b9184200ba01dc027103606b4223847e8007000c49f8769128e1eb400c8029004e206c0d6886d088e379c04e8852805f3c44183402b801a251c17880290f2622e400a894301521eb41dc80331036076469b861f13dd005618d819705ad00361fd8945002a00344a082f1071a0e7c00a824902c1005600a894305220a5c16183a31cba01fc1dc8945127e1da41958401026a022c10e802a802b0a0c2008c30801b0bc4317807f0a420c6c1de8019001a00bc4af8883112235ac00a829312860f5c6a2893e802b2a9c72e832a801b316c10e803f0776003400880a9181e04b455281a7173a014c49f8041019e16d42ab8111024e194402e83cd13be1904127838f1286022c0568197021207d2006c62f00fe148418d83bd043a00fc1dd803b002a067405380770aba00345ce81cd00a6022c2ab8111024e079c302893f09721da40ca89430c8204242928d530b6a349425b816680770e6c5478aa6805f006403f852106360ef412a83e9005e0d4c58a83ad024a155c2a984ad1312048c5688b0d00762e9a021c07901ad00c60d581a9017500be4a680a9182603e418a801b804e253400c802f0086006c46d836d030a00c41ec8321127d006e01780190036101c44885cf005e010c0d98027021210644a140438032006c203802f112203dc013862f172e347c6708029127a132410d804b095a05040c28c5f05c6011446d8b5d009a0ac45a28a470b9e042c07f8109079a010c4a18bab070e32b46488b07079228240278301127d013e65f83990b91012e00c801b080e00bc051889101ee009c4a6843b087a14bc025894d07b201cc0538f031d4e251c54c893e809700c41b688db009601342e78029021204144a1839b0b8e0f5c0e488fc809b151c0028eab08b1012e12380e301420f3200dc02f01ee08740138d1f129a00e4022801b005e012c013401b809a07c43178b9716ba0ac45a2803902ea006c051812b01ee2534014836d11b6015409f8bd7107606d449f8d271532007c781821f128602641ec8b911aa204240ad80e11b5e059c62f82910496013c5db4055927e0db446d80a30256349c54c821f0382250c6a88e82809b251c03784ad077a1ddc1c58dae809703a4190893e808b00bc0518027129a006435488d5128e06141de803107b22a6c7818855025100be10e8027129a00645418949128e12bc01f83bd006201cc0538a9b008a015401789d102c500be4a68a83128e0ef401f80c512921a5c02a893f02c600bc15682990972250c02588a2808b00644a6802715062524257803100e6251c01f80f7043a00a4203804501fa0b344a18005125901164a680271506251c1de8949095e006420383cd187e09442978df3035e039446d89430a8a04240424031928e00fc03780f7043a36bc7808cb1080e))) (q (q (ReplayFast.packedGroup 6 0x2f5c04c804b127d005e4a68945008e000400d894111aa061401380510062172c432802300c20d6c43688b3117a224479880530bb2279475b8094800300144a6894500ae005c4a08795093a03dc10e88d5110e007c019894d003e000403787ad0ce6028c01c893e80672b341cd8133006616d40a786b519de24fa01cc9450eda013c0a3401f800a25346788545014a221c3ca83e7093a03dc10e80491b0601641388325194632e41e68039184e007c2498f1b03123c3c1e88b0c802f011c4a2800900ae017c4a080cb127e21dc05a86150eda16c431e83dd0062235403b82db109a005a02fc94d000a251400483dd00ae250402f835706ba2354052893f136621dc2d8876d0d420bea02fc00503fa021c12f4057929a001402480e707ce042425f88870362080c2a280a51b9637b44d5806b01ca0d7c1b48ad1000e20e412f4055800a12fc1f389951d320f32028c00f0085011e0078043129500be002894d128a221c49f876d008e0484017894d000a124c0528b2c805f01d40178d8307ae013602780be808f00144a68945127e1db42a28887052a0ef41f3849b06ea2f8c0528b2d0906124c2de8075005e00d410e8a3680772e5c007c009001d00a663a8009928a00144a68c99003200ec203800900ae250449f876d04e615142d888d50dca00a40e1810b07d60fb414c87ad0d42103426a82c9181900ee002894d1932015c4a0893f0eda07ac01d803910ca23546f3818500ee063c0748602807700144a681eb1932015c4a086a8805300142a28941008e1152004c93f00ae25042d88005129a326449f80e1007622440148031009a026c70080d70102015442688471092023402280db0c2a221c56383d70086015c4a0800900321db4069864107aa09f4179861113f2019c4668699163a014432982e9106e0f4a026c93f00ae25044d3894d000a3264443803b158e0f5c1f683eb15ea00a401882b5003215140cc8053009a001464c893f1122015c4a0876d005227e403387f5108a0972026c9470c220ef459281fb02020d840f7403b929a001464c893f00ae250400c85450f621844139876d00be236c4fc807701c2010c4d3894113f201dc06a80a3001200a4018876d0076013402980830f661b8c2d589e1116622f43e787d305c21634395405f883a103202ec0050c660dc449c4059842e253202bc4490009013e01d8a188097033405b404791aa3792021c1e9000900de002862f0086011a017c005110e0de200ac0291c4a037c0db830d002a339c0534027847a08ec06a867c804708cc11c807c801b0c1440c80a8800b250c4a28005008224fc3b489e4800b250c4a2800d000a2d6c0118b5d129a009c01b80c5005d00de4a18945000a2d7402080ab013d00be4a3816d00f23a9a013cb5b001a009a011c0e3004d007e10e849d0c050016025893f128625143b48041000a0284639801f00b2252c03f894d005e003403d83b9195e2f5c5a48bdb159207144b587ab036a2eac01185770f1e013c0ad8b9719c21b6456e8e97015e159472a8a5b128e317c30b828d18ea02241e8810316b2015c4d780bb01b206dc05c835d00ca00542cf8e47006e339c49d86710932090c04e40379b7e00dc0874059928a250c0208005019e012a027cb97001a2d240e28bd706ce2d542c3404b805e0f9c00f80f7093a08744a2894d1286010474b804b128a250c0068027128202dc49f8041000a01dc02a404b92960ee43e3807f072500be4a18005128a010401480ef00aa03544a9893e803f25144a18041000a18bc4a08767005e25144a1800f003e252c31789410ece01046218e54805f00a42b2805500ee24fa00fc945128618bc4a0893f009600bc00f8e228097012c020800500bd007e020800501dd003649f894300e603ac02c805d128e01fc4a280710c2a185c055894d0772007c3b48041000a01b4076804f043a003445f874b18e6015405d8ee51366234c19c811104b21eb40348b0880bb25144a18071129a01cc03f805c80b303d41a38943128a01040398769129a0ee4188894701ea01fc002870f0bd61c4405886750b66022c469821d0f5a22fc12c8058816301cc4a189450082007c0598769129a0ee418880f5128e2a64075807f000a1c3c2f580d117d20e8403880b1015618dc31a82f505f21ffc76585b307be08740dd40f592862514020800500e201dc02a4073929625144a18041000a01cc077c0a300a901ce4a28943008201cc11b895280e7252c4a1807301db2514066807081d725144a180410c1e1e7a059c94d127e0a8405980ab00e10396072894c81d308942b440e581f6315200dc0030035007e001801e81c7000c09e40e1800604ea06dc0030229036600181688147000c05140d5800604aa067c003045503360018362818f000c1aa40c5800607da05fc003056502f600183348177000c07240b98006047205bc00304b502c60018200800b000c00240ad80060d0a054c0030481029e001820a8143000c233409d80060ca2004c0030011026e001832e812f000c18a409580060b42049c003023d024600182d4811f000c5ee408d800623ea045c003059502160018d0a8107000c14e407d80060a0203bc003039d01ce00181c880e3000c0e0406d800606e2034c0030349019e001818a80bf000c47e40578006101202ac0031259014e001821e80a3) (ReplayFast.packedGroup 5 0x87400688d8800b087402d894c8003001400080bc802f000c4a0800f128d00560028026800f00140038abc8007001400080030665004e002838d0001004676a8000801f304c006c0050002025a005c053128900263b68944800f00ac000400587ce00140038ec9128a00140038021003a1514203826b08ae115446d810b0c5a24fa003c0070012000406289408013001c4a0802f128d001e0028dcb000a1514002894d18aa039441c80e715ea25340008005001e24fc0038109097e0f9c03c80dd0b9e107c0e58b2b1e2100064a68005128a00240008947077a304c2a281090242002c02481b10936134c05283e71902039462a893f15a2015401a8079005a0302005c94500360022000c9450012006c4a68945000a00043d68009110e01240d8800b117e372c26980a509a215140848203127e0f9c3c280e518aa0f342e78b01107201e4043802d08c22b4412f838307122abc10c80250185002e4a68005110e00240738a77036201246c180f7025e0c7424e800a80032514004800100c624fc3b68a990099002e1f88059029220e401b81770a460052004c93f001a2d240048945000a25340068001110e1e5400f83751b060f740438011185e1eb44a081ad0b662e2a004c1c5001e0014023800919c200a401d894516b6002c009800d1692250446a8001035a16c467783d5171a005c2738bd7008632b43128d2d197e347c01380ad007a02640208a1312a5004e0068b4917ae005c0da400d80762d6c279800d17ae0d644a8400d97ae00244a28005008e00a4670800f00762d6c005894111aa000465f8d1f098609a400c802f0c3631846d6893f035a16c43b68cef0b4e004c0068043195900664a3893f128a250446a8c5701aa2a642d8876d00ee014c677868d0e8d005600281731512349404383890029005e01d8bdb09920d645a240158192097a000c047128a00ec0048ce1005200043128d2d00a232b45eb80311a3e006c4a08b5b06b213cc5a280f3036a008c004894d007600a40238ce1128a2f5c000801b16b613cc00c8359168a06d44a088d5030a03cc04880270c4a34b40288cad0062347c1de803f002e31846d68033008e00ec4a2800100360d644a08bd70062005404c804b127d00560238009007600a46708005128a03dc000801b128223540c280c711222f5c5ad84f300320d645a281b5002e31846d680f30c4a34b40288cad0062347c5ac80150a8a18cc49c805d0576060c2de8ca30a5e148c293830903c60da4042858e80672af404989d10f72026408d8053011e2d6406d8045002a204c646805d0ec61afc3f486a28047251c62f89af1b5a00545ac89450076)) (q (ReplayFast.packedGroup 1 0x25040008007002a1ee400580051cf62512002c9a7127d000600b8013000e000400a894705321a843dc84af00220adc08d800b127e0024749800501e2) (ReplayFast.packedGroup 0 0x6000400789468003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040080000000040000000000000000a0008000000420200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040080000000040000000000000000a0008000000420200060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040080000000040000000000000000a0008000000420200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 58, 87, 101, 103, 170, 207, 218, 230, 235, 250] 0x4000840040080000000040000000000000000a0008000000420200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

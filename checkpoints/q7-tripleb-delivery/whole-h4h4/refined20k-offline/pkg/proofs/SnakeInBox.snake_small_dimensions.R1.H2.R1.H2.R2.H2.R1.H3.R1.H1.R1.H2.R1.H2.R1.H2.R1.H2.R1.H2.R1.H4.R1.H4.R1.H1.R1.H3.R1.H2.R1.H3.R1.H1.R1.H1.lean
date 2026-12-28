import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e638c59873)) (.fork (leaf 0x16626c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459833) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x104151) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0x1b616c2984b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x111197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ea1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0x107145) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x85)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11518f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21642a819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f88e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb5563234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xc21742a81d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6604c)) (.fork (leaf 0x15629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1131a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x20220438841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a26c4681d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45582d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1181df)) (.fork (leaf 0xf21dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c678cb)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5602c)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12581a)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1141b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x10315d) (leaf 0x129822))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcf597242)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f42e83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39863) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb2362)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1dc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1de39c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xc217c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b45582d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x128820))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141df)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0x12c828))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c436831) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61742d84b) (leaf 0x12789e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xbe15c2781f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb6565234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da394668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xce595242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43a85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21642a849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1742d855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x121812)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da394668c5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x108139) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238460881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11218f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be3446788f)) (.fork (leaf 0x10915d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x122894)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0xd219c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3d877) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e634c59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0xee19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0xc217c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0x1b616c2981b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x114197) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101df)) (.fork (leaf 0xf21d42a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x109145) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea394628a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11718f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6704e)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021f43d85d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642a819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123816)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x5702e)) (.fork (leaf 0x1c22844e821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622b454831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x104139) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0x10815d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x122814)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x103163) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdd5b324a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108177) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd259d338)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b616c2581b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10218428821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4e01c)) (.fork (leaf 0x14227448821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758723e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f470881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xced96242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c48851)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43685d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642a849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xbe16c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x104a07) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346588d)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842e859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8d6a236)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1be3446784f)) (.fork (leaf 0x10c15d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x112a23)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x107147) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0xee1bc33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1a625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12681c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355a233c3951aa904e609c8c7088cb04e46374463827231b2230c13918d5117e09c8c6886430c84631445d86423182229c32118bd111e1908c5c88870c8462d43418682311221ac341188510ce1a08c4088630d0461f442f868230f220fc35117c910761a88be2881f0d445f0440786a22f7a1ecc34317850d261a48bb287af0d245d8434b86962e921b8c34b17450c8e5ca837106462e1a1e9c37117050f4653285d6879f29942e8433b94c60cea1e5c8ef165223ca1dec7ed130d0eee04d83b988aa048a1dac89f123623b21cdc39b05f10eae53984cb07530cdc1b043a58fae26644b543a38fae26643fe43a19ade35c419cc7ef067229ca1cacd510002354a1c9c73d0e7e1d043a182ff10fe220c540438183c629aa0c1ca630302060a016c123005a04a21bfc9e114d6014c539434d94d21b8457e86de868f0e141fd832707e50d165dd808b17790d0661c830718750c8662b8c59030329ac0c0869114d90c7e6238ab518910c766398c75062b06e4535413998ca0c2c63340d58c7a0354537400b80163054611400b86fe04e41a88be7069e2f641a68bc906922ee418f831d06420d041a2831500163ca47938b488017002c5ab4315862a2d921a2c34516dd0d061a08b7c86430c845c6431d863a2e7218fc347175504e61a8834f06860d241a58bfb17fa2fa45f58be517aa2f5c5e58bc517662e941c08323063e2e145c38b8116ea04e45b94381972a04645c7437f98222ffa1b8c37116e20c045b94371863e2dd21a8cbdb06122f721a7c343069a2f1a1a1c34f06a20d0c191831f172e2e645c88b85170e2e045ba813716e50d461a58ba6869f0d245da434d869a0d2c1a38ba8869b0d245db434b973e000c5d04349975a0c145d74347863a0d0c5cd431d86420c745c5432186820c845bd4341868a0d045b64345868a0d1c7938f25168d0d1e0058b54868b0c545b14343863a0c8c5c4431d86420c745bc432186820c845b5434186820d0c7928f2316890d0e0058b5286830c545b04323863a0c7c5bb431d86420c745b4432186420c8c7918f2116850c8e0058b5086430c545af431f863a2d9c18f83211e3e3c7459f432180162d3218fc31516b50c7618e831f1e423c7c5a0431f80162d3a18ecb5d062b298c5ac400b94be2d2a004c00915f6002a189c00915f2002a188c00915ee002a187c00915ea002a186c00915de002a003c00915b2002a002c0051522001a185c005151e001a184c005151a001a001c0051516001a000c0011512000a183c001150e000a182c001150a000a180c0011506000a17fca6514c229f217eca6314be29ea17dca6114ca29e217cca5f14c629da17bc00b14b60022175c00b14b2002216fca5100150b76527800a85b7293400542d99496002a169ca4300150b3e520800a859b24bc00542c9925a002a162c92b00150a863fd8006853b1fe400342938fee001a147c7f5000d0a2e3f9800684db1fc400342698f8e000a132c7c5000509563e1800284a31f0400142478f76002a11fc7b7001508e63528006846b1a8c003422f8d42001a104c69f000d080e34e800683bb1a6c00341cf8d32001a0e6c697000d072e34a8006838f1a4c00341c18ce6000a0dfc671000506763368002833718c400341998c5e001a0cbc62d000d06563158006832718a400341918c4e001a0c7c625000d06363008002831717fc00141898bfa000a0c2c5fb000505be2fc800282db17dc003416b8bea001a0b2c5f3000d056e2f8800682b317b400341578bd6001a0aac5e9000d054e2f3800682a31794003414f8b5e000a0a6c5ad0005052e2d580028293169c00141398b4a000a09bc5a3000504d600385a1000904ce003859f000904c6003859d000904be003859b0009048600385990009047e00385970009045e00185950001045600185930001044e00185910001043e001858f00010436001858d0001042e001858b000104262c08008820f15e400441058aee0022081c575001104062b9800881ff15c400440fd8a96002207dc4e5001103e6271800881ef119c00440f588ca0022079c463001103c6230800881df117c00440ed869e0012075c34b000903a61a4800481cf0d1c00240e5868a0012071c343000903861a0800481bf0c5400040c986260002063c31100010316187800081870c1c00040c1860a000205fc301001102f617f800881770bf400440b985f2002205bc2f7001102d60cc80048163065c00240af83260012056c191000902ae0c780048153063400240a783160012052c1890009028e0ad800081430564000409f82ae0002044c155000102160a9800081070544000407f829e000203ec14d000101e6058800480eb02bc0024073815a0012038c0ab000901be054800480db029c002406b814a0012034c0a30009019e050800480cb027c002406380ea0002030c0730001017e038800080bb01bc000405b80da000202cc0690009015e0338004808b0194002403b80c6001201bc061000900d602f80048063016c002402d80b20012015c057000900a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x183a20eca7102b205ac412436786ce29ca1ecc6b50d6e0bea1a8c3010b6105a60b4868514d10d3e5388803138e20ba1a1ca6d0d1a1cfc39a4341912a224417d4321824e2a94096431f87fa0fe453f41399b8a0df46e3400b863e1dbc09c8321069231541a0841d07b2002c1a1834f06a230d461b8bff0ee22fac6138bbd0c8e299a3b8cbc317ae1dc45f48c2502222f2a3b8cbe517a62f8c5fc8c0d182a307a1ecc3d917e62ffc604441d97fe10746068c21001630da3b7c31d18fd0c7e6498c910ede320418f8c828edf0d24628845d08ca10d618e8c7c869310d43b7840f18420d2420e8c0e8edf30cc2078c151839103e1a48c0917fd0d2e1918bee86930c8c1ec8bf48647103c3b7877106920d2c3b583228ee30d145e0476f8e762f423b5cb8f00aa2e423b4cd43000e35123b0cd7d000a35fa3aecd8b103a36323acce4d08b2392a3abca711d82275c75f47539dd61484774474b9e160c4c786441f9e26002478a441d87b22fe420f873b069e2f521ecc41d0e960d141ec474b8e762f4a18ecc73063a29bc35c8c7484e309c4536474982ee07c40f5474794d607d40238500852f33e414b8cfa8b3729d42cd858114091cee5e5809d17991cbe6128c270cce198417f403d94ce170c52f803c8e5b020403b47218b66194238eca711016241c2da882683cf29d45058a0d114e166a0f1ca6b03c6029c0f3471994e216fc38bc90706211c46538890714e216fc40288268e1f29d450d86f914151bc61988355062d1bb63a0873f09c91b8e4dc8b2b13691b7e30887228dbb0a8414789688daf226c30686028dab21cc53846d38da21d542c746d18eae1d6c27246cf94da1994365c09305f90e6e1cb839a84f709ec53645118a2229d2364ca751466251c50246c787d603941f846bf927e250417d46bb8dba29a2358c04f06c10c5618a86b114dd148650e852114e90856109821505f11a9650c893514191a8e3cb82d714d1195e32b8a668d432a8412f469f94d2069434eca6902ce07c40ec469b8502059c1304699842a01da02ac05514d51a5e23b847505f11a5626084c314fd1a4e5398367152e0daa348c87d110e0bfa15bc2b705822b5c3c14689850209e2332c27104ee02a4331c28305f9197e3318665150119764cd8997132a266417f865d0cbe2a02343ce9f133a3a82339c9c7100e26d2338c919123e2a02335c3c5143a147c50545a18a721682334c8a90c8223b22fec6690cd62a022f7ca6b14e6173426885a306c2078c07185db814e0bf22c0c8a90b0100ce53786a90e261dea011c03314d2299c01a8023004a29ac2ed85ef0bfa04b45368a6f0f5a1e4c357863b0ef919be40282fa8cb3229c32c466d9de2150c779426594e2099432cc80511dd195631a88a911dd189e26586268c971e4c3bd4649956e07a22cac9e10b2919163f0822f133e268c540463d9296252417d4631900e209a317c4e5105118b61b28a728c5732bc662462999f20a1c67d4627866e0db2300c68f0c010996538825104ca209a312c6050b0d188e5338199032e193a2e8c9070ba1183e15b8a6e8c0f29ac0f68ab90a01180651a84e70bff262c590898e8407080c53445fd85d204b22fdc6a90bf319ec33a45f79da60c3c76a45f58cf60bea2c9ca6f05ca164a2f9c80111e917c670984011c2917be176812c8bdb0e1c28745eb870e14422f4cde91bf5179e72c830d1cb5172e77a85ca8bb729ac5528035004600942ed8a6f0bcb0ba409345db806629ac5338a690f261abc2ed8a6d0bca1eb4174863b0ef917960128023006a2a9409345db804a008c01a8aa51546049a2d7c5af14e11766235850a8baf2ba428945d58e7629b219fc4e1067d174e537863b0efd174631d880111e1173653984d106c9072e0e58efe8b97072c77e45c9932e265454045c7946228ac54045c59012209a2e0c515159a142a15cca6f05722b2c15a45ad94d21e4c2d645b98e7e1cea2d7c84b108220a22d6c6af03bb29a436e81dd0db516ae2d58a68845f262459e898c840708bc10186d8838f071c53445ab846a082436c45a98a3e085c28845a78a3e14422d2c63b11e5168e53584d10a01168610b8516862329c44138b231049072e77c83111df5071e0e381cb0db116564e788030b29167e38a871305f5167640488f08b2322942c8459b8e221c3c17d45998d5e26e22cbc6350ca116564a389ba8b0720042c1459394de08ac15a459191460bea0f6c1ed14d5163e436886f15011636539885f164621722c5ca670f2615ca2c4c7d91432259a15ac2b514dd161e45487110c6a180a2c1c89f123623da2c0c8a705f515fe539836915ba0d922bec809136d0da61b48a728a9b0c442a642bf94de0ba415f4579857e29ba2b8ca690f261abc2b845778a1e29d22bac7cf104d15ce53389070c7619422b8ca690b7e273c36d454b94d605fc26683808a93287c503454794da05d413d4545860e19e435586748a57084415f450787fe0fec17e450183ce29aa27ac00913ce28c452944f38ea61392277c86116422192274ca0b14e9139e4a7895105f51396438886b05fd138e32a8a6689bb11ac29b850a89b7245c48e8a8089af232446582fe89ab196453344c58a72142a258c88b111e0bea253c50b09370e7c1ce82f88933218c53944919e363caa1cac3951ab9123e1ca8d5a88fb0e546ac4469872a) (ReplayFast.packedGroup 6 0x110e217874b198d10be217845f196110be18e844319390c76217831d191118060db8a6f034a06f43ba8a688bf7116449045e38226043430045e1860a185c31245df860e251438985fa8adf1ecc2f144e1924e178222dc9eb0bbd10f651f88ac85eb28fc31040dd85ea03721b8c45b087900fe270803e867b15bc19e429b8ade0a6a191c32318320dc439d8c2c885f0c8c2178721183517de2fb875290eb17dc43a486990d221d2471ce9d1d5d238674d8eae91bb3a7475648d99d363ab246ace751d11234673a8e86919f38dc24748cd9c223892464ce0f1c49231e7088e22918b383c71148bd9bd237f245dcdc11bad22be6e18dd6914b370c6ec489b88c636aa1cacd21072922666918394912f33dc685488799ea342a441ccf71a19002e0058cbc90ff002c65d432390fe0c8c5f8487f97da301a20fcf03083d1196780841e88bb3c0c78344359e023c1a1a4c34919490f4e1a48ca280170d240058ca686970f4c645434990fe10d4232845d06960d24629487f87a6323a43bc3d31919107e782841e83973bdc0e547539dce1d4a43acee50ea51f1677187c490db3b843e245f79d7a17da434cebb0bed1bc675c86f090cf3adc37846e19d6a1b823acceb30dc1123e724848e88fb391c23e45e79c8a179c3ac8e528bcf179c73048659c2e218e70088619bda217e6ef885d9b921e866d9876187423672231cd6d08c511866b5846088a735a4229475d9aca111a1d0c4670eba1d846b183a11ae51d863b08d808ebb1d746c743959a660e52218cd310861101e69784068ed334ac1eb44679096119c3b48d290f4234e23b4c7691a8d212e689884599fa1f26673876b99a21d5e661874b995a117e64c8443863a3212217cc2b06e10c7639d831d08be110c6258c29085d0c7618e8c768e77305c390cbed18050d165c0834489232dfc1a2441f8922107c3a58f10883f107c78c449189221c843a58f0e8e43107c78b45f78bee3b443ab8ec68bef17dc76d46f18de23b3c3ab8ec48de317dc76c46e18dc23b343ab8ec28dc317dc76b448f891e1d6472b448f8bce399223ec47d0eb2395223ec5e71cc511a623487591ca111a62f38e5e88c7118c23483a11af511a63b08d8888c71d746cb446188c2118c1d08d7888c71d846c344618eba3652229c45308c20e846bb44618ec23612229c75d1b25111e2238453074235d2229c7611b05111e3ae8d90872b0e5422387a11a81111e3b48d4e8863123c21887a11a7d10c63b48d4c880f11f420387a11a79101e3b48d4a87af11a41eb87a11a750f5e3b48d4887a70f4c231834b189e114a1e9c31d18f50dc61b88461088e10c46264371863a31e21a2c4070e760d141eb837107a61daa163c2c3058e1c8453446658cca29b2253ca750a6a129a34cc305012a1a620aec307036605e40ae46098002203c3f387c88c070c1430486028daf0c4c52446a580021bc2342ca6913921a1437046a1860a1b5a34dc28102ce1a8434d45f9860e17e2344c6a514e9197e53681750d1119764ca89970cbe19722c3c3050b0d1ebe11987ae874700141d144dd89ba29d2396c3f115be0fca28ac0cb060a025c1c4821d0e590aee1fa8aa507dd00f601e8a7083af29bc3078ac10575075653481d51566075a287ca750a2a2b4c28740b3861202ca289c51314e9142e2858a749073145453a47398e7229b239ac73514d91cde39b8a6c8e671ccc536482f80021f222bdc3130af519463288a668c9f193c53346538ca6299a3bfc77f14dd1dee3bd8a6e89eb247c27a431780020c5a30fc09d14ca187a416c30d126120ae4178a70905320b453844ef89de29ca413c86714e52096183815c8d4f0c2c3534077860a01da017c301005d07a60f48a6a83cb079453541db83b629a2411c1d514d107460e88a689043075c53441d983b229a233ac3070ce909d613a8a6c84ef09dc536427384e629b2181c007060509e613c8a6c86c70d8c53946d98db229a236dc6db14d1207e4138a70902f0c4c5244811905629c21b5c36b14e50d861b08a728fff282c53a40098012294a3feca0514e91e063c08a6e8ff7283453a47f9941229d23fbca0714e914362868a748feb0aec53742bd857a29ba3bec3050c051de63be8a6e8b0b1de4537443380121612207c9d50a42259a1a5c43314ce103c5ff8c31182a3064602834b17d203545f5440f982a103a3f9c21105ce0b02019ca6f0f2600ca0e9c1d314d11fc6481863b07951fbe1aa835b05f11fa606880cd05f11f7e53581b302f20e023eac8ed164a23ca3e6ca6b02ea07c40f647cb85da013409145638012158c2c2436594e60d841b2832b00ae0bf23e3c9b9164e26ca3b5c76b1725103e2078c1c8ea71d4c77747c58ea63bb21a2c345177d1cee39d8bce8f8729b404d82ed04e11f064148a708f7f3b244f18eca8f7b0c141c8872c8e8b33e43a28cfa8f7708cc22c81248f73241c32c88ef10160bea3dbc82d0b86299a3dac81d06ae23ba3d6c00505f91e8669b82331a691e566838d0919f233ec6768ad519c91e1e6e288731b8d1cc63988a6c8eef00041c286f08eeb1e2c3bd44d389a627a4539407f80fe01f41c0477181a615ac16041eb83d629aa3b7c17b14d51ace50b8a1315011aae536827f04f1191e26881a5097d0bce35586b305f508ce1798a6a846308cc11882f88b83170453a45b1835a))) (q (ReplayFast.packedGroup 6 0x29c43ec89c7105628b414e82fe96b328d43fe4b5788aa2d5604d83ea83cf29d451a81e696a720045a8c90711e12d3e12c80af04b9103e3e8840e877f0efc57383c095d30e1c28f83c095bf29ac0bb81f103d1291e432895a921f243c4898a808697124464b8a6b14d2320c542834b193e32ca3dfc7bf148d233e56f88ce88d32ba456f84688dc31efc37047598f7e1d622f3cadf0bcd21de24888768ebb297c3ae445394be114a310c491068a188468d446194be118244dca5f11350f4e24883d2969b12441a5431d868a124418e434989220d22223c34514be12442238e028743124452f83450741110e24883450885117e248834508bd0f5e1a2849114be0f5c6f0473b868a124439d462589220d143124b4b868a12443108d14864712441a2832290d31efc43445f78f7e17da43ac7bf10e91bc63df86f090cf1efc43348d595d22352468cae911a111f656f847c891f2b7c71c848e96932ba47384b4795d239ca5a2c6330c6e0bea5a1c913102d2d060be8824836b0be41cd833507d500de0e9803703b106c60d881b505f12cfe53782bd155e15e2597c6291a0d2cb617f89530fc22632561c1e5158607b2595c9af0ef52ca653a870b146e1ff2592c9e90a7e2c8e3858a6c951b37ac2f88a8c96431a1c7544b1f8f3e1b6a217c3450922325c2174b15923623e2588c8ff11dd2c1653582e5160705fc0f54b019b722bf66cc8da295f737446cc877495f3072c43685cb15b92bde4e78a4a95eb134426f880915b3271c4dd487f8f26299a349c3390d25002e248887f15ea32545778ad900152bd61e9800a95df2a146404ae99cce25347344491988e05a4624434594e20d1453385c30921297e52f8a7095bf38f471d891514cd2b76784841e95b30d2c1a44ad794ea28d44a384e8897f132c25f4acb93fe27ec4c34ac1836e06e44da4abd946a251c5074ab9865e0fec15d428b8516263a31ec7d112cd151617d863d0d1e1512520ca4114d92ad649e8a0e95632c0c32940438046010c0174aab899a12fa554ca71105220ac2e189d703a52a9653781b715470ba415c46d793961b5a147c7c1051e207a0d5c5c30b7e00bc0d58a68953f0ccc18b4a9d8636259c4e38a70922b2454538428b8516261a526ca7109ca293417f4a9b94e2139417f87d71055297652e882a95270dcc17e4a4f94de0b945274a919d263a9a103cca9040e32aa547ccf90e9a33ea546cdf31517381c70e432397fe0c8a544cda31b712a1e65486eb19552a1665481f919552a0e04d812294fb1d3c17f4a7b886a119253ccccf19ad29de67c874f19f5298e3e7882e94c30d641a982f88453089c11482f8845f086c10e82f8839b073411c822e94bf357c3ed8d6094ab24f44e386810b111cf639e8a5494bb2c0441449e794da1cfc4f34a5b94e21f641a74a598cea0bea52bc2e9024529563a18a8094a7382c7104a5194de0ba4527c1b7056929363eb881094970bcc4da4a499d2e3aa2523c86910ce072c43684350b9611923a0c74105fd29161ac83530461290e53884e505fe1f5c1a74a418e82186c39b4a3f94ce29c42dd87c113f205ac58186569463182c3be46bb92ce08244b745bd94de0ad455e87f482db16f43e0816d0d75073e11c81cf0e7128b653889c714571f640adc81f02b620aa50ec9c7126627ca506ca75043e282e28f850c941329c42df89d5103d28163e18a010302261a500ca6d0a7e05fc3e149fd81a60b9c09149f982d6056c32949f392a625e24f8c50b0a7229b24f6c78b13061e0a47ec8fd121617224f5c96d12a605640b286d884eb09d455b827693d314d42a087fc93cf1a3439c49e3938226ea4ecca750a7216a24e1c58516221dfa4d5c225044621f24d2c5b506a1268e35182c30efd267e536828102ea25124c9c1a905f1261617282c093071ab435482fa930316dc1a8497f82c605ec412497d82c6067c412497b94da0a0c049827491cb1fa447245f98d5217e22dcca6d0d1a16e24bcc96f12da1f5c34082fe92e325b4149896692c323ec48285c892bf24dc49c82fa92b71f4441745d58baa2c3c39b492b926e24aa4aac5390a861ff20fdc1fb0402141a4a9c99913360bfa4a7c1b7034a29a418a864a927724ec2358a1b0fed18263e88608925f13c4497494594da09e4553827a8c9329ac32485009263147c497c5210fed24b635789c9137924ae3e98608924f28d45364923866a0c5a490ca750a3e16a4288870d14d916a62d48a74921b07c40fa8506921311cc23882f883a3074455d81d291d707c40fa82fc91d3034c472c44d085122b653a8a19127a1fda43ec35d06be0be2432c943128a0bea3f2c9430fca20ba431c90914e121862f88e2090bf21f453846e19d461b8242ece7b1d29212e73d8e8e88d339b47208468908b386471547c99bde38223d9cdef1c051e866e58de08eeb367c6da47699b3e36ea3aec7690eb91dae67f8d148ec333fc68d4443888633a23abccd319d11d4e6698cee885f10bc662431d863a32823a5cc8719411cee18e8c9a8e43321c64d446788ce2194716446788ce218c70d4467888e21847024447888e217c6f8444787ae21746f143d787421e846e643a187421d846db43a187420f5c22384671acd0e861d08da087af18941eb884b1a59189631088451a2d188622f87c91a01117e221876b19d5110e221875719a9) (q (ReplayFast.packedGroup 6 0x275453840fb82c629a203fc17d00fe06cc535407f94de1e4c412807f030203ec2ff8a73104a0604183858114de262c19c82bb0fd6167c17d8a6b02ba05c4536861d0efa1a84045866b10c623cc3da869282fb29bc5858a69035220944fb89ef16c6060453481a9060e29bc50d8a710faa1ee4483826308b20f2c40e869305ae0964045877d013a0fc430e88bf14da05f44c54b0b96ea1c2c5854b7594d206a44128a0f124e29aa5b7cb5d16de2dfc48188ef11e62d94183858114e6299c48187b514de08045ba8b7914dd2dfe53783070b02299c5b78a730792218c47788f30f6a2d941008b7916e92df65378a67060e058c5348b7f0fb6022c5be83c296ff162c5384b7d8c1a1f4c17d4b799032167a5bac45914e6174c11984d296cb209407d8b6496df0f2c3f8886307912d964128a6f16de060418385810ede29ac4c5815d067229b415d87eb16ca0bea5b7c70b16152d9630e877d0d42022c1e14b5d836629aa585cb0b14d90fbe1f88adb07dd1a4e53984590302174c119876f14d60b444c584d105fa03a434947db8fb629c22edc81d05a100de0ec80370bb521fe1838567021621fc4fa8a710f72299a4a1ca6f1306192a43fc10f021600e42b48a6f09ee141428184ff10fe042c18385671406299c3dc8a7090ff250c53489830ef621fa07cc10f021603e453749438352058c41281811286227c4fd8b5d13160ce415d4b5d82f629aa585c15d14d5250e4128a0f124e29aa3cbc0530b991a1604d83f08c1306cc53544d394d612b610682d194e629ac02584d10c5a01642d142018f26058c53441e18f1a1854328415f80060bf207dc92714d503e63c589830ef502ee37f8a1f141d02de4b48b0b12dd02be3858a35141d01fe3b78824807315a403f803914e229bc32183070c822d745bf403980fe12b407d8b650ace15a4537854f0ab613b427f84f70a0a29c405780b709a602ec53584d1098e13340f0892703be29cc18f8b75100229ac0bc807d030229bc37f800314d218245b7882105a200e43bf857314ce184413185d10f7627fc04e828b16f102ee05d8a6f0dfe270c1198a6b098e0c7c0238796817729a400d8a6b098e23ac0b9831e816f02dc03e825904b602ec5bd8a6a816f20940b18a6901f202dc4e1823314d608045be40f996f629aa057c30714de250c342850714d605c4412815f14d203e450d80ae8d0b1a142834b818fd620ba5bfc30705f629ac2688a730fce1e425bec04715852dee263831e96f30d0c17f417394d6011c17181ec81f329bc3c58b6a815f141c5378173104a057c0578a69138608cc4a28a3501f1250e37f86850a0d1e5e0fd81ec80ff03ec5b285670ad2153c2ad84ed09fe13dc282807e8f23250c0e146ab94d607a454a81ea8d0b058441280a904b51626119874684c718ec107c90711dd083602985ee838720144ad408986f229fa03fc07f036629aa03fc26301122094106882514de070c3c58797169e05a428389c900fe24f44fb8a0312ce29c440485890fb623bc4318ae880ff270c11986ab006201fa0e1ca6f0d5e0fec3bd87790e1602dc11986ab063e02b40e186cf041e1a12106c16314d1082e105820d063d022653780890f221e2c5bd4089811201f4537825b04b202a405d86a30a0e0c7c5bd8a69041a299c410802b14e22d9c404890716f11e4653786ff011201f41fd8a690c121e443bf823314d623ac0b8882116fa14025bdc07d14de1abc3bd870b14da0574535426394de098a31ec9cf13791826044807d006e0764053850684c718ec53340fb96ca0c1c2b3856914de153c2ad84ed09fe13dc28284a1093e12541318a690c7a209407d80b716f6270c31d8a6681f729bc18f80fb14e2275c0b489350b122dfc5ae86430c82182417d4b7f96fe045408788a70c112dfe35589c313ee167c4b3880b0fb62ba44318b7896fb00ac2834b7b8d5607ec5354b79940623ba355c23303d502de37f870b14da1aac13f80b704b903e649a8a0e81eb03d407c8a7e96ef29bc11982ed1646270a31ec26314d20c1c537807d16f2098c5348a7114de0c1c4eb8a1b0d0618f45bb4b7984b6096405486a301762de45ae86430c820bec3048a7096f32dac538831f01f21f5422c850716f2011c5354b798c5a0f2c4838a6696d729bc50185810d5a1dea304c80510ca291c18f80f9067218245b5463d8c86190417d88650c792dde50d8a6f0dfe1e2c183877b14d61ab449a89270b02283a5baca6f0f161bfc533858b0c76241c305877b0cb2260a0b9ca6f0dfe286c49a8a0f02e6141a131cb750982058c18f82cb04c602e43a34b7596ea2094283817114d5249e03e815d124d2dc6119873896cb128c5b24b6d85da0e025b5ca7306ce2a5c1b54b658ad213fc2828b650ace15a45378a7116d621fc53481a916d92dae537830716d6022c53385730c7616fc2e1877b14d629a40d38b7096cb299c5b285068b17299c2df858a82e705cc4934b7582be141a5b9c9351466283a5adc93516b52db653486a316d92dc60fa81d496df011401a882096db058c01b4b6b8e2a280c533863b0f712da604d812496cf174c119850096cb29bc31d8b650e1629b40b0815d14d52d965378b6314d21e4c3bd831514d605840b8882496c706a40af882502e229aa5b0c08707892d7e093806702452d76321858096b728cc2c88a0e853b) (ReplayFast.packedGroup 6 0x2cd44b347f38586034c0d687f2838329cc19583f501da0da20c6c18d03820bea5e7c87306e629ca5e6c52109d61ffa5e5c50707e52d06109846f168124c649e893086530ca418b4bc992d22c744b64bc794e6014c2278360978b07dc0f98a7e978718343be4bc185fa198c0438b7f17062e340594b1393762c4c4d94bbf8ada06dc1604bbd889a00b25ddcc830e9629a46598cb5150a325439044ff868213fa004ca3900112ee651a86f914362ad25dbca3d0a6a261a5dac7cf068220ba4c2c21113092e6e1bf83809733170c40f4b9794e21f445044b7b832a2e62163c08b058d2d1e75386f096372a8413045e79126179a102ca6f01a62a920fec1fd040a141a56accf9052233ea52fc3c715420f22525c5250af5183e537860f155a0af22f3ca190bcd225e4e48a4a9107225c4418cf919f633c46728ad519c5235650d89668fab0e2c1c187d491a3206c4da41958ca6065432847fb843e0b021cdc00f002a0e6c198844907d5179e53a87f716361fea248cdc51b8e2214538448f899e2dea15bc2b70ef511a6247846888a7123c4684407880e114a1e9c3d3196d0d261a48cb888d32d1c46a4467968e3a12231c5e71c3238c21a2c46914be0d14248846688c3118452f84631b592dde2308da8969311846d345e78bce2d2223ece3508f91e9e06b8b9a89bf137c53542d785ae29a43d38a668bdf0b442f74b0982422e5a3e9c1150fa5291e08a8a4693e329d41108b5881b3036458448a385d22dda18dca710636271c41547018dfe29d438086f313e11f9645187e492ff067c4bf4a0794ea286449a8a068f6f1edc5384a9f86aa2a7a2a2c1170a891e46453879095872b0c53549c3938629ba5d9c6fb0cf21aa433a492b912224aa3a5c8770e951e762e4865d0f3a138a5d8c81b10320bea5d7ca330ff504ae0958aad02492d761748b5c975b273c1474bab8fb2271c40f4ba9946e1fe25d3c46d08de0be25d2c6ff0fed2e8e2dd882897431f6451488b2953f11b454f4b9f9c6611f25cec94d128e14325cdc0d905f12e6614782fe972f254c3408968972b19f433a47e393321f8c4c54b93889e10a22a2c113021a1bd42a24b918196033c17c40d581aa299a5c7c7d9141104a60948a950255233e46788d096eb20245384b6b96d62dd453f412d82522a5c0964b8d80ca01a412e4b8b926627844964b899c3a2e1e5a48e2f0bcd2e163c98b788bcb014c2f2427584ea29b25c1c07100f209725bfc06d00e60972590c7090e0e0bea56ecc27027e3092471ce771cfe3a64471886903962b742e5886d1642219a5beca25102d1a8e53786a316f31de458c877a96eb371436a8dc696df36c442b8dae8fa71afc3e9882e96d7371c6e2837716cb29cc3c38a7095cb37145728dc686f70ddc1bd8a7e8dab1b541bd8a72908b21142344b6390320f62337c80b0cdd2d76029812495d7014c535451394ea14345758512963f29ac0db8200962329bc3d487890efd2c1e5378585160e1e02585c66114cd2c261078a66877b27841de46f78c6a182c37b887e95b729a42df87a70db527de07682fc93df0964037825e924f29b4671874519da340a3a4ca690b7e2c7a31fc74914d5083e31f820e91db23dc58488ec8cc70a043314923871e23f628f8516917f227445082fa90ff228430e877c8f2b34243ca8ce319d91e6e539836715b618b23b7ca670f3e1622350c0cf005d18264498b108b6711b449143518b660d422edca8f14ee0bfa2c4ca67120e16fc32944ff920623ba250cd110566343a16ec4a1092a140213ccb471d05092e19b82ba841b026c1f7420189a20e020a7c78f13a6205a03fc7310b120bf203ec65911de202c2cf403980fe00e42b3856909da13fc27b85050a0624d403e89f7041a05a40b18a691392058c5348a6f14ce08044b3814f16f9083627f84ed0ace01fc281850509ee15a401c807d14de1c2c536815d14d5053e35685b30db505263a382fc80fb299c03e890714e101f65378a670c760c1c0a48a6700fa176c5378609104a060449a83070f1a1e243cd879904b2022c0a7876f041a227c2c0824b0cba0b74350424b94e2299c2da86370cad053e537863b0c1220940c083070b0a29ac0ae89270e72283c169858104f2053c47841498ef6092c2c08893029e05243288653011606541e189530fb627e441446a182e22b2a2edca6f0c7627d42ed890714e1176e477820d1362161213cc45902ba1cc404e899509b60fc2106ca6f0c760f2c53988ef103a169422c8609046629ac2ed820c849729bc31d83cb14e623bc40e85a508b218243bf8a6b0466176c02985ee80fb29bc533863b0c1201f4100877f04661a844fa8a1910fe176c43183c5049622fc13c487f846629ac533863b10fe169447783cb08b2207453980530bdd1a8649a8a6f14ce18ec100877f060e23f45b586a091fb08cc03e80af14da026c13848bf8f521eac47e45db8c76169447783cb08b2176a43fc90714e11a860b18a688d27190c32082fa8cd7218c47f83c481f705a44b2407f927a15a4537807f01f505f63858a37141d05c619c82ba81f718ec533407f807215a427684ff09ee1414281887f14ce01fc3ed8b5d16fa2d9203fca67060e159c43f8581007215a453784ed09fe13dc282850316de299c183856710fe160401c856909da13fc27b85050a0601fc07d816912d6)))) (q (q (ReplayFast.packedGroup 6 0xfb406286c707d60cee19c833a8cc71b1c3314cd38672261a668c62b0ead33361c18ccb8a0e1b2a248cdc51b8e12444408a8099931f142e54cc79b9e31b46f943739b8a0dcc6e34afb95f631b2662c5c7141d330e3ec8c369983254c4c64cbf80ea0fca2edcc47000a176a62accd918a932f6002872e9977101c66c8d1918ab338c4938ced18a91b2e1fa83f106561b2a03dcd19080d01de03d80769973219c57c4147828e29fa01dca6903ea00ec0ea4cb786620c5a658c233134532be4998ad88a3714a428d85108c4b18943ae4a49819a025c09147bf91b209e452487be8ee30b0c10f8770954729bc0698aa2995b16ec3e04ca79266278456c499d9d3e26747504ca59bea381c2f88e1c8da31a3c5ca468b928e1abc31e46778cee1a2c33a44f38da213ca651ca2914392f565ea82f8994323fc40488f8993b1f644e38a2912cd326e6cc83a08177251c51980ba8f431dd43d047cf8f9e2e0264cc8091379325640989bc992729bc35786ff0ef532464cf86ce93e3087c10889f114d917ce2f98a6c8c7b200c31e4c8f94d216fc4e781dc991b29bc0698a50898b0e642624bc38e122f0a47ac67111e924b6499892c99170864115877a8d470b0c3514c75961e31d2644c6c70cc92f0e30e8bc2990f0f6463e477185d21dc2642c6f115f131fe2e189110fb2207a53dc5f70f8a29ea63ec9c7100626f25fac88d17e92bee6d88da51b722bea63ac12f026631d263dc67111f131e618488ea968f3aa47498b4715f131de090813118e91a262a185390d112d060b18b40988f33e46238cfa98eb254c4c885ff0fc21a3417f482582c62092639c3990b8131c651d83bc98df1a342ff4a0b94ea0e3c5054c5d86120bfa5fcc02318b92fa631c85b50ca11a8602786a097af17c44224a7b8396172c53d4bd589361a92471ce8b1d262fe2436c86d0b951c3616b82c30ef50d165ea8be90e1a0d12336c66d11c510be3868be9085d1efe33687be8f432f543d0462197d21c3431048bd97aa22f22f4cbd50bd10c765f4831c888f2f545f4870d17ae111a221cbe90e1a110a22fcbe90e1a117a39dcbe90e7518965f4870d0c492d2e5f4870d16950c8e5f483228c571c34315400b8e1a002c6668ce0839719b40e545cb8cda172a636cbd51bc931ae3868cca98d31c346644c6797aa379a632c2cb03e60762631c3d9137931864d8878298bf1a3c4c346d3947624cc3f6899089e71b4c279858e98bb01040174ad194ea20e4568850c8e831cfc3a04c5b920618ec4774c59811e049262bc0d501a61dfa1ebc63b0f050e863868bd517d20e843d08ae507ad2be6336887515f125a63148ce281f705a44b48b3701f531566828ccf0ead314e1c38bdc98a3272435789b4915b29d444988ac8ec31d842034c4f983226d25d2ca7514362e92626c9c91371312e4e3893d136931263fc8b3917b92c9e29a853f164629d2572cdaf15ca36c2336c66d1de228f4779466d8cda29b23caccf30f291e5e3cb8a7283fb29d44a387fe83f707ec0fe831e89ab138c57f84d4883b29c420e816b164e20a2623c29505220bf2597c1a714d51c3665f8219198108865368ce519e22cba10cc22114de1c3410c8a6c90bf371442f8dc6988b050c092499386620be240ac2791d2d203e407881505f506be0d7899298871dac3ae480b8c72241c40588f098831ecc4224c3f87e62a9c1fa45bd94de0b9c06985bc987b14e43e14c338cc6251213dc66304f52fae6198be997d203545f545eb8a7217aa2f9c09b0be530ee5a48dbc9873201c40682fa8b5314e41c3851f0aee2bcc2d44c37938e25ba1d6c3ad07e930d637d86fd05f530ce60a8322986329c42da880b120e20a233ac6b50ce930be0b489668b6329bc1618a6f043e16c22c3c09d0136161c5364b558a7e2d52616c3ff01221cb2615c0d3041d30a62038d031a31308e05882fc98430e1c60e4271814209c2573cb871cfd0fb61f58ae707d914ae53782c30a55307e5468b86983b141c55c83f101220bf260dc16903a501c61e080710791101e5eb8406868b2f5c1a2475d97ae1d72218cbd7086122665eb8898872b2f5c1ca43a197ae0e821ebcbd707ad30664eb8a70982f0e141938316982727844dd40a7814e02940ec497194de0b9415a451981a2013401742398a3214745e24063979225c411c82fe80bb017403183ea982302a417e4c0f87ea01ac1f545418a6a15043ff41ab80a206aa4c2c2c31309303653389110b7e1942605c38307160f2a2a4ca7511261522604c05314ad301e53a889f0ff930164a08b9494f3341c3ca874514f1300e02983209803148450d82588ddf32a43778caa97fb39dc73f4bfb93ae29c259ac987166a262247bc8ff100223da5fcc6871d4d2fde6e28dc702722a4a5faca1916e52fce03e87130d252fc600282fe952f29b41738277015209c22f9c2e704e10a1648d85f284ff0a1413f8a7e8b2729bc0dc85928e0b29cc1b58a9706cd1c0e381870505f52fbe6e286911b8d2fb653984d917cf014c1b04be58d1e19d25f1c8090c112f8617983d914d229bc53582c303ad2f7e26c8a7297bb0e2c3fe4bdb928a0a043674bd9813611341f545e794ea24f42f3474394da28bc3a1873497af349c16b8d2486930d2464b8c9e97ab37741c58dda89bf137c5e9c9e114e52f4631b89a494b3219452c496592ca) (q (ReplayFast.packedGroup 6 0x369607183609af71e4c6bd4d9d8c76253a6cbc33910a60d8265bc2331b390e5e1cb8cb69197224c4654d2785e210ca5c7ca7114ce20245c7437582ea0bf214bcbc503d507be0d288eb03dd022667c8cfb052e311c146837501110dce4c18d9682db05b453841399a16349c1b98139188e310a3efc2ed0fbd28ae5158a709b43060459a4b8f94e224445c78a709b3f0ce43f68bc6828731640a14d418f2635025d4ca750e162ea26a0cb450ef507fe0ff82fc8a97350409141bb80721fba0d9c2ed0a9502d60dd81b2815702ac05a86aa94bb29745384d9d83020e026cdc17504f9365e33d86da9b2b088c4bf4d9395de2cda6c8cd9114e122164428a809633215c4298b0e8adf15bc2fd47338e661cd458c8a6c9b230d841b6880110e620aa6c7ca710cde28226c6c0e101d20d9a6c5c813171536262998a7e9b0f088c11287ee99c328a46704d8581c203a41b64d8381c203a41b1439b80a614e4684809b07361fa20d9c1b305f13606029844f178e21cc1b64d7f9006318e4e3893318c52cf63fc8b3d0fed35f63c68d7b8c761dea681cd0308611c96514867d0e4a30126bcc45911e12c3e4c88b0f1319347e5a48d1e9aef271c40189ba9aeb24cc63a41e194ce18dc0f0414382860bf2692c3d91a4917562ea8a6c9ae716ec32941fd94ea1c2c51a81fc9ae3374c45e47c590061f125ebcc430e8a2f0a223c44717ad110e5e184430e8a310a145c73105161ce265bc353196d35be5398daf0f0e1e82145c193051535b66858d6b97ee0c245f74d6994920be2145c98f0516073c17f441f812e1cb20e5c1cb083d359e3c683d69acb086437f850a9ac7184c4a94d61873235820a3c147184d35862268d149abf387423e4d5d870e28326adc9d1132a25ba6accca508f9355e547872e9a6734cc5f7470791fe1c1a6aac69717a9354e4af81c305f524a63f48b929197286462a456f8ade24a22fecc270bfa3092309c613119622ca5a0c1a91681168628f83870b41349e6d28d990ed1345629c868499c30bec4af8aad8cfa259a2d8ca6f035a16c45568d1488cb087c2d3422d94da14e41168ce0886b10d42324c7598ea349a6a8c2ed013611346444d4f843e0b0c160cb910581169e1c385a6924f249c03d41e194ce24442da81e095e3282c5788bf49a9b122c240850a8a1b2bc42864d4b86461c8268fcdbd19df374c6344bf5871e169a3b8c1a10ee11c1e5fa8bf3100a1fac3834cb59b321da2659c387063e0fc262ac935015d1d4e6678cd70ea63152636ce0d1c41319e3498d4a8eeb026c09447698ed2342c63687871b621dd25e1cccf08be310c4b4875c8e4b1c943914bb58c662f0a4a5c805022e2ed244cc10b19dd19de4a586fb0ced118644c8460872b0e54230489b9132226a22ec3951135072e0e5845c886b072c21a48bd98ce22f2635cc671bf131a66338df687a70f4c6354349869231aa218cd1f0861319665a8c68947b28f42a18a6c97b72f6c5364c2b900230aa06cc3010b020362624ccb314dd146e28d8a748bdb17b453a4c3d996629ba345c9e10d152fa65f48a66982f30f45364b0998ca29a2532cc4914e916a62d48a748bd717ac53a4a47923629cc22c80530c591fce2b687f2925f04c458447d3821e1f4a383c10f148d1b464a6892e88f3253423c44d592721b4220ec4d514cd05660ac841c8bf30c6460b45cf8e0e24e434785f8879f015453285ce831b01541e7414d829a06326a5c8ff162931c6533865d12a6184c26a469981021a62046c68f18e101de066808d00ed26160d089849697068c0cf82f88ebb2d2c3ae40b3810e02ca6a4c7990f12172262cc13f18b132e67548edf1971351e68187608c4305a412c44078c42101a0f0c1e114cd3516536868f0dea1cd26a1c14b05f5345653782c3043e0af253dc62b0ea51e763ce8a668b7b29bc2b585bc8eb3219c3ac8a7a8b97219c2e545bd845616f2545ca8b08f926ce68a89b286970d2c6344bbb977631a2636cdd118d934564e386b50d6e30e468a4d4184661e024fbca6b192e2a141d049cb93ee0fd23d1c9cb0f462d0a69fc32f057534f618f854c9a77309c0a18c249a7320243e2c93d15b1172e2fb875903961f1422e85cb083d0e7e22a839e99df044c67742c185d20b0269bc2a30b09051e6128145028d298e35a83d91872298a69ac7410e4e1c9414549a193420bfa699c30b17ed1dae3b5875c9a63076c0b4896699371cbc64d4d2f93321f844c84d2d889a1a12695c2ed024534a616682df0bf5349e09a812f02662cb2692c8131365348e2338e9687a301541e8476b99a21daa368c6f50da1348619c83ec9a3b29ac64b8a8508bd33f66418a6914d6325c5428cfc9a3736e46854d19929a2b62295c2e70a55315662a86291a05345e28284ed04b12f7e26f893d15b2200c5ef4d158d7e26ea689c8ff101223ba639ca750a6a31ca686c383063e0fd2675cd1d086132ce379878d0efd2f7e5ef8a6a93ef303c02cc05913ed2cde6598c68936726dc59b89b2873f0e7c67545ed8a3e17b2685cdcf18d9342617683ba9a0303545f146038c2e180a67fc8ff0d260f2a67ec7210c5533de111822505f133d6034807907dd33be31a84fe99d7025c1f54ce99006329a673ca6d042633860bc87c299bf1c2c583473f8d1a266c340873f0d4d097612d8ab304b933663158cd899ab) (ReplayFast.packedGroup 6 0x1d3c39c8299030205ca169cc110d5506ee24a86aa833b299c0dd8a730ace227c50189fb0a0613dc282856914de153c2ad863b0ba2116465f819d15720c5c5358259034a133450088eb04660b8c1768b110d561dfc0c087990e621ce404e82d319660c3c3384317913e32fc537863b13ea280c45488a713fe25bc5e48bfb02d20c5c535419d837629cc2b3856914de174448c891f08b222a431d8a03114e250c44f89f513f627fc01e850309ee153c144896f179217fc5fd8169030206742c08301007e29ac1f881a51612243424786aa862f2ae44a18a6f034a23ac0ec8cb104b10a26454856914de18ec50188a71a920f643bd425994d606942668ab90e8e07ba0ddc9c709ee159c281889f08aa32fc01c89f5140622a445389ff01fa00f427685050ad229bc6178a670c76241c4a188f1037629bc31d88a9114e0f6438641bb84b2097c0dd828901022afc24a82f9103e20ac02785c3107e34c431680b106f90a265338259010206bc5cc81d2837713b4282825913de02040dd41ef94d623ac17e81770d55029e0538506829305d40f740fd8ad229bc37f856714ce35f407e88a711520f62096c71d11aa19f42c040fd81fa241c53840fd94de1bfc6be863b136223ba06dc5811771030e03c82fc807f024404b803905f100f657985670ad200f401f80c301b629bc37f8a67000222a41ec8d7c81b729bc533863b0796241c53840c3802a003c0098bd514e500fe2b4803d0a0613dc2b380c314e2200450d80c114de00fc45486410cd20ed422c83eb01363154536403f81821f6c537803f143629c453789351ab603f406d8c3681fb20041da8a6d01360fb422c85d114cd030e06180c114d629cc2688a7308aa2f9a06ec89f16e5036e4cb8801143629bc37f806f017e2584478814f0ce102fe53787850f521dfa037c7ab09e900fe50d80010c861a4c432867d153900f628184f70ace00f4533803f0182030c1d88a71017e29cc22a806f00a629aa037c36109a229aa01fc015001e004c57980db0ad229bc2b38a670c76140c27b803f00de0f2c44f83fb064e0aea01fc5690ace00f45338087011613dc28280dd007e241c538403f867229bc19a803e81bb15a45378567007a299c31d80870116140c27b8af3062e207424f84ab096e0ed4538858b0ba2098c22c89fb14060fac04e809b14d623ac0ea86ab0b8606042b9873105ae08cc34e814881b72f5453940bf920e160c15d407f91d61aaa037c90714e100fe533863b079629ac0d288eb14e2174448c891f14d627ec4ff8a67007e137c502898713221a3c6a48be90b0100fe355818113c22b2a01ec3b30a0613b427b85050ad229bc2b3854f0ab62bcc12e803d04ba000406080c3063229c401f8a6f100201bc501826314cd01be12e80dd00de200453780db076a0aec1058a670ba2098c4008a6f002e036c1da845907d6026c04e82bb04ba27ec03f8a6a80df0a2417e403f94e6037409682fd08aa01241b084d114d500f61e0806f0786218c21f8a71017e160c4fd8a0307f600fc1fd8a6f017e22a4077825d01fa0f341ea8a6714d623ac01e403f807e0c5a21fc015001e004c5ea8a72851b29ac0d284d10ec104b65398a6f19ea01e4039828300d20a5444f866b14da2fcc51b828d01aa1a4c096868f16e10a3640488ee851301e415d866b0b0501fe0d2807f091e0a340b9812983021cd206ec25d14de2d3c14080a901620a2406d8a6d14ce1c2c48389a314d608cc0d281ed03d6014c2478a730b060aea06dc63b14cd02fe43183cb0c76299a01fc4ab096e00fc03fca6b11d611641f5809d01361aac0c080a900fd00fe2e88a66807b0004537863b12860694431800f002610dc21d843f007e037406d8129017e1a540ea803500790ece47180c10a0613dc38383b305751c1e5388567112615a43838a6e91c7159c44985030ad229bc6e08a730fe2299a2e5ce8b1d023a4c4718eab0b951f7e53584d100a61f7a43dca710fb2171653889c70b8915f62be8879967626d2287ca750a6a2424287426d84da0a844c5439390f621e41c94dc188ea1a92679c1a114d529e603a806707e10a5e53581a1052d088666b822119e629e25a8c80916a132fe00e80170122141c1f8412b812232fc095406b80d604ac03a806d078501ae032806b0785313653386151206138a037c07900de0f0a1d6c31518990e9e1d383ac9b7729c43ed89c7062136de1c28335057536d617c87e9009e2d7a6d9ca73066e11245f6809714c136b6048872d00ea04925aac33516a92be6754886715f136ae1ec8b789a5729d444987f699cb27244da4c09889e034c60446139222184a5d1c87117451d76672875c812b02546954d6f85f221f428c4d199b3235ba30cc6190ef92b8e539836315c60da2606c46b1a31256e3f3895a840f29d42c087f683ff32a46558a6b040e07fa603c09d02451f0e53681750f852d6653a870b16b12df651a8a3d14da026c3634a938e161ff2364ca75113e1b22506c38311c925a653a8a33180d240617989bc8ec307d402586488daf1e6450a86d68ea729d42b48a0c8c5724045be440797d621dc64f8b370e4218ac3a98ccf08be101c4b4876090f71cf443d839292ab11541d5459f8b3e2552306c60d18192216440888486fb0df45494da59b4a1e5a6d4c21714d92f962738be48a97295c2a54da78c5a))) (q (q (ReplayFast.packedGroup 6 0xdd4538433f867e29aa3d1c1a11a9d1e1652e8aa88ef304345f240b5816a35ba3b0cdab14dd05b60b68a68827304e4539474f9a8229ba247c117091d0a4e08582928e7b227c1c58cbe8e1b28cc5be47078ec229aa370c93712b5046e49b811a8daf244c36b46b9974629c2349c95514e51a266bd8a6e8cc735f453745d797ea29d22dbcaf114e911962328a748b4f169c53a45ad91161f3a05dc88d0175142e53a85d70a15166e53a87ff16661fda19ac33514dd0e761ce8dc08b2708cc603454388b2365a213cb7914dd108650b87a286bb223c5da42c7821e252a13ec8a9146100465388a6b084e106c176809b0246014c5398011103a329a133c5b50b01096e4ed89e2842b1ae42c9416191f61aca008ca6b084a109c1ae835f02c2109421089d906be0d7410a801082c329bc1148a4e8133278463e4011813229c4008889f060e0d5c539870d0d26207448d88f9120e299a07cc9e11afd00460b08a1b0dfe02641838a6b06ae29cc538870d0d260d7c0bc84250022096c3c5868313aa03e435685b70fe61b6a12dca6912fa253423b80ef0ffe150c67340118dfe0c1c00885810b5a168459e4161813629ac04c817908361084213827d013229ac1ab8a7314e21c3440e84270842106c3318415126a14e451e8689060e1a4c0bc8a7305da1b8409180550e0e099c385859b0cd601bc5e687ff11ae237c12b8a11142a13bc2c782fd02c2299c12d825f058e2c4213ec2ed0dc209f22cfc5810b3d1a261fd86888e0f267c13d85070d13297c07083f28cc705e4183889301360bb437087070d1209f6331827c8e1b1f9c3c847078fb2224c3f28c668133109c43e80990f791c1629e852f17891c0e2838c3e8d671acc66246e181362ef234eca75146a166a30cc93d17491816302861883a30744534468f926a286c4f94679996a29c2138c935175d028e05182708cd72a4c53a4669944228945404643818a028417c429999ee085414c42d18c820b44608464183d600c4611436994e60da454c836a8c432cf453a45af8f4a205a1d7c7db075e18844b345ad929a1a5c53a87030fed161616b87930fe915ee0b4867d04bd15562278db48a473a9c76e8c848a0b130c525450394d2273c2df85ac89db39dc27641c58d2e0714323448f94d20bcc4e7848e837f06fc6a144f7885a10ac5e244ed9cfe13b227ac6ff14361ffa276ce8b0d0e2d1a24dca7306ae126a25bc04b0a0112b653582e90e8d12ae53783d9160e08cc3a3449f99be29ba24dc4d1178d123e33c8748887f113c0298b5e887718dc4d285b50b5d072653581a505f235bc02681c90c0d10e62aa857a80eb01d41e243d594e213944018cad14850ca618c8328879b2bfc40843b58a4610445b04293901a0f645e8426d84da0a4c41543b394d617342f7830906eb0bfc3488cac869b147c1c783c082770b8c09d8302867f19240f5804b06e90cee4f08933162500c60f5803107010cd63bc8b170b090c9e43c89b6864b32dc18bcabb03c90c3e3c6865309c616ec308895284af021c1ff83c48107021c03883c5018201e45c187e90106095a180c18107010b7649e8c5084f709ec53642d394ea227c5d48b3916510a6e50c8d2a85332d64536428988aa0492124c08704b908d6536873d0de61752105ce0d119a233c46c8869039621b44338ea91d2e09e45cf85f11c410826290851f0ffd073e10882c30d3506ee00a800f093614e41f541b388b2113447841af84660ba41768a6f16462c1a072c0d3089a0e6453682e717b2358404d802d01ca067654b82fc82e708d4104834c82371f445c040fd8886355c62140ef94ea1be451a84e88173212c370404988b2246c1f840418116162a01ec17503d602c44a240038006299a019c7050c5a012402782fd064a0be2001c03d0ad229bc2b3863b000629a401980410e2a1ee453840418ad2000c5348a6f0d5e35ea01fc2811b3500d6535863b0b4a0f2c477845914e62074256402b806a00ac092403d8ad229bc0018a691406229c45489831af6299a001c00314e100e653582fd11d602a435540039012159c2b48a6f0006098c53340038ace227c01e850309ee15a45378a670c76241c478845900060fec55c86c70576345401f832b14da0c045398581123e246414485e2800713dc2b388930a06227c0ce87db14ce241c2b48a6f0c7623c422c8cbf007222a450188a7128603f401e84ed0a0a153c00182d71566268c1198a6b034a23ac0208a6b11d6069416582490786123c3a382d28083097404580810ca20be42e1804d05ba2082001c4f70ace140c44f8a67120e15a4537863b11e2116465f88a91406229c4a180fd007a13b42828003010206bc05c84f70a06227c65f8039007a020417c81af115215a4537863b1406229c4a1854f0ab6008c02080ef03ea29aa077c1d50982127c0178a6b05ba0b8c08d8cb281730bf40b3825f14d602a405881bb0d3d000e2b38893113e06743ed8a67115215a4537863b1406229c27b8503120e23c422c8cbf0fae27d44fd89ff01fa13b4282854f0ab6097468b8b4f15d20f0c0b482fd01de0ff45e4820b00060694535400385fa11642b48a6f0ace18ec4a18907007a140c27b854f0ab610dc21d8439067e0a6c00184950d2a02e43a3400383aa00ac0118035007e0fac3dd800314d606cc146833a800729b400181cf05fe) (ReplayFast.packedGroup 6 0x1b465388809023329a453889cf0231143e6788d06898b34ec2ed43b381aa0ecc5988b5080bb29cc19b853500ba2e8a23fca75070e143a197ca731b5e1e1c68d411994ce29c448385bf191e05b45bd404194d215c402084c480f3033c0658ba7121229d44a684fd053e0a9415682b1039e29ac5be8c5114d2280438584590c7e12b403c838b01be2e943688b91010a02843208381065e2e6203cc507183a1cb408c847e80d301a403c83f0974711cc4848029004e0d825cdc4ad03dd11fe23f848307012e66535894d023a011c08c8a3d08fe2f7431f8bca9637144c28f8a748af705a458d857a971b1a0459642d187160e1c53240ad85fa0b440564b8387b230e46254a938dde2a4a507c8a9141d2e0634b85a08e070e0c3814b7f8c2a196a5bec81d1026256a5a1c79916852a5e0188c329227325c5358a6919062a5a240c48112252de62e38a811422283a586ca6b14e611540298361161a00a208ec119023a0fb25b9c953161d2dc64048cae8b3327242cc4b619012318a5a7c9c719312a66593854091fb14d447e45d98bb229d2262c1691801073e0e78a7082e71fdc0578172872f357453a41cf81a603545a88a6681af0ab415984c5126629c44e38a670892035c14f85211436073c4be87a714c20e5c19885f9120e1f6c5e0804b15ea36421d7c4fd070624cc22482ad053e25f43d3839706620ebc61f49779266254c17f87d7186d25be51e85390ffd25160ba81f1153123464a2828314d913162628a7489fb299c06984fd14e103ee1ec893313921a0c62889b911a225b45d88977186a3012056c0ad04bd02de07d80b712de30640e849f58f1a27d25a3c2a107990cce539833317d90a164838284943b1e4c50e4aeb8fae0f321adc35b14d123a657588e8943b1abc1eb46db826604bc50e416382d2058c36d4b3d8d1a2ce64cd893313152cce5358b2980a629ac0bd84d907012c8e53485bf0db125f60bc897c8fbf1f7c5c846eb83f21bac5344a4b85f619bc5254b1780aa060458f464193de190412f4b13929a12746274b0d81420e02584cb8d16fe2d72321c6430a8d13f640484fc84c30f6457840b1815a098405480b11531205e4e287991216285440b4b0394ea1c54364496b92de2c344b54aff91e22cc447746e58d061b92559c90715652bc640489c7064d135635a84d486030c045ca459b8b3629d22a3c4df17350a061408546952f2a142034a03889233324ffca3d1799032632089448053032401482f88aeb24442ba49f58c2210724e5c61105fd269e53489830e932754341874892bb011c62245b1939e2a5a27ec90701aa0ecc59888f0897b160413143b39012083a056c0ad014a2a621d5ca6b03ea12da1adc5bf0db508c62da8baa82e71684536412b836e3674537406b913e115445388a913ea27fc4fd8a030716000c0358a6905e61a245388809120e273c2df89bd09be1f0440f88430fb60e740b984bd06b608c41bf8a6b035e14041c081e3030204ac2a085b0825704ac19c898b12ba15c456d860e82e729c440489ff114e22a40358a6905e6273c4de89070b7e1f044218a030d1211544fd837f14d216fc40489cf120e0a3c4de84df07560d8419c8a6b035e06dc1c083b3030205cc4c5412b88aa04ac27e45b1866e272c57144fd86fa2b8a275c4df13c21e6a035ca6b000629c40d28b7500a6134444f8455114e22a44ff89fb14060e2c57888a9114e000c5388b750b62224c44f805309a206941748501121a000c22a89ff0716269c4f0826711d6024465f828909d613f4036807300d609743ed812c8b632bfc1ec85b095ff27fc4e389bc95e329bc1ec81af0cc61404486820918c6269c4f0826711d6024465f8087051213f4039825c84cf29c44838b7500a6134444f845507160cac6d283f315c6129404b8bcf13021f0418382668c9729bc357864a958f2c743e04abf9012312a276ce9709d9281e4498a06956719bc4784aab94d6243454c43f7870e141c1fb4aa994de15a42d84a9d868233fa2ecc5350bb11ce667b84750b81064e39c81930e61252653a8935174923ee085866f11f5134e2698a728b5b25242d64a9790122a5a54cca6b03d62a640f64a978d5e0c9a549ca8718ba07fa2cdc93d0b3529764f08d2e949f21945d2417d8b2205f2520ca4109c9292e45f811a94870c1c2c04a258a6a0e1c55c4a05870e1fda1afc35f17f1166e50d859a93c71afc63e49b78a4a2f124d2c7c113472c7441449818fde191a0ceca3d146a1c3465f819c92c318ec533495b94e6115419b8bec92ab2cbc26f870680cf019c13a494b8706095a489c489070123a60c08b1e8fab1f5447448fb8d5a2602059c093016512ae25684aa91c729d449e870e8a1b29d4286851091af148455a48d58a72026c17686c7024a29e417e48cd947a14d459a48ab8c76247c5a9488d94d2260c36d47fb85861fea445c911144a274c3cc881690f329d4235856718e5112e2b0844a90c7182c20e484b94d6133458143cd94e20f34415482186721fb461f444b889610ca408c5291b11010e02182f88fe7069455547e58ef61dfc535823300a60e0418a81a714d11f3e3148a7714d91c962df87930cb50f4e1e98ca906922d346418c81158e32aa21bc38b11550ec65338915086d0ebe1d883ae887710ec5384033806629ca37ac6f50e491e966a88a6c86eb)) (q (ReplayFast.packedGroup 6 0x14c68483310fd1129e5358bc5034a1aaa242c0d50c760ad223fc51f00b2000c235851688e329ac02984d916d910e62fb8434881b29bc31d878d0ef5102653a851f08fd0d1e53786af068d0fee53889d514990fde3e882fa87e710342048bc4875f149416a842d08710ea653386110b150dae02985a2803b0694010801d003213340f7435588ee20921a3ca6f0c762e12199ca710b861c5a18dcab10cad0b4651e8a330a150b064ed89c113790afe28382fd16f60fd2143c74d050e29b2158c38711f90a965358053163d0a7e18b838084f722946cc8b4884ef006c19583f684cf19346dd42619d2e2be2071c4df13c20dfc324836114d618b407188ea84bf3a2c46c84ec840b204c609420194e611241d441fd975629c20b9c1a1057d046608c8a6e823b24f437141198ada081206fca73089e0cca06cc94713e1035e45488f881931b3435e89b4818f29cc24d8357089e014c07185cc81630e2c1fd8c3e815329cc19880a8815b0fcc15d809d147a1cc2054c35506c102964e387d10c610216538802f18fe299a02cc51115e615da01ac1a5040100a64838654804f148428f81fc800f141c5368ccb147a009a000ca6b000e0acc538880912662bd44e3805914ce073c22c84fd05620ab414f82a5072e205c00087650ec61e4c57889bd013229a416d89db075600d43ed8029010a29a41d58a6b003a0084058869f154212940564085810a1f641c1841914bd021606a8609041e0e2c042808704ce0bf2042c3c30a42147c4ff81fd199629b201ac78914e2271c49983cd059235245408a11186d00060008a6d14d629c440489c700b20354042803514d21abc08c4085854a0ab415884fd14d624cc5388af500020094536800705660e5c4048a67120e073c22c80d50cb2083c32a838b07b22bc408c83ab0a0e30fc19887de80530eac2838029154202c201ac00701ae0eba000c00700b20acc1cb8a6b14e220244998af5138e299c48382b1055a0a7c15280d5166228d410480850226045c35a80010ef22bc408c81690af60eac01489ef01a600d41338038810b299c5388a6b000e0acc4048059072e0a7c15882a5166224cc51a820905a2232c57a89c7055a034c538890701aa196410786550b020f6438e8be902321f6c0458029078501665358007039e116427e82b1055a0a94159808500b224cc5388af10b622bd43b986b70d6a29a41d5820700d229b406d839680b30acc1568007010a001c052800705660ab453382b114e2271c02c87db0eee29ac40489070f1a0a7c06a89350dfe28fc347861105822fa45218172814b29d41c38752810b148450d851280b3001c53382b30e3a259433e8059126a1bfc2c0817280b3001c15682b31635001e538800714ea016423a8477172101664048ce9138e253415882a500b226ea03ccd13112a22441304069928a00f202cc4df019e032c3218b0c807b14e401e404194da024c0348276807b0e1c6654031928a29aa003c00714e1009e53686cb187e2a9c19c832b1b4209ea003c00709be12a469c40078196001a012ca6b007a29b2006c7890f322a02003ca71000e0cac06283390082009400380c50656010415882ad053e0a9418380a1001a01e4018400d929a0c1c050800d0062286c0428058804b2534158829f054a1e9c17c8025004e299c3c88809120e0e0432a80d903020f642ef86751626306a03cc2b1055a0a9408580db00f1021651a870f157a1a5c4538b8280630214050894d0062190429089ff09e207f45ed404185620ab415287150e261c2c61c8a6d01b2010417c407991a2032202cca9714d900a61d58aab0a0e02a4052825e800300040e782a500b1001e14f82b105660a940148b31000e13e451e894d0002073c3fe88a9114e016415882a51619016642988571a4a23a459a404181422a5a014c00709fa073c15882ad054a01045368aa708b202845c8802901be0d1c61f83ff14da29ac19f8053133e01641b640418082014c535404185620a941c04007800213f415882ad039e0a94020894d146a04741c08b0d0302001a020ca6d0be62d5c05080df1721001e4298857130d000653382ad039e0acc457800f0002136453540018002215c424883f00f20e145388d39120e0c6c352400194d6000415982ad09fa22bc00781cf08b20ac4152833300a62074063835505ba36b455c8b9b14d100064578a6705620ab414f81cf0566121429f8a6d0a7614b4593800f09f614d451e8001066e116449e88170cd62a6446d88a911a628441ec8a71157e271c0208355097e1a944de836b09860c6c16d8885000e0dea007c015001e29d423884a6915f0ac41528a6b16522e42239c4731b29229645288af15ca36f25ddc5351841299660a8323177633f45324bcd80a613441b041bb88aa026c19881ba8e432fac3904bcb94e2241c4008a8e95372a6c5384a8f94e22a3c53b8a9a978318ec6244bbd8c76246c5a94a9b89ca32b454d4b6d94d605fc5b64ac78fae26644b547b7958e1eda438c6b910e216ec5634bb5917e0a125d7c22b0efd2eb611e824103a52ea632e830e974b038407583f49747327c59b48f7868223da5cccceb043e343a532c21f042e343c65d4969926a25a24b7ca1b126a25ba27dca3d071613ec5324b7b86562f4a59dc9e119292cc610c870b057926264c58b3b1311242653885bf1759) (ReplayFast.packedGroup 6 0x2d4c47c85671596152c56889af137a188a40fc7270e821f8459a454b991617aa188c1a50b450b5656185a30c0e14040c08a7309be045c3f6824191722cd2094c2170b5100de094814b006e29d435a85810c3100de01b890d0776297a01bca71006e04a40d3823300aa140426f8b7081d7022c2b94037806e24341dd8a5e806f29c409481a70c7608cc3c680551586168c303850114e6137c26784c70a96147c12b82d514e220040c0890715d20f143ed80eb063e0c4450488290596275c41b883d006e2cd446688f9048227ec02c454b811615ca16ac54f05a90eee53889070fb617120e7cbbb16fa06ca094ca7115e2073c2a58a75129a198c119805509ea28f451a8a6d025229cc00083ba8a97073c3318a7115e211dc23a8af30f45073e0e78af114e1073e02a86630ea6198c5ba81a10466073c2d1890d14e2297c48387db138e207a0e7cb750c7629cc53889070c821e342a58194825329c448386630c7608cc3c68801039e0acc2b68b53123604a20e7c1a10f9a18ec4c281cf08b2246c46981430ca519060908131026a14922a5c64114e104a611981b30a96164c5af809b11d629b45618a35025127c653581a1121a181a4f7c09d0b26295c61e46cf9a220004687465f947a197c36749cd94e2241c4e383d49383227c08b4405926a10124dec46b1981212658088489373333c2ca49a38a62149c53f497d87920f0c533808b122a1e343284969949e29d248dc4591236026c363407396e229c2033c07300cd1ac653984cb0d61259635a89b490c71e34431494594e60d5c26949398f1a2dfa3f3c2fb117e1fac0e1471385d2300a072ca6f0ad60ad2020ca6d04560394173844d008118be53884fd0c5d045e4838712822b29cc5388117022a043c2c087e71aa5242e40e835711e123f626c85e48feb29bc2bc8ac50fe906f60de8a6a8e6f1cdc192873491f737fc65248e997de29c246dcbf716c92136539835712b5205e6b887df102d102e5e284f70507102c1e24249850609223b5c7210ed520b667788490fbf2b946dc436786ce2b841b1402d813600b2027c04f07751d2e22c80b08cdf0cac571457594e219bc2ba82fa8e2b1f7c2ef435b8e6e32dc39940df94d227541ad40158226045438a874e802729cc00a801314c2037a381c84d108620aa2e1c5c314e118a610c82331a6d063e0c781970e6512fe3a58c65192e1c8215aca6f01a60ba415a429f853e29aa1f9ca6b0702192417783f311d5058e227816282bb06c42b684b314de299c3c985bf14d61abc4e7863b084e192c536821902ba29ac34584be82c729cc535843f09a505760b1815c8363273c4a381b1101226ea2caca7b185201ec28ac629105906c6212859509be14543578a6f155e06c22f2ca6b00a60ba40f143b5876a0dea00dc44900360cac3814515928e1b8a0d8c51514e611245358c090bca2f1c1bf82e901220cc41b281b103c5234e1768b6891a3137c26889b8917b07d40f88a02915f29cc3f7895a880b286444980ae880723ac69f88eb080610145e248a594d607ec35542a594d60ba415248778cde19d21cfc535066e0e7a2f6ca750a6a17b2358c33708aa29cc3f786b105f11fc61a087f08773014c1dc405f80be018409141eb8fb223fc415417794d607ac2808177008e141a416cce319a11d6e53885bf120e1f02191c32318ca325c6a543958eae1e2444186cb072901a60348a6a860324e41804755926a2de20ceca330339066e3aa819903361d6c540867110590c76366831c9093375463448259baa31aa40bcdd511791ede6e98c6a8f5b2ddc6df47a7969222923cccb491b7d10c6682843080f7341403d43d387a63372005c3d300150d261a48cda8f130d2466e47578692002a217c42f0ead1d2e5f5874a8e732fac43b432386461d2a187c30f14cd068e0d18a6a815b30fc056450b8a16299a219c73914e90dae22b8432806b00d4535435586d629aa058c89f016106a60d4835482e705cc537427184e229d23bcc7b714e11d965e08a6e8ec725a453a429b853629d2140c28114d915d62ba8a7089eb13d453a475d93ea299a3a6c947015d141631d8b50829f289c0a742d585aa141204cc93301311cc608688fa8e2f281c53a4139827229c230cc61914e9151e2a38a6e872303341c840a5814a29c200ec01d14d50c6e18d8a6680b3016453a45af939a242c2d74213842625f21afc0d106bd16b640385ac8527043c149448f8226123a08dc805113a046a389c80116291c3e49a80ee897b202425e439599d60e52371c9cf0dc320244da46cd864621da365ca6d19c61d1428741a3889a1d1c023819f034635a235ec09114f2049234cc19f02f207b2327c9e1195d117e22f864e8d1f34645384675920e18ec57f45478f16324a1c8c3910d310256227809483cb0dfc26f8a6b03ca2aec2a3432594d608cc0c083248cd72f34539464f97ae1d7204ac053012919364ef839288670bc4299855d0865190e3d6872e8c8313944d18a9a8c630b2c0ed4609899e10ca13bc02104ed17ce31d8a668bbf014c68440b9817233222bdca730b1e19c4413431794d613640bf847105da014c18b45779bfe2a32292ca1b126a1a3c17f8b1d125d142e53885bb02b2193a27eca670b7e0652059c28307fe02ca27dc4b10c2513c653a83990ace20e2276c801114e1b8225fca730936))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc40a786871b6206343b68c3b08b6343c49289270bf6368c42482eb1b72082c2488cc6817b2c2c3ae406d80d629d4538804903e207d401b89150c7608cc02a8aff11e2116416f88d5177629b43d4806d061a03c411f88eb028a29cc42a885101e501b602481f500aa18ec01b891511e211640358a7515fe07c446a8a6d0f522eec3c68a710466090416f8abb02820c4c0828103020201b4085860b10c60f44328858b059a116c2e189251a5221544288bad173a02f2036c03700aa08cc48a804914e201ac53a863b15fe23c416f81f508b207c446a8a6d0f5205040838103020a1e341208263121a066c036863b11e204b442a8c630fa20d3a036ca73031a00d426885dd030201b421e88eb086e2d7c35e826904aa00045db89ad0cc5051622c805510b219ba0a0c45903e207d45dd88d514da24340f981f710221af41fa8171057e23ac1958a73123203ce0a78933017b1724587406b94e200dc48a863b0cb200a40d48037122a01244868a710c761e3402a823311e2090405e8a6d08b2098c03580f3047e0494475809d000a1d0451a83431a8a0bfc0ca858080d700dc48a8049121a29c431d8029046623c405e8a6d08b22bfc1318abb03e207d40358a6d000628d4039406b828a0414081810700d6073c60e8a3d11c501ae51a88e30c761e3432c876107b2066c3ed814114e601ac0008509056d051622c8a35028a238a0d4c3d9157d06562da8194828304b442a8851186205020cdc3c312fa170c2df825303a1051648681f303ee204439e83f50c1223ac5e28239174a039c2a6824d078502f631d896f0179050651a858109ce317a05ecaff11e2116434240a795fe23c422c8855199629ca024c23300aa29c402481cd0a02137c5b84049846601540d28501095e29c401b80490f1a18ec48a82410832104c02a8233062229cc40081a50c0e140426384cf09be2b0c0c080a70f1a18ec48a82410832104c02a8233034a181c28084df1586060449e80bd0832104c1198055150502f65368a351a6a077a053c24f14da1ea43d583210b261d0c16a814f103e163c3998a3d014e209c2bd88df13a2265451887c1017a2c3a024ca71006e18ec02a8233034a181c1888a731586060428084df035222ac48a878d16a6053c4288919166a28f40cd8a75028208cc1888a7316a6116448a8801034a140426384cf0f9a026c46988d50092246c0a1802b0986041c2c48822828329b43d485c9161e25342e040bd826e257a053c42d08260ce40b883a71a1a13c40a28141017a124c2c480a6849f08cc02a8a828483054c6b941ed93aa1d6a0cdc9350335077e2c9873283531fb41208284833722ac5a9814f10a22ea44c6404984661f34024412d906620f447840e9879603a44238aca809323c404d87bb0092141c0a0831e81d323c447788511595019637b87e680c729d429a846b107100de01b813714e20194031852114ea241c31d86210b0225443ff82d9029e19f45e4865d061d018e0328a7514e2018c48683c90fb6271c30c893d0259018e02a823301d6140426f8a7116e208cc02a80eb03da0604303850109be019453a803714e216fc48381510b8604dc3c6831114e6053c50d893512921ae42c082d90cfa0eec031407394ea24d427a406383aa1c8c5fd84f300c625b44ca819a80cb147c31d8a71059e03a40ef890d09be03ac48380370b8601941e283c911d61f6c18c807309a229cc400824f0102090c12981a90f0a02d441e8b52859f147c07484df14e20b3c5b843bb8c22182c4a9895f171a2f22167c23300aa03ac0f681810c0e03a426f803714e216fc48381510b8604dc18884cf14e620040a783bb0f521eac40f82cf1436288c2c783bf17f607521dfc3cd0fb6255c4ac83c10bfe28f41218058859f1e34167808b0e4605a412781da859f1e341df83c50fb60ff41fc82cf03aa1c8c34a81690c610eee53680eb03aa124c24a85a0859f1844305895f125e2cb2032c3ff00ca0f12074c0eb0c7608cc02a850101d2147c16740e98a3e29c44e38809121a241c02a83c5079201943ed88eb079a01cc07480e110821e6c1b1841b08b22d42167c63b14e208cc02a80eb0a0224341928907078a0f243ed806511d601b4400824f0486094c3c28841106e20f446688f908fe2b2c02c406d94e6360c6c6845912150196119805500ca01b4144812514e620040d940eb834e03aa11fc091027a111409241cd965e03ae0d08662806f1e3453880eb006e24341dd83c6806f07340a58a71120e152c53a8037047e18ec3c685c7039a052c53889070a9629d401b823f046601541888a731002286c0a786b905b20b3c27245c78d6a251c40484210b02096c10387fd11f2171c38f82cd0cb513962c789a4839b1e3453880eb120e152c53a80370466198c2b986110c161c6c38f81cd121a0f1c3ed8abf09ca055c29289350db913964148c31100220145398b1714b107360d08a7114ea08cc02a850109be13940d0823300aa140426f860714e229d41888a73100207344148b1d0f8113964a387c6839b139441b81cc8d7329d427a87f9115221922a5c78d14e203ac2a5890d07760f1a2a5c54b14e208cc02a8af1034e140426f8b708a9700dc28f878d14e203ac48381a50c7608cc02a83c5078224343ed83111586181c2808a730302137c40088290d721bb441b883d14da) (q (ReplayFast.packedGroup 6 0x1bcc37f86fd1aca17642868d4d14da12242438ce915e214740af83f5181e017410a83f281d329c40e081cd0c76019c29a878d1ace1dfc0a584bd08c9037e06f8a6d14e21bcc0e086f704a9037e06f838f00ce14dc07486ff124103a631d838f03821e340ee877f05ca019c0bf8537038201540e68a1d1ace29a40a581b9053e22fc2408d4d05a2235c28b40df831a29c2053c9bb0c9a20aa036c3411941019e31d806714ea1bfc3c681c10f06052c35a8a750b021862033c63b14e2019c03681c114da04fc3b88c3c80cf01b453686f300ce29c40e0878d1002029c5a9877f10aa15a465740a7814e04b423b847500da29b437981c114e20e1c033878d01d2037c3d18c3c825b01b453686f3038229c41c380670f1a03a405387530efd037e400890714da1bcc3c68a69009216fc4ea86830b9e052c591815107a22ed42ee82f501be253409685c081bf2754400890714da1bcc56380df13ce16e412782410dd21b9c5178a27031623d2074c5d110aa03a2096ca3d13ce037c3eb886b106103a640089070052196407481bf0f05029e5388ce900cd01b6053812d0ace1e341c381c100aa01b406680d101a61a5c380877e825b29c43c680a702ae0e1c1768a71120e015409f818d0a0a11640968136814f29c4674806680db1134126406794e601b43798a6d041601b43798a6d0a721bf437d86ff043229cc1c38a710f1a015405384d100b2055c0af80670ace21dc55984590c921c1c0f8803c80cf01b41c38701129a29c453980a70dfe08643798a6d0a7201642908055138e093c033415f934e24dc15b4157837a06940244103820629b2053c06d0df629c437e86f314da29cc0e0813f04c230e465784df00aa19240f887070a720e1c4838253059e029a033ca6d0a72026c22a82ed0f86049413b80bd00ce057c4bb406d8c7601b206fca6d0e820bfc2ea861103221c92036c0df14e601b40e0878d0efe00046b389af135229c45638c61120e11540ab41d1865602b206fca7303821e343bf80010bbd01b60e0878d00da037c2b5863b0efd037e0368a73070e29c40e0878d00aa0634282863b0b6220246b384590efe29a40a581b900020a9c2a98933195e2bd44ef81e30a020eac06f81f703e62d7c1868811057d01b65398a7103821e3403686330efe000440482350892074448389c712662b1c0ab423594e229cc3c681c100da18cc3bf800110120154282890708b223bc0c5824d126632bc0a7825b13be08d4166886282af29b402a89ef0baa055c3a041d18f1a1dfc0008985027d01b631d8a7114e61e340e0877f101232bc4ef813f0342271c0368251089201544838d67058a053c1ec8a6d0fa20f341c981d10ba90b3e29c88bd0c91094653881c104a901b653881c1031a141431d89071012359c477814b07b209444e38b7113be01b41e642c5870e14e417689550f9a332a15bca69134e1a0c207428594da28ec4f34269813204541ec42539266094c57842618342069c19a4255839a359c499825382961f9a0abc1571959093e090813113e509361768a82848304c430f85b882070bb4081420b81aa177a0efc09b0339077610c8bae83a31bcc31d878d18ae27ba0a4c14905f9073e7458e770d0e036c13c88d91dbe09820e6c6fb0d6a359a0e0c00b0de6070437f8a6d043216a20e0c00b0ece1bf437d8a711872271c19340958fd2025417c41a98c7627020cdc7d919c104de49989c7158e1e3412086530eba218c187813705fe25ac33b83f6820f342c57d885f020d058e539835702c506564e386bf13690636404867482db14c42288d2682ab28ec2e487eb132226240c081e481e7368c0794153891612341c0415182aa054436c4145932a265c32e890f029d050656e88da827f29a43418570825b026c3e6895d11a9041e3978442820b113404d89fd0c761dea081c44d14da08b43f48a828203181c0fa8bba8123024409f812481e71eb4416400b80162024538400b801629a4357878d14e2241c28185bf139e24242b9816d1395039e0ee862e8093012453440df8ade0f3a036c157025a0b242b783d080d722fc08b40498d06037a005ca711012002a01bc53504b1002e31d800b1206012430a8a7100da0f4422d8925006e1f644e380e119422e8416f82c5116a33a42fd40378016240c31d81b30c2a29c403680eb04661e3402a806b0fb2271c1e680e1194200dc41e894481c328a444a83410d7e2ab2035c00b14e218ec48180490c2a01b41e884e10f621e3447884ff05be1ad437a806a80db1e342da857280d71ebc1238c4c8093054c0a88938806f02443dd813f1899002e005838707161862005c78d0c7600dc48a800b14e2090420c84130092015403580370016245453884190826012402a80e10f1a18ec120805500d90386486841303e607dc216842b14ea20441fa8a710832105c20a823316be23ac0e080e101ce03cc674406b84662d7c54183210b2623ac5368005147601aa079ca750856182427b82390a9a09341e1406d84662d7c54183210b2623ac002870d00d70d0c05e82fe801729c44048a711c4e01240f881f5006e24546f58a850c76325c005878d00aa36640358a751dbe01b47588b5115fe116416f88d5182a29b46718bbb0d9a09043a287a91d16327c44385b1166e320c1e98d4b0a1e336444d8ced1a061e9c2f48e7719d2) (ReplayFast.packedGroup 6 0xea43b789f30d52059406f402d805a01045ba896114e2026c37f896f126a286c01b82e914ce241c0d9807314e621c412083f10802081c292875d017a25743ba8507055a00fa020ca71005a29b45ba896114ce241c039804114e501ce5388a1b006e00044e387130db628fc12a402d806e0e5c53880a7006e15b42b48a7512920e2c03981d114da0acc15782a714ce00b42ef8a72805b174422c802d03bd002e454880f001509ae5398097115d098629d856284bf299c31d86af0da1002e31d86ff1152229c2c089ed00161ab41a84097812e0ee2128c2ef0895091e0338a66840f1f8443583a283e336645388a731b5e1e1c68f41d1800607fa0a7cda3065d05163ed85b2820b115c693410183f21cfa007c00f14cd02fe5388105013102be487814f0b1d01be1c18449051a00c4665403794ce00dc53a86ff0cc6252445488a707b100de01b81011b1629ca01bca71020229cc534880114ce241c053863b0f1a06cc0a286ff0ba608cc01b81d114ce029c001800f0202045453989e100de1bfc533863b017e28d4331878d0ba62004483825308420a4c4d489af0ec2160451f80af04fa178417b87290c8a26844c741d1848e29b20a2c0a704a2029c09480a714d2299c483810114e6200431d81b30eca08cc01b87ab1dbe17c46ff87871b5e1ce464b8c9f03e21e245428c830e4233643ca87571106343c67584611176366461d8d71118a0e1c67189271b4636e468581611cee06fc43884530d0e39dc37980bf182a17c45398a670f1a2ffc6878dff1656278463a81d11bd62a3423e827904be118c3d9868f0886309c3978145061631dc5878a3d040e05c2128c12914d9091e29c8a67120e040453988010c7606cc04d83ed0672029c001800f022a27842c682511232247c4378a670dfe198c3c685d30c76094c2108293135e0f642c08863048e1aca12ac0bd0a49081e69d850683a328a46388cc2806f0e1c61680368203299c31d810103a2151c53a404589a2014c22a82ed03c6168c469804519950776533863b14e2162c48387310c160fdc6c741d1814e04041c38a670c761e3432581d10a8e0d1c10c8a6d0a72016434189c9126624b4290896d13be16bc32e858914e10406533810114ea1bfc3318253128e1adc50d82068323110c56e86428203029c53481a509a2299c3c6825302021bfc2e9866304661adc1d5858114362ee455a8a6d147a00c45018254820307745338a69014e0694268863b0f1a1bcc2138c3d165626b44d489b10466014c22a83550e8e0e1c0f188d50202141c0fc873f0de6029c2688a670c7629c44838ac7147e34d417f83090eba06444758737065628f41fa41dd814e04a453641d19032206c4d88c350cc5029e05385b114e1069e54386ef03b903ee116839a814f29c44048a69014e069c57840a7814e098407d8a75070e11545348d15121a14e404d86c705da024c19f84df195d05866ff8160839f24fc339416190c20584705418b9bfe17c446241618f6e1f7c41240a781f629d41c38261014e000422a805305d22d7c53686f314d229c449982e9034211540298809195e2bc457a81e50eda14040c088eb121a074209bcc270cce3092053ca671b3229c46418b4d182a0c8c68783950f121b2c675826b04f6029c6f585e91bfe17c44628db114da29a45428c971a9633644938da301e636e47058e211cee114c26a89330de6098422a805301f629d47588dff0cc603ac3b28af50d6e08cc0b0850103c6073c0fc847d0e7e35b4546410799c629b457d8d0b020e110c098818a814f09840298a69126628a45388cc30fb2271c53684d50de604dc40488ff15e22dc457a80a7145a1adc0d3897512e6328c1a08d530c2e0d6a135ca71100627846574269921a1aaa130ca7319d229c2129c6fb0d6a198a126c68f192e1daa023c0470c0d041653889c70d6e1ad44098341153a23dc0f5893f106a070a07dc10514d2251c37f8a1b05ba166434189c9103225b407d8973141d024e04983ff07dd0416129824d0dfe299c3c6826104d2069c082426984d2093417682610706094c224803100d2332c51e8072820b014c082426984a60934135894704d109ae126825312aa2dc4538426194ce1bfc126825304c2198c00085de84d31c1c26f87c714e1098653386b50d6e12f453842558d6a1adc2c080310c761bfc034815108b20274476827d16c5094e5398ce914e10946277849908b23482127c04d0451058602984d90c7e0402021ca61008502be0578a13142e1bfc037816118f509365368a1b09aa315445488a7170629c2120c38b140908d61c1844d183908565468ae6826b33ec1438cf88243008400f88da823f047c09088e8826704cc09a88e88033005c00c88da841729d437f859a83ff29d451a807283e3364c25f41eb83d629c20eecbf103fd073647d8b86838337ac2f88c40837f24140a7418b95ba34ca0afcedf0aee2e1c233866c82a30e1c28383ee82972e7c76f87be826f1e3c4e2862a8207213c42d89ba81d30dbc1b140df8f16275437240db93c21b4a02ac26b04de0a7a020c26909aa042c06d400f81d2019c02a804104321bcc37f800f0205010606f838700ce14d407481c10f1a18ec3bf84650382359c0a5878d0c761dfc0e680670a6a036c020412d8b0223ba074c0df070e019c29a805514e2141422c80e90432))) (q (q (ReplayFast.packedGroup 6 0x20041e742b5902a39fc7548759003f3a2c3438a90802f005c00f4141828229bc12fc93d14d629a41748a6701a6161453889cf1012097c56082b482830f1c0a0426594e2299c53485bf0c76241c13287931002039c0148982828329a4538880914ce241c2df80a5127a00a418e83f113c229ac16e8a72824336646678bff190212fc66b87210b2a368c5348a6702820484185872e85bb29bc5338a71120e29a44ea85bf036e134402982e907de121427e88090eb60a3c4fc82ff0cfe16ac0e3820305ea1a9a00ac56b14de0b743578571100e203400a85f487e324f453885bf120e1b8c40480a500520bca1f7c2d70f26183a00fca6d003e25ec55b8c9087d31e64416419f899e067a1efca6d05ca08444cf43dd94de2e4455243d38e1a197a1e8c9070b05041626685610a76041209ac1350e750e8e22083a287970f2c13043ad8e42333c25f8cd719da0eb21e7ca6714d21e4c53885bf0ca2039c31789830d1a080c0b7873281cf29c45338a690b7e039a10ac03f04290c866158172814730545ff8739199e0d2453382210a1e0c840518135826a32f21e5c2151d250e7e4008b190bc623b440585808627251c4f088010052241c345831302e6035432c41398fb60f32098cdb11b3200146d18db9182a333c5ff813902622b74217413388e60e7c17c4131999e2ffc25f8cd719da36645388a7314ce01ec685842f026604c21e4ca711012273c3ad417382e629ba100ca7309b201441ac8200878f299c534879304bd069e667859518521f3c0d34019999e342c57d80190bb618921e0ca73009600ec2e643bf94de2a8c4048ac08243342c33c812102662a4c5e1407b9b6201ec544813887770e1c04383ff07850c8639c8ccf06920884287832101450eb666883ac866b1e4c35784268647299c48382eb0b7e1b14328412f999e30541918cd719c633b45368bff0e720d241108a671a0610c4097842e800b333c60a832319ae33b45ff8335185201ec0028c471a7610ba09bcccf026d05ce1618172826f29ec09b43b987d20f7c28843358646335c5ff8a6719da30a403d8135066904961f283dd0a21023e10c82110c9501d65af808f010e108c20c8075024902c619580b0875f316420e41d983b22d9a04bc2e90196025a1b4c4eb19a60da21d6cc1517fe299c6a3812f080d0ea61a4825283b30b5c3c981d8874330541d0410d821a042c31c87b8874f1f6c04588b107850e8e21584288283050433c43a181fa0e820a0cd0b0282117a1d0cccf17fe299c3d0839302660c2c56a8c9a8737299c31a860c826334cc098872e8727333c3d081210032236c6238392872b33bc42481210032311c614439395ba0e821c0c3ed0656199218fcafd102d03f66678bff0e42334407e8a66850b3a2c14241379a061454218412f826e131207ec0fd025e0c7a1adc56716a50986754826086a3302c0d9872c868724d45ac433f94a62e7c23487b3108a381c5c48e8104d61a1c128433d94de0b0c10882e716822e443fa425184de094219dcbcb13aa320a19ac72f085d0cbe5378ac50a550c9e2ca8c290e760c8669d8c46863f333c62184c508bd05c651e8170863b2724480431985d210fa130c2610a45011e0fa82e9008d09f66ff85f104f90c4e179863c86230ba4599427d918a09f2187c56906750c360db83ac86031bc405c843885ef07ec25b850685eb1bac28042cd859a12fa15bc6f103fe0ada142c8150d0e0a12177c94d19c90bae4e788090af90b7e4d789ad130d0b665d8889685ab2e7c691846911c232e2142c8d9050909f6467827c85a307fc37882c4859f29d437f86c884f7136456f402d8c76198c35b802c84a3094413d42cd95de2e8a162c1df03950ade0ef843481470c8c57780a2856718ec035414b918a294c467814a850b081c754843510ce077a13eca5311b22e7c128881504f7072c7548867048d09e670e846284df119c46e426b88ce3a62130c27911b9095670588c884a71d5c44142519dba21a2127cedd10e9091e76e886c840f3b7c43441ff9dbe21d20efcedf10d90776045877c82ab24fc0aa4045808a29aa0e8c6fb0601067e29e825082db13241304041808229aa07dc0fb14d9059634c8a6a829f21c453841298aba05b2004c7ab0011008631a827c8037008400d40df91fa29aa00ac01514dd03161298a6e817b04a453a40a789860eba051c31d166d01ce49989bf13b626ea020c19f02f61aaa01fca711b32053a01bca6d14760a14520402d822e094c45f400f86a60d6404a400b94ce00fc053802d001e11bc01b846d17220ba4135846b14ea1bfc50d84cd129a06dc274863b127622a4453800b13da2ecc3958cb714da093c500403f94ce29c4053802d001e11ac53a86ff008224ec1c58a6908de00dc2368b9105d209ac2e8803f08b230b2020c44d14d2003c1c18c2d007f00dc053802d001e0ba42358a750dfe286c4a6854104b1003e007802d129a286c0208247007d0106538803700e629b405e8a7301360b94533800f0082258437f802d129a241c50d896f0482028c40081b307da3354062833d08f611e205ec0010bbd01ce0ff8041801e00b40538037000611d423b87a314d1003e53a800f14da04a4053400f94ea010401680a715e6003c2e781dc808300dc0538a69005a29d423a847715e61e8a01fca670c7629c40ee89d50b7e) (ReplayFast.packedGroup 6 0x11d4472842b09ee047c1aa81d503020b8c2e187791b020dec19c84eb1669009e00a803d14d601440648a67004e29c44998ce91476014c3b8844f138e241c31d880915ea2dc4578811b12ca01cc4ef86b707b22c8445f83050c3a23e430281dd122e147c2eb8a0b04ba015439b82870ea20a4414a800d0efe1f9419280a10fc629841ba8032804f00f453580510192299c31d8a7100d6009c092406b9266026404686b700d50146064808914d6005401e8771150a17cc60a8051002a00f453880c914d61dc438585f314ce2c4436b80b880a337fc20285f11a1e29c46748db11bd636645ff8739199e0d245358c97059a08846758c3b19ae1c2c533864b19061c8453d839514a626e46d18db90752226c3d385e9118e2c4475886d71266271c3438e8b10122dc455f896500e6277c35b85810e9a28442fe849108be342c3d08e771be61f243d98d5908a609e402840b9920e227c40480b9118223e205cc933113e037440488f91422247448b84db0b92276c587407f94d6031c24d8339166a2dcc0c0830900fd02260648a7114ce241c51a8933138e022440189e102822a6c27685e116c102263438e8b007a00545338a71019229ac73b84051bd62ffc39c8ccf075236643b88d0f08ba0d2464b82cd044233ac3d385e90be22a1466b82e719c633b409a80f3118e305438585f30c96320c07e8da30cf237cc636845311b22c44268836b00a606944838449014e0d5c1c78a350dae36c4063849b0f2e02a41d0833901121f2459e8d5f102a3aa405c838f0a3e29c44e383e507ce145c0668477016a227c06e88090b86284447c87c1123a221205ccdff0f6609e473f801f0de217dc21a80b9028e127427c83c1197e23ac17e816703b1051e53587711a1e13441b58053034a2a1464b85f1014e0d5c6f58d9914e2333c3238923098214a40a3834516d635ac17181e282d31f645108997186d052e1438a7c8283266c637411f823e29aa025c04b14d5047e2688053006a0bc425340cd819a1ef203cca7114ce16fc3c98a09074e194201eca7114ce032401e89c70a6a24cc2d385350c7620241c389070cb200a41ec847f0dc100f66cc8739199e0ea41a480c914e229ac64b82cd0442226c66b8015150a299c0c68dff0d0e3a2c31d8e27007a01e401e8a6714e203240c68e77182a366439c8ccf07520d245358c97059a088444d8cd7002a2a146ff86871d16389c28f85a90be2144c5368ce308ee11d467687a31a1e0d1c675813519061e9c6d180fd0f5a205c33c88c502c2233c5cf88d9102a3aa415b801f1cfe073460f83a1017e36c203cceb10b6201e46418deb0e42147c2f585f1026e29b467187a7075a17a40798e77029502de4998b210d46109c5888d490cd202da01ecd990e72333c1d48349019229c45358c97059a088444d8015150a299c404818d0c760e1c28284591bfe24cc4e386871d16241c7138be30cb200a46f583d901f2318c28f85f10dc206bc5398db109be0dfc0d285a303c60eac486803d14da338c08f8c83025e0eb473b87a718760c7c07988c514a6233c5cf88d9102a3aa40a08d0f0d9e1fea0a0cdb11bfe1a1c7458d99074204c40e687b31cfe211400f8300823f299c5388907023d04d660a8ccf17fe299c1938595026a30a208fc58b074e282200ccd0b023e0062090ca71122224fc4a082fb187208c2025c1f5009607a2064c01514de0b0c679860e80bb29c4404890712120e9414781690b86074a028c26f056900561e38141002a29c45338a690b7e29bc2b585530abe15a448383c91012029406480510c7218d435f8af680a32024533890714de16fc5a888ef15fe11641c585ed0a6a253460682ef15ee137c41d831514d60c140c4805d14e61024328833700a20b5c1fa83630af20ff4170837a8193366439c8ccf07520d2464084bf0442226c6888ceb0f4e299c5388a6f0ad6241c53485bf10f637ac2f485c50fae029440485691d62389c66b8e8b061e1a1c17589331b62325c17987210c6a23bc57f81891bfe19442f880c9118a32ac2ca8da301e636e45298b9f08d2236410381cb03be219c7548d23183e3054090416f80a60244269416b94d21e4c538890713aa16fc1b98d8e8283050400a851f070e14320a0c3c714ce29c40a0891114d216fc43d414194ce050406a8a7114d227542df89070c7218d405282f305f619ec56d81d714d505065388a67120e05bc16b814114de29ac06981d6828305bc537893314d2299c0e38a7114ce29a42df85c50fb6389c6cc8739199e0ea41a48c81097e088444d8d1119d61e9c6f585e90a3e1a1c745801519ae05045388a6714d216fc2e287d7079229bc00a8a670a3e0ee42d385eb070e0f6c51e83e114da0e9c32b816b14d6061459e82ff0cc22d720a0cdff0bd617c41dd8ce319da05047588c970e42069c0798e770295071e5398a6b13c20c341f74185918222dc479416f94e2299c48383cf14d600542eb8a3d14e2299c53485bf0ca2022c27e80a513aa17141e486d10fb61f5c4fc831505e60d3417f818502de10640e3820312e21cd21e7ca6914e2299c2df8651014a202436882f3031223ba092c12509350b765348b8e82830b74535401594d229c45338141000600541f84141878e0502173c391013611345c080d10f950006535800105ce06a40db816285eb29b45388a67120e)) (q (ReplayFast.packedGroup 6 0x278a001ca71138e00544998a6b007629cc034807714e2202400b8a67007a29ac01d8a73182a36bc6cc8bff0e72333c1d48349192e0b34110889b0f0e22ec66b8015150a389c49983870be237fc28f89c7000629c4535803b14e60e1c29a847f19d1000e745868719d2278405f8b8b000615a46f58c83017a016468785e90e4229b4671812f147a03f42ca88c5179635d40f881410d1e00fc3978a531ab207341a2846904de348c7408ea9003e0b42034caa9040900ee5388077101200f449983870a3e005c00a8a6715ea00ec53782c30aa615a40d08ad908aa014c0b982e9095a179458480d50a020afc17e8b5103ee07cc195885701d2204201dc01714e200f4499807715ea20245338907070e147c4e3801517fe141431d826308b2014c01d800315e615a425d84b9094602f402c85ed0a8629b451e8347010222ac4f08099107e246458c8b350d6e0f346a483250fa22c843bf403b982a1164538893315ea2a144048e270be237fc4e38739199e0ea41a48d991d6231444dd89b500ea259464b834b1906215c5b78b2f025a0d043908cd7044237ac09b889b0f4e30ec2f488c500763a2c3438069165e014c1c3851f1a1e128416182a70aa6157c5848a57095a17943b9876d03ca0bdc15f818107c602b2034c07f19a234746718d3b05da01a2040cb3d14e2271c3cb8da7078200cc351869f05fa0c2402b403b80a60e1c29a8337157230b412581ef06c623ac1fe81770076042417180ff01e900ce59e8a71138e26b416f8b0f0302266401986aa80ff29ec6ff859500f6368c0b08c1f05a901de53880170ace01dc53580170ace00f400a805300fe33a4538407f80fe177c29c88bd03760bb40688165012901fe5338a71002e15ac2b3803d126603ec029844d138e29bc03a8d0f0aa20e1c2f8851f002a01fc22684730a6a0cdc6d983ec80ff01fc6d88739199e0d2464b82cd044233ac5428cd719c633b409a8d99075211743d38da30f5a205c0c58dff14e21abc6418131074205846ac846910121a1c74588d90d5e320c5978a71138e3ac44dd84df0102101410381cb03be219c7548e77102902063438e8b11b2338c0988a85192e36c46cc83a11bea381c029844d14e2271c5338deb0f6609e44838417084a348c4a583610f36369c754833911d6219c35585010bee060411981cb03be28d43858b3d1316064c136837480ff26d433988d1103a2c841b08da7160e0cc411981a314922d2c0f1850105fa07dc0f986bd047e204203bcce914e501d635b880d136900f6538801514ce01d400b8567007a29c46748a7280eb06341d9817314d500f64998a71002a005c4e38567007a147c1248809001f29ac17689bb136a07945978179001e113c071403d802e29c42b3856b14de00f44048a71138e29ac0298a6d1476299c4dd89b512ca137c35b89070c7622fc47c84251496291c2a18709167a181402bc69115d60dd201eca6b14ce005c2b5856714de01cc01e881d12b500f600a847300261fa4029844f09b200f453680170ad629bc2b38aed0a3e29c44e38a67136a259459786b704f6015c48384170c7622fc47c84251b4e150c0e18b2107b221fc182808b0086097406183c480e729c44e388030206259414982b280af1adc5978a71138e1f641ae84b1079a298c19c84d900a62f1c13d836714c201dc1be403d862e005200bc01700ae14dc53889c7007a00541c785b708fe2f7c0398a7314d604740bf8b2f00ea005c064803d0b6e01cc5398a67035229c203ac2691ac101ce00a8017062e015e538807314e6015c674407380ae032401e80170b6e24f453889c714ce01cc401811d1aee259442b8843079a1f445a283d9120e035a039ca67019200f400b8057002a16dc535847314e22f7c49e851f138e1dc400988091896259403986b714e2004c3f48809120e014c53685b70e1624f44e38a3702fa1644508807514c20c1404087bd07b2097404e87d1105e1cdc0ad87dd029501d65368a3714e2004c3f48809120e014c227870b0dae271c31d8bc70afe2c4447c8339123a1e444428be1079a1f0430e81dd0fae16ec39b814b04b901ce100813280af005c23582b0802f00f400b8a6b14e229cc67482e714ce032400b8a73007a015c50585d7147a24cc536814114e233a423a849d08ee12a425a85330732146c00a80a714d606944f08803138e1dc45068907068e2cec4e6842b09ee053c35b84a703aa06042e1818f014a15cc590875f0515015e533801714e629b40648a71022a03e44998a350282009e2f089cc802f009c00b803d01f629aa00bc017004e29b401e838f13b1014602982ed089e24cc57a8b7115e201d414f8b2f01c605e45304017804e00f4535893314da14e400b84491466305c11682ed0722026c3e180530302298413b82fd077a0da402b8288806731e41ba400994e224444048a2d138e1f6438e81eb111624cc57a863b00a6113c1ab81691b220ce41638b21162200cc4f0858f107e0022019c1a51266173444289df147201fa013c03d004e0e64028851b002a29ac2eb8a0b147a14cc39c8ccf075236643b88d0f08ba0e644ec8ce3014633ac3d38dff150a30544998a7114ce241c4048af5068e325c641800501fa368c33c87ad102e05840c580331d6233a46d883a11ab211a473b828480670e640298a7106ae06940538477093a) (ReplayFast.packedGroup 6 0x19406a832e804b302c5a981b3123e246421089c713c20f542578611004a1d1c3ce80b8812b29a403f879f0b7e1a0c04a83fb0c4602b205cc507033a20844c8408b800229d449a8a1b01de29b45358a7114ce01a405c8a71000229d43208a6714de29ac0468935143603bc53682e515ea0094034870714ce29c44838a1b1012271c51f808b06120bf400d832b0b3a1d2c47740b994d21e7c04a40a594de29ac0008a75126a286c0778a6d05ca29c4533808d090a0af416b82c3012b299c4838a690d0627543b784fd13d501ce5338a7114de241c0008095014a29cc039853f14de29ac172808d0172212c4868db7067902e64008a7514d629bc04689071a72137c582890d01360d4406a817280e729a43cf85bf00e60122056c14d0dbd02965358a67011a11c2050c389083d027653a8a1b0e1d02560008a6d14ea286c37c8ad6811b06e40d0807e806f29cc4f080370fda1262045ca7112f20bfc3eb8b4680b729c44e38a2914e224443ec81fd1456327466183cd0b6a0a8402d408994d606a40054081818a0aca001c94112c90006538800314ce02040008a7301321adc35a82b280070204001800b14d502060018a7114ce241c0408a690f3e16fc0398048808f06840234081800229c45398aa900c901de6ff85f115150196401864e80b71f64514867d0d0213ec17f400194e20004001805b03c2299c3c68065001629aa032ca710fb228a453389110c2a271c2d6850b126625ac0cd888f1ac5016e5338a7100022444001861500b629a43cf839b17d2019202dc05b0002000c03b8a1f1126299c53889110c2a1f645d0861314e22954404829c80b701dc001800114e2016c4498a67122218541c38ba1080214e4106407780b60004538807701022224689806914d502062de805a80ef29bc0018a67000229c404085690ad6202444c8a7110121f644e381210e3a01dc4dd408180b614e400083870bd60edc106406981aa177a032ca7114d2123c2df89cf0ae9016e5368a670002000c03280690dee016a034ca67000600040328a71138e1f6438e808114ce29c40018001101201a453787d9122228245348a6b03420392040c0e11a2501de40489c70fb203840cd896b12ea1f4a032ca710fb224444048a0914d2035431d817314d5016e53887d91452299c4888615138e016c09089670d7619f426b8c39116607f42da84b080b729c453385bb02b20c6a00bca6905e61b42000c0650006299c5388001120e20240148049002e016c554406580b6005c537856900ca29bc25a839680cb299c53889070006019400b805b14de15a453581b7012e2944174860f019e07141aa406594d201243cf85bf00e5016e0018a67000229c4535818d0015000602d801706ae159c0018a7114ce29ac2688065191a014c3c6863b00161bfc00086010efe10342388a33196e367c16f4065802e29ac02d838f0ace000c5388a6709ba32340338a6b05da299c3c681570c76113c483805309a20a4c03286b503a101965338a6b0f1a055c00582ed0566292c4a2860b18b2138a02dc017000629c40328a6d0df2159c5338a6b191a18ec005894f00ee002c3c6805b084d01de535889f01a60ba408b816280cb005c5368567000629ac032800b191901965358a71002e159c0018a67191a16dc033893309aa0a4c032401794e2299c00b8a690b7e000c3cf890700e601265388a690b7e1e7c02480a505e501ce533860b0b2d005e00b8a6f14d606840398dff1a223ac40018a7114ce271c03b89330102022400b8a6b14de0684072408987e234e455f82051906022429c82e50062255404d8150811317c46f58d9917fe1ce45358c97059a1e24129845d150a1c8466c879519d61e9c2f488c51b6229c44998af51c4e299c3438e8b034229b467189271b4603cc6dc8a53173e11a446c8c1500a60ba42f284ad020e140460f81f91a461cfc2e58d6b108a1ecc0c887a0810301dc4998e8b14e2271c00b8a6f14d6068403983871bfe3444758800314ce020400b8a6f14d6068407240819c4e241c4048af5040a36c422a80530bca12b446a8a6d0102320c2a28b9705b2182c31a8322810317c46f58d990e7229ac64b82cd0f12094c22e8a850e4233643ca8ceb0f4e17a44628687034229c453689271b4603cc6dc8a53173e11a446c82070396077c4338ea91a46307c685805305d2179428081011ad501de00b8a6f00e60e1c29a8a6b00a60ba44f8824a80e729ac00b8a6f0006299c538807700fe0684039407f8e9229a203bca6b14e2299c03b807f002e29bc0dc80e480ff0ecc2ef4077802e29bc0dc800314e2299c53680e5120e202437b8aff0c721afc0398a69091e2e5c16c4073802e299c0728a71076605ca00bc003002e002c5354069801629aa02dc6b70d6a1bfc50d8b5a801f299c0c6844f138e24cc03a878d1012292c007860b075d00f6538818d09b204a4029844f165e0e3c3f2877f02f608cc03986070756004c3f4843f024e048c0f7832d1b4e360c1b38a6101ee03b402d82390785005e5388003007a005c535403d827e299a00bca71007a005a02cc9c70f1a1dec3c086370c66065435f8c3911a20c945ca403d94ce06341c8851f00a100ee06a8633087e30e4007401794ce000c538813f031a29b453587710de6198c37b80c50d6e292a00ac803113214143f8883b0d6a)))) (q (q (ReplayFast.packedGroup 6 0x1e9c64189130bd239dc6d180f3118a36e452988cf00322e7c04a40cf81f229ca058c01b000e01545358a67002e18ec538800114ea1154483807d126a28d438584e90cb22d6445480b30256033c4ad405594ce005c0008a75126a29c4483863b0cb22d6445480f8808b29ac5338017000229d449a8007146a1c2c2748a71120e18ec00d865916b222a40598bdd00fa04ac0588a6b09a2014c02a8044816303e45394007802e29c40008a67120e18ec00d8a750cb2034c53580d1034a29b4176801714e2000453389070c76006c03e800b01360a045008a7509a20a3422a805306aa0e04297853d000e234c0588249027a26da058c1490162134a069ca731002195407c40078c76241c2e88c0b10ae001a068ca6b14da0bb400b8a710002299c483863b0036026c1408a7514d21e4c4ea858904ca29cc268845500a6234c62c8365028602c605887b480fb29d444f807d0ec5012e53a889300fa0a6a00dc017000229d4538801b14e624d4276804b16b222a407c404b803629ac00b8a67000229d45388a73035229b449a84ed009618ec4838c0b01a2030c07c40d1814e29b404d8a6b05da06940cf87a51a5a09d43a383f9098e09fa061c1130216167a025ca6d002e299c0008a7514e206a4400863b120e29a43c989d50b12039c605844d05da026c35486ad12ba167c644401b94d6005c0008a7500361bfc364800a80370d5c53584d114ce005c0008a7514e2241c49a801b0e160b4c51a8b59025613a45ee88a71152239c22480b3014e014c061804b01a219ac19c83d9035e127c19280be81a329d449a8b591152229c07c8a70809729ac029844906ae134419b81050c4e03441d5804b06f20b8c2468d0c81a300746168a6b09a2307417e848d0a5a0dbc25340b394e229a40b585bf0f2627544b1888c80370d5c53584d114ce005c0008a7514e229b406881a50e0e115402982ed0c92006c44f81a904e2034c269401b83ee07cc5368383033e1e9429780a7003629fc475813d0165034e290824881a30f1c00b400d88b230b448c870b014a24f406583d90956277415f8541142219c400687a907ad033e00e8a6b099a12ac25c84b5094a141c4bf80a1130103360f68a70819724f464340c9814e29c4535884d1002133419b83571b020e0c0828907138e179c1a787c1015a1f6c2e180bd008e05ec05a40c381a60ba41618bbe817b29ac0d2833709962294253852d0575029650a89d31685009673f826b0d0e094200bc00114ea29c4533802514d2005c061800114ea005c533802514de29c42b680a514e6200401480bc818706c41f840bd94ce29a45398a7100ba02e61798098814b29bc00b856d158a000453a8a67004a29a4538890713aa29ac22a82a505d2014c0c080b914d6014c22a84d114ce01a403980a9014902e6536808d126a28d404b8809097219ac19c80be812f29d449a8a7113aa1c641cf807312b218e40f3408d94d6014c22a84d1158a29c44ea83370622025c3f788af011a0db200bc02514d229bc0008a7514ce005c12f83f080e729c4400875b107e2d4a00bca67004a29a402e8a6f000229d45358119036e01cc1f7801681473a0400f401794e2299c4048029002d017653889d50fa21c42023c38d153d0096537800114ea29c453382c3008e06b40618a7314d6183c1908173071602e40008a7514ce009453780c314d629c453980bd064228d449a8907100205cc06a82c3008e06b430783d103660e2c02e8ce30d36028c5aa833c81470504066405d94ce00940618a7314e2011c05e800114ea29ac1e88dff1a2236645ff8739199e0ea422e8daf0f0e22ec5378321112637ac2f485f1118a389c73b88cf146a24d434382c3035a183c60a80a319d607c45298b9f00ba000453a80bd14e2299c0618a7314d629bc190804707a2241c400817301aa0b0c0d6860f0366033c065838b099a30b45d3897f01922e4202ece8b0282205413089c7094601741898e930e5e244c10a40b994da28041ef8a71013624d4483880101aa06cc0d684af13c20334256899b017100165388a6719da001419d8c28819b06b425984af09722734256821306120bf42fc8b90819306b425c85f91735030e535804709a202f453781ad14ce29c448382c3000229d4404893d138e1154307817305d2014c25c80d50196083c5a8838b0a86022c15284ad030202fc51a83d2817f29c44e38b3913160b7c4c38999013213ac269830906e9022e1c58a7101161a4c4398626815b03c405640bd94de011c0d682c30ada183a023ca6714e229ac05e8047076605ca023c0bf004a3444538800114ea20245358a85199e1ce464b82cd19ae299c05e83f119061c844dc8349044233ac6cc8da30f5a0ea422e87a7102e389c7588a6f0d0e05cc680820f1bd60e2c07980471d1639dc13e40bf80ca29ca05eca71000229d44048a6b18962cbc53782c305d22cfa056c3f906ee04e452f40a58e2a29aa04ac8150795023640088730eb5011e535805305d211540d080df008e054c60e408b94e2241c3e083cd0b8616d43ed8581153e0c1c17c87ef0d4101ce1748484804b00040128a75113e286c138402594ce29c4483800114ea286c3208935011629cc400814f09da02540008a7500e624d450d80ef14da29c40528a6714de022c5398065013615b45358801120e0b94320808d004a) (q (ReplayFast.packedGroup 6 0x3a2c343893509da28d469188d902823aa401389cd14ba093c00880b914ee1cbc0e58a851906091c22380a30de100465388a731002299c534805d13c20c72003c0010432001c4498a19115a085c55e8a6c800f299c5388001000e00940108013004a001c533800100ae29a4008801880432afc4e3893d00ea1ad42c084bd00420d641a98298804329c4404893d04b634e431d8907138e01d455f86b50b0223e416d8857043224c425e8021165e137c0528a6b00a611542a1879b06c2354c1988305053214642e187c111021d54588805114d9006653889070c7619645358219025613440298455101224f4282865504c60f641c58b07169e06bc19288570b4600d4054890d013e0064019805f0fdd00ce53584d100a611542a185ef017e28f465f401981421ac2008c02500ae299c0038001002629a40538357070629ac10c812b09a2014c22a8a71120e271c404893d002229c440489c7014e0d5c1c18a6b09a2014c22a890704320cdc082801d0c4e36046c880ad0f821f6c3e880bd0b86011c04f80b5060a028425585068023006449e8a711012271c1ab838314d20864095863b120e278404c84ed01961ad435b88a911f220fc1a787c10fb6170c28c8299073a1a9434e8011093a29b451e88bd03a900662e6866b1b4e02b419c801914d6134402982ed00de1c14324401994da28d40198b07035e0c94524801914e6113c5388a6b12662bd4111822514c2014c31683611b4e085c536821f159a202431d8907034a00cc00486290d4625140b184190105015e533800714d6000410c812b09a2009431d805308aa29c448385bf0f26017445189430ca61f9418288a9013e1fbc04884d31002033441f88f8804b001c0008a7100ae00041088a6d000e0a8c10e82a9043629c453387ef138e24f403580070002087410d87ef004a24f415182a900260a940c0821114da087c00c8a6680d70a940c08a6b09a2014c22a8a71120e202428282630a86022c51a80be80af2afc4e3893d00ea1ad42c080d8803329ac029845514e2241c404801914d6014c22a80c90c4d006651a8019115202fc45380f9067219aa012c3c7000f29ac029801308aa17c46f58d990e72333c1d48349192e0b34110889b19ae37fc0008a7114ce29bc688821f0422086c10e82e919d629b467187a719da17a446280071d6234e44e38809127a137c56085010bca015c5348c83150a12b40f9890d0e4226e46688da301e6294c035802509be29c4483838314c2105c2ac856514be1f6c6c28703079a0bf41da879a804b389c0398a71138e241c6cc8bcb18861da47588a7514e21f14012884314b6307a039c07b183e0092035c0130be237fc39c8ccf069229ac64b82cd044234446758d991bd6335c533800114de001c02b8c830e4229a454289b901e608446718cd105d224f45388809138e2b0469c8eb10752226c3d385e9118a33b4536821f120e0ae41df80d51c4e167442b8b6f00f637cc1d0833e80af24f4538880914de271c56083f102ba2a8a003c01314d6000453782e9043a086c029845514ce06dc15287ef0b4606040038a6b09a229bc0db85e50002087410d87ef054a04641088a6d05d2087c0298455043229c453389d500ae02342ab8183012e24d451a81870b9a17bc1048c5306e2095c07883b080af0464268805308aa2a941ee80d500e602a2003ca69121a015c155806b0556087410d87ef09a229c4483880116be23ac1958d8506da21cc155821d04361fbc53889c709661f043bb800680d72d7c2f7405782321344029845514e2241c55283dd138e03541c2833101520aec6c88b53147a1f6c42b8853153e2cd202ac20710ce0b12022c68f1d02010e6ff81c0802f29c440189c7120e2a3a009ca6b14ce005c31d8a71120e000410c89c7031a20241e38055002e0f1c538880914ce06344e38a6b120e00040228acd044608940098a6714e2005c31d8117113a22840258a67002e29c40c681a910f1004e5398a6109b2004c227805319ee1fa45a580431b4e15fc017808503de170c3bc85550b8a1b5417187db00ae0e1c20b807080af29c40c6822300261fa453984d9025208945308acd071e0e8c5c9842d010e29fc20883c280ab1b2408d8933042e088c1128a6d00d628ec539844f00a6298457a83610c5a367c59e80550c361cdc0cb819910fe195c1ec85c3066202d4578405580ae29c2025c3d914e220244e389071a4a10ec0ca404594ea0b4c0d48a6d062e29ca010ca6900421abc0e7874e802f000410c8a6f043e084453a8a6d146e227c008ca75127a1ff2003c1ab045d00060038a710096299c5388001002e001c53a893d138e01d41e388090006011431d89070b0223e40968abf1a7229ac1c1801900a6137c49e8a6d12aa00443d285430f22167a025cce914e501165818a4a804b2e7c2348e7700490086534867b0ae1006e53a8a1b0dfe241c44f810d12d216943fc88c3004100661a18a74800f29c45338907000229d400b863b0036196449a800716b222a406780b11d16006c003804500aa36c45358a67002e18ec538800114ea30546718935146a1c2c27489070cb22d6445480b3150a28445ee807d0016012c104812b1b322ffc39c8c97059a1e241298ccf0442226c66b85f11bfe37ac34380a51c4e20245b083d913be276c0d785fd06aa1cec486813700f2) (ReplayFast.packedGroup 6 0x29bc43c821714da08644958a711002241c0a787d90c76271c52d893301322784631871d0d6a2254301806d106a2dca002c739199e0ea46cc8001000e29d410f8d0f08ba299c537863b042e338c53680131bfe0d246f585f1000a3ac41e3833514d6325c1a58c8314ca2a1466b822117321c846688ced0f4e03cc2f4825514a6003403d8df300ee11a400880130be237fc000800714ea299c10f8a6f0c76001410b8a6d066a29946cc8deb0e72333c1a4834b04422e640798a530752343c22e87a70bd2095464b8c830e42338c1e38a6b150a334466b8ced001a01ec6f9807708d23ac41128223002e29cc530895a802f3a2c34388d900aa3aa473b88148023389c0af400d99d229c2002ca6b000a004c00680111c4e005c6418a69150a1ce46678349097e0884000800714ea2e645328d991b461eb41d4821f1a1e11743d3831f1bfe37ac1f482550be2294c5cf8e8b0d0e11a446c821719c6335c6768c970e42334403d8c1f1a463aa40ff81cb03be1bc400f8e771cfd005e5338001043204ac0038a7514e6361c10f8a6f0c7629c43c989c30b1208cc22a816e8023299c000800714ea0864095800514e613446c38387044a088c22485670022001c53a8a670002086410f8a6f0c76192a008ca69014e014c063836b015233dc49480b506be10ac2e18a731b0e1e5c10c812b09a22b345388907101217143bc87db0daa0eec269837d00720b8c0558a7f102234f2006c0050002001c53a8225044622ba002c0130be237fc6f58739199e0ea46cc8001000e29d410f8d0f08ba29c43c380051b5e22ec2f488c514ce085c6718a6d0692086409580191d161a1c00e8a85001a320c53284bf1b4600fc1108b990f5a05846f9807708d2236400880190d0e3a2c39c8ccf0692299c0008219025600740068c83097e08840038a75173229946cc8da30f5a004c002803f02c217c46ff8deb0752087c687845d14e21e1c6d788bb0bd223146f9807708d223647038a85042e338c53685671cee20547548017056e007c73f8279049a1eca008ce27183e30546918ea903fe072c0ef86f1192e007c07e8044801b29c44008a670002001c53a821f14de18ec10b8a6d120e086406686891386004400686c30d821a344cd88f90d4e20ec41a8727166900765388801000e29d41c38a670002087c537863b042e2b344838a6913aa017403c8011001a0bd41858263147a141c2b3835f086500665338001043204ac0038a75043e29c44008013070e29bc31d8acd099a018c43c853506b6153c2ad826308b22894616800d14d2100c5348225044629c44e384b9094607bc0ea80230666051417c400d94ce00040038a75043e29bc31d821914e2162c02e81891285001653380010026001c00686871d1629c440085f11bd61ce466783a91b3229d410f8d0f08ba29bc31d821719c629b46ff8349192e0b3466b822117321e9c2f488c5000a004c2f88dff17fe1ce46678349192e0b341108001000e29d45cc8d991bd6085c6718cd719da087c6878a6714da29c42b389c7179630a40798a531b460ea422e87a70bd22314537863b001a1a1c7458801120e053c1c38933078e278419a8d75150a320c73b872108a6334446c8c430ed237cc03b8e07102a3aa415b801f1cfe09e43d98c1513ee309c00c8c24800b389c5a98c15000a20fc6d180f3019a294c5348c83173e2a1423480fd11b21da460f8d231d5207fc0e581df0de22ff400f40199a761cbc330830b02822dcc2838170801b29d46c38a7110020e1c10f8a6f0c7608941118acd120e086419b80630a6a0d6c2a7855b0256116441f89c707ea0fac06687c100a60f341fe81fb14d2170c31387db03aa355407a802f05c60b2c08881db046e0c0a003c00700020034003800104321c5c4658da8801b29bc10f82110bce29b2003ca71000e29cc00680648023299c31d8a711002241c2df879313aa18ba006c011000e29ac5398013000229c453389c7127a0f1c0108019004a299c0038a73002229c44e380190002004c53583c70042200431d8907043204ac60584cd003a009c400863b120e06cc6058c2d003a1334010893d043204ac156821b055e0874151816d17360964592852d114e22a406589e5001a1744053887d0faa0e8c27b82970c0e120c0268329045d009e01388010c76241c0d98c0b127a04ac05380f9020a30b400e84cd060a22a44f48259046a100c54a835f00822d9c17c81b510fa16cc1338586804f1954455800d0ba1009651a80f90282009a00cc63b14e2200448388a70f221f4400c88f8804324f4400863b120e06cc10c812b181629b4564808f01360bb427680f90052030c053819f1a5a09cc3638cbf03f605d417e802b0e8e125c0ea401194e2001c539801100c9006641a83cc8023004c2f88dff1bd629c40038a730f0e36bc5ff8739199e0ea46cc8d1108ba22ec2f488c5000229bc1088ce314da087c535834914ce325c1668cd7044233ac0f88a530232389c5cf8c15000a11a401f8c1f0032001c53580131bfe0464713800114de08446718ccf17fe1ce464b82cd19ae29b46888a7314e2299c002803f183e37ac2f88349044233ac0f88a530f0e36bc1d48d9908ba22ec2f488c5173e11a460a821f1002241c49e865500222a1400e899d1cee39fc13584ed01320984179885d1906010c07e83928033))) (q (q (ReplayFast.packedGroup 5 0x1d1c094846b048a08f411d8243044608944d585c1014e1fcc29384c103920ca40f7840b0276268c2158282801b299c538800314e6001c04480048017299c0048007000629cc53881a914e900260038005001629aa003ca6f0002087c0008a6f04220022001c00f000200445338a71000e0034002800303c20d7435f880900b5004610b8a6c801f000c0068a75000a02ec003400d800a001c0058a6a800f001c5378001045629d400180050432251c2a4400794da29bc0018001043e179a001c00514e2299c006813f14d6000c000800d055e00445338a71000a001c029800b031a086417689c700b224cc35a803b001d0046006801114d900360008a6f0422000c0008a6f15a60022001ca6b14ce29c40068007000a002c3c6800104320f1c31d8003018a1dfc11980530022003c536401194ce001c0028a6b0006000410c83c70cc6002c37b83d90c762c445388809120e031435b88bf11f2245c48e878d0efe08cc16781bf0d7e00f40aa400394ce29c4003800514d6002c0c683c7059e000410c80eb055a0a8c1158a4514da29ac00586f714e220240c689c7000626cc26f83ab0632014c22785e505fa369c159810f009500360008a6f043e29d4003800514e2299c0068a6900fe0fc453583151545003653a80051436001c49e8a71138e29bc000821914ce241c404859b1a721b842748a6b165e28f4120800912aa2b3c049803100d20afc5018d78801329d449e80010432001450d84e9146a29b2003ca67000a0024003800114e20034537878d0432063431d877f06ae0e3c22782330cc606f435b808114d619ac269816309a2018420c87e5013e1554060851f00e10036537800b14d50026000821f000f29d40028a1b14ce29c40038001043229ac0068a6f013a24d453684e9044e28f4519845501360fb4198822917220022006c01b001500260008acf009d001e0028007041600140058a6a800f0014000821914ce29bc04e8a6d159e29d450d893509d228cc51e809d14da29c448387f7115201240d6806e800b00045388a67000e29d410f8223044a29bc002801114d60014000800714ea085c536821f00120b745388a67138e0032008c3c7002233a45394011926629bc53888090fb2271c38e863b000613fc530806d03d620fc535890710f6170c4da8af5165e2f1c28c8992801b29c43ec871d14de18ec483880910f6316c499850503d6170c44c889105920f6463182c113be02da004ca6b000e21e40068a750002001410f82dd14ce085c5368a73001229ba006c00714ea299c000821f14de00340028a710fb2241c4e38a5b0e3a0052006ca67000a00040038a75043e) (ReplayFast.packedGroup 2 0x29c410f8080801b001c5338a71000629cc004800b001a159c5de400d8012003400180050002002c533800714e61fb45358a6d043229c440189e1002229c409f863b043e003a008c06701b600dc24c8995132e1ea43d580ae801f29ac5398a710f1a055c401838714da08640c68c3d1656016c1198a6b099a)) (q (ReplayFast.packedGroup 1 0x2c006822b0012001c0028219005a299a006ca67000e29c453a8009000606a4539400b800e00340018a73001600040028a6d14ce002437b804b021e) (ReplayFast.packedGroup 0 0x29c40018a730002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800000000004000400000000000001000a010000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800000000004000400000000000001000a010000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800000000004000400000000000001000a010000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 76, 85, 87, 100, 158, 174, 219, 229, 231, 235, 250] 0x40008a00800000000004000400000000000001000a010000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)

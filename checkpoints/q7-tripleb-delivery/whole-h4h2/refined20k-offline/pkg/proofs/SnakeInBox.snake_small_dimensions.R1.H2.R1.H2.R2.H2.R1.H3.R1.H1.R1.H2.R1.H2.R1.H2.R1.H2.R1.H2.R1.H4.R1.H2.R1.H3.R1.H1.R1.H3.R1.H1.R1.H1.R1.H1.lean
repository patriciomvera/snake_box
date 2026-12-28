import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c619c31823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141b9)) (.fork (leaf 0xc217c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1131c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10218428821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1111e9)) (.fork (leaf 0x15226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c436869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x73066)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e841) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee15c1b817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1181f7)) (.fork (leaf 0x1422744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x1c22844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10aa13) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1cc32835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239464869)) (.fork (leaf 0x18628c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1101ef)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb255d2b8)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc59837)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda19431825) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0xd219c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d21e434865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1962ac45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf616c2984b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x20220438841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1131a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11018f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b837)) (.fork (leaf 0x102159) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3945686d)) (.fork (leaf 0x16224447889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c434831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0x13224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1121ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043e879) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19422825) (leaf 0x128820))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x117197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x72064)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1101e9)) (.fork (leaf 0x19224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x16e2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc217c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10f1c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11a804)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165a091c1230e3a2bba1bfc28104c10b8617382e103c9022e045865115d90df6577849b0946024426481fa86f3146428d879486c7081c3e9870f0e0d0d6e13481b304b90d4e103870f0e9a1c1a1a7c3e307be07ea1a6c18d15c90d2e570808704d2032a1a4c4670a9d0d1e35b8ae0865325a41944345884e104419ec37d06fe0792195c1ab128e0ca64b681fe864f1aec570432581d603b40fd4323922a24640f4432192062baa0d5caed128606ac4a3430f86da0da40f2430985d609e217dc33b068207ea17acf8f1f3d09261248dc685bb09246e242db8492370a16cc2491b810b5e1248dbe842f085c67142d5842e3382169c21719bd0b4610b8cdc859f085c66d421f843e3352166c21f19a50b2e10f8cd08583087c66742b7843e3332111c22319710ad61118cb6853f088c65a429d844632ca14dc22319610a660058ca8847b08f462b4297847a315214ac23d18a50a4e11e8c508443088461b4227844e309a148c227184908a61148c18843b08a460b42199812086410e8bfa851f08645fb428d95be186a145cadb0c010a2615a88b915dd09fe544864d0fe109f622980de84f72484224840e84f31084208427795ca1e7c5c3879c84e32b8401b80c684ab0dd40f2425395d6145c127c2c70659093637686ef15fd01b603681e48497038457142499b7600046de424795c6037c01480e2848726cc4da81e8807b2ba418b803d063d08fe3be8b810ef508ae6178c31011b193c0468aec844b199c5734223995a081c657421f9992332c09ac1350e4e2b9a09acae5026a2bc210dcce519ce055e0ab874915c9085e66b820b19b1085664c8c9718da2cac637400b98b6002c117823d192608546238c5718ce002c11e82211926085464a8c7b18fa31b46378c6318aa08fc6224215990a320c61e8b27187d002e1218247047a31641178c4b045630ec1138c2d044a085c10d821f044608540058f9d1f362ef2005c00b1795085610a8bd88447088c5f1421f843e2fc210dc21b1801085e10b8c10844b089460f424798b631aa121c23d045e088463f8c8118da31bc62d8c6718ae312411fcc37185e2c7c618421984322f941018be6843308645f4423d989a0824627422f844208ac61c4221845e08f4110821d0432302c6068c0517f22fec5fa8be902062f9a11ec229183508be1138c28845708ac1148225183908ae1138c2a8453304c0018c14844f30841028c22844b085c1108c0e842f086c10b8bfe8437087c10d8bee843f088c10f8be08447088c1128f9b1f322eea112c00b1791088e10a8bd68443085c10e8bfc842f086c10b8bec8437087c10d8bde843f087c1108f991f2e2ee2110c00b178d087e10a8bd4843b085c10c8bea842f086c10b8bdc8437086c10e8f971f2a2eda10ec00b1789086e10a8bd28433085c5ed821904363e4c7c88bb28437002c5e04219842a2f3a10bc21704323e547c98bb48433002c5e1421797a2085656e8bcc80172b645df400980122dfc005421380122df4005421180122dec005420f80122de4005420d80122dc4005400780122d340054005800a2c3c003420b800a2c340034209800a2c2c0034003800a2c24003400180022c1c001420780022c14001420580022c0c001420380022c0400141ff95be2b6c57d41fb95ba2b6457c41e995b62b7c57b41e595b22b7457a41e380162b5c00441e180162b5400441df80162b4c00441db80162b4400441d79566002a0e6caaf00150716556800a8387291400541c1947e002a0dfc9a5001506f646d80068377236400341ad91aa001a0d5c8d3000d06a64678006834f233400341a19196001a0cac8ad0005062e4558002830f22a400141819146000a0bbc89f001505d639e800682d71cec00341618e66001a0afc731000d0546397800682971c1400141498e06000a0a3c6ff00050516341800682871a0400341418cfe001a09fc67d000d04f633d8006827719e400341398cee001a09bc675000d04ce3398006826319c4003412d8c72000a095c6350005049e3178006824b18ac003411d8c52001a08dc627000d045e3128006822b188c00341138c42001a088c61f000d043e2f98002821717b400141098bd6000a082c5e90005040e2f380028203001c2f2800481ff001c2f1800481eb001c2f0800481bb001c2ef800481af001c2ee800481a7001c2ed80048187000c2ec80008183000c2eb8000817f000c2ea8000817b000c2e980008173000c2e88000816f000c2e78000816b16f400440b38a620022058c52f001102be2968008815b116c00440ab85b60012054c2d90009029e16a8004814b0b4c00240a1859e001204fc29f0001026e14d800081330a3c004409582920012048c1450009020e0a1800480f305040024071827e0012037c13b000901b608b800080d702e40024069816e0012033c0b500090196059800480c702bc0024061815a001202fc0ab00090176054800480b7029c002405980de000202bc06b00090156034800480a7019c002403d80ca0012016c063000900ae03080048053016c0024027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa7c14a8ca11946326464b82150bc60a546508215192e326465186e5190a32246398c5b0451178e57080f3190632246398c5b04510a5614a85e30bca0a5462d822918ea3174149859504560a4410e85a5051e2fcc5898bf48bcb0a546378c7318b608a22f1cc6d18e6316c11445e19a2a1eac68b45df86c20d3c1ce40e381c62b8a2eec97b13022bfa2d2c5a5180d0ff61fe8f628bb70ff47b04295852a323a115c22b186516562ca8c408b5b0bac17782e30b5a281a2ecc79715c9173e0d885ce8baf285c50e83b08bab3cf479f852715e1174e0fe8b2f04011446290851115f9174671783431c61173e102836d031917366b288271acd172e73f896f1d01172612381fa814b2ba418b80a50631171e6d082871b3d17164be8afe86370c6c57445c385622bb22dfc04d0c2e2b8a2deca1b0b0916ee576834f0b732bb41b08421073506460c88ae48b6b0d8420a45b395de2a245468aed0562126a2d8c41516ba103a020caeb05c6113402045af945e013c50345ad945e2baa2d5caef056215ac24d45a992d6259c57f45a795de0ab4264849e819f2b840678b11019514be3a6875303d10a1e1438ae7112e2b8a25dc1c9038e079221ec6650d9d0cce21e8af285330ccc575422f8ec21d8c0f4422389762bc2110c5250a5d087e10185f6842f1d743ab81e881cf2b8c1258b2501cd002e2d385a9042e087c1138cc70446002c62d822118c60a6410a8c7680170a6410a822f18f632440058caa8b53086c67845a799e6340215ac21b19dd089e15a85a7052a3244113822f18f9169e6538295191a320c6428ca519322cb464b4295844e31e462d82298432317a113c2190442319210cc2950b4e16a411382290b4a08622d4c22b1869169e2ca8c428b4b169c2d28ae31806185c60245a795d6169c2d28ae3180a185460145a795ca30140288c028b4b300c0268c048b4736b40038dae8b43379c0028de88b3f2ba46fa82ef1bed16762ce8ae31d76115c75c459d9d72110475d459b8b362bbc7998a231e69166e79984c31e690ff61fe8f5f0a3a3d721fecaef07fa3d7c29b8f5c87fb0ff457942979efe084c7c0423d9f0e00247c4422f844231a411e8595045e311a110c2970b3608ac110459b8b2a3112115cc2f04562b840448c308b33376c57882c91bb1165e577846506f908ee6b2823b1acd165661e80a3187d164e64b8c990df21bdc0ff45919c5238f471f8e2f1c62388c5b18e18831b01fc03941898bf61aca037cae5031201bc0c6458f83fe08240fd458d8bfa1dfa153c00105d20a9a2c5cab5143a28222c3ca25142e2832153c2a7054116165078ba71411160e32387f089272b84214842109260d1a2bfc9a90afb286c50645798a5615822bbc6890bf617da0ddc91f0c8618ea0d4caef15d622dc4e481a9037623fa2bac6870d1207a21aec35d15d115965738ae30cb21b440a0881a8ac3238420844d39e22134c789412795ca1e640a8812703fd157e5768549175225222adcaef138a2e8c4e3413995c604e40a186d08a932504576415195ca13040a887988a8f0d7c1aa81fa8a7b2b944478725098114ee73f8e8108be260c576453995e629ac5d48a7284ab0dc412a45378ab614ce28e8aee8a631524579404195d60bec0fd8041066102861e780a107a914be16384b68a5b26ac4d681e88a57109c574451f95d6114c023832c8a3b2a1c2af8af28a372b8c3698133063f1b7c0ff40ab889a104a048cae9063e00f457784a3093602ac048450d864a00d40644091812207ea27ec5030a0e2bf227dc427085213e635c8ae089e70c940fd803501a1013e46e88df03d10136027804d15c9139626484cb03f5138e576894717462522099cae30da604cc36744e184b2098c5a5885889bf250c57644d793822bba26aca1b143e2bbc1588316899f0ca41e884cd92fe26140ff44c38a1a2ba2260c79515c912ce570876f0ee21ac2258caf1057e1324257c4c1166612ea027c04f0c322baa252c6fb0dfa2bfa24bc7bf0f762bfa1fecf5d1ebe0ff45458aec891b145c24644958ad60e4a249c64915d9124668d8d2e806300c4574448d858e0ce2243cb850db103960728ae287db252c57643b195320fb21a6c6e10f6e22820c9cae503262ccc1a6414982920ec2241c7110e0d12067a3820f1e91118609c838a88bf39fc1f28e8088bb223c449824a88b7104c5b3840e844b1d1c50640a38146089457144599ca6399a22acec7041a3b22221cf6908850386571828101c111461b9840e889f11cc2a1444b903a2b9a1fdc3fb1ee5110e1fd8f70880f101c5764441933e1154575443d8a9a2d042a1443784b62cfc12b442f8ea22af4507440d933e184c1fb440b8d0e18ea204c55d0a91101e1cb8b53073110163a38a2f080728345d88a0a88031e943d48afe87ff3c442668f1287fb3d742b68f5e87f73db41088f6e87ef0fdc57143a9924a0ea21fccab915990fde3678b8f0da10fb654e8afe87b705140ff43cb8fc21f740f443a187422b821e2c8c703d10f0e5b58410825b04b40f443b38e8e284a1d8c1470eed0ea649181e88327064c57243a795ce20745cf8816874b1e545cb879687431acc5c786b0873f1ddc5cb8774871f1db413b438b837a07fa1c4c361082d0cae1958aec870f12f45ac84be86632bac19a8b5706610cd619a8aea870b1f6c57943838422) (ReplayFast.packedGroup 6 0x1a442f4472f85fa0bfc0f2472d935e26c40f4472b918e18f2144c28915d11ca67468e8f08be1c9e739871d9caa397a1a1c34315d11c2e7758f068d5b3bac78042d99db63abc16c46ab9d0a3a62354ce5b1ce91a9e72d8e6e8d4338d472546978582387a342ce091c3d167e7048e2485230a442cf45a38b46167a341cd6b1afd1a066b58d848cff0d346aa46419a7e355230ecd3f1ab50b3e1678d2e8b8f33dc687421b843634222d0ccf71a11166e2cd86ad1d0d166e2cc86ab1ce116662cc86a91cb916662c786a71c99163e16b85c71c6d0b5e16085a11c410b062c7829105820b5c6e8458f8b32382a148c50d05221a846cb450d89021a5c6c0448188161a146b6440b869a1a0c6ab434d869a1a046a0434d859e19fc69842cf856e0b3c68e42b784360adc685421b8536086c67c402f803a006c2868ae0801f003c0068203008e0b84017400790da001c1a6435586be242c48983550b1d0bd64928641040a1f54330840a85ab2b0430e421984320b52115c219191208ac2cd8c9e8537086414d82f519150ff624083fc8d67120435946af8d5e1aca383cf0d1e451c167878f208e073c3479047019dc63be237fcee31ded1bbe75282dc8ddb39f474946d99cf63a4a36bce7d1d211b5673d8e908da7394c73446d19c563902367ce2d1c811b367158e428d9338b472146c785a63852124cd8b04911b0e6c682488d8335846bb46bb9ac635e235ccd371a951ade69c8d4c8017002c69342d599120a6a10cc2d50432318216acc5d18e908f67bb823c859b3dd411e42b59eee3dea147cf751ef5089e1138d108017089c0058d1284530a3c67d42278d6e0ad416a82cd0452089c66246b7851e33fa35ac28f19f908f67bc823c87f73dac1fd43fd9eb60ff2359cf5907f9176e7ab85da8d633d542ed44819e621202357cf2f0901169679685a48b3b3cac2d245959e4e165216eceb705b90b6e75a82da88ab3acc22a859d1d81115622a8ece8d5b39b4355ce590d533924353ce330b8f38742d0c5991c0d0b4e6eb82d285a3375416842cb9ba60b2a2cfcdcf0581166616b859f0b4237342cc8ddc8b4316846f5459f8b3e37e2124cd9d04910a766cd829c8527366414945a39b2a0a4216bc6a105ae168c6c985c71b45168e2d18db08d4335f434bcd690d0b354c341cd3d0d0334b433fcd19059f341c15bc21b19e90a6e64e822a8437166c10d82cf056e32fc64d829a8437086c674459b990e0bd662e8c70843b2fd410e429797e6087211ec2f5047a0a5c7c2423d847a3e3217ac2f50b360a5c7c1459b847a3e2a240c4811e8a166c79d448189023d3a2d2c5a51e86166c79c45a589023d322cac5951e82166c79b459589023d2a16ec2dd0b3a3b1216ec4551da50b6e16d859d1d850b6e22a8ed085b30b642ce8ebe85b3115476642d385a60b642cc8de485b316846f942d38b3e3802168c2d105a616646f142d38b4237c2168c59f1bfd0b2e16582d10b323782168c5a11bdd0b2e2cf8dfc85830b0416585991bbd0b2e2d08dec8583167c6fd424984920b042e38daa8583168c6dc429d85ba0a742e38da8853b168c6db429385b60a4c2e38da68527168c6da429185b20a442e38da48523168c6d9428f851e0b4c1148cc305950a3e10d8cec845708ac16882c1053a3302115c21b19d50876149859504560a4410e828f0b4917fe2ff803715c111e623c8af088af3aac2148ea88883110422b8ae28aef14bc02781e90c1e15da2e2ce7f1d0214ec2e2467d95da19244bd89468cf70ddc22485b08427084c55a8ac480e7081403d80728cf310842da46778b0a283c2938aea8927109c249458d8f4e163233aca1b0e3a1df22d9ca850b6506ee10281ba8907080c2bb43f9840e120a08cc207029e04bc08c400980120fe2339c44108a119c6102840a881b1034571436787aa2d641eb418d840a02741b381b1031919be1ec8b2507a519b657086b517120c9a335c259166e09722dbc4250426141c2db466991320024519899d159902ee10480ba8ccf1e6457246578f3e2b922a5c54b15e5150e2a18af28a9b153457944b7896e2bc2329c81915cd194640d8ae68c9f001c45046478f362b9231fc79d15c90e4e1c98aec8c7b0004457463b93862bba31cc8fd15d518de10985b68197032c57046358d662b82319c6b115c118c610486848c5f2524576462d928a2bb2150c001054118ae4a38aec8c53000c3184627841a269a312c90515d5188e4808aea8937126c5774621840e04621c8c39115d90e561ca8aec872f0e5c576439b87362bb2231c20d08c50e661cc8aec8c3f082c39f461b840a01ca063c0c715c103260648ae0819b03345704317862e2ba229ac203005d063e0c78ae4862b0c5457442df800a0b7a251c4a315dd126624c8aee893f127c577449d893a2bba250c4a115dd12e625c8af0897f12fc57844bd897a2bc20a6c20b0299083e10785348c33081c383432f865e2baa18ec31d15d10c6618c8ae88c2f271c577460593922bba300c21315890cde19b8aea865b0cb457545f994de2bca2fbca7315e517d60048acc8be729ac57945f194ea2bca2f7ca7115e517b65368af281bf037c57145458a8a2bca2f5c6d515c517a6102863a8bcf1b6457145e58d9e2b8a2f1c6d715c517063688ae288971b4c571429f8012170214ac235089500de01b8ae88453))) (q (ReplayFast.packedGroup 6 0x8562ea821d04290d362ea821d069a356a35cc00b0d711ade00586b68d5f0a5c35743fd852e0ff2359c2970d65169614b85a48b3b0a5c2ce47018fc61c0237fc7e30dfd0b6e22b82da85bb115c75382dc92df1f8c76f49638fc63b824b0c68d0d1e07a24afc68d0d1e090a277c4ef0986100a4aec861128d255e0a7815303c92556570842710d1254e57781fb09ca0ab424e494d82b605740f2494b942a286457f494195c60374303851a907b16342fe87a7128120e641e883903fd2526222840e928f22243ad885885930b245784945923a247c0f440a787e2029c0fd49438efe25065c98778880f2bb41b0834f080d0d5671783551c6124fe5708427127b00cc063493b9aca08e46b343f187d20fc457e4939957a19aa499c2e905da07921c8caed010e15ac1c8493195e61f6c54f85f28f2f1e5c3ed8ae68b6b108c2da492d84d219aa493cabd0ed1248664c86e5192d08ae5768e5708be08aa100c1230e36080248dc72d03d222d44e549118e5a22cc0f4490d9e3e3bf478249059e22235c7894903843a175415b8491059e1784682490185f60af419b40cd95c2032458d80cc91ff386c5758e3d1c7e23f62e88e2311f3380c706438988460e22479ce391c761744701868491b70fec358844311b523c6134866a91df137457848e985d6239621383c38786104a459caef1506032e45a84d68017175467980cb00151f8e76a847f1dad175665d812319790a5e2ea8aeb15e23cfc3f188b2843b08742ff8296900f201c574445788ae2ba2470c43515c1236e7be823c819708a4113405b80ba016c06548d98a2e140225bcaf1058e145c25b422184422bc246bc9db13b207fa294c5290a32282a46ac5290a322842337c2bf07be19ba469cc9901e6325a08ac115024a1702468caf3153e206a467ca9f0b120f623dbcae70cb21eda466c6e10dc62bfa465cae30dba19642f3428995da0a2432684de91932e241f648c195c607fc304851a917f2bac5728a2f0c26085c3c048bd95c61b7432c85ea807700c401d85349177146428046718cbe19c245cc44515d628bc2ec48b3945e2b92458c155115f0a0421b486b89862bba193c4c30a5e100a161cae10dc221ac19342a985520b0a456caeb145e184c31c42c385860a8221ac8ad086a2ba2456c98b15d922ae57186090dd32b8c33283f6874b0e945724075812601d2373c6e90dce2bfa454c445081d229e305860915ca0a0457148a595ca1e8c391865684ef2b943d1872304ed04ee134813a91471e8c0ff48518f4a199a311cf1d1e3e0ffc77d8f04837f22c431e413b90a21efc57584150822188c451866b04b22b9427f8747145e100c0df4131827604c42e041bf95d62b94517844115ce11242ec8ae30c261e042b286590b8206fc37385d691472144208889715d122867828f18834734540d18d16913f2bc409484cb070d22766b288311acd226e2f08d050b41159e28585670c6d08ae72f82199ce63a2210ac219042a08aa44bc2ed05d220a244ace3911273834711488d9a2a1ee468b488b8e2a21ee437827e90eb28144ff85ec90e33c444ed8f1290d3032c01580c690a739fc1fa8e8090a3109c574484b95e2088c5ab84be908f3bbc7824843851e0b32420c5890af6206a41fcd3b1a8520ee2ac854e906f14bc38444cd9aca20cc6b341459cfe1334740413d828a04f4315413f87da04fc26f48358a522b92417c275050a1312416c2f905e60792414c1af0362079240ecaf11dfa0ffc3818f091e3a1f7a262c4c709891c263848618903717bc5d885f89023207c408462395e6188c2a1857b15e1188e0d98af28bb32bac22084490c46184c571410d95ca1e8c51785d88117022c32680c681d30c9407441079932325c083810d03f5206630c81e89027204c57148178506148c14f4815918a2592409c28101bd20464128afe901b39dc746407580ea186a093ce8d1d41045e06e80d3022e049a403cdc90566372a402c28102aa095a401c9eb13c6199a08dc11b022217023ffc42708220bb417484ba8fe7108c208411d8eee04743be47ef942e287457f47eb8a5e2822190c32115d51f9e77987e59e123c723f1cf3d0a523cfa3efc6af0b3a0fec358828f08860b32262c4c515f91f3641181fe8f6b1ed457847c385062bf23dfc41516be10423dec7410e8a07a23ddcd431ab10c863dd8ba515d6182c51783208f772bac3058a2f0c451ede41186508f6b131428984be8f57108c20a47a195c61b7432d85ea8f3f15742a2479d8cc217a23cdcae10c9a21bc31a456f90c61e4a299c56f0a651e66488890f15fd0ace14482b315d91e5e2bd85890be517d651585f48f2b217c3c9c74310b11e3657682af07be0e6a3c5c15b02ba09523c4c8b3118618f23c2c44908351e0e5728a290f52199a3c0c6390c460684093474b8e9e1d2c0f4477188d611a40f2447f936e2bcc23f8af08ed726a4199857b15e11da63ad8319945e281a0a0c31916a20c7209bc137028217aa3b3cae10c921b741a341ad8c2e06b426b475990be1d563a888588a3b14742ab85ee88f311e4232847315de1d2654285ec811b0234570473f8af62bc2152c2a505411cf616282a08e7711f423d81e48e73021c1c947378892106a2b6c5570a9d12be2578af08a3b14742b68aee8b7b1d442de473595e62a0c4d485ec8e6700cc0ac85348e63) (q (ReplayFast.packedGroup 6 0x2a9e05c80bf0e821c443928818936326c41fc429995d60cdc58b82988fab1f4c3ea81e8954b0a1c12e461f8e2a20843d1861e86432bac292804b0659045e08b832095432b841348ae101d6278a54ac3770be5130e2618a1b15dd13e657084f917021d9a43bcd9104de363a113c877044e2a446864227844e348a548cd151a2e341459d8d02951f391c1bb8e448a4f149c57848198e5a20623f9c36b0fe52a362998a83072d1bc637586f103fd2a2e215841f15f916fe42f85be8d231a4434981e8950f190c2f44a8185de104253cca111732281a123cae30892091a53acaf1044214941638b730971292e1b08445149529ce315842988522ba2525c2e3149529c6572821709811d5655e88850d161d52537c68b10b129b64ef8a6b9d123a2c2e58e6b0d4d0fb61868338834f28bc1d941818f461c5c3be405183022bb41f68a83034e25dc26f404d80a20134571487f932207f2370cae310fe1b842f34a65916e18b2522c0bd1489298e027874494a7109457e4a5184d20962525c421083129264a2895c89f32b8432486dd09f1291e57189970dd129162978482946b359411a8d66945b2bb41cc8b2107352866541896e93732bcc2ac89b88fd7286c3f546bb8d7635746a749c384d206cc131496f95e617b45cf85f092c71a4434982428233047c08c47019906316c10a46ff86e22522317c4e30c5d17265718255089202842e4445788ae1c0216ec2dd0e010b2e16e86fe85270a4c1654877844e3492380c9630e0111564b18ef485a711547428e9e85a30b4440382d31c2d20d61688e128f670b44708445588aa25ba16dcea305b51dfe2ff877e8f63117c57681450f661ec42e245278a4e2bac51a883484df09bc43b8ae092372a0c48d498b8a5a28624aec0c113851f7e06189b3009e1f7c31e494184d220a412e491192222bba3b5c68b12b90c9e282832685e711fc3b542a985e60da4154473995da15ac39c4009945a00223e7c0d712811cce22282e3082d176622285d88e63141426187510b0919163e786450e610bc6178873286972b84211834a8acf18344c544d99216151c48987e289a73c4478984d309b110c62188566854f11a41b882c5054d05060a08ae88a6f14dc5288530909f06d40ab884f04ad171e35a85c687af111416383d69487007c00c834e9483110420a4a3f95de2a0c0d64a3d951217ba51dca9f0bdd02c60588afc88eb11d423b81e494731f442f64a3795062bca519c8830fb615ba518cea105b528a630984c0944f054c510c0490a69287e135826515f928660f482170e4a1f1c4f54a15848617ca4ffcaf3122e2a243e588d093f717fc18b49f38bf616fa4f5c7130c311c7e5728aeb0e3e22b240dc81b15e51c7e46388be8e131e9c323460195221802238c71f0e1111be237847103c906960d2819f15f9039657180e3162a03924f2c4570dfd18567028e0c86b30d641ae8afc80a3014430a8ae493c72b8404080ce93c33a244efc96f1d3a11524e8c9d11e25277668a81a51a2d03e607c86e515c50386571804b01c1276e5708347170213e2451c7a7114527563a88863139221624e7c88510b127263ec87d703d1271e0b581fe938b008400f8c99192e041c07c8ae112422b8a486c90d0b39049e73b812705b50d76717835d1c61270e29688b50c790d667188e2f06b22ba24e0ce2f16c638c2355c6ab05b126fe446835493732bcc2a28b6d0a951bde2108aec81e703cc37b8ae0936f19445ca865285df0bbc57440a9815207ea47fcae71a9e17346ac8d6e903b2b84637881c8fcf16744b187e68b23164447f49af80d20d9a44cca9f15cd002644c8008934f15742a749a595de1c5c26b49a395ca1e8c391863e8b53289c51685a89343198c2f4499f80660c5a4cccd751a9e35623a2c6110e8a263e2fd821e931b227426681fe89b3136457e498b8e8a120a41ccd651072359a4c1c09d0c3526064b18ef292f72d3c1cb49778c9207fa25fcaf10a3212fa4bac4db15e118ee32188b503d10ace1598ae8855f0abc0fd408d8c762bba044c0890119235e46b800303f518ee31d8b930c0925ce00183ef03f518be577862f0566047c24d48c9823e07e2255c11f0c4212ac25043ed95da22d454183ec83232ba457782b10121063e572818f162a0642440c03503f5092e3a1877c832b092c02e80de825b043c0ca812c90a3386471d8e050d091e56211836f0f7d112e57180eb012e038a18fcae511022142111c6dd063d07f6571844b1716178a041c1f9010607f2078c135044503be07780f115f916fe38d8a1b0eed07de444879480a301442df8aea80cf019c03181f6903b085414d88d319050e465768087072215ac5b283928fc7082c0ff428995da2a2414447df85662ba2316caed119218b214bc29710391bbe14b87de88af115c37742d98fc6115c16c4595852e165222ac45708a91ad62ea86b48b47201c2d142c18baa201c10e82c11c490b2e40382ca8903175410e84811b090b4640382d08d8f201c36342298baa08a2113c5d5044d166610e88070baa166473742d78baa201c10e82d68523087440385d505211a5e10e85d5100e1a5a33fc5d5043a19fa205c5d5043a102a2c7c21d0baa201c2c78e4a843708742ea821a8a1b175410e850c92e308742ea84811afd0b3e2ea821d059d0ade2ea821d056d0a6e2ea821d0535) (ReplayFast.packedGroup 6 0x26744e689d315fd1e6671787991c612e0e27884eb09ea13dc46c8af096ff13c427584f509ee2bac46c8af096fb17f436f866c807318d401c89fa8f0b0dcc213878496f72b9427584f109ea13dc45d8af096f313ac27884f509ee22ec5784b7596e207a23aac7db0ea92dc6101857696df23a45744b6d89d613c427a84f711762bc25b4cabd14651866392861896cf1d1c50d81808947128c5774b6586122ba2531c0b714c51af657981b315e613c41b985430af62bc212fc27304ca097a249c64909c6050c57486bd092627ea5b1c7d90cc5224643e88910fdd0d1e1a3826904b12d863d385fd0ef12d7e2208aeb15c62b9410b8613111e103429e8659009e22fa5acc4f5157a1e8439a4b57887e107420948959c362bac5748e050ba22252543c43508211d5e3ab872513d5198e3318a8696ab110422488bc96a710d4209472b916a1caa46dc5a511b52d3e2d186d5169b0c6c4f28702969704d40918620826704cc57545d587fa176c2ea48f390a607ec1f7ce7f07de3a02460ce1b15d6383c71188f2917b22f4460431b9c32383c2c88e2316522144731831a92e739fc740885312e605125a4c6430ce12d1e3d18968968b22d426f4b43916a18b22f3c0ff01ea088c2f38b8511792d066b282351acd1f3e11187cf0c0e2cf65c685e6863739dc5978e8d1cbe0c6a099c04f02652bde574897f15ed2cee1b983328f3f2bcc1b5879e967308240ff4b3793fa280c2f64b35886a0b62599c36106112c7e12a840e868f19b42ff834682672bac5728613132e04cc38f4347963e0d1a4a4c37712912c164c98afe951f06ac09e81fe93331cf45784039884206aa018c03100711a5e34b86a08227044c3194909921607fa10ec6ab043a21de22f8e54900f325c4e2802b03f51ac64118821102224240ff45d587f6110c421431b9ce628c4744898113be3c247778f1d1e0a1acc78c83fb0b4a210c058c6b1088502b618b831b015a02c22cdc5331506126a16cc449082508765478c5b160a21dc16c8807043a17542cd8e98852f266414b4903960a316c4814b3193320a5a377c9990ddd1a8654786a085832c1462d88770581120662d8b0509011b4e54786d288b32a3c22c4599951e316c58288770b310a465828c5b05211a5e62d8b050d2d19fe62d8b050cfd102e62d8b050815086e62d821a8a1b316c582850c92e3316c5828970859f316c58282ce856f316c15b421598b60852248cb0509210d365828c5b06991ae658286b880172c140058d371a990fee4cc83fa888726642214b2f951e393a596cb051a692cae5828d3296532a3c7284b2792fe2bf421d84188127024c03b861a964b14cc2ac85ec807b2ba428a84e512fe00f2243c4870bd52c8e57589970c1e18e201cc0390a692c86226840e8f9b20843e64b1f886a0c5a58ec99711591e8622484508b1f2b8c34589970f42230216bcb05151e316c16b86a1160e163a46dc9990d66236a58dc47f162f22ec5784b159ae234ec3204b1394361d445044b119506021c5764b0f8c2604cc3c04b0d95ca184c517866696171a04149451187ce1442584caf3150a28e2054c11f138d014e44287c50eb100a6014805303250156034805501512c1e70c89c11c3526665788f650b123d9a35bcb051a6a1ada425cd5f1331209e09a8589109508e64138ae6846b08e411a81fa937306cc4dc4b059a5206d46954b03884e1042580ce2f068638c2569caf315a6150a251c4a3165e127a57dc44915c52be64c08f0895ef17fc18b499f8866267a57ac6830b452b7e35386aa95bb0ac424c439188660e42379cc99192e1bd43798afe95b711342094ad9889a105a56bc381081d1bde1bb89170dee105a40ecc5b15c6320c49082b68537316c14d881c90771ecc713446d88da0dcc41d4ad396ea14c214dc29b042a24846424a5395e609640da8ae7153e17e231dcaed0c5a18ec27148498c8607a2422c5ff12851d861438849086d118e137884504b1107e3b0861886af107c20940fb81f60d5c231402b8056015418d439195da0ac41c8497f883a294a3f1c3ef12fe1f8a157c2af069e2b4c0fd4ad58b020a7a1b3c3e3012e0d9a569c4e505bd151e71785471c612b461498d6f1b05136671784d91c610f461e78b6507a12b2e56585f2959f08ac4ef439b869e19bc1ea809703f501961c9806507352b36576864d15990a4e43b82928b4721dc2d1429d90ee0a72361c8770d85092643b824885af21dc16b469790ee1a5a2c7c8770b1d2b365768a8909bd2b2e5ce85f08fc71f8c0fd42b98eb6222433342a185720a82564cab5157223322b0cae906d610842b04ac7808a14d21ecc1ad02ea07fa030c3d900c20f3a562c57b0b1217da39ec25503ca1cbc39e45919c521642561cae30096204a560c68b10c22162538c0c3017e2b943098a7093d726b44f54abf83720dec04e807295672bbc09084cb09412ac62e58e6a907f35cc4cc85cd107d2abe4d685bc955b15ec5784aab90a6051400184e4955315642bd83730366153a4e3c56b03f1244e4ba88ef03f51c26572860b0e111f0668a87c11a2d235e71789131c61219647788d68efb04744e3877c8d331a6c34c894290b7216c4328afe94cb182c3d3866692d325a45764977800a07fa0fbc7d103ed235e4ba88d68bcb19842f2496992ee0caa3d1caed12d229923bdc7a30ef5)))) (q (q (ReplayFast.packedGroup 6 0xe427884eb09ea149c57186870d12184c586853d0f4e15d4027803d016a2bbc25184c50876104c20e8ae8816b25145248ae916660142057cae515d62b8c3098b8f132e02bc343871e815f196c2e040ad957a07da01cc4f500722a1c27a803916d62d4a01eca8716d62d4a01cc6bd09e213ac27a84f70a4e00e41bb891f123a2b9c13d8949081e2d7c45d8af0807300f401c88630d7a13c427584f509ee02b458d89a913fa2bc45728aef0946145c2878515098e2bac3a282430c862b9c3388ae3086e09d4574897f05b102b6578803910c635ec6798229044e1adc596886f1a76351c35d8249015a340c6868ae50bc2347c5958d431096361c14e82d1015e353c6ac80f7190a08542d084910c8235c46c18293106a1af401e80bb1c32389c3648aeb15c613dc21b80f90e8a02d42248ae7035e06c40d98747170209bc27884eb09ea149c287873d1dfa0b6422d8e5508b2068410481bf0a662a0c0188596837f1924539814309f62ba20d0c44908b6395474a8437050e268c13a8e1915d62b946bd8ae916ae25fc21284d304761a0c2d18e0f0b22388c59488511cc62cbc72f8e790dda052c06e8145037e2a0c0d08aee837f395470785911652398c70c8e2310a22cbc72f8e7915d63d445298e6b0e5228c416e87030356190c18d8ee70f122a9c0f441a1905e128a0a5c28715ca228c0ff88a70ccd03de01e80ad01762bac5738ae50e8e149c4478b490c262c3445c853d090607a457488e909f206fc45140bb89e213ac27a84f711b22bc2057c03910c609bc27b8258815b13c427584f509ee22ec578403d8072218c13784f7036a096201ccb7b0e8e1af427884eb09ea13dc057814b089202b40da8ae704f62da44588437050e02d413a827701f21d1401c89a913ce090c5788aef09462d8432181bb0cc6195428784c70952129c0518ae903fe0f444bf81ab13f602ec2cd403995e21af4057814b015a2dec0da84f715ce2da421b80f90e8e22c4143827704ea02d427a827b167e06cc22484f109d6143c01e89ed05b2116c5b080f7007223a457440f795de128c263897f15d102ee0918776807b143c0da84f109d613d439a85ed15d22bbc25185330b36131c2db81d103962bf401e809701ee0fa405d40f989ea09ec0d981b509e213ac501873505b22ba45788aef094610945ab882e815b1af40a580af16f61d1c27884eb09ea13dc0d081d90e8a02b44d489f904862bc457784a309c2190c2878515098e09941348af70c6902b6578814b16f61d1c27b84eb09e21af405781a109ea09ec0ec8ae716d2201421b828704ee09641358a51089202b44f6845b16c200e457784a3105e2d5c57440ad89ee1af45b48437016a09ac13284f504f61d1c27884eb0a4e0ecc07c8a1b143a2a6454e8aef09462c9441784c7093608341a380ac80731d14541849315d207fc3c48039154e21221a3c12308021dfa0ecc6bd09ea09ec3a384f109d613dc50184e105b21e84574826b083a1cd457784a315ce2da421b882f15e1068635e814b16f606843a281d913660f2c57341d98d7a13d4057814b04f62dec0d0844909d613dc0ec864915ce2e7c3ed8af104b229441a380f90286293c22d862a83b313dc05786bd02961d8427a827b16f606843a2874715ce2e7c3ed8af10796201412c8a5104ee03e44f68b6108d903e613582650a2a143c35e84f504f613c427585270766286c57784a31552131c2f88af7007a166c336809701f20fc40ec81eb0175068646e88df07962b9a0a5c4f109d613d427b8aeb11b22bc2057c6bd015e247c1bb8b7f16f62b8c3a3814b03421af4057891f16f62b8c5bf86130e8e013c57885270a3214f457341a18e8a25141218471034219a45b78766917313c427584f509ee149c0278b170a7919a60ff8b7d11d22ba20d0caf109ea145c207844111720684456414b8d7a02bc48e8b7b16fe19a457184f70d7a2dfc057891f0a4e2dec3a38613009e052c5b68761098119a63a283cb15cd02be5bd8ae316fe184c35e87470a4e02bc0da8b7915ce223c29e88cb161a298c4518b49009e07a412181be815f19a457184f70d7a2dfc0578abd14a213e455a8ab914062dec309874709e2149c57885170a320c7c4618ae316f61d1c5bf8ae909ee1af40578abd14a213e44f68b6114061d145d884eb09ea2a0c5b381ff116e1e2401c864303d21c444e58b331709230e5778aa915ce223c58687830f02264c20083b10e7f29ec40d4669815e1af457184f716fe2af452884f916f61d1c4f68b6114061d145d8852715e21464573888f0796268c236c1ff037f230c0df40af8cd21af45bf8b7b15c611b43a280af0486190c3388ae6815f11b43348b7b15c62dfc30986bd0e8e13c427584f70a4e0ecc50d8aef094602bc57885190a2a2aa42638ae7063e17cc27085d7041a287a236cae309ee1af45bf8b7b0cd2251c5288b7d09f22e0c309874709e2149c4fe89ef15e2146418f846d15de2aa45738b370be6223c54e8a9914fe1e0c57f88cd132607f2236c61315062d9c236821313a607fa236c7350e7e11b2334cb6f15c613e45c186bd16fe2dec57886690d7a2dfc46e88df07962b9a334c7450cd226cc1e58ae68cd31d1c29386130a320c7c27883b31436285c50e8aef15522b9c5cf888f12de19a43c08a7b16092e160de862c93a722dc0d4808d1326) (q (ReplayFast.packedGroup 6 0x11ac0d7811885a31b0c168424984920b42363c6c30d8d0fee12486c6856b0fec15a428f87f60a3a369cb290da523065948e6491732ca47314227844e2cb214ecd89053916266908b2a89f716245784187884613ea028c18700a1229e1b9867c8fc71f8c57942d985b22b8a18dc31b15e522565be8ae08e57245439548778172298a439c99f15d1214658e8aea9093119c55442b985722b923efc0b714891d5e05e895c8c0303043ef446390e618021c3c7c70ead0aa60da8462851b11a415441f7870e2bc2083c04d051903be0fb822a811f2b8c07780e2800b326464b8005020d01de04780768b4725c42d1484585c6109c56d423984723c42300c9890c01210e44187c510b1201e6b78b0a8f9f2b8c06e87ce900b0dac13c4481930e2bfa149c481052511be23785448cb7196c318451b95c6088c59e851a8fcb124430e40ab85c602aa3f1cab514fe17c22eac59d0b2a175210cc21905b51f2671d8b2e8eff0b8c4544627930e241c313476786e612a23b0caf304861a823a2c98116611cf623f84670d411c0670686548de32bcc2f3896e8ddf0d84376c421082d1af65258e548d6f197c5af4061858e018224dceef0b3a3c141fe8f1907f6126a31acae5111e18d2351cae3111e103207ecc9901fa325a350caf3157a02ea313c9790c4d1a562e68d50800b001437846878892105a341c44908291a0622a8f088397111417181ca8cfb1a2c57d85b08ceb38bc4878e308cd338145748aeb1c36174408546639c5e38c446b890883fb18240fe4661965e270442846559c4615c2322c04504a918d63928a70879f11241e7462b95e6119c31543f39cfe3a041f583f315f918ae4dc8af28c432bcc2bd8b3a8bcf26cc1e58b49048517962068aea8bb7361c14e45b7889209542d8459b912e0f0a238cf1112263c4a1fac3f508e1165e68f8b2a8b232bcc4d48a188ae338e4597453d85c62392286c5a1092113ee04385de89ef06dc0dc81e489eb397c73944f186760b7a1e7c09d079d08e611c8f1289d711242d844e989223512273c889145113862488640898f39fc740885308e112a622485b0894f19642f3449b90861654221c5db0885124e7078e2288e326143f1446d86c2105a1f8ce7307d338e45978e5e87a3230459743b3968200144c643a79a8a353c47f8d5916290e7e73989e086f3360c1494357892235146ac407780ee186a1a3cc6d15c22b8c64189210cfd0c6e2b885510a61018603082fa862f225459742f18a1a168a16cc09d01bd0a4638189810fca1bba11cc4e709d207ea109cae5110609da106ca6515c90826305866683ef39847398a6b10ee3a220ecc09701c9074e02282f083a31a440f4860f043d072e1b98427083507160198534837f07a40d0c6610c89052e2e88e0282672b8c5728aeb0266184c4cb85e4825710ac57e410b8d0a1a82082c7c70f9207a207ccae9084e0c5a07bc43b06ad02ee5798a89147102d6209845b14e502666b282391acd00e601c8af3036600e457984f106e6150c2bd8af0807300e46798229044e2cb435b84f109d613d427b852715e2145c28c850f0a2a2bac70c8ae51a0617843a38d0d1a3e2cac6a486bb0132257c55e868b1d2a2b8c6428ae91c0a09ec10a8b570b4212446a2884b0d861b1c57387db16b2220c4d18aef1dce128c55583ff099613245928efd098e0d54403849b143e1b440958d4f105e356413181b303a6072c7a889311a76359473586411ade2dbc59986811b1231b472a8293053a143422c8835169d026627a809909d613c407b81b315ce06d457880391dfa13dc21b82751a9e06bc0d88d7b0a2a143c16c80f90e7a02ec10184f50892116c16c8b3504f614645728747050e145c57582771ea2145427b8527143626a45418735021618ec46885f915722ad40e28e6b016a395474a827519e608a411386b7165a340c6868ae50bc2347c5958d490d7609246ae883f1b0e0a74168828715d609dc70c869b10de1a8c34a84df035634ec6368c9915d2381445a814b1a862d5c21287b30aea034c266867d1ab2134c7138c85028a35bc20086c90522360c11f8459052626f436a8ee5169902d641e81050c8606ac0a5867d0802199c42280b481772bbc25184c712fe2ba205ac04d0a6902666798229044e1adc5968af10a32340c6868ae50bc2347c5958d490d7635ec12480f715ce353c6ae883f1b0e0a74168874709ee00e421b82870a2e2bac13b81b31ea22cfc70c84f515c6320c38089210d0e184c58685a11d2a3bf452388b90f4e124473581451a8a00f46ac80990a322b943a3851715d6149c34486130a7a02d42ba409995de3b9c1ff812b16de31b405d867f013235c46b28d830d060a4c2d188351c1e389c2c886c916521b4c36a89e50e060c6c72a836116c904ae57785690b6e2ba207bc4f7086e0a1c57884f109d60964137826504d609a457380bb0342286c27a8b351506084c28c8ae50e8e20f44d4803904f60a1c28b8aeb04ee13c427b85270f4211244b7840f08b6280c55c837501ee04ac3ee80b5079504ae2fc8a99021618ec0828643025606ac0a5867d027a050c20083a70c66199c33a81350bfe013431085351331068657784a3105e13d45ab8ae88217030c5534105816a07a207bc51915ca080c08581050e7a0de45a5839e81772bc428c8ae50e8e145c57582770a2a) (ReplayFast.packedGroup 6 0x106443d864d10de247c54281a308420e842fd85fd0e5a2b9c3e688b70a9206f450d89ca885311142f2441991d22b84175891d06ee247c3ea87d304061a242fd879b08521064222857715d52ce61bb84a915d12cde5b0852b15c11e5648b879515d900460198010966b223459c819a96632b8c3098997111e19942e048f1836623c24e7c7db139d18de1368636844b130c1124b1b93522c6a597cae5145e0832596c4490ddd2cae577871b14362c54297861696532bb4211840696470a1c441825a85fb0bf41b8840e963b0d942f64a4995e6247452442ff85fe00c2123cae3013a091a58dca85123128ae5128a2b10212c661218af287e30bac1f84b1785d62c0a58acaef0e36286c0d64901920207ea485c74506a915060da85408d5b15c4356890b1c5d2bee134882904c12aa64ef845f1d1115062a085f28e572374395454595e61514298462195e611cc3104a21807607924dbcaf3128a02ea129cafb04a5143614d850c92132bbc5598b51136d13ae12a84ea8f8f13345734721844e33cc114428b95c200dc14546958f8e2422149c69505250e9e05f8720859f0b3c1d3401180222882527c2cf15511c6608087188ed71f443b549b7949e2bba0cec19d15c5110e2218af288131024579483990722bca4b8c88512e1243e07f890e92332bcc2fb8bab0bd920ce4db8ae686f70dec0e480748d970a1c3654235906608d2472c91911c9068648c81a092f702144bd4add803a00640cd47458046007c0cd45b38e8e15f2155caed05560f7c516409f8a662a242d98aed16e62b72036caef1dce1d12013c09f004e01b2584c9a916110606431818094cb2994579406180c22baa585c717047d018603082c7066d0cd617d8aeb066a2c6419b4b0584de218c12e476b957a1daa46dcf191ea2236a10fc8df043d1ce657682b10e712bee17b8aea95ef2b8c226804b032920de17b8b2080fb2bb4211807d07251c86390883695b3237c5914ac395da15741b583929583139425749a588462b62190c9a515e501a65758525009601a4190493f927e0792555c9a91625288e4318743107906063a18180934b13445d789308c0b2a142fc425395d61114129438b934a0e2c302486b944621aa286cd0315ca33cc2f0850c913b256444e8af486fb2bbc0fd82ad06f90326570803501da0322554c3a706f10f5674589de865f027430d409180ca0242034cb5b065d0176034805d07a90b860f282e11443255c510497b95da25ec1ca4aa79a862b9c6af883e9547007c00c8097069e0f5253dc04d0c26094a539c2b10739016602c840e94e32bac1638445064202744164a6f85c62ba21d3c29b0d6a34342cb83a694db286c5044a6b95c6113456141d783ae2332470c3610d051a56205869483b32b8c07581d88b4735442d1442d808a07920d1c42d11c1066e68a8d170bc22b940d1819a8d97028c36580de94cb1f6c2f94a63836224b2248c36b15290a4e14d86b51a1a165c2d08491074e34ec1498d4e8083006400d801d0081294e51a8004949f0484265849c94932bcc541872d0bd90b3638a82cc89770a0425d4a45910a1f6c4504a3d884e1cca19dc4590da90af615e833b06711f0e13987c29477192c1664a3996ce2d1a30bc77d0c2d250e09782549143218c53744d78eaa2b82268caf30fb628ea1f8c1550a01066e0cd81fa86472bbc11bca1b1352135a119caf30fa228f20dfc9df07e23a22021c1fb05f6010c19c418f95e23bf41ff88a0812b0c8c0df407180e202540c7420f846e08cc0fd419989a20664107466d99e610f2092c5fd0cda04944a149d193a23c4250cc1b900e5235e1dc83b50659226e09081fa887b171c2cb889b0b110676442843c832f065c0ce81fa8d9b386457586d10d9a38bc71888d71c4e242c3d9898d13d735bc14e4235906225dc11a490995261c4c48489ea9423208c2c149fd88fe281a4ccc7b3133108b6116814c8e33035c38c82cc93f72b8c14082d890ab215442b8a06920f0a6c48349f98cca19424f7ce3d0da5279e6368ae115c6320c1a389210b332bd42e68912843b166410e4959922619fc2e68af4909f0a0442749078b8e165a31cc95912b618e2358c9070d61274e213873290871d6c55e892710c2257c421465595d6386c2e88654938311242da407780ee07923aeca1108061d7412148e79cbe0d642b848bd91ce22f215ac98d00062d0211ec2b5047926f601b81d08d2b2c2c34a82928f9f035c3e742db81de0b6a44ec89d0b2526e641a8e2691ff3a2c16d47af9932129464b440983661022166c7c50f9a1fc2147c28f059910261b284088f5b23fc1bc479f8f5a1ebc57f44438f3e2ddc22149ad926620122a2cb770a891cae4d5872a822f045c572499f842a16824ccce2712ff38f445c49798842104241cc3731071110e1b5840887fb3bc47828f1f0b3a0ff4147844305991c063808e5e897712ec131470d85de0f0a20fc9ad0fae1c34390841e92e31f1456048398af6150a356c5710f92235c342883915e916565718613111e291a221c4430b2a3c6478d83ff1dca1ab24b4c6a914d9257673c8e8c922b00fc27249139a76353c2d145f5954617d2487c0f501a625a2484c7f70fe123963468b6290cb3c444328f1288a3111422844a7894e2b8a461c0bd018629223aac8630ea91b0e0d98a5088d7030c3ee8aa68233))) (q (q (ReplayFast.packedGroup 6 0x33cc114822700161fac575814719e608a411381cb097e2bcc21e821505363214637875515cd12fe25f8d490d8e170a3f5cd3b1a8e1aec3638aa7087a085464188448b872b9c6a785cd0f79051e6798229044e051a2ccc75518dd12fe0058d490d75102e1d4893087f335246ae883e828f35ec1fd81139a9e2b9c00586c10d76173469d8d4681670ddc05985b115d102ce205874d0b32102c0898aeb14ce29a4530891f123a0ddc2e181470392111c21d8af10af611cc424854f15de154438883f915d204d417580b315ca0e44573414794d2299c20584bf06ee247448f8a6114d2299c0898aeb081616642e18147155a04d4103872f088e10ec0d98af108e6153c2a880b315ca0e4457344bf87f22bbc4248af081672bc40aa866b097e22ec0598a1e8b87161450d8aef10922bc22ccc40b02262bac53083770b86166457445c3923e24743a58a6115c22ba43b38ae3148a2b9a2ccc42711d2104455782e905da2bbc57884f70ab2276a205c11315d6247c027891d128a080c5338a6115d21d9c571857715c223a43f58af110922bba093c40b0b31044e1bb84450b622ba2036cee70dae2794093806c8223044408941db90f2076a2d1caef15d20ddc48b85c3012116662cc85a290e72ba415888728a7f14fc2084a2985de2cb4574442d885a1b2a4fcc4490b69238621188e08c9f21b43274777806e1dda4edc3730381271e1898311094519867888f1313b225d439646558caa19842b84165810e271a06fc16702ca037a03bc25500ed0176571809700ba03923e4caf306e614c213cc013001a0c3c13c468583d21c3c1c8454f88e6153a290c5710f922c1c342429f8a420a7a4e6caf50e732b743e083b288672bb4219873890b7149412741e38b0a2824177824e83c31f845a441df95ca0a0421b41db83c607840ef81db0f4a216c327449595da01fc24a493d95c2021c21982691279272e0d986ac896f2bc423a84b691332a7c1e585f28e13226429c420d841a2e5438440f39932325c4e280f309b1269e293804d11f6093a071cae30892038a4d2c72506c526461778416906320c4573497d9cfe25f474046ad86ca1ab211fca1b047d25ee70d8aeb0d921b440a587b2849f2bac222824e925726cc12189b516e124564148072919b2a7c4fc4825884e0b8c56d473f95321cfa40cc59115d91b8e5728d030bc220221eccaa70bb505ae1ec855a82c305ac0b086468bc71b8c4c985e2827b06ac09e88a289cf139c572444b95c6132426583250892039c22589148a2b143c28a8afc90230d841a7897b03f5143628686408d9f1514578454b8ab2119c2a546c98d921b3c5838e268b430a6c2d046db8cca265c36d471990c219345498718901334342cb479391061e4a3fdc82d13490cd6575802100460cd23eac6671012191a2b6caf3157a2992172c2e50ad91f4e3d386288f7b35746b9479d81fa0eca30fc7230c3d1dfe517858a8e5b1f0459a46dd957a2aaa19ac44506690cb602682ef058e111429288f5065917de3ed85f68d5b15ec4d341bd837a2bca34ac36106e60ddc5768af3157a1642324c60d06522d0c0f443db957a2bca16ac64907b5041e16a81068bd72b8c37189910bd5123e58d8af28913122424781f8866b2bac17183348cb71d44450462794fa2a5c40d458b94522b922b6c50511b10c762618505141d00b6016831c8abf26d412183a90f39113e29985571231106615885b88073141401c850087b71b744b6865a854711145aa8aea85430a8c15043918f7a186204cc09915e90d2671185710d5a38c20ebc39115d906765718997033907062bd8348837b15ec227413995c6184c09c412d86d615b2084cae906ee10643e98109123a247c29789a9143628340968b030efe0bb41748aeb145e2b94414892c82bf04bc0fb412d8832247448f89a902121fac55c8a5f0a5e286c2c583770e362b84437887b15d212a4571812d05c62d745758587082a110408e8ae7104a1f344088ac90c4d04b648e8419123e26a408487eb06ee2b8457484a915c61c6c3268a5f150a21bc43d852f143606f42088575171e068c21083630c66057c2fe812d116e1f3457341bd923a106448f89a902121fac5708a5f0e3621ec55c852f143628342c58a85037a24ac4c389cb0382204457341bd923a106448f89a902121fac1bb8ae115d212a45718a5f0e3621ec3268ab90a5e286c506858b150a1e6c4ed85fb1032057c11188b7139607040eb412d9396157c0de83da8213247448f84190a5e286c4d4837705de04b452f87d50b0a043c0848aeb15d21114396412d85de0ddc59d8ae715ae0ddc570864d10de2ba42548ae30e3621ec55c8ab5143626a4542882310422094466871b15c221ec410882306ee19344378ae909522b8c177891d123e14bc50d89a9150a1044207812d171e068c589842108821a5431987fb023607fc45b89cb037a1522466c89503fe22dc4e589cd1022233459c4b3b96062ba259cc98713b52b5e177891d123e10642978a1b13520ddc38d858515d6111420b8b1315ce2ce4570887b0ffa14e456b4b3986ee111420b842715d12c4e0d1891d123e14bc4d4871b07f22064096810915d2109c3cd47d388322af44d485bd15d6111458982ef06ee103a396c417084e068c3cd45e59052294220cc37715d20bac2088ae911d22b8438d8b3915c6) (ReplayFast.packedGroup 6 0x151a069c0d301ae198a196c0ff0202198a00cc0190036151a081cae115c60134224810315de2bc4409828108960cb457887d115121cf442084af076e16c4574432d93f22bb2148ce051521040e0818ae10b7e2bc4579832d05221b722dfc10315e62bac2de8ae1052323a4574428b95e61f443c3427199e60a6a0eac977033503be07789de839f07540e7827084973c4478989d1120a275c37341038366040a083ca311ea60a42081cae915e2217c38d8a1b0ea204740818ae1020e23a42de410795c2217c3a8871b14361ddc213837303ea1512081c85f0e36286c3a8824b020616fa002c7450009040e081810705152b065808570859b035c08082cc8c2f2bbc3a88a1b0e362c5430b485b90b62baa47dc5211cbd1e1e55e848e82b30564275458385c611421a0ccf30b8d050657482e30682050202bc7cd0b0500b602b802c84971e1c12545838b0607fa471c5711181180e471860288a723b447d8452854b0ba415240658562155c0324a919c1a17fa539c4e90fc925e62cf852087770eec4428ae687770eec5768ae906c212a45714791905a22a22a6c57b08ce15321ddcae907762b9c442869509522b8a1ddc04d0f222ba4577828715ce2214571844905b22bc415384a91026255c073867b032a0eec1db80290e7a2b022ffc8a11521074e1b0897882b30bac22481d302b214d437784130bfe2bb421a879a944b289450b8a0a93330bac21087368c0723d4229ce311c322662083c1070c0501a657582c708a601a21c9caed0562155c1c944ed88fe13b426185849217190457a8e0515d2042c48582d6831315ac53940b9817202f40c44b399a062b94483821b0b1129de29c80b314ed23f61ae810a917325fc47e88b8966b34ec5304b1b8caa2ba2589c5cb1cd639ca584caf108ce12c256dc5c31a762a9a44cce0d1131269602689a489ef2bcc27b84428e87212457842138e86084a56bc5a109c22bd470c8aeb021603cc16b41a38346108426f4ad39c1e167a565c7c3086d2b1e31685dd03fd01be292806e8e931d2457942bd8a4a012c22682bc957f3c444eb8f1281df39ac07746638cc62ba42e88aea8a8f151c5744aaf93de253c3694141884e0502556caef03ca1dc408f85aa955717844cf84e0952f1cb42704a9192fe22e44a7cb071c451e5e4a788c28b2f00440f240c584de03142fe83a08b131784274415f898a057a26bc96f15cd03a60748af085f70b8c57440e981d20a041b8837512ae10da074c525058e0d84576837306ee012c22982fb050203a45798abd0b222b9a074caef09ae03a417d837306ee135c1b98af306c22bb41bb837506e211fc11083bb15ce29ac2f3820302320792074c47f15c2227c25e8a7509920eec07444d795e62af43cb8a7485f70dd4097882d058e012c2928453067204bc12a8ae702520dcc5798281144e2ba417d803309ae065214dc29b0b2e162454885a08dcb0a0412b41f583e207d4063457d89c2201a243cae3018e034434586e5090d150e569854315de11fc2be4a7d85f6050601a814094d30d3c1cb4a6795ea066c2704a618fca0de4203406f95ca012c140806e94bf2b8c641892104352926679821493b70bbc20b49d5888a0b8c37749c399e619024d2c04b098106264b088630311260e2ee88a28f1b1684270427d809609f2358c6b10f99101e6a784e080c72bb41b084070f1a018c0fd44f1855a13c224ec4a116a2127210ac2150b2e1624548899e920f20fc371490399e61784483490199e6171a0a3c6b9028d0cf635a87eb0d76170c19e48b99c7e22e2460ce3f11811b4e71f86d2906b38f446046c9906a1b22450c8351c511ece3d986c891331ecc714429d9ae20a721bccd7106f11c863908d46908b1c846a4400b8e42002a113c2271a8d1fae1138d488d6b089c005461d92061872320c9030c81171e4818d4485370a6c2e3467785361ad210ac2150b8d078e33b81e28fb3240457547d788a22bca342c89915e50b3e0828684813f027c5774293859e0a4a092c12515c11d063a089a48bc7178c571420d841a2b9239fc73f15e5152e2a58af28853030452442e7889210a2008c2e7002108962828224874f030c1d343f987f22bca243c48715c51e4e5658af28d430dd44c141e1923e07822a0c47f0a81069668a81a51a2d19b655e8963139d12ee702800087f32af458443d995d60b8c12741478d76051a1a2c3770d422bb2056c96301590cf62ed8248828f0f64124411388fe26a42d340d985d6104a000c721028e002c0008ae71a76051c08983fb0d8e35ec6a783f90ea20d145798abd067a19b2000cd470d760fec3638d7b154e00046bd84bb01b21ad43c9821481b3036437144bb957a2bca000cae700022bcc4228755190a0854336443d91be1faa000c9c3108a2b9c6a78d5d1ae6359c21e8751190a1a2c44288a10fae1f643fa804f0fd627543bf800104d222ec25d8abf12ad10f610a8cf308791dfe3bf8ae49387320c10a866c917700cc0a9887985da2b1a422cc6f053619b241fc2150d690d16474883f01b10cf610a829b190a25c463740d981b2085433640d9884e321464182811386054c0a7833d068a105449980d9143120fe57286e30d6a085414d8c6f097e1e4c57945bd957a26a42de47eb8c1e1f7a3c9c767190512fe55e885f0f8a1e4c3a8895f0d1a26942d7414795d6)) (q (ReplayFast.packedGroup 6 0x2bb45798a9f157a1f441b7849109a2258c3f6855e866b2bc415d800505422b9c07f8aeb13fe2bb45778ae90562108c5798a9f157a1f4442f875100a619b43498a951262113c398840b00fa081c49985a310e61dc215dcae3000a0a8457389ff15da108c1b0868285471194126c5190499016e442868b00b50a8607f874315dd057e22c86d681ff03fc002828b06e61efc2138ae881ff057c23f8a1b10be1c6c3a8811d000a0a2c578846705422a4c30b80ff15cd0a8600282a10516057c5788aeb15da1fcc23d85bd09ee0bb4574415f85422bac2de82a302be2b9a151caf1000a0a2c576857b05420014145836b15d616f419942a191d22ba207fc0ff147508461ac82110f31056617186ec80b7182436f86da800b001402d88e915d1016e573815915c2016c0028af108e61d545794159800a05644748ae882b3016c0028af108ee2b8c22482a1000a2b84571805b15e211cc57987d108ca2bbc23b810908f2215c0ac8ae885432bb422d818d0e5d016e0028ae911d22b9c57082a30fa20a8438d82bb15da21ec57489a900b50aee0028ae906c20c22151c0050c422bc2150c00515de2bc428c824d15d109f63a7898e805315c4014865484e3027413e424d8a0a0fc2125c9d1157e09341254221810e2ca2097c12f0441070654b8af482b313ac022815880db277c00c806c800b001413881c083ab22343e081d4852f33cc2d0426d9cd609b2138caf30b062ba2136c72904a239da133ce6b0db21b5473b845f1caa2a42128c835129e230210fc53b12fa087a122cc990df2325a120c9d1157e2bfa119c4270d0d08ae64c8c9701fa1be4263421f8f3e1ec20face7f1d02006406983f480532b8c6428028838300145798af10af610240e041e3889210520e0c00515e62bc45738aeb15da057c4248aee82bf2ba45498a1b0e362bcc1b9875115e2057c38c867d10920bcc2c281ad109a0a8c2d8415f94361c6c57983730af61d4442f8ae1084e1ddc3ff81f50f91038670c890b15d501e615d833480e70dcc1bb873480db15c411540558ea2257c039400580aa00144ea8ae880c711141c4405595e21d440028ae700c61f4455e8aed151203843aa8ae3088a012c03c8aef00aa1d643658ae9037601a4039806d03c503865768a890ea2217c5738abd01c219b417d8453088a103a070cae115c603a44e98ae880ab2af457887510eaa2b8c025807915de03a422282c70a4a257c17d8a77158a038419c88cf14ea04a402a408b905a0a840f2407586de2c72014c0f305e100165758ae700c62af457880050ea21d542de84bf15c62bbc140808b08fe257c039807515da28a45748af115c60d842248367040a2bbc15382b112ae00a427284a310d614a40fb812f12661bba045cae7000a1d5457585bd15de1d445788063157a1614574806d15da0d8457184a880eb1d444af8073157a1f443ac88490376247c405823280e726d4121804f131d00a6571803f0052039a036c7510fa22af402d887b0e1e1dcc42489b70d1e087a02dcabd0fa22a2453b875515c61d4443087f90ffa21641a987670d1e26da002caeb15c200142de8aef03ae2ba2002c34115c22bc45758ae70fa22af4544885f0ea2014c2de866d0d262bbc562845315d2109c1538005048a09444ab82710b62022c03a8527006a13940368353026a0f04039400595c20d045758abd10be2b9c3a8866d15d2109c54484530b7a2bbc578800500b6099c136824104e216c458180750a4e111c21d82ed12661dc40af405b95c22af43a8885f0cda014c3498a8908a62ba42de8aef15e20a9c213808b00b600cc0e082070d7d070655e8ae9084e16f45778af1136e09c42d88b030ffe119c1bd81c10a4e111c21d82631266154c139815e800b2b841348ae715c20d045758abd0ea21f4442f866d00a61a4c5448a7708a62ba42de8aef15e212a46418427097638147738e9518de19dc70c85cd1a9e3c947358cf305361fac2e1808b006a01b43a0870f06a60e9c68287fd1092267c3f88f5112de192c49a892909b2395474086d108b21b544f28297130228c47468e7712fe20ec00289ea87830f0425c46bf922a0792002cd590b8e0014274406d957a2a243e88af1158a16f457789b704e2119c584852700d9022e5708427157a1f44544885f0ea219b453b80530d26022c35f870f06a61ff43f846bf909226da229c37306ee25ba1a0cae915c62b842248aeb0b7a22ec57785b115e2046412a42cd9c1e388c32a406d913e07ea031c06300da2af43e883bb0cb501b6574806c84e31c3453c406d95c209a40318ae118de2af43a8804d15e201e457783d915ce353c02986bf19321b14641867704e21fac2e185cd068235644f581d710be1d443368abd15c212ec70287b3009a2bc403c8aef0e623a5430482a7084e3c9429e83c31c320bbc176883b14f223b471889ef00da114c72a83610cf22ab404381890756173a036caef15e239ac166808912aa131c03688491ea10b365448aef10be2bc473582cd028a01b44248f5087b32bac29283d882072bc415f84c90971018e571806315d219ea03cca1b1352078a031cae3009a1f4455e8af10ea2040c1dd82810eb2257c22481e301ce27ec5738a1b10d62bbc5748069054e1d9c25f8957017617b4014819315da14cc04f842100f2018a2dfcd6710623592225c0230042) (ReplayFast.packedGroup 6 0x3bf47358d3b18da2b8418786a707aa1a041fe86ab043a39fc12280fd07e908767358e1915d61aac2ab821c834f029c5758ae5034e28bc4d48776834f2b9c0db80a715d62b94570846b0a2a07844d4804f1436069a28ac1b7014e2ba41758ae715c609ec3d085908a1f26a43bb44559dde1152053cae5014e3c9463686771a76089c39e8d7b028e2a9c2ed861d099a395422c81b71c32350c6818cf30bc216847028a6110760a44578850f1dfa14144248aee8a1f38647028e0d1c462ba457285e11a762b9c2e384e11a9d141657783ff1d2a3b9c72f87ed0b961aba250c3ff0d5211ec51888490942172c3ac44a19cd6099c35389e507aa14a21c1c2450f3908ae6428ae318da2b84406844f1ce6397c11582cc85ff381418786a6845708ac093418f81fa131a053caf115ce2b840538ae31242320c5778ae515d63a542668e551af606dc69d8c6d0b2a39ac4248ae5111e2bbc1ff8aeb145e3b9c33b82270e7a051c55385db0c3a116470c8d0319e617843a38293024e08344d18efd0522383c0a284791c4620344f28b1b14621c0c72f8af91ce627840c740a7836e2b84574844915de119428282eb16ae12a406c878b084a10dc01c8501105e09d414282ad0a1e14542b985631566128408f84eb05fe083c05383828fe738643f98aea90173bbc25f842f07820a3c48680b08fd311ac0f0804e899b2b9457584cd0fd226a451785b315d20bbc21083c28fff0f2c46847f3859a15c407981268fd32bc477e84cd18da19dc69d82270e7a35ec0a38aa70bb6187470c8aeb1a86340c5728ae10bc22ba4702883b19e6168453086551c1a388c41d8f251af634ec5738d4f09c2171c3f687e90b291fb674a8aef07fe3b9c42486be8fd310841b444cd95d22cca187cc6d0b42353c69d84e115ce38645708ad70b7e1334331810b01bb227406e874e831f2bbc77383ff031d064621082eb15de15ac2828465056200e40c8815d02b6290c042830f07391f9e12186848f7f0d844cc41b7836e2bcc0d98aed08862bc22e3c2cd0ae22bd4069832d1319115625f84550b8d1dde50d8747141d06de5728ae90eee2bac51781b7135216cc1778aed08420f0a35bcae315ca2bac51786b70d450ff61fe8af08f3f381416b478795ca2bac5878ae28eef2ba45998aec885f3bf438343fd9dfa0ff21b4c36103c5074e1ff8af08373047c49941b795da2ba40e98af315de0da40dc81b713590da65798aed05622014210836b05da0db41b4438f95ca1d1c517888314661a344af85af085e02fc392838e892b112433c41d395d61ddc5748af115de2bb4158842106da2b943a38a2f03a60bbc17682e9080621ac55641d383a62bb21b6caed06da12523bbcae916662bb23bace950abd1d6636b89e113ca14a23a7cd3b15ea1e74093474388be1aba39ec6770dc50abe15781fa89ef2bcc54f89170bdd08f6782823d1e3e13da397cae305022bda394c49d11b50d461a882de8bd339ac22f85e88aa73bf45788aef1dce0ffc2a947059372195237cc52f0b091bb64d48a6c831f3bbc78e818f07221694058828e8dbb3c942a6405380a62ba22d1c6d70ae227942d1412f95e20ddc12a8841025d0766571844903b11b6e0f0892a8db32bac1d4895b15b1168e3818e5f078225742d142af857e0aba029c053084e0f0c44b892c80132a6c00446c1859a2ba235fce0d04ce09b42af423785660ac4577871b150a08da2f4c6d50bd1168e11e8a310b451aee058823c8d73159c63746b599e6267c2d08c8518de0bd449546b3888216d21fec70707f9115e36b8e5f0d52257422b41078032131c08346938e5a2022066c0cd13c622022abc85309b106f6679829a823706f408d846f9e4a16721b4c55708dd032e57789ab0195045608a805682370da43494115822a046c3ba441b884e24cc20d4651937238341338e2313ca15c4381826d0ca1185630a82508cab185455744579462278422b86810e0619522f4c9e50bd117d644385f48b8f0f042e346af8dae25742af469386ce0a3a343ce7301a60fa233eccf30429041e36a880d13ca041a32ac36f1e3a1954147454d8e0e1532294ceef08aa124431183c10a51168e57c85a28ca30dbc5188651051d19562ce83668ca31f9c1b345e9901a17a2325c0b1051d187670287b28c2f11e473989e5089e17a63818a3107822be42e3c23d0b473c7427b4583901a157e4f28a310aa71c0c57c854d87823c74294c28f09ef167405842d39d120b4a22ac4550e0912fe22a8f0a893b2604382449193023c2a23dce791d1d11e673b86d8889f39dc74744298d6a1b0220cc6b90d81102e35a86ba8017002c35d43c19ea21aba1c8cf510d6502c67a880b086df3d4c35743699ea61aca1b3cf5301610d7e04485e8869b1064576406580ca2bb21a0c54d15e501be0378ae4818b10d406242bd85c60af205fc0bf01860e42172c46505c9027e542809e867303fc1a6427d8d1e09f203cc07915d50a961b482a48427084c57240b981722b8219ac49d15dd0aee07f861c854302f42144011801a004207fc29b0b8d01f61af8ae880a700141508ae705762bcc54f87d10cca2214328805313fe2bb45798a9f157a1f441b78491067213444b187630fd2273a029c9ff15da2af407f8aef15e20cd4146885f0ea2014c574866d0d260ac4227840b00fa081c2cb433993fe))))) (q (q (q (ReplayFast.packedGroup 6 0x128217fcc6d14be2b8217ec8a5134e268a178c75f140d091612282f085f7117c1698aec85e32bbc579855906e60d0457842d79a76214c1f782d314cd091669d8c6d0e7a350c1228d7b1a9e356416b850d06f10b5e5788c6d0cee34ec113873d048a35ec0a382d7154e176c4bd8e1b014e26e414b831713722bbc4248e951cd63c941788a4b1c063bf43f642f19dce39541488e5f08f227947928e7308f628c42a9429793de2abc2e888f8848b2b84122875515cd091616b8e1b014e34ec636873d1a8619dc1138aa71a062b945718c85048a35ec0a385db12f62b9c6a785e1052e116472a8a4b1c0633cc41d85a101ba2abc5308e0e852f2b9416b824515e2178457788491a9e31b469d8ae70cee089c39e8aa71af6176c5718c851a86340c67985a114c20bc406ecd3b18da168427080dd15c1091605384451d2a0b5c7358f251dce2bbc69d8c6d0e7a350c33b8227154e102c6818ae5157a353c5788d59048a0ffc42482d112f63bf42f082fb08b6395422c8aed05fa0a5c27042fd9c362ba470285d1107625fc23c86170abe397c406831705a6201a178cee71cd6386c4dc8e0f07a2094423c826d05963a545188f250aa50b5e57782d715e615641b9834115e10b5e05382fd1d2a2b945178e6b1e4a3b9c57780a71a7631b439e8d430cee089c553840b1a062b8457883ff10922b9c16b888f0bc21d1c3aa820d04ee2ba47028efd1af633cc0a28a4b0d8e176c2d08e550f66298417842fd95da292c57442f188b22a44133858285af353c5738aef15e221241ff8e9515ca28bc7358f251dce029c69d8c6d0e7a350c33b8227154e102c6818ae115c6321412282d10bc21d1c1068ae91c0a292c3d98e5508b20b6c6bd8cf30b421384530874f1c1a2a44133859f1142279458d826d1cbe28c473984a1093a0f0414780b10b3a3c742488eef13c20b4c26380fd05ad0b6e55e87db071d0b4e2df8a3512e50ae630a8142814f2b9c57080a705722ba4169862115e10b4e579837315d62b9451782f30b6623743b386b70b610ae60538aef0c562bc2122cd3b18da1cf46a18d590cee089c553850d053908ae70c8aeb0bb620ec148897f15a216fc1aa421d880e0a720e1ce6b1cbe39cc4f083d510a60fbc353819b0f3d06de67985e10f1906463608e5e828739ac13684790abd029e57580a7021a2b9a08bc2a703c9029e0538abd15ca1d6c5758a2f036e2b8457387db022e2a0c4d48a7715322a740a18ae30c261a2c27381e10c6a251c407804f10ba178c4a58a12822f2b945708ae7014e2af408b895f1465050e34a8142822f2bbc5728ae115ce029c3ed8883157a1d6c5758a2f036e08ac5728ae115ce029c55e875b148a2b8457580a715ce1f6c55e838f014e2b844318ae1014e2b9457387db0eb62bac0db84491a9e32145788abd145e0bf408b804d043a2ba208bcae1014e2b943ad8ae711061f6c74a8abd10b21a343478aef036e2bac4248539153e39ac54e8a991a7631b439e8d431ab23b9c5178e190cee089c553840b0982199c0a887250ffa051402789451ace25bc4f58a7f05a2187428688071372195436a89e51c3234ec636873d1a86356433b8227154e27ac57080a7157a2b943ad8aeb145e284c0e187af0a1a201c4dc8e6b15de06dc42483ff1a0633cc2f087a505e22ba470281910f32383c166810b1caa09b472f82db0d521a9c08b422b95c6184c34582b903c218d44a388cb009e2bc442e886710921e0450985391326070c1d8421d95de119422485ad063a036433d84a9164a1e2c01c8501062214d412a88290955069e21e894482872ba425441179dce2bbc1698eef097e188c394870b1d2a1aaa053caeb15ce029c086cae5145e1d1c10640a795ce043405389a915ca2bac5178ae1036e3c9454184cd1af633cc574846b0b66381402782ef11ba1fa446f891f0c862b8c64281170ece1ffa08bce5518da340c69d8ae1036e2ba439e8d4315ca17842d08a611c32383471187f31cbe19dc1138aa70bb620ec74a81470c3a1164735826d04ce112401e8e7314620b7405a81ab131a353c12281170286326208bca311a761e7c73586a707aa069c08b8e7f1d02261410e41a7946239ac56f8116821b069c5758ae5021a2b8c573888f061e2b943a384cd15c22bac0db80a715ca04345718ae703c2223c2358613034e09dc3c18ae50c262a0c51789a915722ad4501843d063e25140f488b50f122b1a08bcef1097e099c16e83fc821b13345728ae115d606dc05381a715ce045c447830f03c22b94447861315d20bac235803d04561c8c086422b940610f40f480511185045e0d38ae90456045c26681b704562b840538aeb15d20bac573803d05fd045e5758ae509521e2c21b8287145e280c502811685ff2a0c57482eb04f62d1c57284a90f1610dc143874704ed08ae6428ae515d606dc0d38ae91d2a133472a8c6d0cee34ec113873d154e35ec2ed8d431a0633cc2d085e114c20a440a3861d08b2386473584a9045611e43c58a31086e0b74143830f15ca2bac0db81a715d22b9c57884a90f1610dc13a82eb078610945ab828509a60a1c2f08d0318da33cc2d08d3b1a9e13843d08e950e7a350c6bd8a61099a395470c874f059a397c7398efd0e06281413b814513c21a0478e8391051e02c42d28f191e0a3bc417f86aa861f281459742459a9e) (q (ReplayFast.packedGroup 6 0x99413585b119e6140421d84470c82383432a84c51c4607ac2e3861b0c2a0f241d58e6b04da39fc0c48a310e4e0392048cc6d0cee34ec2558e051af60fec11380dd15c200a44908aef15d22bc4151834d190619f455385db0f66212474a8f2507fe0f0c210841d084a395422c803f03620dd449c85b104ca11142238cf30a02386426286411c1a2a4441d81eb1c46186c2e383c9075609b472f8e6b1cfe28c473980e4807f31b433b8d3b095638146bd83fb044e03745708aef15d22bc4146808505460d34641867d154e176c3d98119054e0f0c2108e5508b2109420e8d4310923a5479283ff1dce255c0f28437050e0a0c13984c501220b8429a8e19009a06140b8883b148e341468a8e6b05fe2cd42708e0d1522388c2e3826d1cbe28c473984a1007e0392048c3130622128a042cae915c203740148af100761d54573405d8232255c4998a2080772bb457782b10ad616e41f083dd010a0a9c1b6811912ae24cc0f2803b09ca16ec09084990a120d0201fc3f305ae23f2018c775101a0b5c4bc402b95da108457782b10ad60db404881b90b5500a65718ae901ba2bbc578811900520bb4275402995ce00ac5778af108d22dcc23380dd02322ba40bc828d0aa611fc398803f15c60a0470287db0a7213ec54f8a99153a112402e84c1005220a40228879006205f4409402995d22b8c57780dd02321304146847f0502119c29c84fb00ba11245b987310052011443c8031102605f2014cae915c62bbc5968e5518da19dc69d84ab044e33cc14d8aa70d8e0374140811900ba0e0c3d9845908ca0a3423f87510b0a285c50e8ae10f5e32146a786411d2a0aec2248e6b08ce3bf479283ff10c63b9c3b8825504761a8404e8247082e386404480e30b9202845a08435094a082c3a288070c66383454885fd1c46185c2638e5f00520be20becaef023219ec25483c302fa2c941d183b7061a126416f889a805300a433187991a0a20ac0ed402b95c20a342a9803f02f203745748af115de093408c8ae3050221241538ae70fb606ec29c84fb153e017401582ef05da24cc53c809d0a4e227c2e4402b95de2b8c140811910922b9c3ed82a7037614e427d8a9f00ba1cc40158ae302321304571811902f900ae251802b09c90176571844900ba19140ca41bb95c611243a8886312be21642c18205085a06ea2c1cae30892090c02a8203009a27ec0f244c182a616da0bec4eb07860c4443c403f81ba2b8c5778ae906da1124578811912661302015cae3007e00ac0734179957a154a03bcaef054e2b8c2248119050220a403b81e50b060b640be81788b0709845718aef0d42091c27281ea8aaf06d40d987088aa703745718ae9115e054c0a785b680b30164571436d95da0ac41b642b99c1e0b3415c4529856a1e7a1a6c119115e054c27541f78792173c49941ed95da0d341d6846c82f306c400a800d15c62bbc08c82810892091c16c86a100ee13940f5837f02f207da0f5c1eb03da0cd202cca6b089a016228ac8cd15cd0396773875915dd025e5718097135e039202ecae308920172253c68b094d07f636f81fc894f221425345118cee34ec1138cf305362a9c6a1827113d607544e282ba851b2ba406e8af115de2bac08c824f088a09542d8427985c60a3413c81e488632bac5718a7114d50d062188aca85f30a441a0424f95d6149402482f9049d11b6210846c8a0334ec679829b1a860aec15b84e689e32bac222840f04aa012446b443184d610c2273cad1127634ec5308ad109371f1c0ea430f82160c3a1eacaf91e3a0f5424d40e981d22c821cace7300320fa2042caed0ad602141f1836107290e0e69d8c85042a350c6a78d5915ce31b433b8227154e2b8c57089eb053a0e0c32042719a761f9410e4159889a056211dcae3050209c2118c2c71aca359c11d893b146a2d0411884e50fb2144427844cd85ae19a2260caed06c2108420b44ab844e102a248c91703c21f9a1a0ce0d101a388c518857109ea0d021fac9a70cad0e3e12885e90e3a185a1b6c42106d90c3e0778eee85ef113422d40dd95d2029c57780dd048a2bc2172c1b715e9091617282f7088a1e2c20740dd95de03743158af081bb2bc45778849014e2ba424880a715d231b433b8d3b044e1cf45538d431a9e356406e838f053a2b94570824515ce165470d8e051076102c168897b0ba227bc68182ff15e22a7c79289170bc20fd46bd8a61062e0c3c3348cf313cd12465258aec81bb2bc45778849014e113406e8aed08b60b8c57440dd98da19dc69d82270e7a2a9c6a18d4f1ab206dc14e840b05a22b845728ae7048a2a7c48b83f51af60de4364874715e23c940538ae91c0a17440558e0d084222845578e5512fe037444784910b7e09dc57a84aa892307843328e051c1a228448b8ae50e8e2a7c77e8505062e28bc106843d0c6a265c194849103d103760538ae90ba22b945708ae70156108472a8c6d1a76353c0db873d1a8635641228a9f122e0fd46bd83790cee089c553829d1c0a3834450897f08160b443648aaf19e617845788f251a06321406e859f16363bf428244ab862e19a41874491918e259222ac97f1172112c00c8b4115a10ff66bd8a4519090c3e70688a104a22bbc74a8ee7061d0fd655e8a3312be15b20dbcd03036e2b921c7cc6d0a190d0636b89e113ca1152187ce610d7a) (ReplayFast.packedGroup 6 0xe8c7888f1313c223bc4b9409d95e61f2c570864d17622a14574886f0e36042450d8a1104fe17e441088010ff21ff41a980c515c221bc3e5871b04fe2a145088a1b02122ec457481af112e02745748897058e149422280e915c6025c1538829144e01241f683c2813b2bac04e8ae303c2025c21e891b13760532062c15315c6078404b81191272031417782e316ba0bb457582550aee10543c48441022903161e1803d018a2a3a0a9c8af029e02720a6c03d159902762db8153115d025e57088b302d615d444a407795ce01845798bb100ea2ba4210836915c62b8457981e10f96292c5758a8510de1c6c084843d04fe17e441088010ff21ff41a9804f03d21e2402b82230c121704220867880eb2bcc57680751e4a117c7358e5715d2292c6bd8c6d0cee34140de87eb081610841b48c8315c22b8c49089011096176c124861d08b21b5470c83611d2a3bf45738d4f0f5a1734148831107462b3c1668af5046e28b41ef83e3033633cc33f407596662ba2030caf300c21f2c573406195e6025c03a81d315ca0184544804595e22ba457782a7089226d423f828100d22b8457386db00ee003410182ed008a054c43c805d128a204c0ca84e5108212bc4e383b7082d025e578807503a62b940308ae115e62a24574806909ae2b140d38377040610f45788449012e2bbc1538281023201dc41481e516e60cbc04e83cf03ce07cc0f785c9096a098406f814c83a72bcc4d481090e9101d65748aed00c21084576836880db2844595406195ca2bc4574807505463c946368677037a1fac2058d7b1c0a0fec6418ae115c62484480884b0bb61ecc0368e5508b22bcc57681d315e20ffc7028efd15e62b8457387ad03c238344508e9500c226a44958ee7062e0d020e9caeb087a069c49581e115cd069e4378af3151214e42f689450e1e0d4c13f87fd15cd01865708af315ce07842228ae905c62bc42928a890bda2b14229891d14ea14bc09a812906c6069c030407580da2bcc5768aef135204243a4406d95d2074c579806d00ea2b84571892b03c22b9a0e9c9d515d501d65728af300da26a4578803b15d101b65718af315d201b454485390bda01d44ea891f123a24bc575830915c21934437852f087a0e842c281e90ee60d4c13f87fd15cd01b622f8e6b18da19dc5728d05037a1fac2058d7b1c0a0fec6418ae115c62484480884b0bb61ecc72b84590daa3bf45788ae919e601b41ff82a300763c945798ae9046e2b8443784211cae2b8c4908c831af639ac6368a8507c21c6c1ef83e31d2a27540cd8aeb1c32293c5488e0d0622388c1468acf069215c41a384d914223542036ccf315e62ba411b8ae10842117c7358c6d0cee34140de87eb081635ec70283fb19062b8c49089011096176c3d98e5708b21b5477e8aef1dca2a141f08b1507be0f8c3968a4f152238341888e9513aa3864711806d06c20c22036cf250bd2074c036847087c32a1403a8a2c87bb26542fa43d58cbe1a8a1a2caf3157a218442c845b081e257c1a243a394620b7440581bb05190e3e42989e087072b8c4478659081a103a1a1c21f0b8a21f431f43419cd60e3a188ce6b08be2032023c04704990be657982f90be508f66b3857c83a728c414682dd03a63b9477784bf085e0f0477e823c85f32ebc2f742df8dbe0d0c3e9428d94620b74340854c849b111458f41fd83fa2b8a123c97f0b4508ee4508aae83d72b9c32e88231065077e0ea89e683b708bc4b841bb83a63b920dcc6a9155105f622f895c82f3117c36b41078ca2034c72a8aed1cd61944548810681cb2b944ab81de81c724ec24d40dd9c361b444bd844b065a1cb413840859cbe0212050cd3b19e6353c3208ae7139a244a042c6a71ce611ec47f83d4807f13ec329403180522bcc0d9802915e62bbc2ac83730d9d00a6570802900621d54573403195c22bbc06e8ae900522bc4042803f08ce31b433b8d3b095638146bd83fb05463c944908227069a320c5738d4f0cfa2a9c2ed87b300620dd42d8844519e6140470c86411c1a20ec7118aaf0b8e18540718e551dfa1412018cc6d0cee34ec2558e051af60fec11380dd15c200a44908aef15d22bc404282a3069a320c33e8aa70bb61ecc08c803f08d2353c6a18d5908ce3c941ff8ee7126607944ab805d0786108472a8459006231b433b8d3b095638146bd83fb044e037457080291242320c33e8aa70bb61ecc577828d15d22bc404284211caa116401f8437050e353c6a18d5915ce119c1518f25132e22ac52383b3009a2b4429a89c31c1a2a441868af5114238bc2cf85711dfa1412018ce6b0142139c7068a9104ce228477e80310a09038e1ba856b056210842e7807f07560e72050cc8318da33cc15b409180920fb201fcae71a9e0a340428aef15e22b84014843d012221240f0892b1dfa02845708aef01ba2ba40148af118da19dc69d84ab1c0a35ec1fd82a31e4a2484113834d007e320c1ba867d0b62350c55384451ab2176c67985011c321b343208e0d1076388c55785c70fd900fe5778af101ba04645748933007d02864cb891709222a7c33286f1118e237431e893712c902465738d4f18da19dc69d84ab1c0a35ec1fd822701ba2b84014892115de2ba457882a3069a320c33e8aa70bb61ecc08c88491d2a3c941ff809105c62d7444b82ed1266386449c82551076))) (q (ReplayFast.packedGroup 6 0x2b4468185e119e60ce2093cae715d22bcc0308aed00ea292c210836115d628bc09389a90b662bac5748ae105de237435b846c824f2ba4175841080eb2bc4574803b15ce2bcc030807515d628bc5718aed15d22b843a3846b022a15fc177804f07aa11b208acb3315d901d65768a4b15d10186572806100ea2ba4002803115ce1a54254409195e61f6c52281e105421d2a03acaf300c22b8c570875515cd01865728ae902a635ec636867715ca34140de87eb00c234ec55385db19062b8457189210a02024470c89b9028e1b240f381431e4a077c74a8e6b1dfa2bc45748cf300ea3b9408c81151af6341405041159c1e0b3413682511a9e11e41d180c51caa10841b08679078624cc2e7807f0756062203ac061029a2b94335826b04ca35ec63686771a0a06f43f58d3b154e176c6418ae115c6248428080911c3226e40a386c903ce050c7928e951dfa2bc457480751caa19e421d844709a60ae405040c59cd6397c0e18e7305a6278203acd7b18da19dc0de87eb00c234ec55385db19062b8457189210a02024470c89b9028e1b240f381431e4a077c74a80311cd63bf4574829108f2031409382cd00e903166bd8c6d0cee34140de87eb00c234ec55385db19060bfc5708ae3124214040a386c90122079c70c89b902863c940ef8e951dfa2ba40ca8d4e812335ec636867715ca34140de87eb00c234ec55385db028e320c5708ae3124214043648ae91496395422c8af1088a04541718525058e050c7928e95029a3bf437f866b0786103c132826b083a0dd467984d31a9e028470788a10bfe0314772811903ca024417041439af631b433b8ae51a0a06f43f580611a762a9c2ed8c8315c22b8c4908501033238644dc81470d92079c5748af1029a33cc1518ee502aa097c1758e951cd63bf45998e55052211e44f2866b04ae0f0c6a780a104d60a0c20e8e0f059a134c1368e5f0e0628c47398af91e3a0e440a1828e83332ba417583c31af631b433b8ae51a0a06f43f580611a762a9c2ed814719062b8457189210a021b245748a4b1caa11645788445022a0a8c772814d02aa097c1758e951cd63bf420e842509a6028470785ff08f22794381823b058e146442983ef07e6010c281833f033108ee4068a3115f23c741c8828f0162169478c8f051dde27847398e5f163638142cf41df9d2a35ec636867715ca06f43f580611a762a9c2ed814719062b8457189210a021b240188e6b1dfa2bc45748aed1cae117c2108a4b08b20a4436a8e190622077c79283a3159e0b34093855f1dca04641b689330785049e5708ae31242320c6bd8d0518da1984679812683bf2ccc576414d9a0a0bfc6bd8c6d0cee06f43f580611a762a9c2ed81471a862ba46a78d5909ce1b240a684591caa292c0f3414d80c2341417f8c6d037a34ec6a18d7b1a9e356427381df0299079e70c870483bf01846a78ae115c624846418d7b18da19dc5728d05037a1fac69d8aa70bb639ac77e8af115d20a8c15388971e4a3a541e184211caa012470c829108f2077c05082cc83bf2b8457189211a0a320c69d8e6b18da397c739847b074603bc4f0885307de0bec0cd8cf30f3d065673584790abe0ae416b880c80930b1c2928048829b35ec63686771a0a06f43f580611a762a9c2ed82ff1a86353c6ac84e719062b8457189210142383c4508cf31dca2b9c0188e6b1dfa2ba474a814d15d2225c5728af1058e149437f8048829b3864166825104da11e41658a3115f210bc0ca8ee5029a3c920cac0c507463c44789866101de25d44ec8528829b2b940aa8e9500c22ba444b8d4f15c22b8c4908c831a7635ec6828e6b1dfa2bc4636843707862ccc1398283083a109472a84d31cbe3c747398391051e050e05885a51e323c1477789e105f6070a062ce6b08f2157c0a1880d1636214c1f782fb03360b02024c445112e06c40d7882900920f0c1f682e080c32b945788ae900c22bbc153814d018a1b94254837512ad03166bd8c6d0cee06f43f5840b19062b8457189211202212c2ed82491c0a1ecc0628c8318da06f45708ae3124224046bd87ac818b383411d8ae31c0a35ec636867715ca34140de87eb19062b8449089011096176c0ca8cf3018a2b8c7028d7b18da19dc5728d05037a1fac6418ae11242240442585db15e22ba40308aef05463c9474a83ff1dce39ac77e89d515ce353c3d68e551c1a099c54888a10abe050c4068ac11cfe3a04429859f130a077a0cace1910762bac6798af115d2018457782a31e4a3a541ff8ee71dfa383435f8e23069215c4225832d0e5a0d1c6a7414d95ca2bc4574806115de0d346bd8c6d0cee2b9468281bd0fd6102c6418ae115c62484480884b0bb609245788ae900c22bbc1518f251d2a0ffc7738efd1c0a1ecc0ca8cf31af631b433b8ae51a0a06f43f5840b19062b8457189211202212c2ed82491c0a1ecc5788ae900c22bbc1518f25054e3a541ff8ee71cd63bf44ea8ae71a9e1eb472a8e0d08b22a44450814304ce2b042af859f101a06c402e814d12b1065670c8ae7107633cc0ca8d7b0f59065632a883b1af62ba470682b90d7e388c2b8844b065a1cb46a789e6829b1d1447940c595ca2bc4574803b00c3018457340778ea627ca03ac4f50189018603b807500c22b9404e8af0818b0ae443880c4822b0a0c2c0829e818b383c166826d0572) (q (ReplayFast.packedGroup 6 0x54c401408d990a35ec636867700c2240c3f5840b15e6003c70283fb007200a42e185db0f6611646a785e119e62bc457783ff1dce3c9403a8e6b1dfa2ba40a98d03021a168427487ad1c1a2a4413388a10a0a1dd44bc880d031e2562022c04515cd01465708401130e12ca022caf3001e01d40308039005202343e580491af62a240228ae9009219ea022c73f10363a540228af3153a31b433b806112061fac205800f1c0a0fec01c80290b86176c3d98d4f15c201d404686db190a11fc51787470bc233cc5788aef07fe3b9c7928efd15d2340c2d084e90f5a38344508aaf068225e44ac8c99192e271407980fd0df61bf42b884e50bae388c2318a0b1c32100447a88270c8d01265738af3001e01445d88ab9156a35ec636867700c2240c3f5840b1c0a0fec5708ae319e620742c4884b0bb61ecc21e8075145e1d1c01c802915123b9c5778f2515e22ba43e58195111e07841678741009e24742c388410e7e2b2404b8e951af62bc41ff8efd0f5a38344508aaf0d7e15c47118e1915e20a9c53a804902f6060c12b409781a60cb433a87990f9a1004327405195e62b8403a803900520144573408d8e8e2bcc544896f0e82247c2d74057888a2ba4171807515c22bcc0f0803900521f2c0308a890c9a1d1c02b847f136626d41218575040617ec30685670f360b0c4f88435130e262420b8377025e17bc3ea87a90761015e5708af303c22a244b784530e82247420b81e90aea10d42fd879a80a32b8c57987cb0db610f40d3403995e601d40308ae100722af45738af30fb60a84028403995ce00e46bd800f00c201d45798efd15e22ba4570809715d601a417189d50cf600f402b8d4f1caa31b433b89030fd617846798d030b4213a4425840b0bb60b444bd84591cd6386c59a829108f226e474a8f250119015e3a38a830c9a1f2c437871b03562d9c41e8056812f2b8450d874708922bcc4d48a8315d228bc2c280470b662ad455c81530c86247c3f082ef145200f405a881b0356024411f87d50e3623d405340918f4a1ea44c140518fb6220c2b7846b12c100e6579807515c22b8c01c8abd01222b9a01ccae715c22b8c01c806115e6003c03a81e115d6011e51780468073353c6368677007234ec1138075001e3a545718ae11af624846418f2500c239ac77e8ae913aa39540288e1b19e6240c28085e1103a03fc0a38aa704e203744dc829108b211e4046ce6b1c0a0c5c706826d1cbe0e8c73980ef099a2782039c18507b10146571807515c22bcc0f0800f00c228bc023c74708d6013c2bf403980c201d40078ae315c22bcc0f0803915d60e1c02789a9145e16ca01cc06100ea2bc4571844515d2223c171803915d20b8c4ea8af30f962a0c5708747021221bc38d809d103609fc40f87fd027a0fd431f403995e61f2c039840e801f01440a1807500c22bc401c8ae715e2145c1638ae905d60144224800f0532147c2db80d908ee056c18588d880732b9c5758ae905d62bcc13d808d15d20bac570803d15e609ec22482890b621e2c04b844915d20bac579827b0b621e2c54487cb10ea28bc2c883f913da00e42328af31352011c570403995e626a45708ae905d600e4023409795de119401c408d8062029c2c88abd1161011e458808c801f2ba41758af300ea014413d8449028601845788a2f001e0b1c57482eb15c200f4579827b15120a243e58841008e2ba41758af304f62a243e5887515c226a42c889ed048a03a4046404795de119415380390f160f3c4a6400f806216445028abd01b220dc5ab83750f1610dc1438275050a011c578830b062613f4246800f0ae6269409a84b6808f236423b8475008e003c186848c811b1f2c544886f0e360834508816b10f50146573806115e201d40a180970e8e00c450d8ae905d62bcc4d48a8315c62b840f0888f08d60144030809715c22b8c578807502862bcc3aa803108d6223c0f0874714362ba417589a9150609142228a7b011a049c09f8477007a2524126859104062ad455c89f703d218ec333831f116a1e9c3d485dd071504fe57482eb027e056c0ae824c827f2ba4175844515e2145c163833711b20c2c1e1405195d6029c309843d009e0a8c4a281e9122222d43c487570e2e088c01e84df027e014445185fd0d3222f4314412795e2094c0aa8185086d02362358ae3111e078450d89a9150610f4027894503d224443ab88b50f121c5c47b88eb0c5a023411183f7027211844518126812f2b840308ae9012e2bbc5788075054605345758a2f15ce065657186130e8e0c7c21e8af315121f2c44786350db60e943c189450bda17e44078ab507ee264c1d8414d95e20914574409780c2025c03a814315e20534573413d8f522bcc084871b151219340e9887b10362ad455c813d039a12020a6caeb15c6223c57987cb145e2b843b58a8910de1c6c3a3810903a609fc40d809d0ffa162a04bcae300ea01845788ae715c22bcc3e58ae9151226a41c3824510de1c6c50d827f1422025a0a1cae91665049e2fe862880eb2ba4576807508420da203acaf300ea2af45738ae115e601d40308ae30d1628ca03acae715e6049c01485cd00c22b8c576845f1cd6395c636867700ea1cf43f58c8315c2248459c884b081635ec2ed82d10c3a116436a8af115de0ffc7738efd02862bb45748b3282873c943ba880d0522) (ReplayFast.packedGroup 6 0x3c44789887113b2136c15a80e0805b2bcc570800f15ce2bc457482f500762bcc5748ae110de1f2c007802d17622a7c578871b150a011450889231656010e57681190ad60db449981ec800f2b9c0078af300a2001c4ff8028800f010c028800f15e62a0c54f891710361f843ee802d156a2ba41718ae1000e2b8c0558b2105ee10d402b891715061e8c48788a30e8e08fc34c871709c6137c0ff88b5107a07a443682a9021e16a43c5857e80af35ec636867700a2003c4ff8d3b044e2bcc48b8a83153e206c0da8043000e2b8c034873d154e176c5708ae905c60bdc3d180ab086a243c45181471a86340c72a842516ae11345908c850e8e178474a85cb0ba23bf45788cf3047e168438b8b350b2607fc36489130006043409284591c1e0f4470d82a9160a17fc72f878b04ea0a1436b895d1e4a353c26983a30abe278477286a904621a5a003c0430e8e2bcc0288a83001e2a7c48b881b0fc21f7457482e3005a2b84447805700de1a242ba88b5000e02ac17b86c5086a068c3d188a5121e1a6c41e81fe80df2b84007805115e62a0c54f891710361f743f0806100861d1c0da8ae905c62bc4037844d05ee2d4c3d184f9114601cc5a38717047d01be02b8043001e1d1c579805115062a7c48b881b0fc21f740378af0800f22d4447874715722ad4541891715c2001c4ea8ae8800f1e8c316896d0122001c0ff86070cce1ba44fa8796800f223c3a38a1b0e2e268c48d80070b5101ce57085fd112a181c16f8b0501b60cc2003c175000d01be570888f0f9e2ba417189d505fa1e8c324851a80af2b84007805115e62a0c54f891710361f743f080610086015c57840698e8e286c57482e315c202ac22682f705022d4c5828b371471015e57482e310b601cc0bf843680872b94574806900a2003c5798a83153e245c40d8ae515c22bc429287e10fba2ba41718061008604642784043801e014402b8ae515c22bcc5418a9f122e206c3ee81b5008615d445a862d12d6259c4b6802d127209bc50d8bb115722ad41c585fd092e1de45008951118501a60a98ae28087003c5798051122e2b84541805715ca2bc42928a9f10361f843ee8ae905c6010c0308069023213c202ccc6d19061402021cae50a4a06d457482e315c22b8c02c8b21089a0a0415e884f01ca2d4c397809b160a010c092820b168d01a67728ae1001e01445798a83153e245c40d87dd0fc20184332892100ae39546bd8c6d0cee27fc69d822715ca06f455385db028e00b455c8ab515d20b8c74a85cb1dfa2bc40748c830a021b2422c885b05220134370806914063c9418b8e5f0d5e092c43f824080d32a0c48b87df03d222d446189510c5901863958b7480af2754574405195d22754576404595e61f2c302402d805a2bcc0228031001e245c2c88ae680972bcc54487cb09ed0116016800f13fe2b9a01cc86f00ed00b65748aed005a2754575402d9af631b433b80610e7a1fac56d85db15e600b4014833d1a06003c5738a9f0f9601145788aef0072395c5768efd15d23a5402589b500ae14740288aed13aa2ba2028c61d08b21efc7928e1915e62b9c54f87cb03d62bb457782b107fe3b9c72b85e11c0a20ec35a84e900a1015e576837702b2015a025caf3153e1e4c020804a80c300b4578803b15d1015e5178af3124a0ea402786110c7101463d68e0d1c46117c2dc83e309b2091a025ca2f15e61f2c54f87931232248c49282170b5e0c7430c8123013d0116572802d15e200ec574402d95e601144d48aed15d200b43bb8a2f13aa2baa016cae7008a286c0078af3135200e45788ae915ca00b4575858502ae22ba016cae515e62a7c4d482e3089a1bdc4b782f90a661f8403482e3089a1bdc57282bd00960a0450d89a915da10842c2804902ae231c03781930c0200b4408404994361be2022c03915d21efc576403995d200e457589d515d901061bb830880732b9c57180390062003c3328af3153e26a45768361132e2ba42108ae1087a286c08a85850e9a0ea434288c70c0225941f28a2c80732b9c570800f0b2a2b9457987cb15e22ba4247803a801f2b840308af3007200a4020876b15c62ba4224804515c22bcc01c8029001e010400282db15cd011657582e315ce2bcc3e8875b11060d12020cc6d0cee018448187eb08162bcc01c802915c221bc00787470bc233cc03a8a890c9a2bc457783ff1dce3c947358efd15d235ec0228aeb1c361744171844500922ad455c8a4b1caa014403480410cf6340c01e80b50b4206ac27480911096176c70282d112f620ec22c897f08f21dd4406897d0a76131c0888b610bfa200c3f781770c650146575800f15e62ba45258e550ba2386c636867700c2240c3f5840b0bc233cc578803915de0ffc0148ee71e4a39ac77e8ae1103a13a4702884b07f6176c368883b08b225fc23c8775089e39cc72f83170f5901260228ae900922bac1718d7b15d631b433b806112061fac2f08cf315e22ba40348d030b4213a4425840b0bb60b444bd8af3007200a43d68e1b13720a5c6a78d59001e2bbc1ff8ee71e4a39ac77e8e95165a395422a8617062e397a024c04515d62b8c02b8ae6808b0124224804515ce003c5798ae90cf2395433d8bb100c201d401c802915c219343e587410e7e02345d88ab9156a28bc3a38ae915c2184c44781e1009e100c2c38ac900a2)))) (q (q (ReplayFast.packedGroup 6 0x11ba037cf1d08dd01b6792836e80d33c941e040658da611e2030c45908f1016e36986d480b327bc36b40578da61b5a025c4e91095011629088c0807b00f4579402b80562ba2021cabd115d00a62538ae28013266c004400595ca2bac0148045000a010c5748421000e0dac57881b30aba015c0258aef08ce0e4c032812d06da24240f98953066a017425682a480af001c578884900ae2bba021c029000a2b940038af100b2010c575405990922bba002c00715e200144248aee800b0114572802900b62ba42108007000a06cc33581ef046e0164561405b805201145768059801e2b8c57081e1150a26a400387cb15e221244378a1b0e36032c036404580522b945758031009631b433b800f19062b8457189210cfa1fac6828901109601146bd85db00b234ec02881e71c3226e400381b31cd600a45728f251dfa2bc457488491dca016c22f86d50cd6099413580a11c1e0b3413682cb03661ab423e84210aba212477283731d2a14fc33c8a311266111c21d8af90b9e01fc26987071e3a0eac2ea839d1e320c047828e051c5e0c3a02dcae9000e2b94022800f15c62b845768f251caa33cc57888491dca39ac63686771906248433e87eb1a0a24044258d7b0bb6016469d805103ce0a4423c8e9513ca0dcc70c89b903663bf433585b104ca09ac223843b09a61c0c02d8d7b1a0a028202dce0f059a09b45188af91e3a175478c8f051dde03146a7404b95d2010c00381b315e21ab423e804a80af010c570800f15c6001c57481e100c2081c025c67903ee2012021cae1001e2b8c4cb89a915da0784395843d00c2010c29783cb074e26c43888a1b15da2a0c00380b3036626a40078af115c221242ad804b04de24e2025c7110f462bb45718149023a1df45a382d50d3e1fdc09b4045805200c42de8aea8053015c0038ae1001e01145728af1005206cc2bd8373009614c2014c1b3088600a44248aee80532b8c575868b033a183c33288850bd600a457681a10f8a016c430864d132e1cac5498719012a076c2c783290e262adc46288b70f461fc42a483810d6228ac21a8a810c49015e0228ae5000e2bc41b9800503661514025c1f10cd50116003804515e206cc2214045801e0114034803115c22b8c4908aeb000e2bc45768e550e56116402580591af61d4421e886314361a2c44288e50366272442c852d03d2107c388858f0af60dcc42485370359012e5708007001e2b8c575804515da00c472a8e9518da19dc64189210cfa1fac682821b1202212c578806f1af6016c253804b05220dcc4248ee50b961b5c4f2805680df011457685cb1caa31b433b800f19062b8457189210cfa1fac68289011096176c14886d7000e06cc0188d3b1d2a2b947928e191dfa2bc4574857b06e621243e4831b1dca15544f285b1088e10ec02b866b04ca077450f8d4f19e602842698d6513ba0b343cf845680d334ec636867719062b8457189210cfa1fac682821b1202212c575840b00a201546bd805b094e012a02bc0070366172c575872b1c32003c5718efd15e22b8402d868b094e067447289050c1e07a4381841f0236198c78e8af91462257472f85711c463814706404595ca001c5788ae90af60dcc0d984090f920c6c72a85b10aaa1104223843b008a34ec6368677001e320c5708ae3124219f43f58d05043624044258aeb0816001c57480511af6229c25381fd00960152022c459008a069469d8c6d001e320c5708ae3124234146798292808b001c1b98ae915e215ec19985b10882102423380311d2a31b433b800f19062b8457189210cfa1fac682821b1202212c57580571af6229c253804503fa012a02bc00706e62ba4578857b066616c421d8447088206cc3e485550812395418d84671dca00c47358d3b1d2a31b433b800f19062b8457189210cfa1fac682890110962b947928e191dfa176c148847913ca0114335826503ba287c6a78cf30142134c6b289dd0f3e0b34381808480ab0b4430e40518bb6051c30e404b84e22b741d98510808b3b947928e1915d6003c57180071dfa2ba457088a7094e07f44828e05020d010e21e852d009101065768a93168900f62bd83730c42150a014cabb07b9003e003876715d1001e5798007157a00a40188007001e2bcc01e8aed1506245c2688ae6807b00a401e8031000e2bcc02085bd15d501064ea8ae8807b2b9c0148031000e003c5748041064100b63138af28053003c0038af3157a00b4014849515d100b6576804b15cd00a6570800715c62bcc3b58ae100522bb4326800f15e6245c57182f5000e1a2c43087d115ca2af43b0876310b20eec13e80b905de00f2014cae1000e2b8c579876b000e2ba4579802915de2bc45728abd15c22b8c00782f50fa2196c1dd8119005a245c05d876100aa080c13c8aea805b2bc45748ae50086003a014c00f0516001e5748007005200b40a980a680771f2c410888a805b003c01689ff15cd00b6574802915da10841b44029801e2b9c579802d007627fc014403b801e2b840038aeb15c62bcc5418917087a1cac3ff402d98da320c5708ae3124219f433b87eb15b6102c6bd85db05a2001c30e8e5708b22bb4679800f15d62b9c2ca8d0515ca353c70c8efd15e22ba474a802d1a7600c402c80a105220b340bc8e5f02fa00ec57481151e4900ee1d181b900761d0c0218ee48077) (q (ReplayFast.packedGroup 6 0x2bac517803b115a1a440c58854807f2b941a18b9515ca0d0c10f87230cce182c0a2403b95ca2b8c444878680730cec03b400980722bcc57481cb00122b9c0298aeb04262b943a380d900722bcc5718a2f15d203f40e381c912661e1201ccae90a7a2bac03781b315e22ba457580391dce2bbc70c8e05001216fc5738053042635ec6a78ae50e8e036464280c515a2224c6818cf304521b8c42285c30bb620ec00086cd0c3e28bc0b0804d04ee0a1c571842701ae178401d8af100122b9c0298aeb15ca1d1c06c861f145e058402682770f961c8c410820b007e0024573805315d62b943a380d90c3e28bc0b0804d04ee2b8c3e58821153e20cc22486ca80772bb472a803b13fe0a446378e6b01d209a404680e508920a9c16c82cb04b6032404c894d005a131c10c406f8012014c5728ae70e8e09dc143821304d2097201fc28715c6112407383610d9603b401f839a80730024573805304262b945178427020203d406b8747143600e407e81cf01c10026004853d15d1012e177852b078500b677e8af115de3b9c1ff812280132bc40298ae515d628bc3a3811d001200b41b9857b0af206cc2a1402d80a62b945758a2f15ce002408e8af115d20dcc2bc80ef005a1d9c571402d95d615e43e5805315ca223c056813a8013047477e8af100a62b945758a2f1c32340c67982290dc621143a385e115e62ba4702842709762b9c2e6820d001239ac0508aef1dce0ffc0168ae3190a267c0258e9507860da41778aed1caa05146a780c50d9a27ac19d89e50e0601a414780b100de2be451880dd15a2201c6bd80e5108631ba016caf100a62b943a38aeb145e04745798ae9084e2b9c00480a115de0ffc7738e6b0f96083425d8e051dfa386467982290dc6211444786130f060c7c74a83c305de100c0568a1d1af6170c2ed861d107600b4575805315ca184c4478a2f0d6627e40828780805b2bb472a8145067627943818069051e02c40378af9146220344bf86750cc6175c3db400995e6014c572874715d628bc574842713fe2bb41b085791482100c50b8a1d024a2bac4ff8aed06c215e457987cb00a62b945178635111e184c00486d90f0200b437388e1166104960f18ae282472be436e40a18e1a15fa039c0b100de0284039407d95d200d403e8314815b02b4493411d91d22ba2082cae30c26223c3e58823027204c432c87b70c622a74082411b8f161cda08bc85314fa23ca08ac33b1522043e4f2880d021d044606e80d701d1043e518810995e23bf41ff807e820f0634556410595321b9a07fccf31555032e38080ca81fb2b943a389a304d22a92079c10d15ca1d1c29d8145112209da077c47f08ce16cc57740e99cd63954576880d089e0e5426340e595c63214469867e81c31c543bd40dd9caa2a444498e5515da203422786870289036e4cf809c81b32b94447827681a7024463782e4819739ac22f839e8133026404840c5920e340c5728cf30bc2267c1ab40bb92ba2c4c23d40b995a208543dd40b599e608a4148897f15a2112c19686930f75016e70c89b900b502ae16b8019037d029e1f4801988960cb400c81c0814306ec423409f95a21ce404e400b8e42002a04eca730137101c1bc40978232045a00cc44b00322d02020ca31101a113c16b8040812b203404a405b9c32016c702889280533864249802880ef279403b409593ca28c403f409385da1042048cad311f5023602b8ab100c901fe57c849d00fd021670c819080ff01a403786ba80ef20343818a3100d22be4037864a80db1cec41c404195a623ec7394003800623ca01cca1b007100160028ae68053381402240079c0a23ea002c007000a2bc423989cb005100165748029000a292a007c05d03f50016003802915c2003c5718af115d20014447804108fa201433c893305ce028c2e74041800e00a457889ca805300a40038af110922bba01cc8a3161607fa014c03915c22bb40368077014e00a4575800f15c62b94447800706e62ba417581e101660e1c1c1804f15da19345438673008222fa03bc00706e62bc42bd8ae905d600a42398ae1001e2b8c28c815507e2141c28187550366097c2a78551164e0a0c12b406d95d201b41718451000d01b6576802915c2003c57181e115d6011c002403d94e6087201cc00715d20b8c228402980522ba417187d6806320ec4bf880d05961c0c036828f06ce01bc57c8e95146100a657886210052003c5718ae115d600142ca888f000e2ba401881c9038e24cc4024031800e0d94578857b15d6003c5718ae915c21f2441c847d0ac2201433c89330882103445680a30592186c1c683d280532bc4003803115c200a4576864d001e2b8c002800715e22a4c01c87470e36286c437858d0c56032c4c581050ce228443f8838105e605aa018c84915dd00a657880070af6102472a8aed18da19dc570800f15c62484641867d0fd634ec5538031014e2bc40038aeb000a16542bd8e6b145e38642058efd15d20dcc67985e10e8e0adc15d821d00aa01dc50d874715d60dcc2bd8ae30c2628bc0148181144607fc0d982f3007a15142a582ef0a6619cc0d440779af606cc42487c90a0200f418d8ee50aaa0a441778e0500c23a541c185b10cd6224c4f2844704ca239c739847b14622be4217806d051e0d9c037807310ca0e3c423407586ea06c404940739e3e) (ReplayFast.packedGroup 6 0x14001803f06ea2ba4213802f00ee298a001c0b901062bc45748a9f054e0014004802f0232109c0398d3b19e608a411380fd04d203247358b9f09f624cc04b859712ae017449f8203006622ec0e2875503c203446418e951af6085455385db00a2000c1148227042a2a9c2ed88f315e20ffc00284271dfa12c415680a117321d343a3894501de013c6828b251dce23544cf85df020639540b780911a2a02c2001c1fb1682353c3dd8ad100ce286c26a8e051dce000a033c585017e16143a68945164a019c242848b01f102fe3a680ef1dce039405440b981062bc457482a7000a00bc08c842700e613ec043808100f639542a38933012e165c02e8203006622ec47981fb190612c415680a10e9a251400280091a7633cc1148227042a2a9c70c8af107fe2ba403980fd01922a7c7358efd0b223b9c70280f900021cc43688d7b0bb620ec4bf8e950121028627680a481072bc457482a7000a00bc08c842704d213ec23f8a590962026c007c083010201ec007408390d224fc03a81fa80fb001457881af023224b42de8aee80e7001401782691272010457440698d021c1c0348073051d01de5718015110a0382032c229044e102c1fd87bd0bb61ecc74a84450892386464180b91dce2bbc41d8e6b00c90106213859a805f00bc0028ae9084e2b9451780fd0e8e0282017c02f15dd00fe0d8807b06ea0cba017c00500122ba454f81d71c0a00045728d0301fa34ec0648e6b15e213ec67985e10e8e08a4404802f007e11fc52a8a591352020c77387b301362b8c642899f1a9e0104224842704d2021c1b0856b0cde2a8c48484f28083395406b8d7b013a3a54020403f9c0a00bc5728747000a2ba451780fd001201dc53c85ad11ba020c01f8e551452275435b86ee807f00140048ae9153e075c54e8ae50e8e28bc07e8077141e287450b803f0a1e3b9c53c8e951c0a00bc6818cf304521784404810d000234ec0648e6b15322e7c3d9833b022a27940848a31101a180c3ea87a50eda1e6405f897f0b5e20ec0f08e19190a05044cf83b300f9035e4af8a3281533954702800500021ecc2138e6b022a000c1718116813710f42f340839a76340c3908cf304522b942f08809154e176c1fe803c80fb29cc6a7857c80ef03f45728a9f1d2a00140048d3b1a061c8467982290bc22024553874715e22ba415381d707fe38142138a2f04d203247358efd153a2a6455e8ab5009602841e1853d1af608942c38ee705da225c70c80510bb600fc4a0883b050e016c72a8039152225fc04e8675133e03fc642405b884e021c2b585b50562020c2ec807d030d00be00280091a76340c3908cf304522b942f08809154e1d1c5788ae9153e0a9c0eb8001084e28bc07e8269019239ac54e8c6f0b4229cc04c87b3005e3a5403b8abd156a012c05083c30a7a35ec2c38ee705da225c70c809b007e250441d889300b60a1c4f28277005a28c440680dd11c6021c2b5808306a901de07e8ae5153e00bc74a800515d200040048d3b1a061c8467982290bc220245538c6f0b4229cc04c87b30e8e2bc415381d7145e03247358a9d14f216b42878a0f1dce287450b803f00ee109c0048269010e0d84054893d0dde062449f88290756186a03bce55067604544f2809f021235ec5188883101a180c1d287fd1a9e08f2017c00515d200040048d3b1a061c84679822915ca17844048aa718de168453980990f661d1c0868af1153e0a9c0eb8a2f01fa09a40648e6b08fe29544d489b51dce03c40278e95040a035c74a800500021ecc57287470bc2043400481d7084e28bc1348d3b1cd62bc46428c830c26223c06c8aa1005e28a41d2814509ca0ecc72a8d4f104e0cec2708e1913ca201c148807681af040400281d7084e00bc26380d682032b8c309888f01b20e940a28d4f0ffa13846b38807022a395404380a9127d03c623f8ae50e8e00145748427145e03f41348af1153a2a6427d8403143a04146418aa115ca1d1c5178c851906184c447802f074a03fc2728993020203c2082ce95000a00245748a9f03ae2a7452a8ae50e8e03f45128a2f0806287401f89a91dce11fc0008d3b1a061c8467982290bc220245538c6f0b4229cc04c87b304d203247358a9901ae2b8c309888f0de60e943ea80ff0526353c407876f132619b42e08d7b0dea01041a58e5481af3b9c00280010f6631bc2138af111a600bc14980e501ad040616482c7115903fe5728401161903f600288e915d103d66418ae31a760274568821b01c716fc52940a9835e02a204ccd3b13d6038c10e403d9a7620fc1138907154e340c5728cf30bc2267c01e40659126238c03289e501320422077c9450e690106148806113ca0104084407780ee0422074c29b0f76002469d40e78852102c2e68d3b044d0396577856b056224240c340d79caa0452064c0c9000a012a064c0c915d6295c52d800501ae03943b48a2f05e21b0a072c0d7000a03245758af115ca23c442485bd15dd0386134800d122a01ec051848681af2ba400288e88193295c5268a5b08a629bc45440b1813a0a42056cd0301fe2b9203bc077146102665188095862201da048c33b012901de4498e6b022101be249809102960fa2001ce19107639547358893052202344f281091462203400180e880a70cec4bf810e809b2b940a287b1041100ee5718ae50eb6))) (q (q (ReplayFast.packedGroup 6 0x2fc0208ae8817f174c10783c301ee02c421587c3088e148c56a40b1878603dc095408b82c605a425e405d82da05cc25e404995e606d429c800315cd00ae0028ae9084e0044399825502322bc2011c02b00622bcc0028023122e0ddc2198ae880472b9c011847f00622bcc002800312621504496402b804611fc0188af3013e2bbc50d8ae7000600ac2c287530e9a0ea4058402b80622bcc573800315de2bac01580b08047008c573403582ce05c4130402b800a00c457987948047008c015803115e6027c002803515de023c48b809f000a00ac02e8049006a2bbc018866515e6000c068402380622bcc001802b000a2bac22280bf01160ef4011408b95d6036c040807b03362bc408c824f0115036e0188af300a609a43e08add0ba608d449687db15e2046421888850a2902fe57780b1122e2bb45378388816302c457989a9000a1d1456e85910be22bb42998b11084629a2058c37706c22062047c74515ba0884576403580622bcc0028a1b135216f401a405d80622bcc04f80050e8a2b7468a8ae303b2066c0478917124a248c576852f010e28a4594805c811f2b8c0188af3000a023c5718449050209a425883cd01be098a047caef143626a4190858502ae02c2024c03115e6000c00287c11a2e34543dc837706c20ef41df83b507722bb4267859115de01240ec84b10335012633280bf09621cb2015c03115e61f0468b8d150f722b9c001802b0cca01244d48aef011e0ddc06d8361077a0efc1da83b915da133c25880bf0e59036e57881af01b5023e0188af3005601244d48aef15ce199400181b1035e0014047891701a21e4457540db849e0952068c7c11a2e34543dc832915e2067c4ee80bf0e5a12c42c08573078e2a2c20a40bf932e2052047c74515ba2bb40438b28809300c45798ae7000606d4002855712322a545768533010e108c1cb83ad0f5500ae0188af315ce000c0d881af036a027c0028ae300562b8c140803115e600144ee89a915e22bbc22481d9033612c42b983bd079a1604047842b03c500ae2ab8a950be62bb449289230ff614bc57580490b0a21ac01540a18006028205cc7db000617ba058c26906fd02861e585ee813f00144748ae881332bcc2f8800315cd024e69d80be80db0de456880e30c8100d6134892d04b22b943af80c8806302c405c875106e60284641883f000a002469d822703662ba47028427039600045758e19009603445778ee505e616f450d8a6d0192027c68283c3012616c45788efd14920ba40368443154e038450c837b1caa2b9c6a7803506060eac1e484710f7633cc7178e7f1cd61b344cf833b013200c2068c84915e1032e22085b0819328bc0258a0c81730dcc05c40bf87d2006403740b995d2001405888f101722bbc05f82ef05c62bac5728a2f05e616ca05fc005084e104205cc84915e102c6574800506e62c5a050c76715d1027e143884d06b5025e2158636812334ec6818cf304522b942f088090f761c8455385db007a0a746bd8c850b3206da041c807052101ce579800314c9019e0338af280e32a9c0284067800617da02ec6ed15dd014e0048004807f20a446481e4805f08545728d030bc2036a011caeb15e2093c4a18a748007000c57580050a7a2ba2001cae90006395c54f8e6b15da117c07e80050012075c57785bd1af634ec6798229044e13ec017807306c2108c15589a9143616140ab87470046320c10a8aa70bb6051c5788d05133e014c3648ee501923bf402e8f111e26137427d8a9f005e000c5768361000a108c00482ab00e6075c5778a1b13523bf40648d3b01fa395c77285bd1af633cc2c281570e8e008c64182151a0a267c1148227154e051c2ed845f1cd6381474a89d30f66386419d89e5007e0244188866110e228c404e8355019601a202ece9505220242029c09f0f76353a01fc5db1c3220ec115897f137e29ca011c361000a108c043826915e20a042248aa3117628a42798afb11aa04a403882c50971000e039802f01fa00140648af1173e2ba402e8aef00ce020c5788003000a00bc08c8b9f019203f4039805d15d233cc54f8e6b09f624cc01f8e95045200140048d3b044e102c51a8af1023224cc6a787bd0252320c10a87bb13d601541348897024201ec0fc85690ba6059472a82a706ea0bb448a80a30996008c1ff84271dfa025c53a8e1915e20d7428987b5097212241d78ee71c0a39fc0294097812e39fc1f983ab102d025e0048d3b0452089c51a87bd190608543dd89eb05de1d14773809105222b444038d7b09c21d4444280e1133e0a5418383051a0a1e3c4fe849e8107001457484270785019e571803f1176025a02ec9a900b9014e41d80528047008c00f81970459017639a82a1123e0122001c005009600145748e050002019c0048003036209a405c802f153e13ec03a805d006a07ec25884891dce23cc69d8d4f19e600fc64182150f7608a41138aa70a8e0dd430d8083084e01cc07e80c91cd629e45178d05133e02643d98e95082e0eac0c48e5500a6274c70c883a80cf00140048003036209a405c802f153e13ec03a8ae900ba00d40fd84b109123b9c4798d3b1a9e33cc01f8c83042a1eec1148227154e151c0418af107fe01cc07e80c91cd63bf417782e3060629e470c8e05055e28bc00086cd1caa34144cf8099107625fc74a809080bb) (ReplayFast.packedGroup 6 0xd54044800515e214cc23f8ae900ce2bbc05382a7040a09a4573810b002a00fc08f808100460cd44a9806b00e6035c41789408113042c00280e515ca2bc45738017006603dc001808b010611fc574806715de0a9c1028e0500023b9c0048d3b04d2005401f8aad023e02240408e55004618bc4a9806b0d4a050406f80d7134238646428e951af639ac368803d005e03fa085c00508922ba421382ed08250096002826915ce0a1c4418b2308ba00944a0405995d20014140810b11760056002844904aa016400a841a8217001413481af029e098a081c2a700b1029e0028439014d039600288e915d1016600288290092079202bc05900ae2c1c4494017800a27045764013800a004c00b81af01c900ce0818aed006504262b28780817f001413480be820b2bc41ff8efd06aa05144bf80388207040c0318032817f010405f410386ee0c24574410191d20012053c5690c6d001e0038291008901be69d80a700dd00c601883da80eb00c403a40a58062029206dc03101b5008e0188022812300c40484033806200ca05cc0310171028601880a080bb00c402e40538062014a015c0310055000e018800280d300c403440d78062035a04dc0310135038e01880e2815300c405440ff8062045201cc031007103f60188108805b00c4016407f806201fa023c031008d010e018804281bf00c406f40fb80621cfa042c0310109037601880dc81f300c43f140f780621642070c03112dd034601880d0819b00c406640bf806202fa05dc031103502ce01880b2816300c405840ab806202aa04fc031013d02b60188b18813300c404c40938062024a047c031011d02760188384811700c4045407d806201f2046c031146d020e01885f280f300c403c4077806201da030c08d01c1002e69d800b1cd600f405682d112f60cec03082fb0105011605d817d15d9006669d88e30032011202fc83f044e19f455340519cd6017c4498e7312d201444f081f50215017e69d809d00bd03d6548815e81e7238c04640f19326267407f40e19cae2bb422f815e80c7018c577800503ae2ba2031cae900c62bac4ea8aec80c7018c5728031000a0384077804115d103be002892c80c700c403e8a1b0e8e032457680ef000a018c57540ef94de2baa063c07b018d016e02d8ae881db005448a406b80d62b82033c06700090326064800481d706f407a403f801200fa06bc09f01ad01ce20e807280a70f6c0294085800615b2037c06f0109039e0738ae681b7000c06d402f99e600ba072c94d14a1036e06d856c80130024002409181222bca011c02315e500ce0198af2817302e457940a181422bca015c02b15e5000e0018af281af035c579409b81362bca071c40515e5011e0238af28087010c57940e18b7a2bca06fc1e115e503763ae8af281b7258c57940d18c022bca066c4ef15e502fe49c8af281670c9c57940b18afe2bca055c3cb15e502964d98af2813f2ec4579409994fe2bca049ca5d15e5023e3ee8af281171f84579407d93522bca03ccab515e501de55c8af280eb26d45794073887e0fac07d406b884e0332033c0eb01da0df2032c7470631017e449809280bb2854579405395e626a403940519a7602aa01dcd0304522024572809d005e168435c8c84806b25f407940338066014c01a8efd15e20ddc48b800515d615e448e891f15ca085c5178403098600ec6bd80091a761c841348e951cd602cc2bf8ae91c0a2bbc773867b00820ffc5718c8304ba016c3098a49007a0a1c72a8cf302a22a9c0288b2f005e0514548803880a7001429e8ae8809301ec350403b800a00ec29e8ae880772af40028ae506ee2bac2bc8769136a2ba433d85b1088200ea01ac033000a02cc5d4891f123a0ddc01a8abd045e0124575857915d219ec581842715c601f44998ae700ce01dc4da89bc8093001429e8ae8806b0014496804115d100ce1bb8005162e2ba2010c02115d100ae55e8a5080430014020802100622bca010c00500422af449685e115c9008601085e115c9008e0898af08043027c002826900622bcc011802115de286c4d48033013e00c4579802115de26a450d80050e8a2b7468b803500622bcc57789a9143600ac2c2807915d100d6576808708460d3c1b08399151a0acc19187650b0a2824575844513b500ce0cd872d010200cc002808115e62bbc4d48a1b0e8a2b7468b8423069e0d8454681ad0eca16145048aeb088a2642019caed150601240158a3f013208042c28af106ee017c03583d715d500ae57987530e9a25142c88ae680432bc408c8021006a0afc264803307ce00ac574403380420bbc578809f000a023c0188d171a2a067c4ee80330b0215cc57e8569012e142c5744035833601d44998ae88067001413484b108fe012453c8527020605b40b1826280570ab41a8402180a62bc400282691a2e34540cf89dd15ba02fc5788005011e00c468a8d17033e2774010804908fe12c42c085730161008657884c9057e00141348d15004211fc02e808b04c5008601081d50f8e00ac575809f000a008c0478cf31a2a112c0298af1023200c4579800504d234ec5748e05084e00d40028ae9084e3814225803115e621ac50d80a515ce353c019800304aa14e420b87db1af6019201ac5850ea2055c3a9874d1af600d44a28ae71a9e07142c8825500ca105a05fc19b0102)) (q (ReplayFast.packedGroup 6 0x24572888f0026018c0018033000e02ec04c80fb084e1d1c1e182ef05c62bac3098a2f01e20422004cae9000a004c0318ae7000600cc00380bb011a2bbc57881190012004412a89d280130014009806315ce000c0198007017602345788533001202fc041847f12123a545778119054e3b9c69d8001190620fc1138ae31a9e2bac70c809b18de017c679821501d20034002800115c62b9c0018033000e020c00980630136109c13480db0ea2002c102865f06be24fa005c00515ce000c0198007010601d4052800115c609a402781d100160172006cd7b0bb601b403889b9001e3814449400b806e080c0114007800a002c573809d036a004c0038aef01de2b94045804680172bac29e8e030015001e0038ae9054e2bc2003c00515ce023c0458013002a013c00680071cd602746bd81b500c6002469d8001190620fc1138d4f01ce2b8c01982690006005c07c801901de00ac03b825d15ca340c4838af10ebe3a54143803d005e184c5178adb07fe1dfc452804d008e015477e80cd0fea3b9c702805b1ace226472a80b5007100660028013001a00540038e6b002e00645728ae7013a06d4496401995ce023c045804f00c9005e0028ae7011e022c027809d1af606d403180091a760004641883f044e09a403e8093015a2bc4773820303ca047c08c816515ca241c72a8a2f15b6051c06e85db005e3a5401a86c91c0a03fa005c00515d6111470d800715ce02746bd81b50026018c0048d3b0002320c41f82270042353c07785b51a06241c74a8e5519e600f4062802f15b60a444cf8efd001602540288a31002d00565758ae9000a14f2006c00506ea0064002800115ce02740da80ef002a1d1c571888f001a0dd407680a300f6022c0478269009e184c5178ae90a7a16c406582e70b821e0437580ce80332bac51e8ae8802b001457381b515ca02744964007800a3a54003853d15d1003e0028af102320a9c2138269001e00142138af107fe3bf4031801d08960ab447180f313ca01fc518804507d23954043856b0bbd001e0028ae7011e022c0098aeb009e000457189971c32018c2e5809d1af606d40048d3b190620fc11382690042353c12e892d050e2b946818907026602bc38f8747166228bc3dd8adb00e231bc3e386eb01d6176c2868af5069638144dc80290926395402b800714620b74058802c802700144748ae88003001400089c115d90006002800115d62ba4412400195d200140098e9500f201dc0128ae515ce00c46bd8d4f001234ec0008a3508321c843de85db04921d1c51782690042209400a8e190c3a006c05b820311be184441489410bca0a1c13a82850cce1e9400c8005084e0bac08d4019808e38145778ee719e620ec09080190076059410888931caa03cc47183e913ca0114518802c803700142138013004a2b940198ae70006006c04680bb036a022c015804709fe046a00dc0050012000451a8d4f1a76009439087bd15ca2b9c08680311af6176c20c82490026209430e8e19041605143a38a2f15de00640808e0515e23bf441d801b000a109c02080490786009c015401b800a000457784cb0036007c11c81211dce3a54019826915ce000c48485330ad6158c05d8e55036a023c04580ab0056097402780cd04ea0a1424f835901a225fc4638e6b0071004e0128ae50e8e00040198ae701ee2ba40218ae9004a2b9451788df00962b9c01980f715de02f457488df004a2b9451780b7016600240008d3b021a00c46bd8e0502423b9c010847f0b562bc42658ab3093e14cc159803f15ce00cc07b8aef15d22bc410180310026040a01fccf300763a5401f404b820229e2021c04308fe02940508af10a662422021caef145e00cc57380030106038418e808f01162bc429985af08ca2aca01fc009146a353c69d87210f7a176c72a841904921ecc105814501ea2a4401980ff13ca39ac07e8329146218b40698044806300040198ae700a600c404280b915de2bc423f85330242132c19a8ae8804b00040198ae7004a03dc5778121007e021405c8af108fe14cc265833515d100fe002803f0362012201fc005050200fc4ab8afb11762ba201fc00506e22ba41748232804b0014018804314c6255c00a8ae88047031c0f2400195d20014000882515d5006600285690a16025a00bc2dd00d10056002837105d22c0a000c0e5002a027c02c8ae50e8e032400280e5002a01645728ae9104a38647028001084e1d1c573810d1d2a00c45788a2f002e00241348d4f098627a450d8aef1dce02443d9883b0032321431a861301b227e43418041078639541ba825d005624cc013810501aa047c2d38e6b00d6214406f84830789006600280e5002a016457488251c3238146a7800915ce024441d80010f6633cc50d8ee71d2a00c46bd8d031a7600bc4cf8893003201844f2802d146201144fc8e5500dd005602c80e515ca1d1c00a80c3018202942d74015800a00fc02c8ae501ca2ba43a38ae7021a005c01980f71dce2bbc5788a2f001234ec1348d4f009611241538a7913fa02cc03a80ad04060054083811f0122008c192806b004a2dd406b887704ee32146bd869d0d4a3a5401780a906520cac299862e807f001402c8ae501ca2ba43a38ae7002e00cc07b8aef15e2000c05b808b0142020c299847f0096112415380e3098600d4033802504ee) (ReplayFast.packedGroup 0 0x15d20014573800115c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004001000000020000000000004000000088000000860100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004001000000020000000000004000000088000000860100004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004001000000020000000000004000000088000000860100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 54, 59, 87, 91, 122, 173, 204, 218, 230, 235] 0x84004001000000020000000000004000000088000000860100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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

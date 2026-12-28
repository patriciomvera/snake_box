import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b43582d) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xdc5b1360)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023f460881)) (.fork (leaf 0x20220430841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf55e3258)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21d432855) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe6dc638a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1378be)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba1540e815)) (.fork (leaf 0x15e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x136e664ca)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x113e2043e)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc6d8623e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e43b869) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xeddd4254)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121e3c272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b264)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xda1942682d) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc357f23c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe9dcc252)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1408d0)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13466127c)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf15db256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x125643484)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xba15426845)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x133836)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd95ab248)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14167b284)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b43582d) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b3364)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e440879)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf7de825a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xea1942a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe7dc838e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738e3)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x103e00260)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x137e684ce)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c436831) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x114e22442)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfedf625e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc8589310)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13365f27c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021e43a839) (leaf 0x14b866))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b826)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb8569236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x124898)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13e675282)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131ed)) (.fork (leaf 0xe21bc3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf025c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc4d82302)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11fe38270)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d416825)) (.fork (leaf 0x14224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x106e06262)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ae6e4da)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1478de))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe5dc4250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x117e2826c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1308b0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f84e)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12c8a8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13b846)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xee19c2b847)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdb5af24a)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c72869)) (.fork (leaf 0xda1ac3282d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb2362)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf61cc35863)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x5)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12d82a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12a64d276)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe75c738c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c728e3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcf597242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0x15626c45883) (leaf 0x151872))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12f8ae)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc758730c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021e43b839) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x16626c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1418d2)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdfdb824c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2bc4f88f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc3d802fe)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeadce252)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13a66d4d8)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc39853) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcb58f240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d875) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x126645274)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbe15c27847)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x12581a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14267d284)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x144858))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12689c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc4087f)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619430)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x4e01c)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10915d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x131832)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd159b244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1386694d0)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x115623444)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x120890)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124e42274)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1722dc1c837)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ae0e264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd85a9248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13f677282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23bc678af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe0dba24c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11361f26a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfc5f13e0)) (leaf 0x3783f0600bd1742d05603c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11f88e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13065927a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb5563234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1398c2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1328b4)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b66f4dc)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe65c5388)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x118e2a26c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcd593242)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13666527e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf45e1258)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128649276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdbdb035e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1438d6)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1ac3284d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x20238440861)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c460881)) (.fork (leaf 0x12622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129e4c276)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21d432835) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe75c7250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xced96242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11462126a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12f82e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc758723e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xee5d5254)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb6d66234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12263d272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xde19c17827)) (.fork (leaf 0x1a625c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b414)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x141852)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b42682d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b736c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345688d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc357f2fc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea5cd252)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x105e04262)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a66d280)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe45c1380)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19222424809)) (.fork (leaf 0x19a2344580d) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1346614c0)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125e44274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xea1942a845)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd9dac248)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x146685508))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12681c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023f44087d)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x110619268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x87)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf85e925a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12be50278)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc33857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x103e003fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13866927e)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x114a27)) (.fork (leaf 0x1021c428831) (leaf 0x14685c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11562326a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x19a2444688b) (leaf 0x152874))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfedf63ea)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120810)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f4bc)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12b8a6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb8d6a236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x13a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d418)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd7da8248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13ee76282)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b9370)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1358ba)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfbdf03de)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11f80e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12fe5827a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x139842)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b66f280)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe65c5250)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x101dfc260)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x121892)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13f8ce)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf3de0258)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b8c6)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xa213c2684b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb024a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43584d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdd5b324a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c440871)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf75e725a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe7dc8250)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x137e6827e)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021c436869) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe2dbe37a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x17e2dc578a7)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfe5f525e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc7d8830e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021e43a859) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a62cc49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c416)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10e1ed)) (.fork (leaf 0xe21bc3582f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc4581300)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13d8ca)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xee19c2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11a804)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14227c1081f)) (.fork (leaf 0x16224447889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x106605262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13ae6e280)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e61ec39833) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1288a0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11762744c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x130830)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcbd9031e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12c828)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x126e46274)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde19c27847)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xe21b42682d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e88d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x5702e)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf95eb25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc2d7e23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd1d9c244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x140850)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe3dc037e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13683c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xff5f73ec)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x133e604be)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10ae0e41a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x1428d4)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14227c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2026a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x640a813024043084)) (.fork (leaf 0x15623445883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf225c)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc658523e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10a177) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb5d64234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12163b272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x108e0a264)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe6dc6250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x13783e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcdd94242)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x136e6627e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf4de2258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128e4a276)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x144e82286)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x624447451b801221ac40f885710f9144639689370e61143e44b8841128620f2286c7c30f8a0f42285c73d0e6e0f6a284c79d0f46228a283c2b9079913f62e587c50b5913ee44786151252184227bc0f501ee0f5a199c8010fc50cc61998331079913d6397889289df0c0418383d689d7336c675447d88fa2d9a273c47d16c9139623e8b6289c711f45b0443388662a0a270c433150113762198a7e89b710cc53e44d9886629ea21cc43914e9135e21c8a7289ab10e453844c5887229ba25ec43914d911362268a56896f113452a44b5889a294a252c44d14a1128e2268a4e8943002c523449f88ee27c224ec47713dd126e23b89ec893311dc4f5449788c2273a233c467137d125623389bc88d311a44d8447988d226ba220c9a108f211044c9449388f2263a248c8870b75023e444808e891f1dfc49e8782891b223c30a89190c25122e298886f0d1912262e28612890f224c20d829d05e512162c985951145120e36388010fc9120636388010de511fe5bc8b7b053f1b7c14f889288fb2d6c0008b5c88d71d243a688a288cb061c447425d84ae097444785cf0cd1118e1ef876900ea01ba040c9c701022722226ca4b07c2293221cca690ba229aa21bca5911ba296a219ca7707d629e2218ca37146a235450640df81be2882005c00b14622884219800b08ea11dc518843113c227c4501800b08ee118451884311466286450d8a0d13fe27bc23e89de886727d446989f6886328844eb88c913b1002e23f843708ee27cc23a89e508d6275423389c508ca10cc21c844d08c610c40058ce919ce2552005c00b12c510c6218897088c7118c4bd444d889a262221cc439133110ce21989a888cb11944db443788ee11d4230846708d2281c50489f713e227844f189d913a226fc4d88481088210dc4c88993131a2604151897e890326842b4899c88ff11dc23a8461143a287c506847b140627c44f1847d939e271c46189c888f728344fa88d113ed11e623c897d07ba25fa23cc437130111de4f383e713d111d6230846b13a5118623a847708c2110421b89a3134a26744c88993131a2604150897e88ef11a44d9447588ce2702235c46b08d211944da446b88ce270a234c9ab000626b2233c9b907be26ea232c43308c2269a219c4390866265a21cc44d0872261a226c463089a25e2231c46308ca339c672895288cb002c4b04463886225ba230c43308822652219c4390866261221cc44d087225da226c44d08c23394671895088c3002c4af444d886225b2220c433086e260a219c439086625d221cc4390882338c670894e8883002c4ae4439886225aa21bc43312e610dc21c8cdf19ba252a21cc00b12b110de2188966886710cc21b8ce119be253221bc00b12b510ce4b4843191122592005c88512ad0026004890d001510ae004890b001510a600489090015109e004890700150fe600489030015001e00488ef0015001600288b3000d0fae00288b1000d0f9e00288af000d000e00288ad000d000600088ab00050f8600088a900050f7e00088a700050f7600088a500050f6e4458887113d0f5e444888511390f46443888b11350f36442888911310f2e005888300110f26005888100110f1e005887f00110eee43c800a875b21dc00543ab8f66002a1d2c6f1000d0e8e377800687431bb4003439f8dd6001a1cdc6e9000d0e463738006871b1b94003438b8d7e000a1c0c6bd00050df635d800286af1adc005431f8bba001a176c5db000d0b7e2eb800685bb175400342d78ba6001a169c5ab00050b462d48002859f142400342cb8a0e001a164c4e700050b1e2728002858b138c00142bd89ba001a158c4db000d0abe26c8006855b135400342ab894a000a154c4a300050a9e2508002854b127c00142a3893a000a150c49b00050a160038499000909f60038497000909de0038495000909d60038493000909ce0038491000909c6003848f000909be001848d000109b6001848b000109ae0018489000109a600184870001099600184850001098e00184830001098600484810015097e004847f001508f6004847b001508de23c800883f311dc00441ef88ea00220e9c46b001107262328008834f118c0044183885600220bec429001105e6213800882b70e940044159873e00220abc2ad00090556155800482a70aa40024151854e00120a7c2a500090536151800482970a84002414984ea00020a3c273000105161388000826709bc000411f84da000208dc26b000104661348000822f0994004411584c60022089c2610011040612f800881ff056c00240f182ae0012076c155000903a60a9800481cf054400240e5829a0012061c14b000902fe0a480048177046c00040a3822e0002050c1150001027e0898000813b028c002409b8142001204cc09f0009025e04e8004812b026c0024093812e0012036c095000901ae049800480d301b4000406580d60002031c06900010186032800480bf018c002405d80c2001202dc05f0009016602e800480af016c002405580b20012029c057000900f602a8004804f014c0024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe9a2f0c3eb0bc11fd61ef806e85c30b8444845ad87ba00a20c5c18b111d05761f5815c80cf000c03343fb87f62252133c3e10b59001e003826685eb0bd444942e985d22242173c2e711210b8e17188908e1f1c3c44847118e2222423eec42b10f51c5638a889085fb0bf444942f385e6224a3edc841112d1f5e004887c8fab20e444b47af9086225a274c83f112d12d641d889688d30f7c27440ad896a02b451f8a41146e28d421880fd144228945088469093727d429989f6815b126c51087d50f5e02b42348a1313f212643938081092a11e43b78493131622e44c647d5893628843d78a0d142211a4056c9f5015a27da3e7c2bf05820f323e6c89710ba18f438147c38efa24ec3c147b3956e187455c43b187620f32253c3dd0df213342534489911e186424442dd911e13ec16e861b07b51dbe3b7899e8937126c51447538ea632c23d8c753195d1ebe24d8a2a810302044e547278e4e276a3d6c891006e0184171460f8c1e223a389c71311211e8e0f188df03cd1e865e7830917a119d65828675160d1dce6068773181d19ee582867b160d1e763c986a90efe1bf41e8479b8e2e00ea3ccc89105c20544171479785861dfa3c8c62303660f6c00283d68f172d043598b3e8ee32c4c58288ed160d1cfe5e7873f17a1158e282808b0ccd0b9617288908943034c46680d0893b1e443c68891056a0b8224bc00106521842211c423104a224a23dc89105d222dc172418d831a223a23bc0db116e035a23ac5030aa911862588710889b140c2ba4439911e173c3064437826209140b642f985f2224a0a4c3dd094d02ee05d8149079910ce1b483651141037e5e7831917a102de3c0893f0ef9002e21b8771086610e42338a67089a127424b800b08c211d423b8a47146a29244fa847b01be27d451a89c7016d037e4e789e301be27dc51b856313b1037e4f889df13de281450c80df1459125e24b89ff094210c450a449d894210c424e8a19145e002c5244771950a2a3a21bcaa1153e1dc421b8a908ee3119c53184d709c212de5428a8c88cf12dc3b8849b145e119c24e8a1a8ee3291424d8a291442290c51b88d71469126e2338a17142a11ec234c44113f5119e22084971401110624d87710f16119c234876f08811e2e04089cc8ee31c9c4ee476f8ede266c269899c8edf224c3b7899d09a2266a3b7c88f133a01444cd476d969a001c5a74769970e00145c4475b972a0b0c5cb4759986e0e5c61c47558eaa323c4088c8c8eab22446468413191d1d4e656843f19551d46665842b1999127e669800919a9127624b8a05093e1c9c23a89e0892f12743a88081092d1d4639389de8e9b15941e886ff0ef91d262e786a50cdd1cc6447819700861472397cb05043a2c1a395c8970b2a159441c472793ae14144ec45678b9e1a942b3472580ee01ba390c32904fe0d3238fc6fd0b29062644886fd0f2612bc3884187912e210442187650b29030e4478187018606221e2c3af05020f12327c897109a18bc4204611852e0afc13c44f189e2193a28ac515095a129a192c3250e7e22421f2cc7507ca31da193c1b511410b76447860d05ba184218ec327063a0f5a38ec08707ad1c0e44b883912822102379c40b02dd1bc602582f2887f213c21f88968ddf15e416586ed8b0a0f6a0ddc1b903760f32375c84b0f6e210a203c3ff080e2282374c8c503c91b9e094819302e51b96103812903cd1b8e01c80dc8dc313dc1eb803501b91b7e222820b03c50c6e44883ff06360ba236ec207037204840f343b9815e02c41e643b787720edc1e646cf8a820d941b480f102e61b36200840911411b26449839705f91b163a3875107b50b0e44a87030586224a165c579059615d235fc4ef05c51af610483d68d7701fc06946b998ea201463b460d8c1a223a2a1c2570a851ade44788930bb610842d882f3030e053406183d68acb1d9c2b246b58df60f42354c7650d510df6448837d0d531bec3bf451f8a3e1d9c3bf46a18cfa19dc451438188360e0234cc8e103151a3e34088a285ef0bdc44945d58f561752330cabd15a518c6582820d160d0e0614e82fe86fb22441be83810e2118a635784ff0c82167a2cec8550b391856447818f11c61472309c7f3126e1fda305c5b30b59175635a85d48c1332742138c9e8bbb1e4c2ee45fb8dee1e122fccc0d06da303a2fbcc7518ee201c40483da8beb2fb45fc45f398860fe462245d9996e17622efc6d307b5177628c86f70f0a16264a185888bb7224c21082f6885310a466045d9885232fa2ebc7ff0ffa228a1cbc7b1072e224a2a6c5e30b9615322eac86b10f9174e2bd89150af9144e28984e88b8b149443787828b7f16c444a45bb869223cc1a545b1911e108428e45ab91221c4449c870e885332ec2148cbc8b531abc2cf45a78f2616222d2c4730f261bdc2c445a38c8a190c1e845a18a1a20e22cfc85d0b9e199a2cec85911451656320863f07a1063e0c7888e8b2719c449886688b1314642c3c7a90f0115de306892d0c1d15b639c873b114515a6364884b0fc1159e31e885d0ccd15963b283d085f70bec449455f8c7a225a2aec257046910ee21d88968ab70ea41fd4559856e0acc1e64557911e050c20e84648a0f0aec283455590be199a2a6c3e10c6a16c42d64547836e08d22a1c8eb046915061b5836707ad14e62f184fc8a3b) (ReplayFast.packedGroup 6 0x10c6220843108f1259601d84bb01a513ae0848006810313ac01d808092c72f5c4b0cbad1785189e55b86271571257e06b805701a5257603d836b0b75066e55b819b15710dd66068375181d236e1eb889b0066236a4adc68307b5256655b86231571255e57c895595ba2b924a9c12f03bd25465828683160d253e08483d685bf19b416f8666929b13242ba494b837e07041e64941956e187c55c493f96d21b2c5b5493d98560e24616493992261c5a49bca37146a24b6083810d07ad24ae13383d0923f301460b407180e21fd248ecb6905162daa48cc6c70e29245e6308c6d18f5150e11f8542922b096445049118bc6179c1e8490f95ca2be2176c7e105da1fa2255c4ab029124362bf891d0af1242e44884bb101e1c42484c69511dd241e34888d50d19240e448840b00720b8247dc3d111ba05222e1c66f0cda170c27c850a91f3171c33748f78a0a02242ba48f38d2223be2f2868c91b705bc46d81748cfb0a1c1b3834c8cef142c33e867691d7044408788a091c713e42c1858091c3223c411843891bf12bc0a448dd8bde17b41e848d78a0a02342ba48d58bd617a41e848d389620522468c13f100d23362f4860a8e670f6c28586d30e6523263f383a30fc1231e36186c0918719c4495866c88b7114422d87d4917706740d185409173200445bc80307b522ce0cb80370f8922c6462834a8d33223c34c851c915f10f421f84b487630ebc1d846bb848a1aea456c27f04f122ae14d8278915304ac0b948a78b76227c0b948a5850209e244fc193032e150244ec13d100d226e0c9819707ad1c2e03f834488232244144841105c11c26384870b0fc12266122812302d9223601785ac911714a423447bf922200ec1c2807f01a51e563df87c107a119de2b686770a151b5e3df86d70d81071e0e3812303bd0e161c287951121222610d81dc8e8f1d1c184889081ab036c46080d4910f100c15a83fa910b041c03d80d689bb314c61784dc9107304460f488197e2300a43fcbf117fd20ae5e98be690332ea45df44c597522f1224ac49509891e465858b1e8edf2c2c592476d89b22bd23b4cae115e91d6e5708afa8947128c56941cb83962aba3aaca95155d1d4e0e58aa88ea32a5455447278ab21dbc586455989b21db457b44d989b21da457144d989461d6c56a44a387be1d5455f43df8396136455541cb897a128c54b4029801e00341ee804b0ab200a2037c3df015e01d40e5806e8b7b187c0d5879089af20ac2de439d90562062048c39d0121110622084d688f3110451284790ea228f225ec441097a1c9c51346098c121d4a3c5c78b0ea521f66388c8090f731cc63f487998e231fa43bcc5918cd21d662c8c6490d3309c27248639812306a42ccc0b183121566048c18909f2fb45fd484397962f7a420cbcd17bd20fe5e58be0907b2f345f0483988fe2ed223ecb2b08f920be596847c905b2c0c58b482996022c5a413cb031631209656d8aec8017002c56544e180162b2226bca250979110626b844113f9135e4fc8a12893f330c24f44b79986331a056c0ad1565124e0568ab0801702b40058ab488cf124c54c40ad904a12dc27084d7015a119c532482589262a7240fc4931535127e662849e885332e4214475399521d4a3d8cca70f61182664586088f17322430444e7990e139a3accc8509cd139661a84e489c730cc27145f3986217cc3ac8c3c8be717cc624447f96ee11fa26dcb7509b513565b984d4898b2dbc262447d967a11f2252cb3b0949126659c8498892b2cd424a476f95e61db656f876995a21d6e55d8755954e13662518a92897b28ec23c44a38ea21d5426c84bd14ba28e42514755950a2a1a3a8ca230e4f27e45074081931a0202275c98b0101127e275849f0ea2334224fc49f19b113ae27587270ea2333a393c49f19ad18263048c9b0eaa324a304c6091945139e2738c990eaa3242273c609194113962728759188113962f98c4c89c7138c3ac8c3e89c717cc62544dd89ba1d6461d44dd8be6311a23fc4dd09c611fc5c244e38ed22e4a26ec75b1741136e26d84dd08fe2e0a26ec7691721136e3ad8b9e89ab135426d847f1701136e3b48b8e89ab1d6c5ce44c5898a135423f8b7e89ab1da45c644c58eb62e6a23ec47d098a1e2c5a544c58eda2d62252c4e7094a1e2c5a444a58eda2d5a24cc4e509321e2c5a344998eda2d5224ac4e3092a1e2c5a244958eda2d4a249c49309ba02b453084d489272a14545447988f2136c26284a514bd11e65428a88810312643938081092a11e4249876e903b32542118c968b6b1f042da863504cd137e0018623090a130c26f411d87c204f408e407387be01cc037461180021842374c20702521ba4372451587ba1452305c3e10c15206e1ef808b00dd1bae37588968bab0f7c03a832d00dd151e00485d48a270f7c289425d84a6097229cc23b0a8d1206002848089fb225c42687bf107510b61f084fc884f0f8429c44198c3e06ac51b8a350b221e4408343e38832109c1f1830d08591c961af88f906c102ce05983df01120cb40e08724902f0d8c463835c90131dfc49187868f8b05bc46c81708a9b1f142a640a587ce0292360c0010d81146e3d3851a811f14140474279800209e23dac3f90f691c6638c88908e2f1c5c44845118a22224a399c73311251cb63968892900f0f8408e43a787f2))) (q (ReplayFast.packedGroup 6 0x29061d983b5079928fe31984b4947b212c44b4a3b8a4a28e6352863d121125be1d9896e89c7308c2714a33809a16b2467c23b03c5036606c88cf01a1207e40f8874939302a44b9431386260c8445044d187be128c330819b1545014602884d1111d1e3e3c7878280d701ac04981e288ef01e423b4969982617ce4e48c210be5026e04f82028133026404e81e2812b025404d81e28c37186c4b44a318d4e1a32517c63b0c720f42192c01f003a24da190cbcf064a2f42189cbd1179e0c4c19088ff91261cfc4484883979e23fc5e8431786260c5c4504325864a0c5c44944dd910613724f6c9ed0d6b1bf435a472d91261ea4267872c9423284444749f78f5215d2493c66d124e19aa293c4bf0b2e15f207ec0fd0a4e27dc2188a21015503f6506853313ee03f20abc15707ad28b6578867515f22c3a515c49b0b4a28a650680fc931719ac48d866e922f20e45938843094a17d426d88551762207c5e3887517b621e45f5878b17ea10a4602898b182e176461187b109c61d644e38916924300cc0cb81768d7b1e1c490877c8aab081c35e45018a0219042aa47618eba1d841e84a27801a0aec0178a18944b00bc1704a238a62287a3b8cb150ee22bc457c47f78f6e22e43fb4a1f8ebe1e943e14a1d836e1b7a47ac89305f223d417b48a5852e0ca44524a1b84fe0baa50cc3cd077216b250bc4cd0bce12b40a4447988f225441ed43e987d22282253c5e7094d14562f38514942b048c0bb49f184662c6a478c23f02dd1eb64f8877c85cb224417288f105c506c602d805f01a106b60d681b11141029e05380a907991e663cc87ad07ad284e4e38c60942310842324a0f8d521dfc37e85a2941723c41a44a098a6e14d41e84a07850e2302502c3850f1a0d22501c1310fbd1b2e1af88f506b90a2e14586cb112123061a688c1068d28061c1807f0691176e02785da92530e143bf47f9853e0a743f9c7f912521fca4f5c88f13d627fe449888f008e108417b80610b6127f620589fc924b1f8c49287e8908b18f442e884493fb00e40b646bf91220ad435f49fb8a0a02342b34721872a1c824fcc12703bd1c8639083590a0a159a36dc6db0d8127ce20b843293e31c043a641098212090c06848bd911e062c45e818c93df048c12281de93db14943c9877e93d7013c35b49e991220e0c48149e78df6231a4ecc38313b1279618a88a093c706b40d88432864722441918383006a0b8a4f0c3850f1a0d124efc6c90a621f0a4eec07d0691276e29b856491632ee44498bd717b21cfc5d28818836721743ea41ab956e2ae40d581b307ad1c861ca808d06b11bb6194827f11621c822c1c5830dd92766448828908060b824ebc16d01ce05ba2bec579123615f2074c1df01d2078a4eac89105060ba24e9c4cf0af103e607c80fb114104de0908137100d2746194829b115923ce35588f289a7022c2ea405180a2134c44949cf813602540ee45a1912e21742d040fd886212f407e8a20939b14b42f589b78996234a49fc93f0685263603f89b7089224fe4808344927b1ea4298877c90d30e141cb878688cf24fc552888f1522066c2338aad1581207e49e886889bb263449e84dc8be724f42f94727927e207a24ac91d0929135648e84d4810324fc04087271649136e48e84da9073247441c4493927e124a4e5c93f08cd072e040893f039502b649f80ac8edb24fc040876c8ab324fc04085588ea7020449f8752904b020449f8727163d128e49f808109450f7e49f808107bd12f649f8081097910c649f80810861136649f808109b22bea40ec00b10491e2e40e878a8c13207430444e7903a139a3acc81d0eb121de4c6887690eb263443a44e3927a138a272c93d185213924e4c98d18a9271e4c68c568283050440349c584a614e24e1c52b0ece1df202cc16d00b205ca377c27509861bba3bbc7770eea1eba4e0c23f02d926fe06c88b501ad26f60a983d6937700bc0694373960a086c583436f86de0dcc45049b991220c1c01a82e6936f01fc2248342936b225c31e885f0fa926ce42e85cf0cdd26c651b858b146926be45c87b70c2516e609885b903cd26b623987829357020449f83df0cc2128c3d98aa4935308fc11a49a793460b8a4d2c24501a5268e1818305114112a625f84a90291268644a840b07f5267e03c820903cd267601c83830d75266e0a1818c92a711244a9499984a208d24cbc7a1132b2f0c5d18bac932710a43d885d91315264627c866a931f0e5c3d482f289c3108444a400b927e1384005819b1545002e249800a931b313c3de8c50927f29640988a5a903b207444a491d923a24fc448498b9992127a4c4c52b09fe11a24c3c52f0992234a4c2c0b1047e00b406949838f662a424c0c02d080a0106097816c8057010401585ac92ff0dfc1c388a09153064c454495d870a20222a1c0ab0a8519f64ae867d07ad25f6282850306b925ee29784c9029103f651b80fd14690e7e1cf87f692f301343d4889292ef14ac29783d092eb012c4b9c02d0b5925c6015803f0b59144e27f851287431c4c1d0871092df0a6413c496d811601ba2bbc577111d01c60418070873f0e7c3f7458f8b1e163445149199122142c48c83da92d7224428583db0d8e1c6249cc9390e310c3e18783d692d318641ed495380fe254a4b3c5d10cdd11e6582867f160d11063d98aa50ea1) (q (ReplayFast.packedGroup 6 0x208c3698701099a13d2150c55507ae01f40f3413585420dac19787650722020c1c6896d05a204d431a42d191221d5c0de800500fe08ec1688895074a1e4c1c28333059229cc3d1898d024e155414083b912bd0cce11d807f12a61b941998541100204c43f4840d00b10e9644887190e2e103401d8913054e2702164c80112490a9e098812f06650a8603f838d0106224416888950eae0cbc1c881bd000a0a8444885bb07121c6438b840d0076244c09789c085430ccc400813104761fa4492840d138200cc32387f2826b22544d888910dfa0f743b2832f059206f400283b10542244415282a70e2e10143ba8511114a0e940928033026a201a150c8910dfa1d9419782a112ea2242150c405134a101437e8765065e1dd448b803b05420e9428849a58e2e2a4c15083a51126208c4d249b18c8e0cca09ac13507ad269636984f4922f1bf44bd48cb86c2232c1b147f38aaa079a168c765065e06f400282c30dee1bf444a88930aca18d41f082d1066611244b683af119e29fc1dc802b0aa90e960de823f12da27044a981250c6a0f74452439187220e943f9479b87062a5a39ac12902ed12f6093811c8747126c25e8a28871b0e341d187f28dab1ea439a46d193922f1a2fbc471112910ee228832b087a241421d4083996a173c1cf8823134a2a6c3f98083112a11c444b427589de08444d140fd88e22252041c39b181e1b545fe8391071a1b4414f863d0c7e18bc2ca81c507ba2c6c64188951776224c2e78af104ea09f42fb8c6901062b74566881d14d22f446418895177609d413e85f718d203f439380ad15b230743cd889504760e0c438847112621d5c54b8925153e1f8a3cdc89117461bf411d807f12ea21844a98ad718b61f8c3f48131081a05b40ef879b087a1e346528bef08e6245a041c9f5056a29dc201844907f60ec40598077065a1fd428280830d5e25dc26485930aea1b242778217136129de44a89250fc61fa4098840d14ed27d64fa8add159a207458d8a6917a22e8c54e8a29154208ec4a94aa190e211c44168c1d194a2fbc55049b1825a078225ec9b109792a8639380ad15b2316c492891710c22b5a54fc13113f92a7644884af0dfa1e4c38b4a9b84ea09f445c49758dfa25d254cc131025e1f8254bc28913192a56016816c952700ec01c8716950303dc54048df8a46237a547c36b010a1c9218ecbcf063a2f42546c499161e2c8a545c32907992a2613f894a925f03c41eb435986b224041ad491d925e1f5224cc91d0931125648e8494894b2474252482f923a20ba23ec91d08f924be49787ae950f0f5c2a0828306951e2628c87930f112a1621f87ae9507021c1ae428f86520a3c13c4a81806603522dac5c90b69245e48e8aeb104e2bf423e8955122d0f660a183d888b301442648464889f113c22c87da94ff15941f088a494fb1e044a187848bbb1ea42ee4a7b825e08e44a5807703bd29e644b886f0ebe1f5253bc039138129d628b86930d191dce3b98bfc92ab2c4c3b8867512a929ce22481de928b10fc42681de8a4313242904743979e1d0c5e847df881a100c3ef440d881a204444847f18fde25143f840df979e2f4406f830e94e300141ed48f390de18cc4794477812a11da537c07901b9288e20d83d883cb081c0f245e384ca09ac2f185b30b92299a31bc86f1445082e1058205114118d631a863707a118665e786c517a1178630c85e0884b224c212804f05e529b62e6826694d70cbc3ea491d9662091c59740ad923a02b44738aac815b02b456248e7956e2ae455288e7154529a65f2832f17c5148629088de94cf1e544954a65928a1f82531c43f10960d22169c5910b2e0f6a163c2c705a60f42217c43f085e1f6a0a0c1b9076a0502474c07f048a077c47481dc94c300ec122817494bf224438a87bf0e31297644b87b71261053e0a5814f0695296e3c68385140a054c1a24291852209e2255c6fd09551f9e1c18039094114b63f189350fcd14a6294852d07a129660cc81951141295e1eb855500fa295604a809900d60292430ca910eaa2b04561819b15461d423ebc8610fad292644784cf1491294e35982510cd9294628b868c949f304c60a877317fa21fa526c07f03bd292e2c1857e9493223c3578438918b079446281e6905b1d5c41641a580fa0f5a0cfc19f034a1502507c75f0f4a1df2500c2390dcd27fe5828217160d0d361a588c5069923b61cb87a50a821c92416c84b1261209e4168827160a2c1c57e88ed15e127ce19787c29263225c25a89310f5d271e2398894934f288424d84308e9f2f3c5e887a10e9e224243bc41f13e521d64488407134d1396272887689ab139443a449989321352249c493158924760568ac690ef271c43b44db938e318a23fc4db123a11fc5db49d189b62eca4e4c4db1761269621188948e671ccc44946b793fe1ada499c933141d22963e783cd07622292385c4490e15261e21f8a0092eb179c4c346ef84e61bba3b1c0a912e912ce25784b31349046608f811906720d8a36bc7630dad20ee44b884b0f6e20ea443c8871129223615d888c8f371e6c448496f857e25ba28ac04913910ae615c83b313a1129e264851487d312c425343e598ea31dc1f283e8875f0ebc19482810c2123461da88d08eab1c9c3aa4a4789d2291623988949487216c3d7485190a213a242fc85f09d1) (ReplayFast.packedGroup 6 0x11063aa8abd088223320d1c047060e23d20cec19d03460f5a3e6c4e9129212d23a1c8970f6e1f323a0cbb91126210c41f8bcf17a21d0c5e38741139211e4587cb0f094929c633f8a71077929ee4e48a7a962b083c0ae45af8b8216bc5334b0d81320f5a372c89710de1b92211c42311292c2e26581490a7e15f2581c019002e006c46d476d892a1db45814b098e7e2e92581c67505412bde202823915ed2c062388757112d2bee12289fc9057224c5dc873f10552bde097817295eb2544579c37313992bbe06f83e70c312bb6202812f13812b8e4498bbb0f422b2a570c871112d0106122804093ef133c4fb481d8f2a24c224fc479000618b2214c429093d1cb635588930dee14c43d4872d099e207256fc6750edd2b6e26782ca823b048c08e460d911e1aac3064ad993a22f1a567c0330f890ede567861886630edc198492b8a0a0d6221cc439111d202e2eb88a310161f92436c8dd12551f5e43687ab0fad2b5e206840b03112b5611c81de959b14141b047858a321e1221cc8dd07a21334352843887830f044fb4ac3946e0b4c51a4abb88621d4253dcbc7144f2f6c46f4a09887a01fc0f149f58c5629d22dac535141223742da491395ba2b943ad891283b709140ed89fc93a7301c60b41af956e06bc55c449595ba1564150896d092909d613a820f134522765828b070e5e22724e6cabb156d201663a880518ed26c600a800d14f5178e137863f0bc520be008800f144d11fe417847e88fb11f423f4839905e20e225bc47d107110a621484b6904b26c441248f393622fda46fc9b117e9124e24989f4815b02b44fa44a596521292466cac313a51b8e12386e2806f00dc44842d185a222423f4c7e9112d10ee21d88968a4317bc290482d8a6223ca34ec82d112d144e123869c815313b42894029815200a237cc6fd11bd0a3e13d828e8c731be44e644918c721eec2e688cc858f04c424842ab85560b1a40ec2cb0a150a3651b8a35159a24da13cc28d04f1125640e849495a701f40524ad18d4a2abe315868c89332c3c3b740818102126253bc6610eb51836264860c916b2a042a0417182e622d40b8446788ce274a430c86113a5285e5ec8a168f6319d4587460f8f6229da20cc4c30afd0ac63308419157102d651b8a35155e24da018c0b500610ab615882ad0c1d2b3e1f580de88332a4420c4acd800a0b4a031c06301a5269e26d8c6c89a32f3c5e8874309a1150e4d3854295532a44458c88f154a066c5544883942e220c4584acb97862aca088ca37022228d2489c9130c622c3a564c3eb07ad2b1e10b815c883319841cf8419156d2b16019817495832c9c2524abf98ea201463b4abd9582274a4eac30113a92aee2de8ab8956b021c1014ab397ae285a558c03911e12abe1f582d29557121445c4aa98ea21982553c093013a1b2a3c6c78d10112a860948174938b00ec01c871091b302ac4e241e183c223640f14a9f8cc22b9a54ec6610ed11c762a0871c95372ebc5e14a9797ae29de50b8bf2945b18b400284788c3f2adc55c81ab07ce187a489cae715e228b457c891294d330044b4471d86c60d7c149871c947f2c8c24c4a29852e09e2512cc75100a31da446c049015222324a7c52907a216b626581488207040c4a7433186620f32014c02f0051130601785ac8957130425549ab8f422e8a415c8191055264e093880692c718fc133c5c904cd0b76244888f07b6130c16e46239546188c44747858f521e123d8cbbb112622445d287a112c5188e3a9862289cf13340a4437589ce264a1b8c37507ae30341b88c0e8c4719844c1839e8c3f187c31183da8283048c0a0462d960a0ef458346138246201a2e3c5c70c2518462e6860a8bb30a7c1ad45138c5a144a268c74107b50cc6198861089371ec42ec439f873e126c268484f873e126c4d5482b94d220aa040c49b073e0202412ca69109d17d653485f48397126c0e5476d89360e7c3b6455989360e7c2ac475389361d4a40ec49b073e2092251c49b073e128a1efc49b07bd10c624d84308cc30e7c33044d9873e126c26c4635873e2072005c39f00162b6c57744298c6a10a22ecc6350bb1285e5348be893eb0e7c56c49d3873e2b5a4d8ca6917d50906120819502e500c60188028934b049440349938c6a18244c9496d8c622bc2492c43f00fe24fa48bc03901a1244e5888add0ed122ee03f8944913b084c450476f8ede1262428c897109a28fa40dc3970f4a0d6a3f9c12714e51fa6274894714d50a6e14d835c8f231ea44e94615807a017430a43c189fe0baa1dfc3bf07820d123b8c0f103cd1b9644b875710a1191e5dc8883177518d66598865196917de57f87708bb7176c449419f9176067c21944f591ba1aac34643bd8436085c1eb43a5824a22721cfcacd038a2b3a1c8c297079900de01b830705c90e3601b86be8667284c63642eb8dfe1c041e84083810617dc44b42d187062892164c541068d0a9e40087e8826b0e0c09a408390e2020a150c7910929020e04187af08e22252037c08b065a01ba041c62f010506f629187930dfa1e0209ac03505d5020e44a813501060e3415082c90c7e22541c884030aca0b4415a81bd0b9e0e7a110c5230e02285a0dec3dd08920cbc0de842307f60ec403b881b077a08840ef42a1871a04d4041823908160a9c0de80050dd2016415042d19126)))) (q (q (ReplayFast.packedGroup 6 0x2e7635a878096ef0d9c5bb854095272a4c38c840d02d92e6e33782cf0ccd2e6629887a905952e5e44b87b710a11f7e40987de91a7098c35a88d293d727ac4494543815a124c3938543154522fe058802f1465063e447818d117e063a518c63d14610a5614a835d86ce0d723c4c7a90dee1e223b0c7610db524d64a58b8707990b2607482c88b6b01fc5af45358a6e14d43ca85b50eca214225ac32b096917062e0850a8e2f1c4c49a8716972b105c20f88a096a72d4c1a44b93850218725c8c893072a0a7421247eb8fd631a25a3c23b129608d2269c4d311492d062fc8c1295a701fc0ef88bb087a1eba469c5eb11a503060438ad2817b02f40608344958709bc135813114cd266e447841d1335267e2b2889692a709144a9412b8256064c0b848fd836e08ec4cf48fb803a005c19785410d95239613e82771585174e28c87a50ba520561e884c911f5124e2498ab7015a272c54888e515711176432845c88272244209881485d30ad417446998d32223a2e5c6b5168d15662ac808089b309942e544a389461362286c2650a1921563ab8b408faf1d7c1978b488f730f1c47e46d98f721b6236dc7b90db51ab642a88928ac315844494305856a0c122edc5170bb5068e0d1889283731ab43eb411d837204724fac6a713e910b62f6842c94cb01ec53249898ece26225a7cb4f112929c63418a708ec70b043b14b6196c22c7a220c44110c12e3e00d801703552e36010801d0355226601c889897170a0c1b3834c971300ec0694b87887e213403f89ee80ab0bf402a82f2970b225c42e872a96872d0c44b4b8388060fea5a1c5950b41290e3db8a42925f2d0c44b47dd831a2dd449742fb91260bec45f82fc8f9b1f3444b469b8d361f725c0c891081600e41c189d70d7d2dfe03f8345069203a40a984bc909f0a2c2d5437598f232941ba462785162a620d0ca0d144219844278ab71572189c0d0828c8e1718cc42687da85130a243854b7d84fe0d125bdc13111d12de6023851c8e63223c12b873096ef0ef409481dc852309ec14849dd851625ba1bdc44506f6277259ac27f12dd1a6634c818d008e2cd25bac18d00a6119205bc7a9016d2dce1b583488a4b14cc292899c9563102c5584b71872e1f0a4dac893008e06c4463485f912e21bc3af885f128e26d25abc795112d2b7e4258ade929f0cbc3ab834c895b145c4a784ad0e99253e5ab82eb0eca253a5b7c383006a2a1a5b6c3cd009a0642213c5b3084d2dae194827f06952da621f843d0fb52d9e0db82390dd12d9644983970d9222fc17d4b63872e1e025b0cabd0f6621825aacb5503ba03c4072818e949b08ec21e81c314992d7e0e1843d01d11b6e36186da931319044c4454d92ea15341e84b5d912e18bc42e850e96b7224c20d829905e51fc641187f0885b190c2164b5986e606aa5abc2eb12792c8e1038b2296ab02fc073818e96a7257c2a04b518eae0a1c5a048bd911e0f5c44d80e511790e36448840b002e00641c6430b8616082a56ac13115a92b3e56783d696970b0c1fd4097812e2d2a597c7cf165d2d3e21082b51341033e06680cf02dd204640883fa92db223c210896c90db1e4c12280330941172e2e5886c8fcf091c34987e681f323ac07c857c969b11c444a4b339666223a505ca0b068d2d2e04e8a0b0c392c7e393888f154a2ab458f4aff95ca2bfc4aa4917847e245a5a4c01d002e02142a0835e8c3b027404b8346834318740d0888e968f0f444bb88d294cb0dac04280f50149291e202812f113605c2454c40511511ec62388a468b5f09942d744438886299226cc3a30e4e2ab455e8ae709b21ec40404adf912e21bc3ab84b485af09cc40189af05ae1f8a2acc55915bd032606380c902d906ee1d881ba91fb19e433b482b974620aa463c89305ea23f417d46d98db2231a03bc0770fe906ce44b863d03652d1605f80e711792d0e31e87d494f30cbc404485b912e216c53c4b41865e0d9c4604b3f8a822302557c96703152606122898093b32764448496d832e011c34c491390ba13e4339476f80fe09143f3408187461c9c5568abd0ea219844898add0ab202044b6876e94db27fc14649098a622aba2b0c395090d13ce27985608bb71aac484430f913a0c2c4f240b986320c3a003c0b9000d05360a685da8a1b14345364b3d825a085c0ee414d829a0bca302c6b30c09222603c8888955f1a9c5574b3b8d4e18f4528474388e221cc3a14b2d91ee175242ac30116591c8e2fa8854860b0ffc182847a87831c8c1e04b398d020f6a59bc6b50efd09d6180830704e92cd609c83d6966729640c643118aaa0c441054b3191360642597c763079927965828b070e5e18b4109831113c92456126891484eb2c9413a4b2d85260bf22ccca370b3228d2174c9a3080e0ba2595c0c701e529562bc82cb129112f62aa8a5507ad06ee1e681bb0979207644b884b1039294634a8a5090bf225c31e885e85ef011c17b4b298772034a085c10502160f5a230c8910dfa1182121c8a10416090c0f140ed81da0772532cb2503b91f7e53287de964f0f5c277804705fd24e649c88908c0b17443028464964b086410a83d6964704e41014b218aaa080a58fc19b15791d666418758963b04ec0c84b198b6e200c3f24b178296054417c4a5580f22952555c05111e925263fe87ff155520fe123869501a5) (q (ReplayFast.packedGroup 6 0xeb632186ab14a10e7603f86de871716543ea437d88e610a207bcbbb112620f442189ab139103ce07b804501e50dbe0e081bf07720d5e1e687cf005a28ca180c30d06150bce2b285a0858f17742c488910586225428a8a8913d1097607b803301b901ce4a58072848f1bf4290418181ea29ba03ccbf9112e21c403c8894818f0cbc1b388ca81470cbc1b5836080f3028c2338beb088210c4510818111260e545fc8897139601e44498421086228840278395112e153c29d8553048e02ac12b825d0d0e031c17982c30f2e147c4bd876507a202cc34a425d8862288444983950156013c210858d0ec6091c4a5855c80f32a8c5568abd156e2ae45c681af128218941ab81b504ba2ae41ab8b8d171e10c45108893072a225c29d85530d2e01e455c8ab70c4a225c3b287830efe1e7c1c5859d125d01e603c801f139a224c14983950c7a0b1c046854106b210d446542c789f2159a03cc431144215242a9853b0f0a23743558b8d0a9e06ac27b80790c7a0b1c05583830dc50b1e44886e907a226842e482c704362992163c6710cde15bc43287d70f050976055825d0862288455c8357156e18945c68b8f11260e542a7853b0aa61524123801f05262734163843114422362163c98909f20b1c1dd85a9003e02ac44981c50c7e26a407788c7060202e444886b50e250b1e27c86af072a15045c086a9058e1eac3cf88a30b3a1a042c989270bfa27aa163c6af037a238c4f985950c022fd212ec1ab0c3e13dc04282c7086228840d58085171a13dc30f80ab156e2ae40da81af11261d8c44b854f0a76154c21583bb075a268403c86af06fa0a5c14e8b4708de21741b780a5043626cc12e80830ade20dc3c1437d80f202140558893072a225c50c825b01de0dbc46380a506c20d6c3a38275065e2194389889106fa1c7c27442c7873a10c451080ab0ec60a5c1638b46873b0b1c44b846d14310b1e2188a210d66094c31485cf10ba2a842188a2110ba096c042853b0aa618bc31f851308da01e434f836f073a135c05282c7043609742b787810f062e7416188371066104420988c8954319bc10d8a64943326a423781c506de0d8421a835a93d71ba42ca49a1971e06ac2aa8a648f0b1d9c322888b0ade1e0a34ac3e10f9d031e2188a21072a013c1a08293113627ec07980c7154213da2c6c893052e2fc2051c441086228840c08893072a2fe444b89cb048e1a5405580a30f662af45568aa304ae013c44a88d9084215740e281bf03821f3c17982970b5228642828b2a814711042188a21015606044498395111e095c0278341112a11042188a211126223c02786950156091c50889eb0aba028c0e087ce868310c45f28a2083032fe444b84410a76154c2188a2113961ea42ee88910b121c0444a818110e2123c1c1858d0aca0f8405985e3111e2a945d08aad079a2af43768b8f171a15020c0c4410aa62fe444b8589112a0b0c2ee88910f5214ec2188a211396091c23380390302177444880390aa6162438082c30f5214ec2188a21048e22542058341099e1ea45fb4341939a03d4438848f07061634197856505c22dcc1f0834117d906062058abd155a2a8c0b6816f13ae06044d080a110e2123c1c1858d065e0b843cc8b73068204cc07a80a701b916262c4878497f311c444a4bf78d5e238a5fac361102e1414432866697e30afc1794bed81ba09fc0534beb912a2fac3af8471112d2fae44a87a50a76154c4d64be9911e2a8c3d9864c978f2bfc5604905912a24145a749c38f52270a563c02700a605ba311c6230ed12926098848283470ad40d14147828e046c4f04841832604a4563483d907a21043238bc68f73013c21082f28e7709ec59f473990462922347c3a30ea119de39d87390f721a3c33b4be7912a102c1fd4be581ea02140794b3f8042006c59f4a858296054c1b1464d955a2af21aec14b06b9192621988c088d31924326846894130e8c28c8a0c91df01fc0f18a091509216e3db885a8feb1a9447742d191220aec168407580ea1fd23f4c84d0f6e2f3221ac865065e10d43f44be3849609544504be18bba28325efc38312492c4e57e8b129597224c5dc873f15951136357844c86bf024c04e835e924b212c4924bdb871e0d944654bd9865e0cac3f44bd791aa2cea481c891015e0ee4283827f12052a0e2a08a83150d13b6276898897ab011c0c8442792ea168c213856497a718f43ed494990ba193a3c7c43f00fe0d12043c08711f516363ab878e87930f242c6894894070e4c45047e58262280c4a387e4928b1edc3638483054e04c44a248ad852e22b25e6c86508a21f6a374c6fd12f5109604183da871b2244374840b071a27541eb429991260a642124bcb821a034213cc27b04f11d861e886b50ec1059602885d10c0e284204bc165152101f604c807d012e0292173c30105cd2f165da81e701ca03c40c74bc191262eec06f8842973b1e4c5ce41e5825a0792217c865085d2efe2a08a0a977b01fc3f94bb7820e01ec068441191220e0c01c84108d33067c34c4bb581ce02fc0c74bb3911e065c5bc45878dee161a47cc67f11f12ec6355853113ed2eae5928bab164a083c5ca4bab972a08441eb40379122102c15a803696e701ec5b94ba9858624f25d3c40b03261f12173c28305cd156e201855a974310c4510888c90771d5c41d4b9f92ee) (ReplayFast.packedGroup 6 0x99456144a38a522052234c4a30ab1119e13784d8888318fc2d743bb90de28ea051c75f0145031e3af80c6875b290c44b430590b6225a043c75f010d0b1e425878e856f27544484253856e22fa11fc26511a5080e41d889683b71d7c47d41d98c7e14320ebc91d112d05ee02886b301de15e2075c6b30a0a03ac2bf414d89fe18ec445411d860a224207ec6fb0eba1b6a054c7b716b901e64138078811b250c2c34079978e11f2018c0a91522272c05680390062094c25b8839163608fc03c80a904a612dc41c808d006101e656e8ae915fe119c43086a50746283403c889508161bcc23889d7112e18f420584310746283428b8a21015608fc01c887314561a342f785ed070615940c08ba90f31023644a8b1b10e62a444e580ad08e2225c1d6823f163627c42388897058e21cc11682310c56053458d8231045a27c4163823f08e2225c0468afb03ae18ac43987e9040621340ec80390816275c21b81db0de62a444e580ad023a05ec4308aa301fa1d443308b8f0776195c3f3876f14ca13c44e643bb88e22c6c37287b1065e2efa0a6c88f029a2e5a1d6caf10d16119c4308535077611042f785ed0f521d32163c23f10e62a444e580ad14421a9c3d485310862218457580fd0e1622c42638bb10cca22542388afb112e193c0ec87950bfa17bc3808b0a84a702a454889cb015a002c01887390dbe209c233886115d210c456e8a210156094c0db89a9023b1abc1d18a0d0a2e18ac43983bb09ae17bc44a8471112e1ea4220874c815302a401882c7023a150c57042c7815a1c9c1d18a0d09262a9416383ad112e11c444a42c7815a1c9c21887a909262a941d18a0d0442146451080ab154608fc2a1855d112e0b1c2a589890bc61d321d6c5db0bca1ea41d68645095911061d184ed14190476056872707462834234889708e22252054c0310016110456e80a9096e2c6c44a803108e2225c438811c88832ba441384b71072110457f44fd88622c7a220cb1b0882225c43784fd112e28840558469133913f62188b1f147608cc4ce44698f5214c44378b3b0bd217ac3a685651312152c2e2444188e2225221dc4310e4d0eee1d189f5141906861c18283127d05364388757065e0e0c03f808d17161fa459186e10412299208ec8970c561a4429887a9121217a42f5874d0aca13fc23487cc81fb2bac57385f681532b7401887390dbe03f4054889708e2225207ec895036e08ec46c8a2108621c9c58f8be90d5e26642388473112e131c0a68383023a0ee4000854d120502a6315869110de02a458f85310fe902a631586910746282450686a709161ea42f485eb0aca02a43a640318a4a03f40d088930a4a08cc07e89cb015a002c018853915ba2ba4413883915fe11041d18a09141a01e41dd847111290eee44b886f0c7a0eec5f485db04ae225415a843a8777225c4378a310c7a119c2f785ed0aca0eec3db8931115e0e0c03f80b3127e09fc49a41a1969a272c0568a210862110439c883915d62bfc56e862b0d26225c4378a21086211044e580ad15d61ce441c86a715fe2b7431585f715ce14c45528aa90ea21a440d08a310bd217ac2b280a909fa241a349c89710de14c411987b710a21d943b3899d0d2613d2385caf10cea2c4a35bc0f500f6037229cc525169a225c437885d0f6e1c2a292c0fd139602b458d84b70e721b7c220843111b2288207ec89301fa0ad444a40fd952203f439380ad001614e429288930e8e2a4444985390a6208cc07e8727015a24145a788730d6e2c7c51c899c8e8f241444b452597d22bac413883915fe2b745488691111e1794292473980162bac41345258a4a21cc56846b780162bac413883915fe053456e468b95d62bf44aa453981fa1c9c056800b1522224c58d84b7104e2ba45758add17d222542388473029a2d3a1a0c3291159053644b87bd129103f611f8039112610c451080ab112a102c07e8b4d112e22545048431144202ac1d18a0d152205344378a38829b223c12b843a81fb03f42498aa304ae013c2108395068223d40a684ef11362cc405f81768877224c2188a21111e013c1ca83410d6d0ac627b80dc81fb2c6c25b80ab0dbe094c29c4031856e1ce43a387390e4e02b400582b707ba2c6c45f8031111e2a8c51086ab155a2d84575882710722bfc2fb8add15ce255457e8af1036e0ac4447882d01fa225a158ca910ea20ac45068895087617b434580fd112e15943db885088771a4c315848b08751d1e25b8727015a002c4138aeb10c222fc5f4473988622884025882f11291c7e2498add00162ba441346df95e2002c41488270cea2b7457446d98f6e2f3234fc82b1121166e51b859b14691a5e1c480d68c0b1814447469589721c4a344c7b91125199e2e686668d0f01fc4f7468186ce281a338c9391525190e44887150e260a2c4f046019102293a21cc88f104610e22fec0390706034a2ebc739111d0f261e485d68bf72fbc4408b40880f1a2449942e3880e0b8a2efc19b111d1676571888315650306104836b0181154e37b87650db1153e03f8a728a93224c18682fc8a77177c3fd45218b9e1fc228fcab3142e191c40c428987060a22289c38316f9135e2f68a7488eb1abc2e48474898f14ac27f89f6889b1e94226442b9126142c2888823098e1cca209c7a90bf5104603f8383047626ea1ddc7b715bd))) (q (ReplayFast.packedGroup 6 0x171a3cec61b164a0c4a0fbc1ed03ee2312192c32506811a1611c81748413115c0db82510286082455a467b809a252a235cb05160e19ec23c868508d5031e14980c68f2f02541eb478f93da091c2b2452384ca098c291879c8caf09ac31f85a088eb18fc23a43d9944e0f64138861b0c5a2a32327cadd024a2b94551888f15221a3c32b44a5961e193c252459d8b3a2fca29ec98909fe14f42c041b38f6e06ca234cadd1546223c24c8af308d11b1662f86c48f0f17745d245f38cae1e1c2f9898306811e2e35c86788f0f0e9432b4577911e173c41184cf0d5e15da32bcaf115f22a3457a8656824b1364092437598f63174635837485370f34116829a8b6324542d843758cf20dd23c2cbe107451dfe5f0868e8edf2f8426c407b80f60dac1a54135860e04d231dc40306f916762ce863a8ed3192c48f475d8e760f5a3adc6af13ed1b5e12b86d68b4f169c5064755833e2de42a04751886625fc1a5455d81561572242c48507b51d1e29789b68e2300ec388474385420de650684f086ef0ddc1bc88a08e73226c58e83d68e53066c32641cb8336072a31acc5d0c691c9e5dc889310862c2429a46f391222e8c37944db89b621ea362c4db18dd19e6509887a8c6b284c6374609980a218a286c50d1051177e31a88288a6f1434413400b8016209a276c635104d126e652878a88cf32943044403994a126a1d5c77d07561dfa1c5c86f112d01f61c5889680d701ac04a807c8797100c3ef43018602177a1e3c3cb078e1d2c33c86a10d891106135846684df09bc22043a9858200aa1cfc3a911290d06276839e85670acc1a0423f8a6e08fa0ecc26b03b117162e2861889db0e8c276470b80e20f320e5c1cb15791bd62fa88588c7722445d1863a8de72eb45658bf28de3204c1fd46e587062a1a36fc4b90c851b6e22486808daf0e540278be489031b4c39b84808d3309cc1464693870a161a325cba31122224c5dc873f14f518ee5d68aca8c671b341fd462f92e22efa30ccbb911262b6430c44b5865e12d22cecbaf17861672139cb070cfe2c12138c021003e037a093c27104e6049a142c27d050a049a30dc0170032037a30cca27161201da303c3850f01181615080b509e118062988b708bf701442e88607031517ce53b83a48a3f147c5f945eb955a18ea2a6cab30a9917a61ea8c688b8b2b641ec4077975a01da294ca9f14ed01de29c807689f71e8453d4489872e0144394848889e70e5c07f44d391261bdc5b144d184662c6a262c3850f0d06ee37a81ba893b26041e644658f6e17aa1facaf10c5e255a1ecca27132e15621d2c63115190d5e56e8656850f0a1c2f9412b880a04aa033c197008e019a18ec70b15ba2bfa185cbad0a510b9e3e987d90e310b765d784c4850f18042fd422d865a2a2a111c2e7112103fe161878081db03fc07641e5883a0f620ddc6c30dad05b633689270c0a19aa0a6c40b1165049e30c84d111221e8444940df81be0c7447f412587462fa4548408b9546171203bca270ab2191c5e1404b84a60f32011c04b08420fd4211802308e2225c118822308e608cc31e8077112e0f8404589a5109a17443e685e90ac9022e4c9812703e2231203bc0771149012e01182310466012c448888700ee0ec2025c02308e2225c118822308e608cc02584d3172e2ef2025c04b00ee0ec2025c7650ece0ebc03b81bb079a29fc447897507c21ad420283a5024a223c0b688dd007625ea011c231011608cc160802b044611240f28a57050e0a4c002853108e2225c236846f08e60e745a8898100fe1e8c102802305260b0429884210e8601341298681131e27cc4484023911e1aac2f2822d00a2012c01184fb13b2186c5b88b99029a223c2f286ab00fe14c421183ed082a25fc4c680d312ca20fc24e82dc829b05344ef422d858211b42378473105e22445b887c30f52263c4638415061505362a4830a81170f742388897045a11cc319808b0f9a05342388897105a26020a6c88f0842013423285d110ba1a9c2d0814d09fe192c339408b88e2225c1d7800f001a08cc04583dd0aca20b4216802d026210144e0408b86ae223a03bc08b065a01da244c293118d0b7624482dd0b0613ca348c5190f2629f2345cac10da10ea61d4841b056a2e0a181c89306060bf61c782fc8ccb1ab41eb46618afe243456643a387462af446688e70d1d16462c8857a8c5718ac447438b90ba0e2a32bca77151a1494327c6310b6d030e447804f04ae030a31dc19b157918ae1b583670d3118360cd8a9c8a93224c14985488bfb2ac407389fc8bef224c3e78b908bd7212c3ab88448bd3223c2f7860c8bc30a2c23045df86160c542aa4311958203da185c30b0621147644987cf0de20f3209dc19f031a147409d80430a8116de5788a9c897716dc2f04069912212ec3c9871280c701a4031443188622af446688e71575171621d8aad119a2fa45488aba8b5f13b454f8a910f66177a03cc63500f1072e21d81ca8ab32f7446f454d97ba23ca2a5cbdd1049150e4e8883c8a7327445e44535939220f2294c9c91791129658884a48a4b2c4451f449389262ba228bc49315d5002e249800a815b02b4574450d815a002a1cfc39f0eb513c61cf876889db0e7c57343a387461d5226cc3a30e4d10c62188754884f1d9421342e985d2224226bc8cb17e90b5e13b82d6895b) (q (ReplayFast.packedGroup 6 0x2cd45208137009502d64588b1b15e202a44ff8add144210ec0568b13158222545f78c1d0bf208ec03f8b5f11221ad411280b5015208ec03f8b5f10ba071445e870301e203b411388950842063442087f0816b08d4074824d04b211142238313016a25d40c28a0108021b3420683f30ea20e3c1be828b18d2297c18b8380816b2a940728a01081a02d2072c80f016902fe07280bf1189039e0738770816b02a403f823b01d211245fe8723163627fc56e8a21087602b45898ac100ee1d3c60e84e309ca19e45af8b8d0042126c2148945080602d430486351032147c54b82a112c22a745dd85a70ea510ce054823b00fe28040948409080207742198215111508964488af1112a1084054823b00fe2d7c42e8743038a22f4112870301e203b40c686af12ea04a44208a610cde180c3744743916202bc44885f917fa1c8c58d80a913fe2b74510843b015a2c4c56080770e9e225460e84e309ca19e41ee8421047601fc5af802101d211241be849b18d210a45208403026e18241dc87cf045218d44558811178a2064145894512ea147c0c480b515221d0a45ec1c5087e143a458c7b7116122ce3ca87670ced22c6437885d0c7a2da403f80a9047608c407448af81ca02fc0ee4703817e22ba2dac07f01d216d44a58a6b0e06144a457c0a901ca229c0ee47498042007400c82450252077410b8749117922b65bb866e914f1edc5b4488b92fe298a078c0e701e1201602d805f01a91d362be874d0afd00c64488ba50f4200c4421430f929627e41e6430d861e0c344f2446798b6201423348878336129217dcabb0ea62a445eb8a0c82af0bec02a8156910b1e4c34b418181560602441c0ad15fe2c4c5ac864c833b008400e819d162912d61c182831716249425a48818066065c342487d8152254c140894a90f70b4c06c45ad87a225dc2d644778822257c4a5847707ad131635e84c501a51a1e05481bf0d0d1c2e4a5870a90e70ee406e48638252112457b80f181e2077207dc0fb06fe03722c3c86f0a62161a349c3830d262242430c5dd0dee24f4298832f0d262d4a361c1b71331131e448880f0dee178c3578975098e15943ca83d113ce1b0c38d8a5e90b7288456e85b7151a1d4c42cc27314d91fce0df87f2877f0efc09788a690af0a8428f88188ceb0e8c48780a915b9143628685370cea2b74056485380662f2a0b5c40b007205aa020c405008120ee12288910072102c44c89d710761f12192ca910649214635986a50469103e4508a59081e1f12124c07f0492111c0f1484d8b8a191c5134429948a10a2422ca9b0b1f147c4d58a968b13252c09b44858b1e121210fc6b30452087c2bc8545110915465c485510b1114f629e8894907f1bdc3c6482b807625ea192ca8d064a2a342db882b068120f635c86089077141c3cc482f957616da100c533143d07fe10081ff0d951cb644988230e5920b62fc8c5b144a0df2415c8e5139920a62f189110b9502a605484711129209e3d48ada904b0a745ed444d889a11d44bb481997fa17e4534481589c6225440f8466816f14cc05b48138862243a09fc13f07721aea2adc55b11291d4603f8649088a1d421becbfd112a1c8c03b837c8f1b1d5c3c647f585e20bbc465429b8a820a6a3f8c6af13651f9e51380770da22a343f38bba8fd31bdc4e1897507a11f9e3c2890e8fbf1ae4233453d856a106c29e47d9824623123ebc8b90ff11f4e522869c88cf0ccc33c84668d6317e45fe854d0e9e138c2728a970d611e7635c8758873f31a41cf8c5a8f0f2a5c39482a08eb318d431d437d903e21e43a7849b09c61d641be46b1980225a452287728c77136c233c60908ce18ea042c0850145146e358851a8ee7269c43e849b0ee610a21bacc6906e9151e42b85468ee7100c35c86088eb31d542014375934e316c35c83748eab0ccc304474d872e24aa005c4930015145e28b800a8e8f17ac28b45b78a520e961d285b70a491ca6138861b0c59188e58489608c332a3430c451f85ba147a2a5c6230ee6152a2cecbb90b3910662c284188caf0ad45f3460b952e2c2428f45af945e182a24ac88f154a066c24a43c795ba16ba093c127050a0f1a162c26304da0b1226cc89704ca195a092c4d90e5204922f5c08b087617aa233cc7b08cd182663d87588a732ebc29c449b9906126a2a5c54b0c1117d62fa86088c47152c42c45f38eaa223a2d7c5af0be50d5e2d783568c1b1bf43a3426f8c1a188a135c26b04dd16be0e585ae8c27072c55287530b5e184c4474727958201e43934613833629da305c60b07a10c9e55b8ab9035e0c9a1bbc897108e214c3d7434386ee0d0a0e5c1cb0249123e267848e8a7b29045f3448f8f52146435785e3044215943a6853d091d0ed62e2878700ed04fe1da813f037e184a3c3c787177504ee09d888e8a7722e429d45b1911e0d941b4819f0b611d3e5fe85f9123d0d5e0cd83568c1717243054677912e1e743ea416d8cee05b20d9c1b3112d1a8635088968e3b115c20d829d00aa1c72350c7b717090f1e5e78bd10e9e0f1c3508b3911451e764a384e8834b09c430d83130f3a111446281e102520692162c8970b2a01f4162859e8f9b0a7402a42f385e6225a3dcc0830a1d02a644b884d0151185e2e788230c2d15ce2b9856f11851ec62fc89d288d312644a884688cff19fc4ad45c79006) (ReplayFast.packedGroup 6 0x16543ed407d948a2254238889700fa212c5808a5c8133217444b407d820a225c03e81c5036e2174453807f01fa2e3c5c6854106922efc44883890336223c2e780a904722ae455b86210c4a25044ac81c30f6e1d9c3b2850f1092211c35787f10b52053c5cd8a710a0a228c4e683db11720774052879f0e8a04c40838b9f0f6a07641cd85ff0ff501f6082889701fa01fc054819b111e08e455c8ab70c42189408d8153087e026444b838311221d7c100807c8133298c08f809882a7225c3af83ac823f298c0a982c6823722540d78ab9156e06d40ac8445023611bc4bf411b823e21940ac843f0336223c3d98b8f171a150408288970152254c3db80fd00fe08e41a5828b02b6001440087b9054e06ac3f183d5079e0f4c2068131100e2a54209811b07f5056e07e807f171e2e342a0834b0516047c0ac8445087e066c44781050c3e2e2c448895912820f6c23680a912a6225c11c815b0f6e2ae455b862102622a643f1880d0ffe11bc19383f9029e202a0adc8c50cfe21940fa85cf0d5e13e4334414f9042151a08fc159088a10fc0cd888f08da2e3c5c68541020a225c05489530f6e03f403f8239035e2ae455b81b512b2056c23680fd035e2ae455b81b502be066c44787b3047205640ea89fd17462244222846d171e2e342a0837117fa041444b80a912a6289462d80fd11ce2b74249807f17de06bc55c8ab7036a25044ac833f023e0e5c23d889317721cfc37b88230e660f9c0d5814f102e288439685eb16362bfc5608727183a17743258723141a1d3c40f832509c6258454b88190c6a18ea0afc46f0ea1056e46281310246057c0ad8445035e2ae455b81b508de25fa0adc34b05161f8c45c880107ce187c543827b150a22441dc847b0d76177444941598336223c2368b8f171a1504082889701fa01fc0548239035e2ae455b81b50d0e078c1a482c906fe11bc4bf820b164a072410e827b06ba21742e783b90a0a2144334411f950a0d7c0d5410588e2225207ec32b065203f444b832f03862e1c52e40fd877208b455c8ab70336223c0da87b304720cbc44a846d05a206bc03f81c3065203f45c78b8d0a82047c082832f038601fc0548239066a1a1c0f183b9045a0f740d9837f112e1edc0e1846d047208d423786b3046e082c4bf82c5043a2d0c2e785930df6279c28288690bb1041644b87b7015200b44c280dd0f26101c11a846f02b210fc22287af064e23ac432815b020a06ac3c48519112627cc149848901d6206a0acc6b3171e2e342a0832f00fe2ae455b81b503c624fc04a81ab0296056416284d90d6a29e208fc0a911220e0c08f415983d6082c0f4815906b50b4644b87b710ba1f5207ecab70336223c55c86250c4208e403f832f03860ca444b87b701522e341d6856906ee10fc42488bb0772057c0b0807d0a12224426283830586037404a879880fb225c0e18239075a22ec0af88490f6e0ddc03f850901fa131437e807c8387070c40a8896852b1e540c3413595e207d40f98294823f224409a80390816225c03f8239065e0cb4116881510760b4419b811f13de02544394099813206aa40ac1c510ba19da0e9c44503c6074c1a447e7908e225a3e9c75f112d1d0e3a18897114e2f641a44771912e2e8c4488b1b15821f9c60e87708ee7225c31e82e117b2298a3b8c53506611d0e21e832b0691156e3b9863b18d218d420e855b18b513a642e84e88abb08ec2ae44e98b2a13a223dc38f14050ade03f823b08f60adc13f84768d13224c1ca868888270ee4116870a811b0234209470f81522b7451085eb121e066c42d41718d9a05c2386c525151a2164278464f8692257c04c89bc8c0701dc3018a268c8b00ec387462395ba221a301c72909310c965518a911576022c4478add0c9e18c4192459189f216422d8c58d079908de08081c9046e22822d3c897163621bc0df87b7170e0b8617088968ad3225c5c383ac8ab3225c3b386450fa9137e634882c878314cc29882348703289c2ac86470c450cc65fe874f0bf21c8c40a430995fe1c9a170c85d17a5061644b863d10ba1d5c4378676826b102c44c4007815e0f741dc827f0662225c0c283dd015e0ee413f8331112e2174116811d000e04d41ee822d077209fc057833105661ef4170889710ba04740038383056a25d44dc85410dda291434e4135826a0f741dc827f015e0cc415987bd148a1a7209ac421052e09fc15a838300fe0d34289807b171615042238b27008e04d41c983ff0b6106161ee885d023a001c05783b904fe0cc41168383114a0b1c15987bd0a1e0ae415a888f0106061457d8ab10072102c4818131026a286c296854109de0c243ff87fd0dda0f9c34e856910d6219c38684df116d0b861c18ab10fa6227c1a64185911e25d4481411d870607140e181bf129608b413f82b3058e1ef42874007877209fc1ee822d056608a40548895047601fc5af80e90f7a17f41c182b5088e039c5e28975148a11bc1f8811d0d3a11ec170875104ea001a07cc871015202ac11d807f017e22545af885d01d210fc3db850f04d2108407380f90452063207cc0a91162225411d85fd070618fc320807f01d2111c22280bf01ce13244ba80f9030a08d401c840b142a240a07cc9110d5e0e0c15a8977084201fc0c8824d04b2268c47a87a9091e0f042d6803b05ca03641ff80f8844b))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3ab889311622c6c42e89ff112a1d9c0548a4d00fe08ec56e8bef065e2a4457d88a916ce272c5d18c5b157e2bc4056850d162612dc56080f7011e307411d88a918b62ff42fc889311622c6c57d8ba31522272c0548b6715e2143425b89ff15ba02b45898ac101ee1c8c40f8bbb0da2064c342802d10ba293403f81c5037e07041b787cf052e1a245108431121e0f643a784e3114e077402f81aa811f077c45d855d052a28841328431114e243c41b8a8d0169017e107807f047602a4076885d0e06290451184530f6e10cc2274013815201fc11d809100be2a444e580a915ba02b429b8757112a2bec5d187670eca3074526823b11262fbc19780130eae22042a0846d1126108403f832f037e07040e7836f0f9e0d2414b873b03620dfc5928211012602ec05140138a9e22ec08380130b4e234425b8c690f6e023c1b988fd15e20b84589855d1582288407b8431121e2a344164107847602a403f81df088a22ec44085411126046c1eb8107049a08140ca824104261a141f983f110ba00b413c83cd0772041403a8b470a0a18f43364107912622041eb8293047602a403f81df088a22ec2a0846d0842293408388cb06c20d8c2828865052a051415f827b0a9211bc3a8414595e208ec0548abf01be153c62d88bb1522272c56e80ad0a6e2bec5d18c1d149a17e45fe8bef07ba0f34059852f144210c457f883917821c8c40f81450f6e0b820a2c0a915ba2a441e680b3144210c448789cb015a2bfc1dc8893020a08ec2a78c5b15f62e8c4408c1d149a2eec5f7807d16362b0436883d90e9e138c33c849b0852100c304863510322a5c4b08a8d074a1c345168abb141a1064552409183ce07740e2885d114d023e35c87b718d208ec054807f03be111445d88810a8211b452680df07ae0a4c0a2810711960d841b182e10aba023c048845f08de11720a2c0a90476153c62d8add1522272c056846d15f629345f7825f047a0984102889d15e22c4c1708770823711b40548a4d0422024c0838361052e1edc07e83dd0825041e1c780bb872601a652c817080bf22543b3876501521d5c526807f0476017c0bc805f112a1d9c3b28757065e02ec19787571126225402f815315e2046c42e826508421d9c3b28c1d015229345dd8add17de10fc22481cf16d20b8462d8b1b0aba288421d850d00d2141404980df020e000c00d804702b6057c4488ba3070a12c440786fd12ea12dc5cf83a10e262a94421839708f20c642f5888305ea243c56081a2820f037c510843b0a1a2b74056852f00fe17e45fe8bbb11262fbc03e83d7157e00143728891174625d425b8aa5108617ac3918aff121e207c56086d107b21d3c2718679093610a420186090c6a206454b8961151a216c5838273145a283432884bf149501a619787571126225402f815315e2073c08d80a9149a10fc170855d144210ec2868add015a2c6c2248c5b07ba1d9c3b28c1d00fe2eec5f7810708761434224843f04ca30740548a4d15ba005c00d815b174605140ad8ba30036224c023861b002e02a456e843b015a112462d843f08423074526807f047617e45fe8bbb06760cf40ac880f0dfa25d455285eb1106243c03c8ac117821c8c40f86d1144e1d3c2718068828b224425b84b1101e1bf44ba8bc1154a17ac441890f1582057c1c28b9f07420e5c24f8725151a137a083c541020e1e841c18b6b150e0dcc2098b1311a22b04634847f01ee1ae41988a270b8a1b445468ba5121e25d427e41078a8202a456e8a21087602b462d82650ece1d9460e85f917fa2eec449832f11222e8c4078975096e2a942f58aff121e2b0407b86d10e460f6440f874f09c606ac4768b9f037a0e14506894f0e1e0a2c4b082ed15de1ae454b81ae81770f741328893084201fc11d80a903be041c0e0894b028a02ec28981331122278430e88c102ae2e7a0bcc1790152293421f879501f905e60ef832f0aca0f84236807f03b2224c0e087cf036e071421085e302f206d462d81b114fe084410d8219009a060a0bcc0a915ba06dc2f18aa50926002c44983e103821f3c57881c50842307403f8bbb17de0cbc5d181b50a8206c41a383730422024c10d8aa704322c4c41c8183009a013c1e68a21052e04cc2f580a307f6243c1c9847b044e05f40bc8b0f0626063c63a80f70da2289c2f4833083b3056c5df418380fe15041a485e310ba224c47a81d9030611bc4bf41d98b7e062c3598966836b224c02388f500c2089c2df41b180fe224c2a083d7068e1cec33d8b1682af0e5c0ab41af90321d620d5cc5b18d21f7a0afcc1d0c36056c5d18bbb003610ec0548add112225d4552888315821b44513874f09c617ac4878c5b17fa17e400b850d096e2f04391881f0dfa203c44980470842293403f823b00d3057c47a82bf03561bf44078ba3183a224c348818900d21e4c34d83970f561b1c23581a3118d06ae4af83b908ce234463441a3951a0a7426f415f802e06c405c806882b7224c21081a282b3224415a89b882a7108403f823b015206dc128846f03ea07cc0f881df0d96111c2a0819f17a9046e42e889511261d5c19787bd106e229c083c3dd084201fc11d80a903be06fc0e0894b0f9e144c24b86f1045e0a2c0c48461070a2d4a02fc0a900fe08ec0f381dd038a2174453405b80b6017c06e41058d661a9c5a340fd90ba) (q (ReplayFast.packedGroup 6 0x25e2d188968127224c20d87cc811f03742c580d280eb09143738ace80bf005c00e801f097900360e081bf00fe08ec1c1850716fa252c1dc888d09821044017805112f2146406e858b0af9001e0548757149a004c19789430eca1d9c00680af000e1bdc175870111220f843e0808f087e03f2003c00d000e09944a187670152293411d885d052a08bc45d40078ebe08ec054832f000e06dc462820702a62252003c8950aca2bc402f82a50026003405587a9128614cc3c084cb0afa151450687570d2613440498c5b0ece1d7c3b28c1d065e01d4578885d01522b740558a21087602b426880b118b617e4526823b17de01f45c58afb023a001c48888bb11a22a94634864d0e1e220c3db86b900f22b042a1837d174a17c43844075912201d44ff8097151a1c3c33a8aa507d22a4204bc00d0156288421d80a915ba02b429b84d1174612dc57889ff16262b0429a8abf0aca024c62d87570ebe1d9c4a1832f0f6e02d203ac4d1015e02c4055822f144210ec0548add015a14dc5d184b7112210845788a0d0bf22ff4526807f04762fbc03e88c503be22ec0e9807511a229041e687cf102225bc13d828b067a24dc38a81cb0e6e2bfc487849f15822a3429a80770e461d3c40f84e3012e24445528753153a0a8428f88190f39025e440811b07ad01d611d80a900fe077c510843b15ba02b429b8ba3096e2bc4506885d0bf229345f78c690f6e1ae445385c7051a072c57f83f5158214d403a8a2108762b740568537096e2bfc56085350bf22fbc03e891106fa2a9442d407595221c341be405f8026003405587a9128614cc3c08565099615f42a2885d0eae1a4c05887670eca01fc11d832f0b5a00ec0688bb7021a017c372811d01f1017e19787571286004c00680ab0a661a4c3d48781099615f42a2823b00762edc03f80d1112a217404988910c1a1c1c530889f11360d24531894f000a09ec45382d3027e20dc16b400d8ece250c0548a4d0476004c197805f001a00540e0807511761ea442e82950a5e132c08288f680bf1d9c3b2894301522934009832f00be20dc41988350c7e0bac2b282e107ba08ec44a863f0842071403f82350aba1acc3d4897709961e042bc85750d260b2c10f85450cb615444af80d70a4e26bc4688a410f9e0f341fd82b312de09ec2068ac91231023e03f85130095017e4a180a900fe08ec02f81bf03be2174453405f928602a403f823b020e250c3ab807f065e217402f83830096229c5be405f90ba22543e780930ebe250c0098757065e028c118822708de11b458d88a70516224437b8ba3112a02a4526807f0476077405d86710e361cdc39e809710ba108403f823b01521c0c078808f031a0134177804f0a42131c02f40978cfe06dc578876f0a1a12dc0548add015a217444a842118b617e45fe8c1d00fe2fbc03e8b0716262b0429a8723103e025c35785c2812f2a94326890f01ca2a3408a830b07021d3c2718145112a108404b836f02660fea0a2c5f303561dfc1a48a9d06fe0a841f2851f035d041e0ef885d114d03960c785d1131502ee11d80a900fe0774448885d08420e143c98a0516a6257c0cf8703041e023c0c686cf009e131a051c8950f9e06dc578801311221dbc28680a915ba02b45d1885d112a024c62d87570ebe17e44a18c1d149a01fc11d8bef065e01f41188227163612dc051894b12de28a463483f10d72229c42a88c106da120424f8b13158214d41be8a8d121e19344908b770fe22a92051c76712861d5c03f823b01520cbc1ee804d07521e545b4885503ba187404783d68127250c054875700fe08ec197854f08921fcc5a881c5036e07040ee822f112a22943e783a90126187442e823b015201fc3f98449077a0f5c44a870301e2028a049c0a90476153c140894b009a25ca047c07f047602a444a870301e210840c8401392861d7c0094021867a26e2009c89301521d5c197807f149a217404981bf038202ec4498093037e22540e0801310ba1d5c11d807f038a1c0c0db808f11622c6c4ff8021003a10843b38765183a02a45268bef01ca10fc41881dd01e203b410b8c750146316c08383dd009a15942f1818a820f16d45d1810701522b7457885df10ba224c21085f917fa2eec03e86b304ae294c3378a2109f217ec21d83b7015a2c4c560847f01ee1c8c40f86d1144e1d3c2718829154a19344878a8d12c22a5c40c86350c75041e3ee819100a220a2072c09310ba07140548a4d0f6e1f6a05dc8910096144c15987bd1179028e21083af114a2db402686b31366062a049c08f00261d5c44988b1163621744ff889508421d9c60e80a9149a01fc11d85f917fa2eec56e8bef065e153c46281df017e039c2ae8c5b040e10fc2238a2115e20a5421d850d07ba14bc0568b13158211fc07b8723103e02444878a8d012617145d28ba30e9e25d415a84e3178a062c359825900a209d40d5829d044a2d940578b2c8127004c3ab889311622c6c4ff80a9047623141038af115ba22542ae8a21087602b45898ac117761b4460e854f18b62ff42fc8bef0a1a11fc07b8723103e29343b3885d00fe077c21f8295157e111c10a820f011e2a341ec89610e9e138c04988b10aba2afc054807f047617e44ba86fd154a2f1412c831301c9024e44887a1056a2a5c40c855a812317ac5528975112200e42058176811f) (ReplayFast.packedGroup 6 0xa56238829486eb11c41ba42fb88e20bec44b458b88e220a444b431988e20c622c3c4710ee50c4e238831287f311c41fc42ed88e20bb216bc47105ad0b4623882d0889b11c42268896859711c4165414f88e2053a042c4710109161623886b08af311c43f488968a3711c428d889686af11c41ab456988e21fc444b43b588e20ed444b42c788e20b1a2b3c4710ced159623886a0818f11c406342f388e20bca0d9c4710365148e2388523112d158e238878f112d136623884d8858b11c416242b788e20ada159c47105650ac623882b0837711c40dd42a788e20a9a152c471054909ee238827a84d711c4135426188e2098211ec47104790c162388304846f11c411b408788e2021a213c471084e225a2afc47110bd08be238822e83af11c40eb455b88e21edc44b420388e2080a113c471044d089623882248ab311c44a78896843f11c410f421d88e2087210bc471042d154e2388913112d084623882108aa311c440e420f88e2083a103c471040d0806238820083d711c40f541e988e207a20dac4710369152e2388a6a8a9311c452e41b188e206c20d7c471035d151e23889308a6f11c434e452788e21fdc44b452188e21eb444b41ab88e206aa0d1c4710345144e23885a0832b11c40ca450f88e21c8444b419388e2064a0c7c471031d14262388b56877711c41dd418d88e206320c1c4710305141e23886ea82fb11c40be450188e2267a0bbc47102ed05c62388170812f11c404b415f88e2057a0acc47102b113fe23887d282af11c40ab415388e2054a0a2c471028904fe238813e89fb11c42af413388e204ca08ec471023913ee23887e6823711c408d411588e20452274c4711479137e238850e89ab11c44a18896871711c41c5446388e2118c44b44c782121b3221bc3f3086d0bf6449830d05fa2272238c471112913062a58464897f10fc02f449b91262eec24d44bd80fe091401b80e486570ccc512832a896b203c34a44ad95ba243c22785b7160a2c1c5c7895914e101ce03983cc893722445d284fa89330f642fa448f8d160f6203ac89b00e9122e2a0862d145a0a4c26186ef0b0a0e5c330428584e20a143948604890f01fc01c8ba7029a2efa240c6350f1620f407e44778d8a182219fcaa50bd62a4423b41cb887602b457f8b1310b2072a137cadd04de0cfc4b08787068d11de4478aa5033620ba05ac019007a02d217bc39705ee199223ac0ab0dad11ae03b86f487a30f44517866688cf0ee406ec07f07060372203cc5b09c613546348c5b0d72101a0c3c313064a061a195c879065511965f785f90de9118603e8a9d0c62126222fc90f089d0c1e11d837084f30f0c13c42f791260c1c17b445d862a019a228c3970a621e020f0c1e103be292433f434d8252150410386270699103e30e81dc8133254c0e280990ced02560858103081d01ee197807a80570f341dc83dd005603740c383d7087e0252227c49900fa2a72223c32f05110a6644982bf053102d644982b5016910f61898772886b013424341ef80fe07bc1c3834888670134023875d0799019603281050ac5051e21f8225028e0f32217c32f0622261c3f0442d848a048c4fe44298a16190a208c92d0a8a03420cbc245032e2b12203c8790eaa03f2195c60901f902ee05d834480e702bc00a8072847306fc054823881fb0cac07e849a88071e4c59b43f985a2218444b43f5815211da1c6c0a90719075e0eb8ad3112d0fa6486874c824b049442d43e58bca16ba14ac313052a225a187c0a9061d0f561dc870a87a70bac2d643c78152218a1dec23b11b50eee189872a830308ec0c0411f80fe047c44b408d811a225a1dbc43d114e225a1d6c65711290e6e3dd861086af1e3444b433f86ae0cfa1c4c23b0bf90e0622886d9112d061e189818686230cbc188437d871615621bbc2c100550dc605487f286db02a44d843638152233a1afc0a914390d6e2c7859c869702a43114347908a16721a1c0a916cd0c46145876b0699038e0718a2080f32bfc03c8310847308e43ec433f9546223c3a983c686570cac2144337954a02a438f4335954a02a456e8492865703f42014107820e225a194c703112d001e00388968027004c44b43279162225a192c8b3112d0c6627488968627217444b42ed896a225a16bc587112d0b4641f88968597154444b414f829e225a042c085112d0b1e2478896818f031c44b42c58f0a225a15bc475112d0ace3bf889685631dbc44b41bb8376225a153c691112d0a961dd889684f7154c44b42798fca225a135c925112d09865ef8896847b10d444b423797ae225a043c087112d08be2568896844f258c44b4225970e225a10fc42d112d08765a88896842f215444b421193f6225a107c26b112d081e5318896840318dc44b41eb8bba225a0f4ca67112d06d621788968363178c44b41af941e225a0d5c9db112d068e50f8896832b140444b4193935e225a0c7c9b3112d06362b38896830716a444b417d8c52225a0bcc6a9112d05de2cf889682e3165444b415f8eca225a0acc48b112d055e3b3889682a720cc44b41458c7e225a09fc837112d04ce3208896823b1d5c44b411b8f6e225a08ac849112d041e437846481fb11c444a40f98d4e13fc33640a78a2600e405340e581d22c32053c0a7056102ee074864e816b13bc47a40a388ee0adc14183ff0685))) (q (ReplayFast.packedGroup 6 0x2b42768245183a0eec5d1889100c60d9c10b8a5b0e760d240f7828b02960dfc40b809d024601240fc881680930204465836115e2141404483cd165e0f7428a8049005a224c0c382c3058a04543c08aff121e1e9c41c8741019a0b0c1898891081a0fbc0b68718819b1c8c0b7819914b2227422580cc813b13f4189838b0ace0cbc2af8817015201fc44a8245077607740e4809d03f2296204ec24502ea05cc530840d0b562714161868880c713f4189838b0ace0cbc054807f000a225412280cf000a03d40608a65013a086c03f83bb00c62242067c3d700ea0ca409480ed080210240ce88e903ba046c3a4821505c2107c43b897f040d03365878769080d02061ca84d280cf02a403f824511522c0c202812f089219f43408241070e0dfc46d844300d20e640fc8b4880c71a9c27e8313071603e42b9866f0f8627cc2e6815f140a2e7a002c4fd06260e2c00281570acd001627e8313071606145ec832700c61b6c44a83bb112208045fe85f9030a2fbc19380a915ba2a444e580ad09da2e8c510843115fe20e4031801f00ce2f04391889305262eec1c5831309fa2f641b381ef04e201fc353819b183a316c40f8005019a02041938063112a0eec448836700ce224c149800509fa0c4c1c5856702be2f6403f800702620edc08d8441042e281435a84a302a2114401d88c702fe1f12040caa515760d2c3688a270e9e138c203848110322a5c4b083b70e861cec1bf836f06c604d4230845f11f21cbc1468081141a033c2378a58819b225421080a9030a0e2c1dd889104020c4c27e8bd903de159c03f8a91144210c41228add121e2bc40ff8bdb11960e4c003806f04a20d7c0918a590ab606445b48432800b22541dd88910402224c1498421015206141c5831309fa2f641b381ef0ace2a44510843115ba1004002890f15e207fc5ed88cb0726082c003806f04a20fcc1f8823902c20a3c5b640059776224c138801b064e06145f7838b07762244100831309fa2f642fc80a915ba2a444e580ad144210c457f8bfd0d4e066c5d18005123e289c3688b0f094a09cc55d828d154a0f7c2458a0c800b225420683bb112208045fe85f9030a2fbc19380a915ba2a444e580ad09da2e8c510843115fe20e400f8bc10e46307462d881f11260a4c210838b062613f45ec8367157e00142b3807f0d4e138c33c80fd0c120ccc1db811b042e2814170828b02a213ec08a800704f21fac40187fd03721214066839709121982066c0ff15562952033c18507160c4c27e832700c60d9c03f86930e85018e0c28bef112a0eec44882010bf202a456e8a91139602b42768ba3144210c457f883917fa066c1228c1d071624dc031837f070a1a4c4498bbb084204245dd8893070e24dc0c28bef09fa0c4c1c5856702be02a456e8a91139602b427683bb174628842188aff1072225444882010d4e066c60e80cb019a010462d806706e60304578890f161e14d405282fb154a23742b185c9045e001a033c0a9112a010462d889308422eec49b818517de13f4189838b0ace057c1dd8891040217e456e8a91139602b42768ba3144210c457f883917fa066c60e83d701be2f040cb80670e4604c440f8247154a25b45d982fb15e214a41a586d1144e1d3c271848110322a5c4b0845f04b20c32084ca0d06820f7c1a585350da21c8c0848373002e0eec5d180a915ba2a444e580ad09da28842188aff107224dc1a083df069614d444a8421030a2fbc1c5889104020c4c27e8bd90ace1a9c0cd8245183a001c0978c5b014a01b408181db079e0cac5788381036e12fa0edc47103b6225a084c3d7148e037c0238c5b144e207c3a784e3080e120414e8819152e25842db84d1100a23d427988c680c70e2c44a83bb112201fc031807f048a04241c5831300fe07841b5855b0b0d078644a83bb112207ac4498421057e09141eb8197008e04c447a824700b608ac5d94109821206141c5831309fa01fc1b5874282130f5c119895e80c7018c1ee8509087a15040cb8131021207ac123889308422ecc1158376821301fc4c24063912a0eec448818507160c4c27e8bd900fe09141df856702be1a9c031818507160c4c27e807f06d61d0a031c3d700ea226c0018197081a10240988123079a0edc08d8743127e0da41b2828b04f222e427c806303d6091c56b889312da0f42031c033000602a412283130212214c0318b950afe07842fd8672879f0e2c44a8c6911da112c22983cf01fe18ca052cbfd0bf21c8c40f86d101822bc41b5837300fe2a74227860312c21d3c271848110322a5c57782df0a0a23e4052448790321202123c4fd06260e2c2b3815f11ba091c2b1850904cd0cae4e580ad08622bfc4878b0f0da22ff42fc84ed107214d4391881f09e2180c3a784e306550eee0c28383015201fc27e83130716159c0af8157065e22541db811b090e2df424883bb07ba08ec11b8233129602ea2c7c3830b1d0bb61c5820302360bb22c7c32f023a2e2a2a6c60b0a7221343d844c18a9a130229ec53d080d05e62388178869b11c41a6410788e2041a13cc47104f1051e2388146887b11c421e402b88e200aa0c3c471030d02662388098865311c4194400788e2001a009c47100250c9e238832686fb11c41be42e188e20b820c2c47103090cc62388330864b11c4192411f88e2047a046c4710119) (q (ReplayFast.packedGroup 6 0x1c044bd80050152047403f832f07ba0c4c11d803b054600a435780810706163c011894b0aba1e4429f80d9021a0edc02140818d5e0a8c266889109560c4c411811b02ee063c2e78617059e0c7c29d40458e2e2242011c07f004500a635784cd11c1008e1c183b716f9007e5208589077100161c5800509fa007c189856702ae057c01182650871008e27e838b00460c4c2b38157000a223c0af88dd015201fc197823b0d4a007c44a8295064a140421f83e5041e099c2e481310fa219bc5cd848d111216f4530816b11221bdc2144023815213f4002888f07160c4c2b3815702be237401184fd07160c4c2b38157000a057c00f82650871008e19285010626099c5b48b7a803f0c9c27e8005111e0e2c00f85ed0bde14041898566803f001444786ab010213f41c58159046608ec03f8313030a2f642b3815702be007c5d183830dc6029c14a8501064a0f9421f8261044e2d4c16c81310191007e002888f071600a40548add09fa01f40228af100460c4c2b3815f14422a8c0ab80a5071600145518029111e13f403e853101522b740228a210bd62bc448780230626159c0ab815f013a224c44a8c1d0abe2ff40c28bef17b217e43a38aff00fe145c0408bbb18b6006c00f82710b1e0a4c1b38abf174620e45e08723103e02241c5831309fa0eda044ca5b06920dfc1c380890da2106c513874f0662138c2408427031a2064548850512fa2a5c55d88ed08a60f3c4b080ff04be0bf422f40a5926e0bec54e8c5b112630740c28bef0bf2157c5fe85eb0a2e1d1c57f890f013a11fc07b8723103e2f6403f86ab01022eec36886030e9e138c2038481053a206405280230abe30740148c5b030a2fbc2fc8bfd0e46207c3a784e30902206456e807d15e213f41c583130ace057c51080051546055c17d8a9d0bd6243c03f80811776223c3948a9712c20edc2138a9108d22834123823115a902962278961152e0c8430d80df15de150405282df12fa040c229844b12fe1d0a053c4b30dd1027651085eb0e8e2bfc2528b0f0d320bea022c38b015213f411d81b7062606142af8567065e01141db8096808b001444784fd0abe0c4c0db80a900fe08ec44986ab013a000c02284fd07160c4c1db404583c608340f985cf023601142a987d6813b0c4c1c584fd036e02a411d83b714ad025e03f81e3167e07cc0fa835c8113008c55f8089000a2a8c0148a210bd6145c3a3838b01522b7457f847f01ee13f45dd8c5b18d2080c1768bef174629ec198408984020202022c38b000a223c03f823b06be02044498895008a046c1c58005111e13f4054807f04760d7c0db8081112622540da845b047a11540f18a57084e2f6c10286cd08da00cc0d688f0808b0d643008393071e021c21383d708da00cc0d688f108021b341058be309d500a627e811b005202044498005111e0e2c18983270366173c170837d02be01fc46e823b0466011414987f909ee1f2c3e487c7110a087c0f481890d6a1c4406a4045912613f4002888f0716046c1898233047601fc2a58327060a08441ca88950a1e0d840d38541008a03cc463824f04b60c544bf805a805313f41c58203112a224c014838300fe0bb40448245012e10b41168313064e0edc0534097800a0a94447408980fe046c1c18081071608ec25082db04d60b82040c531010201fc448838309fa0014447838b06261a94193856702ae057c2c788dd09ee1a3411986e2810306145f78005154602a456e849300fe22441c18bbb112600c427e802318b6223c1c58895144217ac57f83130abe0c9c2b38bfd065e055c0af858f0bf21c8c27a807d046624dc60e86e305f6207c29484a509361d3c20384e30836120440c860f0102224c14e807f11220e0c44a8457006e2a0a040caf1089e0dcc05a862c80cf224c20d829d0d91008e083802280930d6c143887f09b6137423b80fc80470e2c44a8067000a223c298838b112a02a411d879b112225d402483850d2605e44498097004608c42a78131000a223c1c5817d043e0bca024c005111e1e6c4488975071601fc02485bb065e02040e281b709b205f41794081931a02a411d83c30a9d019e0978afb13022244122844900fe08cc1e3837106da0fe4452889280c706c42804049920201fc002888f015208ec224804904660a9405d4049800a223c1c5823b00fe07142ed8233064e2d4a021c0e90f2d001600284fd06260eec448838b0ace055c02184910d69010e27e831307160edc1dd8891000a012411f805109fa0c4c1c5856702ae057c46a8531095212c41ee8895030a010c4498327084208cc11d82370d4e0cbc407807f16a60e143c08451074215ac2c6894b06c619fc3398a5302c901261c5800509fa0c4c2b384910a01010e021800509fa08cc189838b0ace055c0af88d50a6208ec11b86a7065e0eec448880f00fe1bdc31c86930f520b2c284850101ae2da410785910851010e1dd8891000a13f4189838b0ace055c0af88d50736140411f80510356095c054823b0d6a06141db832f00fe08dc213857104662d543038b52800b14c40c284fd06260e2c1db80050092065c091889507760e2c448807f00c6020402180670776224403f806305ad019e44984210ec6163405983cc80c70e144364049912a00142af84fd06260e2c2b3832f00ce17e45fe80a900fe2fbc56e8a911396) (ReplayFast.packedGroup 6 0x13fc5f78007000a2c6c00480170a0206c419a807d154a224400982b10c9a0c74560864b0e9e138c62d8bfd0bf20cdc5d184b70e7e2ee44218723103e2bc40548add121e1bdc40785b3062613540ab815f02e2029c284807f065e120c24088190de62a341398951093e11e42858a5b09690026054811d00fe0cbc11d831308920a24448801b07d62cf409680e9000e004c0e286f700d2014400483dd12f2140428885cd1322142a004c0a9065e04741448891003604b400986f7089208ec03f80e9038a22bc076819d0d02006422180f102ba2cf444a801d08da0c4c4a58281078a26344f083fd02360dfc4bf84df1756245400484fb022a0b9c3ee856d0d46063a034c23b0152047403f801b025a112419786810032110c45780f101da0574074889508da01a40548449047601fc00d80e9038a2cf418983dd0a021734335891b0cdd01a64a58281078a26341fe837f175624540c8401b825e047419780130152112411d828911221a0444a8405124215041eb88c1139e21f4058802d03d6035200bc11d112a02a403f832f0476005c09784490d020dc41b6812b093a07745c983bc802f225423780690252048c03d889115e202a456e889500d2048c00b8a91058a10c44498a21084202cc3b18395009e16c200bc90f000a2c6c064852501922e8c0028b1b152201a40678ac10252005c44a8005163602a456e8af1058a243c5468b0504e607342ae8a210b4a0a341bc401797761b4427f8bfd023a2fbc2fc800516362bc454889cb0a1a2e8c25b889500d2033c56085350e460324054812908de11b460e8add1126108400b811d112a224c2108069024604a462d8bef09fe307400d827106ce0a4c55f8a27066231a404a8a2101660e5414c851c812b2a4427f800516360cbc0548add15e210c419f890f0d5e173c546870d019a283428c848a802f038430d8017008e289c1f9874f11ea101c186856101ad01ee08e889508da01fc197823b0706163c0a68039150e01ec1bd827f012a119a070c005163602a456e8af107ae18b423a80d7951a288440940c9983a13fc5d1811d17de001458d8a9100d2033c56080770e9e138c62d8af11396143425b85350bf211ac40f8487174603245dd89611126046c0028b1b15e22a440548069025204c456e811d17de01f454b851f179e2f4439480df15de0a843a58475153a288455d8aa51006053c2968153022a049c2b440cf81522b744e580ad15e22bfc5898431160a28840e6855c8193046c0028b1b15e22a444e5850d174612dc0548069025204c408e889508de316c56e80ad08da01fc27f85f917de307419786f7058a0c74560853500ee11ac3a7881f09c603245828b0704e6254439781cd0426142c2ae8a210b4a0a3450680cf080e120440c851f092a133c41186d50da61fb424f852d06ce081c1bf897f0d9a29641f140cf8de6206424040c9983a047427f8ba317de001458d80a915ba2a444e580ad058a0c7456080770e9e138c62d8af10a1a12dc29a85f908d6207c08d8069025204c444a832f00fa101c24088190de6147c14e82a1153a0acc55285cf0a3616943578a0d019e0d9c49b80c8819f033451083df0b36166414688030a5a10fc27d811511820a2c40540cd872a15740e284d68193225420e8a9101522b7411d8af1141a13c451080ab04ae013c23a8a810e7101a608d8c1d023a13fc5f78007112a02a457d800516362b7454889cb015a004c44882c5063a2b04325874f09c6316c5fe85f906121c8c40f8af1121e1bdc440846f08da01fc197823b00fa0c4c24088190de62a341d28b05160e09cc4a889ff0e5e0acc109850b0a8201a4552837f0622081c215867108e21dda03ac81906e9019659685fb00c9005e00b801b00e902d615088590ed9029e2848b68814b09a4264844c813b08ec03f80b305020c3a014c0050152047444a8bef09fe0cbc1ee826904c609941898af115ba00a4264809d015602bc510843b015a029c2238023077210b42e580a50061029e00280a915ba02740558a21087602b4264811d112a13fc0148c1d177617e45f78bfd15e22c6c4488ba312ea1ba437c8a91007628341d18aed0cea072c03c8c5b0e1a2b0439185c512c21d3c40f84e30902206454b8285068d02960458123002500c662d8893183a2ff42fc8bbb00621c8c40f82b501522b7458d8aff121e2b0424d874f09c6101c240841b053a290440c83fb08de11b430783ff05fa2a3204ec6af099214bc08e8005112a13fc0148893183a2eec054807f0bf22fbc5fe83dd04d2098c1328af115ba08ec58d809d023a225401480a906260cbc01183dd12960e0c03f8893014e163c1db84bd0e8502764488ba30d6a25d437480a70df22a4401d87bf141a272c1d180d515da2e7c33a80ad15fe01e462d8ac10e461b441ec874f080e0474002889509fe224c60e8bef01522eec33a8b1b17462b744e580ad07462bfc56086d107b21d3c2718bfd0bf201e4391881f072e0e1c448832f08360a7404e81bf129607043e78b5b12de0ecc03380e105160ce408c88110e321984229844b021e0c5a04ec0050cea047444a8bef09fe02a456e823b163608d408980e308de06943868961152e20642404089800a08ec11a84c900fe175459680eb0ef220ac047408191260e54520841b053a15842c682f50f9e252c09b80b88053)))) (q (q (ReplayFast.packedGroup 6 0x2a456e890f062613540ab815f02e2029c197803f0012316c60e84ff17fa04745f785f9000a2c6c0088ba3002e001c28081b1066e12dc19a8aa5144217ac18e8ac10a6a1c8c40f84d502ae0c4c0af81710152029c448800d00fe0cbc56e807d15e207ac506870f00ee1d3c271804f00b6307408e84ff000a2c6c0048017000e14040d88335154a28842f5831d158200445d18bef15e222440f58a0d0e1e01dc3a784e318b62ff42fc8337096e14d4391881f062613540ab815f02e202a4053832f15ba01f439d89370ea62a7401e405b8152006c0e68011112207ac37b80070a020f8418984d502ae04740af8171014e005c407800d00fe0cbc11d83b9020a0f3405d8463070a141433682df0d06142c36f896a809f2c141b1894b0e7624dc3a98a9d0542147c40c8480807f224c5dd86d107b21d3c271803f183a005c00480070a0213fc5fe811d17de17e40028b1b00222e8c0d88337096e0cd455285eb063a2b0429a872315e202a456e890f11262eec36883d90e9e101c44a842100360f8418984d502ae057c0b880a71122003419785190f26058c0b48167009e0a2c48582c30ef22d2c02d801711262254210801b076605a41fd405b9482252c1dc810500ca118a027c89508da01fc00288c1127e25bc1b283690a82032c0628b4708ba245201fca0d0e1e258401f89370e76001c28083e1023a00340048c5b17de13fc60e841301be2a5c40c8480807f307408e84ff15e202a456e8009002e14040d88aa50bd6243c5f78005163600445d18335063a2b0436883d90e9e138c62d8bfd0bf20cdc25b85350e46207c3a9826f1032120201ec017001214042d981570a120044448880f1746316c08e8bef000a2c6c27f8c1d0906120424f885680370044003801a803b225420e889100fe08ec055825709ee11bc236888501b604ec01d884f1181001e0088ba31122002462d8017023a02a403f84ff0bf22fbc5fe80051636135460e832f15ba08ec03e8af112ea14bc5528335066e12dc00e800700262ee40f5873f05621a4c50688430c9a1c8c18e890f103e2b04325874f09c6120440c86f3151a049458289ff015615740e78b52803b04c4008801711220024407807f065e007458281d50236120c24f821714b6178200ec005163600445d18017112225d419b84b7066a14bc37e84b10012203c006811d112a01fc27f85f917de2ff460e832f15e22c4c56085350e46007451080ab0166095c2ae8b4708de11b40df81d1039a190c532803d083a04ec2fb8a05011900f6203874f0c96108414b80c3072a013c3e780b905fd00760048c5b183a13fc5fe811d17de17e40028b1b00222e8c00b889112ea0cdc25b833515e22c4c56085350e46207c552852f101e003444a80a900fe13541978add047617ac4878a8d00ee1d3c27184070902206437981670252048c08d801d0236203c06f8aef07aa277458c401d952e25845dd81eb0d26034c068834d04521852008c0110252005c004815f09fe047444a805b003a0ae46348005163602a400889ff15e22b7401f81c50aba288421d80ad16262b0403f823b01ce05c455f8c5b17de307400380910612243c01e405b800a2c6c054801113fe2bc456e811d112a00fc0e2855d144210ec0568b13158201fc11d80e702be05c40048abf18b6005c5f784ff183a04844688007012231a4184890f007b1864198401d82be00fc0b8801d038a132c3d4852f001a00f201fc011001a0474054807f09aa0cbc11d83130046252c1db80e8807b0ee41e681051659007600881290025004608e8383001a002400b889500fe0cbc00e813f00221b942a086ed082600f4002801d038a15742c7838300fe057c0a2897702e213543d4870109961e042be8545125a245a01ec8930026108415a813101421bc4217401182be00740a28895000a07142ae897702e2163c1c1807f09aa08ec01a815b0f521c04008401d823a1354197831300460edc08e8895000a00344a5855d04760cbc054807f0706074c2c7801709aa0764505806b177e077c3d4836516de007406e810507ea023c01f803d00ba1464163857b07ee062c282809f00e500fe03f894b06c600141c1823b01ba2d1c1fa805b022e09640f582e2803b1ea42c7838300fe13540ab823b0a660ee41f0850105d600462658781082215f2006c11d112a02a403f84d502ae057c197823b06260f740588171014e00340748011057618ba008c005112a02c411d800d046a0934359846d08de02a403f831309aa055c1ee815f02e2029c1b180e90a022244008801d0e6e1cf433f8a530cde13e42e0401d91261084160804d11ea02e410c83168023005c448880f001a0c4c26a8157023a0f74054815f02e2029c058807f065e08ec00882c30dee24ec4b88893059228cc14586448023005c448880f000a047444a80b10476003411a824d0d6611b423780a900fe0c4c26a815707ba057c0b880a706c614040d8832f14be190c14586c70972230416486490cfe067c01f8417155d0036004801707ba14040d88337066a2a9418984d502ae0474054815f02e2029c62d84ff0bf222545f78bfd000a2c6c60e832f15ba01f4578800d11222e8c25b801d039a2c145898ac10a6a1c8c40f80111126192c158874f0c9a138c4878a8d0de62064240401d87ba006a008c89500220dba00dcc1d023a) (q (ReplayFast.packedGroup 6 0x874019840f07ad002e27f8bfd023a2fbc2fc8005163602a456e80071546002c23e832f003600ac00e8ba30a6a1c8c4488895152200343a7888f00fe13540ab8c1d04760c4c0168893072a003c3478a0d0f2614643578407053a006401584ff005a224c1ca832f023a30740af8007001a1d3c44a80a9003600744488bfd17de17e40028b1b15ba2a8c005847d174614d43918407151e2a44007868f141a1e4c3b180b3015608ec3bc856f006207140b88235095e03bc04080448063001c0c1888e80332e740de80ff028a17240538093115a135a007c02b09fe00b444983951776316c08e800d0e9e30742718bfd17de17e40028b1b01522b740038aa3001611f4197801b003a2e8c29a872309ca02ac03e8a911396193444a888f09aa2bc454e84ad001e258414b82bf007a021400c803101be024c54b8074805b316c08e84ff001a1d3c60e84e317fa2fbc2fc8005163602a456e80071546002c23e832f003600ac00e8ba30a6a1c8c272889100fa2a444e5864d111e2bc41598481080e2a7425688190de6147c1ca829d0542001c44788230b9e27fc197811d09fe006c015801d112202ac0af823b0d5e133c0f587a90bae2a0445a8a2d0e4a135c156850505561602015caf101522b7403e80071546006c54889cb0c9a243c08e84ff001a1d3c44785f917de2ff40028b1b183a0cbc510803f0d5e2aec3918a9d095a00a401580b1015e00b40208819009207ac50680b50b3a147c29e8ba2809313fc60e811d00822064054801b065e00ac01680af0162001c447807d15462a444e5864d15e2001458d8a21157612b456e8a9d17fa2fbc2fc890f007e1c8c006874f11262eec1a382a10e522a5c29e899480830474054801b065e00ac0168c5b000e13fc006874f183a138c5fe8bef0bf22a8c5788add00fa2a444e5864d121e00fc39184e5090100b6058889508922bb443e80bc8057001c447801b0d5e00a408e84ff001a1d3c60e84e317fa2fbc2fc8aa315e202a456e807d1522272c326890f007e1c8c27280051636288455d84ad153a225403f823b005607ac506899d016a2e8c28f82dd1032120462d86b908920dc44c0836d0092229434f402b800e223c00d811d09fe00343a78c1d09c62ff45f785f915462bc40548add00fa2a444e5864d121e00fc39184e5000a2c6c5108abb095a2a7444a832f11262eec016811d112a02a403f84d5065e08ec1c1858f085a00e41c48ab113fa0ad406e805d0ab62efc372854103a201c4376802a805b2e8c4b0803d001e0ebc62d80310c362a5c40c8480801f2eec4b0803d0032224c44a846d015201fc002823b005a003c0df830713de048c11c8b4718b61114080846f006200cc02c817508021b3402e89e300c225fc23d83a6805b2eec4b0889517de00b40208c5b0062186c54b88190901006644a807f047600641e38c5b006100f65f78271152e206424086db18b500c65f78005163618b4150851f10321202016c02d00660f541eb4029823a2254236807f09fe0cbc11d88910706163c216803907122ac448180dd01a6023c085810300ba14643c88bbf0dca1504449844500da1b2c15a81f910e9006e08e84ff01522b740038aa3092622545f7800515e2006c05880af015628840458029000e004444740299122111c02780308037047427f800d0e9e001458d80a915ba001c551800b08fa01f4578803d0036057c003888f02ae2444054811d00fe225426a8005065e08ec1c181b10a0200a40e2823503a6093c12d846d0072102c12e80fb0d6e228454381a90e6900f6510808b121e016c01e846480b7001c44786af02be055c488807f09aa08ec02d8383036214044bb8029038a02240318007111e047422381b10a020f7460e8895080e106c52083ac80c7224c38082cb09cd016e003888f00222242027c0070aed00fe0028b1b01522b74005847d00fa00f629a80f70a862e9400bc1eb002d006e44880070022223a006c11d065e003400d801d003602ac08e800d0706001c447807f17de055c0af823b122206c40088501093608845c483d2803b02ac1c1807f112a08ec01c825d07121adc372401b815204740038aa3111e2fbc0028b1b15ba01f45788a210116243c00d8a91036200442808ba50936088400b80768037001c510808b1546223c08e8bef000a2c6c0548add00fa2bc455d8a9d095a21341da8539141a02d200bca0d024900464ba8062801b04745f78ba300ee22440038aa3111e02a40028b1b09aa057c56e8af10012243c2568a8d0e52289c3688bbb05662a440d885788013001c551888f00fa19344e58a9112ea06c42804007802e00240088891101e2e8c0068c5b023a225427f85f917de2ff40028b1b09aa055c0af8c1d065e0c4c578800702e2140405383e103620cd419b84b7003600f4059855d079a073439d8b0516262b0429a8723007e007427f811d007a006c44a80050aba0734532832f062613540ab815f000e05c4053850107c2003405983cd0e7630745f7800918b6004400b81b116360cd45788b0516262b045d18337096e14d401f83d70c961084398401d8e9e101c2fb81eb003900fe12b8b45176a2afc20e864b18d20cc201ec01b0252002462d8c1d09fe2ff408e8bef0bf2001458d80111746005c003850103620cdc25b8335154a28842f5831d158214d4391881f15e2) (ReplayFast.packedGroup 6 0x411d88931702224427782c3015201fc1c181b703c616e421f800f006a001c1e582e4801f000405481b7047601fc0f3889100360e741c1889307ae2a1c14986ad0506088c18d835106060d3c0178be3013608b2006c001015206dc11d805f087e1522005c6fd0df600261898018800f0b0c14587051371000644a800f000e0c4c52280010f521df438086ff02e2159a000c11b148a001c00488930002224400685470a6e10fc03f8383002e11bc44980a9000222442368a45000e070c11d8547087e01fc0f182750a6e0e0c07482b5001a10840078005002a02bc005824d014600740008891002a224c006800904a6104a00ec2f7135a15140bd88f4802f012c13f893e8013046c0038a45037e08942a34001948a001c000843f0a91000660e8025002e00045788009144210ec28680a915ba007450681cb000a2c6c560847f000e003c3e187a901ee11941898567028a04cc35a89291126068c3a78397038601fc006823b01d2101c14e89b50a820d24343832d11261f3c21a822c804b02a403f800f000e08ec1898a450386159c00b814502661ad422489290a9e0f0c49f400180022834522801d8f26003c00383130ace148c0bc8170800300945dd80051636002451080a915ba2bc40e58ac1000217145f78a45002d0006007800d000a2c6c004800706262bc4387801d154a2a444ba81b1148a070c2b3813302e21ad42018001125200aa012c007001e1ea452287c2803b001458d8009144202a456e8af10cea1c32007c52f000e2914189856702e200b4448827b001a14cc11d800f148a14bc295829509d202a428c807f000e00744048697087e248c26280570086257413583130ace02ec44984e1006214cc11d800f148a14bc295829509d202a428c802d087e01fc003801d12ba02ec19688911012248c2628025028d00c658b804d038e08b2016c5330476003c522852f0a560a5403f8519000e00744048697015210fc2748923098a015c0d08042803b003411d800f112a0f04126852f000e14cc52283130ace05c4000852b052a10fc054807f01d20d8c274846d08de051428c82c30df60bac4488893070609d4051400f8a5e14ac00381c5148a144a006ca45000e0c4c0208893001a01044498895000e0c4c2b38133028a2bc40548add00122884045890f111e1abc5518005163601f45468125160e283432985190806106401b8a2c801b00342838bee801b001c18985670266070c00780a90012223c11d8031003a0294006829502e210fc03f8001070603a40d083f5038e0ee200ec031000e0c4c2b38133028a070c007823b01520074299852f12ee003414a8001087e01fc1c1803c803b2ff444a800f056a001c1898567026605145518af101522b740048a210116243c0028b1b087602b418e8ac1007e30740168bbb15b2171424c80390f3600743a784070f86106c03382cd05aa09841fd87bd0a8d010600383130ace04cc0a281c3001e08ec05487a905d6148440486bd0a6614bc4bb8385001a0a54000843f00fe00f607481a107e900e600383130a0d00c600383130ace04cc0a280a915ba0024510808b000a2c6c21d80ad063a2b04447851908060ed401880090a32001c28187a50ba615143c14031803a00b600387a90a4100760028b1b01522b740048a21087602b4045831d15822e94185800f0f422a8c578890f007e30745dd860f12c21ec426084e309ca20642c2839f0901006e2368894801f003c0038313148a141a00bc3570dfa0032007c0091442022c44780a915e2001458d8aa300362a4455d84ad174600744b08add087602b418e8ac100fa2a74448890f007e1abc5f7801708ca00b415b80a5001d00b644a80051636307400380a90e9e138c272802d0e520a8428f8819090200c462d402d912a307400380a9152e00e200ec005163602a456e8009144210ec056808b063a2b045d1888f15e22a8c00d8a91157612b4185807d153a2254448890f007e30740038bbb0c8e07ac50680b505ba130400e8bef0a9a147c27184e5005a00e640c848118b600c62398098805b002426781bb0899007652282d08037291400d4017974622440028b1b01522b740048a21087602b4045831d15822bc44878aa300fa007400b8076803722444478975000e006c0e28145026605c435a8001101225743c9802a803722444478975003500ae03f800704760c4c28481d702ce048c594401d9776224c0548add0012288421d80ad15e2243c18e848e8013002421f8007148a1522004c0a9001208ec03f80e9000e29140e1401b800e05f4289400d89d2001c2a8826d0631002600684f7001201fc055800704762214522801b028a04cc35a88088037291400383130acd00660b88566801b2914006400f8ec2173c0ca400d800e00241898567028a04cc35a895d0012001c0e18895001a001c1898567028a070c13d85490aca089408f83dd0459003644987630a920894116811e801322441c1807f0156001c11d80090dc20a0c13089c70a91002e003823b046a29140e1400991220e0c01c8180800f02a456e823b15e2001458d807f000e2a8c249800b15822bfc589808b06e627fc51080ab001a001c0548add1546124c0028b1b00162b040048afe801b22441c1858f0dc1002e054811d00fe2254197823b003600ac0058449078e2bb44c0809d025e))) (q (ReplayFast.packedGroup 6 0x46c2a4829f053a1fe43f781150f92108c1e486c10afe11640044011823623ba007c001062606dc11d80a903ea046c477400b8002001c44a800d0a66000c3be87a91126223c128895d015208ec236800b016208b409e842116ea003c00081b705260d541a98b20801f11bc3158313036e206c08d81f311dd002e00b8548800700040038895001a14cc0d780af01620cbc00788930006223c128846f00261084236862b03fe00044478251047602a40db839d1666048c1c88bda800700040078893065e001c002889511b2003429981af015e02c411d80a9036e0e7403f86af0006115c5208825010e11bc005800108ae021c14e8005112a23643578157023a057c19780af016214cc03f801103622444448850107062cd4264897b094e007c1f4803b0dca043406c400b80520d0c2368141079a1f3c148871d07ae0e5c0d680330f020a9c3e28385098d000e000800511b21abc0ab815f001a14cc03f8007000609dc13e84f9001600440d88911112214041c184c912f6129c2bf803b10f5002e000800307ce09dc00586b918d2001444a88d90d5e003c5dd8893023a2fbc1978007001a14cc0d78c1d01522b74510843b015a316c03f807d16362a44014834308622bbc57f807915820cc42e28a270b6e1b4455d8ba315460534372400380020054000811d065e001c0068533035e02a403f81b70476000c00c8001000a225446c84c300061abc007889302ae001c0068533062610fc1db82950cbe15fc2ba82bd0b2e0abc1cb87750182052406380450bce0e241eb401981d2025c52b40158b9e002c08d800f112604741978007112a003429981af015e02c4189823b015206dc1ce807f0a4e22e421187f908de2f6c00a80190036000408d8313112622e43fc85cf0a4e108c002889511b21abc0af81530cbe19540b8808309920f6c2ba84bb072e00a402a8033086e14b200dc3b709be077c1b181f503e60d641cb8781070a0d141458279081a11b4121830100360044563814711e9006e44882b5064500660008367015201fc0db823b0a8203941f5843f084a0eda00ac001000a23643578157023a0cbc00381af0626232c1cb8781070a081c3a182950cbe2532007c001023a0cbc0038005112a23640068533035e0c4c3d48693002a0064357875b099e235c3c888270cbe198c007800100fe006c128846f084211b40cf801d000206dc11d80a905e20bbc023835916fe10fc1c0401d832204e40a185410006064a007c01d00022254003800d0a6606bc1978015001e006200ec19310460ab200dc001040e0e0436540198002223c128846f084211b431581ff0fea284200ac001001a14cc002889511b21a4c3d48157065e02bc058801508da005c14a84cb0afa006400083130236171c0028895015208ec00a888f08da23645108007001a14cc23782510f521e040db839d0c622b7458d8545141a006c5468613146a0444146810f172a02fc599401b8002001400680070a66002c46c86b918d2316c60e81af023a2fbc58d80a915ba288421d80ad002a2a942f5830915fe2b045dc85c50661006622b8001015208ec447846d08de094403f81b71482266c2ab8209033e039c029855907ae052c0aa81e4802f00044478251047602a40db839d00fe10fc08f820700be0d8c1b2820503e22e543ee40158002001446c87a9000e003429983130d5e1d6c2678791104e198c0078193057a1442007c4570002001400680070a66225446c87a90f021abc3c88545099e06bc46b8693015e02c4000807f04760d0c0a0885305350036000800511b20c4c054807f036e08ec11a86c30d6607b444781e3087e00340ab82950a5e003c0008005047602a400588950d86223c46c81b700fe08d40f681e3087e00340ab8295099214bc27f81fb065e07dc098824903fa095412586b306260e74365836506760cf408d83b705d214b432f8801100615fc1698583137d003e44989f70cbe0eda006c001000a02a40db823b00fe08d40f681e3087e1522005c001015201fc0db823b0f4607b444a8001000a08ec03f8371000e06dc11a8533016202bc1dc83b10502125c4498693016e2632003c0010626002c08e8895047602a40db839d00fe13fc037815702be0cbc161801700020c4c005811d00de22540ab815f065e02a40db823b0706003c44980070dfa1ad40b883e1014e008c5bf800d0799001e000800f1126002c08e801b070608ec05481b7073a01fc44a832f05860064000800500160cbc27f88950706006c0078893002a163c46c87790ef6055c161843f052a0aa42be800703ea07cc2aa80210d95001e000811d112a00140db823b046a224c054858f070601fc19782c3000e00044498383112a06dc11d836b0719001e37683b90dba24b4060800716de0fb435f401980be03a41b18a0b16de08141b2846f10e9005e44886fd0dee1ad40b8889307c2029c074809706c6295c10281ed03ea07cc00686cb079a0d9414b8359072611b41058301082a0be43158051004e014c2c586cd11e10056000823b015206dc1ce807f049609540f681fd03f6078c3658365067a0ba2007c00106260014005811d00fe055c0af832f036e08ec38082eb02e20f84053802306c60ee40f682348017002c38086ff0011003605883a88017000411d81b7001622441c18893058600341c68894800f) (q (ReplayFast.packedGroup 1 0x40038005015206dc11d831311b2003429981af00061df41d583970f561ea4449800f00160044000800f0626159c32c865d0cbe07b40f881f306b2) (ReplayFast.packedGroup 0 0x148a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000800000004a000000820240020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000800000004a000000820240020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000800000004a000000820240020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 45, 53, 59, 85, 87, 90, 123, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000800000004a000000820240020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xea1b432863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e434859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32462845)) (.fork (leaf 0x1da1f43682d) (leaf 0xb7567236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d45a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746d89d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x54028)) (.fork (leaf 0x1822c456891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ae34c63897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1e43a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23a46c879)) (.fork (leaf 0x15229451885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19a27446885) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x2b5)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b235469895)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ae32463847)) (.fork (leaf 0x10c16f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10d1f7)) (.fork (leaf 0x1c22844e821) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a44c889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2cc51893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822f458841)) (.fork (leaf 0xe21b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b458871)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23644c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45282d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15687c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c31847) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a452889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a31442845)) (.fork (leaf 0xfe1c43784f) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x15226444887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x73)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1822fc5e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45288d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1131cb)) (.fork (leaf 0xea1942a835) (leaf 0xc6585308))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2a452885) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da394718a5)) (.fork (leaf 0x12223c46889) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a432849) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c62ac538a3) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a23445885) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfa1c43684d) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1be36c698cb)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4788e1)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a25449885) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc216428849)) (.fork (leaf 0x1f62ec5989b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x181efc2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea19431825) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1622a453829) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x19231442845)) (.fork (leaf 0xfe1c437867) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e23c43883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x43)) (.fork (leaf 0x1e22c454891) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1d21a424829) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b62744d88b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3785f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432855) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433849) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1b22844c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ea354698c5)) (.fork (leaf 0x10317b) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x1e21c437851) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1c629c528a3) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x5209404805)) (.fork (leaf 0x1161b3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x20230458841)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c458871)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12781e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x107145) (leaf 0x10f1fb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x820fc1e83b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x18c7112ae)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0xde19c31827) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d22c454889) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762d459833) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1822fc58841)) (.fork (leaf 0xf61ac3184b) (leaf 0x119882))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23bc58871)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2c45682d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xc216428821) (leaf 0x15229c14827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219424829) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1be35c698c7)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1c62ac51883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a24446885) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ea2d452835) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1da1c43682d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105209411822042804) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023e4708c1)) (.fork (leaf 0x1e2304588af) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f21e43b859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc21742884d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda19431825) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1aa2744a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2384688c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1622a453889) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa32462885)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1161f5)) (.fork (leaf 0x14227c4d88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e23c44887) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1822c454891) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a424829) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21d42a835) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a29451885) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2cc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b9)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xe21a433849) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc36851) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1161f7)) (.fork (leaf 0x1c230450899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1201c02803)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21dc2b837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x10e1a5) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfa1d41e835)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15787e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x15229444885))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622a452829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1151c5)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744c891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15226444885) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x1762d4598a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x11419b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1da3446688d)) (.fork (leaf 0x108175) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ca2a452885) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a22444788d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x1c628c31823)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45582b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c629c51883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c50861)) (.fork (leaf 0x15a2744688b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11e21c07807)) (.fork (leaf 0x1ea2f45a835) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21b42682d) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1be36c6989b)) (.fork (leaf 0x14a23444885) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f4708c1)) (.fork (leaf 0x1822c4578a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2a453827) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2644a885) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf21a42c849)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1558fa)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xde1a433863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a454869)) (.fork (leaf 0x16e2644b893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15229c44829) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa33462885)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23746a89d)) (.fork (leaf 0x14e25c47887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x64048)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61b435863) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x12223c4380f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x63e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c24829) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1151c7)) (.fork (leaf 0x1e21c436869) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1151df)) (.fork (leaf 0x15626c4788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10815d) (leaf 0x11221404805)) (.fork (leaf 0x1ea2d459895) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21b43284d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1141fb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xa213424845)) (.fork (leaf 0x1762cc5589b) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(finish h)⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x18ff182b0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee19c31827) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10416f) (leaf 0xbc571238))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1c23045089d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15222442809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc59893) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x2023045f841)) (.fork (leaf 0xd618c2582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b474871)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1e43b837) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29442825) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21c434829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1be35c69897)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1131ab) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x2023e474879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d639471863)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12223c0880f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3105209411021441004) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x42004)) (.fork (leaf 0x1622b454891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1f21e43a869) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1622a4538a5) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d2394648a9)) (.fork (leaf 0x16a2644a885) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234466891)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x15229c52829) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1c43786b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1e2304588ad) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434849) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1762744d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c51863)) (.fork (leaf 0x13a2344280d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x2b7)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xf21c434867) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1422644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc36869) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1822844c891) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444809) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2cc51833) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023045e841)) (.fork (leaf 0xe21b43582d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c474871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x16a2cc1a833)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c31827) (leaf 0x13225444885))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b887) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0x123896))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfe1c43782f) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf3)) (.fork (leaf 0x16e2d459833) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1822fc5e8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23bc76871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x17a2c45682d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1622444788d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1422741081d)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a432829) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d2364688c9)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc057923a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a23445885) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2d452835) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1c43682d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x113183) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc3a859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2a453827) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16a2744a893) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe21a428849)) (.fork (leaf 0x1762cc4d83b) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf21d434865))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c49887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22a453889) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14e23c43883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3)) (.fork (leaf 0x1e230458891) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde1b435863) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1ec3783f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15a2a452885) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x11518d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x2bf)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433829) (leaf 0x1fa3745e89d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1131c7)) (.fork (leaf 0xe21b434851) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1c62ac528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x9211404805)) (.fork (leaf 0x16a2cc52835) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20230450841)) (.fork (leaf 0xfa1c436865) (leaf 0x11a884))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e234458871)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12789e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x110a1f)) (.fork (leaf 0x15229c51827) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x158880)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee19c31847) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e25c49817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f45e87d)) (.fork (leaf 0x1622a444829) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32463847)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1922a444885) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762dc598a3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x2023045f8a1)) (.fork (leaf 0xf61ac3182b) (leaf 0xb0559232))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1422744d88d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c236464899)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x120810))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b452885) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a625449883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21c434849) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b45686d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778df)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6989b)) (.fork (leaf 0x3105209411821441004) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233464891)) (.fork (leaf 0xf21d434859) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53827) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a815) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe21b42884d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23a454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e234464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1d22c4548a7) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ca32462885)) (.fork (leaf 0x1de1c43786b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14e23c44887) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x60040)) (.fork (leaf 0x1e2304588a9) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21e434829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a29451885) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x2bb)) (leaf 0x1fa3045e83d)) (.fork (leaf 0xe21a433829) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19231c43847)) (.fork (leaf 0xe21bc34851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x15623c4688b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10a20c02803)) (.fork (leaf 0x1141b3) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822c450841)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23644c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17e2c45788f) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1161a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1578fe)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0x19231444885))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a452829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1c43784f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x7f07e)) (.fork (leaf 0x1762d459893) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xde1ac3182b) (leaf 0x119802))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x11519b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622b44682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3346288d)) (.fork (leaf 0x10c175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2b452885) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a625c4a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x7a0d416825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21a432829) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d43685d) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762ac5182b) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1f23d474879)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xd212414809)) (.fork (leaf 0x16a2944a835) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f636c698cb)) (.fork (leaf 0x18a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c4578a9) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc34859) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c51827) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433863) (leaf 0x1e23bc3886f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d22a453829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca33462885)) (.fork (leaf 0x1de1c437867) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18e25c47887) (leaf 0x129822))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1101bf)) (.fork (leaf 0xda1ac3184b) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x1b62744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1ea1f43a835) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2a452825) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394718c5)) (.fork (leaf 0x15e27c4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [55, 56, 119, 120] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21c434865) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b22844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a232462889)) (.fork (leaf 0x1e21c434851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c629451883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x116a2b)) (.fork (leaf 0x19626c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x5a09406805)) (.fork (leaf 0x16a2cc4a835) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x400608be1702c050040)) (.fork (leaf 0xe21b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1161fb)) (.fork (leaf 0x16e2a453887) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225449885) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x19231c24847)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e25c43817) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1d22a444829) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae32463887)) (.fork (leaf 0x108a0f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1822844e821) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x15226448889) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc59833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1c43686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b468871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23846c859)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xc958b240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ca2d452885) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4b893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x1da2b43682d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1d21e438869) (leaf 0x2023f4608bd))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622b45588d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1e43a865) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e46c879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a27446885) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32462885)) (.fork (leaf 0xfa1b42682d) (leaf 0x11b886))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x4c018)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43a859) (leaf 0xd0599244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x15229c52889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2644a885) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x337a023c04719a102ee05d8cbe81b702ec65e4093812632b206cc093195500960128c8281af009464040af815e31c206ac0af18dd034680f8c5a806b00d45be40cd847a2e0a065c18b170103265ca80c994e62b0a060cb850183192c060cadd0ff502de5c680b785a202de19a82fc80033d34000c0011e9d0266709809981323852009c0b10027352c009c013016d02c604880b181620302009c0b10027004c6914091818e02460488d0281630244058c0b11a0d031e67d80c799fa030e2fd8b7e8183347c060cd291a61024604880c1800633ca048c091018302546714091808e02460488cd2808f02ec023c047198102ee65c80bb9976020e2e1808381062df2008c0b5002300446ce40b59b1e02d604d8d908023004405ac013016b02c405acd8b016b35ec05acd29016b02d405dcd330177348405dcd230177344c05dcd05017733f405dc62316fd02d604b80b5802202d602380b5812202d604a80b5816202d600180b59b1602d669480b59b1a02d66ba80b5817e02d66b080b59a9202d605a80bb998202ee66980bb8176030667180c199e6341a05fcd7b017f35e405fcbd31aa102ee02380bb812202ee04a80bb800602ee6bd80bb9a9202ee6a580bb9a7202ee69880bb9a3e02ee05a80bb998202ee66980bb99c602ee67980bb9a0602ee32c8cfc816b34e405acd7b016b196c65d4011812e00460088d76812f35a404bc0971ad5004600880b5816202d600980b59aca02d66b380b59aa202d605a80bb9a0a02ee69180bb816e02ee6a480b99a6e02e65e68d38816f34a469940b59aa202d667d80b5979233f2009c0b10027004c68540b1816202d60018cf4816302c405ac09519c902c604880b181623352008c0470021024602380918122330a023c047016b024c6574047808e02d601280b5815e02d664c80b5993602d664880b5992602d664180b598de02d663480b5975a31aa008c011016b024405ac0b1016b004c05ac003016b025405acd4f016b34a405acd33016b353405acd39016b330c05accd5016b339405accf5016b342c05acd23016b341405acd07016b33f405accf3016b338c05accd3016b330405ac65f1975004e00980b5800633da009c013016b025467340138162004e0098cd681630244058c0b7198d024604880b1812632c2048c047012302e464f4047804a011e05a8c84804b31f4012c09118fd004600880259a5234d2008c025002302dc008c0130023000c008c0950023024c008c0b500233494008cd2700233444008cd130023011c008ccb10023331c008ccd70023339c008ccf700233424008cd0b002333f4008ccf500233394008ccd50023330c008ccaf00230044058cc8501633264058cc93016318945bf401198fa00460088c7e808f02e4023c0b5008f3274023cc9f008f324c023cc85008f011c63f4025816200960018025812a00960098025816e009604980258172009605a8025815e009668680259a1e009667d802599ee0096673802599ae00966628025998e009665c80259962009664e8025993e00966488025990e009601280bb98d231ba05bc093016f02fc6594093994e024e0498ca88163000c058c0b119f1000e6758003800633b2058c095016302c4674409599b6025604a8cdc8163004c058c0b119b1004e0618013817e004e66480139996004e65c80139966004e6538013802632a2058c0b1016f030c66640b1816e02c60588cb6816f02ec05bc0b7194902ee06080bb8176323a060c0c70183030463d40c7a056031e8148c66818702c4061c0bf196902c605b80b18162328a05bc0bb016f02dc64640bb818202ee05d8c78818340a4060d02718c902fe05880bf81723282058c0b7016302c464540b7817602de05b8c768177409c05dd02518c502e605880b9816a3222058c0b7016302c463a40b7a04a02de8118c60816b02c405ac0af18e502c681180b1a042317a057d021015f407c62e40ad9fee02b65c88ff48017002c77140a980163b82053c00b1dbd02960058edc81473b6c005cb891dad0026004800b9812002a050c0090143301c00540078012001e602800a800b0014003cc01000d027e002809f97fe001a04ec005013b2ff4003409b8012026e5ea800a80070014001cbc5000d000600080039786000a04cc00101332f0400140978002025e5df8002812b000404acbbd0005024e00080939772000a048c00101232ed4001408f9726023e5c58ba2811b2e44046cb891741022e5c5808b97262e7a044cb8901132e445ce40879426002a03fc9e3001501e64bc800680ef25bc003407392da001a038c943000d01be4a0800680db24fc003406b927a001a034c93b000d019e49c800680cb24dc0034063926a001a030c925000d017e48d800680bb001c02ec9170009016e003805b922a001202cc00700b3244c0024055800e0156487800480a7178c003404d8bbe001a025c5d9000d01262eb8006808f1614001404588ba0022021c45b0011010622b8008807f114c004403d88a2002201dc44d001100e62258008806f1074004403388320022017c405001100ae004802b87ee002a014c00900530fc400540278012009e1f7800a8047073c000401f8246002200ec1210011006e08f800880330464004401781fe000200ac0f90001004e033800080230114000400f80820002006c03b0001) (ReplayFast.packedGroup 6 0x9be3fd8b8484db1ff45c2426b8a062e520c4c189170106060c08b8084cf1f5c5c14265958a2e52131c801170909863ef8b8284bf1f745c1425d91722e3212dc565172d09662b58b9684af22fc5c642558a122e52129c63116fd094618c8b8e813b02741ac424f8c6e2dfa016c02d16f9093645e8b8c849722dc5c6410f834e043a123c1e1048f1e7c5c14243867212c2120c59916fd08fe46c8b8e830f02744974115822a061a11ecb81047b10f40c04025804a325a11dce231c4908e67118e26846f388c71442359cea39e2119ce751cf507c60f88ea2846307c475241ef83de3aca117c1ef1d6907b60f68f7083d707ac7cc41e983d23f020f2c1e51fa100260048fd8844b388c71542239c4638b210fce751cf9087673a8e7e843739d4740421983e23a9a10ac1f11d51084e0f88eaa842307bc75b420f83de3ae2106c1ed1ee5082e0f68f74840f07ac7cd420583d63e72101c1e91f8507fe0f28fd283fb00247ed41fb9c4638ba0fcc1ef1d75075e0eb900e8027004c6d641c983923ff20e0c1c1200500460088dc683ef1e0c258411589be045608a8b9483eb25945bf40e7827a2df206ac987035502fe5c080bf830202fe09f80188177192c0a440b58c8602d6325808a815f18c4057c19b015f17e40d5409796fe025e31880978c76025e4a6809792ae025e026808a812734a469740118022004e05a80138026024e0488093818e024e0018093812a024e02380938176024e0498097804a025e64b80979926025e5c08097812e02be5be80af80a2324204bc013012f024404bc0c7012f000c04bc095012f011c04bc0bb012f024c04bc025012f325c04bcc93012f2dfc04bc5991921004e00980978162025e6948d2e8027004c04bcd89012f03bc04bcd87012f02fc6ae4025804a025e057809781a2025e62c809798ae025e06a809798d2025e5d38c6a8027025c009c01301cf0394073cd3901cf34dc073c0e703eb2f346a841f183e207d65c281f590323a7a0f8c27b1d3d07be0f781f1970a07c60f881f5970e07d675781f5852e3ab20f7c1ef03eb2e5c0faceaf03eb212475641f19d5e07c60cb8eac83df3abc0f7c1991d5907b67b681ed813a3dba0f5cf9703d7266c7ca41e99f7a07a60038fbe83cb3f3c0f2c1b91f9900267ea800980123f5a0ebd00b03af40340ebc1d703b32b7c5c241d7a01a075e0c8900a83933fe40e4c1c903af2e540ebc4c71ff507267fc81c994ea3fea0e0cfff038340040e0c1c1030f061c5cb41c1838207260e48b9483ab02340eac14b03ab109c25941d3829604420e8cee503a32204773418b831607460c081cf8866067208ecb95023b2e3408ec08b023b04740e7cac5039f01b445b41cd8fb62e0a0e5c005011507267ff81c989be40020e2d0172031070e26e850883833ffc0e0c115200106fe4cc8b2c837b18d45bf4167833a06220abc15702cf059c04641bb9a2206ee30b8d12837310fc0dcc44303732e540dcca0b171906de5c781b791ba06de62188da835f024c05d41ad9dca06b64488ee6835718340d5c615011506a639c81a983422e120cdc63316fd065e0cd8196816720d4059c83b01672e14059c1db170502ae05980ab815606961d781a5876a02220cfc7dd170506760af819d82a602320cdc2ab033720dc5c240578c62015e02b819b8b4a2e320ccc2a503330acc0cccb87032f20f45c140d39296034e4aa808a819f033c069c0d30111065641a8872830f061c0caca9d1705064e18a8b8e83232b5c0c8c523172d063e18b8b8e831b2b2c5ca4187822a061e2738b94830b18ec5bf418395862e520bfc23b170505f62828b9482f32e540bcc9ff158505de33e817798421a020bac239170505ce3c1886c82e3060c5c0416f829612e20b6c237170500c65be8031976200c60188b7c82d72664093409f813e3dea050c0a11f9105a604f8f7c82cb027c7bf416381423f2a04fcf77013f027c7bc40a19f8a02860508fc682431ccc090412f825e3e3a0aec12f1f21056e0978f9282ab3e7c0aac3bf1f4105467f28151892a3f9a0a7c0070815052e244814b890602320a4c7ff1709034e32680d381a62e120a2cb87028b1a5c43641338d2e04ce412886c825f3e2c097c0051f19043e39b810e8257158c095c03f0acd04a65648b94824f28dc5944125930a04964ca808a82472e04091c12f0247054c06541218e5e023a00ccb810033060400cc1830033006408fc033011904764a9811d9292022a08bc43b022d046e51c811b88ee2e3a08cc4b902332fec259406b80d60466024808a822f0d042594115952a04565468115970604562768b9682271304089c4c7166104462b48b96821f1ce4087c19b021f023c087c0a1011904361bb810d86e2022202bcb7f00af013c02bc057021b2df4086c5fd0c61042e2b38b9682134074816400180023d5a083c0011ea904160008f52820700047a8409981323882080c0991c3d03fe04c8e1c81fb026470d40fb8132386207cc0991c2d00460088dae816b02d46cd40f7816a366207ac0b51b2d03ce05a8d9481e302d46c94097812e35d2077c0971ae503b604b8d7081d7025c6b740e9812e35b2009c0131ac5039e0098d60816302c46a340e581623512048c0911a39038e0488d1a818f031c68040e1818e33fa001c00319e1037e0018cee812b025467040dd812a)) (q (ReplayFast.packedGroup 6 0x7265c081c9809e072208fc33903cd0106020811e85571224155c4270971091e16d824791022e3210fc431043d061e43d818682bb0a4c0ae41e7887a12c2072c98701cb2b7459640b983ce02e61238b848023004c008c0111b9502460628091812202e66a880b981720392149cf3905270a4c79d42a99f020aa613d8f82850b3f7c142c11b1fb9004e00981479b3e051e0a38da0818b03145c040e583b20392108c285042308445c642a783120a9e5db80ca854b2a2413242a39dca0a8e16d8ee6829b05340a741d383a62e5a13ec43904f9063e0c782a397da0942150c18d0543311c0944135826a0a7e0ee8216809719dc025c04b0cf50a6e26c817c85333be414ccbef1ded0a5e772829785c23b9a14acd39052b193469b42939e4a0a4e5fb8f2284233b94108c8891dcd01ee070807b9e3201ee799807b841a01ee0ad807b9e2a01ee797821080eb01d403dc07b1731064e1678192851f1bec14742919b660a460ab8db0851f1bdc047428d93322e3a143c817050f2b5459741e183c20a1e0ed826e84bf099c12fc05304bd0a16772828585a63b9a0d0cde5034306846f1402d85a200b6040802c80ff099403fc07f050b2e34142c22f050b310c12e4261970609860d58261811609863ce82608503030c129427d859e053a120c73904831cdc047423b8b7e08e62fa8676816f2e3405bc5bf016f171c05bcb7d016f2e3c05bc04f016d073e06581cf839e060211bc80b046f02d434041619016058605a8176818b3244062c051192502f66d980bd82c236c2044c0c5011302f4044423593fe2e32119c19d02d907360d581cd95260732118c9ed046327dc047422f971a08be5ca822f93da08be132822f80fe092a0bccb9502f3258c0bc422586822e32111c2df029d087e16c814e843b0d0410ec4410961084610582119ec208467af82118422087610c821d9f6203fa0f5c1eb1701085641a8b8483d706740c441e59702079606581e5976e0622028c05103cb09045be41c9888206020b1cf111e5505767888f2682b73bac77d40e19dd63c02051c0e1014504be72381ea81e7391c0f240b1816238da06bc0d71c6d00960128de881d7373c6f440d99b9e37ba063cda51b6d025604a80c6808f011c06cc1c901b3058c058c0d901270574012c15b004b04bc012c0f3004b03ac012c0930161000e012800281c700940714091804a02420ecc0250429011e0128046839300940ec4163804a072206cc02501b10576012816282b700940ae412f804a056a079c025025d03ae01280f2816300940754093804a024a048c091016108560488d4081c7038c10a4003800634f210ac0031a85024e001809283af075c80940ad9fda02b2109cfeb042902860508fe281ff084c7f140fd81fe03f2108c0ff1f51083e1088fa880033cdc00042059e6e083a0fecf0b1e3d07ee7858f208017002c77a40fb83fa03ea0e0c1fb040904267208e56813337e404c40ef9bf20702008c0111bbd039607280ee816302c40844003800634b2068cc6901a1086e63580d0801300247f040fd81fa3eaa10cc0fd1f49027e04f8fa28007000c68b4091800602420ebd00903ad02b67f980ac842b3fc405640a19f6e0282109cfb5014103fe7b280fe84233d8c07f40019e960002107cf490001041e7a38106841b3d1408341059e860412105cf410209040e79f8102840f3cf4081400b9da6002a054cecf0151029e76580a6814b3b1c05240a39d86028a07dce9b01f5081674c80fa81f33a5c07c42039d2a03e2078ce9301e107fe74880f081d33a3407440e19d1203820fece73043507ee738821a83f339bc10e41f19cda08720f7ce6b043d07b6734821e83d7399c11941e99cca08ca023c047046907967308234808f398c023c0471c8907667248047808e38d20e4c0471c71026670780988383384404c40df9c1a037a0d7ce0b01bd037670480dc82d3381c06e40db9c0a036a0b2ce0301b503660b280d881af37fc06c4047808e035a0b2ce01008f011c6f341639bd6011e0238dcc82bb3744023c0471b69056e6dc8047808e368a097c0471b4d03de6c280f681eb360c07a40f3825e03ca063cd7f01e5011e02380c6825f011c6c040ef9abe03ba084cd5d01dd03b66ac80ec81d7042407540959aaa03aa023c047012904266ab8047808e34ea049c0471a7d0246048809281c7038c04940479a56011e0238d14804b00940d74101a0360422068cc5701a102b60e080ad815a0722050c10103f900260508008820304040ff40a181420792080c12f02c5028608080a0825f3eec10141019f7207a207fc0ff040903f607e8206813f027c0f540ff81fe056a07ec0fd02b9027e04f812e81ff03fc7c440fd81fa3e1a04fc09f1f0903fe080816481fb03fc0b4409f81fa027a080cf6b041503fe7b4820c81fb3d9c0f640fb842607e207cc215041d03c610c821081d308c411740e183e207ba04cc09903f5037e080822281bb03fc11240db81fa08da06cc0fb0471035e11d80d79bfa03e2063cd7d01e102566a980e88007000c0634047812a0382001c0470005025606b80de808f011c04a40d781ba035e66780d781b6035e64a80d881a3035c068c0d118d906460c881d884f70df413cc1f51719015e13d805790322e1201ac05716fd00c60188034825704ac5cb427790062e12139c873170d) (q (ReplayFast.packedGroup 6 0x4131c2931e61092e5ca824b929a0a92047ca25011f28cc04740f5901a092a076c0ed01e902ce05c80b38166098a12bc06d04ad05c623e817188d2067209dcb81027705c409dc181027704ec0ce402b804e00aa185c2950005082e10582f8818f10f40694095812a031a183c071035905ce0b98b8681133444044c0891a250bf623482fd88fa07aa022cb8f008b11a402242cf80e2022a0e9c4e903a50b0e07082c39e320b0e0cc82bf9e660afa0e6cb83039b073404542bf800203ba103c2070609084e10981c4848711d412140a7814e0bf2157c339057d0a8e6f282a38482378a07ec95b01fb23dc4dc407b80f603f607080fd85ce03f678c80fc82cb0594184424b96be092e56a829c841f3444107c6191a25034e26e817c814b0294183406f811601be069806e835b013c0d6c051035b2e340d6c0d30335054656e815193062caa037cb8d00df066c037c06f04950026004815182a20aba0ccc1ad033103d615180f480f706b403dc2c300f5011e16780478546011a049c2a301250256151809482b706b40ad40e1835a0382084c2c3041d00961518024801706b400540b1854602c616780b081af0b3c06b401180220426167810886130b3c71d4307835a3bba182c2c31eb9004e0098df480ef01dc6e04303802637da180c2cf1c790bfe1678e3e85fb06b477842fb835a3bca17cc2c31ebd0bde1618f60842301dc6df40fd9e6603f20b9c69702e505ae416816a83a30ce416540fd9e2603be16180ef9e5e03f2072c81701c90046009801181de00460e88011970a0046008821181fe37ea0e8c01303a30684077401380ee004e0098dca835b07440d6cb8d035b08440d6c1ad171d03be6fa80ee832b2e1c0cac80d03290bd60288180859b0cbc166c33b17310af64b182cc80ef01dc151cd7b05470af46bc41ad835a0a8e1518b7c805b00b45be42138426075a179cadb16590a6678482999e360a6678e82999e1a0a6614c8f02824b034c092c125011509462cb82c0808b0944022c045038d063e4cc818e85873d6c161c3471eb101565c180559526015602d805580aa0b0a176c67705db0bb40bb429d965e0a766248b3080c319dc030c06105390bc62d28b7e85df120c25c418796ea2ca2092c125030d00ae5cb802b80560bbe28781d285db265405a42a185422e52175c1c916f90ba65c082e9833a0a9a16ecb8105bb013c16e40858106021604282e98bea19da172cbe1042d063e2e38676807b2e3c01ec03d031f01140c7426b96fe09ae0d5824e806b29cc01a41f581ee060201ac26b006b2e0401ac2e5006b1eec01ac137006b2e0401ac43d006b2e0401ac37b006b2e3401ac1f5006b00d40c0426b970209ae156826b887a09aa159c2b304e50b9e78782e785323c32170c2e117090b9613f82e5970e0b9634b8b7e81772e1405dcadd01750b8656a82e1906a052216fcb8105bf165c16fc59905bf2e3416ec44503010af634d8b7e815b266c0f3409196fe02464a680918c2a093a004c0090159004e0098dda80ef024403b4283857a2e520e5c2830395031614180c482e705cc5c342c185822dfa10aca7504290a9e1538b8084bb28b459441999e26066678a819984ba3c3a0c6c8350331018e031818c85b7096c16dcbe704b10b6622282d986f609aa0e8c21103a307445c742d78d2e0b5e2fb867685ab0ab416ac52f05ab064459842d3970e0b4e417827283332e5c0ccc19902150b4604081c6859f38c4167c0b91c6508ce1198b82859b08c456742a983720aa607b8182805300a4154c43305510b2e24182cb88c212d212ecf0d04bb0a640ad424b84ba092e621824a8593118408f42c783720b1e07b8264817f120c05f40fd820e03f607e82c79ebe0b1e10582c7820a0b1e1498f28858b2a3c13241df83be085a161c1ab04cd098e5c2826395aa098a0b9cb7702e50b0634b82c18bea094a13ccb9504f309e413542bf88ea12c211dc697047500de01b82bf80660442067cd39019f34dc067c295019f033c5c242af80123fa207ac0f5055d0a6e211829a829b0b7c0a642bd885e0af6261825481ff379407fc7351bc503f67b080fd81fa03fe10c80fe852f0a5c77c42bb8bf2022a14bc8a51ded084614b821184222df207fcfb101fd0ae66d982b9851e36c211ecb81047b014411ec597047b039c11e404984a60126024819a837b2dfc0dec19b037b308c0de42139fde084e0a88212856f3be415bc8a11ded0226307808884d30ab4134c4c11651072e13481cb81ca2e12044c6190113072c04442b5905e2e12159cb85056320bc158c83505632e0c158c4dd172d0aa625982a989620aa6236814a853b19dc14ec04d0d010a1608d84b084eb049433d40418036010210ac1b9042b13f40c141478332051e14e827281ef10f45c040c5970e031602b80c584ea031610a827281332e1c04cc80b04e501ee142807b855201ea023c147008f03140234093818a024e0a380928023004404c40ef802203ba001c0c50005038e06280e28123024407b41d9818a076207ec2a901f9028614280a0818f051c06340ff850a03fa004c2850011083e154820e84330aa410c409f8552027a012c0c5004b051c01240b1818a02c60a380b0855f051c6d44077828e36aa009c0131b890136026807780ee022a13cc37f04f10ab653a82ad898e2e520f3c0b50cf9) (ReplayFast.packedGroup 6 0x1765c2805d808e017602a805d824a017602e807582fa01d65b78075857a01d65948075951e023a02ec43d170101564cc805480b3130402cc2ad00b305ac02cc0f700b32dbc0be402f971e00be4cc802f805e01661388b84800f2dfc003c007170101560a880558c96015608d80558cf6015604181c6808f0164023c05d008f17b40f34007800e011e1388b84800f0ab4003c4c1000f003c003cb8f000f0974003c43d000f0a24003c697000f0054003cb97000f0034003c201000f2094003c82f000f00fc003c27f000f0b04003cb6f000f034c003c17d000f0454003403f851200fe34b803f933200fe412803f946e00fe2e3803f847600fe0c7803f83ea00fe0cc803f809600fe5be803f8bf200fe0d581ac800f2664003c037000f00fc003c11b000f0544003c007008f099c023c25f008f1854092403f896200fe25c803f838e00fe041803f8cee00fe33d803f809600fe2fa803f8bf200fe325803f96fa00fe0d5803f835a02fa01bc46305dd00be51281ae804b0ae4012cb83004b02f45c04023932e035200dc1d9003703b400dc0770037084c00dce53003737c400dcdbb0037000c00dc0950037375400dcded0037037400dce4f003707e400dc203003702a400dc011003703ec00dc00b0037059400dce4b003707bc00dc1ff0037029c00dcf09003707ec00dc2230037009400dc0d7003704bc00dc0e90037029400dcf0500370b0c00dc0a3003703cc00dc0470037396c00dc0c71b91005e5cb80179a6e005e14a8017819e005e5c28017876a005e26d8017848a005e124810a801f2e04007c017001f2dcc007c00f00371a5c5bf400f84e2003e5c2800f801e006e13f801b904a0b4a00bc475023d003e00a800f972e003e5c1800f89ba003e0f9800f801e005e0ba80178986005e19c801788ea005e5c0801782a6005e21e803e801f2e0c007c00f002f080400bc22d0285003e00a800f972e003e5c1800f89ba003e006800f83e6003e100800f8986003e0bf800f819a003e00780178046005e00d80179702005e0ce801782b2005e0b880178256005e0e38017802e00be1dc807480371e0c00dc01b1701008e13f8023804600be5b9802f82662dfa011c1f300470054011cb9700472e0c011c4dd00470334011c4c300472e0400dc1d10339005600a801b84e22e1200acb5f002b09fc00ac83500450036260800d904a0036261800d855a0036130800d84e2003613f800d970a00360068015802a006e5af801b81ea006e41a801b95aa006e143801b971e006e121801b9452006e087801b84da006e32e8194802b130c00ac261002b080400ac015003701040c44015898600562608015803600561308015836600565cb801582de0056156801584ba005600a8b8e804702645bf4015867212f2006c271001b2e14006c1b3001b0984006c01b001b130c006c00d002b0054011c16f172d00565af8112801b09c4006cb85001b06c4006c1b5001b09fc006c261001b006c006c201001b1304006c825001b130c006c2ad001b2dcc006c25d001b0394006c2d5001b2ca4006c02f001b044c006c189001b0104006c00d002b13cc00ac259002b2dfc00ac3cd002b1a5c00ac045002b0b4c00ac167170500360c4800d830200360068015898600560208015804600565c08015972e00564cb8015802a00de046803782ce00de0ab803789b200de01b805582fa01560cb805580aa2dfa00acb97002b2e3c00ac1a3002b011400ac1eb002b0b3400ac3d1002b005412d4261887a2e0200dc01b04c30984141c43d17010986100818884bb209412ecb7304b907ae4cd81eb932207ae4cc81eb87ce07ae0f58b8e84473c24130414381ee0622016cb7d005b030c016c14300590216040808596fa021634b808483d70ef4166402f855a07aa003c189000f055c003c007051d0066258801989660066017801882cf059c5c0403b89ba00ee141803a82830504111c46d04450b765a28b9685b324144dc4139970204e609c82dc85931a744dc418d8562063214cc7cf049d07ae4cd81eb8a762ca2089cad50227205c089403b972a00ee26e803b807607ae5c081eb972a07ae0f5829985920a665c7829981ea0a665cb829989060a6616c829885b70ce4142403b807607aa16cc17d05b30f3425942cf85b22e52152c14b054b12d4152c45f03a9049604581258bf204920e2c821028905ee028817b809e0a92084c11502130ac4132410182120402082c1c5020102fe25380be820705ec142400982c600260828009843200267d8800982060022160c80d05a50afe4178098829f11bc0a742a585822df2109cdf101bd01de6dd8076835f2b6c5954199902a066656e8b2a82073ebc081c103013d03860708198825b04b414f415d80920b3a084c213172d00fe0a584bc807700fc01dc03b0971006601c80188207081c081c15d0205028608480a08207040c18240df8606037a009c013035d0a6e18181ae80ef01dc6ec42118422375a083c10705ed041608282f881bf037c17f41af835e0bfa06ec0dd060105a60b48300813302645c340d381a62e5214cc2db172d0a4e14d8b948397015c0e5425d9332097204cc6970131098678d826185323c3a06dc0db0611015602a8260841b083417b40a981520bea131cf13057d081668882059a26081610782058c1e022a000c2050003)))) (q (q (ReplayFast.packedGroup 6 0x17e4003cb7d000f04f4003c007002f031c00bc01d002f012c00bc783002f11c400bcb81002f005c00fc029003f03145cb401d81720076144801d96fe0076068801d90420076069801d83c600760ee801d80b600765c2801d97060076417801d816a007613b801d8292007639f801d80e619ea003cb7f000f2e04003c5f7000f1e0c003c5f5000f2df4003c13d000f0724003cb8d000f258c003c0c3000f012c003c0d1000f2084003cb6f000f00cc003c007003b261c00ec01f003b0074018c18900630854018c2e50063085c018c12d00632e14018c0b900632e0c018c82f01750076081801d803a00c65948031855a085a00fc031003f007c06540079702001e5bf80078bee001e2fa800796fa001e09e80078bf2001e2f680078186001e02a800781a6001e10b8007855a001e0038039842a00e60948039860e0602019cb6f00672e04019c783006700a4019cb97006700cc01cc2c70073033415440338f0600ce08c8033831200ce2588033807200ce01980cf88de0232014c2cb005300a40ea404b971e012e4cc804b8512012e5c7804b8b8e012e5bf804b81a2012e5c0804b9042012e11d804b8cf6012e5be804b827a012e0e4804b971a012e02580cf80f2033e51b81b680972e3c025c28900972e04025c0d100972084025c5c700972dfc025c2d7009708ec025cb7d009704f4025c01500972e54025c677009717e4025c0c30097012c067cb6f019f0354067c0d3019f038c067c0c5019f033c5cb40e39042038e5c780e38512038e5bf80e38b8e038e16b80e381a2038e33b80e38186038e5c080e38476038e5be80e3827a038e33d80e3824e038e51b80e3855a038e0df80e385ca038e5c280e38fd6038e13f827281ab085c06ac0c701ab0ab409340d38172034e0ee80d383c6034e5c180d3856a0732067cb81019f1e0c067c0cf0549006600c8180818b2e54062c0d1018b2d9406240cf819e2e02068c69716fd033e21980cf88d607da066ca87019b2a24066ca71019b29bc066c821019b0334067c835019f0484067cad5019f02d4067c26d04e103361388b84818f085c5f240bf9f4202fe0aa82dc815f038c057c0ed015f36ec057cdd3015f37b4057c0d9015f0684057c095015f0c2c5c2409b9e0e026e77f809b9e36098a047cbdb038d01d678c80759e2e01d61738efe80df04c414f4065972e01965c1806580de0196032807596de01d2037c06f011f10f45ca4075970e09fa037cb6f00df2e1c13f406583862e52017c80b005f00bc176405f84e2017e5c2805f96de0b0202ec29904c901562f682ba809b0994026c15d037900fe4b18250805f17b40204015904a00165bf8005800a00565c680159702005634b8015800e005600a802f888a00be1bd802f8a1a00be138802f84fe0aca00acb6f059d001600a800596fe001634b8005800a00be5c0802f805e00fe003803f830200fe028803f84a600fe4b18278802b10f45c040059702001621e800596fe00160178005970200162fa800596fa001609c8005830200160288005800e00160178005818600165bf80058bee00161728005970a001610b800581720016002801596de00565af801584aa00565cb8015822a0056158801589ba005601f80159706005613c8014800b001c002c02f000b2e04002c0c3000b2dfc002c5f7000b0b94002cb85000b0a2c002c5f5000b2df4002c217000b09fc002c5f9000b17b4002c697000b09cc002c195000b0b04002c197000b0ac4002c189000b2e5c002cb83000b1434002c255000b077c002c227000b0ddc002c10d000b0694002c005009b0634026c12b009b0644026c233009b013402acb8f00ab01bc02acab70539013617e814c808302d413a403f970600fe417819e802b06f400ac015007f1f0405d403b823600ee23981be805f04dc5c0401b8cc6006e0c2801b84a6006e02f801b80ca013200bc0f7096100565bf80158d2e02ba007c19d001f0104007c0430221003614e800d966200365c7800d94c20b6a003c007001b09c45c24007800e00361bd800d971a0036156800d89820036007800d971e003612e800d96fe003611e800d802a003627f800d84f6003627d800d8512003634b800d972e003600680178402005e41280179702005e01d80179706005e1298017807e005e0de80178bf2005e02a81aa800f0ab4003c4c1000f003c003cb8f000f0974003c007002f2e3400bc341002f10ec00bc289002f209400bc999002f2dfc00bc4c5002f005400bc01700372e5c00dc1550037003400dcde30037082400dce430037080400dcd510037404400dc4c30037045c00dc2850037052c00dc4830037061c00dc269003709fc00dcfad00372dbc00dcebd0037401c00dc17d0037040400dc4dd00372e0c00dc1bb003700bc00dcdfb003709c400dce83003501662e08238803710ec00dcb810037062400dc1c900370a4400dc01f003734a400dc0d1003500be11d82ea800f1304003c015000f2e5c003c00f000f2e3c003c2ad000f0974003c007005f130c017c09b005f2664017c825005f03dc017c16f005f046c017c463005f09a4017c08d005f2dbc1494007855a001e26080078512001e4128007801e001e017800796fe001e34b8007971e001e4cc8007802a001e5cb8007801a001e1008007800e01665c1805989ba016602c805d84e2) (ReplayFast.packedGroup 6 0x7a4026c0e9009b0294026c137009b34a4026c015009b000c026d005009b005c026c095009b075c026c0eb009b035c026c0f3009b028c026c0e1009b01e4026c04f009b0604026c2f5009b05ec026c2350099013e0dc804f84ca013e036804f9df2013e0ad804e80f323fc164404f9e5e013e083804f9f5a013e077804f8012013e2208f0c808b0a2c022c1bf008b09fc022c7eb0131008e0b4802381ba008e6fd802381fe37b200dcb730037015c00dc01b0047051413f401b8036008e5c2827080372e0400dc1370037013c00dc99b0037266400dc01b00472dcc011c015004705e4011cb8d00470794011cb8f00470cd4011c00700470114011c0630047008c5c14063971e018e5c0806382e2018e0c982e880472dcc011c05d04fd003e5c2800f8c86003e4cc800f971e003e34b800f80ae003e011800f80a6003e307800f8062003e5cb800f828e003e119800f82da003e007806388d2071a00dc04f0037266400dcb8f0037265c00dc05700371a5c00dcb7300370a2400dc0830037020400dcb7d003717d400dc6810037006c031c08100c72df4031c5f500c7020c031cb8100c704dc031c69700c70a24031c2df00c70064031c06300f308dc03cc2711709013e02b804f9702013e09b804f800e013e5b9804f809e01e65c28079851601e612e8079808201e65c78079823601e6042808e809f0a2c027c057009f2dcc027c289009f0104027c04f00f3296c03ccadd00f31a5c03cc27f00f309cc03cc7eb00f319f403cc05500f3001403140759c8601d61088075851201d66a8807583b201d607680759b7601d66e980759be601d606f80759ca601d60f88075800601d604a807581b201d606e80759c9e01d60f6807581f201d60548075812601d606d80759c9601d60f4807581e201d60538075844601d60008075970a01d6741807581d201d6052807580c201d6782807580f601d604d8075814601d614b807581e601d615180b080e7030c10b400982aa00267d68008809f013c039cc4d0095018e031818280d7046c035c47500d70a34020402f8bee00be061802f855a00be10b802f817200be537802f970a00be2fa802f96fa00be2fc802f8bda00be02a802f803e00be072802f805e01ae0e3806b810e01ae0d3806b848201ae39b806b821e01ae10f806b971a01ae118806b807201ae03f806b970201ae0198b8e80730bc401c406984ca01a6038824e80cb1f9c032c68100cb05dc032c08300cb2e3c032c1c700cb09f408740619e0a01d201fc433007d017615f8b8680a3001c0e2404f80ae2caa025c057165d010602b8b28803f01f400f403f827e053a01cc18b170100b62fa802c8037197400d403388660502018c05705c100be02b80c08057013c015cb7d005717d45bf4029807e2dfa00fc083003f020400fc041171d00760dc8108802f005c00ec069003b099400cc051003306e40c0401784a6005e035819a800f2dfc003c007002f005c00cc019003b00545ca401992c6089200bc017003300545ca40179702005e00c801796fe005e00b801d8bea00765be801d827a0076061801d800e007619c801d971e007600e801f933200c200ec007003b0ce400ecb8f003b266400ec289003b001c00ec339003b2e3c00ec5c7003b2dfc00ec017003b17e400ec0d1003b007c00ecb83003b076c00ecb85003b00bc00ec05b003b17b400ec01d00530054014cb81005317d4014cb7d005304f4014c1c900532e34014c34700532084014cb6f005328dc014c23f005321f4014c2470053038c014c02900570144015c1ad00570474015c22f005701c4015c1b900570484015c12900570624015c0b300570ab4015c15f005708a4015c2210057053c015c02b011900a65c08029830200a60658029839e00a60dc8029845200a61108029849600aa00fcb81003f006400fcb7f003f005c00fc5f5003f2df400fc13d003f030c00fc007003f0ce400fc015003f2e3c00fcb95003f00a400fc031003f02e400f4031904200c65b780d4803f0a2400fc0d1003f208400fc007003f0ce400fcb8f003f171c00fc029003f19ec00fcb81003f2dfc00fc017003f17d400fcb7d003f04f400fc1c9003f2e3400fc01f006301e4018c759036d007e00a801f972a007e5c0801f96fe007e00b801f8bea007e5be801f827a007e2fc801f8bda007e068801f80aa007e0d5801f9526007e0d6801e8053001c014c339005326645c7401f8302007e065801f858e007e115801f90ae073200ccb7f003317dc00bc007002f0a2400bc0d1002f208400bc18f002f0ce45c74007800e005e00a8b94800f012c003c289000f2dfc003c0d1000f2e04003c783000f2084003c007002f007c00bc24f002f094c00bc051002f006400bc1b9002f03dc00bc441002f2e3400bc251002f2df400bc029002f04f400bc2ad002f005c018c06100631d54018cb6f006300cc018ca710063048c018cb8300630174018c26b0063072c1394029904200a63c1802981a200a61448029800e00a65c08029803e00a6129802980a200a600c802996de0aa200fcb7f003f2e0400fc27b003f258c00fcb8d003f110400fc019003f02dc00fc051003f19dc00fc681003f261c04b401781a2005e5c080178122005e0388017858e005e5b28064800f2dfc003cb81000f030c003c5f7000f17d4003c5ed000f)) (q (ReplayFast.packedGroup 6 0x58c004c2070013027c004cfb300130284004c1010013002400dc99105b100660078019970200660028019972a006634b8019801a00660038019971e00665378019855a00661388019970a006602b801984fe006613980198026006609b80198032006e5c6801b8052006e5be801b85a2006e39b801b8352006e120801b84620b1200cc2890033015c00cc697003305ec00d400f8512003e5c0800f800a003e5ca800f8d2e003e012800f801a003e003800f971e003e538800f94de003e156800f84fe003e02f800f9706003e138800f970a003e02b800f84e6003e009800f826e003e00c800f801e0076153801d82f600760b8801b805a0192007c00f171900661448019970a006605a8019855a006600c801b930e006e56e801b8cfa006e0f0807280330a2400ccb85003302d400cc0550033022c00cc24f0033079c00cc05300332bf4137400f8512003e5c0800f800a003e5ca800f8d2e003e012800f8516003e006800f800e003e5c7800f8052003e5be800f8102003e538800f855a003e02b800f84fe003e139800f84e2003e5c2800f906a003e5cb800f80be003e5c1800f828a003e009800f826e003e23a800f8066003e00c800f94c2003e533800f81ca003e084800f80aa003e045800f849e003e00781e6803300cc00cc6970033074400cc2ab0039003602b800d8d2e003613f800d84e200365c2800d828a0036145800d9702003609b800d800a003600d800d80d6003610e800d971a0036010800d854200360c1800d8372003600c800d855e0036006802f809200be0de802f971e00be56e802f80e20492002c05700090096012802f94e600be5ca8034804b0a24012c02f004b0a2c012c81d004b17dc012c697004b01ac012c02500630b5c018c67d00630104018c04b0063020c018c76300631fac018cb850063023c018c137170100961458025933200965c780258036009619c802580d600960128031896200c60dc8031819200c621e8b80805f2074017c697005f09fc1394025804a00be00a8b94804b258c012cb8d004b0a2c012c025005f29cc017c06b005f08745c040278512009e15380278d2e009e4ab8027929a009e0568027846e009e0b080278106009e5c78027838e009e19a8027807a018a012ca73003500865bf802192c6008600a8b94803f0a246a8401380a22e1a003c2ad000f3144003ca73000f09fc003cb87000f015c003c273000f065c003c289000f09c4003c05f000f2e14003cb83000f20d4003cb97000f001c009c46f002700ec009c46300270644009c7eb002705dc009c0c3002701bc009c1d30119001e13f80079d7a001e539800784e2001e7418007970e001e02f80079cba001e72180078512001e628800780a2001e6fd80079706001e05e80079aa2001e5c28007852a001e0ec800781da001e03b80078536001e729800783e2001e10180078152001e0038013855a004e538801380ae004e1398013906a004e5cb80138022004e0e080138016004e4cc8013808e004e1458013a022004e0cb801380b2004e5be8013827a004e53780138556004e10e8013971a004e786801392c6004e0fe8013804a004e7d680138042004e00e8013806e004e24180138026007e0dc801f887a007e25a801f879a007e055801f8792007e084801f84ca007e1a3801f83be007e088801f834a007e021801f813a007e0e3801f848e007e12b801e803b04f400ec039003900865cb8021843a00867868021971a00860aa8021817a00865c28021852a00865be802180ae00860138021806600862198021807e008679c8021800a00861718021a00a008604480219b96008609d8021820200866948021804200be10d8074804b001c012c2ad004b3144012ca73004b09fc012cb87004b015c012c273004b09c4012cb85004b20d4012cb97004b0874012cb8d004b258c012c2ab004b017c012cb83004b0a2c012c289004b0144012c999004b0164012cb7d004b04f4012c8f7004b03f4012c3bf004b004c012c039004b0074012c03f004b0014012c247004b0934012c253004b019c017401d92c60076046801d850204d2009c83500272e5c009c197002700dc009c01d0255001e0038013970e09fa003c289000f2664003ca73000f29bc003ca71000f3144003c2ad000f015c003cb7f000f0164003c0e7000f0a24003c999000f015c003c04d000f09c4003cb85000f013c003c0c3000f085c003c0b9000f3544003c295000f0764003c0ed000f3a0c003ca2d000f390c003c011000f0114003c28b000f09fc003c031000f4044003c173000f0394003c1bf000f0bcc003cebd000f0514003c05d000f0264003cb97000f0414003cdfb000f0814003c055000f1fa4003c0bf000f0094003ce5d000f372c003cde5000f01dc003cdbb000f0704003cdd3000f004c003cdf1000f37b4003c00b000f008c003ce53000f0594003ce4f000f07c4003ce4b000f07b4003c203000f07a4003c1ff000f02a4003c0e9000f029c003c0a5000f3c24003c223000f0184003c1fb000f3ccc003c001000d013e516804f9332013e02b804f808a19f2026c289009b2664026c057009b28b4026c04d009f2e14138404d929a0136023804d8116013614580e4800f001c026cdfb009b372c026c1d9009b03b4026cdbb009b374c026cded009b0594026ce4b009b) (q (ReplayFast.packedGroup 4 0x609b800184fe0006138800180be00060098001970a00065c18001801a00060038001971e0006000800392c6000e5c68003854e000e0b88003804e000e015802c8003007c000cb8100030014000cb9500031a5c000c02500030a2c000c00d0003001c000cf3b000329c4000c27f00033af4000c27100033a0c000c05f00033974000ce430003004c000cdfb0003372c000cb83000302f4000c21100030a6c000ce53000307c4000c203000302a4000cb8500030a54000c1d9000303b4000cdbb0003374c000cdf30003008c000ce4f000307b4000c1ff0003029c000c22300030044000c1c10003002c000cf09000307ec000c0010007015c001c273000720d4001cb9700070554001d011000734a4001c13700074014001c00f0007016c001c20f0007005c001c003001302bc004c09500130594004ce4b001307a4004c0e900130294004c06100133ccc004c20d0013006c004cb8d00133c34004c2b700133bfc004cf1300133cbc004c0090033028c00cc0f30033035c00cc0eb0033379400ccde3003306cc00c401b801e006e5c0801b800a006e5ca801b8d2e006e006801b800e006e5c7801b826e006e0bd801b8302006e016801b837201a2004c20b00130864004c1050013075c004cb9700132e34004cf0d00130adc004c15b0013) (ReplayFast.packedGroup 1 0x800384fe2e1a000cb7f00030004001c01500072dbc5ca4001800a00065ca80019702000634b800180ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000010001002000000100020002000000002121200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000010001002000000100020002000000002121200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000010001002000000100020002000000002121200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 48, 53, 56, 61, 97, 113, 128, 157, 168, 184, 253] 0x2000000000000000010001002000000100020002000000002121200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2f0447a8321177109de4d88bba84eb09b405f42738e761cf45e74271957a2ae455b8abb01821cd439b8bce84df3f7455f8fde84cb27a44f780c084c328346368a0e849309245f7824c84bf0c8428d425d85d6135412dc4cd1826131a12ccb8f13161b8450242578f7e1f145e741eb931607aa12ac8ed0179094e8119025167e2eea128c87d0fba214a122c5470a35090e434884e847f384c714423b9cba09c472f4117822e2ed211ccbc108e6151c117423793722eea11acbc108e6152411742338f0608c63b08758845f14545e040dba01a036c80740b7816e1a945da422d9e863d5206ccfa101b23e8a113d02f044d08ae239859484531b3c5c7885281bb037481c422781ba40da112ca5108962ee2111c59f183e165210ec6bf0ced08563678b8f141508467ee84d91fbd037681980dd2069081e5118206841f1f9c3f280bc8413071c58e42078d8a291c50441fb83de2f0a05cc0b9177507d62648c31099507be4c08a3f141d07b63ee8b69102107ae4c480bc83d31f745e141db8b322f0a033cbbd0936128c03384d5017d041e5db81750a92041a0e0c3190381074e0ba84c2839f2cf458f41cd83aa2eda0e4c00917122bbc5b08ba4838f29cc53a80bc838b1bd45d941c39436284c5e740b9817226d44eb80c083830c5c05d41af8236047405f41ad915e2aec54341ab8b2a06a61db83b5017502e65dd89b1017226d209cc96d0271069e4b68a0a834b4154832410d821a3afa0d1c10d1d7906360868eba8317043475c4189821a3ada072c0e51bad061e0728dd4830b03946e9418381ca37420c0c0e51b9d03f607e8dc882ff03f46e3417d81fa37120bdc0fd1b8505e607e8dc08207040c6d54177820636a20b4c1031b4d059e0818da482bf040c6d141558016366a0a9c1251a8505460928d40829b049469f414b824a34f20a4c09b1a4104260848d10828f0424687410b8216340a095c10b1a0103de679812b01ee33920a2c12b19c1050e5d6864282830b6c45a8bbc827f281c6468a0a8277260409cca3f140904d65dc854705e60dea094c0c50d0625dc33b411382262ed2086ceb300023ad2083c1d1176d009e5da810f004e0452082cd191a361a3c5dd41039b3e031c6d040fd9b7a36fc07ccbb702ed03ce6d68c0d1b5d03966e580cb1b99038e6c58d891aba30146af409f9ae603f46ba400b801636146b98d7501c2002c07d81251b0a027c6998d431aaa002c092809b1b0a027c6c38d6b1ada35746af8d511a8204d469840e19a8e300c6a4409f9aea35cc6948bfb1a55002e09c809f024a351407d8d37021a349c0848d1701ca038c07980f902060384005906320c2329a005c00b196903860708cc28207041466640f981f2336a079c0f319d5038e0718cfa81cb041c684409f824a03ec04d8109021635646ad8d471a92350c6998d351a5234ac6918d111a06040c07b80e519c6339466f8cd3013e3342081ccf319da33bc08181288273049407d809b1ade35c46ae8d5f026635546a18d35026b348468c8bf31a3504ce6af8d5d1a8e30046a4412b8256333c0618cd08257039466941298e0e2ed2092cd39019234ea07dc09b021a349204dc125025203ec07b80e519ea33dc6778ce319ca337c669809b19a104a60858d04824b0424689410d821a042c0838d06821b042468a410b99fa000c67f41099a160314686410781c603ec67c40e381e6038c67440f381f203cc66c40f9820a03e46654105820a041c830905f1949041e0058cb2820b038466040fb81c603dc67340e381e6038c66b40f381f203cc66440f981f203ec82f905d194503ee0058cb081f3038465f40f781c6039466a40e381e6038c66340f381e603dc82e905b194103de0058cae81e7038465e40e581c6331407280f320b2415c64e40f3801632aa072c0e11971038e07180e520b6416464f40e5801632b2071ccbb01c32ebc65b400b975632a2004c00918aa002a06fc00918a6002a06ec00918a2002a06dc009189e002a06cc0091886002a003c009184e002a002c00517be001a065c00517ba001a064c00517b6001a001c00517b2001a000c00117ae000a063c00117aa000a062c00117a6000a061c00117a2000a060cbb1175a2f2a05fcbaf17562f2205ecbad17622f1a05dcbab175e2f1205cc8dd000d02ce443800a815f1d5c00140ad8e9e000a053c6bb000d0296336800681431894001409f8c46000a04dc62100050266003861f0009025e003861d0009024e003861b0009024600386170009023600386150009022600186130001021600186110001020e001860f00010206001860d000101fe001860b000101f60018609000101ee188800480f30c340024075860e0012039c305000901c6181800480df0afc000406d83160012035c189000901a60c3800480cf0614002406583020012031c17f000901860bd800480bf0534000405581960012028c0c90009013e063800480970314002404981860012023c0c10009010e05f8004806702f4002402f81760012016c0b9000900ae03980048053019c002402780ca0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x408412942ada03e094a153d01b0571036e7fb80da85473fd406d418d9fe206320c5cf93031506167c8818481b33e3c06c82a31f35036606c8fa683073b3c0c1417d9d9a05f20bdcecb02f50a8676381668447001c11182a71d8a0a8476a42a7855a3b8a111c2a71de1043674a810c82973a4c0a541479d22051a0c4ce8d0289001e19a8189000e3a2c1118e9a800f001c75443359cea0cc6730832f9c960cb671b82879c4e0756708819b9bfa06060af8de882f3363c04e415f834a066c0c081791b6236340af419b833637720d2cd770347352c6b0405b99be016a0a9ccdd00b505460d1815102a6412a0a8c15120a5068e0d281a302a641220d1c15120a1036e06d900b050e400206dc0db202906360c69009050e3ffa0c6c0db2025062e0c582a31f3d062e06c8faa830b06141518f9c830b03647d44183830606141508edc830b0ab47754183854e3be20bec17d03060a8476d4183855a3ba20bec2a71ded05ee0bd817d05423b620bec2ad1dcd05ee1538ef482cf059c0bd82a11dad05ee1568ee482cf0a9c779410d821a059c1118ea282cf001c758414b8346052c1118ea08297001c7574147831a051c1118e9e828f001c7564145831605141118e9c828b001c755412b825606140708db502f904ae0cd8de0813b02740c1817b02ce36ca04ec19b1bbd016e0a581d5013a051c095814500b50ca6801854b20090c9e7c58f89143e2eea112c225089e2ed207dc5b10b8a03ea0d5cbc30ba606aa0a7c0c7033a05bc0a74273800223c4464889c810f03140478086824b174c0924231818e08c2138cab7157209cc13842c580020b3423182c4843b031410e431b862a0c6c09d8bb886472f0c59c8a6d163d03f607e8bc08643100c618840482531b843e88128863f101c5fc8400863b281c6358a0e862706d460481b6819b032406643118b3a2f0a187ca871779037e06f85f4861b1bc45d9430b8de62eca184c9b31775072652281c8860f00041624305936a2eea181c49b17790c06063814e85ff032c3c040f1818a021a073c0e7176503be0788bb281d303a45d940eb81d62eca061c0ef176500c6061803083af075c5db42fd89462ef217dc49f17790be624e8bbc85ef12845de4077800601da17ac51d17810bbe28b8bc085db146c5e042e58a322f02171c0c70eb10b861be8bb885bf147c5e042dd951a2ef216dc0df173d0b661bd8bb885af2c845e142d5964a2f0a168cb1d17850b3e5418bbc85972c9c5e142c996462f0a15bcb1f178504460888bb4821f043c5da41698b2e2f0a085c0c50ced002600485fc8213136c2708bcc81c305a40708d931b2a362c6c480e3021603846c980e31b12362c6ca87271aea35e46b181091a8e1b446a4410b9766048c5da8d731af2358c0848d470dbe3522070c2b7021635d46b980e1021635cc16582b7059204246b28d4b0296075404e81470256016c0a28cdd17ca337a165c10b1ae60adc5d98d5f1ac60b2408440e19aba358c07081088593351c0698d4885872874367813e85830c7418f80ba857f2f0c5b487dd05150af65028c8b141504ce5e0851d0a362e540994115822a2ed215dc02b017d016e02d8cf08217042c6be425384a640a215cc253204d0ade0858d7e813b027468e41d583aa34b2127c24b181e093a15ac16100da0932159cf2507223c9a158ce5d104e397a157cf6913b23daa03ac35b00ea0d72155c279140d088e74c80f51d2d07667358e5d184a397a0bbcf2512a63c9a0aacbb301d22ffc07341498dba2132099c2791409049617984cc823305d426541138a9203f2082c1d9176d040e0b88bb681fb147461a851481db2ecc0788be301d903ee591896f177503d607a82ab176d03d64418bb481e7088c5e140e5977a119c293849a81ab25dc4b980bc813f2ed40898bf90231026e5048c8f1409002e079817701ca03f407b8dbb02060524082800b013603ec0928d9b1b1236746a38133013e35246a38d8b1b12346468d80d50dce2eca04fcd211a6a027c6a48d471b1636246948d2b01ea1bf45da409f9a8634c46a08d571ad6027c6c04105820a35440aa80e31acd05260aa80e3029235ac6c1800b1b3905de0cd8de481e737dc6fa817701e6379a0bbc0f71b6e05fc0c3814d8336378a07bc177029a042c6c180f7029235b20a6cd99021635f46b98d751b2e362c6038d88821703dc6b48d670266042602e8d4c81ef01740828d5280bb053402e82af0212042c02d80f6855f027468f405d83aa34ba02dc05d00b62ed4676865319dd01765dc8bb719de0174676405b99da016c67740079d4a001c75342ad9dbe001477042a79dda09e477742a385462ed47cb844f1f290a8e7ca82251f2d0a1e7fc853d1ff5094e1299025050e408a129c2531785054e82280df208d05468268009209d05260828d5702a6075407d8d32820b0544082809d029104160ea8d30813b34640828bb3013a346a0cdcdd91bb6066c5e042a19da60bdc768429f812a2eec50e8bb2853b07ac05e88f114090a6e5db81e3009a07320eacd29016e34aa0e8c6310de101865db81d100c20752147c9af17750a361d18399017d0a2e5e18b1d19222c92143c5b305030a045de42838b362f0a038c3fd00e2100a140cb3b0b6e2f0a13fc1fd03fe02ea02dc05b176d09f626a84d7017d09ee5dc8381070a2fac1128bb484f3) (ReplayFast.packedGroup 6 0x47c0908109035d076673681d91c923942234c4750735027604e83d3018111964ba81f7943a281a0f9c1f303ee2f32231c0b101e1117606780d10175116e7b98fe51f023f540c28459884e3f0a16dc86515b60b6a22bc68901810df62a7837c88ab152426144538a92132a014c029017d044637186e10179043e0878bff02210e9e0ce83a6888f1b8c223445196d62ca2200c403185e1002227c8f1064d090e1d58242888f020403e84468897218c346830c887b14c421e400387ee000c05f444790c20eac42741038b0a162c08144458fba2da459444418006107405f4103832e055c1808102887b01040d9443b82e2130a21cc03d01850a7609d8a3f11e60a7221bc13f1771075e5db81d717d2041221ac293048d10ce3678a23140d10c607a87dd076510b636e8bb487ab1b3c36e83d5176506d64308867036907ae37181ea804f10b40138071017d034e06986df176910be7878bb91e5a3cbc0bb8efb054110b65da811b015604520fcc0e9008e03aa0f8ce0d1c1e07c40fc80be80cb06cc03281b4885723a45118a0886df047c0908bcc86d701ec05f420997862da4104436180ba05e402b8d7286b30d6461a8360864f291c36e8a0486130e0c1128a0e8197032c0604237945228d45e74165977608dc18440f782ca37ec5db8de707be03dc7018e1685730c9c1b540d9864e03620c4c1650571016e1e58188800f05941e5805b000e3c6a0bdc3cb02f505f61e5817c868f0f2c1a3412b82ca04aa19dc16501ed057e02d816502bd03860b280e083ab059402d81d482cf016c0b28166850f059402d828684a7016c0b282531ced066e0b2805b033506060b2805b030105e60b2805b02f101760b2805b00b90a8e005833a82a7054c15140db82a6036a156c153055906360a9818c86530ca41b7436d86520db20c2c3270309062e1938f87031510a61948fb2884f0ca47da44258d8e1b2c05e40ef9766047401d80ee82e705cc180441f80820a4c1ca4277943a09da20dce5d0512397a209cbc30fba2dac16844119b161c9c6c4440f8fba094443e8c75109910367f28fe704de3f347e8440b91de286450340c3976603ac5f780c288132f04298819305d90ce606e82a7044e1012005c1650672002c1ef8df8801704ac005432997823eb423c8fae82cb36b40b28dae82a70ca45e0405b82a6011402d4405a08605421fdc6d70d3a042a1fcc54709850fde56a8ad30181015e6c581231b1100d60298057176a291c5dc4031806a00c213bc68d04ed08de62f823687d31524290421d8d3a08720fac27d03e901ae26184cb05d601ac05f43e79fca0842071c16d09ae07d204ece5d1062397a02ec05d01c602721f2cf031e310f8e70687bb1c1d0f867ee8ad51fbd0f7e70681e71c1d0f767b484231ed50f6e7df8fd087af38d471e43d5823a2ed21e9ce5d106a397a132cf6904ca3daa1e8c16305ed0f1e17884c2815302a4066413d89a60f1a09bcd8b1b1204dc09e80be879f0bc412d40098aa600221e6cf611ee50f2e76081411d850f262a382de878f13445e643c5904603021e1ce3d1ca10e761ce8bc0878319fc08543bf977622c45a68276877b2ecc516863f17661a34439830c8503171414043bb92c225745e7414182822eea167c8af059d0ee65e185d701e50ece4268c7510a50ec62988163076206640d943b18a62058c16683ad03650ebe14b8852875b065c05d43ab8f0a1e0c05e43a982ae0e9e0b8830086bb0d74615836086ff2eec3418b4d06fd0c3e5de8b4d11620c3a118c78304610dfe5dd88b106fd09ce5338272874b2aec55e80c0874711e422f8473177a2ce415b43a181ea214a1cfc1e3007f00fc1894273914e09ca1cec2ef18320b7a1cdc2f1060d0e665d98293011e03a21cbc47d08f602ea1cac53902c606c60d88c1503650e4e0ef81e3017d0e4614b8250871b00fc0f181b687170a4c0ab81b2806f00dc0cf8030870b29b453780bc8707287c5dd43819eea3d747a38f4c86ff2eec50c827686fb149c18a82ec86f73d2c7af43799e963d6a19bcf291e790a8677f8f148313062415043359cc639da198ce631cf90cbe71c8e4c865b38e4729419b833638a20afc15f1c09088e6f58e0482cf057c6ff41459bd637fa003c223028a059c0038ec88447088c7804145850e051419a8e8e850f094c1988e7884a707541978e6483ab07541968e4e83ab07541438e3a83ab066c0ea8e2a833706040cd8e148303057c0c08e0082bf05e40af8dec8467031c53787e50465069652b864883472e643a4405d80ba0cda04ec05d1af202740d28d9082f301740bc81a31af5036e06d8252855b036c15642a385460ab21bbcfdb1fd50dd67ec8fea86e73f6c7f443719fb23fa21b7cfb71f910db67db8fc686d73e140c543699ece3de21b3cf651ef10d967b38f7686c73d947bb435f9e863d5a1abcf211e690d567918f3486973c8479b43499e463cda1a3c1831e150436741810c868b3a1408643439cb639ba1a0ce591cdd0cf672d8e70867738c4722400b8016388219cc00b1c3d0cde6bc817880bb0cdc02e8d4e866f352c6b24151a07a05420c3d03b02a105fe81e9040829b40ec82040e181c23822095c0e11c0d002e070800b1c1503de0958dee81c30cdc0a6818702fe038407b8db8866f04ac6f942b9825637c20a8d03f02a1037681880dc84a7))) (q (ReplayFast.packedGroup 6 0x287418643bf8d1a0efa220c3dd017e10767b4841d1ed508767b48f6b07ba110413241658d02087205cc165017105ce0ab8172850b39741428e5e89df032406044b58d9a18cc186440592b20302153c96d147e2832113c2a7044d0f262d185a917990ef634683bd078a06ca144c2890809060627b84ef03010dde1448376866f0f2419b400789ee13bc25a800686bf0f241af422d879208b20afc4ef02bd075627784f703a9059e2778166850f13bc27b828684a713bc27b825280bb13bc02e423f89ee08fa151c4f70545002e27b800b1c62391a06ec28901b9089e14482268a170f2479f450989ee38ba283c4f71c5913261e48f40878b28b4320830c877f28b41df41a383461d1219cc821078909360b185b1060506e614482ad0671057611d8e4880d305740dc806904990fde26480c907ed14165e180f3040606a2280ce691c6a0cba27fc5dd097113f627b84ef02ce0f7c11f43318662051a03ccbc3167211c2015c051005601e227dcbc312ea127a27ccf0f048e3c42144d02b0bbe40b20ecce5703b10a161448285017d0c165dd896d143a0c1227bce230fbe389227acbc10a620e7217dc2fd181e0bea127c275049d0f4622c8fd4875b23c447980bc833306641d64335866a016a1b0c4670b620f4216ccbb9089201645dc854f062a0b620a7c15b029d05e6277817906c113be6a380d31a9113b62528f1c87a32ef429483d088231f3c3e880bc8687119c1a1417982f201742088d7485cb14c41724397872e0bcc21d432181560c82065c41d13d2032a146cf25051a3c9a275c1471cce39ea250cf2509423c9a211c0d3070604fa190c4230641139e05580be84ef09dc5dd4147896a051a02dc4b500b5052e25a814a868b12d41a2410d896a0432065c0cb017d018e179812500c6130a272c1a903b513865e0847305d911464c0845089bf2f0422f84db8a520bb2267c175099d1366203804307f90b5e5e18b3d12de0b5a0e7cbc312ea073a043c205076e02c404344d3977a058426b82f6880b3d347b1836900920dc40a980dd080a089c153818d1fca3f5422c82b91ee60e04268c2af1eb10f5e73581d905620f5a265cbc30fba2e2c5b282c88993139c27480be88f311e45e044c79c1a1f0c70744c59e4a258c793400389d2000a06fc5ad01bd08e650c88e904c107865e081e1182e08e225fc85d10d62f3a25ecb8f00fe01f4371829c817302e45dd4005800a0302001c4e700050fe61fc854708af018c26640b988ae02e2054c095015105965dd89d302c9039e08d809501cd12ee5c78444897305d422a44b79772155402c82d889372ecc08d849a896b3a2414b8e8681c303846fd8e0287933cec79c897917750b3e5de8b4d104620841d282cf018105ce0fe847702e50b9e173830686b7149c166835a83a717540e941e188e60f22066c1e503c22f32023c047009600b406644b39bce088c70b8e1907be37e40a241f781aa07da257c49303ee2eea256c6c310b112ae06c8f6f1ee20abc7ac8378895325d45dd4165915e0592165c9750595109e4c08a4314090f2e72e82851cbd0db65de82cb966e0b2a1a1cbc30b6205a219ec343067a397472f8e55184a3922194ca1912ea2842165cbc3056e31fc165418b83160ca20bdc18b06d9051e0a3817a825704ac70d40e181c23872194c4270651060e2138fc482fb05f41e581831e19129e0be8f08894b05f478341859f0606121bec37d17810ea60c783a889472f0c59b8a65163d00de18c80368233175408c41ad835a2ef2018c053006112864ac828d12c6032a1d3c477074d0b8e3e7875f0f060b8a139c97304e5088e0c4822283371f2c0cd449f967a0b2224ecb6b0591121623a8477017511c63e982b688df2cdc5e142b99f02061214fcbbd0a6a134417e424b8f9a11420d3c46f08e202ea0cdc6830905045e50e81a681a7034c3688bb2822b2ed408a8be9022d012615c836c80672edc5ca84930092281c13c8033177216045e0854f081100c60688191006106060c0819b047e0f7c6fc40498b0e15b40248c09008e0e0c14f8485143a2eea019c5870ada0124604804709262e5409f8383053e121450e8bba805b00b4019824a89372ecc04a80ec893323c4479813688533dbc06cc4291efe0362206c86907d90fce5678fde84af383412b8e0e809f0fcc7ac404b809601541254047808e013c12541378fb61f6405e40a98042007c00c82750151049e010801f1b16362409b8127176610445da4377977a3ee47df8fd706ee054c06e8405044e0a9c206818c892f124c09f8a191775125614b83ed90a231f442742479e4a30e479341bb87da3d62024c56d0b0e06ec24b8049048e0a4c24a4497849212563678bb2892725e45dd449181362eea0ddc581172a06ec4bc8bba837706ec14f84908377161c2b68581172a091c1498bb3177628741618a07177209e40dd4491827e2ee45038279037510ce219825591de09520ddcbc103760c462048bb68377153c5db4169978605a461f8310837306ec5f381b88247048c39c8bb2891f1b2433f87cb090512365dd8979058501e603c80be8917091c024824c891339241588e511ccd121e2a484c91862114a1b0cbb31abe0d820dec03b03c606f213bcb3d04ed02a60d780a884eb09ac13a44859766010414980e680e7130c03984ca8907260c350810a88db) (q (ReplayFast.packedGroup 6 0x21fc0e4406f89ce01bc6268bb709ff152420444e78b12313400b801503820e6a194c0870a850b86474832880a330cc170402f80a200bc20144ad83122edc6fd8e030a9911d671e8e5707ad11565d9868d143a071215fc2bf176d01ae03581d684b70dac12d443585e211d427f41b9831a06e2218cbc3171e25d415b4053976a046c0294215811e08521fccbb51aea015c0b34397971e14721c7cbc108be152417a41b9855a06e41138b9502990dfe5dd897706fd0a5e239845483670a5c0b181b2870f04fc50788f1022104d618a8134857f0c5409a424982c2135c17c4135826a092422f416597862cdc0b24249826a153c26d40478492011a10ac163086905961c282b68117022c05d415192da0e5a045c42108ba022a09ac55b0abe2f0c15f8151176a016450e86cf12ea04fc10a813482a30afc2ad8bbd0abe2f0c4ba887d0fba05940a8878509590afe5de855f0ace0afc23c8558857f2ed4224854f00b2156c5d982bf05e60e1c1c4838f17861f7459b855912ea29b453782c90222177c21883f909ce11c22b3c55f17861b742ad840e8acb0804724419792ea065a2b1c96d058515863ef884e84eb09d40b5455f8a9e157c62684088abf153c17240df8bd6037a2aec87d0ab907760c9839303b915763ed83b28ab70c545ca854f05c915665e18b8f0595155e5e187d3171e073a2a9cbc30fa62cf4262404784ea011c05f414f83fa053a256c869095912765e187dd093908561128214893f2f0c3e9849e8a0303642808f6e89bf064c26f4541948e0eb404d419b8dc2066a26dc19309b504e61d6813886a7067c2a0434f869e0d4c061416b82d6099a2a8c203075115361ef852080c7174c0314299976a01641528298897f12fc43c88548a5b3fb40c6445382da114a1f9c3f31fb9011e04a804685cb064c172441190c2104442740df8a5a037a272c2010b62053c2eb84e482b70674101817102b5004e2e980128a972b8c16f44518fba0e14228424984d609222a1c03701750a665da8449053115060ce80ba8493058412444c58592326c15b434b90c61b3c42742bf9786299415f409d9e1e2ee41ab834b1e4a3c9c2628f1d12b2129404e812f9cce052a096cd8b1b1204b409742418482087c0ed451b80ba05e46ba831f1abd13c62d3851a825f049c278812e8a7b02443b481868a172ecc365850a85232ecc51682908a772f0c5c784fa8a6f3cc41af405b866a0ac402d443d978611842e981da82ef05dc77d43fb852610f2148c3fb01a904f609e829101d514d604682648a4b1a844e7450f97723c44159852485af2f0c3e682d682a32f0c1c282ca81bb03740a844bb838e12ea097c12f1b1506167b78184877b087c10c83bc8833129c78e4197966e10620b9c19702e50ce6362850e830f1f1c19c87f0829b05340c34451971e2cdc22845058ba614140d54533891203c2285cbb3145a18cc196450980ba0512264cf3109e512ae1bd84aa8833299425d4397947e08e209ec13d17790d1e5e08549176d05767b18f72824302d408a405b9c6a075419a815d00b5047e08d811f023a0482001cfdd00063f7a009c013001e0e5a1a2c07d083105f61a2817c821b04340be417f821a0d1a06ec0dd02fd053606e814c86bf13241af450789923d4a279c4c91ea104ae095850881c30384284414b9d02052a25ace190a0d0fee25a8bb2878b0f145d942cb85962f0a1dfc97707f50d861df8bba84a70d845de4087819e021a118c7d914d21dcc11840a3807604740f1804d00ed022e051808a831f06440c780ba80b7094c02d44f189e613c405f444b9ce603c2198ce6706610cb62258bb2847f08fc19640f781ee141a259c4b30a0d0f26797850a863f1b0c43e852285fb06bc08a413d827a0bf2090c121177a11841e48066805700ac0d782eb063d0bf61e482fc8a5f362c0968d888a5711241fe42fd85fa2ef220cc08308310bf617e8c0b05f104c65098a39141d04be6c4812f0261043e0878bb485330a645da410f816a0a94087414990fa05220c1c1831fa910167928f27098a1012052c0a50619146e2e481da885f379c5db8dfb07be146a123c50b048e10ba292cf190a3d07ce73f814a807f07cc01f84408a471f1c43188528a43385c28343778b4e16821b4cfb91eb23d841b48049177a3d341c08f5d05723ee414484591fba3f7c1f0837709d2087421443fd876e0ff21fdc68307f5147e796850a8a3b2864088813e8a37051411f44218406081405d44198d9207da1fdc7cb07f507ce7b48f6b0882108420c81f287fb02c41fe41658fb6059217fc771157a1da441082fe8a3308fc71f451780e209d228ac23f065d032e7b48f6b07ba032a19bc2a109420cda289cf051e31032e4f780ca8a033d7426ccf2d0a163d321fbc45920320fda0a3c1471c7e39ec72484891ca2140221fcf4d1f7e3d742144407966e2ca2078ce7b028d022e04580f086d7101c26c836a87ef3f547f2818d037104c60988bcc877b2ecc43183bc834f2ef42d881630a72069c1814287850e016a110cbbd0a72093210dcfdd07ee3f7a068c21b04420c0a029c0ab022900de02980d1006d0a6605a810e81bf0a6421f80de849b09345de451185420cda238c10f17690c065e18b3d08e1056e0ad830087773c941dd8f2685f70bec5de428f91620a3a287ca471419029605281c489ef) (ReplayFast.packedGroup 6 0x25bc24f446d97820c540f0442f85a602fa1aac47503e50d265d986cf08d90c1e5ca8a0a85df0a941834283850631340ed41ab97820af4626803a802f005c0088bc308f606aa106c36b0999051e23e855080bf0d241aa84f91e39003e0078d7300ba12cc2178146806339ac2b28e54801f003c6ba805d096610bc0a3400f801e357c0bc84b3085e051a007cbb7001e064c5e0400f81ee051c21781791aba2edc0188205001e07045e040318062108400a800f00be1b0c43e8bc105de39cc07882011c9238d471e8e511cce397410683fa85df2f040e082ee828b05e40a2449d978214c418642e590c61a345a682e488ff1f7c5ca885285df2f0429882ef172a148a007c00f002e108210fc6cf0a4508665e0853105d9017e02f821901ee051c217805d1ae605e46ae8bb7006200340e08bc08433108423f8bc08363087c10c81b08913380c290444b9ce607ca183c4890895051e1008e73028d07e602e81791aea1b146af40eb862e0c1a03ac0eb00ea07e2240cbb506de0452236c4f71765004e2aa8012854f2874153446b9caa39aa22bcb8f016e115c23242bb898e0aea15ecbc10a9e0c5415e422b84562f0a213cb8f084d0956511825488c72f0c5c7898107450dbe23684dd09c60dba22bc2790741078e4c4898b0756078a229c02506190ade18a82b7177110c628d842e856f09e419341fd83fa07fc0e08bb7056e2ef416242b7886208045c787df09520adc59b8bba88a337ec09584ad1c86076471f840f085d10de4ba84a288632edc0fe81ff038211e416a424588f20912216cb950dba0eca12ac255141110ae0698a04824b151c239812486bb035428e422b8ba608aa15dc3e309de07c20fcc1f905760d72209c19307f505965e1897b02c9104622f854901c62ed412e80d9035e1006026809e85d314c40e082e887ff14a41c743e9978625d40b243a19772112417984b683eb117c0fa429d971e1b8c03f807d05390e461a881548713070409d43598d9e2e34522842a861b2f042a4847305e90c2e0e6831285c3291c17042e983260fa2124cbbd09a630ac12440fb8b6203ec5e1412b82563834070833b1bce306c7074195976e06543c44143808a050a014c5d700510b9e2728bc285cb026429e42df8a0a2f0a16ac4ff17810b1e26d8bc0836721a40d942c58a92137a124c24917790afe2788bc282b711f40ad42bd85ca2f0201dc03b1781053e235814e853f17741ff427b80820e2a090c121176909de152842d0741099e28b8266845f2f041178c1705bd09ae5d988690149098e3c987950619096e2628bc284b309e427a424b8756104202ac7d316720b52021c0550086099a0f7c6dd148e026a0e2c8630616071431d8687074905ae0b58bc280b30bc416240519772155402c8051096d07b609a82731771078e5c787d3088e10420dacbc3171e26040b5c49d1932104a0accb37086104f65e0819d090203f209dcbc10a4e119c1ce40b7971e02da083c2251411041622b84c280db14fc2a2836e80532edc21a8353176e15240ba8107023201cc082806d0051047e16382e680cf2ef405f82d300cd040e5d9803d023a03aa080c225147e100a07fcbbd059a039206cc0bf04fa114a061cf7101b1023e1d6832680df04d450c843680d31b7415e870f0765012e135816a805b02dc15f8bb8804b2e5401286cf005a09e42328bba805b00b40128531189a2e545dd80b717720912016c193176d00960818bb3004a01bc0168bb3004a00dc5db402d810e02ea012cbb5004a2edc2a44025804a16242b885790b162e540168c4d011d00b636e80ff0dba109c2988315176e064c061840f07220e7c03480bf005a012c20040ff9772291c04d8bba81870e2417480c3148e09ea061c09b1775023e13c8409176d009629880250d9e1b745da8bb300de040c04780250dba2ed45db86cf006e2eca047c087017501865db8393017e05b40eb402b82ea0a94133402580c200940a0802b176e162c5da806f0b1200dc0478bb702ae0e9a047c45d0176023c231402b976600aa030c061177231345db81930a92030c4ba8bba8187291c09940b792ea0b0a030cbb7189a00ee2a78315081100ae5dd897504ed00960128bb9062a00945dc8bb70a9e31342044025804a2edc62684fe804b2e545dd897504f20c9c5da82c3176601bc012845d020500965ca8bbb12ea09e41938bb50a060b0c5d985890ae2162c6268025032e2ef418181590382023c2314025816e2e545dd897504f20c9c5da850d0a060b0c5d98bb7032616242b885790bd617b46268025044a110c04d823904b21b8c0208359023e114401d810101fe0184015403b976601040614025816e2e545dd897504f20c9c5da850d0a060b0c5d98b3d176e064c03785890ae215e462680530206009425e813b0496066c1c281e300cd00965d98bb70fa607340eb816d004a00ec14d80f503c606d4429411f97660a7c08f813c83c72ecc01d83d5018507360ef81e304b60e4a05bcb95177625d413c83270a1a0b0c5d98b3d176e064c03785890af231341c18423061207bc09f80530dc61b8408180b703be078c1c984bb04b502de5db8053176a075c05b8bb5176e0f5401d804d064a01da05bc16d004b075c07c8bb7017e01c405b80b104c602ec01281cd01ea07b412dc2eb04b5136e2a784da89cf216c43c88528393)))) (q (q (ReplayFast.packedGroup 6 0x2eec22a868d014a029c2338529006a2e5417a8346806b0c3c5dc8bb31446218c3678bbb065a142c474891112160d640fb87cf0696214c05780ad052202cc01a42919782119c01883330499029e5d98bbb0d1a288c5de829102de029c1d240b381662eca187c1ab17861f4c1718bba85232ef45d98bbb06c21a341878290800b0f8c263800484ab3d641c082551ec10da67ac83671ec23d1c121425584aa10dc141421b85fe3d647b083671f9a3ee402483690a3e3ee45de847d0132086c22d44ef9b163624297873f0195048e5da8d750245116e065845a85ff3c3c5dc841905fd0a1e36784568247048c143438d9e0a3c6412342898a3e0a2213ecbbd0a720bdc1c6827c89cb397c4188e5c880b008c010828c813302340488404812f025c04c840488fb006400d828c8817064c5e043ab97860b241d185df00e50bfe264817704850b065e18bbb06fe25d420583e883e32f0c5b484ce83cf2f0c3e9847d02b1001600281f080272ee41d580130581061e23982e881832d340c383130d16079c17f80c089a71f1c430876b09a613863fb87f0896b14646fd816686871b841a1430f977a29a418744459c06105a0e2c3df0a3102ce05981c4821b147c14140b381660432138c4190969090e7818242846f146411f410d956e2ae413882370219090e121844488b70dc422d4113978211cc08944db84f20d262a484e0808b01040228348858f2f0423382c6899f2f0c532805480a32ee4179844900a10e2e5d9838b073202ea021c04301510cbe1978bc285f72ef413e82fa83a301fc04081d087af29941eb44c592ea2ca225ac2b30991116e22d81b8847708ec275428984aa0a22218ce35086112b61128238894f0abc7ac8f5c83eb15240fa44a584f2089450241bd8526058c29481930379124e5ca8a0485f32e3c17c424d8a52093223ec47901fa15245e044718a92133a0d0c1a1176d114e0c98531073d101620282b31771114629b843704cd0aee15d8514888b1324147843789f23c62213c6dd084d10065da811d08010bee5de845f05f505e60bc84b51bf60512144cf4717763f341444433866a07c428a4431847e13ac078842584760ce220bc3df0a4110561ef851485832ee416083a087af2cdc4ba844485b32ee417982d887832f042a4813c8757174c179852a83a3109443481d08713035416143778756103200bcbc11786005c11580fd076e0d4a1afcbc302b6075e0d484b2819b2edc0eb80cd082a105c1c94355972a026a1a1ca3f1306281219cce490a290be636e825083bb15240ee42f785ee30ac17c432f884203da02ec05d096a37ec28442db898a1462151c2a306a90b160f181f9067a11ac1bb4245848a2f0a0afc3bf02bd0a3e79984f285073ccc28342679e660d7a12acf310a0d017e253805e8487129c78f4223894a017a0a5ce69029503c673480f0825704ac720400b8256002a070c0e11c8107e60708e4283c70384005418183020cba0bcc179044506260bc818880bb017411141c5838a2eca0eccb8f09b5069e1c48bc082df0a3c5dd415982b22f0a0b2c4531781015602a8bc2821b2d2416d40f786862f0a045c08502c901c621b8bc280d311f45db404b85062f0a008c011034d00c61628bc0805b2edc0188bc1005a2f0c5ca8193093900c60188d5f00961f1c43e80f70dba0eca025ce7302f2062407084ad07ae04340f9833903b100d65a68a8e80631b3c739886300d20c7c6ba805d031203841eb8e43021a1f1c1f6852303e611ac07b88090f062ed401883c112ee2eea018c17f1df600b45e18069086609546498493063e08947398d7500ba062407083d71c8604340f9846b05621f1c29180b50bae00c407a847100e22edc07b8035009a012c1218267017e00040b7808a80d30c7c6ba805d095900b60bf8efb0fa62e3c07b802d095a01740fc8d751ae6078c034402d971e03dc7398bc11bf604ac1eb810d03e6076428d8431171e00b45dd44319abe0ce436e8450867337ec5db8bb51aea015c27e42159ce637ec0958e49042a146c08684ad067103de6fd812b01ee0f5c739810d03e610c40ec4355867a0d521bbc1f302190d561aa810c86730ddc0f9417f867239cc0bf44b7838604fa19cc3391bce0cec07080f707ad0ce619c8dfb02550ce600583391c820cf4739817e877f01740c441d99c8638fc0ec43399c6a12dc739886102fe0f5c3e384ad00ba05e46ba8d5f10fa1b0c42b87850f0638d45dd83bf143a03541d68338896f2ee4739817f09ca0f5c07b8bc1096e2eea272cdfb025511ae72482b108d50f5e0058e4306790dde7218e5507ad0856724800b06820cf41588e351c8107562e98410822b17241bb405b83aa016a00ac2250229003600a800d0842085203bc077017d138e0128b950aa5137e07a83b289bb09e4506428f969a0a3a26dc47908e60b2a269c85518da215a266c47901f9103e361840e898b0f7c5db42478a1e091c28f40cd976e03340c981d6897b12a45e143c98506009423985a08543147c1e484f9054112de09a8bb689672f0c2d8843c834f2ef400a81a689472ef41028421034f0b340d344a19782064c1864245848a056223ec1930046007c00d854900c11036367840c865b2ecc367832c85c72f0c2ab8c9b0a7507ae0f182e303d50c3e5de8763061d048e6c58d89024e048c250447b9786) (q (ReplayFast.packedGroup 6 0xeca013c013005200bc5da80b5171e1f4c022886104ee01842ee8bc10822009c1ec80a880c71dac59e88610fa60e1434187fd0fe101160148b8f00522f0403181930a9201145dd406380c62f040c9806f00f2079c5dd407980de2f040c9811280df2f04014802509522f042a48bb5005e01a400980290fa6018c59c8061086a05d403c832307460eac53782d5035e0444252812102e61172031cbbd083e004a030c02900c2065c5dd4061977a2eec5e0819307fe00a45e087d3004a0b8a017cbbb00522e3c5e080290fa625d41d1802f0a92064c07e405d8bbe174c29d402f805e218401482f9178200a40128b95167a00bc3e98975060201841918a6f00b901860148bc100262ed44ba84e3004a2e5424f85df0fa60e8c5de825d0a92038c1088fbb1ce635d41df802f1bf6380c20b81f908d607cc7e68057042a405c09a8f0f07be01047bd82871abe12d4299805f08323fb4204806303262ed409a8bb90a9208e4037832b044a034c051805300c1018e77d8f0308a23c641b4804906e206e47f28fd508b20ae412a851f1e4a0a34149832501cd01763b58861088e0fa408880b2805f00a45c7802f17762f040c9854900521f4c4ba83a301f9012e05f82eb041900be5e081930a9200a45ca802f177601163e98975056e0e8c10c402f977639cc6f3833b1aea01740fc846b03e60b141ef8b9500521f4c01785190a66017c5e08bb505b214c401290170096064c2a48b3d12ea13ec0e784cb07462d6c022841f002501165de8fb9008a0c8c5378fed007609e41cb81111e1e3dec77d84e7140e13b47818a1b0386114478c83bb07e60a22025c04b178214c40148193171e018c5e081930096044a031c1f1071e2ef2025cbc10052004c025841f1779012e5ca802503e100a65dd804b17822f0c0318029014203d41da83b7017903d65e08bc308e60ee205ec353022500a60098bb5178200dc0258029178611cc1dc83c1035100a65da8013178200dc5e18b95009602d415284730ba6018c1738201010e2ef401580bd04da00a2025c04b17862f040c9811280972f045e184730ba615240319019002639cc5ca85ed0bd602847bd8bb51aea37ec10a83bf1c06105c0fc846b03e6012c5dd8f47026a2ee4787848d1abe0fe40e2853300be08b401b81a902e203d45e08bc30096018c0508bb50b0e004c01b835e81eb2ef405e84c3090e0fac1f7848101a6125c7f68efb07ca086a025cbbb1e8e018c5e081351e1e03d45de8bc3172a02f40508bb505b2004c01b8e731aea0efc6fd8e03082e07e423581f30f8e111c10a8f7b0bd617b423985d32032021c12080ff00020c5c1e7846906de0494474837f0096092c069834e824b3bec111822d024a0e240418376824b357c1fc81c50a663c0c78c8fed043503fe21083a7017503d65e0801300c602845da8037178612cc0ad80870842070402c40ad978616c405640c1815e0cd205ec76b0f8e111c4308b4d03da08c4088824b01670ecc34184e1025102be1fc8414815b2f0c0ed824101fe1082050c7c70141029e15d833480971b3c1a2804b0585028643e842c80c72f0c5e080631776064c298803508e606ac16a8bb904f207ba031cbc11786064c00985d308e62ed401b853117860fec13d81a9048100d65ca830c805f35d46fd850880272ecc367886300262e3c3e98229005e0d2c01a8bbb1766287434684fb167a098c3fc87f0806b004c5e08193004a044a009cbc31782004c5ca847302260f040cf82de80272ecc03187c717862ecc01a802f1782004c1a58783088e0e245dd4063863e2ed2017cbb3005e2e3c0318bb3005e1b3c22b8bba80c70c7c5da404583b20bb2017cbc103262f0c0178b95022500be3e38bc103262ecc3678863006a2f0c031853109b60d2c0538bb9091a11cc2e9831f09ce2eec50e84550d1a0cb404d8045020e029405081431472073401786470192068a053cbc108e600ea031c063171e2e545e08bc303261272031cbb300c62ee447480b300c62ee45d980af006a1f4c0538bbd0d9e02b416040b3840e2ed2056c8e9176612340564063976602bc01a80a7177a1f4c03186cf058102be5e18bb3006a018c5dc848d11d2029c5de80ad040e2ed2056cbc1032611cc2e98bb314461b3c431810717761a341e2816f0a620c841854063978211cc2e981930a9204941798063063e087c5da80f50892004c14d848d06d5029e5e08193015e2ecc0568bc3176600d40538bb9091a2f0429481930d9e2eec1de84b2815f2e541ff40ad90c6288c3678251176a02b405b8bba815b0e8415584a8814f174c5e0854908be038c2948a2303261b3c09282f304be12bc504831f043e08945da80f505360daa01ac03517861f4c1718bba808b01141894035861e2ee45d98035014e02b45dd868d177a08c43e3876b17661b3c4318a1d065a2d34139826b03a21fc405e82cf02521e6c26940ad972a2e3c5e0813b06320c5c19740a7861e2ee45d980350d9e2eec50e868d03a20b0c4bb804b92e6092a01acbc1032614c401a8b95061900d65e080351776029c5d98bbb061e2ee405b8bc1061e2ee45d9848d1776218c34680450a6216c40d8804a814f2ecc50e88630d9e1a340528045177a2d34196853103260fb40508143034a1e340ca80af015a06b4060404b8ba6012a01acbc103262ecc36788631446) (ReplayFast.packedGroup 6 0x2e2007c00f00a22eda007cbb717662f0400780530226067c1e084731776174c0d480b701e5003e5db8d5d03122eec0298bc117662e54161897312ee0ddc6f3817903f214c405085d312f23d643678a1d1ef639cc01285eb0bda11cc7f68f471f9a00ec16a85490326004c1ef827906320c5c71a81070842051c71e8475054612cc15f81c103e63ee405883fd02e6100c1168dfb019a01a40a284b1007e10c47ee836305fe01241e683710572003a029c05301aa06d400340d580a62f0c5d980d5172a2eec3468b3d08f61b3c08b89c3060903565e08bb317861f4c0298b8f0d9e118c18d8bc1176e1524117409b84f2109a02ac055176d017e00f801b02da07d2029cbc3171e2edc009800717762f0c5d980b717720b2c23c803a809f0f742144039881e35d2019c3df086100a65e1802905a1006600e8018805702d42ee802a80533264164402780262eda008c2111f71003e25980bd1f720f440d2400588360012003cbb3177a2edc0148bc30a72004400386c3001e080c10284a3031e00e443e81b302a1003e5db802901aa2ecc071800717861b0c5de85b11782114c233816900f22eec5238b950136126443e83ae800f00cc5db8bbd01aa00a45e184a300720e541058e5d002208140c7853902c606dc0ef81e5052a2ecc5da8d5d031238d40708de702f211d4225800f023205f402f839f1ef639cc1008e49040635d41ef85b101c63eec5e08fed0356069c07282530bda3c3c5ca82d3025a2eec7a3806107260604050822d1bf60f7419a8f59009e0d8c782817b050a35d45de85391bce3eec71a803f017e0f3409382b9000e014c013843e80f32ef40b185b1091601e41104033976e03540148bb30d9e00ca0a8c47f034d03565d9802917860354434820504062ef40718bb70d9e069c5ca85610f0a1e0c1c48bba81ab00a40718bbd17662f045dd80f7172a103416187850f060352014c0e3176602dc5dd4019803200a2071cbb7177a2ee40a88bc308c200ea019cbc3028e2ef40b184610b6210f40b480e30066064413e4151977a2edc5c78bbb17661b3c23282790061052e5de852705f500161e9800482931f740a441339eba11f426c407980f210ba090c19306f901e65de8161056a01e208cc0e10245038e0eb8bc281b7020c3f08208818738d41ee841d086613941e5821c815b1b3c15340a1972a158a02ec12f084a052a02dc38d1e99013e6ba8bb51aba2ecc1e681291eba3d341c684ef00b501160b7837504de3f32017c42901860f7419b837880131134004402d9776004c0168bc112da00bc5de804f005e2ef4022841e809f2f0c2ab8b8f08f2064c29382b70a920bb2022cbc1005a02840c98112805b004c5dd8045178200b45dc802f177a0c54163402d80262eec4b6802d009e2f0c5c7855280a73eec06d8bbc809f004c5dd802d009e2ed45dd802f17821f1c01b805d177a119c0ad81a90159013e0cd896d167a0a7425d402d805a00bc5de8bc11776004c293845f0a922ed4022811903a6135c26a81af01c60482016c013177601143e38bc1005e2ef422f815100763c3c5da80370a4e00b477d8f7b0a923fb46ba83bf00ae0abc4b68fbb031a0b0c6af805503f211ac0718053032639cc0b28dfb03e6059c0b984ed05b60bbc78181ad08a20d94024813305720f34027805d0159014e5da8bc10a9200bc5de845f1776004c29387c701c601140dc816500ba075408d8053013e0fd40e58296837335d41df8bb500ae004c5dd896d031a0b0c6af805503f211ac3e38bc1005e2ef422f815100763c3c01b802d1df63dec2a48fed055e3eec73981f31bf605cc276816705b614cc7818451035a0d94024813305720f34027805d0159038e0098a3f17822eec4b6819301c506b617f8f46831b004c5dd8045178200bc5de845f176a00dc5c78b9507820b7a022cbc3171e01120afc3f500a504861fa812082673eec5de8fcd042206b2071c0d30265013e5da804f03760fc412e80e305f9036e0af83e7031a02a406d80dc83630f7c24440999eba026426c405587be01520d6c16f07ed06967f280dd031a02a206dc0db034705bc10841959f7e057a0b9cf0f17720d5c0bb822282df11641b9415f88b23f5a0a9cf631ee9050e7b0836682533d847ba412583c60d02091c1e30679002e005833c81ff405c0a940f5a02e0ab2073d017044d02f680c81528167406415640a9a032089a051cb8f1785022e1a48bc0810309345de407985ee2ef2037c1a10999018e040808a80c309c417f405582be1482022cbc316d611ea01ac6dd10fa0eca017cbc1002606d40d581930a6200d45dc8013147e00bc3678117177500be022854908e6102418b8037177601540c98531006a2ee4239802f002628fc4b68261070610ac020839880ab051c05d4045802606d45da86dd0026290c23981930a6200bc01a8490805f09e416a4029809a0772013c51f0246091a009cbc100521f4c0178045171e004c23c845f08e60e8c0f58bbd101a0152009c40b1782152407e8bbb178200a40128045171e1f4c223802f0aae13ec03180130052011443082f88027018401487d3005e05d45e08b3d171e00942a489750756004c1d18bbd01c6177425c84fb086a2ed40d7802707d604840a7845c804f00bc5e0854900521f4c5c789750746018407180450bba12e401380d31016))) (q (q (ReplayFast.packedGroup 6 0x265db8009176a014c0128112801300240d58bb680132eec5dc806f176e00940438009076a0d4c089406f816e2eca004cbb7010e25d43ee8bb9000200945c780b7019e2ef40cb80b9166e076426285d30a9200245378111006e037c1e0811300de02ec0e08495079e047c1cd82f1078e0e741b7833f019a0d4408281cb037e025403b40cf976e021c01b804e802704cc00940cd869a0e42031c49b00c5007e00f801b177a0b340a540658ba60192061c20f1785030608e843880c72ef4081824900c502e65368406816307f45e140979c6a025a052cbb51aea015c02a406b93022f0a034c3151771018e293806680bb090c26480e50661001611b800480b3132414784f901b5010623a806880732f0c3ee800112ea2e3c014402d8a6209ea005c02d002500060008039171e002c5de82cb1775002e5db803100162ee418a8bc080732f040058bb908f2151c18a83108023152423b843a800b38d4097800500b9002e0058bba801f09ec0e0400b80222e3c0058b69001e2edc0008c7f016e25d40ac8063178201ac53781110a92064c09f83830082104c298821902ae0adc18c831703822ed4067838a80232da45db800b001e107c5de400b97762f047398b69001e2edc0168e351bf604ac5c7803908ea07cc63f8035176a015c6ba8f7b001600045b58f591f9a2d945ad80b712ea04d46af8f0f014a0fe40198419018205640318a6f02220e5c1d9813f1df621e40588a1b07ca01641dd81270a2202e407182b90316004406640c1978204d4787800f006a2ed402b8d5f005a39cc6ba83f9006610647ac8fcd177a3eec108805f1e8e052408c804906e203fc06e80e7025a0f4415c83cd01c60244220805b1df6013406184ad021e3922058c02d1c6a202c3fc8e491cbe030201cc151028a00e46af406d971e00d2035c00108f2117c1b64065976e152423b8171033a01aa025c12502460ac471a80e080032edc0008bc108e6009412c400181622ee45878b15064e04845b480b1161e2c545b585df178200940008bbb001e2ee45da80410526021c161804b08460554032847304060ba45db4065879208f42098bb68097003c5da8473010e012c10182e9176d012e00782930936037c239808707920454025823d08262eda025c531001e010407780ed01d201b4184804b020a0194178819880032da45e08473004a003c5da8087024202c45dc8b0f160a2c4c58a8b6516b631fc2ef8bb70226152401b83c106a6068402781c100020bc41e780eb078e2ef42a58bbb028203e416e813104662b3c25f8111096d013e0ad804f017504861da83b7024206645e04121976e1624089400d8b620032058c0b1062a2f02058cbc1004a0782003c00700272ecc3678027177604845dc801317860a74058401382422ee40138a3f177625b45d98a1d060e13745db801302762ef2009c02717762ecc3468b4d10c60b940094121824206ac5db412197861f4c5c78bb7001e009c5b384cf177a2f042318120822f2ef47dc83e1025101167dc8bbd1e1e0bfc1e682b907ca13647ae8429032a011405e811701b9053614980410761050e09682108007038c7ae82b907a20dd405e80dd015204b400181428293018427c84c882530dc41e880bd0251040607f8100827328fc4b68260826700b45db410182020372094c12d015203760a68b9501b902461f28f590121031e069845d018e04e2065ca1f027d026628982b309b1024604c80911eb23d1c5dd83cd025204cc0654117815204b40a1826f1f9a0f6a027c317009d02667a3824307ca3d1c5dd83cd0252026413240e382ba129c0a940b1801e009c5e18b6717660b5c24781c6804f02c45e1800f004e2e3c00383d71775029e787841901c5025e0618501080a025c07280a6820f136407283348023060c1ba80ff00220372080c12d01cd0046073812d028600441ed40cd9e8e016c7ae802e81632eec5db8bc1022e3134058803b177102c65e08117176e313405882050406070416a40b182922f0408b802517662e542468c4d057e2edc0c9800f143a1b3c2f585ed0a92174c1d482d504f207041aa810701620ff408084c1019905265db8bc1022e2e546268bb503de09e416a4117976e2f0429884a081e70ae41e8812c801704ac00540238046006c10082a50bae02d413a40f184760ce407840e5880a11f4142402f9e8e00ba071cf0f177203cc08b80db82ee0f9202ccf0f1772144c02c409381ca1344093402f81b6024c017405b9e1e016a06dcf47177610a429a802f9e1e00bc5dc4059821a05dc07140538342036a007cbbb00a60164236800f176602dc5dc4059801e014c0128bc0801f014c0078bc108e600ec5db404f876a0162007cbbb176e2ee45e0800f0a92014c239813d01fa067c16f400f9766003c5da86c5148e014c239835504f20b52001c003009e0f6a06dcb8f029101fe5e1807f01b5002615485d9001105460c481b1176d05165db83bf0889050e7f3852c81eb3f9407a40b39fca02ca096cfe50a5902f67f680bc81ff3fb407f412784ce050a08cc22d0285045e29b836281e7099c1b140e584ce0d92071c2a1050502e61508f4e806702e401940d5882a2eda05cc05505b5014602a8dfb02ce0b6c0288bb6814b05f40b9406983e60a8c0b9405187be08fa01fca3f075a2812009cbbb176628744b686cf014a) (ReplayFast.packedGroup 6 0xf0c0c480e108ea00e402f80170002013c23c800f0502149c5da802504f2084400e8fcd00963dec7dd8285017e04bc055817d02e600547a38a191df603ac059401b8572009a006c0071782005c0008011005a019422f80fb006209e403f831500762ed45dc80d30d9e00341c1829300c5006600b800700222f04010801901a61b3c36e86e30dc22ed401b8055003607fc13f8485177601ac5de801f0a4e0b340d7802301a203b2011c213042e0c0a00dc0110036001c2ee817500321b745da82a500862f04010845f0dba2ed437086e301a600445e0805901b20f54026809e80372ef403d80288033001c1498bbb003200e45de4019800e00645dc8bc10022149c20f84df00462eec00980cb008a00f4003801b002600445e08401058601a40298074808b001c5dd80110026002c0108045178201c2022c07b008e0a040074023800e0044005801917720084011842300262eea011c023007a035c1278bc100e1008e0038011083e2f040a7801917722eec009813f143202a422e8023176900665e0804500320c54298819300f22eea022c00700da0a62010cbc10a9205d400e80210bba01cc23c807717750086008806717750076010801d177a0b4c0a5402788520112003c00700de009a006c00d03f500e6006803880030034000406d801a01b203fc00d013500a6006802880fb003403f407b801a000203cc00d048901de006815880e30034058406f801a06d2035c00d07d101a600680da80cf00340384065801a05aa02ec00d019d016e00680cc80b300341044055801a12f2027c00d051500fe00680b88077003405b4035801a0252016c00d00d500ae0068076802f00340f44013801a01ba008c00d0145003e164800d97762f045db84730a9200445e08473001a2ed4007896d176e2e5415b82d4802304f407e819f017500365e08bb70a9211cc0078013177200ec13c81390706028401b8317084202b400680870652005c1a9802d172a00d40158343018e03040078013177202845e08bb70ba60ca4032815f002100ee5e08bb7032614c404540139782004c626803b176d004e15e8bb6801f003c5e0803f17722edc626803a801f009c027803f172a07bc5da808717822edc0098193189a14c4007834705d9013e5e0803f176e313413c82d48027009c01f8035176a021c5e08013176d00d65db8bc1026a2ee45ca86dd0aba00d201fc03f17822edc06e403f840a2f041db80e4806b1b742a080890069004e298814703260704045400d80262ef4003803f001a2f042338080807f2f045db800700aa2ed4009804f006e00fa02acbbb177a04d45dc86dd148e01545ca835511e200d202ac0df0276081410181c0809f0a4c003404981c62eea019ce3501aa00cc1f28107013101167dd8bbd032a068c0a180bc807f2ef42338009094601e200ccbbd083e001a00ac31d140e098406980148013001c0de8bbc80072f04001804517721b844bb813f0fb6002403e8083071200bc5d98019176e00dc23983c10175000e02280131c6a2ee403e80830712357c0c480e1005e2ecc02b803f1aea015423a808506ba3bec0bf86e112ee04fc72487db078602740018bb9010601f41c48bb3005e01140628bb7006e013a001cbbd04de39cc0f98bb71bf60fe4057803300123d1c78784ed00ba000a004c977147e234407340039f723dec78783e509da024c02480131eb2024415c816f0012025c0014045802638d45dc807d01060e246af818901c200bc5d98057007e35d402a84750dc225dc09f8a1b010a0d7477d8f7b1e1e01a45e080c308de02544ce89a71e8e39cc1d98bbd1f763dac08581f3008213b40228085177201f403486e1018625dc09f89a7021620241d940459c92033c24188790fee0f0c7ac8bb71bf60eec72f84eb014e02bc02c83e500920cd426c851100cd00fe5dc8085006900be5dc8bb503de23c401a402b84e608c4088803e80332ee45ca8c4d00322ed40f7827905aa2eda001cf7b1e8e0bfc787809105723ee47ac811900922ef402d8f5d00063f34137816f005e0022001c2ff1e1e024415c8fb91eb204640248bbd016603a40018fdd1fbe023406484e904ca0a340224023889e00d2004cfb9032a04b4004401997722e541618bb30bd617b46268bb7016a175410081750056008c1528019008609a405f82eb08e2042403d8443053d00d60f788f3006900fe51f8b9512da0e1c4688493007e1264073c483133e039a059cf591e1e0bfc0488119016503ae73984ea814302840134035826e00d2073cb730a4902060a6808081432edc5d98a1d027209e45e080a108e608d41e0819f017502ce024837101650166086805907ca3d2409a8f0e816703cc05e4009801202cc07a40bd801202f407f4025804a001a007cc35001d03760a38186818303045d9403380662eda04cc09900b502a618b835a800b38d4002400981ba039c00480a8800300045e140e98012045a001c00900050116004804480db01b45e140bd801202f2059c0090165026e04d8bc2802f002400b40e5801208aa06fc00901ed036e1708bc2819f07245e140cd872e2f0a05dc00905bd02e65398bc2816f0c6c5e14095965a2f0a03bcb33178501be4ba8bc280d32f0c3f3897d04b5019e1bd84ab01c606140ca81a304220402029c27903de01a2004c0091781009608d811d00cd)) (q (ReplayFast.packedGroup 2 0xd41618f7b1abe0624070800900fa00fc02e8003005e0eb4047811100b639cc02b81311aea029409f8dfb00a23bec020825708ea3d1c4ce8167006603c400280611ed601247ae811902f6006a004c03117762f0401c8009000e002c71a80191c9200440068bbb00262f0420f813517720b0c6af82b7014a) (ReplayFast.packedGroup 1 0x2edc0008bbd00722eea000c0070032005c0008e49001638d40088bc1083e00347ac8bbb002604d401c804f001e2ee47878fbb0056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000088040000000000000000080049020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000088040000000000000000080049020000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000088040000000000000000080049020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 84, 87, 90, 103, 174, 183, 187, 219, 234] 0x40008000000088040000000000000000080049020000420200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

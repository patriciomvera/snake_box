import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (lf 101716705222793) (lf 111063963566275) (lf 24025546790)) (node (node (lf 1543675923) (lf 1474565) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 129206509461699) (lf 1080995317913600174)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703145) (lf 8855446076609906966672) (lf 141304359002353)) (node (lf 87046200935750735069642768) (lf 69823216705567) (lf 1135030266232406172) (lf 3490077))) (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (lf 102815948431523) (lf 47834058006599) (lf 131407411765419)) (node (node (lf 10182728842672787832836) (lf 12214919222) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607919) (lf 14832738507) (lf 141303419314353)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 34638576050203) (lf 52232641470535) (lf 141303956119745)) (node (lf 2886000675) (lf 140200551866527) (lf 69825364418639) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 1477220814650114056) (lf 68727060930637)) (node (node (lf 87421443301523) (lf 12080840728) (lf 87421443301523) (lf 87421443301523)) (lf 12148056213) (lf 7449731147) (lf 16712016089)) (node (node (lf 14832607389) (lf 16644915306) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 119311441666201) (lf 3449251)) (node (lf 810740302977712260) (lf 11806208975238511067168) (lf 140202699612319) (lf 3522875))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 8560262142083443769480) (lf 7584210991)) (node (node (lf 10330428900450345598996) (lf 15704948842) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558569) (lf 62128917192783) (lf 2089087)) (node (lf 14966595743) (lf 139101174472885) (lf 122610245001371) (lf 3260687)) (node (lf 100617059360931) (lf 7121298999747529801888) (lf 141302345490593) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 5167947843) (lf 132506789159081)) (node (node (lf 3422740499) (lf 14362386518) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 1053955576194228418) (lf 1657386792662171728)) (node (node (lf 102815008792731) (lf 139650460008506) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 679955) (lf 141304358969569)) (node (lf 106113677893785) (lf 106115691405487) (lf 69825498701915) (lf 3359011))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (lf 129204361715875) (lf 5839052867) (lf 129758144315562)) (node (node (lf 702645114753925252) (lf 16107233392) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607913) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 2214830101) (lf 16644751446) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 9482770506746634698944)) (node (lf 11476967587) (lf 9371810785588751548590) (lf 123710025195727) (lf 3195187))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 119311039013063) (lf 139104396091627)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 14027448523) (lf 1153058409375531192)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 68723839311901) (lf 136903761928345) (lf 3383707)) (node (lf 30239321546787) (lf 106115691421857) (lf 9371954918370892693662) (lf 3408193))) (node (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 58829979639883) (lf 7449960495)) (node (node (lf 119307280507017) (lf 17047126142) (lf 119307280507017) (lf 119307280507017)) (lf 1405158271937331224) (lf 101553310987325458780586000) (lf 210015244501054)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 120960977551514) (lf 3178773)) (node (lf 26940786663461) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 630853) (lf 131957033337000)) (node (node (lf 10134659219) (lf 2031621) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 5436448843) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405299277976) (lf 6107586627) (lf 141304358772929)) (node (lf 7084274890716363292816) (lf 106115691372703) (lf 53332690001951) (lf 3227941))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 118210990497987) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 17046757502) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 8707854109071898132676) (lf 24830951474)) (node (node (lf 10805813403) (lf 16644784218) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 122060287959190) (lf 3195139)) (node (lf 2751766563) (lf 9371806279240076607646) (lf 140202833862871) (lf 3408183))) (node (node (node (lf 630829) (lf 3391859) (lf 630829) (lf 630829)) (lf 12684992677) (lf 128107132035269) (lf 1135039063399415980)) (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 14966972619) (lf 25502392380)) (node (node (lf 4228112411) (lf 139654889193596) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 1794139) (lf 3195149)) (node (lf 3691323431) (lf 106115691323553) (lf 193520556818464) (lf 3359043))) (node (node (node (lf 270353) (lf 3359103) (lf 270353) (lf 270353)) (lf 11879702695) (lf 12175328519692063703115) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 123709085573321) (lf 141304358756543)) (node (lf 35736342749209) (lf 69823350956091) (lf 123709890977949) (lf 3227927)) (node (lf 31338833158153) (lf 5033730115) (lf 9445746396616225063072) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 112163408068740) (lf 1630363545496281130)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 7315529805) (lf 132507057856721)) (node (node (lf 120409073868947) (lf 131954818023496) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 186922480205844) (lf 141304224686273)) (node (lf 1335331) (lf 105015911309487) (lf 69825364451415) (lf 3424553))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 963883583311200390) (lf 7315742765)) (node (node (lf 47832446984211) (lf 16107044881) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 6376005711) (lf 16913465524)) (node (node (lf 10805813397) (lf 16644833376) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 123709622509769) (lf 3293443)) (node (lf 95119098552483) (lf 96716463925156082222497824) (lf 122610245099727) (lf 3211577))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 8560262142083443769540) (lf 7584211051)) (node (node (lf 1253401) (lf 13423247432) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 16040845519) (lf 17249050845)) (node (lf 6375858207) (lf 139100906021045) (lf 1558295504352788506) (lf 3326221)) (node (lf 88858040197222780681601030) (lf 141300197728433) (lf 123710025212113) (lf 3211591))) (node (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 120410282221763) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 105565599039546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 132505178579145) (lf 140754602934462)) (node (lf 53328528777241) (lf 69823350956079) (lf 139103322218653) (lf 3162395)) (node (lf 97318121824421) (lf 11880072519325024026691) (lf 23891312676) (lf 3244369))))) (node (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 1613893) (lf 196819963920422)) (node (node (lf 1812111379) (lf 1474693) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 129207314800843) (lf 1144046262788145326)) (node (node (lf 50031738707987) (lf 131953878499386) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 712787) (lf 141304359002337)) (node (lf 106113677910169) (lf 69823216672815) (lf 1826911) (lf 3522845))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (lf 129204227498147) (lf 5302198343) (lf 130857723322570)) (node (node (lf 99516071190675) (lf 13422878792) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 15906480331) (lf 9445818464107210014928)) (node (node (lf 2214830107) (lf 123159664394326) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 1540282755446358086) (lf 141303419248833)) (node (lf 3422904355) (lf 140200551833775) (lf 69825364418591) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238059478307651620) (lf 1477224663142154248) (lf 68727060930605)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 6375989319) (lf 16712016057)) (node (node (lf 8117414157133615939732) (lf 138554169589866) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 136903762043033) (lf 3482023)) (node (lf 810742502000967812) (lf 11806208974138999439392) (lf 140202699579599) (lf 3277117))) (node (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 88520954929301) (lf 16107602032) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558553) (lf 53331750395977) (lf 69826438225983)) (node (lf 10671579287) (lf 139101174472877) (lf 122060556427466) (lf 3293455)) (node (lf 783718705347707014) (lf 9445602264933595545776) (lf 141302345474265) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 565315) (lf 136904835670185)) (node (node (lf 3422773267) (lf 15704563818) (lf 3422773267) (lf 3422773267)) (lf 62125695688745) (lf 1053962173398221003) (lf 1657386792662171696)) (node (node (lf 120407194837147) (lf 128655746220096) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 6107619411) (lf 141304358969537)) (node (lf 123705863938201) (lf 106115691405471) (lf 53332690034719) (lf 3424547))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (lf 129205167055019) (lf 5839118407) (lf 130857655943338)) (node (node (lf 810733704834072708) (lf 2031623) (lf 810733704834072708) (lf 810733704834072708)) (lf 7084346957107568115856) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 4093911069) (lf 138552827412566) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 122610110881943) (lf 9482761497348356702400)) (node (lf 11476983971) (lf 9371810785588751548574) (lf 140202833862875) (lf 3227955))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218155) (lf 128107132035271) (lf 132507057873101)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 14027448519) (lf 2072701)) (node (node (lf 4228128799) (lf 139654083887216) (lf 4228128799) (lf 4228128799)) (lf 11658630518499585654812) (lf 1008925627905540248) (lf 3178761)) (node (lf 2751782947) (lf 141300197744829) (lf 1843297) (lf 3440961))) (node (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 58829979607107) (lf 8523735119)) (node (node (lf 119309428007063) (lf 102266795671606) (lf 119309428007063) (lf 119309428007063)) (lf 1405154423445192728) (lf 101553901283135817486237712) (lf 1720444884026638398)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 122060489179290) (lf 3195157)) (node (lf 31338833174565) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 112713432342723) (lf 136355079848104)) (node (node (lf 10403094675) (lf 2031749) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 5167996997) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 139650862661696) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 6107586579) (lf 141304224751857)) (node (lf 8264866511433774596240) (lf 140200686117047) (lf 69825498701903) (lf 3309861))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 1417261) (lf 118211393167559) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 1474577) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 1695823) (lf 2072825)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 118761685827734) (lf 3219847)) (node (lf 3020202019) (lf 1581121) (lf 123710025162911) (lf 3424567))) (node (node (node (lf 9887797121271134814212) (lf 3424627) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 128107668906181) (lf 1135037413930401964)) (node (node (lf 6715326495144419672198) (lf 12215287862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 16040714443) (lf 208915598770236)) (node (lf 6375596059) (lf 139101174472891) (lf 1558297154224275530) (lf 3244301)) (node (lf 3154436131) (lf 141300197744801) (lf 1585320401457250336) (lf 3424579))) (node (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (lf 12819243183) (lf 113813212455107) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 16644489270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 132505178595529) (lf 140203773386943)) (node (lf 53328528793625) (lf 35738356211759) (lf 139103053766861) (lf 3277079)) (node (lf 10920724719606218145828) (lf 5570601027) (lf 7315431461) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 112163609419908) (lf 1630363545428901930)) (node (node (lf 1677893651) (lf 11275395112) (lf 1677893651) (lf 1677893651)) (lf 132503030849709) (lf 7315497029) (lf 132507057856689)) (node (node (lf 837756402579759250) (lf 16644636744) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 186922480205844) (lf 141304224555201)) (node (lf 2617548835) (lf 105015911309471) (lf 52232909938719) (lf 3457321))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 1646665) (lf 8389533805)) (node (node (lf 47832447049751) (lf 2031633) (lf 47832447049751) (lf 47832447049751)) (lf 11289668611578869858322) (lf 7449747535) (lf 17249018089)) (node (node (lf 12684894365) (lf 138553498501216) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 136904298930391) (lf 3326211)) (node (lf 99517145063587) (lf 11806208975238779568176) (lf 140202699612375) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 18143619768341) (lf 14362771542) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 141304224653533)) (node (lf 10805829787) (lf 139100906021037) (lf 122610379350219) (lf 3162383)) (node (lf 96218610196643) (lf 141300197728417) (lf 141302345490653) (lf 3227975))) (node (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 53330676293661) (lf 69823350956063) (lf 1135030266232520908) (lf 3195163)) (node (lf 128104447402149) (lf 13356277955) (lf 195720318058532) (lf 3342673))))) (node (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 4899512387) (lf 136905372803273)) (node (node (lf 3422724115) (lf 12214902838) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 129207314768067) (lf 1144045712696787118)) (node (node (lf 10404224882845128286226) (lf 16644522042) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 745555) (lf 141304359002305)) (node (lf 123705863954585) (lf 69823216672799) (lf 53332690034775) (lf 3178785))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (lf 129205167038635) (lf 5839069255) (lf 130857723322538)) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 1946378261) (lf 128657222615126) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 9482770506747171700960)) (node (lf 10699336765825203077155) (lf 140200551833759) (lf 105784551419033653416149022) (lf 3457325))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 1477224663142137864) (lf 8389501005)) (node (node (lf 118207768879251) (lf 16644243480) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 7449731143) (lf 16711884985)) (node (node (lf 1302559) (lf 139653681234026) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 136904298930377) (lf 3514795)) (node (lf 810742502202318980) (lf 106115691421881) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 1663051) (lf 8523735147)) (node (node (lf 119307280507029) (lf 2031796) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 62128917192781) (lf 210015244632158)) (node (lf 12819095707) (lf 139101174472861) (lf 999920078253801626) (lf 3326223)) (node (lf 819750800901554310) (lf 9445602264933595545760) (lf 123709890896033) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 5167980613) (lf 136355549880520)) (node (node (lf 5570256915) (lf 16107044869) (lf 5570256915) (lf 5570256915)) (lf 62126769446959) (lf 1053962173398212802) (lf 1657386792661942320)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 5839151171) (lf 141304358904033)) (node (lf 123708011454621) (lf 140200686117051) (lf 53332690001999) (lf 3178789))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 1941613)) (node (node (lf 1237015) (lf 2031751) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 139652339056726) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 122609976533143) (lf 3162371)) (node (lf 93469629776035) (lf 9371810785588751483038) (lf 123710025195679) (lf 3277107))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 12685025453) (lf 128107668906183) (lf 132507057873069)) (node (node (lf 118208171532435) (lf 16644374568) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 14966989007) (lf 25502392428)) (node (node (lf 6375612447) (lf 16913465468) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 1117012018962432152) (lf 3211529)) (node (lf 30239724216359) (lf 106115691389105) (lf 53332689952801) (lf 3522881))) (node (node (node (lf 927837191354318982) (lf 3506557) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 12175256455500821782594) (lf 8523735087)) (node (node (lf 119307817394325) (lf 105565330604086) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719541) (lf 101553901350691461298487312) (lf 1720444884026638398)) (node (lf 14966841503) (lf 1564735) (lf 123709890977997) (lf 3227925)) (node (lf 31338833174537) (lf 1597507) (lf 9445746397716005126304) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 918844288368394372) (lf 1925227)) (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 7315497035) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 117661166649416) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399027) (lf 22817685572) (lf 141304224751809)) (node (lf 8265006124671624773776) (lf 140200686117039) (lf 69825498701855) (lf 3326245))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 118211393151171) (lf 8389501035)) (node (node (lf 47830836387863) (lf 1474705) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 5436465227) (lf 2039989)) (node (node (lf 12684861595) (lf 128657893703776) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 999917878962077846) (lf 3227907)) (node (lf 3020234789) (lf 35738222010401) (lf 140202833862863) (lf 3473719))) (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 128106595131529) (lf 1135039063399170220)) (node (node (lf 7895918115861830975622) (lf 12483723322) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954168998) (lf 14966972615) (lf 208915598770236)) (node (lf 4228112407) (lf 103916399665325) (lf 1558297154224275482) (lf 3260685)) (node (lf 3691307043) (lf 141300197728441) (lf 1585320401457250336) (lf 3457347))) (node (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 16040468655) (lf 120410416455883) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 138550679928886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 132506252353743) (lf 140754603065566)) (node (lf 53330676293663) (lf 35738356211743) (lf 139103053766813) (lf 3408153)) (node (lf 10920724719606218145800) (lf 5033746499) (lf 23891640388) (lf 3178833)))) (node (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (lf 102816082665643) (lf 1630279) (lf 131407546245323)) (node (node (lf 1946329107) (lf 1474567) (lf 1946329107) (lf 1946329107)) (lf 106114751783081) (lf 14027432139) (lf 141303419347153)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 22817570836) (lf 141303956250849)) (node (lf 2885984291) (lf 140200551866551) (lf 69825364451407) (lf 3162411))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 44535120453701) (lf 7584194637)) (node (node (lf 84022336846697872777953286) (lf 2031761) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685090997) (lf 5302214727) (lf 17249018073)) (node (node (lf 14832378013) (lf 139653010145376) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 123709622509721) (lf 3350935)) (node (lf 99517413531813) (lf 11806208975238779568160) (lf 122610245099679) (lf 3391803))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (lf 3288719399) (lf 8560226109437932765320) (lf 8523751535)) (node (node (lf 31338296188949) (lf 14631207002) (lf 31338296188949) (lf 31338296188949)) (lf 104465886920854) (lf 1712209) (lf 16980353213)) (node (lf 10805829783) (lf 106115557138605) (lf 122610379350171) (lf 3211535)) (node (lf 100616656707747) (lf 106115288670369) (lf 123710025212065) (lf 3342663))) (node (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 129207314784459) (lf 1144046262788374734)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 132506252353737) (lf 1153061708313116862)) (node (lf 53330676293657) (lf 69823216705591) (lf 1135030266232520860) (lf 3277083)) (node (lf 128104984289447) (lf 13624713411) (lf 24025874502) (lf 3375445))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 4899512387) (lf 136905372803241)) (node (node (lf 1812127763) (lf 13422862408) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 981897982156300482) (lf 1974385)) (node (node (lf 10404368998033204142098) (lf 138550948364346) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 680003) (lf 141304358969585)) (node (lf 123708011454623) (lf 106115691405495) (lf 53332690034767) (lf 3277089))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (lf 102816082649251) (lf 5302181955) (lf 1071986469458493610)) (node (node (lf 99516339658901) (lf 15704580202) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 4093878299) (lf 131955757547606) (lf 4093878299) (lf 4093878299)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 9482770506747171569856)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 128106595147973) (lf 8389500973)) (node (node (lf 100615985504407) (lf 12080971816) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 7449862223) (lf 141303956185273)) (node (node (lf 2214846491) (lf 16644964464) (lf 2214846491) (lf 2214846491)) (lf 68723839311917) (lf 123709622395033) (lf 3547567)) (node (lf 1368103) (lf 106115691421873) (lf 8265145767599913156766) (lf 3375425))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 58829979623499) (lf 7449960527)) (node (node (lf 119307817394327) (lf 16912908412) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 62128917192777) (lf 210015244632126)) (node (lf 14966579355) (lf 7084401006900703232156) (lf 122060556427418) (lf 3522835)) (node (lf 1384489) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 598085) (lf 136355549880488)) (node (node (lf 82814444134824463330082835) (lf 16107217008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 120407060603027) (lf 16644571200) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 5839151123) (lf 141304358904001)) (node (lf 123708011454617) (lf 106115691372719) (lf 69825498701911) (lf 3195173))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 113812943986883) (lf 7584194667)) (node (node (lf 30238247673875) (lf 16912539772) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497287824) (lf 15906611405) (lf 679987)) (node (node (lf 10478020867438799962132) (lf 123159932829786) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 105015911211163) (lf 122060287959238) (lf 3187075)) (node (lf 1351717) (lf 9371810785588483047582) (lf 123710025162959) (lf 3359031))) (node (node (node (lf 630813) (lf 3359091) (lf 630813) (lf 630813)) (lf 15906250925) (lf 128106595147913) (lf 1135039063399416012)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 13893198023) (lf 208915598770236)) (node (node (lf 2080595991) (lf 17047683198) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 1117015867454455960) (lf 3178765)) (node (lf 3154452519) (lf 141300197744825) (lf 193520556818512) (lf 3547567))) (node (node (node (lf 139273) (lf 3539325) (lf 139273) (lf 139273)) (lf 11879702699) (lf 12175328513094859710530) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 128655075131446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 114912858317001) (lf 141304358887647)) (node (lf 1318945) (lf 35738356244535) (lf 139103322218715) (lf 3277077)) (node (lf 31339370061861) (lf 4765294659) (lf 9445746397715736690848) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 109964384813188) (lf 1630363545496281162)) (node (node (lf 84672462880915) (lf 17046741118) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 5436448837) (lf 141303419347177)) (node (node (lf 120409073901723) (lf 128656283091016) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 22817685524) (lf 141304224686305)) (node (lf 8265006124671624741008) (lf 140200686117023) (lf 52232909938767) (lf 3227943))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 927851487757353094) (lf 7315742797)) (node (node (lf 47832447000599) (lf 12215001142) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 5436465223) (lf 2072757)) (node (node (lf 14832345243) (lf 131956428636256) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 122060220711062) (lf 3260675)) (node (lf 10773096719422698307588) (lf 35738221944865) (lf 140202833862815) (lf 3178809))) (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 128107668971721) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 12886376512) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168982) (lf 16040714439) (lf 208915598770236)) (node (lf 6375596055) (lf 103916399665309) (lf 1558297154224209946) (lf 3293453)) (node (lf 3691372583) (lf 106115557105825) (lf 193520556703776) (lf 3162439))) (node (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 129206509478091) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 123709085556937) (lf 140754603065534)) (node (lf 35736342732825) (lf 69823350956087) (lf 139103322218701) (lf 3424537)) (node (lf 10920724719606218129416) (lf 5570617411) (lf 23891640356) (lf 3211601)))) (node (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 4899528771) (lf 130307900137643)) (node (node (lf 1946361877) (lf 1474695) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 13758980293) (lf 141303419314385)) (node (node (lf 981886983952629915) (lf 139651399532616) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576115739) (lf 1761367) (lf 141303956250817)) (node (lf 3422855203) (lf 140200551866543) (lf 69825364451359) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 1477224663142154308) (lf 7584194605)) (node (node (lf 84023517546408279781031942) (lf 92369177608216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 6375989323) (lf 17249018041)) (node (node (lf 14832345237) (lf 131957099724906) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 136903762043081) (lf 3416479)) (node (lf 774711505958748292) (lf 11806208975238779502624) (lf 140202699612367) (lf 3440955))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 8560262138234951729288) (lf 7584211023)) (node (node (lf 10330320810210796666888) (lf 15033860192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1515577) (lf 53331750412361) (lf 1153060608667254972)) (node (lf 12819112095) (lf 106115557138589) (lf 121510733373595) (lf 3244303)) (node (lf 100617059377319) (lf 141300197630113) (lf 123710025113761) (lf 3375433))) (node (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 120410416439491) (lf 1144046262788374702)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 8265082710607389065360) (lf 140203706269886)) (node (lf 87045020344130017658339344) (lf 69823216705583) (lf 1135028616763637916) (lf 3440925)) (node (lf 128105521160359) (lf 13624729795) (lf 24025874470) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217c3eb483590ba20d42ff48ed85620df419243ab92be1b9c1b888ec87530eac03383a895eb21a441086d1025617424f0c3850af3168c374457793c220d21eac5770af2016a1e5c3d507960b521b3c05700b20d9a579c4e70cb218c43444af18722031c16b490b92020d044854aef85c22bb6158836f058d214642886b093cf00e44f34aeb8cee0e7c37b4ae9853e19dc3554a758a0a29d2573c40f15b126861d286f892ff103c4bf89a095cb0e942e286f895c722b40364a4b82d214da512ca4b144a29e23adc85f0eb525fe4bf885495c30ff42444adf8bfa281c2fa4add8dfe1bd41c6872a95b7017c05e876110861dca56cc515137a17e256bc39d05b92b5606d8a6a95a721a436a4ad185261a3a3a4c7490bf920ae42e8403105617d2567c63b081e27d636689f50a29200642e8800959b26f42fa4acb94c61b32564c85d10551dde42e8776906f20dc43c4ac787fe15aa562c63b0e9227ca3f1c85d0fc52b0e3328a8c8f9b005c04a87cc958318ec3974abf86120f8255ec36d0dcd20364c3880c95771ac437289af935e214a55cc9f3150a1ba255bc36d05a92ad643c868d109721344254ab3884a139c21f4ab186e21b9a3afc75f00bd2abe291880d106f213441b85fc955b195c3544aab93d21742554c7051459208e4128822954f18c43664aa5802e04643e64aa3932e1862550ca7f06652196504881c8e9320c43a488630d991cfe39f88650d992a7e4398844953b28543684a9b8d9a2a6650a86e4952f17443688a95939a207a549c6590bf91d0641a874110ee1b92548c6830c452a3e4d287fc951b07442ff4a8b89ce173a4e3c1d10d6217fc4e3885095130b1c543c8770f6721743d94a8590ee2a0e42e88349503032c07b4a7d94960b1c42888670f612896404886710a11ffe51287fe92eb140c212840f0a4625d428a48bd94fa22f253fc33b0da1282e5058a6a94fb1ad445a4807900e1d2440e85d094f705f42e84a79816e149253bc2930d1529d6207851494e7195c3534a718a061452537c5850b9d29b632d86e494d7140c28b47cd891215aa3a3c7470f9929a641385f694cf19942fe4a658cb62982531c8690e8220ac2fb4a618b1e1b9252fc9551499297636a895592aa20aa52dc6650bfd296617683ea881b10342fa4a57816e29561b782c894a707443004a518a0e14244b546378c6e293e20885f4949b18d43674a4b85621ac24bbc62f0be91cc643087308e671ccc20589768ebb1d7402f44958c36186424a846c8e9f1d3c029472f881e17d2396c72f0e5929262128522948f18d4366495792ae2002522c40f148717d4520c957105528fe20785f5147b26f428a4a3b8426085c2aa855301fe040c235846712d51fa642f87e886cb0ff424f841886c70d941b14a3985ea0b5251bc6f50df20e5c4ca4a35895e016c2bc8652946712ac20c45738aea15ca518c4d309921aaa37ec3950cee1bf2517c67509e61aaa516c3930df128ae184818f01ed28a62a385ee944f16bc2f34a258e7e288e40f85d0944306ec50fc1db040d287621985328fcb21343f24a1b886614d250cc3770dcd285e3668a15936e218a509c66f132528461bb86e8941f26c42914a0d90ba202a505c9750a4528264398806940f26944134a05884a17f24f2c4b913c926fe18089d690370c044df476590361cf602f873d0ec9280e1b689ea940327f437249f9906221cc3ef482d8a1616142aa4743939e200c3a1882d13f127fe31d86cc8f3321743cc49fd936e209a4fdc66b0dc921c64388749104e17e24fcc023004217e24fbc393138527d64aa880093e719742fe49f18cba17fa4f7c38705ad27b61ce833293d7163c37449e9936e20724f3c27d00d9279625d86e493c7169c298482990ce20a24f0c9af0dcd277e32e86e68f8f16c437c47af8f5e21cc3e3477990be1de24eec6e9098e1b9a3bdc8610ef5276e31d85f693b3148c26286e493af0aa41f449d586b20cca28cc023003e140c28c49d386821b423cdc7430f3527462dc84830ad5273e011801f0a392736433886493971cfc43286d093930e344b049c78e7e20ca4e2c5830a61270e17682d6938313f42f749bf85520faa402c4850ad50d8e1b1805a8e8b1d1440249bd905a213440149bb8fc226e643387fe936f21cc43849b58b7614da3cbc85b0f2d1eee3a487ba8fcf1d143f349b38856148c26385fc9363202c4d7c85d10ed1f6e42d87da909f1d2442786b0935b109422049ab8a16165c2158522935310742fe49a78856199c2fe49a590e620c24d1c40f0bf1268628286b0933f096c10c499589ae26524cec22d0c55266e3178618933318d430b499790c620ee439883a932b0a0403649938e0e1bd24c8c21d0669263e33a898d8e021bd24c5c0bb017225724c4c2c70bfe1ed44c3c84d106d26161d085c50dfd260e08c85669303102c2fa497f8bea25f63a1882c92f702dc164497983a20b1a4bac975100d25de398800692eb1d243fe49678e92259a2b9c57300b525ce312862b04aa128c02d497184fa06b23aec75d0ea3014c399875092df19642ff472d8e5a001a4b6c4850c5125ae00380530e5a217c3a749698eb6217c3fa4967906217f24b2c48312c716fc2b14961869a0cca4afc37d0dcd25760ea81d712b7001c02f873110c21d724acc75d00bd255e36689558e8221a24a9c3fd0c45) (q (ReplayFast.packedGroup 6 0x9343c28369024205fa5adc59316b52dc60e888d28813027c04d874f08121cc25b7c58f16a52db628385090e6102fe04380be96d71d6c3af873508121d3a5b4c1ab045d2d9e42889c58f6221d416486e9015a27125b2c30d0a8613b4065853105ae0b642dc838f0022078a5b1c503125929a64278a6896c314945afc85110110986130826b03e52d763ad874f08221472204c507081214525adc9e50b9d2d66207851c96af071c52d4b55844618925a9c5030a492d46281878a969f004c0078038969b00fc2224b4b8c7a13943444b4989a22b825a3c8e70d6623925a2c84f0ff92d0e40085149683141c284872c9623144c39a4b0d819614c2578c1cf0396256a271c4e30b9d2b2e17b8abb81960b5a51bc5130a2204044ad493389ba10fa497c665157523261c0837f0eb922fe15888be851f06d419e828f042623222eac10312d501c603a80710ba91ebe14987ae91df1f0441d8a3b0c31232631c82429187216445fc85110e922c62aa878b102922be0bf873b0f0d22b6208851491531cd43f6476b92b21dac05048a78a0a1492452c8a5114e24bc2cc8922914f16242c78920914b24f449685851265228e15882c69143133426a8460913f0dbc1a083ba913708b4328489789ca13843ae48958c6a23ba449c27b04fe06b2447c22d16521892445cb290c45222603584d10c56092c117488789aa13442004885807600dc299487f8bea21ce31a894490cf21644788a6d11dd218632c861690bf059c08d485d8c6a17d242dc63b0c6a24fa42cc37d0dd1215e03385c890ab1a4c34b862280ef05ac06b404980ee0122429c85311920b8c45f485385ce0b84461484d819e0b5a421c05702352096311824b0ca9206647987c503560b5240bc8c110270bfc469481186de0b841dd424b8c46092c31547af85620dbc17081d1058e1ebc1dd480f836a17da00dc88f00351fc644488188fdf221440b47eb912a204a3e2c893102110de44b880e80df222c3f8406d910e1fba025c8830fd500d643f87c4804b009401a4029805210da024c0250095011e012804680830094024401d80de0072016c06f00810076016801c808300b40204013802601b2008c01100d9003e007806c803722a400d4819914a006a40bc8a10035204e457801a902322b400d480f9162006a3f8c8a700351fbe451801a8fd7227c00d47c59136006a031c06300350186030801a807700ec00d40398072006a01ac03500350196032801a806f00dc00d40538f8a014a003c7c5000d1e563e2879480bf206402f473990321ce23eac8190fe11d5642187548e77210c39d473790861cda3e9c8430fdd1d9e42d87668e6b216c39a479190b61e423b8c85b0ee11db642d876c8eff21843bf47d190c21faa3cfc8610f3d1e3e430878e8ed721843b5479d90be1e723c5c85d0f151e0e42e8782834b21740d247cf90ce204a3dec8670f791e0643987808ec721cc3b147c190e62042097c7cf025d023e3e7808e8f5b1f3c3e04761904a1d823d5c825102d1ea6412880e87f321341fc4243909a090a358c8590d611e9642b86b08f17214c358478990aa1ac21fcc7d507f11e0e3e983f88f031f441fc42bb8f5a0aea3bfc7a905751d9e3d582ba84871e9412141a58f1606923b1c789034904be3c1812e8ec31e0409747598efe04ba047c767011d017e3b1805e8eab1d8402f40538eb2014a3a9c75300a51cee3aa8052800f1cec00347398e72001a39bc737000d1cd639a8006946718ec565498b805e262a4aec03112b91bf601d8a368a03196450244ff861e2c42276c2f715e113a638786fc852f01cc14b417f80e205fa0c0c07103010a560398294836f00840db40bf805e02fa05ec02f0179076601881d8885b00cc216404380ea13a200ec01d0085010600e804089d701d4276443980ea13aa050c01f014110de1238b0c805700ac5194417807610e2157c03b086d0ab60158416809700d4025407d80fa13fa054c07d0a01009e01380a88157009c055407b80f60ab2155c07b0555064603d82ae80f301e40c8419780f2065a023c035008d012601a8048933f08d44cf419380f2064a4cac03b1329034e01b80d281ab00dc06a40d7806e035a0e2c0290389065603c819483cb00e40f241e38072078a20cc02b083110560158414883700ac20d41c38052070a0dfc029037d070601481c095f301e457c4b0f804e2c3a570c49f15c10d960158364967f14ec2974b3d8282160402c836a935f1ac44d786ec9677011407b4b398906158a59bc4ef08b521464338850966b120c3114b3389b213343554b31808a1182597c48309b521064268840965b011407c483d90ce20f2595c13107c92ca6325864d00b51d6e3ad805e964f11dc3114b25849608c2591c26d04d60b1a1c2c38516431654374475780a620643ab4b1f8a16148a58ec6310d9d2c6e35284a90d552c664e688088e631cc40034b1784560cc258ac33b06612c4e32e8a609017142c42e880b0a492c4630585490d912c3e049813301552c360d481c2961701140774b0983560cc2583c6570dfd2c160ea85fe96071994372496989d625a402f4b01845a0cc257fc5bb0dfd2be60ad813103252a7e31d8af890632a7c4184afd8902100257dc72309fa1aaa57cc68b0d9e27344234af7838e02b416d465186720cc409a89728c9f193c02c86508faf) (ReplayFast.packedGroup 6 0x21f647481eb10fa238a55ac3430c861b3a4f9ca0d10022b545a9487d8cba1b9438ac875139a27fa389c801141a208c5358b8716a51a3654a86cc83d723a446f88c7009e239c47287150e26235c4718371052607ac2c1858f11b61a3446c84e710fa225e55a86e690fb1c4c471865d11d11a3629f852f083a19741e0c6e710ee2a0c4f941eb918e235c46f83c111ae237c1b882930dd221f43a38879109621d43de887715062b24459889d110219745a38ab9169627c453b868d03d618fc2fc83ef112e05d41df833f0e9e2d0439682b90f15225e27081cf112e2bc419f80fd05720c921e0c3710dd221e442588c705260f04273865d0d190f061b886e910fa1d1c4638293078205d41dd833d067e2e2443c884b10ee1e64459889d1102197434684e5112e1d443a6801d039e07d25c4c2e702fa0f025b2c54116192d760e888a2968f072c2ff4b2387fa127c20a4a518b1223724e2c5050aa522be41185d2881310942918409087d20de28285148f7305ec2e841f183e206023c3c9cd0f611dde3358423106e27ea286c50d0a4501ce039868c8ee301d444b440994121f7a202c5030a450c863ec842c86331f0440e42e986e21ba2108c2110ac509362828850848703fc2aa421182ce15a20f8c7550f0d07b623286228393078416a41a58cba1b920bfc3ff099e0aba027cb47009e23a206fc66b160903761c0837f12b102fe1b88b9480a31ba41bf83810da21b342e78b5b068612643ae404f91be013c46e85890a0a014443b8875139a1f3c368855506361e2a028c8dd0a0a237c2c488b3113a2204374838106fe014436686d1048219141a283190ea215544ac87c1103a2d6a028c86910c61f042aa831f0f15013e46f88c700a223940bf82e511a6013c43b887510f62b2440089cd10461b443668b8917220cec1a1834514a1013e463805102fe237c459889d11020724434886b10da21bc564880110462d6c05f86e70dd216543368b8d12b21d6c20487f5009e027c0bc85170a3a175c5b6840f0362276c21c40bf96b6200456482e711ae0b7c459889d11020db41c0837f12b202fc5ae85d1068605bc06e81b50c8e0fa428b828516da084412140bf913a0e04459837f0ebe1dc44ac877710022b2417288810b1e2e345c58345013e05e428b812f0d5e2db419080bf01be07c40f681a48393231c028817f05ca234c46f88e517122e44374417f91ca014416f88df11662204463817f11a60b840e4887710ea21ec5648801141a273441186d10d9a0d0c1a28b6511b6163c2818a710a4a174424d80bb115d072602888c711be05fc469837d0562230447289eb0dce1ba446d85830a8614c405681c910d21ecc0e882ce83931b443668343068a2e4a0bfc8c111ca22cc44082c502fe072443a89cd0da21b344e98343068a0ba432287510f7107264f586e911b6160c5bb417f8d960c4c1b6838106fe0dc45c4886310da26dc411824c815f127403e405191be22cc44e8881118e2394028817f10d2218c43789cd159220043bb87b3136e27ac37386e913ba236c2c18595039a23045c788d305620b2445189c5164602bc0e4853f12b21d7c5b6873511b2101428a4b8f91be1654459889d118e0b14336875f0ee22e345c7840991be16544638b9308112e561a0817d07791026459889d110219b420441cd96ee150c46982b1138905fe46f88c711ca0144459889d11021b44366833b06860d140bf81cd0dd221dc43d8ac910021ecc41185d10b9e12643a78a5111a60ac416488a301b607245a0851694a3220445985cf09321d443fb85d102de274c46b889d05f20f941c78391116a12cc4ff8a51087122d645a800f0026004402541cd91be231c472817f0da20d141a186cd00a222cc44e88810b2a164c5c888d305622e4c373887710021ecc16488a3015e07240e68b6a9727237c2c9859511662274440866d12b219143a84b9191be163c46d85930b2a274c46b86cd0da20d141a188b3113a220417c86450ea2256433686e710ee2b244008b659166227444089ff14a2238c46c853f141d05fe46086d1068a0d0c4e986cd00a222cc4408b6511b6163c28189eb10ee21ec4008a0d104629c429285d109361cec3c3814902fd2d964e988d7061a1b441a283430d9a22cc44e88b51102231c5b2854311a61b2415889ff138a238c41489b90c0a294446c40519166227446386cb06260db41c0837d06fe0dc44698b8910d2218c436886f159220043bb89b7104609345ad875b0fea2e4437285cf16ba01440da89a30cba10e25aec5d102f222744598b5b16b92e4644e837f070222cc3af877106fa163c5c68b8b171f0d1404f8179025e02fc0704b8d836a191c2fb4b8b913a22cc5aec95911021d44322840992b21d443ad8b5d082210240d885fa849b235c17c88b3113a22d44608b6511b6163c1264b8986e2235c1be88d305f20dfc1c0836d1166227444086d10d9a0cec1a1834507ca05bc322875112b2164c2e8881d136e27ea528c9a3081e19140d88a510a292e1e06d85d0913311bc3f980531132001a5c2c01100692e0e00887c4970321b441185d096ff0204287852496fb19944a040878a1e021c2924b7b8efa041a5bcc14b0ba12dde2a18b0c96eb261c3c44b738f1621a2507c6050d9127662d089d88977168450789fa849b174437285cf02de12ec1f283e90eb6))) (q (ReplayFast.packedGroup 6 0x317634685d098b703544414c4f8b1e140c6278522973f2e945cf846098b3165462bc37b0dd131560e281ac8c7f18fc3a7483586ee20d2629c5770bfd20d6373887703a220d2628c0150235313e39f8808989b0d24368450d851a1432321c64305221a2a624c5530d9a11946244c4b816a168c29249d9941226dc4ec4c498c5a188a623c3410d9d25ee1bb897a988b12142b14c438d061892620c95903361cc261fc1730ba107fe16e81ff05ad30f608c8336987718d42fb4c398c8a1b320f5c1eb087130de3fb8438986b18ec52149f58c6227d2619c00d07792aae0be8aaa986304642b44c2f95e6211c616c9cd154d30ae273840f0d122b142fa4c29884a103c29185f5184f20a44044c2590a21ec44bd42bb8e6e0aea611c0f901ee024406b4c2188c22e7c2314c1f870e307c0998960983f01541c382ed05860b541988333035604c40df81f907c1307615486a4983723ac4848ac31201220e44182d8983308b43144c1786aa0d5c02d49718c3a094c4b8865096230e7c33d86fe8a97152c023845c8a231eac43d44e3895e050402d44c18a222c420a8c7cf0aa62ddc37484c102a2020c092826d0eaa1d7c3be8735020a0adc428440d8c8a103226fc4e30b9e174426f812b0eb930561cb86f898270e5437b48b7916e004400780130fdd304627e87230be1303e3a287a90f5629c42aa855307de04143e9c46f0fa61df2418c65911c11ebe46388d311c6235c3d788d48a1b0a443ae43ef87de1432004c00910612e3e0048b8e969f00245a7488f8012223a44dc0091135018e00480629117002444540618012018201bc009006d019600480648073002401c48858012221201dc00900750f5600483d48ca300243284b2980122ca251ac00914690d8e00483628ae700242b9405b8012016a4b9c00912e50cd60a08137066930362cc86e4901f04d408d42618b1e173a0f9cc0f047609840f9423b8bee203c60641f395e225640f9823b0ea109860e782610bfd303e0da8c0d836225aa605c2f505b5220e44182d69813034416b4c078e021bda5f0c03f169a2f842204c0582c60352601c50b0b0a148a600c0b50b362d4a583cb070bf92fe601f8bf897ff0f941f086a10e492fee2858bfa97fb19943734407880e17e25fdc5990a491d2e0f182d4805b1d2c0164bf9883e11025fbc39d0ded2fd61bd875c97e716643744bf18e021be25f7c50b0b0a14925f6c4830ce2188a5f5c56317d313643114be78cf216fc37f414d829605343744be58dfe1a4c37c488384fa078a006c9cd0f91002e38783930ded0026006800b0012220c3e24be3856a14244284be1896e13aa25cc5d7097210e25efc40b0a29220e35a888297bb0e7c1984bdb8cde1caa5ecc4c30bf92f5e115839f06712f56118833688431684210852297a7102c39a4bd18b0a29e2507c71f141d2f3e13f81e4979b1624374855506da03ec1994ad38f162b4a5e5c3f108d92de62c88b788f8702ec292434b8e761f0c1a54bc9822e15ac3108338978f0e3437c4bc5869a0cc25e1c659138d2c8613a807a87030e045904bc18a0a145a5dfc7030de92ef624b8a7097772ee41de812914d52ee60968a6a976f15042984bb5853a0a0a556c5ab0df1228e0ef838f05b51e6e2da898e888b2d043c681b683eb074445187b10f6a20a43cd87e5130e17d40fa84450bfe18b414284dd15592ece425868a90230a4c4084bb180e6006a5d7c411081625aa5d6c165074d2eae1578536975305840ca46d78c8e0d1c36b465380ae01543294ba78a4e20343004ba58c0a118a5d1c4290856256a5d0c36f17360b225afcb5f0a4d2e7e1fd8416973b21a456485f4973721443d84b99826e0cda124c33304920ce25c8c15b0bd1068613181a104312c96199833704f22c92562c829108d2ade0b0807893e30e7419847298e5217d2418c5670ad60504250805a8e2b071c55b42f38c8e1b3a039cac50c762e44039425f85e60b520acc03313e101ce32e87150dca130c41880330dce097c0ac863b00e61a243ad873d0fea1f7452184c307de125c216858f008520c6418863b17231cfc42349f18ea22e42418c65d0c761a2421e8a4284bf197431d826904be27c4418868a972f1c443e34b9382c6034a5c8c4c302b225625c7c011002600da5c5c59d13f5289e27a8a26971316844fd4b8789f617c25bbc5050aa92d4615386a89697067411b821a80eb01d44354a638c76298c3674ad596a224a255ac877141a2d4a44bc8630f82154a3d6c7ad10dd1d9622383fb082916963b285a490fb25dc3f1c9fd14d91ca64be878880eb212c344407380ea01ca145c033005e149a0f5c0530ff5073629e8b0c809f013c47488c711be07ac472828b0e3e235c1b887290b06163c46d89d310de27343a380bf11822ddc0e682e111a51ca638f88d70cc70dc433186e8817f0b9c05f466390ea0f064e689d283df0ef40f783be851723940f586cb11d222cc44e888111be231c027872911c621f42c185950b26163c46d83c111b2139c3f1828b0eb62ad443189b713bd0a2e331828b112d1f8e273858f11b6164c2ca858311662274440837d06fe234c3ad8b77118200fc55a88690fc6110c20e86bd0a5d2ad655a8ab90e9e190632086cc95730d1436843c18a7e14bc298841d086610c432e83c106da0df446982f901a2033c45a81c90095) (q (ReplayFast.packedGroup 6 0x25d43668b1111b2218c2a289b70f8217c4374855509c60c7c66bc33311a9335635a86b311ce01cc47182a104e609bc14d88d719aa1a8c3168cd70ca2235466ccc47142a0ba266bc62d0d6a235c35988e711c2194c332836b0dca0cc443a88d5139a311a66ac6b50d66239c03988e3053e231c15088d704e209bc13986c30d360b5431288d311c2334e33288349853140c35586a90c0a18b461488d88813140c26e84fd11b2103c2044cd189b2195c2c186b50a061acc47388b31102227466988e90b6e16ac3798cd1116a2374471827b0cf618ec4708aa710c619fe3e088ef0aaa19fc46a4cd38d6a195c35988e700e6238c372871d10ee2b2454185fd083a109446c85450c0a13f4364845908c2333c20183650bea217431688e10d5a19cc314824504020aaa668c4d90b6e19dc45a4ccf8a060be4186830b11a6230446381d114f220342ff4ba5917a181427e8545141e179c186830b008e2e9423083fb005533362078ccb884a2b7a664c503147d331e302854508b12b1e14086b50d66239c5098ac695a70ac41a08ad2991b160c35a86b30b96163c2c2859111d223746548c4f8d6a1acc4738c4f11c62a5431d8c8d0d761af422c8cc5948a2362646cc4f152a1be464686f499872354660c2b11621323614086570d6a1acc47388e30c76172c28188b31102291446c8c8d116a134c33c864f11c22a9c588886910d62b244008a831096276c28b85ff18821a2c0cf8cbb810a09740194c8d872e0e841d287af0da6182c22e4c4f8d6a140c35988e70e0e264c50986f90cee2b1e33a88e1116a18d41d083a50f532c4437ec8d50562234a227c8bd0d6a236c28187a9083a148c2c1858f0b0a113c47488dd11c61c1c4c986f90cea265420b8165158d113e45e86b5083a1acc473863b189e23a4343874514e2103c46c84030f52140c2e58583152a149c22786c50d861afc23186f90dea1bf44ca83a1074a1b4a244c4a10911113e0568687152a1ad420e86b311ce18ec62788e914e2103c46c85030a2e02642018c8d11a602dc460854901ea113c364870b02ae235a646c8bd0d6a103c46c840305ae0e4c1d288d7132a1bd435e8156952b1ad435988e711c6172c31d84dd195e23743668a9514dd310635a8c8c82af1ad435988e70b96238c31d8cb9004a236c36680818d6a1acc473807311d218ec4598881113a21a44358ac910022834541884b13b617d428b89b3081632ec22c841d0a4e17f4291860102ae02043308c4099771ad435988e70c761aec30586f5118e195c53b4cb98d6a140c28288db11ba14fc2dd8024996b18ec659c50316232dcc36647af91ae23541a087ae960f05a41d3448d8ad6158c09b811a84a70d94655845907fe105a012c6b30d6a14bc29884a30d7612346548caf004a133c0bf83ff08c62c1c37f816913ce320c5c7827904e62c440628045110a06b40e2805904a632e42444b11917a14bc1ff84cf0a62128c35f86bb0d661ad4588804717260054102856703861284643c0550b011b4e47188d711be23541a0863b0f5e1b4c022886f0e8e32fa583c52f083a32cc35a8657196a1d22560c0950235128e45e86f9190e1bd2246ccb30a5e107435a8cb710d212345838ac0891b32dc4348a830a6214bc20e84cf07fe123424384a3197632e265fc8d711a6230446a8cbd85c60dbc5ca4cb98dfe18940b48279171d32de3668cb58c76238a583c62d19692b066598531083a1acc35a86cd10d22b2465b864f19722c1c5c78c9711c62b0446c4b07950614c40b48b069977195c2fe4b8f917a003c5c74cb98cf61bfc13c862a996f32cc3668869083a32d654186b511c632362fe8a930cae188c47048319062238a588c8bd171e22140698c830391009645e85310d761c2c65986b30d6a32a4657856b0ac6058c04a8137167a160408d84af162232342318433086200945c74c8d99661ad465a8a4512312c4645e885b191a306458884d70026221265acc6511b132ce35986b511cd0096012839f1963089c1984caf995615ac2b18137195b129c2c04cab899212740544ca986ca15ac2b1813709561602653cb75152532960ef82d4827306540cb8139008a03d2328c8bd04561942651c4d5099a134422c8825095a188a650c3a31935327e2e18c9d8cf21bd264dc67b0ded32661408680992f170c64ac4330a5d2a3e2fe8a8f14e1324e45e80110026003c3f54c91882e323e22f8461094a1062644c70919121f1a646c62d0c46216a645c2730411322645e853b0b6214c437a852f190f05a44ca4c858e121bd2641c8bd074a0e8c4f380110026003c4428b8f0d8a0b62640c04504152e8e0228208969f09fc4bd4af181a214c24bdc8bd169d19fe07d83388cfb0b8c4bd457d8cfa01ac33f457b8af6015c2be403380662e8a018c03115e1222626c888891470bd44514b6984ee2da25c9c0951725301604a8c0493cf22f44f34b4f80222d3a63fc58d0a450b2e15882ca98fb0bb41c982d498f72ae44644c79873a0b5263bc0cb05e20b6263ac01702351c4e434871310d920461a0881098e7164c4fd4acf8a062b3a0d4c1a9037d109e39a84270bf931c6116862498df20a42fa4c6d83ba0b52635c561066531a6337870f071a1bda633c019083131962078c3498c7066c2fb4c61872628e2134c66d0dce09a42ff42f386860bca62fca850dd5) (ReplayFast.packedGroup 6 0x123c5888c3510d2218c2058ac9100228343e089db171a29ac5bb8553033e2dfc092889884a71ad466f88df0d66239c471863b047632e413288db02da160c04088e104a6328c2a486cd0e262302129c6b50102238435988e713ce22d413c8273073e0e8c1ca862b0da61ebc12986c5041109960b686b50d66239c2e18c83116a234c1cf8cc284771ad447186b311ce18ec66f8583010223844598881113a1bdc38586bb0d7e1af446b8ca3197209942dd85c511ba32dc45a886910c619445888c3515921f0446a82b105721044205824311a608ec16a81df118d099635a88e30d6602044708ca311be160c4738881113a236c1298623104a12a42568459083a2abc2918661101228344e688210dae173c2e887b902ea1dc2040c6b50d66239c31a86530d9a1ad4355826509b202044718677116a170446e86f30cae1acc473863510d6218c420867f0f1b083430c46538d6a1e3446d850304ca1aac04088e30e0e1acc47386350dee05b432987a9916a2bac1d187a88ca722f435a82650d56337c46f85830102238c38386150d66239c26a84cd12ea30a446c86050d46093c329805b095a116422e8549008e230415488d702fa2e04523478d8d6a0994355808111c61c1c35988e70c6a16ec2e185c511ba22d4282867715d61bdc46a8c831982234a355c6b50102238c132870713261be433a8677116a2b1c0b481650a06141446d88dd0a6214dc2b5853f02fd099635a86b311ce1854474878d0d56236c13288df0b1e173432b8b5684cb1ad447486ab11b602044718a990c0a1e3435988e70e3a13f42a28ba504ca1b242f385ef11ae195c09e8971148e23744318997136e056c373807906ee204a355ca990d561e3435a808111c614fc298852f086622d40ae8a5111be270638e89c094a31e3454c853f0a621ad4355852f086622d40b188e90cca1acc47385cd132e294254cc6b50d66239c31a8cc4946b2ac450a8c46932f15ac2328999132e291a4b8c5990b991aae35a86b311ce18d466286b50d66239c31a88e90d56237c3668863136e19944b88a610a7e236a4b8c6b511d228d435988e70c6a1aac46f86cd10c626dc435884110d22a0c033878d0cca2ff44cc8a610b9a0db423288db0b1214bc29888dd0862158c2b58137012a1604246803b00b225c251ac6b50d66239c31a88e90d56237c3668863136e21a4541878d0cae298446d8a4511b214fc297841d14cd1aae3c686b50d66239c31a86ab0cae09d413d8281146a2364418841d084a2cfc46d4a35917a1ad404088e30e3a1e3447486150d66239c30284fd0a8a2e942f386ad11ae28d412a8a470662218c46a89b715611aae35a808111c61c743c688e90d66239c31a861504ca236c29d852f083a199441888d909fa179c30288bd0d561a8c14d8a349063103c56f478d8d6a23a4332878c84b71ad4204825b11b616bc45a478d8b061ad435985cd11cd1d861be89ae8cff1ad428285830d66239c31a88b31102227433f45cd9532291a12dc6b5081216cc46d42378a7e00920f4ca4710d621044cd899910c61f044258869159221b431a8c350c6e17dc344868b0816067411b84e104b61dc44ac879f0fa22db4398899f08da040c04e8243068a17343b040818d6a1acc47380810cae291c435884113321194425886915062b2463288d90c2a1a1c32786351882276c20e85ff186a1a2434581af038e100c26e828503d2231c30582050d8a1162040c6870d6a1acc473807311d21e3437a87090e161af446f88d7004a30bc46d8a47186a23642818a95080602023c6c6b50d66239c03988e90c2a1a1c4188635110222745da88d919be32e45238c35162221a4435840308162b24541884b1082276c2ff85fd0d1626644cd81af033e08dc0e3841d03d2119410681ad080206dc025878d00fe1cb266fc6b51912102446d4bb58d6a1acc63288e696af1ad447086651062264c4744971844e1ad435986ff066223a41b5897116ae06b24b8c1a7176a071218ec8bd0232044408b848308fa121445a805b009608a44b886250502224c128833084cb1ad435988e70c6a285c45e86b50d66239c31a84090dea23a428188b3113a291c588886b1082337c37286e7133218642d085990b46119413288dd12b2158c3cf85710ada0c74119805a99bf1ad420486f50cca23a218ec6190dce068c18e821899ab199456f4cd18d6a102437a8cd111d125c645e848508fa044408c805b12e2018a668c6b50d66239c6688cdf11c2194446a897310ea273436686d113fe274c316833b11c6235c1508cd50d4925ce45e86b50ca2235442c82e911a6235c17c82d504ee09c41f183e9027625ca66fc6b50d66239c66eca4710c626dc5814cdb8d6a1acc47386cd148e1b44316863b11c20cec47186510c4a235413789d30d4a235c66ac6c307c5334635a86b311ce0db413c86e910ea27343668a470c5a189447044098d6a140c35988e719a2102447487090b6a16dc37b88b5073e0e8c1ca88d511a6235c663c9d305622dca415c4650c5510262c186b50d66239c03988e3081218144ba88d88813160c66886b50d66239c03988e30e3a10246148cd50d4618b441588b502da336a415c58300e6238c20484d512ea1b3446c88691056331a66dc8bd0d6a160c66886b311ce01cc471871d081230a4127862d0a0605842d6816711ba)))) (q (q (ReplayFast.packedGroup 6 0x1a9427c826f048a121c02d88b50242042c06880cd02d21d3c00488d3110a0ccc0cc88d516820df41588b66815f22f435a802511c6036c35988e711b2103c0b3862d0c8a191c11b88df04b61b0435e86c50a862304020844f02fe14dc1e686a3099202ba1e6c6b5081e020447080db004a238c50988e90d66239c45988810cae099433883cd0c4222d42fe85ff028a03440b181690846107c469833912ba23545f1887512bd113e35a808111c2036c01288e30d66239c31186290cae09943388029116a0f342fe85ff083a071c29b820701a22dc446343cd8d6a1acc473808111c2099401288e30ce222d432b80db142623a44598881113a20cc41c89871372208c43c85150a3a2d6c3738505013e0db446488dd1792235212dc6b511b21acc473840f0102238406d802511c614c4297841d02fe188c32b82650ce217f445a883302c626e42b585150477141446e42378d6a2364207808111c2036c01288e30d66239c38e853b0a6214bc20e817f0c46195c13286710bfa22d441c815d0fce24cc2f741678d6a236420786b31486239a012c0db0d6a1acc47386870c76009446d807311d2322411b8cc4804b1ad428186b311ce18ec36688691002145c0b386b5004a1acc473863b0d9a21b412d88df01b608ec642425b8a3e113c646423b8d6a1acc473863b0d9a21ac425886915062b24281808111c222cc440865704ca19e445a81450bfe17f4588868b18c632ea0abc37d05620b3a012c23b0d6a1acc473863b0d0e036c03988e90dea1c2438586bd11be235c0128a4511b6236454a81570d6a1acc1e688e684771ad435988e70c761a1c06d808111c222cc440865704ca08ec4748679116a051412d88d308b21be41d088d513fe0ac461a886910d62c442058a83109614242ff85fd0d1212dc4ae44598d6a1acc473808111c2099411d88e90cf222d40a286570d0e036c38486bd11be009446d8503155e107462783cd880630d212dc6b501b60e9437c87090d7e1af416b82d5004a02b40e388db0bfe20345a9423b8d6a1acc03988e682cf01cc47440db8d6a020447086b311ce160c06d865709b2099445a816d02c208ec0b388e30c762a6c47485c511b6333c37786cd07d221ac1428bb282cf08ec35a80db09b21acc473808111c2099445a816702c205b412d86570b0619bc38f88e90dca21d44e686d106760f9c19982a9009e235211dc6b501b6136435988e70102238413288b502ce05b42c188d70476234c22c88e30cde0f3447444598d6a235c35988e70102238406d826504b6237c11d88d309b222d40a286570b0618ec20488e9095217042e288dd0d9a236c431886d155e30d442788230f7210ac20882b1056a303a204c6cd142a2842132c67b0ce623a403988e284771ad446b80db09b2195c35988e70476238c31d8cb710d6212c53b88c705fa09945a788b505020b52132c16b02da0b5a11dc2c501b6136432b85830d6a020447086730cde096c45a88e911be05ac0b682d70dca2aac40b40db8d6a020447086b311ce036c316863b0c46189422c88e309a2099445a816b081208ec46982d70d860be417e86a5048a0aaa11dc40904ca096c35a86b311ce036c31d88e30c5a08ec474858309fe235402788590c0e21d460e89cd13a6235a27fc8bd0d6a020447080db0c5a188c2688265116a059c23284590c4a1acc473823b11d2160c199822506761b4443189b70f82284446b835100b611f44e288dc88131ad404088e101b618b431184d104ca22d40b3816b0d66239c31d88e308b208ec47485830d7e1c7c16b88d711a60f365088875139a1b444e9833b19ad099635a808111c2036c316862500521acc473863b11c608ec13b826f04562354132804f0c0e1a9435f820484cb1ad435988e701b618ec471862d08b208ec47485830102238438e897310ea273466d4129917a177c0c68b290d51036e35a86b311ce08ec4748583010223843668863136e1ba41b680db11be096c328897311aa1c841b888d681b71ad435988e7047623a42c186cd10c626dc374836d01b6236c04088e10b9604a428288dd0b7216f445a865111aa0dc442c804f11ae234c129c1df147104a635a86b311ce1b3443189b710da208c434880102510556045810482531ad411d88e90b061acc47386e50dd209b4459889d0b9e2d6c2e88515092e0534207875b0fea01cc21c40db8d6a1acc473823b11d2160c459889d0a06102446f86cd10d2218c4368801141a26dc4ec882314d62dbc53089eb0ba22dfc0aa80db04da04a43b5423b8d6a020447086b311ce08ec38386f702da094c46c84590c5a193432584a904ca236c1e687a90d6a337c46f86b311ce1814383858300d62ccc36682ab10d221b427f8823118227cc2e843cd917a18140b6870719be1ad404088e1071a0e5445a84d5099a2ccc44483cd0552006436484190a92152a132c6b504ca12a6281850511b616ec46e445982da1ad404088e10c46189426882791169094e35a823b0e0e1bdc0b68583010223844ba88db0b76170c46e88b504f21414312862d147d08ee35a8cdf11be160c35988e711c618ec11d88d9081e2a2c637881e847708ec0b686b511c61acc473863b19be32e413288db04a6182c4638459116a0e7c1d183950f5d116635a88e30d66239c31d85830102238444084b30b7e134446e88250d9a) (q (ReplayFast.packedGroup 6 0x1cac37a489b873a1bfa14fc673053e1a9a44cc27100f5223e17b89ee8d431a8434b825686bb0d7c1ae805a9117159c2b1811108fa016a440c5f1156e179a41cc329064e0adc15c8345068625aa3a0c6650e82296a114c2290021205e34086fe869f0d441a7805a9027119c3ae47a9949a18d45514781870e0b52110c22106611dc63388673001d138e45e84e2801322f4004476b917a223a399c8bd11351c4e45e888a802322f4008400f917a003a009c8bd00250f5645e83d48ddf22f45944363917a0d8a2b9c8bd0ae5011e45e8046808322f402046eb917a265202dc8bd00b51b4e120834a8d93141c284895c8d8b22f41988333044a044402d46bf85f62a020e1c25103851af645e801317051aae45e85bf0b822b8a346c635148919fe37b8b4f05b9194e4a583771219152e4d28a528a8b22f460b45438a5e14dc2a080d28a7f22f40098b848a77134c293c56b136a158c27fc137059d12a61cf833104f61bfa22cc6eb150a17fa227c6290c4609ec11743cd930e21e4589431d899e0ffc24340fd80321204118409d8ae2042c2b3408f8ea21cc404e80fd011d0c3e06782dc859f058c560423b82da08ea164c111066d0a5e0658a1c84cb16bc64a425b8c122e8a11dc1650acd08de0c785ee83d719d437a41678c121ab206dc00d11c902060668060805321a44008a70804b18b426e86a2801b1ad435988e70102238406d802511c6284c47488b31102227400688db0052163c4ba80af13d629845c4866d02ce207c1308b790e7a1fec21c864512ae2ef20b3c6b5001a236c04088e101b600944718a1311d200a435988e7110222cc0578a610cae27ac1b6858f0a0622744dc89cd10a229c453586cd0da2102c0a8862d06760c5446e862311aa0c7419940af8b1e25d4281887710ea21ec4008a0d139a208c5388a6b0a461b343688261082204b4215864703d5017e34685ce805322f400686b5004a238c06d808111c21acc47388df0e3a00a446c86050a8a13f436485e70bde04f459486a30d5a099433888b5030a2e7c45e8201008d00a635a88df001a236c014805f116a051466486b50102238406d802511c6284c474800d11b6140c21284bb081e22cc440889d0c5a02bc35a800d11b61094207808111c2188c32b8a8e815f11942818a7115b21ff44d28a09109e1e0430085fd0a4e067c135808912b5017e35a800d11b6020447080db004a238c50988e90ce225d466485990c5a2cd446e40298d6a020447080db004a238c50988e9001a236c281842509761c74459889d04b219cc66885990b461d6c01486250c5a3322014c8bd0d6a237404088e1004a238c33986b311ce003446d88b31102087c664862d0c8a191c311874f08fa048402d400d8d6a020447080db004a238c50988e90d66239c4598881113a02bc29f86050a6214bc056843308620034014805f116a05140688163019a05a44698339110a23540cc823a80bf22f429f86b5004a238c30280db0a5e10cc218800d0052020447086730c4a18ac326864b090e017c46a831d00120cda02fc8bd0d6a0204470853f004a238c30280db0a5e10cc218800d005219cc31586250c96121c59482590a62284c47486b311ce22cc440889d00be159c2b886cd11be21a4431886d100226dc411838116b6256411b8199056e012c06788d306fa059a11bcb6d1622145415c873280bf22f435a80db004a238c04088e1142614fc3398625165218ac29784330862192c24382371182193412c85310c0a1acc47388e91166227407d8095172622140f081ad038a079c17e8a0f0d920b5446b871d06da311c1a08cd911be218c43785950b2605f43dd874700be0c9c1df87a7046a0a5a11bc6b504b6159c5878131046e2704027425b8ae204f409f804f046f0c3c5964167815a1ad404088e101b600944718a1311d21acc47388b3110201fc04a85670ae21b3458888df10d2218c28387b3136e0b3c4ee838512b900a606d85310d6a0204470802511c6284c014816704b622d4115822904ee09bc46a804b019e025446982b1046e187c35286bf0e3a0b2212dc0db0a6202b435a808111c200944718a1311d21acc47388b3110222740a280d1019a234c4428199045a235411dc37d05621b34588886910c6142428387b3136e1cd416786e713ba09ac3af42378d6a036c35988e70ad608ec588416781b614c435a808111c200944718a1311d21acc473865704ca22d406880cd0d9a234c4428863045a26dc4af88d4801b036c29f852f086210cc29886b50102238401288e3142623a435988e70c5a003431186290cae099445a80d102c60334469856b110a2374116850511aa22fc4af400d8c5a036c29f852f086210cc35a802511c6181404088e11426096c3128167005208dc50786c90e3a237c00688b5045609dc13788d505930814027400d8d6a1acc47388d701b614c404088e101a20334442822d11aa32fc00689d284b7036c29f852f086614c405686b50102238401288e3142623a435988e70cae099431088b5019203440b181691182234c19c88d506fa0ac44af88770f660b2416f82e3141e235a11bc0db0a7e14bc21884330a621ad404088e10192031445a82291109059e45e86b50102238431686250d66239c323864501b614fc2978431086614c401288e30c0a284c47488b31102227416f86bf0d46) (ReplayFast.packedGroup 6 0x2e8c0e1845906ca2ecc61885631852188c37984d900260ab403287c50c0a1a0a614c28112a6018a59ccb39001d2e8e0e184591745306e4a78cbb12992e8e1b28bb316f22e144448562970b0d941e74b798502188a421c9831086158a587c00f09a230c249ec94311ea2b0c4674885928222144a648cb9836232a48fc945123e252c49684250a0619645574885923624e4617894681e303c416880f890e701ac1d3484395c20ff403246df92a224f44a5454b92a224b448f8873199514fe2dc8013001e22121e2c86b188e243a03ec451094a01f20e1c8b9078a070c22c836d080614fc36f854b15b2160c4218c8318dd210e29f86df15b2160c1b28bb306da100c42180130b7216a435a8c5514c9210e1b282ad0c161c6e2b481190d8600dc44147178fd62ec421b454b88b2070c1e286df0a7e0d945d98ca306da100c3028607055a106c00980590ac616e426c85830d761aa415583870d6a239c5bc854a8dbf336c29fc3651766100c1ce8963116e004c0078c93055a01bc31a85f5104e269435e86050c16006c29f81d112dd0f160e1836506da0a041cf82730ac622e465184030b060f145d186b518510f162c186a90d762c3a0e1c3651766328c20181c30e361c5c1d68b85078a158c2c184d90dbe1acc38cc36d17451b7e38c8c75078e1b7a38bc36517661c5a38dc36517660db4201871b170a32dc1e285630b7216a45c186050c16299435a8ba48e370d9438bc963079f15a41e2c013001e210c20c4367923e2544632894a8387328c644836508b201ac033828104fa09cc2b48563196e114c22a8cd106ce1c5c1c78c75078a172435981c2878b1c6c36f83c90be1070e30783cf0d6e1b7c0e183c504050f3e1e783d3199d31d638c86a88e2f3344359806706ca11642b48cd10ac60d9c1d48cb708a6160c139828100d6328c644836d08061c5c5d1c94f0dd221dc5648977928225dc4a3471797461aa430487170b9214cc16882cf00aa04d40df82c317110d9e03383950de21b7c35b8367026a31d420c4cd186ca15a42b18cd119ad320e3058c829747024c5d14cd786ca158c66b800d19b70db42018b8299af16ec0068cd5880627d64a689290a0627d2668c067196e09cc1408ca308061aa43028cd0999f14cc04a8ccf172533461b686f11705333e5d180f898df31bc65f4cc5928625dc4a44cc390b61b3a489c951122621cc65c8955188d32fe48f895110e6291265dc073128d32e643f8950996f0ab420d80171085328e22884a50835323625286a89913111c1fd82ac98ab216c4748b330dd130a64738b7911d12e1e11381ac88b32e1c22c801906da100c20c8365055a016460c856302da00444f38227073e0e64614860b0c0a321435b8c54990b160c641c8d118df1ba4631c877159217d4627c85b128618bc4a44c2982da00441cf8c2918831adc4724c29983230761b68b8291a323444a88945129623dc43f81d1104e26944b74c17850209e43124b87803210641b28057170d303e1a08b1c977b23444a88909128a244c4a582930cb20d0454f4bb58e461aa25c3cb87176705b40b28564970f00545c34b9f973e2e96027890900e6240a5d1c13302352e7e02789069713013c482489d8726227222cc45900d20d9400a80190832015c5c3c11b0ad12e161b2856897072d6c4a7454b923e23444a28951125a23dc212885d0a96209a5bccb7110ee1ba25b8cac916cf21744704b5b928225345fe89fd10b92ca65be8b2890fb1c342f3445990fa006422c8b578c0a0ab222cc87d0032100c20c8365055a01643048458965321c4373445998320db42b48563065e160c2df8459035a071435b8b0f929e2c3c4a6445986da071c4a78b7d08b12c3e374887715e72b24571c85d12812b1615587270d511d060e887409233247448c8948834b2ccc0d2493d927a247c4a2887f158a2bca446c85b129624fc493888d19a924664a8892b128624ec1e68500911b109448c487d90fa2b8c00c840308320d941568059094a111c305888d16ad29964a489511256250c49d862f0bea27f4532488d8b5216e460c8569065e223435a81c4911b160c1b681ad038e1acc44689510e82250a446cb0f111a21d459481a514e224b24fac94713ea25025abcc190afa136a59fc9290b1e24e2599c9fd0be921f6571840306ca30642b1887d11731adc06d487d8b062c4c43e488d929622e44468927126e02bc374487d9292254443e894296531ff440189b712fa1ba443f4b13986a251a587c85b0e7d2b8e2df8ad986ca158a563c4af0c452b06312864b0dde0b262a282c8956f058c04a80d695571094281843f0fce1e921b4c05700b20da254cc723046d2a5618082c2951f073c33485fe921b00444864a818e462e1a529c38f07d129463388673171d28a653885150a0a248250ec41308ba284e24e8400941f019c034868093bb13f451449cb8572213a066c0cd0a6d27160de82c28bab03fc2ea49c186ca11724cbc3a50b6e1bfa3d6c7ad06492656065853d0a6a1f1c37a83a50dd5264e33b8c0692e30a7410148df91be17144b84973890a188a4b8c8df0b86003a4b5c387066524ce13986a8921b003c009843691bf033c29b48dd8722279c176838f171e0b6246dc7910ea52366242844e88e711cc26d84a5080122fe1af8192917b0d045ca89cb0f9122ce1778ca4913b))) (q (q (ReplayFast.packedGroup 6 0xbfc39085f1031e0da43c386fd0cba23521b4c2f9118d0bfe460832b055a182c30284530832015c1b28ca30056064c078836905fe2ef43d788f485ff0bfc463cc1d05ad230635a832a912b21a44318ac9150626dc44a895f119522064fe88668f0f24244a8894b11ee18ec158893d16c61ca232ec8e3118e230446981d10cba0b941be8a8912bd0da66498ae115210bfe36382ff1101064e0c986b306550c363c389d2832703c41958709080610641568c8900ae016422986050c16335c46b870b0d6a1be437b83690b822c841f183e7061a064a46bc6b511ce235c434880114e230d4493443f91f623fc481843f11f91c263848aac956726e45384a1593a628545584a8583a22bba495c92b129224ec559891c91af1b4446b88d4927b169c2b148f5927a2a1447a4c0f950a257a605ca71124929b64bd8b8f05b52406318868a90cf219c536890097d7025401b4ba382d62e8a5f4cb3f129d2ec6607890e9747058c2b24a6d94da240a570c48317d5087e10f82998532095a114c22915c12e4601b803918152cae2418be89653120c2d4856295c318945a78ba30d0526ee2b385690b7e2b8221fc4e7084a29c44dd843e95f317040788be494f304d459548db83c20b7234ac3e307ce0c2457c445591b606da228c2b111e510562818a788123024401b432b98822ec4015832b0b5a10542b3845308a22e42195c32b0d2a2ec422a8b290b5224341b28c938c4609ec3144455805616ac4b284150ac6159c229845108fa17a40ad813108aa32e402d4bb18d2a3344654490d801e324c0088bb112193346015841906ca015c02c8cd2997319ec603c21f0c492d7608a80608d2b0cac015840308320ab41b28c8900ae114c2b482cf0a661a524fec9fd16b92e163378c0696272c4c43b432b805633441958cb90ce619c45c24cb999720caa66fc2290c49334e2b4885f002a113a668c365042132160858115190a016a65cc3650c4532165aa806094030b5c16a803703c22e3a195cc4106562ca4201894f0b0625044a6885d0cca280262dc9051282253447986351666216260ec2cf0ad10f3e1e7894e96bb22541be8b5c97ab25144a88cb912aa291a483c45308a2179a47ac907128623d4332895e96bb21744804895912a17d2594c02b15b11056591841513bf12ac2b1490b920a243c1b88b82879f2414479837d17050cae078832b00562f944c983650b8216fc1e7432b855a1144078832b0e1e2f9435586770dbb0a843544455801e046a1b1c02b0bcd0cae2018311929a250431a885d12fa0f1448241c38da2291c48541918cba199449f40f186c6334422a86dd07f60ff400c80f1038612ac201841b1946181430581910afa0c4402a86b30b02277c1cc832a93bf004c29fc5a909b50cae4688c4f14861bcc419893c86230db42b9805b022205042b5853f1909064600c839f071a0c440c8856b026e0cbc195805b04ae1ad40e049778c0a1052350c27904e6095a29fc39917a903c61b18cd101e211561fe8629182e254c197856b02da2d72078c1c30956106c2298ca301e233441fd83fd06c6100c36e84550d4215f429f869512ee0e2400985b909b525de2b9835b075e09e4297855d066d14fe1cc853f0d291a8666b8695997625da22ac36319a21b740e184ab194603c41fd83fd06da100c6278455195215c402d869514861bcc4a4895110ea277a34ac56b06560cbc1cf801309b6195c30786b9037a095c1428c4f0aeb17d44be882910d6211c3458949148e24fa22acc1d06230e7c2df801281e333441fe836303861a842b980f1032b089431440f18d420d8c0e1857306b615d42b784ab0836182422a8453194633441fd83fd00321b7407883891652004c35b84d9038215ac197869481e333846698cdf075e006400b839b032a1adc05580f10622316a669c399129e250446688f319a6243a350c36319a20ff41fd8ca319c20db42018ce30ad60cbc4b68b828d2b1a8412b89330d2a136c0094ce386c633441fe83fb19463384201816d183a305c4a98671002533861cf83a1002616fc33a84da8dbb05b436e4cdf8a7e0ebc0b4816d0a6914fe1cd852f0b72004429f4cdb8b76335c37586f499af16ec2974cd18056070a667c169171d31d600c8c29111205b40094c2f8ab6188c26c86829853005c2428c28924715c402d4915922a248c4928c2f124d1c6603487188a03250c48e892b0a02252262ac2810de92e8e0d68062846f1c4411b4b7985622f0a5aec4d900250d8e1b181c318aa156c5bc816d00560064444801291af0d0446b4b138f6624144668b5d11e524ce14089328e3301ac1d846f3989e2e8a36ec06902ca2b842b54459962625321b1c1c30956100c1b28c89194600ac20d801708a6115422c86f30ad61acc36e816d0b0615cc1b18013075a136438c8b29854e31d21b1c56f0ae60a041398ccf0c1e160c139827906da2ca41d4836304ae06bc4a788710dd12ca613e816d00d61724139836d0a660b4410181af1652253a667c6d90d511b760b685730b7616fc009827904e61b7412b81af0d66332e2fc8cbb905e1d14641ca7112511bce0e1802b19460d9420186f3001a307262ac1c306ca00ac00b8c2988b215aa5d9cc4f14851bce00b84590ad605b437886f30b7616fc00982730d5200344fa4ba3905227343668cc488b304dc0b2811a8387) (ReplayFast.packedGroup 6 0x2c52055c41b0092016436086c30d6a14cc055836b01f20cc4069827705a907061fe82110806004c2dc82ff0b06006429f86c30e950696188801b07fa15a4088821100de160c036807d01e2100c0d285bf0b761c2c37b8013060a195c13a81c10c161a5419d8501122a140c55784250f0e245a0e0c01903810696188801b07fa15a4088821100de160c036807d01e2100c17c8c4f038a182c185829d06ce00d419d83e102de06942a543cd928624741e6893a8a9724dc3798a2285f3160c20180130b720be417fc60b05fd0be600c853f05f21d2a29fc40311a2100c128cc63118107060e0825108261842182c34d060a0a62188c01b07fa01b4078807d00de0c42196c91f16662302188c7090b06100c35a8c63118223a20e2c0190d6a071214cc33104de0f8a0e2c1c10806184401a841306760712128c34f038b0a6402d419385420f9a037c01b07fa01bc03e8605002e106c02b885f0ad101be03e86b300fa181420d805900360ff4108806f0ad2044412880f1062207142dc80130d761ad40c9853e838b181c2e4806b0d760712188c07d0c0a006c1fe806d042201bc65f8ca30b06100c38f86b5065a16e400982a10d52195c188432d997e160c4738b7110ee1b945b3882f0e8a1994605406f8b7e01bc009425180fa1acc00d807d04a20ff42d68605196e15a2128c01b0b5a16a4009807d0e3a0ff42b48111032603c43848c930b4e18142c1840304a2177c20d8059065a1ad429fc36b06610cb638e82a10d6a1aa432b854b06231b9443b8b7111cd094638e8ca30d8217c203ec01b07fa158c620801b07fa01b419685bb19aa0cb42d585bf00fa006c1fe8211002601b4128840311260c42196c01b07fa01b42c18403065a03c400d825107fa01b42b4801710be04c4108880f08060f3c485853e8cb7015c20d453f922624221e7c5830ac22ffc29f860917120bb41e745618e4616a41f382a1002514fe30982a907c20bd462d894e879b196c615432d929e25044a3862f06590946620801b07fa01b412885bb19aa006c1fe8569022201b412885bb042216fc0098403199606bc1e68413093f25344a084378d1a246a1e6c05b043a0a6c12b85450d710cb64a089470fc617d214cc21d0531094600d83fd00da0942156c8f306ee243a128c4030d0603c44a78331041a100c4a6894110ba18d4332882710761862114c5031491071600982ab0389064e13781928443091419841e1843a0cc20e2c4cd09b21aa20c9c21d04f6323402d406d84222b84649801280372b6443e86b30035012e4a28917124a24d449f8191079a281200dc1930442012c5a48211067621f40f080f1003601b42df801100de1aec37e8251055a182c0e2406f8e0e2baa036c22100960cec2c184030a7e00d646581910dca21dc43a8ac9139a330c662401b969230c4201806f0fd600d42dd87f100da006c6618631173900d65a48583006a08a2110c04b10fa064c07886b3065a210c1108856865b100c5a48c3104220cb42df85bb086e32c4008443780de1fac3f8806d186a006a036c6050e0e01b437b8635084a195c56f432d969208442c1840316ae08a41988227002216e42d48c4f14ca21fc36642299692235201ac607186201bc21b80350e361d043f7404b90fa064c078804b0ac2260c2b185671116045c196825104521aec37c4229893e25dc2418229093e25dc24180631885158643e86b301e2064c2b0853f00960cec20188d3119e006c3f5863b14ba17d2469c0f1032615841b288d48a7f2d5c43e404b90fa064c07886b30096234c2b1404b809603c40c98b010806238c2dd88cf0a7d238e02580f103262c0463588d598621c5a025c0f103262c0443e81930c0a2c8c61881e10095158660c85610dbd234e24f86c4919f170408c8bd7161d232e4a2878712a1231e281892e90ff21a44318ac9136e21fc460c1910dc9224e33b870f0db921f60f088e490af158c2b3849f0222016a3d7c63115462c72280c92b13f2140237ec6f90dee16fc44986808ca7194c47846df845a0ce20f0c02b03c2114c15641e18d6a0782342cc4f0bea25f4414886b108e330c46789491286244432c8a768a7f006c3f587f10c762b3453841e183261adc07883651862100c0f0853f0f8a306436f86fd0ac608442dc86848f0f297c42e46fd8d6e100c61887c518321a1c4a78ccb004222ec4a68929128224e433280af14c11b7e078819306ca100c35b8c310a7e1f1460c896315f21a16008822706621a0e19d865d928225345798869149914fe0c986b719120d9461884030c1e1f1460c81bb0a7e27d42b182110b721bf229fccd719a907860c98ca306ca30c4201853f0cba1b7c0f081af129e17e441389b70ac6160c5be86e483c3100c0c980f106ca1adc61884190a7e0ab4651865d0dbe015c0f08c110e460d340c789070662009c2d482c307ba2ed413d868483c319743c38c31129e158c2d487c500221a0c0f0890f16b60ddc47946df98321f1229fc19306ca1e1c35b8c89194630c430786df0e2e30640dd857d0a7e1bf23c3c1170b5a159237ec68303b6243236fc5ab0ac51a0e5c380108cbb16ac43e432b8c46324c341419386561acc0c9436980d6215a17fc6df123201cc446419383260cac15686050c1623045cf88c106560ab4305860508a6106402b8365194600ac0c980f10806)) (q (ReplayFast.packedGroup 6 0x12cc335883511e60e6c1cc82748abf256421c81750ba50c5e27e86070bb6157c2d48316817f253400d8583017e11f427c860717d21a142b580fb0d7624141b8834113a6285443186570f76189c10683268d77306408c87c4817f160c4a686b3003622ec45588910d7624e45f485930b2a1a1435e86c30d8224144e9886910de1ecc3a38a85017e23cc5b288c48d83176c3608abc8d871acc43b8875150627340e785dc8d8322ec45588910cae19b44ac87510242016c2c08b5513061f1235ec6451482148235dc5830abe11e2359cb8d12aa1b5a23cc9050682160c30a88bb115622442a886d1142a21a443184c70cda2b243d98521150a23cc23c89290b46140c4ac884f0fa20ae415b84710e6200cc20587828abf15142af8983188a158c3e28483045a070419b81170d79157e128822512da30f419b87c50abe3062342c48506091a0e15c80328cb712dc2fe46538ba2173c0a6875b0fea10e420884990be918e63fa84388c372b14354826f0c4d184633982a1071204a41f346078c96006c2b045df8a421d4223cc4fd0a72278c0688a510bbe193434b84788c0b10e42eb441b85da10cc21888dd0835177e2978531086610c40678cdf009517762c9859512b231343a841cf839e19b42ff45db8a8a1b122ecc4fd0e460a6c2bec64d16a10a6e02d818d053515d6112805a8ac3192c23e856d0961091e2b9888a8353091c0d4455d989a2fd22adc005039610b43004521882219142fa44c3897e2f2a1fbc4c30a420fdc216454b85da0b520d0c7d10f3e068229fc723031e27720adc15b026201e2280c4fd0a72179a0d0c77f000611b430b861b0c72068223cc2510bcd115e1c38330888727345234441886200ea21fc8dd05ad106e4268a008833030c01b43fd8a6e113429843cf821e159a1e6c73d0ff61104221849709d50da62d186ec86cf05dc3ae435b891e016a19ac36d15ed0cb62b4861f066d0ab6156894e865716fc0f54317982e05b413a4311942e1b9a185c7d50f4503e608c80f913050c16218840085ff159c2b1811108f2016a17ec11913060924199856b04a20504250858085f3092417c429b84a20a6a17cc00906650a6e2f684570bd509d600786bc84bf222c128c56d1245084629e8a98838b2fb40e081a5022e15ac0bf852f0a6e03242a741c1982e07020e1c17f0a6d07063398650834b004c5c78baa832b0e240c941918cda1d6a08dc059190d03e62b584a10a8a0ccc19b8279046103c639a87a080df04644b0406d94ce250201ac013022e15aa00dc01b0d66310400dc03501e201bc00d87091951006e07c801b0956106c037860b00da106400c801708a6328c1b2803501e2100c654856b0ae20b3c08d806900ce056c19581e30bde1b1c3908bd505b623d40c88895038503e600d84ab00de01b420c8ca306ca1d9401a80f1080632a42b58571022e016c0ca857d09b6004c10e857d189e2f543798191106617fc0e38283050a15d2037c01b0956106400b841b08a6328c1b28035080632a42b5857101f201bc08d815b0bde1c3422c40f9803612ac20c8035195215c41b2856b002e106c2298ca30eca100c037811b0a5e01a40ad85ef01f2215419540f993ea2f54391890a80df03e400d84ab06ca00d4654857100b6065403740f9803612ac01a841b08a61d9429740298052274a055c94f120a2854487407d8f8e178c66b404b807600dc29a4035806a006c2ae84ab01e201f405585a70b7616e42de80f908a6111c3058533171e012c3598210809706940258572834b16040a0833281f3006c255841a815700d435980ab01e200d4384807d0036157425584030b02015409e81410836182c0e2833311ad02ae01a86b300fa00d400d8583095603c405583690832106c2c080190c1601546178231066a0702055c07d0036156c2c18403005603e4649825117a901f601a801b095601b6302841a80970d6c4c840359882100c22c801b095601b42c08141027a012c01a855d01e2100c03e85bb0b7a2f5419983cf121501f6025806f8806253465d8ae280db100c2d3806d009627d2036c01b095615c402d85dd0bb2176c01a80f9009603c4201829b0d52195c03685ab0b5a160c4a68bd50dca21d44e681c30da20cec2b0406d803612ac2b8805b0aba03c4124404b806a006c2ad840312a62cac6498657034a004c2e08583129e1b9443b8801190500d6015801b80360ff403e86b30ac601bc00d83fd00da01f400b80f1080602ac01a89bb0b8216ec42f880f00aa04c4025860b11ae071638583e716421bda025c9bb0cb6217a01ac0ab00de160c00d83fd00da01f407880350096071430582118d6a2e7a0e2c4030c2209d41b381c5110231ba0e2cc4f079a2522025c58307fa005c2d38ca30096114c2b4885f02621aec2f8404b989e100c19640358b06100c07c81a514ca07043058367032223044468035087e012c6378875062e20f44cd41c18806299400c853f03c6097c5d241a58b7216f400940f98b5216b400940ab8622006c1fe856902220844037806d00fa03c420181a5015616fc2dd801301f2182c5d9850081f3100c07c861081570694188801b07fa15a4088821100de160c036807d01e2100c0e080ab0c16071413ac2fd194907161b38c4f18de194c03983cc815701ac2e48ba907f6005c20180ab01f3104c02d8685043a) (ReplayFast.packedGroup 6 0x18b45f64127920a182448d840f105226e44e689a3035e198c368851d121e0cec04c8a9480df2534304891b00de202443a86e50dd2195c1b685db0c96109c1148317125101be03683130c12246c3bb840f1176224441489b9139a268c29085f5035e08fc316806f10ee21ec5068823045224a409389390da2174428e833b0256026436982c302fa053618388c4824f169c12f406f917622ac44886e50dd2195c336836d0aba109c037890e817f0bcc63d409d85520c04391835d07c5006e02786091236006c4a0868d1299006e472814d120a25340278609123622ec45588910b06079c2a8809d127206442a8804f03ce224445588bb0c12246c4a6814d120a027449c85830336176400d409d881e1af45228647013a02fc43488631592200454187bb024d0276207887710ea2b244008a830f7a049a00dc01b04a202720cdc14d129a160c027860900aa066c5f4811b0445066e1198905009e182448d840f117622ac448858303ce15440e2886910c62b244008a830f761034093c9a30a2a1114283819b033a17fc37184c71072054c09341c5837a0a9402a8233120a182448d840f117622440f38257188a087c48785df188e31343e286450eae06645aa87930cae06dc4388ab0829b053447241918d2e1a6432683290ddd05364a6804f0c12246c0a6862d1489053602786090b0605340e28be880db193403640bf8b26165455c8c7b0e9e0644373409d817e016c04e83cf0f89095e53f89d304ae243a194c2510bda04c42b3409d813a181a093c6af0a1211140cd819d0bfe1b8c336832906461d540938b7a8c0f2fb423cc4790021176600c88d888f319cc66f42cf8e46206a12bc3010e46206c2b082c30bb2009a111c5670ac60b3c0e141b98372088c12b421f837a0a9402a805906021c8c1ae84790ac2087c1618b39004d177e2b38b29022a003c3b88c068bb3061c2f2877117691586184818f07d5092e242824a88f31c8c0c3881a86bf11f460c432d88fa04fc02d42c9827e0b0a10dc1110ad50686164805a829b01b412f40bf89f61582036c355054a08940de8256809f31044a6806d029a24144a680bf0d221a6c34b862d119a22ec448861308761a1c377864b0242068466c890f065a24e4027821b02de1b3435e861b10c621b43a889b710461fdc2e989fb08710cb64828cd9121e0634472821b920a0d7c52c83eb07ce23cc16f836d162621620d0c121119a160c482894d117622ac448843b034224e42c785930b2a1af430d88c9043506862c185d908f2243a0a6c94d00da02fc343864d0dde192c30988cd129a0684090862d117622ac448843b065a24e436686bd0c3621a4431886d0ea22a0c4db88230fee073c4fd814c865b044412888e50a8a0cb20d0c1210c5a22ec45588910b06097c49c85930b2a1b3435e861b10d21d4454181cf12b105663fb855e817f31044a680bf00db01b4070ccdd128101b64a688cd0c2601b448788e51282038447982ed088620cc43a8a5b0e2a2ff2070cac3088620ca036c94d128218d43328a35120a2504332883511e625343598583117622442a88313034224a4303844307fa24e43ba883310ea02b406586bd00da2a3c5fe88c502b205f4173809f01c106864a08665106a253435988bb115622442d085a30a0606841bc89590f3e177c10c8b4703462dd22efc6350c321ea441f83491592177a0d0c9410cca22ec4558b8317fa104443b887515061e2c41e8a5b151e2d1c0d089588c0f250429c84430a5e20cc20e806c884f1ccc4b987c4862f046417e89d1067216f4115800e829b256421c814d0ba502fe05f86b885370de42ae40bf929a006c46688bb11562244309843b0d0e02fc14d89390d7a181c482861b0d820c5c2138929015e27ac4fd86530dc9109e30d86bd117622ac448843b0d0e1a142de85b904ea19cc66f87c500fe1b1c43b887510f62a0c4e688231572014c3a987fb0d8619ac5a384268d8f1ba442c836d11e60bb442643179272186c45d889108761a1c18b8929015e27ec37943178c361af421d8687062e1b74363866b13f621dc5418a8d0bfe23cc0e3854a8d8f186c35e88bb11221bcc43a887b139a208c55c80530ff61b1a379c9390d7a22ec45588910dca1ba4329c66d18f621a44368ac91046194a36ec8bb11220db4374887710ea21ec54189cd10462ae402987fb0d8e19ac54688dd11e51b1e49c86c38872173a360c8cd129a184c05f829b1272186c30389050d7a22ec45588910876160c5f4858f0b261654360821b00ae11f42b582cf07f91b062c988bb115622441b686e318f60df443488f315060bb435dc5ff038e0b5210dc21b0cda15dc0e7421b92b21d7c3ed821a8c372e343238a4084371e7c30a875102422ae41a2858110d2218c2b38a830f7603ec2ad821b064d181e1a686070bb62584198847d0d76045c1158bed0025181e5f68389071609d218bc67109e610cc597429b89fa0c5c3918905053616b42d482750ce61b7214dc4fd0c0e0d74391829b0bb20a9c32b86710ce609d40c38a5911e6303c54640bf929a233448780bf0c36198c482461b919a253448786b308761a1c18b89390d7a1b042ed805908fa13e430d86570ce219cc372827510ea045c4e68aa08c371c9c30d46c1917622ac448836d0dd221dc43a887b1506273441181cf189a014c3a887fb0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c16641f5834e00e2046c08d0a6100fe01f837d05ca07d21afc63514850a5624887f509d50236297817f011909461c7839111ba22d2004c00d001108e62b684750ac507fe33c86dc811f0ac428187890d621ca44c38411081617f42ff8b050856075c4c5808f12b1045637a81150df1070e4c782748373283c12f41158a763262046c56309fe15aa004c1490c1e023400482950292251c00489410c5e241404683b30bb2195c30781e70c1a006c2a8870515520d7c47989290562140c427878b194e1e243948827108a20fc2158257082217dc345886104720942004c08d0bb2006c33c867b04ea0e5c00487050df10026046801b0bb219e433d8275072e051432b81490c1e24144a388bb1122253431d8009188a159c2b181150216058c23e861d0f8a070c0ff805b033224a447982a3056206e419d86cf10d221ac541850f0f1500260a48947129a18ec48285d9003619e433d8275028a023432b860d0c1e22ec44886cd10d221ac541884b0d160a144728301001224a456a82570bfa0adc3414009872e2e5c1fe811b02c6057400483e08a1f095c2fe850f006502360a4808d0aa2251c482860f03ce1972046cc410bb2185448781490c1e24144a3894d0c76311c1a0886910c61b1c56487bb13b617d4046801b0cf619e413a83a51506195c35c82ef0d7517660a4860f003617643758699052b25341d98941120a079c2a88443108e251c4a086590c5e1a2c344894d08b22a9c24b886910d62b2442089db10c2266c11c82948dd705244828551128e183c0f385d90cbb243c620865c8dcf1a2c41d88448cbb25043178659129a311c1a08a9f10d221ac32e87af05222b244258841042e276c3448861092e12d45e587f30f2a06da2eccc410bb11b8e1f984510f1517660a48947129a18ec482801b0dfe17644b2856707e603ec0b288f30abe09d41ca890e8bb31bfc4a3894d0c76241430a84450d9a11642ae886910d6218c1f98ac90f76276c12b85d9121e1b761ca839704e917661a0808c8abf0ac41a08c4706de1eb21f9c5d9132e157c37f408d9156224447982b106de0c94191878b033a2d2c1f9808d01e11b1e1468661153d1b0e5df856f0e06158c2698c990df10a5625a821504a3094414a46c180d221ca34dc3a30dfd1a6638286f48d2f135c269840100c91a4e3888a2c81a714f406946918e22305229dc4d70a75025604a87cd0ad612842b3466588ca21822efc43319ad176644e86fe86bf0d7c37c455d890620921afc28106be0ff4375853b171d148e53680c703fd131e18081bb0585111623e8ac6884f059437f42c785460f820d2c3a105fa01820cdc4a10ad5052600d81a50292066c35581c1873e264a0cdc7010df20e7c1d085d88293006c0d2819b0d5607044a082590b7616ac2c1894d0886207c4048635127224a445d88910a06291c4ba8b530a4617445888869123602240a48ac90c1200cc61d81b1119907060e086ef02222f5a0cdc1a50036157400d8be5003606941cf83a104ea0cac00d81a5073e0e8413a867509660db4487844511e6253445d88ab11221a1c34b870d12722fb44a08635148e2914434886d10de246c56488010f321ecc54188230e8e18242908c3b10ba23340da840b05c2074454782cd058e239404484c703362eec49441a59882006c0d2870f0cca006c0d2870f03df0e5c1ca85d8838b1bbc5f641a5929a241400d890f034a16ac38684271252140c5f285df198e23ca0d2c939120a2534487834111562244343801b0da221a4431886d159220045068a83104614840e281a5125229c42818a6b081e102c42789b3010a0adc158873111e61fdc2ef81ee838b2534482890f068224e43688869159214844368823150628344008863115622443438693038a2bfc4948a710a0629ac207840b109e26cc04282b70e621fdc0f7c43917ca160c2e741c58d261a5c4a68905121e0d0449c86d110d22b24290886f0e8e21b44118a830f6622ec45588910d0e0db4111891b0c1223345428b8d11e60e941d1827509662cd44a08a8f187607140bd81ee84471b444348ac90a42218c3dd8801081e268c52285150a3a191c3578507064a0c8c092819d044519965f286ab0ca719dc37b4605950a23ca2efc3a50746176619582748abf0e8c13a455d871a2f922adc677182511161ce8be4834b16ec22281a4898f226c4c28aff07fa0e7c5c784330a8600544c1811b01f1111613c83fd06562f9433b8cce834b16ec13c832b17ca19dc1af81a4884f16ac3e3827906be336c19586770a7206921e7c67707570e8c37b435f8b7605a40b2856b03870ff40e14329831a17b218bc39f0e66018a13cc5bb0de9097e1cb85c10df50976062803684af261c42586610bfe0974345425197961f543d3401b80362392119c3ab11f22864475418b8a8e0c1c053818b1659006e35b801b1835076e0ed89708037006c4a742238e9e087e5a089cb0e5907ce325835e838b1d3c3a8875b0fee05d4302419b8e9e1d440f987d70e5a1fdc2af85910ab5064613c833282530a843398128825702645354127802a009a070c301037a080a037cb3f12ea24a200dcc410035013e17a8c6d109a2e4200dc01b009e03844a6404f8036013c472894d0c12246c0378905024e202443a82290dd20ba442c892906da243c47981ff147222cc0688a4512f6) (q (ReplayFast.packedGroup 6 0x2502319c1c70bfd0be608b83a105f112263ca811700321222303c89b073a2fc434041c38e02194c0e145bb8d02215c13a435988560d622c8c2910c661a2a2c6c8ad137a18da2b9c0c70fc50d662c6840483c3103c48d40eb801a019c03581c103c224a4620894d01d60e540f786f90dfe251c33d8b4f04f625044428aa70c6221ac420886108ca0d641e5830f09190d660f78947072a1bfc33d89410c622a9c435884110c2119432b886915060d644d4852686b3019c32b806b033626a42a140eb988207041ac83a3121e310449c894d038207841ac839f120a274c437874710c61eec43487b306820a043e689290dea0db445d88ab1122019c47982b1064a32f407d88c50ace03ac384802b00121814466822312361504022877f08c61a7430340eb8ad60e7c482890f00ce210c4da852f0012181407480eb0f4e23321acc6f90dfe19dc3954353802e10c42a141e184b207042a8851f03c201bc18b839f06a60982114c94d1282140c45d88ab11221ebc5238cb310d20ad41598a0d0e9608a43af803318fd09864a68941127222ec455851f128e09844fa8aa70c6216342c8886b0e7a21043f984e310c10d4e33b86fe845316443e141e18a3e01bc0e088e506b2078206ac6771319025616e82d505e2025406a421d995627020f0c21d03c215ca0e0c00d03821aaa017c02f15b507062dd81c1062e01ba0e0c00d03820e542dd858300de08a40f78261928225344948947154e27343ea42298e0a0e541a9833104f61bda0e0c00d0b7601bc114843b0b76098434382590b06070445588bb128224e4494890f129a140c523886910da20045068823115a10142e786eb085625a2114c8e50d6e16ec12c8583112222ac49c8929121e246c4a68229101228344e688210da21bac1a384de90bf28944624261801a23942c185bb1252251c4a0806f073e1f544e68a4704c11f5632c8503155e10a421588bb112220244198b530faa25ba113c285044d1f5e3eb842c829b24140a6890e90b3210c2b5485787421bfa42ac3a311b51d2631d8748908b01a4241848c8f9b1f3437f4843899e0ffc244483986122cea0f0c39f03c1087610e8bdc904b18c4435884110c1203e24b85ce8ff7183c023845c8fe30e5433d86fa834b069413a47ef988a158c2b3847d02161bbc64247eb95fe1bd41cb872a8fc70bc416b4427941e109a0a6c8f30c0a19740a688cc84170a940de820a87970f2c4f847d5815a071c4c582dd11e51f3637a83950e551ee60c18abe8f5f250431a894c8f5b301416e47a78d820e9c4f38c8a8f2b045c1d087948f3f15cc59e479580ce092236fc24504610926124833885ff08943268624833704644c1819b15490a0e00980110f0d089e1068282843b260c113821d05fe018a17ec5bf022e0bf436f80608b7f019c03485be8f272a743724787807600dc29b478383be08220c8c191066d1dfe65485310d0a09723bac0d1171d1dc613b827d066102a6230845f094a02a2244c56b0912159a3b4c39919491d965c9856a8ebb00dc01c82d88eaf2ad4581474b90021e2c28a82b505662f4a3a0c2b50e6907ce1168741158219c40088117066e07cc2a247458a06282a3a0c67304562b02399c44500b51c864bd8b8f15ae22da124c24904611c7e21485fc8ca717041d086f881e303c410c45d982f21742146c28d0d1506961d081a4862f0c5c08c8bd6834b045c36f80670b8206942dfc48500690c5e33d822b062e1214315421b8b7e2f9c241867912c615ac08d85d9065e189a0e2c483043607121f7c63511c101be00683ef129e24144728be900de098635b894c80df24a428184bb127222ac45d889100e601bc05786e507021ba4336875b0fea194c40f82610d7a10e2329c9b9139a22b405f45198562230a1f7c3ef001a23944828519125107fe37c81ff0de91466281865311e60e4c4fb82ed03de0b5405681c7174e1adc4a38503127222ec448894d0c76146436682b9056e21a44358a0d04ae14942c880328ca71adc158851903df1c3c0f7832b0d561b743294519929a32d44a341ef8e1e07bc37c43ef801a0fbc48242718416081c13881e487df243c49485031272239445588bb11221adc4a683410516274c2c6859110d221b44008ad5104629c44568a6b05720adc207840b0e621cdc3fb89590ede1b1c21c85d702fa05ec050428b8a06274c434886d100228343c588230a3229c4535828b07de0ae415b87b90ba21cb40be876901411c764e9817d17011c6e4d882288e2b0e5464d462f8cb218ba385c8410f11148e2a384fd1661007e282801e86af22cc29141518a0a1562038c357183d01460388050803f007c0a844df80e2137a291c3070a4512ee21584ba85330e2414c45e180262432094c5e10251149e2dd8526862f19ec18b46918b6e1a42070c2a301c11c266148c448e0f16c44ca42978a820a5a37ec5ab177d130e24984c281fb01ac07e44e389262f2a12ac25509c51bce1848c808dd7164435dc1750ba11ac633481d70bfd1a662c78b028c5f18bc615467d8d6a23a232ec2b105c6295a012c50316ea0092099c503026519561588b9b150904ce15888510f6219f2049c7f908710096281878912fa103c5028aab0bea195c0124027812604cc013461d881e18365a285148bb312bc32a450f85222a7a27fc56d0ac501d603a86cc89d7) (ReplayFast.packedGroup 6 0x3114157402580fa0094069832b128d034e012807d00d203342d5868701a61f1c37a811519b6134c26b81c10385034e4a0802500fa1a1c069894d0c62196425988ab112203342d58551125203c434981c1121e241407c8c4705720adc0dc40f191e624a428189410d0e034c4a6863101e2330448240f180fa03342d580f1178e243a078c89112821a1c069894d125203e415982b5062622ac078868701a625044a68313125222ec45588910245034e06685ab0d8501f60128941019a1c343888703128e243c4a68631028e034c03e8905188e066c43585e31082199449e40d3828e042c4a080cd0e06253438689470e22009403485ab0d820464069841d185a20cc54941479122250401280cd0e1a251c381894d125203e432c8631096622ac2a881ef10d221ac5648a831082218430c81a303e2241415c814683e3250401280cd0e1a251c388890f0e06253449480f90c6219640f7886b108218640d1886910c22b2425985510626212c2fa82570c86138c185821883df0334381894d12821c345538946837321a44358ac9150621040a3886081e318c432c886b10821864425886915061c7c358864301e1051e2fa871f1152138a091cb1d0c8231341a3874f0f3a1cb421486590c622a4c4198a83107a212430c899f120103e62818631162103ae0a3812303e1025626e8ad0804b025406685ab04ea07bc01284890f8d009604a827503de194c48280eb11e60ac406689290a062144472883301f2009448786dd030e097c4df8657151a2332012c0f9012a09d40f78653120a03ac47982b11252140c42887b1019a16ac004865d118a06144ee8025123503e604a827503de194c48280eb11e60ac407c89290a0625043c58869129a251c0dc8bb083df025413a80cd0b561c340f78427021507be4a080cd0e06253438689470c621c4448780950b5624a428181ef120a311c43486810dc507be04a82750742033438685ab102d070e4da853d0ec907061ce86f8833703342d585df011901f606685ab00f903e606685ab0df203562b7823a80fb0e7444d84d309ae01f449e4095819a16ac04a819b027e035407c8941125223cc482850311ca0ac442788630382251c27489d3121d0706158863117862c7462388cd0676243c14e8301072a0f8a0cdc3a30df104fe62a87c681ab253406685ab01aa1b0a07cc095019a16ac1cf86f8812b019c06685ab0e1a1c443818095128225344a3890f0c62042c07d80f9120a311c2af886b11e621041d1869b04fe0c3c43084650919042e06685ab0ace21642f1852e81a703342d589b501a614ba04ac10b11ca03342d5869b04fe0e8c033806b0129042e06687030e221c344a0892911e625344a3890f0a0618c407c8ad3120903e64a080cd0e1a251c32c8703129a18c42d58aa7095221ac420861711ca119427f854481d717044d040cd801a09840e08c41021603ac07c81c304ea066c4da816915fe19bc65781630ace149c23e8581027e0504355852f0192153c24280cd0f8a32a43fd84c711c9070e33c83588337070c075827504c2042c1d28aff0cde066a0e1c0eb04ea042c49c8c41129a03e44828261038223cc0cd81ef0cde1fbc48786ab18ea274c157886f0db61d1c65e88c483371074620894d04c207043f586570e92251a085c9391882253407c890504c203ac0e08941021614ec57f836d033626d4293846508fe00240e1894703de243c36089d30682237c06582d105a621bc3e288c511ca1d1c0be8b95077e0b9c14288cd037608120e1c825154d066e130810b128231044a68433086d042e4a0826101d6070413a848915fe195c340868703de243c6208939129a03e448289d310da208c43588410682051445d88ab04c2070434687a91332246c10a84650db6158c2b588c50236042c0be805b0bae123c25a896881f303ac0e080f9073a226c37c865703362534222894105f219d44a3872b154e18c4434886b1506210430c820d0c660f2a0cdc39d0df2226c12387090c0d03e60e1826101d603e40d28679090627445f3821b133a044408c832f0db21f1207cc1c3129a09840e089410f5e09e40f7819b00d2127c522891b06a6150c00a80f8893f10cc24f427983862534523886b1082098407581c1128e2b74632865712362664232856b022e046413a84d70a85070e49c826101d607040e182471282251c2dd89b50a5e1c8413a862f1236150413c47218742045c4ea88e48b77251c12389410b7618bc219891a86b327444b28845021e0d6236cc6ef12d903e607581c100ca260c08d823101f21e7c61e46c18a761b0457f42798a862e4c4c1856b0db2134c13c470989a61b642b146db81922eda244c16902ca21644da4283801e0a0a0cdc26101d607040cd848905050986130806e8d571bfc5ed86f884c3098407581c1048e1aac0d24247848e09d41d08bc910ad1aae33c848312c615ac08d81110e651116162839d17ce0bf43904359888a1602123c6790dea120c4b182470db60894313426180de0d646208551071a07bc4a689411252251c1308631154e1a2e12b886a88871bcc0d381e486b331040e0806f06b223cc44d839d0df21cac33a82f886b3310449c8929088620241ac85511282253428188ab112208a4523866910d221ac400874b108229c43f684e313310be607581c105f209d2221c94d0886))) (q (ReplayFast.packedGroup 6 0x23400480c9018a023c305801b00ee035c08e80cb0612011406080f1053a09f410180e10376016c01b841308f60c12078cb8f076210cc1a68337044a08b402d803708262cda060c395192e2e3a046c03500ee023c3058009019203143048309008a193c060808d006d03962e1852e818301dc06b80090196023c305801b008a006421880c108b6104c1ae805b037a038435081e481af0c240538189165903066518401093a132424540358012032406280770612011401a80c10862116c50980d681c7251c4b7894081af01dc18480d7165a062407c40d78612029c07180f0818300dc0dd81db171e10cc22d84cd192900d600480c9018a023c305860900ee0c2402280c101c6062401a8b8f01f2104c01b81bb03b5030e070805a81830024047860b0192182403b8309008a2cb405380f108260244046c1bb03b62e3c01acc97183500261848009018e00d405380e30d6e023406084f109ee2e3c1c780f0818301dc04780090d6e02343058609183608dc1c985b506ad023601a80e3014e0024061808f0c16006c3048077015a0c240228c1b01ca0e4c26e8c6d17220d5c0788413085e116a01ac08f0c16006c03b80ad061200d45964009811e182c00d8077015a0c240228009184600d60b7818f127224c44948585100e2fba00dc02500350026047860b156e182403b8309008a01a403380c102d2060c0b58b2d0132029c0788059011a1074223844b082e0ffc00c80d7095e00241ea82371835002600c8009006a27542bd4009801215ec08583610a2e0f943fe8705136e22942278867129d035e0b480f100b2019c55b8ba309621adc3278961045e18ac32b80e712ce1ff2046c16901e2182c056808d0122104c22d84dd09ee129c24e8146811b05a4078816b0c161824056801901ae023422d84dd1956129c0a3cba301cb039449c40e78216145a072c93112522fbc4328a6e811b1adc00c816b02d22adc056836500562e8c046833b01cd023635b8c1b037600640a283e103fa1bfc19981ad0cae25344828929103203941a1808c82171414281892081af13dc22d802b0bd1023e03b8045011e01a406480d70032324206bc0770612023c0c18b2d018e011406ac2c104e1023e03b8309008a035c596810b0d6a023c5c78433114210bc26b80d5002a030c35b81e504120aa41ef83d102471bec60d408f80ee042c1848045053a1bcc10481bb03be023c06284310a5a1e1a06bc0770612011405180a701c604fc048812308be10bc2188b8f01ae0a743c1413f803206ec50f801101aa10cc64741238122104c1ae805b0546048a078c35d058e016a074c4ef08b9039e4a680e58da221a4506893112522fbc49c407781d20c242a4854701ca15040738077027e1c1407882c3035e0094056894d128e24c4494893913b6309c5f7413f81e20b0c0de84c7004a0fac1f2829d071a0e5c1c98b8f156e1adc2bd814300b613bc09f894d189e01f4366868b128d04fe444867908ee128c26d40f18e1e206a03bc0e90612039c2a0854906760d841a68077035e03c409f82a90e1e28bc12d89bf072e279a09fc94714c62532078c1fb0c12318409f407786ba0d341b080e90a92150403b84530c121134078813f929a24144798929027e251c31d894c827f0ac465940f186120e4c0618c6d06ae00dc443869708e501de184835d01d2150402286f3040e0a741e383d900ee031c06181dd14da1d742178a1c80ef079400a80770df103a62a480e901ce0c2402282a90c12096c37981a702460d740dd8549027e00dc35b84131836011430484f901e2117209fc5490612011406186b71836182427c80f10376117425686b718360aa43538bcf0411048e08a820907c20b4c0f2411580d6019c14e820913ce0f82085c309008a2cb4230845f0312129407cc35d138a016a078c309008a03c406284330862032401b8a21171d03c6184804501e2082437981a7011e13b406181df171e10bc06a408f83ca01ac033808e81e31ad415480e98d6e306a06ac03701ae034e0dd81dd040d03362018365095a113c35689f4811f105c00b80d680fb23cc4948229127100f62858bd0804b003406685ab004a00f433c86fd04721bd4386855c807b00f406685ab004a03e449481ff0dea1be4487867b0cde09d41d083a501aa2414479808f129900f60668703021624144a687110e1a00942d5803d07e6034c078865704ea0514494890f0682251c45d88910c761b1c1e286cf12fa261c43489db0bfa2b540cf8682807b0334381894d02162414388890f004a23cc158803d04ea03a403e83c1015a03243d88a5501e70b8c46240e9819a1c34381810b129a1c442d5803d04ea2414479890f1252239404786ff07822eb4583815f0f6219740a688c50ace24a4381894d0e22243c2f189d301e621a404c880114d5023e0a28341128e195c287808d928e22ec45588910c76023a01ec0cd0e06042c48288f305621c44487894d0e1a251c01285ab00ce19ec37f83c10f621f243f08811119a002401e807d015a295416f82e30f4e231402280e9011900f64798905121e24a432e88e5118a05343d3803d008a07844d6891a8217009418b81a481f303342d587c7027e0a0c0b4816513c626d42b5853902fd035606a80cc81e303342d580d300fa034414140d38cf61a6a03ec0cd0b56278c4da85390bc6) (q (ReplayFast.packedGroup 6 0x2ba2105c21b0cde19245c28c1704160e9a001c5050aaa154c001810500ba11ba0aec2a90e1e0e4c4fb824f137e057445f424f87260bd41f141f186f615e208ec00d120904362ca8c3e80df26e40378bc081db0bec2a080ec801f0b9c00740af80e602ba030c10d00c1044e0898060819f033c03040a38146018208cc11900c101fe03f8060802f005c08e4015802a04720a6c4330a8214d209dc711194207c2098c13b02620532066cca1074a0332123c84d18da0182087c10f00c108ee29885370a720aba09ec4af07ca0f8c09e824f00b50046065801084732dcc3684237871a0f92117c3a1011d08a62d886f483d7170c0f542218cf219ec047421d88d2204a10dc79b04360f3c0624097812e018210dc99303722fc2105c6f702da1bd2104c39707cd081e0c7872307d507fe1e781f083fb0f84110889905a907ee33a889a83f30a8452941f1945a1a440f841f5831e151c2f841f18b6a023a0f7cc9f19422b9404741e58a2215520edc16d0069070e15586a6814b029403041b98b6a16dc04741ad8ce219cc04741a78cbe196c34441a5856229f20cdc62509a618a20c4c6eb0b9e041425a87d282d70e841cf808e82c331144c18060829b08b419b4147912e1b3209fc723065104e61cb8395011d02ae055894c80cb0e2c047406382da292a030c06100ca018c0474123869e0e2c1f3411f8bda17ac27e854c822b03741b4895880f7091403d410b85e22aea054c547008a02a2078c505162100ee218803a81df1f0443140ed808a2c3406586bf02c204e2074c5c50b86023a06bc6e504da1ba206ac30913ad033604785b51939032637b894e818b0e9404740c1936e1f045e640a989fa1824230408f801a09d2046c2a90c122bea042c4fd08b500ee2a08045060e0324062813f007501f604f8516803f007c37240798bce17bc09e807880ef11a4333861680df27344dc85050da21b3428a8241025a126c39d876f0142021442840038006020c0a88b77097e11ba025c58f13d626c4202403996c60094085403783be3182009c63d0c7d004658682d905ae16cc2d789e6801f0eec1de828906cd002635b80370a92150406b854700120c240078099161605bc0c18013009600e4154825b00ee025c037811f13de1dc4008406f823201ba01cc0370a920234184800f013200dc2a4854700121504585816f0071004e0048309001e0264585816f006e15242a085470026012e304801b007324e44a38931129a24a431d858518b9004e0048309001e0264585818301ae03e402280370a92012c0dd803904120a743e28413011e004a01cc0090612003c04c8b0b0306035c07c80450072104c03e89e7011f10bc074407d806e15242a380090612003c04c8b0b0306012c0fc8077011e035c07c854113860f8c008872504b209fc27c86a70c9601f2047c0370a82151c00489f7002201ac13f827d006a1bfa03bc00f0132012c0fc800906122c2c0c180d701f200dc2a485410a8e0f241ed89c3002201ac13f80351636048a025c00906122c2c16183d70de5003e00480450612003c0b780ef014600dc2a48077083a023c60d80d706120aa4304825b00961bcc00c81f4811f003c0b780370a821524004802513ee02a41548609011d02a64a689470c76255c0734077806e15242a0854700ee009449c8931125216143a2408f8152004203bc5410a8e152403b400f806e15042a385490012003c20e844d0892023c154807713ee1c3c574801080ef24a45f48744801f00dc06680ed0146035c06a800f00d615042a3854900120c2402280770182082400886f3034e27dc15f804b0e4a2962066c0d701aa003c03580370a82151c2a480090612011407c8b0b00ee030402c84ef04120044379845d1386223c0d383d30199035e0048309014e062458540d580120114184818301de019c01b85410a8e152403b80c10de6004415f83910f710306154808e80230c2402284430411003e01b85410a8e152418480450022028c00780f9053a030403bc01b00ed03061048b4f011e13e435384ad08b9023e03b808d804a306a008c0450612004401b8549011a023c012801b00961784054c009008a0c24077829d022a0afc379408f806e15042a3854900ed012e18480450416012c02d408d808a0c2400880370a82151c2a480ed01f201dc2a38541006a152402280250036012c10e87170826158c253845c80970c2402282a909f2096c22e8413007100de0048309008a03d451580d710720264051816f030600dc04680110096023c060800d003602a2060c0d50153308422f80a9094a082c02d408f8012011418480f5014600dc41c8183011a004402586b702de026406b8a2b00760ffc04780c101ab182c03b40c1801220e4022830901ea028c0468183002200ec00988a301a9023e006801b0ac632b4610404b8a6a10c4025408d806e002450d8037008a035c046800d0036023c151805b09de11d44ef8462811f0024022830901ea003400d80a301ae082437981a7007206f42178a1d00b502360068009107205bc022830901ea02645158077927224c449480e70b0a1ffa01bc6b7008a00dc45084d5099a1824305845b0806116201bc0091072060c022830901ea028c51580350022110402280091072060c5158036802306ec0ed8010806f14cc01ac5c7004a1722004c6b7006a) (ReplayFast.packedGroup 6 0x113e2c9877686d70434227418987e2124c0c441ab8a162d820a0c14106d504d60d58135161113de593805a89732e2c25c43c18cfa253a1dbc46b08ce0f02120c3df186d08f608580c50196170c0a641f7937220a428a851d0a1202843b783ef047a09042fd401d93460e5c00e83b703ed0f360c2846c878f0034498433986a60972184c70f0612156c07443098e1e30541e3407989fa14e403c402d880200b41e6422785620d04576889f0646071c11342f985f204d609a8338821315d418440fd84c211ea030c62304560894084808f08ee03f4030406587120192278c2a906020f8a277c64507bd081e1548206869706e4395412d825a0d2a274c13506610f761eb83dd058513862058399109d1186300826b03b10146410886910ee2bd42e786cd0da2014424c8460877727343e78c4882bf29d448d414b8776052c1e140c389ea13ec391809d06ba206c0af818d13ce030a0fec18f05e20d341c383e50e4607f226fc1f302c11356233855289a70bb427d84f504a209fa12fc2a90ac108be12f8b8b0801061621787ec818f061406380f683d72bac0f580e9045d0c8628289ff18ca18ec519886910d627345888c35033e2a0c4258257056a102c20880070882069c19087f3083219642c5846f028d133643b887510f6200441189cf099904960418125020913362e8817d00dd131e4d88414898b0d1422444c188d6119c10983c0803f202450689b910ee29c428b840b003d12fe2088a708973097c06b8418896b27942008638864320cc42385fd160a069c2208320826b04d41384435886a2bf2256c4ad0859034e30480d282472ed427a84fb0246023a0edc6f703b6188a01ac06b00ce00d20ecc4170f2e0762258c2e512f1090e12183190bb1087610a8213043912b63ed84168953033c44144a7835218aa252c06b0cea070a1dec39d0f5a27b2062c3a3018903ae07583bc894715140c8449f85121b32146c661051912361e8884e881f24e44948be90b0a009449842d580a60b521e0c42707b508fe20789a30bea08fc22a43ab88020f6a1ccc3c107550d861cc836085c70f041cc82e280df0e6403740b187820e64058421d87320f0410e40138732004a08ac3990782045200fc3c10732007a245c3c107322eba007c3c10732003a075c3c1073203aa22ac39908a900be1cc802e89130f043a5447f87820e64286421f8782087a05fc399078202fa1a5c3990695088e1cc83c1044505661e0839902b111ee1cc83c10b490a6e1e08399053511ce1cc83c10bb90f361cc83c1079911a61e083990ba902be1cc80ae83d30e641e081e888c30e64369445987321b22229c3c1073223ba228c3c10981113e1e084de80670e64019444d87822db2225c3c1168103761e0839901b911261cc83c11191111e1e0839916d501461e08050888b0f0439c40078782001a221c3c10e6d11061e08730886f0f041cc8a36885f0f0439a442787821cb220cc3c10732256220bc3c107321d7a200c39907821d6a1ffc3c107321cf21f9c3c107321d521f7c3990e75014e1cc805287cf0e643a943df87321d421edc3990e9d00c61cc803087b30f041cc8a3a87ab0e644ae42bb87320f0425d85990dd22c0c06b825f0e7a1fcc15d8745080a0bdc404840b003d0aee1cc83c10b3210a435e846f028e154c32387ab10da0a6a13cc3c1057503363378ca1019a09e21e9c905121e233432a88f287a3114448243cf929e241428c88f28793063c2a083c918210f1e38781eb078d06fe63381be8797016c053834e84df150429742378e1e0094181834d13920e3411b8a7907c6060c1538017002a028c1a7407b84de01ea11bc34d046d0f2627e8a9906ae0da62d78368850b063c14243c789d2023a1e2c6f70dea305c07443c1801a22aa1d5c2b30e810e861f887d10c6a11ba1cfc10f012d044e3e78b76821308b41128113021211ec02d42d58fe611ba104c60909fa2ba40dc808d02ce0aa433a808f030e082412a85ec85571c341558aeb0cea0b52030c06100b50e6600688ba83972d1c0e58601098a10b21cbc4b90ba10e560c385e5035a2ed21c5c303040d0da62d9808e86b31c4438a835886cf16c438887f106cd0d6638883590d2219e404743678e22327c348808e86c322ac448895a86b31bdc37a839503710a8e3868691035a1c54151435785421c8c0c7820707d20954499434f837e0b0a197c4e10b0e173a00dc5410036118a195c58b0d750ca615b884e862f073c33683790aed0c3e0bb8349057d0c2e2cc86628247061c09143098c4a18a42698486860b16643c942f986620e6c1cc808e816302d4058895a85ef1014559880885eb07c44d88c4a85c7165c2cd875e85ab06e411742d38c76311a168c6f5075606e2163c187011d08be11786f881a7011406984fd0a8e148c23183fb0146106407a42c18b662bc2135c60104d617f215fcc330da10a2636582890f5d0abe0dc8bc682cf1c8c15484fd02cd0aae3868aeb054706e437a429d8b7a16e404742898d6a0fba142c54718210a0e00687ae84ff1c8c1ae83e507c60634153805a84f306e437d427580e20bb41c389ef12c209c61388163002909c65f58163002d08260c3820884db2a6444981b884c327ec3358bd884b714f412d425f8b3e315a06ac18f0e46035212dc2f70021076e26881da849f141451e421b8c12)))) (q (q (ReplayFast.packedGroup 6 0x2a5a043c6450e7e051c40f84910b9d01b6453850b0112021c458406381b60034012806703022534031800b078e1a1c036890513a621a4400815f001a2534006843b127224144e9886d104621a4400886311220ecc282848d01da231419588ad0a2a2f040be8a7b0816027c04d83970bae161c3fa82410802109c10782b70366074c3b1406d801a018c05e800b07660604033866f004a31c44c2806d01de160c37f889b02d6070c48d843309e60d4c08485370af6136c0cb809117d611dc02d85450285070e006866f01de160c44d88f3004a06044a6889100c6079c00583c703860d241a38505148a19140ed41c38da221a44008a7481df0034337818100ce002c05e894d004a07ac077889b11e61bfc0b5806303ce0f1c34381c30da21b3436b83490c8a003444883e7096624e428281db0482173c244882083b7187457382b308a9070e006802512720f1c434886d1002208c53a8a7b12362314084c43304dd03be01283c701d2076c1158bd70676189c07d86d108ca03bc2ab40638cde018c0848651001a019c49c800d021219bc0c0800b0dfe160c0e180db0216253448289d310da208c0f641c3801a25340068905119a0c34302410980c602f460b4063801a19bc07486ff00c60424047816903860ff430941c38cde018c05e800b076600940f1831d00b212740e141e38cde02f43114109801a02f400583b30cde10cc26784cb0c26189c35382450949018e33780e90dfe0424031816b017a002c1d9866f0c460bfc0fd40638cde03a437f800b0766018c33786ff0302019c00581e30a6d07ee26484a483c70db40f14109801a19bc07486ff06da1bd405e818100ce002c1d9869f0c26042463881fb07fa078e065800d119a231417381e283f703a437f806380c60e9a084c00d0c2603a437f836d076600941fe852f00c615040cb808f0af6136c24080cf17d602441d3800d10a6120423b8939129a23140be82bf067604220c4c00d129a241407280ef13a502f60c4818100ce002c0fd80bd041600344a68905118a103c38e40bd801a00941e380670302002c316818903f608d416280d9112224e44a689051252103c36683410a161cfc54b886910c61e2c194880902ea0ae458f88a7017a10a42218772846b00344a6892907a208a62858b1083f700340c4862d030200941e381fb129a1b3443182290a0a1232114c00d03121934325866f11ca032c0f78025021631dc3788b690c560c7429b41fb801a06044a6800d004a0f1c033800b0c5a062410581fb0dde048434386cd10d221b4437880110461d1c4488905118a0d040be83bf0ba2175c2828a45065622b42c3839704821fd414384008417003449c41fb801a0db40c0862d129a19bc37f85830e7e207c0f6c00d001629ec46241e3801a24e44a68905117a23120c4c189004a14141e34189801a06044a68025078e18b436688630f8221a4400864b0cde06240f5869d11ca15140ed86ff02d6078c30f84db0866057a0f1c33701f620ac2ac41db81d21bc458b4189801a06044a6862d00ce002c0128b11078e1b3443187c1081e155404580e510da208c4348ac906261bbc0908615001a24a449c840f031217d2005c00d030219bc01283c7121e253400583091252142c0ed862d18d200341e88b1083b7076c0068c69121d076e006890f004a0f1c18489290a1619bc005806707a21e943d581ed01c90606324870100ce19bc4c683c503b5058e12085ce80cf19bc38686f7001a0db4151866f0e1a08a40338025078e058c0b5820b030213f447983d11252243c482850b10a20f4c3d8865d118a075630480450a8e30820c0c2290c2a003401283c703c603642e581fb046222441e889291236243c482894d0a160d040d282b110a2213c3c581d703aa02ec05c87c9104e1efc2068323064a03fc124878507b6060411a83b884931e742138b4b080d08c600688f283f70034479800d004a0f1c44883d11252246c4878905129a142c212834105c22144427878b1066209c3df8601081a0c940ea80ff047d078e0f180f3801a23cc079890e83c700340fd81e311e507ee006850b1251078e00683d11252309446241c1801a23cc494885f1209058e337870d0b6a1bd209ac00d1252332448d410982860422072c00d004a0f1c494850b081e154a066c10b11c9019e38680cc806b003435c800d004a0e740f18067046204d463c803504ea0bc415e829d13da0ef40b180e9011e070426b80e50e5614e4196894703c230d2033c1e3073a009403582f904ee31e4033827105e20af41de4067804a078c1ce806b05f209ec44d8067006a16c41244035801a078c01282ab04e209d40fd86771136160c01a80cb129a1ebc49c890f118a1cfc40f8a7a83f70e740128231026a31e417882bd13da0ef40b180e903f6023a138c00d0d710926006802501b609d439541e3801a0e7416b82dd03c62c2415e88e483c70034124839d05ae0b7413881e2849300341ce82d705ba09dc19882bd0d71019e033806b073a00945fb867f04f60be2118c249046213a2138c2ef11c908c6124823100aa09c21a5c80b10d10cb6006894c80c30184312429d801a1bdc1a586fe8497092c399409782da05a42b5832d012d071614e81c48207003444889051282040c07f83b685630ac45d044ff804a0f1a10ec619043a185a27ccb7305a5) (q (ReplayFast.packedGroup 6 0x106420083df0026293a021c7f5008509ce0ff808e8087004c021847f0d1d07766258024824f049c0138b248377173c2c28589125905a60dd81dd18da0b64101816904e60eb2124c24901050be6357831f0aa90bde30a82650e86185c260861884e3141430a82650e861e243c58841102a0f6430c4263846209c408e42358606036a116c1e302d504c627a876b133a08b4098835109a22e642f6401980321dac4ce80570469098613280810782003458185ff14ce098430b86190b2a098c1fa84ac85c307b4158835d054e19341ca83ea840b080c102860900810b760e9862284530e0c33681d718a5045e61c89550819018608b81ad00c102ee114804a817302ec05c811a80bf0cb4031807f04160504273805e85b70d641054185830a138a16bc1e303f605aa16ac42f0ff10b4620e84230a5e14e403140c58df20b4433a80c480b30ca410f405580b2015412242bd9166036a15dc2ed01b50ac60f681f300b50ab60ed816a8547045c0ff820e850f13d40fd85ec84b3096410c427d86ba13ec108414d8a82032c13e814d10aa1a0406286fe8507012c0a088c684fb2c3429886db067109ee357804b028200e429242758b1201420f2c6af0b1207943724017870e0cc43c0829907c62c2436f4015802e00540514201840207840474271823e1d820bac17b02ea0eaa137c10104d703fc1d5426591720a0a12ec42908160bda129c09b0045092e28283ba8473141411c424984620b8404841d982de023a085cc7704fa042a000c60104d60764000802e803f166400f41438d5e050a030cc7100c109162a8857e802b154400a40178aa2005a11ac551090d089e2b483c6841f159c1e3420996ba0f1a087c10f078d044608883c6822f045c1e342018b7a0f1a0ffc5ad078d07ee2d483c683ef169c1e341f38ae20f1a0f6c56d078d078e24183c683c316e41e341db88ea0f1a0e9c485078d072e23e83c6803f142c00f41c5800a072a05fcc39017d070e1a184c48367141426a41a189360e82058c7430161034e17880d282bb06040ae40238046122a010c02108a906661c78252832f1c3c104418985da10fa09ec2550279060638781fe81f30c0407c40118a7a00420b7c53904c905ae2b183c682c715941e341618ad60f1a0afc1dd05b505561cd82d6829307341b481df01960bec16c400d801a2df20a0c00d081d0486006848c823f00341e8411b801a0d8208cc00d079d02ae00680aa8213003408f40e3801a038a064c00d0191041e00681e081cf00343fd40cd801a181205ec00d15a9029600682ac812f003460d4091801a2332041c00d121d0206006894080ff00344a34067801a1caa031c00d1235012e0068928804b0034462401d801a183a00dc00d0c25002e006800b1272253400183c107661c9c00d85830b120f1c00e8657035a02ac08b856b0ace11f4310811b0342239200ec00d00060ecc3938939129a002c00d83c10b120f1c2ca85930b06224400e886910c621bc40087b30f761d1c012890501560dc41a080db00c603ec2b58567009611f408d819900b60484033866d0831019e3bd844d020e020c28b4063801a241419283270d5e0ae415b82670a2a102c1b0404b801a0f044828371129a0ecc4e8856b100a159c23e811b00b602941cf808104ba033c04788f301e60ea4113402580c6019c0b0804b004a046c0a0833280cf31c43b5822d05fe044419b8255111500960b0804b02360504012406389be07cc08d804b0ad611f42ed85450049012e088824b023100964e88191100a025c047401d801a24e400183c10b120f1c2c1800b129a22444e986d111ca04741a384df03e6046c61c847304b2071404782fd022e16fc04b401b801a000c1e08663023a006c50886e911e60db46398063004a123c00e833b0d8a0f1c2828086803b003400e4025801a284447986e906da024444883db068e007654b817d019a231200dc00d00060f04331811d01222244343887710ea21ec2668ac90f32273441183c70d9a1b4453d85d10b9e23943168347118a05bc1da84dd093207cc1ef81f70e9a1fdc2f9840303c200740a486850a82006c46686ad01460804596400b801a24e44a68003078222443438929081e140c0488663023a002c1e3804b068e009424783db097602bc031cc5901ae1002025c5030da22a5c434886302fa05d44008a0d136e276428b852516fe284401cc0d7005d0096006889111ca0d1c2ed836d0dd2012c43b887b1002208c538880f0b9e10f425b82408017003400183c1099a140c44882ba8007003430a86870dc200941e3866f00ce060400580bd00c600e4001889112722534494840f01ce25d40488087080601fc53840e7801a1b8401c8025078e1a1c4488939129a24a42078087012225d448d860900fe28a420580e71042207c50689cd0f9e26ac36b82d501c9039e00688910b9e29ec26e88c500de0114404845d083a300a03fc7fd13722004504881f10d226ac2e786d70481000e00686e1007200941e38615112224e44a68929081e04244668087012225d435983db07ce0a2c3bc87e90eda0474638807f00061ff44dc89a51412207c4d9816280070034207893901ce28a4050840b14f60c6400141438aa615640a9815482130034311848108ca00644a680e503121eac030816b10da2a82077c3d506e60b32048c34902f6) (ReplayFast.packedGroup 6 0x2406f802480a30c9c61c805081bf0c9c3a182290d7a035c43b887510f62a0c3c589cd10460144086844b01be100206bc3270e861af4114837d070231cc374840107fe1f74028886915061e2c22c83f70c010146193874315720bcc1ed404f864e1d0c08e820b07660f04162804f0122186c088804b0282140c05780510f1612ec1c080d71002283415c82b7088e01f413d4111864e013c105851f0222020424f886910d6218c5418841136e1a341304111857604440c482510ce60b240e48277052212a2027c327023a013c0318a4504ca04dc025814112e904de0cc8189022319c409b404f8e860c9c10583b307820024012804f0096050428180af00a21e2c37489f3062a2a5a027c32708760aec10583c10a3e013c0cc8201031212cc27982ed01020994006849f0b9a0c44434859506da0dfc541824714720ffc1f681c70fba04420c8c17717720f0a0c1c183044e0642035c72304560894103806a826306c4228884e803304c400c428189c6185a136c325083101ae13682a904760634377806a84570e2411582c281d300d41ce828104420a72051cc190145036e07480da85c30b8406d416982d2036a177c3dd01b50b3e27880da8187030c06d42c98a96036a163c4d301b507f60fe80da85872f1406d42ad98fa036a153c3cb01b508de11b80da81a7034c06d42a19392036a051c0a301b505760ae80da81f303e406d403b8076036a140c57301b5062e0c580da81c3038406d427f8836036a13ec2cf01b501c603880da84e727dc06d426d9036036a053c0a701b509164b080da845b0b0c06d422786aa036a112c34d01b506f60de80da840f0c0406d420585de036a0fcc2f101b5072e18380da83070ac40c180da832301840c88225066d060e030822704da072c251407b83ee05aa00ac0db06060d3427f89c9071a2f140d4807b05860f8405381830029078e06d82a9069a27241c6870f0d2906be06d834d063d04ae28282870daa0cec1a1812b05720adc0f1802316862052095c0db14d2213c0d787fd02560b0a0f1c34305720adc18d83b702a100064c3800083b706b437786a8833706142d085a302c620cc2fe85ff038e08140d78a690bee0ae415b882710760c720b1c8291302058a0c2caaf085610a40b18809106621d429285ff066a1bb20b1c829107a21442fa861705720adc0c2410981b60d7413f824504a2029c0cd81a9058501a606d81e103e61c8c15082a7037e0ac402d8109030e0f5c04781db02c601a4013834e83c3036c2698723031e07e40df85ed03da0ac41ae82a7071506fe0fd8272813b036c1ae809d059e1c6414082c682db036c12d80470a72090420d808502da0154255835d048a06fc164416d81b614e4120841b04b6011c04287230a02289c1b48251039209fc20984a881ab036c29e818f01aa081c0f0816d07620d7427d83571501078606d827d040d026606d819903120da412d81f303c207b404c8b5883c307cc15680db01f2009c107416181b61c8c17082d6826f07840f18161045a04dc389418981b61dd40c442ed8ce20cb20ffc9cd1571061e391818703fe042210dc70d09fa18242a380a9008a086c23183fb03720d8a11ec23d01b501e603c853905810a1e1a286d481ef036c0c783030a7a03da034c06903f631440b141f381b61c8c1768057031a07cc13f828704a104b6368812d17810b560d88bf905aa2f8217ec0db03ee1c8c0c783030a7a0b842f542fb81b60ce4176832e82b7073417d815b03e61bba17dc53905820bf417d81ad086610c466f80ce8513036c269872305da05343168289035a1aa219cc0db0a720b0420d82fc865f0b840bf432d83c6136a10cc6590c6218643588b0504310a76328829c85ff0944565422584da089415842a3871a2e5a136c2a305ae023a0c9c4ed0359013e218843304a2013a09cc18f0e1e13f42a382850a7e09b412a85b5037204e40c9415581a205520cac7230a7e063c0ca83688483061c39184fd0b6614e42f741d589fa07520bfc1f705ae05ac0bf81d30a6e034423c80ce82470bfc27b406b80d619c4091417382a6154a02ec05d02e609042e940559172015202fc8b900bd091645c8244801722e40054035917200d214ec8b9053902ae45c80aa812f22e404b432791720cb2033c8b900cd0c9632384ee863f0184199819100ca08040f1816084e31c8c0d686a30d4a13d4138429183a618aa141c7230c220da2138c2a1011d0446216860280c30444377806082b707dc29c84fd0a0217a4107872302b504a629c84fd0a0217c4094836884770194047818707c906ae040800d04e1002600480da82f716640d5414d830e0e441f44099813203e2060c5050181052e5c9823a82171c2c30c40e989fe082c2828a3f00c601fc0418743010219642c6814b02f60cfc1418025021603a40a6414b8a0a052c40f881d107a114c2c5821c82970cac197814a8507141407f807d013e20043ac414b843a11fc37340438816008c2138291067a052c02141a389c2105a092c50513720492044c20b0e86012c0a082830eae1a6425d808910ee21d44008a0d107a22b420286190c2e10a40d183cc863b10a4019842f042a19a43f68494824b1f3c28b812516ed0c66205842f08d20b8c5bb41cd83ee0732186c59d097a154a17ec1f70a5d0bee0fb853083bb012c28181dc8027))) (q (q (ReplayFast.packedGroup 6 0x1741188061004a00e40288ae7106e191415a804f10050186112828304561c8c11a821109ea08ea02ec2bb00e20554377827080b70c9c3a185050122089418984fd0482065429c804700b60204132800d00ba08c456189c710660acc414883d171a217430c84030816116c1cc84330f420964047405d857605b202dc539048213f4112872304560a0c094808f0bde0154219818d00b612ac0424049844a1c8c1e0806b04be0b3c132800d004a0db41c380650462141401c816f0096166426386ec807f0c9c3a1802d002e0f0408e8505007e0244024804b0b3225d40318061010e017408f812104c602f4413866b0cda20545c6852104de2dda043c3c100961664282802504ba0234557842b0132021c3c4817b130e2d1c058409986fe317c0e7408d864e1d0c02583c10b320974282866b0cda021c05e884f02f6183440a8827016a10445bb8b8d04d5021e2cc82b9056e02c408d8bfb020201a6089880880bb13f439181f500ba14fa030c743064e14141e0808104ca06ac006845305720adc4138863171a2174143802280bb064c15d872300ba1bbc09e8255014e094411684d1094d017615d81090942188a024c03f0122005c282811d005a0f0402e8231023e0df40e88851034a1ec416f82e502ae009405683c9009203da02ec3270e86024428285cb0d0e0aec0b6825b00c6041c012805115ce20dc51f82b910061914027c7e505a900fe3a18327002e141408e802d0e460f0410382a9007e012c2cc8975009e018c144814d011a195c0d6825d010206ac22982b9056e1ff4431842f115a1b54143834307cd00fe2828723078200fc08f804f0b06014404681670a0212bc04e40518c3a018a027c3270e86141408f878b102a04741318b770cae19ac33680ff0202023420c8063064a25fa01fc3270552081c3918289029a06640ec8039947e018a016c3270e86005c1d983c1041600b4189822501821ff443186cd1872191c096402d864e1d0c00b820b07821624018861507661a1c08e8505023214640278063005a024401f80d900a2012c057801f09762dbc0368381007100fe3a183270a0a04741058589004a00fc13a87930f160c6c0f24051852e0bfa016c743064e0f041d9820b009e018c28285890d0e002413a8087004a20043c5802d04862f0441b82b9056e102c129842f0332191c3f68189028e12cc237404f864e1d0c53a880104e900fe3a18327023a1624335866d009e191c322803f00a21ba443a887b139a208c1b586d080a31d0c1938449038605e454b404f864e1d0c336866b0b121b3439f886910c621d456487c107021ba42fb82f90262105a01fc3270e86191c322803f10ea21ec4e6882315720174136403f864e1d0c322864707021ba425a80bf089221b40bc88ae80630c9c1e08081001a1732016c3270e860f0410585890096142c13a84bb141a1e2c58f806d14920adc214842708821fd406e843913d627a40dd4017864e1d0c1e0804f005a060c0408265001a005c118803101222b0c4198987105220f45f188791876217430b86190362102c106800705861fcc1b684c30dd900c60c1800d04ca02041128723040e0aa413e825f059e0a640c68065037e00c40258ccd00c618240b38a31024e05ac0f680f880630c9c0b781070082217441389a51076296c30b81c708ca0384158807a802f060c11287230576005a016c04f0e460f0408e80310462047c1be802d0122074401f804b0a0621444e381a51066003416f82e50c020b840128425050a018a01fc1d106fa00fc0408265001a2b0c4c4883305be0b9441480250e5e0f24031403f86fa1c8c17e802509621ed44c38a8d0cae01440318107007d014639184fd025215f4158402d87820474018823106fa047c0f3802d010209940068051009602f4281883f10ee048408589af0c2e209c1098217042a168408a878f0fa206dc27185fa80a30c9c3a183c1005a00341328081040e00c408f8231009e03540fb805100c6041c020883101861ca442e8423083e142441389a51076296c5828617038e10bc07087ed056211b409f835a80a307dc391808d0a0207b404e402d840e00c408f8231009e1c8c2e583c10d0e0b84028804b017a140c43b812110a21f7c4048833005a00940c380b7035a2d7c046842500c500b628181e701b200240318425084209a44f0802c80a31c8c10382e101aa07dc03d8161041e074c0a540318e860c9c08e804f07821a1c15d81e100a20204132800d00c20244034804b0a0606142d185a102c620cc43a81cf14b61c7c08a80310fa20ae405e8729107e130c4cc4069864e1d0c01285cb067207dc031810710621cbc168841f104e20bc4d2883b0fce2d1c4cc8b4d043e0a52030c7430576078408e82a900c2012c281819a80c30ce40318107159a0262028c2bb03c20b1c0f9872305c21bbc17d818703b60aa4034404f8e860c9c1e0820b009e014443a80af139a012c0d7849e80a308940288061035e0914501804a80a30c9c0408265001a127c5fe886b06da21043c68330809f0c9c3a1820b078204740278231023e028421d80df0122074406b887710ea02bc541878b139a2a34300850700a219ac3eb40a1864e1d0c1be8063020e291422781170c3a088c11486470a120d141ef83e708321db41c2887710f62004411851d021a028206fc20b0876) (ReplayFast.packedGroup 6 0x21dc43a862d0c8a0fbc50680bd0f9e0a7c3be8b7701f6022c1998105028a077406983ae80230c9c00b800f00960f0400685990062185428580010626020c32b866b0cda004401282f504ba0fcc1ff877d0fe6049435e887508de2fcc0a3864700450046007804b078200342cc897500c6005c0418031001600040ea818b0dde048a006c00f0096000400b808307820044006801901220c5c01885a30b42007c20c40198782005c0078083000200440408265001a012c2818019004a0bd425d801f0036106200fc3270a0612ec13280810fa2127c434886b100221041408a7080370c9c1bc801a8033005c041800100220994007804b078200346668063010200640ea854703f6007a00cc04b0a060222008c1830015003e193874300020c4c00b80830782147c00780250032004404886b3062e0b9c28286bd004e00ac1bb81d1005a0f7c1ed8419045e02cc275402b8e860c9c28280270d7a0b9c18b86b3005600b41ef83db07ce10643bc87e9045e167c43b88750f1627343e78b770286022c3b38005148e11ba015c743064e1acc1bd829b0832105c434886f07be1f6c4008a830f160d240bb809f025e2d6404581c50ecd009e5c5866b10ee21d454187cf061a17f2011c743064e0dec282829b083221a4431832510021f0404f851b0342154a008c0190022003c000801703ce009404183c1004e00ac11880f3014a008c2cf859d04520c9c3a1802d0a0a105c20c832500761b32016c30f064d008e19385051422102443b88750c8e20043c589cd17c60acc6268023106d00ae29c820505821da40ec4027864e141403181070072014441b8ae70c8e1914400819f10d231340104019864e00442e5851f0002005c04183c103060064040826506f60de439f883310ea03f45814011864e005c041800f004a082c0be83c10d0e002c0408265001a127c018868d06221cfc435859506f2207c43a88410bae185c24884b4801f0c9c00b80830782003c01380910d660c5c0158011046220d432b800d0cd60c9c3a185050d7a00b42cf841708320f7c626803b891221a2016c3271422092c43a402b801e000400b83c1039a029400c4027864e1d0c00780d90002005c04183c103ce052411880a50032009c2cf859d005a00ac037808110ea2ff2016c32700c6041c114841708321e445218743064e191c1928c4d069221a411c8ac9056606dc4d1402b839614f427e8609015201140c58463007610c43778365014603d2013c3270a0a052411881e71422102443b88750c8e1914564878b139a2f8c1598c4d0042008c2fc4019864e060c00c401b942e2ff2007c327002e020c1e0800f0122002c040800d00620d7c41a8583020e2d94118400f864e005c04183c1001e0294005801984ca0034188400f864e020c076800b00c609945224001864e005c04183c1023a003c025830b001e000404880170031003e1938743004e00941e080170106000404886b3023a0dc41a086bd00361b44055866310de19ac2cf8747001d006e19380170106047400d80010122009c28f802505ce0f0418b85cb06e20d04055802d0cc500a61938b9d188d009e19380010122006c2e5811d002e020c1e080d9004e0044025830b00330c9c3a1804b0a060f0435e8083062e047400c86150156198c4e9866b0b4621a4435886307fe02f419487f3057200cc08d847108160fe2013c3270106024418b8371068208c412480cd106a1ec43d9866b0f7a1f2c07588ec802307e40084001823a005c04183c1000200940148231004e04cc0254027864e005c000802901e608c4041811d004a00ac00d85cb07820dc41a0851f004e08a4055802d857e19ac0b8847a80530c9c00b80010056006c041811d003200fc025802d0b0601040838028808313f43048041056202ac32682a514e5010610282d702d6083c0e98c050082023c0ef82d8808308140b2815f041100b60168326807f081400080170056006c2e58083023a00641e0851f02b601040b4803f00920ac4055864d037a0a9432b866b0cda080c16e847b03be091c0a283ac8093056c0fb807b02fe083c0e9810f0ddd00fe193801701060474016c663078100ae19383c1010604741a082390a0a1b4415c82b70156198c434866b0cda167c4008bdf02350006193874300360f0400b8083023a0dc41a0802b0096140c000811f0242046405e88630b4616843df8877188e31341918233064a099c20c4001864e140c06c81e7058a034c03184250d7a12ec01685a300020adc230803f03fe20ca000c78900022d7a01fc743047e281c230402d8e360ba2015c3270036172c00b8083023a0d041e0851f029208c408f82390452009c05589d30cd6218c23d87bb02a623b2013c3270106198c08e401f89fa1824054804508c60fec1b2802b02d5006e00b8083023a002c00cc327078209940068a34802f0f0400b802d0e4600fc02480910036012c2cc80190102003400f8025004e08c4561880d0829007e0488225046a063c0fe83e504620db462f8ac28033012c2cc897500c61c8c01382310032009400f8414803308ac27e82250e4608d40fa853f0476015426c84d100321c4c02b82a6804f089415d838703fa115c4b583e307ca06a401382ee8037005c282802d007e01241e0805b0036099401c401b864e1d0c00d810700c6141404885cb0d0e)) (q (ReplayFast.packedGroup 6 0x36000832700061d0c04b84ff0016012c2858009012218ec002808301d204741698341005213e4434886b10c61b1c15c82b71592212c3e08b8d15a2125c18c400b80020c9c00180090122002c00e80970c760014041823d0a72011c3668c3510d6100c425809508c5002e00080030e860c9c00280830526025c039863b0416019c4ff86b310d621bc425874714ee0a3456886570cbe13940648bf702ea0db408e8341077d002600083270006025c27f863b00120034025850b0016009407886cd186a21a4435840b159220045068a8304ae17dc5358c011366067c04d811a8017000419380030e86025c27f8009001a012c285800b0b9608140f3843b0c760b14002808301b203a40228547023a1b340638341005213e4435886310de023c363840b08220ae415b884b0f8201643a384b306321edc02682eb00850036005820503b20e94604400b87460af2004c001064e000c04b84ff0c760b140028083041627fc434886b10da2834541884b10460a34004804b028200340d38bef0dd601b406c802e80130c9c0018001000a019c31d809703de00d406d811c800b0c9c000800b0102216c00284ff001e012c2858011002a00240484015800608c432c8bc3151a047c419838d058620f43c64009864e0004002800b10b6003c00880090e22079c1038015044a0a64157401580020c9c0018011000a13fc007804b0a16002c040865910b6047408f81210f16042c5348863107e085c109828710c2119c0104009800208c402584ff0416017c00a801700120092008c00300020c9c00284ff001e012c285800b0102196442d8035055a04740e380e31066273441e8851050e0ae415b82f6801f0064000832700060044048851f0016020432c885b000a13fc00d8231151a003c41982a31052273441e811d18760a1c5bc81b10a260bda00dc011000a09cc11e80d104fe000c19380010016020432c885b00ea30d426e840301cd004600880198016020400284ff020e006a008c00300020c9c0f3851f0016020432c885b000a13fc0088231001e0a8c08e811f049a14144198121021629a43948b0510c6084c20882870041003e3a18327001e000a008c001064e000c3a1808110b613fc01a82730332047406881d90a0a082c36681e910c6162c229400b80160064002801106b2005600183270002012c31d823109fe082c00b80bb004a005408f401980060c9c00580050022012c00c8acf00c50066025823109fe002401282db002f000c19389ff163200f2008c743064e000c11884ff0a3e0d9c007c3210415002e0018001064e1d0c00284ff0276082c1c98273058a28cc31d89ff10c621b461a87c11046100c0058091003a06d40d8800f00960394285882d09260fc45888469011609e2007c0030196034402382210dfe160c296852b1516117c031400b80060c9c00284ff0276082c61a840313fe21a45068273015a0e4c15d803718da002c5f7804a8017033c21a8188800b000404b400380fe00063a1800109fe003c025850b00160014041800304ca04d4008821b004a006411880f3016e007c15a801710d220043d98a0d0912145420a8c0113560b8c20580ee803f03c4193401b864e093c42e40198002002c386800f0006099409a80050096004430484fd15d206e406240118e8613fc2858083010209940488011023a00d4118824903a2005c4348ac90f662a0c3c585f50d62269c30082b50566102c05c803306ea0b3200bc6cd064d004619387430a160d0436a886910d6218c5648a830f160a3c3e083290bea18dc54782b90631003e193800501060004005870d03d604741a085b10006099427f86cf0a0a218c090870700f200e2006c141041629ec012400b864e1d0c00084ff0416000c04082650d0e1b34434886b10da2004420882300ee1414522800b0462003402584bf14de1224049400d864e1d0c00582310002000c132820b000a291427f850501021b34435884100ee21a45418ac910c6020c343851f001a162c35881a310b90036193874301e20ad415985050d9a21ac420807710da208c43187c110d22a0c0a381b308d611043ec8159085a19a40eb860280170c9c000800304ca082c0028a4500c6020c01a811d001608f402581410515002e19387430002000c132820b000a291427f850501021b34435884100ee21b441188691002020c343802502fa01f4456832b072e08743fa866908010016000800304ca13fc002804b0a16002c0c08231026a04e40cb8025012202dc0e882e5055608c408e811f17360b2a005c0050096000400184ff02820034048800b006a08dc1508231004a03ec034841480170c9c3a181410096099404084ff023a002c15d8273025602b41a5400d800213fc002800304ca04d40a0804b0a16078c004815d0381002e27f820b0096142c132811f0f1629a440a81b5036220b408180e4800b0c24000c3270e860f0400b808300020c4c007804b001a142c2cc80310c2a002c04886b3062e1af4013800510ee21d450689cd0f9e1b346268b770aa60c9402984190fe6053c23784290a5100161938743009616642858a1103e22fcc25c841705361f444348863017a1f045bb8553011611bc002876680170c9c3a180170106003c02583c1001a1664018800b12ea018c27e8001062618240088305181a2a6c19d83470692) (ReplayFast.packedGroup 3 0x8743064e000c0048231000a020c04b863b09fe002c18980f1186a1b3415a82b308161044434886b10c611140038a831096210412b87c10f461fcc0d3811b001a11bc32c859104310036282817302a1002e000832700061d0c04b84ff0c76002411880050106047408f82d306820dbc2af84f910d221ac43186c715922a0c42587bb0bee069c191819d086d002600483270006041c61a400980020c9c3a18003012e13fc31d80050106002404882930016012c285800d004a0b9c36686b310d221ac4378ac91002283454182570e8e064460089b30025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h44 h46 h50 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,Z994,(R (R Z1687 u105 105) u113 113),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),(R Z3907 u26 26),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z1890,(R Z2855 u115 115)⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,Z1412,Z2061,Z3292⟩,⟨Z761,Z1550,(R Z2381 u106 106),Z3456⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3760,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1035,Z1751,Z2742⟩,⟨⟨(R Z442 u26 26),Z3950,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1198,(R u70 Z1940 70),Z2903⟩,⟨⟨Z633,Z4123,Z633,Z633⟩,Z1442,Z2181,Z3309⟩,⟨(R u1 Z804 1),Z1576,Z2399,Z3521⟩⟩,⟨⟨⟨Z162,Z3806,Z162,Z162⟩,(R u6 Z1077 6),(R (R Z1823 u44 44) u52 52),Z2767⟩,⟨⟨Z501,(R Z4016 u26 26),Z501,Z501⟩,(R u122 Z1315 122),(R u7 Z1974 7),(R u122 Z3092 122)⟩,⟨⟨(R u70 Z679 70),(R Z4159 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2258,Z3333⟩,⟨(R Z895 u114 114),(R Z1612 u64 64),Z2424,Z3596⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3868,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),Z1850,(R u51 Z2813 51)⟩,⟨⟨(R Z550 u44 44),(R Z4058 u26 26),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1380,Z2019,Z3211⟩,⟨(R u71 Z721 71),Z1520,Z2317,Z3386⟩,⟨Z935,Z1634,Z2471,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R u42 Z1698 42),Z2692⟩,⟨⟨(R u1 Z382 1),Z3920,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1168,(R Z1901 u69 69),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z609,Z4089,Z609,Z609⟩,Z1418,(R u57 (R u42 Z2074 42) 57),Z3296⟩,⟨Z777,Z1562,Z2385,Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1043,(R u51 Z1760 51),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z469 u106 106),Z3972,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1207,(R u70 Z1947 70),Z2909⟩,⟨⟨(R u6 Z644 6),(R Z4129 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R Z2196 u59 59),Z3314⟩,⟨(R u65 Z824 65),Z1582,Z2410,Z3555⟩⟩,⟨⟨⟨Z189,Z3828,Z189,Z189⟩,(R u70 Z1091 70),Z1830,Z2781⟩,⟨⟨Z507,Z4033,Z507,Z507⟩,(R Z1345 u59 59),(R u71 Z1988 71),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z691 7),Z4163,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1497,Z2269,Z3341⟩,⟨Z900,Z1616,Z2433,Z3615⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3876,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z1866,(R u51 Z2819 51)⟩,⟨⟨Z562,(R Z4062 u26 26),Z562,Z562⟩,(R (R Z1398 u26 26) u60 60),Z2033,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z729 71),Z1532,(R (R Z2327 u105 105) u125 125),Z3412⟩,⟨Z952,Z1638,Z2483,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1009,(R u50 (R u42 Z1710 42) 50),(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R u65 Z396 65),(R Z3933 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u6 Z1909 6),Z2886⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,Z1427,(R u57 Z2081 57),Z3300⟩,⟨Z786,Z1566,Z2389,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1774,Z2755⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,(R u57 Z1229 57),Z1952,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),(R Z4137 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨(R u50 Z849 50),Z1586,Z2414,Z3574⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3835,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),Z1837,(R Z2801 u114 114)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1354,(R u71 Z1999 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4167,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1510,Z2276,Z3373⟩,⟨(R u51 Z907 51),Z1621,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3621⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3880,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R Z1876 u5 5),Z2835⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,Z1404,Z2042,Z3247⟩,⟨Z745,Z1538,Z2359,Z3425⟩,⟨Z965,(R u1 Z1647 1),Z2487,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R (R Z1744 u106 106) u114 114),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,Z1191,(R u6 Z1921 6),Z2897⟩,⟨⟨Z625,Z4109,Z625,Z625⟩,Z1431,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3305⟩,⟨Z792,Z1571,Z2394,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3791,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),(R Z1798 u115 115),(R u50 Z2760 50)⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,(R u57 Z1235 57),(R u7 Z1967 7),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u70 Z670 70),(R Z4144 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2254,Z3325⟩,⟨Z872,Z1608,Z2419,Z3582⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1846,(R u51 Z2807 51)⟩,⟨⟨Z527,(R Z4051 u26 26),Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),(R u122 Z3196 122)⟩,⟨(R u7 Z706 7),Z1514,(R (R Z2301 u46 46) u61 61),Z3380⟩,⟨Z919,Z1628,Z2463,Z3644⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3884,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),Z1883,Z2846⟩,⟨⟨Z579,Z4077,Z579,Z579⟩,Z1408,Z2049,(R (R Z3260 u123 123) u125 125)⟩,⟨Z752,Z1543,Z2371,Z3441⟩,⟨Z978,(R Z1661 u49 49),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,Z1693,(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R u1 Z373 1),(R Z3908 u26 26),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1892,(R Z2857 u115 115)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,Z1413,(R u57 (R u42 Z2067 42) 57),Z3293⟩,⟨Z771,Z1552,Z2382,Z3458⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1037,(R u51 Z1752 51),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z450,Z3956,Z450,Z450⟩,Z1200,(R u70 Z1941 70),Z2906⟩,⟨⟨(R u6 Z635 6),Z4124,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),(R (R Z2191 u44 44) u59 59),Z3310⟩,⟨(R u1 Z809 1),Z1578,Z2401,Z3524⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,Z1079,(R (R Z1824 u44 44) u52 52),Z2768⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R Z1316 u89 89),(R u7 Z1976 7),(R u122 Z3093 122)⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,Z1490,Z2259,Z3335⟩,⟨(R Z896 u114 114),(R Z1613 u64 64),Z2425,Z3602⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3873,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z1851,Z2815⟩,⟨⟨Z554,(R Z4059 u26 26),Z554,Z554⟩,Z1381,Z2022,Z3231⟩,⟨(R u71 Z723 71),Z1522,(R (R Z2323 u105 105) u125 125),Z3388⟩,⟨(R Z947 u115 115),Z1635,Z2473,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R u50 (R u42 Z1701 42) 50),Z2693⟩,⟨⟨(R u1 Z385 1),Z3930,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1170,(R Z1902 u69 69),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z610,Z4097,Z610,Z610⟩,Z1419,(R u57 Z2076 57),Z3297⟩,⟨Z778,Z1563,Z2386,Z3481⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3778,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1045,(R u51 Z1763 51),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z472 u106 106),(R Z3973 u60 60),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1210,(R u70 Z1949 70),Z2910⟩,⟨⟨(R u6 Z647 6),Z4130,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2203,Z3316⟩,⟨(R u65 Z830 65),Z1583,Z2411,Z3557⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,(R u70 Z1093 70),Z1831,Z2782⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,(R Z1346 u59 59),(R u71 Z1991 71),Z3158⟩,⟨⟨(R u7 Z694 7),Z4164,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1502 u26 26),(R Z2271 u106 106),Z3351⟩,⟨(R u51 Z902 51),Z1617,Z2435,Z3616⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3877,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1869,(R u51 Z2823 51)⟩,⟨⟨Z563,Z4063,Z563,Z563⟩,(R (R Z1399 u26 26) u60 60),Z2034,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z730 71),Z1533,(R (R Z2328 u105 105) u125 125),Z3413⟩,⟨Z953,Z1639,Z2484,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,Z1720,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u65 Z399 65),(R Z3934 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u6 Z1912 6),Z2890⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1428,(R u57 Z2083 57),Z3301⟩,⟨Z787,Z1567,Z2390,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,Z1777,Z2757⟩,⟨⟨Z480,(R Z3983 u26 26),Z480,Z480⟩,(R u57 Z1231 57),Z1958,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨(R u50 Z852 50),Z1587,Z2415,Z3575⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),Z1839,(R Z2804 u114 114)⟩,⟨⟨Z521,(R Z4048 u26 26),Z521,Z521⟩,Z1365,(R u71 Z2000 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R u7 Z701 7),Z1511,(R (R Z2297 u46 46) u61 61),Z3375⟩,⟨(R u51 Z911 51),Z1623,(R (R Z2459 u46 46) u64 64),Z3625⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3881,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),Z1879,Z2836⟩,⟨⟨Z576,(R Z4074 u60 60),Z576,Z576⟩,Z1405,Z2043,Z3257⟩,⟨Z746,Z1539,Z2363,Z3427⟩,⟨(R Z973 u52 52),(R u1 Z1649 1),(R u50 Z2560 50),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R (R Z1745 u106 106) u114 114),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u42 Z425 42),Z3946,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1193,(R u6 Z1924 6),Z2898⟩,⟨⟨(R Z627 u69 69),(R Z4110 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3306⟩,⟨(R u1 Z795 1),Z1572,Z2395,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),Z1799,(R u50 Z2764 50)⟩,⟨⟨Z493,(R Z4009 u60 60),Z493,Z493⟩,(R Z1237 u26 26),(R u7 Z1968 7),(R u122 Z3089 122)⟩,⟨⟨(R u70 Z673 70),Z4145,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2255,Z3327⟩,⟨Z873,(R Z1609 u64 64),Z2420,Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),Z1847,Z2808⟩,⟨⟨Z528,(R Z4053 u26 26),Z528,Z528⟩,(R Z1373 u123 123),Z2005,Z3198⟩,⟨(R u71 Z714 71),Z1516,Z2304,Z3382⟩,⟨Z925,Z1629,Z2464,Z3645⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3885,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),Z1884,Z2847⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,Z1409,Z2051,(R Z3261 u125 125)⟩,⟨Z755,Z1544,(R Z2376 u106 106),Z3443⟩,⟨Z981,(R u65 Z1670 65),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R u42 Z1695 42),Z2690⟩,⟨⟨(R u1 Z376 1),Z3910,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z1895,(R Z2858 u115 115)⟩,⟨⟨(R Z601 u5 5),(R Z4087 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,(R u57 (R u42 Z2070 42) 57),Z3294⟩,⟨Z772,Z1553,Z2383,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1039,(R u51 Z1754 51),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z453,Z3960,Z453,Z453⟩,Z1202,(R u70 Z1944 70),Z2907⟩,⟨⟨(R u6 Z638 6),Z4127,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),Z3311⟩,⟨(R Z814 u49 49),Z1579,Z2404,Z3531⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),(R u50 Z2770 50)⟩,⟨⟨Z504,(R Z4029 u60 60),Z504,Z504⟩,Z1322,(R u7 Z1977 7),(R u122 Z3094 122)⟩,⟨⟨Z686,Z4161,Z686,Z686⟩,Z1491,Z2266,Z3337⟩,⟨(R Z897 u114 114),Z1614,Z2427,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3874,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),Z1852,(R u51 Z2817 51)⟩,⟨⟨Z557,(R (R Z4060 u26 26) u60 60),Z557,Z557⟩,Z1383,Z2025,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1523,(R Z2324 u105 105),Z3390⟩,⟨(R Z950 u115 115),Z1636,Z2476,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u50 Z1705 50),(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u1 Z386 1),Z3931,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1172,(R Z1904 u69 69),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z612,Z4098,Z612,Z612⟩,Z1420,(R u57 Z2078 57),Z3298⟩,⟨Z781,Z1564,Z2387,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,Z1768,Z2753⟩,⟨⟨Z474,(R Z3974 u60 60),Z474,Z474⟩,Z1212,(R u70 Z1950 70),Z2911⟩,⟨⟨(R u6 Z650 6),Z4131,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2214,Z3317⟩,⟨(R (R Z840 u89 89) u113 113),Z1584,Z2412,Z3559⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3830,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),Z1833,Z2783⟩,⟨⟨Z513,(R Z4045 u60 60),Z513,Z513⟩,(R Z1347 u59 59),(R u71 Z1993 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z4165 u60 60),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,(R Z2273 u106 106),Z3352⟩,⟨Z903,Z1618,Z2444,Z3619⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3878,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R Z1874 u5 5),(R u51 Z2824 51)⟩,⟨⟨Z566,Z4064,Z566,Z566⟩,Z1402,Z2035,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z732 71),Z1534,Z2357,Z3415⟩,⟨Z959,Z1640,Z2485,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R Z1742 u114 114),Z2700⟩,⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,(R u6 Z1915 6),Z2892⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,Z1429,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3303⟩,⟨Z789,Z1569,Z2392,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1060 6),Z1783,(R u50 Z2758 50)⟩,⟨⟨Z481,(R Z3984 u26 26),Z481,Z481⟩,(R u57 Z1232 57),(R u7 Z1962 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u70 Z667 70),Z4142,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R Z2221 u123 123),Z3321⟩,⟨(R u50 Z858 50),Z1599,Z2416,Z3577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1841,(R Z2805 u114 114)⟩,⟨⟨Z522,(R Z4049 u26 26),Z522,Z522⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u7 Z703 7),Z1512,(R (R Z2299 u46 46) u61 61),Z3376⟩,⟨(R u51 Z913 51),Z1626,(R (R Z2460 u44 44) u64 64),Z3627⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),Z1880,Z2840⟩,⟨⟨Z577,Z4075,Z577,Z577⟩,Z1406,Z2045,(R (R Z3258 u123 123) u125 125)⟩,⟨Z749,Z1540,Z2365,Z3433⟩,⟨(R Z976 u52 52),(R u1 Z1653 1),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3758,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1032,Z1746,Z2729⟩,⟨⟨(R u42 Z428 42),(R Z3947 u26 26),(R u42 Z428 42),(R u42 Z428 42)⟩,Z1194,(R u70 Z1935 70),Z2899⟩,⟨⟨(R Z628 u69 69),Z4111,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3307⟩,⟨(R u1 Z798 1),Z1573,Z2396,Z3517⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,(R u6 Z1074 6),Z1800,(R u50 Z2765 50)⟩,⟨⟨Z495,(R Z4010 u60 60),Z495,Z495⟩,(R u122 Z1308 122),(R u7 Z1971 7),(R u122 Z3090 122)⟩,⟨⟨(R u70 Z674 70),Z4146,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2256,Z3328⟩,⟨Z882,(R Z1610 u64 64),Z2421,Z3591⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3861,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),Z1848,(R u51 Z2811 51)⟩,⟨⟨Z539,(R Z4054 u26 26),Z539,Z539⟩,(R (R Z1374 u89 89) u123 123),Z2011,(R u122 Z3203 122)⟩,⟨(R u71 Z717 71),Z1518,Z2306,Z3384⟩,⟨Z926,Z1630,Z2465,Z3651⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),Z1886,(R Z2853 u115 115)⟩,⟨⟨Z586,Z4080,Z586,Z586⟩,Z1410,Z2054,(R Z3262 u123 123)⟩,⟨Z758,Z1547,(R Z2378 u106 106),Z3446⟩,⟨Z984,(R u65 Z1673 65),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u50 Z1696 50),Z2691⟩,⟨⟨(R u1 Z379 1),Z3916,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1165,(R Z1900 u69 69),Z2859⟩,⟨⟨(R Z602 u5 5),Z4088,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,(R u57 (R u42 Z2072 42) 57),Z3295⟩,⟨Z775,Z1561,Z2384,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3775,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1041,(R u51 Z1758 51),(R Z2750 u125 125)⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,Z1204,(R u70 Z1946 70),Z2908⟩,⟨⟨(R u6 Z641 6),Z4128,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1452 u61 61),(R (R Z2194 u44 44) u59 59),Z3313⟩,⟨(R u65 Z821 65),Z1581,Z2409,Z3550⟩⟩,⟨⟨⟨Z188,Z3827,Z188,Z188⟩,(R u70 Z1089 70),Z1828,(R u50 Z2771 50)⟩,⟨⟨Z506,(R Z4032 u26 26),Z506,Z506⟩,(R Z1344 u59 59),(R u7 Z1978 7),Z3096⟩,⟨⟨(R u7 Z688 7),(R Z4162 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1496,Z2267,Z3339⟩,⟨Z898,Z1615,Z2430,Z3614⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3875,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),Z1860,(R u51 Z2818 51)⟩,⟨⟨Z560,(R Z4061 u26 26),Z560,Z560⟩,Z1392,Z2028,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1528,(R (R Z2325 u105 105) u125 125),Z3410⟩,⟨Z951,Z1637,Z2482,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R u50 (R u42 Z1707 42) 50),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z391,Z3932,Z391,Z391⟩,Z1174,Z1905,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z613,(R Z4099 u60 60),Z613,Z613⟩,Z1421,(R u57 Z2080 57),Z3299⟩,⟨Z784,Z1565,Z2388,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),Z1773,(R u50 Z2754 50)⟩,⟨⟨Z477,Z3976,Z477,Z477⟩,Z1214,(R u70 Z1951 70),(R u57 Z2928 57)⟩,⟨⟨(R Z656 u46 46),Z4132,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1468,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨Z845,Z1585,Z2413,Z3572⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3833,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),Z1835,(R Z2800 u114 114)⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,(R Z1348 u59 59),(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4166 u60 60),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,(R Z2275 u106 106),Z3372⟩,⟨(R u51 Z905 51),Z1620,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3879,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R Z1875 u5 5),Z2834⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,Z1403,Z2038,Z3245⟩,⟨Z739,Z1535,Z2358,Z3417⟩,⟨Z962,(R u1 Z1644 1),Z2486,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R (R Z1743 u106 106) u114 114),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3938,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1186,(R u6 Z1918 6),Z2896⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,Z1430,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3304⟩,⟨Z790,Z1570,Z2393,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),(R Z1795 u115 115),(R u50 Z2759 50)⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,(R u57 Z1234 57),(R u7 Z1965 7),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z668 70),Z4143,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),Z3323⟩,⟨(R Z866 u26 26),Z1601,Z2418,Z3581⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1842,Z2806⟩,⟨⟨Z526,(R Z4050 u26 26),Z526,Z526⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u7 Z704 7),Z1513,(R (R Z2300 u46 46) u61 61),Z3378⟩,⟨(R u51 Z916 51),Z1627,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3642⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),Z1881,Z2841⟩,⟨⟨Z578,Z4076,Z578,Z578⟩,Z1407,Z2048,(R (R Z3259 u123 123) u125 125)⟩,⟨Z751,Z1541,Z2369,Z3434⟩,⟨(R Z977 u52 52),(R u1 Z1655 1),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3759,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,(R u51 Z1749 51),Z2736⟩,⟨⟨(R u42 Z434 42),(R Z3948 u26 26),(R u42 Z434 42),(R u42 Z434 42)⟩,Z1196,(R u70 Z1938 70),Z2902⟩,⟨⟨(R Z630 u69 69),Z4112,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1440,Z2170,Z3308⟩,⟨(R u1 Z800 1),Z1575,Z2398,Z3519⟩⟩,⟨⟨⟨Z161,Z3805,Z161,Z161⟩,(R u6 Z1076 6),(R (R Z1820 u44 44) u52 52),(R u50 Z2766 50)⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,Z1312,(R u7 Z1973 7),(R u122 Z3091 122)⟩,⟨⟨(R u70 Z677 70),Z4158,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,Z2257,Z3331⟩,⟨(R Z894 u114 114),(R Z1611 u64 64),Z2422,Z3593⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),Z1849,(R u51 Z2812 51)⟩,⟨⟨(R Z549 u44 44),(R Z4055 u26 26),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1375,Z2016,(R Z3208 u125 125)⟩,⟨(R u71 Z720 71),Z1519,Z2311,Z3385⟩,⟨Z929,Z1633,Z2470,Z3652⟩⟩,⟨⟨⟨Z368,Z3906,Z368,Z368⟩,(R u71 Z1155 71),Z1889,(R Z2854 u115 115)⟩,⟨⟨Z590,Z4082,Z590,Z590⟩,Z1411,Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨Z760,Z1549,(R Z2380 u106 106),Z3454⟩,⟨Z986,(R u65 Z1679 65),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)

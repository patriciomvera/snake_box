import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 7315234853) (lf 1663051) (lf 1941613)) (node (lf 954862087519273109) (lf 846777897163456660) (lf 14698569875) (lf 207816154103866)) (node (lf 12684861589) (lf 4362592287) (lf 53332555767837) (lf 3277077)) (node (lf 125906229436579) (lf 11953940561512800755778) (lf 1035953273856082082) (lf 1245208))) (node (node (node (lf 368669) (lf 131956697071716) (lf 368669) (lf 368669)) (lf 4228243495) (lf 14027432139) (lf 69826572574799)) (node (lf 18143619768329) (lf 1116998273120764056) (lf 51682885550102) (lf 140754603065566)) (node (lf 14966579351) (lf 1144019871287689374) (lf 69825364418639) (lf 3211569)) (node (lf 6912532515) (lf 1026937276964864197) (lf 1062977070778040484) (lf 105565196386356))) (node (node (lf 1812127763) (lf 62126769446959) (lf 14966989007) (lf 1144046262788145326)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 119311441666201) (lf 17248952513)) (node (lf 123708011454617) (lf 106115557171361) (lf 140202699612319) (lf 3178833)) (node (lf 92919941079177) (lf 127007486189767) (lf 131407143526599) (lf 125356808634426))) (node (node (lf 46732801155093) (lf 12550824083) (lf 12396644407632502292552) (lf 1859795)) (node (lf 981871590655615122) (lf 12685107381) (lf 1794139) (lf 3326217)) (node (lf 15235113123) (lf 13624729795) (lf 53332488618016) (lf 3162491)) (node (lf 8560118009301034107016) (lf 128106595147973) (lf 128108608430249) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 120410282221763) (lf 16175177957)) (node (lf 47830836371475) (lf 4161060886) (lf 6174711828) (lf 2097340)) (node (lf 4228128799) (lf 8523341883) (lf 53332690034775) (lf 3277083)) (node (lf 125906229502117) (lf 125907571876035) (lf 7248584740) (lf 102265856147496))) (node (node (node (lf 1417373) (lf 139653412798566) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 15906513101) (lf 13503521126143398363182)) (node (lf 88520954929301) (lf 279256166205571098) (lf 999917878962176150) (lf 140203706269886)) (node (lf 53328528793625) (lf 35738356260897) (lf 123710025195727) (lf 3277117)) (node (lf 127004935774371) (lf 56630151028807) (lf 1892455) (lf 123157382692916))) (node (node (lf 14161191059) (lf 11215908654132681343016) (lf 16040714443) (lf 62129722499121)) (node (lf 1269787) (lf 33539064504365) (lf 123709622493337) (lf 141303956119745)) (node (lf 1008911880453062808) (lf 9445602264933595480224) (lf 8265145767599913156766) (lf 3195229)) (node (lf 128105521160359) (lf 127008023109831) (lf 1044962122311188646) (lf 139650460008506))) (node (node (lf 86321931657363) (lf 4026966036) (lf 1008921229322191048) (lf 2039929)) (node (lf 2214830101) (lf 106115557138589) (lf 120410684874907) (lf 3260685)) (node (lf 55528357404707) (lf 15235375299) (lf 141302345490593) (lf 3309947)) (node (lf 102816082665643) (lf 119310502125705) (lf 136904835899593) (lf 131954818023496)))) (node (node (node (node (lf 40134926082057) (lf 139652607492186) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 1679437) (lf 16175177901)) (node (lf 87421443301523) (lf 101716973658265) (lf 118761551708308) (lf 2089087)) (node (lf 10805829787) (lf 106115691405471) (lf 53332690001999) (lf 3227941)) (node (lf 1026919682631073957) (lf 117111747322053) (lf 128108474425541) (lf 117659019165736))) (node (node (node (lf 148439304618014) (lf 139654083887216) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 5436465223) (lf 132507192058031)) (node (lf 119307280507017) (lf 103916399583387) (lf 123709622509781) (lf 17249067201)) (node (lf 53330676293657) (lf 35738289143840) (lf 140202833862871) (lf 3195205)) (node (lf 126455515512999) (lf 56630687948871) (lf 6912786470) (lf 131953475846196))) (node (node (lf 14161240211) (lf 132503030849705) (lf 8781650092566125297862) (lf 62129655382064)) (node (lf 102814874558611) (lf 11658630518499585654812) (lf 136904298930377) (lf 3195139)) (node (lf 23092294615075) (lf 4765294659) (lf 1843297) (lf 3318163)) (node (lf 128105521225897) (lf 1035945575865450695) (lf 136904835916005) (lf 123158187999296))) (node (node (lf 117110136283283) (lf 99517816152213) (lf 14430150867) (lf 140754200363224)) (node (lf 6241361941) (lf 12685058221) (lf 120410617757850) (lf 3211535)) (node (lf 55528894341157) (lf 46734412128323) (lf 1153045214564843680) (lf 105563317338136)) (node (lf 102266259734699) (lf 119310502109321) (lf 136905372803241) (lf 125358553464916)))) (node (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 6241755205) (lf 1957999)) (node (lf 86871620378770) (lf 136902151184553) (lf 1761367) (lf 69826371108926)) (node (lf 10671579287) (lf 140200551866543) (lf 69825498701855) (lf 3162411)) (node (lf 3154452519) (lf 954875284611965122) (lf 130307766132901) (lf 1376296))) (node (node (lf 13825851550) (lf 16040583343) (lf 7449731143) (lf 140203773452463)) (node (lf 119307817394325) (lf 855787295844221098) (lf 123709622509769) (lf 17249018097)) (node (lf 123705863954585) (lf 141300197744829) (lf 122610245099727) (lf 3211591)) (node (lf 22542605918217) (lf 113812943986883) (lf 128108608643239) (lf 116560715481146))) (node (node (lf 46731190509587) (lf 12550840499) (lf 62128917192783) (lf 141303419347177)) (node (lf 120407194820755) (lf 106115557187741) (lf 9150593986187843240136) (lf 3326211)) (node (lf 15235063971) (lf 13356277955) (lf 53332555735073) (lf 3342701)) (node (lf 8560118009301034123428) (lf 40136872591368) (lf 132506789404873) (lf 131954281152576))) (node (node (lf 117110136348821) (lf 846777897163571364) (lf 14698602707) (lf 1153058409375531192)) (node (lf 10537361557) (lf 4362592315) (lf 53332555816989) (lf 3326223)) (node (lf 99517145063587) (lf 55530505183301) (lf 15369789635) (lf 119856968712216)) (node (lf 3288703013) (lf 8560226109437932765320) (lf 9150666052579048063144) (lf 139652204838996))))) (node (node (node (node (node (lf 548883) (lf 1753174) (lf 548883) (lf 548883)) (lf 7315365933) (lf 1486237360290627659) (lf 62129722662989)) (node (lf 1237015) (lf 507942) (lf 1744981) (lf 17248919741)) (node (lf 846764701413228692) (lf 8523358271) (lf 12839366271999406604316) (lf 3162391)) (node (lf 99517413531813) (lf 11953940565911115702338) (lf 1876069) (lf 131951596797976))) (node (node (node (lf 630813) (lf 139653278580836) (lf 630813) (lf 630813)) (lf 7449468967) (lf 13758980293) (lf 69826572574767)) (node (lf 17593863946260) (lf 1116994424494424216) (lf 122610110881991) (lf 140754603065534)) (node (lf 14966841503) (lf 1144019871287591070) (lf 69825364418591) (lf 3244337)) (node (lf 6912598055) (lf 1630279) (lf 1044961022799544484) (lf 109963242962996))) (node (node (lf 10134659219) (lf 35737416605737) (lf 16040730831) (lf 1974385)) (node (lf 7969822186296669536392) (lf 1548349) (lf 136903762043033) (lf 17248821441)) (node (lf 864779649745649816) (lf 7121298999747529801888) (lf 140202699579599) (lf 3244369)) (node (lf 128104447402149) (lf 127008023060679) (lf 127008828350631) (lf 126456320278586))) (node (node (lf 46732801187861) (lf 837768498751226002) (lf 12396716465226540220488) (lf 1859763)) (node (lf 981886983818403986) (lf 12685107373) (lf 423388948615217178) (lf 3178765)) (node (lf 8338730055520019054755) (lf 14161600707) (lf 141302345490649) (lf 3187075)) (node (lf 32438613270563) (lf 110514274869385) (lf 136905372803301) (lf 125357748158536)))) (node (node (node (node (lf 1597603) (lf 125358956118106) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 120410416439491) (lf 132507057823949)) (node (lf 5838659603) (lf 106115288703145) (lf 5704810516) (lf 17181802684)) (node (lf 4228112407) (lf 8523341871) (lf 53332690034767) (lf 3211553)) (node (lf 810742502202319010) (lf 117111747289283) (lf 6778552356) (lf 105564391079976))) (node (node (node (lf 1679517) (lf 1966192) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 15906480325) (lf 13503584176538181550126)) (node (lf 101715094462613) (lf 105016045559979) (lf 972895731106496662) (lf 17249067257)) (node (lf 53330676293663) (lf 35738356162593) (lf 140202833862875) (lf 3309885)) (node (lf 127005338443943) (lf 56630687899719) (lf 61029808136231) (lf 125356405981236))) (node (node (lf 10403111059) (lf 11216124826914795126824) (lf 14966972615) (lf 62129789829200)) (node (lf 10404224882845128286226) (lf 33539064504349) (lf 136903762026697) (lf 9482770504547611443392)) (node (lf 1335331) (lf 9445602264933327044768) (lf 9371954918371161194654) (lf 3244381)) (node (lf 128104447402121) (lf 963883583378350274) (lf 1071984270166769830) (lf 109964048269376))) (node (node (lf 99516071190675) (lf 3557064724) (lf 1080978823360118984) (lf 141303956185305)) (node (lf 4093911069) (lf 12953559221) (lf 122060489244874) (lf 3293453)) (node (lf 55528894275619) (lf 8338874188302428700867) (lf 141302345441441) (lf 92369177608216)) (node (lf 102815948431523) (lf 119311039013061) (lf 136904835899561) (lf 139651399532616)))) (node (node (node (node (lf 145138219417609) (lf 125359358771296) (lf 145138219417609) (lf 145138219417609)) (lf 12684992677) (lf 5436448837) (lf 15906676941)) (node (lf 118207768879251) (lf 136901614280873) (lf 972894631594852500) (lf 8523735135)) (node (lf 10805829783) (lf 140200686117051) (lf 69825498701911) (lf 3211559)) (node (lf 1368103) (lf 125907840344261) (lf 130307497681093) (lf 123156577386536))) (node (node (lf 1433759) (lf 16040452267) (lf 6376005711) (lf 140203907735759)) (node (lf 119309428007063) (lf 105015911276699) (lf 119311441764553) (lf 141304358969585)) (node (lf 10625612834976808796184) (lf 35738289045536) (lf 123710025162911) (lf 3227973)) (node (lf 126455515504802) (lf 12027664488512367419458) (lf 60480052314150) (lf 139650057355316))) (node (node (lf 7748434236364146507923) (lf 106114751766697) (lf 1712209) (lf 132507192107241)) (node (lf 120407060603027) (lf 11658617006051033448476) (lf 123709622395033) (lf 3219847)) (node (lf 11208532131) (lf 5033730115) (lf 53332690051153) (lf 3342687)) (node (lf 128104984289417) (lf 1035945575865442498) (lf 128108608659657) (lf 125357211287616))) (node (node (lf 99516339658901) (lf 103916265447573) (lf 14698586323) (lf 140754200363192)) (node (lf 6241624093) (lf 12685058205) (lf 999919527894007962) (lf 3244303)) (node (lf 10773132750418941878306) (lf 55530505150531) (lf 9445746397715736690848) (lf 109961363914776)) (node (lf 102266125508770) (lf 128106595131529) (lf 132506789159081) (lf 126458065109076)))) (node (node (node (node (lf 11275534473) (lf 139653010145376) (lf 11275534473) (lf 11275534473)) (lf 3288719403) (lf 7315497029) (lf 69826572574823)) (node (lf 117657945956498) (lf 136902151184537) (lf 6308945990) (lf 141304358887647)) (node (lf 12819095707) (lf 140200551866527) (lf 52232909938767) (lf 3244331)) (node (lf 56628003282983) (lf 1026932878649893058) (lf 128108474179749) (lf 131952670539816))) (node (node (lf 1204243) (lf 8781505959783715651750) (lf 7449862223) (lf 1144046262788341966)) (node (lf 119307280490633) (lf 855787295844221082) (lf 136904298930391) (lf 17249018081)) (node (lf 123708011454623) (lf 141300197744825) (lf 140202699612375) (lf 3227975)) (node (lf 26391030841380) (lf 118210990497987) (lf 131407277777095) (lf 117660227125306))) (node (node (lf 46732801122323) (lf 12148170915) (lf 53331750395977) (lf 141303419314353)) (node (lf 120409073901723) (lf 12953559227) (lf 9150593986187843240088) (lf 3350935)) (node (lf 11476983971) (lf 13624713411) (lf 53332622934096) (lf 3285391)) (node (lf 8560081976655523119240) (lf 43985364631560) (lf 132506789404841) (lf 139650862661696))) (node (node (lf 810733705035423890) (lf 846777897163571348) (lf 14430134467) (lf 1040475)) (node (lf 12684861595) (lf 35738356244527) (lf 51133398294605) (lf 3178773)) (node (lf 125905424130211) (lf 55531042054213) (lf 15369789603) (lf 123155503644696)) (node (lf 4094042157) (lf 8560262138234951729288) (lf 8855486620552901755048) (lf 119861129461846))))) (node (node (node (node (node (lf 141841429446674) (lf 131955757547606) (lf 141841429446674) (lf 141841429446674)) (lf 11879686315) (lf 113813212455107) (lf 62129722662957)) (node (lf 2080579607) (lf 507926) (lf 51132995510293) (lf 2097388)) (node (lf 1302559) (lf 69823350956079) (lf 12839352759550854397980) (lf 3227927)) (node (lf 125905692598437) (lf 112713432342723) (lf 59930162274341) (lf 139648178307096))) (node (node (node (lf 630829) (lf 1884262) (lf 630829) (lf 630829)) (lf 7449600047) (lf 15906480331) (lf 69826438291535)) (node (lf 13745371906056) (lf 1116998273120665752) (lf 122609976533143) (lf 140754602934462)) (node (lf 8191210140627843104918) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 3309873)) (node (lf 10847144907794660253730) (lf 47833655337027) (lf 1062975421309026468) (lf 116560312827956))) (node (node (lf 10403094675) (lf 62126769446957) (lf 13893198023) (lf 62129856946257)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 123709622493385) (lf 141303956250849)) (node (lf 1008894837821505688) (lf 9445602264933595545776) (lf 140202699579551) (lf 3342673)) (node (lf 128104984289447) (lf 127007486173379) (lf 1071984270166999238) (lf 1523770))) (node (node (lf 10182836931263069331474) (lf 1482805) (lf 114912858317001) (lf 1728691)) (node (lf 1286173) (lf 12685107357) (lf 122610245066907) (lf 3195149)) (node (lf 1351717) (lf 15235342531) (lf 123710025179297) (lf 3195259)) (node (lf 1342097980676988962) (lf 119311039013063) (lf 132506789388489) (lf 126457259802696)))) (node (node (node (node (lf 13020446866) (lf 126458467762266) (lf 13020446866) (lf 13020446866)) (lf 11879686309) (lf 113263389532354) (lf 132507057823917)) (node (lf 5838725143) (lf 106115288703129) (lf 50583239688212) (lf 1933500)) (node (lf 6375596055) (lf 8523341855) (lf 69825498701915) (lf 3277089)) (node (lf 1026915284316102818) (lf 125907840311491) (lf 59380406452260) (lf 109962437656616))) (node (node (node (lf 1679533) (lf 2031736) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 1062963875027697860) (lf 140203907735783)) (node (lf 119307280507029) (lf 105016045559963) (lf 999917878962077846) (lf 17249067249)) (node (lf 53328528777241) (lf 35738221944865) (lf 123710025195679) (lf 3350935)) (node (lf 127005338427555) (lf 47834057990211) (lf 7382818886) (lf 126455917625396))) (node (node (lf 12013723795) (lf 97318524526761) (lf 16040714439) (lf 62129789829168)) (node (lf 10404368998033204142098) (lf 35738221977645) (lf 119311307448473) (lf 3162371)) (node (lf 2617548835) (lf 9445602263833815416992) (lf 9371954918371161129118) (lf 3277149)) (node (lf 128104984289445) (lf 1035941177416278210) (lf 1071983720075411622) (lf 116561118134336))) (node (node (lf 117108257235091) (lf 32988905898004) (lf 1080987069898670284) (lf 141303956185273)) (node (lf 6241394717) (lf 12953559213) (lf 122060489244826) (lf 3326221)) (node (lf 29140078370853) (lf 1613893) (lf 1153045214564909264) (lf 98966247473176)) (node (lf 102816082649251) (lf 128107132035269) (lf 128108474212521) (lf 117661971955796)))) (node (node (node (node (lf 145140366901257) (lf 126458870415456) (lf 145140366901257) (lf 145140366901257)) (lf 15906218149) (lf 6241787981) (lf 15906676909)) (node (lf 118208171548823) (lf 136901614280857) (lf 117112082825364) (lf 8523604031)) (node (lf 12819112095) (lf 140200686117039) (lf 53332690001951) (lf 3227943)) (node (lf 2751782947) (lf 125908377215173) (lf 125909316706469) (lf 125355600674856))) (node (node (lf 1695903) (lf 12819226791) (lf 5302214727) (lf 140203907735727)) (node (lf 88520954912905) (lf 105015911211163) (lf 136903762043093) (lf 141304358969537)) (node (lf 10625756950164884652056) (lf 35738154827808) (lf 140202833862863) (lf 3342661)) (node (lf 1384489) (lf 12027736546106405347394) (lf 131407277777123) (lf 105565599039546))) (node (node (lf 1220629) (lf 1080969475564880044) (lf 53331750412361) (lf 141303419363565)) (node (lf 120409073885339) (lf 106115557187765) (lf 136904298930329) (lf 3227907)) (node (lf 11476967587) (lf 5033746499) (lf 53332690051105) (lf 3178861)) (node (lf 128105521160329) (lf 1646665) (lf 128108608659625) (lf 126456722931776))) (node (node (lf 117108525703317) (lf 101716973625493) (lf 14295916739) (lf 140754200232120)) (node (lf 3394471143134332141588) (lf 7084401006900703232156) (lf 53332555817045) (lf 3260687)) (node (lf 10773348923201055662114) (lf 55531042021443) (lf 1153045214162190496) (lf 116558433779736)) (node (lf 1417261) (lf 8560262142083443769540) (lf 136904835670185) (lf 1736788)))) (node (node (node (node (lf 13423018121) (lf 126459138850916) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 7315628109) (lf 62129856897103)) (node (lf 117658348609682) (lf 136901614182553) (lf 6308945942) (lf 141304358887615)) (node (lf 14966579355) (lf 864796144299262110) (lf 69825364451415) (lf 3309867)) (node (lf 6912548903) (lf 1026937276696404162) (lf 130307497435301) (lf 139649252048936))) (node (node (lf 1543675923) (lf 1450033) (lf 4058707078566841499718) (lf 1144046262788341934)) (node (lf 119309428007061) (lf 855787295844155546) (lf 123709622509721) (lf 17249018049)) (node (lf 106113677893785) (lf 141300197744817) (lf 122610245099679) (lf 3342663)) (node (lf 26391030824968) (lf 127007083520195) (lf 131407277777063) (lf 119859250413626))) (node (node (lf 29139004497941) (lf 12148170899) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 120409073868947) (lf 103916399665325) (lf 9150593986187843141784) (lf 3211529)) (node (lf 12013854883) (lf 14161584323) (lf 53332622934048) (lf 3342703)) (node (lf 8560118005452542083208) (lf 43985364615176) (lf 136904835915977) (lf 116561655005256))) (node (node (lf 954848893111279762) (lf 828761849185206420) (lf 14430134419) (lf 1040443)) (node (lf 10805813397) (lf 35738356244511) (lf 51133398294557) (lf 3195157)) (node (lf 99517413499043) (lf 55531042086981) (lf 15504007363) (lf 125354526933016)) (node (lf 7315267629) (lf 8560262142083443769480) (lf 9150666052579047833768) (lf 123159664394326))))) (node (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 120410416455883) (lf 1639371844329504812)) (node (lf 5838675991) (lf 311318) (lf 6174711876) (lf 17181802684)) (node (lf 2214846487) (lf 69823350956063) (lf 1826911) (lf 3195163)) (node (lf 125906229469349) (lf 117111478853827) (lf 7248584772) (lf 98967321215016))) (node (node (node (lf 147339658756124) (lf 131956831289446) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 14027432133) (lf 69826438291503)) (node (lf 17593863929864) (lf 1531963) (lf 999917878962176198) (lf 1153061708313116862)) (node (lf 1318945) (lf 1581121) (lf 123710025195735) (lf 3326257)) (node (lf 96218610196643) (lf 47834058006599) (lf 1062977070777794724) (lf 117659824472116))) (node (node (lf 12013707411) (lf 62126769446953) (lf 14966972619) (lf 62129856946225)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 136904298930389) (lf 141303956250817)) (node (lf 1008911880453079196) (lf 9445602264933595545760) (lf 9371954918371161194702) (lf 3178845)) (node (lf 101716168335497) (lf 127008023044291) (lf 1071984270166999206) (lf 131953878499386))) (node (node (lf 10182981046451145187346) (lf 4026966052) (lf 123709085556937) (lf 15168323762)) (node (lf 1946378261) (lf 106115557138605) (lf 122610245001371) (lf 3244301)) (node (lf 29140078338083) (lf 14161633475) (lf 141302345490641) (lf 3219847)) (node (lf 96218878664867) (lf 128107668906183) (lf 132506789388457) (lf 1638472)))) (node (node (node (node (lf 1122313) (lf 1785946) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 119860593524939) (lf 16175177933)) (node (lf 10256777031044749778962) (lf 136902151184565) (lf 118761551708356) (lf 17181802684)) (node (lf 6375858207) (lf 106115691405487) (lf 53332690034719) (lf 3178789)) (node (lf 1026919682631049378) (lf 125908377182403) (lf 130307766132963) (lf 116559507521576))) (node (node (node (lf 13691617436) (lf 2080894) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 1695823) (lf 132507192058063)) (node (lf 119307817394327) (lf 103916399648923) (lf 999917328870719638) (lf 17249067233)) (node (lf 53330676293661) (lf 35738289143856) (lf 123710025162959) (lf 3178821)) (node (lf 95668787273890) (lf 56630687883331) (lf 7382818854) (lf 1474612))) (node (node (lf 12013756563) (lf 106114751783081) (lf 16040845519) (lf 62129789599792)) (node (lf 120407194837147) (lf 35738221977629) (lf 136903762026649) (lf 3187075)) (node (lf 2885984291) (lf 1597507) (lf 9371954918370892693662) (lf 3342685)) (node (lf 128104447385737) (lf 1035945575462789314) (lf 132506789404901) (lf 117660629778496))) (node (node (lf 117108525670547) (lf 103915996995749) (lf 1080987069898670280) (lf 141303956054201)) (node (lf 4093878293) (lf 12953559197) (lf 122060489179290) (lf 3162383)) (node (lf 55528894308389) (lf 55530236715075) (lf 1153045214564909216) (lf 102264782405656)) (node (lf 95669055742114) (lf 128107668906181) (lf 136905372803273) (lf 123159530176596)))) (node (node (node (node (lf 145140367032329) (lf 1835104) (lf 145140367032329) (lf 145140367032329)) (lf 15906349229) (lf 7315529805) (lf 1080994217999302828)) (node (lf 118208171532435) (lf 106115288604825) (lf 118761551593620) (lf 69826438225983)) (node (lf 14966595743) (lf 140200686117023) (lf 69825498701903) (lf 3309863)) (node (lf 56627600613411) (lf 125908377247941) (lf 130307766132933) (lf 126455112319016))) (node (node (lf 1695919) (lf 16040452263) (lf 6375989319) (lf 140203773452495)) (node (lf 101715631349909) (lf 102816351084699) (lf 119311441764505) (lf 141304358772929)) (node (lf 106113677910169) (lf 106115691421881) (lf 140202833862815) (lf 3162439)) (node (lf 26940786663461) (lf 12027736550504854511682) (lf 128108608643271) (lf 109963645616186))) (node (node (lf 29138736029715) (lf 1080969475564863656) (lf 62127843434569) (lf 141303419363561)) (node (lf 102815008776339) (lf 106115557187757) (lf 136903761928345) (lf 3260675)) (node (lf 12013838499) (lf 40686628405315) (lf 53332689952801) (lf 3309933)) (node (lf 6789194545579406164104) (lf 43985364631620) (lf 136905372803303) (lf 1572928))) (node (node (lf 117110136316053) (lf 103915996881045) (lf 14295916691) (lf 136904768684216)) (node (lf 10805813403) (lf 1564735) (lf 53332555817037) (lf 3293455)) (node (lf 95119098552483) (lf 46734412161093) (lf 15504023779) (lf 117657945423896)) (node (lf 3288703019) (lf 7969930299079227113608) (lf 9150666052579048063176) (lf 131955623329876)))) (node (node (node (node (lf 13423149193) (lf 1867876) (lf 13423149193) (lf 13423149193)) (lf 7449485359) (lf 3984911095072614334532) (lf 62129856897071)) (node (lf 1253401) (lf 1116998273120764072) (lf 5839044630) (lf 141304358756543)) (node (lf 12819095703) (lf 1144019871287689390) (lf 52232909938719) (lf 3178801)) (node (lf 56628003266595) (lf 1026937276964839618) (lf 1062977070778040516) (lf 102266661453876))) (node (node (lf 1812111379) (lf 35737416622121) (lf 14027448523) (lf 1080995317645164718)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 136903762043081) (lf 17248952545)) (node (lf 123705863938201) (lf 141300197744801) (lf 140202699612367) (lf 3162443)) (node (lf 101716168335525) (lf 118211393167559) (lf 128108608413863) (lf 123157785346106))) (node (node (lf 46731190542357) (lf 12550824099) (lf 62128917192777) (lf 9445818464106941382832)) (node (lf 837756402579759250) (lf 103916399665309) (lf 9150593986187708924056) (lf 3227913)) (node (lf 15235080355) (lf 15235326147) (lf 53332622835744) (lf 3252619)) (node (lf 8560118009301034123400) (lf 119310502125765) (lf 136904835915945) (lf 117661166649416))) (node (node (lf 954862087519248530) (lf 846776247694688404) (lf 14698569923) (lf 745531)) (node (lf 12684894365) (lf 4362592303) (lf 53332555767885) (lf 3227925)) (node (lf 125905692565667) (lf 11953868503918762827842) (lf 15504007331) (lf 126454038577176)) (node (lf 4094009381) (lf 8560262142083443753096) (lf 9150666052578913616040) (lf 125358687682646))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x279e10389e694271af434549d78516275a4d2c423134928460bc818303dd08161028254941f04c41984a0d8032031219bc3370d11282e23c84a694130d642e44a07878612e41fa4a058032031a501c2610575280608e82ba8ddf1bbc01849ff841607ba4fec5070d4927ee29886a48b5716ac14149f987b60f741a8838293ef0894111828293eb144c42d46eb804e1d4437549f38d7a27c616d86888da31b440024721874612b2369c249004e1b4c39047338ebe1cca4f7c2c313db015413447318ece1cc24f5c36d0b0d1a2e16d868a93d3210424e46798bea135c33c49e782aa063a4f2c019017d278e0ae815b057127861d185c493bf006426b80c4828b045c0a248378cc220dc41c49dd939e0d0a4edc259057127661b6858a93af061c37c498184c226024e8c61b13a127561dd84a693a3162432685af02ca27424e9c53b0d51274611e819303ad273e08880f7028927362f586728c1b144c24e460b8c1a182a4abc05112ad1cde3b18736939700ac0148616939311cc34488a1138f13ac10b80fb10ee00ba190c11f0246222218fc32100660c7a4e2c5110abe270e218849a938300ac01682f4937309f413c810100f9227e17c82828cbf197c359889f0cbe21cc3e289b9137f19fc40749bd82f616824ddc2f3117126e632f86b30a7611e435286a10c6a00e44dbc11b09d926d63048684935726ac31a89b386321a8a32fc54310dd183e11a81ae88d3197432f860f08d126c6300881f135f25543cc49ad88e212d424849ab807221cc2a286a49353002c4bd436789da13bc1b3840c934f03ec27846ef8ec61bba4d2c35b0819268e08088b8934305b44cfc2cd04cd267606280c7008602724cdc37b07ad26663028588932f144c4a949958c36254a4c9c6ab0d412646300898f848e19422d9c19d0b65263618e86a893171ad433a49638966258a4c4c083095d261e02780de930b00241e38099095d260e23c86669303012c15d497f82de09aa4bec6ad0c5a1a824bdc2630ccd25e6181828492ef055c2d2497588be0f5a4b9c2590ccd25c6284885692df11c4253496d8aee061c2ea85a292d70b0c34349698baa167a4b3c28510820a0a379c6f3006124d6304893492cb142442d496388e221224b0c0830509256602a895892bf0bdc32686190d452576038827e92b70a7c03b82a492b30db424949579286199a4aac16f0b11254e181869892a318042c3494f80c209aa4a6c45f0ab5252e0b78266929303a42ae4947834216ba4a2c3a30935250e00380090b010d961b2835f07f125060b7858a927f091c326493d8902037a49dc2c30d1924e6094855e926f04c446c49358d5a1a1a499c6ad0d0924c62c08666925f1034278492d88be19421bcc3790b0d0dbe1b783a507b124ae043892985f20a12493c6010d1924960ce85b092470df42c349218d561a1248fc0050e261b463b386d0923b04c419a46f18de200c248dc1ff03f20cd248cc087050d245e22f864a922b01842454913858a099a488c165121f18042c446e38dc6009a367c16f11151b3636786cc921b0184244490b80c209a239fc7630e7d24261ad8423073d18463608610920f013404c489d85de2272482c1ad0b91240e31881ad0b8d2406309868491ff002c1e388fd8b8a172431881ae91f718c432f48f78d0a184c30a88f691f315dc2d146118d0a184430788f7805e23d6177868891e711e427548f1852e050406248ef85d609ea476c3c10b8923ae1c485a291d3069c0ee48e78a121572472c1930505238e14a867491c30a5433948df88e2124246ec3ab0b59236e23986668df3096416a82788db700c436d86f891b3117c2af48d781ba13ca46ac3590799170e2e1866691a70b8434648d181ba0b02305c60b005d233e1758688919b145c34c48cb872a167a45cc60f1171232630d85ac918f186c2d748c58a86230e31b86a091830f0c2e2489f8d46227c35248bf846a00e245ec5d70ce122ee1d185ac91530bac45448b98c2200ba45bc391091d22d609183229167150c01c48b184b20aea383c7670e0d22be17082ba915b09dc2d248ab8a4e13b2454c6b10d11229e30a802e914b0a64339428f851e19ca451c53d095d228623984ec913f151431a8038913b0bb4017489b852619da44cc53b095d225e1d485ac8e2b1d7c38a48958d621a12449c3c3111922461d8849b087616b2447c3c30b911cee3af873a8a37146c1d8849a911b11c425984aa8d8b1b14338488b86f6162a444c471096a12a2443c5a30b4210ac1cc4881889a2202442c639089a00e2441c1a90bbe1722440c239007121fe2bf800c90fb1094105802e90f707b41604879833a16ba43bc4250d0921d60f482bc90e70c6c18c803890e315ec333486f8c6621b635686a090830234045884090d71dec03087a890d30c6c2a286a890cf0154135486581ba13b2431c37b0b0d2186043828490bf0dec243485d833a0a0a42dc0870939216602d848890af0eac24d484d800a05c4426485584be214e130800c90a31aac34446f18de21b9601386d38da61b92366c6cd0009213e002884d804e1b343b186e29097096416a82ba90930f0c253484786f61f82422c3b91087102c1b548418342068c41fc00500621b443b386f0907b1bc4018483b87fa0fec213846c907311ec23e800c906f06a42e4483580ee124a419c1870b45) (q (ReplayFast.packedGroup 6 0x1ab43524b4f8d52195c352422184422d3a5a8c14d04cd2d3e10e832e8e471c543914b4d8ac210cc23146498c920cd25a5c2e104fd2a6e1238a9a923f0eb448f81a496930b341338b4783f20cba5a2c1ab0b952d0e1678b41825e0cc259fc47909d92ac65588012967b08e41914b3b860202341424a57859e295a59cc521074e126a59bc6af0d110dbe009836e966b177c33b4b338a121272598c13100c2028a597c1af0b992cb6186808505092cae239849496530b44394c6d90e512c9e39d83b4964b1ac43504b23811a1272590c6b10d492c7e1898b1d85b60ae252dc2eb04fd0b5616a82b885fb0bf452d48cd8c42233258dc6210a421a6258cc6af0d412c5e21989c2962b104c20a848696272c4419880ed01d21222588c0f301de1222587c4c109512c365278a909617193c1958560961309044fb864c960f186411d4b058d861a224cfc171133d2c0e1818282960314d44374aff84d20b0c4a8868c95fb130c57dc29d0ce92be612381ba924b0eac4924761848e1d8257bc5dd0795213e1be8375109d159622384f0822b05240a18565022a1a9257ac117028d237e25888de95e701dc13d4af1858609fa41fc3af076220fa577c2f105e600ba576c9a715d71a24574c68505c60b94215802e95cf0d641e94ae584160afa571c7db05f21f22570c2bb04120b0256fc8b1057e08c44ff4ac5830e16821a0c6850d12085c562802f085215b42ba834115bb045c0a14ac581fe0404562484d82d6213256dc28d0df12b6608c809895af15f443f4ad5850a08841434ad380320fea568c5990b3610b2567c39115512b36255844b11a92b2e021807a95931afc3444ac780b61b52562c6bb092e15d42b78441084e19c41f6846a9587085c17a4ac18e82118255fc5330a5e00e255ec0550915229e30988a695771184013874490930df43018a508e6712e4424438387061ccc37346298eba18a255cc6050c99065e0cb85ae956f123c55ac35b08460e6a559c4ed15021252558c6df0dcd2abe22e841b0c950e961d2849a955b04bc078855c95570e54554c4710966123a047c03d011d2a9e0b28866954b12dc2484aa388e61242542c47314f104d654281348ebf135c3af4aa188e211cc28e4a9f950e157a54ec4c30ced1d8e26b87629537117c3274a99858a28d254bca1509e12a56222840c95132a242754a938a022a460318488951f11742ad4a8d820e0a121ecc45f129a03b42af401180220f62545ca8109e12a2608e84f0950f04cc542c6e90e192a0e2af84150ab92a0607c804500f5293600883db149a0f7253fc4cd14f129f60878511107929ee01e849c94f30e5424740418082127253bc38f091d271609989c494eb10e424d43718dde0dc441e4a738cfa1eca4e4c6850d1211cc4e489c694e31ec430d87ac80b31bbc41e8a4f0912121c1be83750dc601643684a6f8bb22302536c03d05090dc637183710da129ae527890c94d319f44174a67858a283a52ec4d714b9299626083c30955087e10f82230375298e377883d0dc6293c1be848c94c31bbc379883d0dc6293c1b888590da90dc61b884868e0b0a144fb8705011d297e30d87d494bb17a43384a2f89ae28ba52dc2c514b304ac198441f8c06117420f42cb8596295e031826894ab180c22e864a94a305bc2c649c985de227443b842b09e2294424a49c78d121a144e384ec934f1a24342821708e627244d38613005e03ec08084f1092a294e22389a4934f1a24342821708e627244d38101005e21dc2788a51808a28524d3c21708e6124424a84cb08560e6c017835b134d13ee27d8810949f140427f86e488b713fc22d47598c0e009c3ac4a4d86a20eda525c4b50ce125660b7858b12b209aa524c4b7091d291e27b845b88b6156a522c1650b4d290e2d1859f042a062a164c2c902da099a397c7370e5d2476123891c9483091c3274a3f8ab628f6415845f0fcd28ee0308a3989ea122251bc30910b928d6123832e946711341e54a3180ea125a517c5dd0ce11c1638286f2945b21dc1b5842b0d0910d609986d90e19001621a83b5000a1cf2515c4ff10230df42434809858a252a3dec67d0cf61ef228ec8111456202428e87fc9457143428987fa9023206c4038509102128a6220844b07f9289e22e84590de1289624e80870f01288e03c82e904f5182e305802f14430e5c2d24a1f846608dc0b14a1d835a173250dc44b088e0daa50cc44108dd285e22583d2942b047406f454b8066153a2a3c54b006a151a4c2c39107ed23fe1c383f68ed315f42e2415984b6199c0ac82788ecf001c12e87668eb705543ad476780e21d9613e827b042606323b1c5dd0ced1d8617c832e8ebf17a433b475b840e062a3a8c2f910b91d262be88fe8e5b11ec4c24205844e0812013c72d004d001639680048e4f1cb439346e18e5a1b82018c75100611ba63ad86e88db31d6c36c46d78eb61b5a36ac75f0da91c463af87108e0b1d7c38246ff8ebe1bfa36fc75f0dbd1a063b386808e331d9c3a446fd8ece1bf237ac7630de91c0e3b187188def1d8c38146818eca1a0237ac7610d011bb63b4868080631bdc01846e98dea00c2013c6ed004d1b9e37380268db31ba401340058db2001236bc6d700091b5636a800492af013c4ab4679853a19e24efc29d13bd22be12c88ae920715fc48149058afe2412441c57f1105) (ReplayFast.packedGroup 6 0x338e346868505b61b2a670c5131025337e66a84f099bb09e413f829100f9336e29f8cd999ae101c6364cd789de3356156868c91b7002c2fb839d0afe236a669c59b0af6097c00583990846109c2778451056a0f3c668c5bf02c5333e2c3881e999b13ac239839f073a109c1f0845087d70fac2138398999709645404c2585be3092664c2350645331e08c804b013933160c3828b05012d2e12c8b4a998711cc2b289a509e13306471827e93db27b424a4cbf88e61a2434288a701f604042b284f1134a1252174c02f05ce0ba260bc179182d32f62628a789977238c333427d8cc609f265cc5770b8a17342ea81ae996f15dc2ea817b110d32d6123892c9967060c1404ab1825e04c45584cb18dba004a657cc61096e2e6a656c5cd0b9615dc2ff4cab8aee17542e34c9187863242654c90907f1329e4b188b38a8a22ca652c6ad1909328e049805298e315dc6384b598c6a2d62611c4b3184532862b1848e993f14d458c4c9d849e075a64dc3c700192b261e385cc8c631a144dd8ac884872d1c12181bc8c5f18bc318803899331c443734c9781fe050a64acc61092108360ef81dd041a0952649c57d001932462f085ca991f007c26c80c2991b0efc256456b803e030c05f856b09b105760ae815703b5238e12e825b00190ba6039827a85cf0ba4173802e91c3238447184d70bf5322e25a896e93f71abc4fd4add8aea2b742b64c1589ea3052644c17b0b45321e0bc8278990b1a244dd86849467171c51985c89907180448b4c8180360fda178c66502fa0bc413f4c7f82b607c401b8a1f18fb17342e385d3079531ee31c86a298f319f44034a2198f20bc41798a2098f331cc63bc8a70d1931d615f811b01c131ce332807904fd31c62e988ec98df19842d2839718db1a34635c2e518d30b8c0174c678d121a14632c2e5114d2886330802f114e2882631c67b100d3186238880298bf1ab45c14c5d84f2256c13f4c5b8d7e2e0a62cc6610c6e1aa422585cc976f080c5db4b4783fe2d1a62bc2e303d60ae262ac06d17c5314e133826b0b1603bc20d86e698a305c42c4820304cd313e332847508ee09f40bc800c989b085413f4c4b8a7e31262a08038988f198421584949723061c56285a308562e42622c83106061f62621c217042a0a02620c5dd07f20fd426b801a987f129c25784c1013130f623f802f081213aa479c44911e530ee61c84a908e211f403e4c3980860262500c123140130de33185c90ed230d611b81ae9573091455c4c33912230c617c8966985f167c2d383ff0af600640c5488f8bc2223a616c25f001930ae31c86a8982704646094c29824626da613c5d30b8d309606a82be98470efc2534c219122259a60fc6e316121bba60ec01909b5306e31986a09833048c2b84c178352077260ac5090ab5304e02580de98171a9460586a092eb0dec4ba4421887e10842364c11847218fa607c3d3181b0fec1fe8427073d302e08f8880981300640f04c078032077a31ec237007118ee07c802e86ab18ec01b863c800b0d540024a1d8afe28725e0c44517812e8e2c98ba295b3012c56c48ed91da00e2602c5110935300e1ca84949803186c43c40a38262028a4dcc007030226e25fac16517ea1a325ffc25f0ccd2ff635e868497f711c4333405780ae09aa5fcc00700f52fde365868497eb0b0c1334bf3852209f25f8c187051609e25f7c9ad008622225f6c29d0ced2fae130866697d306bc0ae866697cf05540c6472982ca0b845e742d38e520b4a5f2c8bb07ed2f8e266849097c301dc13f489988f222625efc6eb0dd92f7614884cd00ee28125edc6b106391d760a685888c571d743154bd98c0224825ebc25f05712f5622c86210c952f4e20d8b2897a30bac3464bcf924e16225e6c00900f52f2e0fe820306692f2620e84170ac12f1e0fd824a978b054c0c64bc38c0a1b8a5e0c36107992dce23e866694eb09045b947538646056c16045258db61d4c292443b887629d2432c48110c92efe0c0827e886710cc21d864a92bf257c1974bbd848e0cd25ddc30310c12ee61708926976f07f41974bb582be06ca5d9c6010c8e2ec634682c3065d2ebe0c981da975b037415f4bab80da13725d4c54d09512e9e06e84f0974b0d7c1cd4ba386be2db25d0c9e3035d239617b88e4973f0c2c311869894ef11d453b4b9d80aa24ec1364b9b80ee12425ccc3fd15ce0ffa4edc2e113b52e5e004807c972309f413c810117212e5612c827905bf0b7416f802e9727096c2bd827d04f216842d1810108562e4610b802e8ebb1b6c3ae4b8f85260a5400d42d985b203540814b8988e22e225c6c57b0b492e2e240853d01b213b25c4c4b5091d2e1e12c8af2970b03dc0704b838d121a1417288b897031ac431c83150d452dfe4b18893024202625bec07100f203822b2c4730aca22825bdc45d09fe2d825bcc12f0a0215725bbc10100f52dd63c387ad0f421d443cf4b73848a1bc25b8c35109352d5e34682c3066929ae030813116ae029c53586dd002d2dbe1d588c896db10ac1cd4b6b899a01ea5b4c20f04a92d9e07d80de96cb09ec13f829303192d8e29183070d312d86289855a96bf1abc342484d86fa0dd44264b5d8d1a27be4f78494886f127c21b849c843f066c10f85ae96b705ac13540a3810e028a5acc6ad0d452d5e166817104d92d56284849a96a7))) (q (ReplayFast.packedGroup 6 0x1ee207bc0f7130d35f603a849094bf297c3ec4c7f8aa6193a2dcc0fb130d07c60f8859103621a3449985b918fe2dd407d8d7c99f7205c67bc8250fce28f467b83d696eb13b4278853f134916e60f8868516be24cc3468d270b3606c41b6866508e611e42408d8116ce360c283853f0d36347c6bd85b9073217f44e08d53091601545f9891d944a200a2dcc2c306da0fbc1f985ed07262bbc40b809d16ea0a7c67e8cfb0b7224726c1c6a91ac213ba6c0c1f1126606c463f477390b61dca0fec64f03fa192a48ec7750f1e24743e6486b90d61fba63fc541006600d42cd8591134a13ac332847308f21204354800d0c7e174c2de839902c600b463f41c5838a0d0a05fc29f017d35f64c386669aa71fcc3f688570fb932663328a1f19ad0aae2c585870c0a05ce64c817284fb0be43ec40f1891603c424341f184fa1204239839f1afa003433286611aa633e4019802d03e200d40d8836d0a821aa431f85bd055535f613e8473121212041cf802b01be13bc6be8d7f8a5633e26beccf904fa11cc4848481073e00ac06f84ef0a0e0e741f983ef0d1a11e444a8147138235f403e8273133935f6401849d010603045124d7b80722874006427d84fa00d44d28a889af3022c41f4d77900e35d642d87849ae70be43e648db85f21f3c2b4c85b0ee109f66a5827d0a5226942788d571ae60e7c2b4802b11b535ce6a885630d0915a61cf839d005600b41f783f30bc2261c06f8c13000e1a1434686c30ad20bd40608765854a1d9213ecd4b1aa609f42fb83ef1aa20e7c484802b09e2236e4ab80de8b7324543c0427d99f2352c6a981b10a7e14ec4d284f11aae16e43468aa30d0a225407d83ef09ba1a6c4c38039073617fc46d8667035600b44e081f3052208ec0e6827c8b73347c1cf839d007200ac01685e1170218e44c38257143a16e26b8c67d0f8d35be33e87c29adb069c0b14d6b82ee058a6b4c639035617326b3c6a91ac213aa6b2c18304f1358e12d8ce69a8f351c6618d4f0921358622489a49abf04c418183309abb0c0c3da4d5b89563566021800c9aaf13ac6a784f09aab340c13f4d53926633e26a8ccc31546353e08e8d029a9b0c243e24d4b89d6351c4844d49956a13aa6a3c4eb063e351601a89a48b7307cc11d85b90ccd350e17c87d29a8314a422848d791ae003269fc7f51a7b24343c04d3b863214fc01c4d3990aa199a69bc85d0f3134d656c84ac941714ec505433984b20ce2699c6bd11ed34c63fc87b3121a1e12697c1230a7222fc01c82390b9934b633e87f89a57121c3fa4d278d6223da67fc51310050ce616f827e863f11cc27584ed156a340c67f41b183620ce418f868d055a0b8c1728cc3005e0e4c1c68d269a53219468084ea9a4f3354669c00d174f12045d3431f99a60c7a692c8250c3620aa691c2e712bb09744ae40118fce1e64412880300221e02261c4af094e130c56c4cd588460d6c1cc431f99aa0c7a685c49d100500461d5801099ab342c66a4d118f76216c3b74cdf94d21f2266ac1b119ae13b4275811b134a0c7601b831c8673337c66a83389a030d6c006433999be3444239868d19861a14681833915460fbc55a8d0109d5348664d84aa9a3f0f8468d4d1d8f8219f44114d1b86b20f2a683c29104f533a63f38ce910492cbe2ef8b2e99bf341c48481b119ae337a68cca570eb1345e29f8d1599ae13aa683ccd3121206c466b84eb1a160c7a681c0451a05340634f831e99af11fc240800c87db0fb421383a0952f0f841ac839c836306c454b8cd599aa330a0d8c1b1152e344401c8cd70af6166c4d28cc31a02341a689c4a307953446091811b1141335e0198a9708e6002c0038cc301be340c0158cff07352a5e0d88a9719ae15ec2cd8d110072036c09189a509dd344612f82351a1f07b40b14d0d863600e266bca9703620db44848cd7024600e40f688bf04be3434155c2ab02c534363308cde952f002c0038d0d0cc216441cf890900562a5c2754d0d836234342cd89a51a0e343c0918039117e08c40b186651a0213c2687c4ef019e00e445f823102c619942754d0d8362002c1b6839f121200ac68382ab82ca0aaa685c69f0d09341e6838d098246046c2774d07800e00e445f80df046213c433281629a0b19f43e24d0381f2037a680c0fb0d1933fe1f78490836306c401b8035064a225418e4cfd8186031407e807e90d721ac2454cfb8fee1ec448a878299f329a43e24ced913a1a32674c8571005334e34683390d0918ce29f84ee8bcb207c2c587af056b05bc3cc41b199d206c2155c58b103d06c615a8037006a06c4155861106450aae2f2853f0c6633b466941b1856a002c1cf8909073a00b42ec85f319be19840d888d3032106c601b868d04be0aac0d84ccd8a7e18cc66642b599d20ad2678c293190d3386149827899b733843ff4cd9906220142898818856b336466d82f719e217a42e882b50a0e20ac412882f0c361a6267bc3ab100533d61d587e699e7209c1d587e899e3336466d825f00160bdc1cf8909073a00b42ee85f519be198450988d30d1a064416182ab02c6064c678882b118e2092678c83119df1e7451a87da836306c40b142b599da166c2bd8cdb04be002c1cc8cd3084613bc1aa82b50b7a058a676c57b04be260a675c1630bda06c2674ccd50ac9339e2bf866699b3336c66c8ce58a52) (q (ReplayFast.packedGroup 6 0x165c00842d785ae082c15c4d179a82345a2b3c53f1835095e4178da519c6159c12b85ed19ca2194283852719d1159e6d28ce30d0a1b0c6d04257802216946d2825702f606143428ce30d1a0b940178567001a36761308ad18902199a2b3c47f1b3a10242b38ad084af00442d288d31b4a0d542fe875b1b6605fc0a9868519c61a3436182c305ca095c0178467085a101c6d682f70fae20ac51a87989b671694469818b04261a326d2cda5105d36b612f82c1047636a606d8038975b09845d64da58c22179c6d0c8251b5e34da6cfc47f1b3b13b427580d5081200ba5b5c473092a2dac2474845908a0032174c28d05d1360e33282c09acf2f042574d55891e125403b84dc9a87200c40b851319d13506205800c9a1f102c01c4cf591620afc11881ee99cb15e42bd800c832b06545304ccd86122b8a05fc01f017d1f763f7845f0fb931a6692882e98af0b7c12c8d8e81830ce412c820701812c7e2e885dd07412a5e104823a942708cc11785cc90eb04ac41e46cf85c621d21adc25f03d60b02008c011001211fc1ad835f0cb71a342788a890cce0abc5b34657889e19022f2ccf509350fce3d78a510f310f8640f87e70f321ebc36787f4879f2d9c6aa438b858a1f5a0f8cd430f8106c6346838b18d1030616f82b8802300440f8868d01820b8c62c40c18d1a030400881f11b5206c42838a53174e13c454480d5055e0ac450982e30d0a1aac335866d0d721aec3338dad001a339c0af8355079e14e401c823b047a095c2fa8817105e28f44158d250c9d0f3e171802f013a0f3c1ce807f07e6030c48e43cf8722209441787e71006349446e41c3872631aa060c0c103862a5c00881f103620f842838a5309e22a241e785f30d1a2ba415886570cb6164401c853919d116460d3823a879f16446d483ce87c303042c880111b520db46a485f30bc9030634681f1002206c46d481c30b222a5c1f08c5714a613c406a85f715120b8c017839105b60ac416183f307de0d542fc8ce3000e01fc29485270072069c663823b03a233f40a180c087c32a5c2c8801103e206c45ba80db07c22c7c2f98ab5199a00e431a81ed034e094411d4b1f83e22a5c2c88da903622c7c12f8c4b03da16f415c4b1f802206c46b343e183e200445ba80d501b62a5c12f80070b22070c6d481b10bee0fbc1f983e11416315c29f852b007207b415c82c305c62c7c0178147072201fc060ccc70f5e03046684c5784be315c62c4cd18fea242c3c0459183e200442c88bff152d316627584ed084603540174a97802207c46948a5319a50fae06d82c0838700440f883eb0386176455a8ba70b6516f616181ca838700440f881c3198603742d9c39f0019166e3f3882b125a205a228c44b089e17321cfc57f17fd070e1f5801103e236a41cf839d12122a5c01685e1174e13c454484eb0322070c0068ce507db097c2bf8d0f035a00e20e1c53f07da198c0e143ed801a15fc68785bd1af50fae00881f10b220fac66180dd185a199a1f5c5d303e200442c88cd509e2070e33382af0d1900460e184731b5200441ce85f5079f0db42f24399875616ca0e1c01108e611e40e185e90bc60db434286bb19f5070e2e885dd073900462398da900220e7434682c3038617cc0e5c7af103e0ad413341c3839600442fc81f108e62a5c48483ed090236a40d8800d0732338c1aa8da31a82031c01c89e7039a070c11d43999b5219942408011039607c4006868d058611cc48486610362368416084e50d5218641cc816302ca099c3d74399832616bc41241cb88e600441cf802d152e24241f6839d03e236a42ec85e103221a340e58ce31b461204330800d1b3a14a422841cb88e60e7c0168da9073a17840c88909090207c40d88c59001900461cc81f10b3600441f7847307d6335423c84d908f20f3c6d1848118b62d7c0e5401187320042228cd830cca19842778451056233426c1c6650cc216f42278163056213ba62cc6650cc2360c6d289e318b2343a1ccc481001a07c434684730ba60e642138cd50b9e166c24086650cc206c46d28ce31b46367c29484ef0562058c2df85bd1a81369633286611b420b040b184e50b7a1aa267bc7e7104a2374401401188e636cc1cc842708f20f3c66a859b090207c40088c5b16be368c0e5c5fd06aa350400680c78cca19846d240118902003423c847303e21a3416d8da9090236cc1cc802b00fe33542cd836d018e179c00f81cb15ea004406080830a0e342a0e5c01f08f211cc240807f09de036c0a3809d018211e400840c788e633540f884790d1a0b6c6d48481073200ac03f86650cc206c41b685fd19c6360c6d0814702c607240e580c719ee21aa6d9c1f11b630e4c6364bbd90561f5c5de87989b5f0c0c3eb4dad8b22199a6d5c2590afe05e40d48d0e9b53234c0f84da784fe02f413c4da58072069c6874d8381b615046c14da381b614b42774da1856207b46c186331891367e23c859b0b22347c6ce4d0f9a1e00e26cecd7b193200e22a5c0370a95366e3e488290f3a1d443ed4d9988e6355c66189a51b2f00d46814d958fae2094490c7510f3107c667c892103e1364e3e28d9185f21f5a6c7c27f04f20a5403e4d8d8cca13c4544898683e307c467c4a379ade1f1451b87989b1713245cd4d89982613b26c3c04b0019228e23c88a29b0b04642574d818cfa) (ReplayFast.packedGroup 6 0x2c944e88d4b05571f1440f882b104a205c3fa87d718660be40788a2b050606841554d4b9a96378e5958b9b1b7f01546104c33903e20943fa87d710060dd46194be5937617e40da85f70046352c4e384ed0d62032438d89d104971f143d7824b0fad27462768db30e3e304c5f2895193961a3238fcde313a51c763d78dc70fad092e17c824a8e3736fc6e1471188322542125c2c51b8e092c10d82a8849727445a3824b0f561eb43d487a50f4e28ac4488b131bda0a12125cb471b8e0b141988269055203a40a781e50e3a1c6c38186eb0e221c7c0ba824b0c06161c1be83730fe630cc3f649d192261eac3d687a50f4e27442c54e0390561e6452087d69c031204332844919ae13bc0c083ce9bff0f3c64c84ef089218fa6fec44d08920dac0064dfb92261f5a6fcc035006618fa18ec0350639320626d8c809bef0efc5054df5851605e41404df38c7e1aa26f8c253068537be01a831d0d5126ee4dd8023126718244994525822200e2086c10d0a4922864508b2b0236340a4ddc611137537b604686f09377008c62f89ba9bd7379c3f14ddf8fa6204c3ff80a30ef930866ef88029377008c61085f3137637963e28809903e1ebc3eb88090f3130860118c21157637946f4c50719d1379e40e88570ffd26ee49989bb0cb137960118c210ca71a843298932969f343c2064abb88f214ec55d8567169e18d401c8de38a76047c08d8d3f09e53786242858a9bbf1f5c40b80a30f01376e16289ec9a7f36cc6b3431f863e334623984ed1a061252610c6ad00452fde14880c3039e0a0255dc53b0d411a9e18b85410d4d27461ba8c209223024c0064023804620ba3aac58509151cd602d884c8e4f11cc344868505c22bbc215842504af355c595402384ae008c40f443183f607e413342218b1221342c34023804620920cbc5890b0e05c4668402384ae065c2fc85f707aa244411087550c0206d469287af10561c9c241802280bb124469f8dc28047274421880230f02161c464812d00ba0d44053837f002e1b8637087348e4f34940da89d108622fdc28087f488632aec01080230b0e193432588c9118e0874218846106a21d043a287370dde1c9c1d982490602259a69fca811985274630d8abb0b12161c3258aaf119205c422c802706a21cd439e837f13a20eca55dc61b0b12161c32588c902e2104c55d4cd186fa140e42680270a06216255dc43115751d56110891104ae065c2fb80110eaa338c67c47558eaa1ebc34682c319a12fde69f87ae97cb11e42768db300962d9a4e8c589109a022c3064221904a095c0cb85f904420a5c2fb801917ca2fdc30089d097ef088434682db19f12f960cb882a8d7f12742d683af076221042d74221904a065c35f86cb1bb60b0c12b85f90bee24444158d2500322fdc300821713960bd4017887708562e9c3d7858916d605ac0b887d717ca16bc32584c1044223244018431102e1fd45b1805897ef065c35f8bf69bbb133424746bf904a095c0cb85f709a6376c2fc882b00321afc33e846718d61f126edc1971bba1a344128601032e376c4154be388e62f8a6eec6cb0d11376e12b81970bee134c2fc801917cb186c32584530d7f186c35f8be49223095c0cb85f91bb60bac145868d12221be46824ddb832e376c12b81970bee377435f87549bbb095c0cb85f91bba0b8467c4ddd8d1a18044e5858902ca341412c8cdd000e037456f4ddb8d9633e46ecc2e10d11328e23980dd04c2328a64ec1a71939375e01385038e9e140a4eac9d511c52e6e2668b9a832f065c41746598d1219643464dd584620aea49ec4eb127a13ba6e9c1e90571268e34486851172268c07d8cc316553736003807c9b970a2c0c181d697d7250c5f5419784ae065c6e5881f19f217cc6e684731706196400888d31ba31a341618dcf93da1eba6e6c6430a0e1f9c3fa8ce91116218c29382011b99372e12b881f1b9633e26e6c81708b6181c42f87570a021baa6e5c257032e17cc4328dcb08e6228427589c718b6035455a8659091e2cac469807b096e350a6e5c5f30c861f9c62d88170fea222c43182011b96140427f87589b971f9c42f87f49b931b740094dc7858a0cba651c06d194537160d185ae9b8711cc2474dc185ba060c12c82788027004c1ee4d19852e05041a64c2582d6016249cc259184a00ba231c0270dca1d1441e84631271314e00a81bc97cf19f43df4b9d886216b2563caef0d1929660988bc90ac2104c2c3419b8336189c2d74951883a161a0cbc197190a196433e88d30f891d5623984c5091d1afe1b6895100211a2e37282d314b220f2318c20717cd0b26527812f0ac1087e35f8630832f095c321881f104a1ebc3cc895502de1804008858b173a106c3fa81970fae1b0410f82c90d161f1210fc6070eae1bac031826a832f05bc2c589550836087c0cb86250eaa0c1c5db8d188eab1bbc3aa8c510c0d065e0b7858b06ea25540cb89a118a62b1c1354b9d973a2caa6dfcb2b099a2a0212bc257105d36f60388b2a9b6b20ac40b8a3d0c95095e12b8d04915700d4296836684af095c45380d51b6a18046de85ed104a349441587e70c96117c40b88dd100611e44554dbd9b6a36e26ddc7d7105624fc3cc4db99a4a1e646dbc879104936d6304825719f120d62668473106936ce25783e70951369623980790929368606984ec9a83)))) (q (q (ReplayFast.packedGroup 6 0x277a044ce070bc6141c3dc88030fae138404486ab14ba1c7442b87510f190226355893d0ea21e4c5bc82f90ea2053c0448794927b19e449e8d5390ae1f82696cbb30b0d24f66f582f9029e2de4044ca2b058a09a4133817502d605c404447b99c0e141c401885b0f72126c1d883af12cd178e2f18d2c8e3b0a744e645e38a0e178c3558d530f9a19e438e471f9c0e35cc49e871e9ae7141c48e493d8d7217c449e45e384ca35cc2f1422190b2088270bc0090016098a70ac42908d92c365158e13161a1b92709c6051c2305c42c44dc58c3e37126a3c4731a8d0d0635d83409a5f0f1c6974c698c8631a2480c6c3160a240444e4d479a8e123a707c4731aa90d06263834099eb096467a4d519aa2370a56fc25915bd211666b8844818300b40604d2f8afa34ba65bc00b196d30de0058c3693ab19944ea4e0d88e22e6a6e5c2531b9531a62d48c689a77048c69d4cf184b633c262ac47718a9382e2388c22984f15dc6134caf893232ba666c2a719990aae2bd82aa963314ac58c4c998cc23262689c44b1a2516e615785b881ef044407b4b8582222e120cfc6e50dc620f40cf86cc9c0b14545914c09852e302248dc1f90402246c2ab86509b43169c2d188a70cc215e42bd8da100191cfe28a8403825615720cfc61f033e16ba044c6e30e7e1b341d7808886af187441e408986ae126c288840280033814628800101122982704c3050c4e1a62703c337105938165158c510eb20882612cad909d926d63ed892b0f912506330847f110d2026402878319b2216a3cfc7750d1a03ec17a4775884a185a39acdff0fd5197e35c89b4866f0cdc67c45e38fde1f343d28a670ee90cde02c86ab0bc619cc35283371849178e3088c850cbe016435586710ce61a9417b89b50e060a7426b85e310121f043cf878912820dec3db45e38bc61fca2b3c6a10d4a159c31a87349acf2e4c0c381e103ba093c0d94d3f884a167a5c9c1811725337e162890a938f263c1228ab0927b0a7433947b985f21dc23afc29d0ebd1cd623c84bf0072046c08f8d6709e517ae02280f900f9178e39a87b880b3016467c85eb0bc61aac48086890d4a264c4e3868508fe229c5058c1101f618ca329c0610f0117ae3298cf900b21aac3528993182211242f5465380b233e435586528bd71aac3528685139624f21ccc5e30bd617a469f8c1319be186c53483989c031a244808aee9bf701cc4534d1d9a3a37ec40387eb0ff2206c6ffc3ab12e937ee30d867d0f7623743db4ded8c361f2c46e87ce927b342449e4d89881a00ac6c44da58d7a233a621c2151886369413c4dbb9006183440b4c01903630043c94d9b9b7630046cd4dbb8cfa1e726d9c67d1061321635c8c849b4b011c03e4d9386f61fa26a5c47909da13ac5e084c29a7f35c44184c81846a06ca619c8210c36208a612c6a50d420c7460843998f761e241cc87b69373096c4dc4c139ade20a25fbc67d0f6d24860a9800c8f1f11e43c7471f8e3e1f123c7c4a7178213aa39ac7cd0e3b1d443c746a7862e00e22ccc473138d086e350821b0d4912166fc86a6843723cc608417580c61cd20a7c08b05090326242826880b326ec011824b00b2086c330814f1bf2335c0648e010302326431f40c9804626ec12580591a82086c330814f0c3211fc693870f0056282c27780c901f61a343008dbb0b0606d40ba42ab8c2a05fc2d2414f843611e42398665004626ec12580591a821a840a782ab0bfa248445385990c261a0c38e827f09de0d9c0398421088a3202490c6610b4a060466b42ab8cc21a8435486651a4e061c18e85a50c261a0c38e8366829f008c35482f71376092c02c8d27029e1f141558798829f086c01189bb04961aa417b866100b2349c6a08583036a053c38780c900560c741b3421b9376008c1258059043624825f9cdfb0f5d0aae41587af15321f5a10dc0231376092c02c8d41055637e430c8d270b0606d42f684ed0192340c0ba81870436198c2d28be58c0236d210dcd9304352c9617c87c49417112420642ab804626ec12580590556248238ec68d114e166438e49d19656369445388ad915a1a32490cd271b2a1f1238fc9210fad1c3e453868d0b4a084c17a42ab804613b44dd824b00b20aac38786a88e3b03e413f470f8bda35042c180231a4e03240da81751aaa13640c38cc705ee30a4681821b0b722fdc381c80310c21e0210dcbf304fe0b0c3eb833103cb205c098878082eb1f5c3e282f9029f1f143d787d7058a244c6e38b470552053c10d817503ca1c0c38742ab8046349c4e9871f09da13ac6818d3f1826012c18e8ad9005603ec6728b25081a1a343338bc100161664505826301660a02125c6af163237e412584810d121a945b3871d1821092e35789c680b326ec2fc80230496016435888f50d421a946fc8c11089224f202cc48108f211cc23f86650cc20aac6fc805919ae05e46ff471d889213ba17dc47f0019016640b87c5103e20943d787f50fae200c006871d05fa22440a582fb18a20162155c47308f206d435482f705561f1438e87ae8497008c12586b1138d092e4dd89d11bf217e40da85f709da13ac0648449164a0c7c12582ab84ca0aaa592cdb31826012c0158c3f0776103238ec81f1056209440b87f50fae200c38e89131692224412082fd184927464dd85f9036a17dc0118be504ca) (q (ReplayFast.packedGroup 6 0x1e862048c6a8f370d8427547918b3e1a341c68c6a8d8f2b6427946b5842a0642334c22d03bd197e1c6859e83371b1c2f888a481131ad44f84017802e19a44f98088802f200c00b8c850cd2022400b865f03351e1e432876d9b3e003232fc2e110a1066e32f86690112005c1708cf111a6066c30088290fb620c43ce86e198d224fa0cdc19b0cbe005c334808905c233c43b6800704b2234c4e58d8f02aa276c17b87908cbf066c3348089002e0964170865f12861e1c37047918a261d7a3c3c19b0cbe16043348089002e0b8412c8ce10306367c283854b142220bc4ed8d2505ee1a6232fc6690112005c12c8ad10cd2022400b82e10336096432f86e18dc203546c7818d042a234a3b6c815180220623afcd250d311b8612c8cf5057e00b4014863118ad197e334808905c2096467081830bd233d4469842b084a036c66b84eb001a286c2a7419b8cd202240cd80168bd30b7c01780d519e9154e12c82df172a09ec0c48073005d066e20b82e111a6229c309861501aa24e44578adf03da0c8c091803506cd005e401819b0cd2022400b84170faa20a42a9865f1a49154e40a89971051005e33480890336005c32f84170aa634944184553882e31a200bc0170fad0aae6d8859e802f005c40b424595c207ba00bc6690112066c20b88dd002e09140cd866901121b844cb879d048e1fac49f864f05561e146ba81310aa61cd45e5889c8557091c3278453127e18042f484d71b6230bc2cf85a70426081c1558579175a003200bc19b0cd2022420b80168e6b0bfc1208332802f005c4cb87b28dc3197c4188cd9188a1a6200bc8dd002d029e22f80a6802f19a4044819b048a005c20b89970ebe1faa053ca750c9d005e20b86e1121a245427f813100c206d42c18649002e029a370c9970f09005e00b86e1070119261d785ac8ad3150418d86a4848b066c33480890fe6091432487cd0fde265c2b446498c3615a620b87f88ab3054c0d944178d56319a122c65f0fed066e3b6855903361eb43d387a50f521e843d587b10f6629c4289878683371db42ac819b104620743e98cdb1866254a0cdc8e10eda156412287d50f9e1f6c3e887d914be144c20b878b16f61a644aa86051526144c24d83b10dca15a40cd883c8ad3042c3064417848a1f3c3ea876d0fb21f442ac87db0a2637b43dc856885931404096855c848b23843b68559048a20043fe8807100a186c20b845f122e180c302864f0482118c28c8517107a0b2453a44638f36157a20bc76d048a20144008559100e186c470841710f21e4220bc7fd100e1f7c20b88051002186c231812f0a020b3c2b087b90eee192447a44638ffa201c28b8519100a200430d8a5514ea193c32685570c0a289c1828332882f20144008995100d09164708559082e1cd440a82450f2e05bc414851316f22dec23186230c421624302887488c7091c2898b630d32193c49f83050c0a289a122c8151052144c5bc846308be2dec2af812b0f36188c31086f1048a1814496479b8d320cac3274463902a1f943dc84630efd1cd640b841711c2156433480890e6a257c15384e10f3a1e6c28885151316187c340498b848e255432786010aae2d5a3cdcb790f36187c30e89551092384c43ac6450dca21d42af479b96f2255452a860517bd1cd647084170ab21e6c4af87348f37238420b85590f721e6c4afc5130c361e1e5bc878691eb192c2a9890c8f371e14231c0871661105e47085590eda118c3cd881919b22de44188c4512aa2edc3ac8417083a2d82231c76d0ab2238440c8cd916f2118c679849a88c71db42ac8cd9104e20c4704881907aa311434c86250f721e0c0988a0f15060b3423148e18eda15643f687f30fde1fe43fb861b0a26254c3e64559903e15643d7489d8e7e289c02fc05f0911156635586850c021db43eb881710061fd44158559104920b6430885b05ee27f22acc6ab105a227447088f50ab21a241618bbc91c323d439f88e1059a0b3c5848a2691eb263c3cc48e192be091c3cc489d8d56227427f85010d120b0c47087e6905b20b442b48e18cf2257c12282410f02283c3728a7d123922766ff8d3d0cf21f9a416c50711ba18644c947b989ae17d45f6478789360ec45bd8e0916c61bbc55c86e28edb19a404487518d722e0a2f2cb490dc5178e0ba8266869735fc19b429b83c2077411481b2811320b4044834b05350e6642d877c869736943d7429b904a1f14044834b18f20e64044829b0696366c6d9439981120a6c1a58a730bc60a4c19b854b0732061c5c981b303b22da412a82790422198c56245e381120cdc14d834b1b6634742f1867d136a1e121a5c29b066e141c3558803069638042f288e10fae216c3a8876a8bcb0a4c33985f50bc90d2e3d087510f0e216c3b6867910ae1e8a14dcc850f5d0a6659d82830936068441f4089905a381c6bf8088828b17d43384089904a381c0448cf90a0e0514401829b1316135c2f241458d6a150429f826511ea051401c8bfd1a661ad418a86a3045a0d2c1a48299113a0bb40c8842519321ede278895716cd1c7e35986350d45022670385070e3e02243e387b50f721edc4ca87c88f6f1f1c28384e10d2214fc2a086ab007208643dd88570f6e19e43c48879093a187449ec08d0d031a0441e47b98a0e3442044c08914d1178e26b80190bea28a42a78121022e) (ReplayFast.packedGroup 6 0x201c2a58953002e17740cd8ad70b6e19840a4850718d62e9c43b866b0956024c47044a3829214a400b819b0cc62b5c06e803912a61aec635827390ee2e9a040c017033615dc2bf857d0cc619840a487f90ce2112c00680390a9e037425284a312a6014c33b82c304e60404040829d039519c600b819b0afe15f433181490ce200dc00680dd100f0c8c12247f9802e066c2bf857d0292149c29484d1079619c633888bf100e172a338c6710072172c006822f11a119c632b82331369134626886bb0ce1196e019800d04c209120cdc9f30ea2066a17dc44b089e17120cdc149002e066c6ce82fb0016097c673898309ca220c01981230c820fac57b87f885f7367417d80170336052432d80330a5a19044908b2f0ba2177449cc3a311c924860cd865b002e3674006839d06c22a22472c4c30fe91d4e24d88048cb7005c0a48d9d0cce1d4c00680391242153c64d8d2f1426196c15e88e518d5196e00b8d9d09ce196c1b5842b163d248635d868918d616e4472c40909e11d4e0068753121a1aec1b086890b7213c2441c03903da0b0417182390bba0f2c50e47538a9e326c4864245848a0b02228c22f0466171a0cdc149002e00dc228844b089e17142ef8be9006e00d43328cd709ca1d4a0a4c19b029122063ff88610ef905263a881488ca70eb436641918ca61eba0a4c9f302920644421c037006a0c8a3b6c1eb057d0b8e48688bf1102171a0c8c2e30292005c6ce81910016097c4c188070eda177c2e885dd079635ec2e680db02b60afc17083e08edb052400b88070eda171a403c2390c811db647281488323367417d8667056613b20a4c7510321026e04d814902491ad627584ed01b624341b0800c832327cc0c844c3902e20ac49c881e88470f144214191802e064423c886509da2b5c333825f1936130a0c8c0171282064400b84230bba1b240c9882f1b5e0a0a2b3c6191b69108e0c8842309d300dc01a847f1a1e13aa211c01703222194211800d09d20b84678898a89d313a42ef83e089d31b240d485bd13c50e762e485c5046e19020c8c19105c7250400b422d877a30da0c8c22d0846005c432839d0bba2484332847f001a0fac32085fb19320ae417189db03210fae2e381ad02b60fac01c439d802e2194116842308de159c332847f07960e7400687f90c821db42fd8c9909d221d44ed86b48ff317346bd815b07d5159e333825907c108b600b8941002e220c2ef88651242199423f800d0352171c30c864100661db42fd8c99045a36ac06a82b91ad605942b3802f058610444048a0f0ff226544038d31132e1e9c4a78776941f1f3c3e887db13ea1dc2403c8070ff31fb43f789970ff1201e403899590361ff45dd877a900f26544038d5f0eed265628089971aee1454288855514ea0cd2490c66709d613b449088549107005c441894190ca2b5a441c883002d24e64ba87e69107177c432888308fe13ac276892186c2036c486c5c90c7a1712441c3cb11060032211c0170aee1744211847912f2199c130800d193617242e2890d186e06ac22486408eb711fc0058d2886cf15dc1e58367110d108e00b85d10aee108c01a80370d921e443ad83c118e2110c4908c4110ca0e4c4ca8c6b13c524860d48d148f23112422285c48eb72194275847f12422502364c5c7089a1722362c75b18ca167a211c017084617442bb82ab8696035445382aa8847005c2e8857710ca0d2c06a88a70b42167c3c88d1b06cf24842e4434b89de0d9c2118d3e866f15dc65b8865001a367c30a8790802f0d2c00b852b066d17be27980dd0566339433345678bea0a74603434b802e0d2c293833783360cda1a5c0170696005c2b386c913e1159e00b856709a224e42f786c49273005c49c86bb1bb127f6204842c818f00cc01b8cd702f6031a49cc567002e27f449c80170ace1aec34286790c0236e441187b312aa1e724fec4d10d761a241728c6b08ce2b724dac8d10019265642283890019234613088d08eb7168c521875b17ad159e00b856706951e563ff87e3103a24943ca45678ace316c00b498b84b222c415c80d501ba18c46c7476d8bf6360c27645fb90ca07b40f4876c8acf005c1a585670a0e24e400b86bb123a135626a8afb0bf619c249cc0170f6f1aec63345678336005a25fc3130b3e109401743138b4608542cf419b8d761a2434289f105ca31ac21488770ae215b46d184d50285005e00b80fb0a76066c3598abb0ace19c2176c3130d49066e00b80fb0a760cdc29d86ab13261a942b48c111102112448640fb897e03ec176819b146e20ba176c017097e0cdc29e80fb08f224e435e8bfd0d120bb43ba87b6927334cc07d44bf93e603ea1b4c1b303bd03ee25f8c85002e24e419b8539097e1ae423c86890d0a270445c80fb09e21034004800b06d2098c4c149798af62ffa4a9cdd5057d24e63a884be921b11e426184f290a3064c0b281da8d8f11e425384a917821b1a3f9c29d15391ed63da8d6f132a35c23dac67d0f6912fe428882f0fe612fc00b4851802e214448689378a0e1f34417490d88f2309425448f587f60d7c60648e18fae229640b882b0fce24dc3c0485190a222766dc882e90a3214441748758d1a10b46354851802e0a7454e85f50f1e1fce28387cc8fd725e43eb44bf897e352a3eaca3f102d1f3669287a592a61f5a32dc65b0d1a))) (q (q (ReplayFast.packedGroup 6 0x2cac29d82390a5611cc24784dd00da0c7c006857915ce199a18fc0670a56286429d823908e625e418f8a53071e334a18fc4731656123c26e807500da18b4006406780ce1504013831f07a2330a2d9c6850d121c9c2cdc9cb15850f464ab835f96ce254450a431f80ce14ac29d823908e604640b0427d842e1dd20b0cd550f8a1ebc6ed87d682331ac44e440e984d21eba033c239004e34ec08c8663189605841af858103da0ae4161815f174a10445d1853b0a5614fc2838473090613844ed8ae9112a1a6c6d6823d0f5e200c3eb8267066a09a402a8a7b01d2124426e809f00ce1c0437f86d90e9605c42828a71104105860138119047234ec295853b08e62cac247805509ba02f405d81610d461a1430c8be482c31ac46aa86630bee1ebc134826b0586059434682b90c02058414d8ab2823334ec08c8cc301aa294c5d3836d08e6199c61681b104af18046674119804e14ec29f83d10a5608e423986671656370c5f584dd185a01d4625836b09ce1024367802e804f0464013853b04fa095c2bb84730cce13ac2768d610e9e013c6688c9b1b0909f608c802704ae274c2bb84730cce14ec27584ed0b6a228408d804f0072350451b411984fa009c29d847309d613b455a8cd11716046456b88a309520f1c00684b708e6199c12d866884fb009c13e853b08e60c7c31b886515ae13b435a80db07d50c7e29d819b08e621a4568803884fb009c29d847309d613b455a825704fa16ec6c2831e84fb14ec13e425788e614ec27684eb0336219406d8d0f0b65009e01385690f1a15dc12b80270b3608e42398d2709d61d1c3c889a48f1b009c2b48239004e166c23984eb156a355423984eb156a13b44be85990d622cac668879f008a00d4016840d001615f44bd425784ae350423985770cce009c2cd823909d613b402788a10d521d3c006856915cd1d3e0058157141610942d2474788e613b46aa8cd1019e1c3a2dac47309d600dc01989a519a1095e0a8802704ae15a6357859884fb22843544257847211cc01384eb156a3554276859b0b322cac358831f114201143cf80350d5200b42da89a90819009e01381518d5a268a013c98b02a2009a0f1c6390356171c2b485ca82a314fc2a088070aee2aec1c78920804f312c11c852b0b36354426e853f04ae15f41e5898b0a82201c283848309c218e40068b810b9600ec036819303562cac1b6839b16da104434682c30f8a200c441802704fa0a0a013c78d129a117c1ee83a507b2157c28287470e9e271c366802703c608040a849c78ca2271c3eb478d8f961d843c64883913e1f4212bc98b0a8214fc2cd847312422434441835904ad262e29f8541131600e24dac4250d19262e29f8541100e14ac2cd8239131615f42bb89b51a8e00345d58b2a931714fc2a088070a56166c11c84731aa2199c50d8d690bfe2b9c0068047009e262a573c009071e35541314a1b88e6344c1ac836104ad21d60388a1a884715f421180388b37317c2cd45bf8afa0dac27885bf056e08ea2cdc4730b3621d42bb897908e6199c130819b09da345c6d448758b3611cc6a488750b3611cc43285b290ff21fc33348758b36066c239857d084600e43d0c0db09d9166e2cd857708e6199c13082390a56150429f8807143200341c78b2b091e137403a862d914e1a343d088748b3714fc31682390bfe166c68f89b51ad2312a2cdc5410a7e00e411c85410a7e201c29584730b36003406e898b1756123a2cdc2390a5611cc18c862d0bfe06ac31c8a190afa35a41b084f10cce21d415b8601047608f42cd4a5d8fb21f4449687ca8c5b11cc316885314ba3522429c577071e25e4429866694bb18b429f854114a60fac52e4ad189d6219451b41238afa048a4d9c4730aee25e418986671b3e214a316c62d033611cc27684eb10ca036c68789b3146f1e442bf8d1693670fac006462d8a7e150451b862d0d5a26ca55dc52b0a8214fc11c85770626168c4868e0f0316312c44281ab195528de51b8ab98d6227c251bcdc3047214ac26e853f0a820fac2958473092a01b451b8a190d3600e4006857d1106171c43a81ab0c022ace41587d7153b205c3f38a7d996a1e62539c817129a1f9a538c7e3129a204a52fcd8909d5248629f85411241297668d8ba71926243251fc07115ad28de4d98639189526ce4d980389437096419c82dd040e0afa3bec1310ef9269e4db86a88ff318dc6f745698afa0f2a11cc2390d56269a11cc56904721fe462545698d5608e40cd89410ad200e204dc0db0135284e573883a8cd311cc55942398d5608e231ec0390c7a19a211cc2390a7e1662508c4cf15f5283e1498dc0847308e44d1863f18921a824dacba3002108e611c86a30632269a11cc239099e26565768dc2847308cc11c8995132f11cc393868915da2ddc24a499591a2269a0a2c4cb0289262e2398b751655250629f88c292430f2c48648838f220d844864149810205243558568900f002c01c83cb0c7228723fcc3190ec71aac63d4751852a1d8a1f5c57f04be00e4439863907d519c60d58a42829302040a4853f002e1aac01c85dd863231ea251c639001a0ef43b44149802e02040cd81490071066e18c8c2a829318dc4c941238c6e0f142e24081802e05240cd857d0afe020406d81230cb502063a889f3002e02040cd84a315ae03742bf86630292) (ReplayFast.packedGroup 6 0x335c25184130cce0f8c1ef8047009a0a0c06188db1a21074628387f5102e1ebc10c88030fae207c3e28bf31526126c162816b02e228ac37186e505fa09a441e805b0ca5013e008804f0632031c2a0853f0ba60fac25182610bf5013e01385070a7618e4008804f0fea200c3d7881f09360e8c0e8879903d317845a241d182de37844bf404f8a0e14ec18c86390022150429f804f07d6128c468822f0b960e8c24d8802809f004431c8319004e34ac1b6804f018e17840b080dd0b7a254a027c0c70cc6098412f800d077a07a42e684e7081208bc63582bc802314ec2838ce90a7e14ec2a0880719ae18e400881d1009e1a7c11a81d30baa15dc3448cad0cce16e41e5836109e1074e344859b0d09074631c853f0a76150440381e303a215dc2e28d1b1485074629d853f03c6034e01383e0809f14fc29d8541100e335c00880d31a8215dc38786670056098c004804f125d034e29f853b0a82201c66b86390022009c2ff81ab068a07440d5866715ae15f434689c1081a13c406982f5049a2a5a0e8c5ff035618e4283860113962bd40e8823b041607ca0e8c5ff09b208f40e881d3133a229452e43458cc617341e58361001213c42dd8d8c802314ec28380110c7233a2008c53b0a0e004467440c78cca139443d8cd68023004418c853f0a76031c00488d1079608bc2e540c78a7e14ec2a088070022078c18c8027001a2b5c3b48d1b0d8a0f82008c5410a7e14ec008880704be17dc2fe80c710e1004650c853b0a0e335c1a2801118da10b44fe84e7001a09844a982c304c203a402a80530106342a1a2c3190d461a0c1a280dd14050d1618c86a30d06335c013800d0692229c1a285f7005a1b3c10887470742139c2df4349863214ec28389cb01aa163c27882bd06c208bc2e68ce8868b180429d802709b20c642a08507114e00bc2ff85f70eea10ac56b816106d602742df83a3047a07440e98cfd0ea619443ee834508be1dcc3ef43458fc2204c1bd886a82a3047c35440b7869202dc1a2402782a2009a1f8c4cd15a50d6e0d582398032076a107c5d9137505fe18c835a81bf17b464440bb997e083a013c0270a5615a2013c02704720e5405d817f01be0e441f8459984ba09ea1f8cd9908e613b42758d4507a108e606f80bb0ce1037e0138669072a05fc6cc80bb047211cc2768599154613ac2da8be307e20fbc4d2879f006a00a406f80070d6a0a840d987c5041a365235ac66908e602ec27589a502fe16643fc43138ba615dc1894669804e02ec0ec42dd852e28320ecc4731bba19a20bfc0bb0e36076401383950d6a219412c847309d613b459580db0ed600b416e874702fe2d3a3b5c63b084a1e1c3a7c18117191d2e45388d28e370764013871b07220e1c1b68259017611cc2cc88d309d62e6c62c8601081a046461180550b0e377a3a3c3191ba51c6e05d81d90ce3009c41a8599155236fc59541d98176076401383950ce105fe01b8027072a3394422831302fe07ac12f8cea8d6b009c1ca85d3136519c623984ed10ca03545b542578636036c57041d9817611cc013886509da03545b5836d03b231ac12b868c8bf715dc33344138ba623e46138153082502ee01380bb072a349c595805508e629e4266853b1841104e2e98577184e19c463843d1958e272c30b8987023104a60948a268177009c05d869b041f1c9c3428689017a085c30b41e995ae07c205dc5410a7e00e401381e9017609746de80710722330c069802f02332b1c5778c4c817702ec2a080271aa204641c38cc307de0f7c006890507a10466239802703d202ec08c853b1bc5082620c84130ab507c61de836a83d302ec013847303d231542fd836d07223664661849101a60fbc1f8802f0a7608e408c82a10f5e200c0f885870c021a3434282c3041e084c104869f129608ec0f0819312321daa0f8c1f1110117ee004853f08e62cac6ab840d084a04641afc9c10d1907a605d854103d20d7c66145bb96ce25420f4c02716562dac080895083b300ac1c88b6a8177150429f80bb0071058656b8666817702ec29d8027112a234c3468c6b05ca0e445b58b2b18aa36fa07cc5e103b102ee18c853b004e11cc4e580bb1736096445489db03d200bc3338dbf188d02ee2a0853f004e02ec05e840d18d62e9c18f800c817b11cc1c884250e3613c205dc009070e2daa033c3d9153d009e033856902a2009c239806709d62f0427685fb00ce166411c80f908e6019c27580270176016405e86b51ac2269401a898c82bf229c017868d0426168205ecab502c102ee033823901f211cc27684eb004e219406a80db1a1e30b43168747055a199c3468ba3114e35545958dc30bee1604540815f017a02ec10685ba8e8f0ae46358407007118b6158887d0d19166635885988bf71e3c25784b715b103e607c847300ce13ac01b89a50066334431a846f86321aa207cc03708de11cc03384eb134a00cc276802704722cac6e18cd101f2011418c85fb13b601ec25b80bd01761d1c31688a719ca00342d2859f02f617f23a3c319006600dc2fb86a90c7a16ea37fc12b14e91ad62398b2b091e355c26e807500da339425f406782a2019a2ddc82510061f9c4928798863f097c01c81ed10e60ae2033c53b0a56009c033836d19f5019e18f847300ce2cac6ab853f0b76002c2bd840d0cce10944bb45bb80ce)) (q (ReplayFast.packedGroup 6 0x198400886a90c6e1a9400a8027009e0d9c6a0803901b6196c16082bb02aa1a0c2d2404f80221aa431b80c708fe0f2c24086650cc218644be8027002a00e406d865b09de22bc16082bb02961004206815b05860b9420885c9013617fc04f81b5009e1fdc40c880510421fa43d8837b04d2099c69580f100b605c452786e30dba0dbc366404f8fea1f5c082881701ee0084280804e81ef03dc3ff87e308be029c28883a7087903de3f380cd92ea029c1d38802818f004435480150f42016631b8038809f34ac02787f71b262082027cd2b009e04143fa87d70faa01640938557024a2c2c4b040598ac21cd422f8a2715261e8a027c7ef108e204a00ac011004e005400b8639132500560088263002900ee4848421045630741fa401580760054008804f04361ac402c8479006e205c3e288250fae0be442e879905060a140c98083113212a40f984ed079a13041f4878103ca299c19987af047a076c0c3817912ae0032027c01508f200ec01980370022009c6158639170208d41078a5f09da22642548d0307460f0c26f88e50aee32ac3338cbb01ee02fa01dc03b0022098c00a847910ca013c4bc800d1b3e00b430a8c6c809f0c644e98619006e004423c8865033600cc2d683a31132129c61f80990bee02c405988790c7a1e6200ac015100500ee008819b104900560088263002a00443eb83151641005600a82990076004402c83270f8a013c0b28bf3030e3652027c037002236844d284eb0cc2199466b8c990d5208d41188162807705a400a829904321a4427080c70076209c3e3889f019a058424d403b89c2086400a81690532004402c8691018e00ec07c804f0a2a144401886ed019b144417c8c3100060332027c4e10d22086424c8015009d03e63e1881d14560be4495889f050a1dfc0c9808d0116033424d80d308b20e9c21c8a410c9e1f943cb823d00320a440ef40d383ee20f2063c8150f7e034c24d849f1122043201dc0f9029e031c2888515006220f4376819700761eaa0cbc2cb1226246c53081a1113d031e24c804f8936013c063414f8f7e204c3d480d305960be42d681970c8e371a07cc8150f861eb417c889f16760b2c0a780cd01f2126a01dc2f900750a6614c82a704321a4427088170a2a14443404299802a004423786190432127424d88251676251c6bc42638c6a21b2121c649186108ae2108ca882c30ebc1d889e8802b2e043eb8639002230ac11a819b041e05a44be8817002a058201dca2b03ed00562888515006e126431c823503c60bdc10c84e1002a00ec06641f79626090a066c5110a2a2c4c374883d0dde1c24066822b050607dc49582510dc507de163832f03ee0aa2128c6e90e02009427f848906e201940a68912848729d437282c7065d08ae3e387c114561b9448d8998802b00dc24c8639046a0bdc2d4821900662b5c00685cd0296201c1d183d5093e022c0438b13006220f437987170dbe005414181a50486293c1b8420f8afa07cc2e64161902e05a424c8011185608d417b8b8112fa18e40cd8037041e002401d81e30c7220ac24d83a3093a02345bc85a904321f1414180f9103e28ac0b087e7035a07a422c84391c05083e61582350c722b5c4a285cc83e711fc3cd41e38aee31f20e8c24718a500460088c4a81f30b145a48a9916a2247c53040d3809e2052063c7c30f76126c24e83b11279014e1638a26802314ec40180110c2220ac00880530a0e08640b48d27093a126c40b8825103e224451580c70a02252424440539702004629f8027002218d402980170e3e1acc2eb8235045622f42e5846907ca23ea029c0110a76014c4dd80d301f2074401387ed0f761f3c4008ca50f4e0b1417c890b10ba1ddc3cc801912260a0c128885083a3014c07c82190a0e1f5c41287c5093a0be4045829881f3317c00840d38a7637a4029c0110a8214fc02985cf0aee0b8c5ac4053802232940088053041e034c6f2890304a206ac0e8835b054203e20e8c63513ce063c11d82150d3e1972069c31916b1014e29d80110a7e034c2ed81e2802320ac0b480270022052400b853b0a0e205c40187d700a607443a88a2483a31f143eb87af03a21e6466f87b90f01014e29d8027002e14fc3f380530f32091c5ec892c83a3091c162832f05ee1d8a0b4c0270fe9014e2ef81e2802314ec401801102d2160c0298265004e086428387f5102e1f5c412849d0936215c5bc83b1075e216c046808b107a1bf43988065091608241c041ad893a022c046885b093620f437986fd0e7601941da8b71091505a629d8803004e141c02982190fea126c24e882b102e1f5c412881f16f2224451580c7875e0234045819f107e18140b4858880a700440638639004e14ec10c85410a0e1fd4415881710061f5c3e28b79093612741d18083143a335c17c891d011a0a0c0c985cd0cc62b5c2bb806b103e014c51583d1005a05843f381e90f320634578876082c3222c1d38b470de1042e22f83a7125a1bfc2af40c786320964063804d915e03740b040118a76200c02680110a0e126c3eb88250f8a013e1d883af186101363d780270a0e14ec00887f5102e200c3eb88251526126c24e83b10a76200c01387f5054e086434884e10dea1bb4018873f021613fc2f24011809e18e400880270a76150429f850703a2174c6138577032606ac0d6890d053e) (ReplayFast.packedGroup 6 0x2c4c24e849b011a0e8c14186f3009e1c543cc81a503d2053444587e6802f005c058c00119f1005e00086cb0a0e1a2417086cb0d120b0c05887f5103e1ebc00b82668137026c0008d510b66158c365409b9056026c23980b30e4e2bac3448dc3165631ac2648877151502ce2398507000232841b680b1905e1e94417881f0fae0c0c696409b88e60004365809b0e4e2bac34489ef0f61026e00086cb08e602ec3938aeb19c61a246e18b2b0c020b0c635805510ee2a242788ba7055e0ac454084b70a96108c006857f004e05940b181a90f5e2a743c5816f103d009e13687ae802b06242d04001802a026c01380010a5602c4059824b160200e2059c09b004e00e4000852b0d4a2c642248633055a1a22058c09b004e250401c409b800214ac352811b1a1221dc455404f848e066409a8332804f009c027407f8c721a82027c0010a562c6413186390495009e00a80010a560c64352401782ea09a200ac6af000100466288a931456034c70286f08003009c000801700221aac35288c3002a046c02785d10aee0d2a027c015004e000400b80110d56013c3524015804e000400b80110d56230c00a8038809f25f4342868904fa3422000c04f1a4e01fc0008011013623cc18e89d28137013c03f8001002200d423c80b30136219461f409b8002004423c807f009e02cc44c801512f2026c05880931a2d02ce23c844d088a17bc4e9409b879218dc65c404f813601fc000801110de00d400a804f11e6086c5ed89d2809f026c03f8035000211e4008804f01620efc5f58c3e8163009c26f86c6809f01fc000804f098237da027c07f0002013c17b80b112c22262058c027002221bc49c404f80fe0004008886f013617dc0278479002a274c30c844d104a16bc44c84a710f2064c05880b3041a1e6204dc001002201fc1e4889912821ac401a87f90136219404c409b88f20f2444c809301f2026a066c095161d01fe0088001002a00e403f8479136d01fe00a800113a600445a9863f0d4a1ac408284790072009c0918a5f09da2264254852501b2033c1d183c30b82326c26f816100fe02fc06688e482c3096c4c14123802a00044e9801116a618fc35286b1020a00e41e388a301061f1449487d6820b004400a80010072036c59f40fd8bc6121a02cc15b035d00ee2ac8c08803f1b9c37186d50076022c56a40018002007c308882a803f200c00a801f002200043588643090a00e421788250d4a0bdc35886a10c3219244b3404f8d620bb2001c20703dd000600f802700061fd440b88030fae20ac4128ca50f5e2a4c0698c5f0f8a24cc44f8929103e068c0004003803e009c3fa881710061f5c4128e0501a601643e282f9048624ac1418c3113ee2c4c027800304a1034e1d88c0480b30a9c41287d7102e1a442708059018f068c17f828280b33814340401f802a004400f86b10d4a230c3534053944e193a00fc01112fa20ac00f87d680771bbc366808b086d007e00f803b002200544be87f9007205a406982f9113e064c02c861901fa031c40b889f020a014a07ec105019a03f444f80539626014a07ec7a915321e4a069c01f0f8901660f1847f00b1031e2bb85d5158a031c1a540cd8aee17541a580cf114e0d7c0af40c7819e229a02cc011134d00ee008897d1056009c00f80110ff225f400a803b0fea00e4082881710061f143eb881f05f228ac14187031626064c02780cd0fce014c00c85e105220832029c7d705f21e647018a350332014a027c2f913ee10ec069403b804e00443fc801500761ebc3e287d7058a072c2f087d7164a1f143818bf31b8e0a0c00c8165047a2eba01dc7d70072041459287f5102e1f5c3d788030f8a130c40f87e71b8e0e9c515824101a5007e008897d002a009c02782f7063600ec63385770d3a00e4638842f00b2048c14f801f018e20144308782803f007c26c899d028e03f4432809d0ad5048e013825905c225cc23f8cd70302221c5a582791a820a946fd85a4818f1fd4063881710061e643d78a9d16262cec1418bb703320652063c29f003e13643e78861050a1dc40418c8f133a33f4034814680b3175419b403b809e0c6c00a8059002225f44158123002225f4027831b018e00ec01380150fea065c40f826505ee0a9c686842f102e1f5c3cc8a55162624fc3028160832f048c008897d009e0c6c063803b004e0bdc3fa8803102e1ebc7028a9303961f5c3cc8e0305060b340cc8a26824700444be81231055058634582d3047e0cba091c81f02460994008897d009e0c6c063803b004e0bdc3fa82a7102e1f5c3cc8b13146a28ac1698605029f2d1c2c44123802225f4027831b018e00ec01380150fea207c17b8d0d085e200c0e587d70f321ebc5898b3b059a21244fb86f08077005400880270bc200e44768123078203dc330803b11ad031e027831b002a0164063410d95620f7207cc25f09d20032063c027002225f40638015009e0c6c01c8865024600342bf89390b8903de2bf81a90d91031e008897d0bfe009c063866108fe120400681a912721732063c0150022013c27680dd0566343404dc4e910fd013e00886a90c6e031c330804f0136174c155409b809e031c240847f0cca0044354897d002a016406d865b04ae22bc16082bb04aa05540ad82c305ca026c07b8239039503de2f081ca809f031c240847f0cca))))) (q (q (q (ReplayFast.packedGroup 6 0x153a011c019052e0244061806b00ee062409a800d11e202bc1de80b7000203ec61e802303060a6a05bc09100320a5c061806b00ee062409a800d05ba04dc1dc8039016e03e618a830f19f102de00c82970122030c0358077031204d400682dd026e0ee401c824f05d602dc3588b8502d102be00c82970122030c0358077031204d400682eb11e202a401781831b962b6c1298c090bc206cc11b82350d5233e2054c38507f60fdc2f984651c2a1a32048c0af015238340498095031204d400683bb08f630fc057809101f217d40ca80a91c1a06240498135001a0eec45482eb012a00640cc80390a9a093c3618d18833300dc22081b307ee372c1c2802e832f0254049829708f600340bc8c9d15b60c920c4c29700e604f450240d9989e2e6a054c0af052e00640c4899d013a02a406c41958002008a0c4c11f198e22a40b4c8af19f105862148bd0826b05e412d82eb19b903e604880af052e006407c8035012a04dc6b38bdd026a002c6074135815e0a5c07c8137140a01cc04a8091003200d45cc829b030609dc01784290d1903e6057829702c204d407c8039077e05a207cc0af026a024414b8019049e30240ef817901f2024c1dd800c82c302440578297003201dc0358073015206246ac816107f60eec04e4189801605e45c988e9007202741df8c0c82c335641c282e7005e094c0b04091815e0a5c00c85e1182e058c0488039078204d41fe83fb00ee01ac6ac8443071223d4460809c8123178414b8019182e02bc048811f026e003450283bd00e60ff41fd842702eb0b9c6f8802e82d3036404e41638356093c0ef410588ca0fe2057c105052e02b426080af05d61ac41a383170b320272082c0ad020905861b4814d806e00cc12781df117e0d0a09ac297003228141fe83fb027a109c096c2e7196600ba07cc1b3006e00cc07c4105820a048e12c8cf8820b0a5c47740f987a6002404e40d984ba23ba069c5770ba6167a067c685085215d205ec443089e15ca05dc6bb0d09026e12c827b172a01e410a802e80cf053410e81f9034a1c8c12440538d121954346404f834a1c4c38b86d1006214441d6849a809b2c4413440179056013400b890100a6005c026850700ce02ec0278d0513ae1f9c3cc809b1a4a36da05dc04f0a0e019c0008d05173e1fd440b87af0fce026c692875f061a2a4c67186010c9619342188a268137141c00085770ba6026c2a588030cae278424d409b8002026a033c8f7064e000403382eb105e341412c868d114e185430980d50bd20ba4425833b1371019e1ea882f1a0a2e7c3fa88170f5e28f4539845b0abe1404059806719c618843008a870de219440fd890a816704245464053809a005c027850700a63494000881700ce1f9c4128a850d7e12cc401406788be192c682860119c5014e283857700a611cc17589d10d1a0e5c1c78a53198616744538d23001a2a2406a825b079d014e00088170aee11cc2c187af00ce34145cf87e7147a29cc671855f0c02229c309812701da36d45ea865101aa0b6430c8cc30aca13c403a848f081a13741a784990abe16a402983d707460edc2e6873d03261b6c084828280cf15dc2e983950b462a9c595405389060db402981fb13d9014e1048382809b005c033804d1056207c059800100460c9c283804f1a4a1fd440b8cf9104a0b6c43c86bf0f32200c29e85391b8a16bc3af803903260bdc186824f00a61ebc1458259115e0d0c0ef88ef016a273a029ca551c262a4c36980528167207c0278d2500020d54283882510f21e6435f88030a7a14e401c824f01660bac34686011b6a161c1b68aa8816700042d7819319f20c3c671823b0c02082c6da80bd0c2d019e00b804f0d8627c4682404d802e0134415881f000216a403385390a7a02cc67c8039061e096445780bb130502ce02780010b52019c29c853d08f20c9c28387f519f200e43d782db01661a3440b87af04320c3c3008e1517aa034c3c08a65019e020c4c0836d050e2b5c1f98193111d034e4a78061165a05c41648a62819f0f0c26083f50bc226ba059c219102e1f9c51e8a7306f6116c28089270b1a194452881f90da5019e1938507105e341416d87f5102e207c4018dbb173e216c046891d00ce1ebc1468259140223bc2a78055085e122c244837b0a0206b2033cb7b1526019c30286e50de21c2c4e2406797aa3844378404d9056141c00b804f00ce14e429e8067000234145cf8ce3102e207c01c8601061e2f54059847304b2013205dc0dd15ad02ce187800119c6180416d8499090616a419384e101661e04596883d0de600c438c873b0e4a02ec449898116fd02ee40b87e7147a29cc2af8651149a04b412480250a0902ce1878473194612dc56b8dc31a72260c1b68cc3070e0fcc15b8db5049e06ac5834067864e00046828ce3102e207c401860117aa381403389eb1b85019e5cf891d102e027c26687e7147a019a00bc0170a0e1f3402740179056005c058409b8a720f0c1ce404f800220ba00bc0170aee026c0008c670d96154429380170a0e00043fa882f0fae36bc3d2880310c22c6c14186191676064c24d8b130746013c2e585d50f31026e0008473197e1b2c2b18ca11aa20e5c6618d4101aa057a00bc82b103e026c00b852d0a52149c2a885a90a0e00043fa882f0fae36bc3d2880300721864310862310c2) (q (ReplayFast.packedGroup 6 0x1c00480810b52030402281df08ee01c4025827b16ca2e3c336866f005a124c43a839b01ae284c01b83228183006c00380c1003603443a540c184b20b8410240818102006c6ec86ab04b2030423e8667023215dc414867b1019046606082590036001c10382e1009604642f58205857e33d410588d28233006c003825905c22d94088c02d0231012e022801b08fa02046ec86ab0d7a1aec12c82e112ba12d402183210c620c8c15f803700962ea2060c0811bb21aac1028dd90d761aac040851d040e0442040c01b1bb21aac0408865174e294c6de40458036001c12c82e1115e01140608b648423272c03e420598c61fea088c8171aea27d4088401b8036077e0a48dd90d56068200dc8d31bb20b8400d88a70c2601e404d8b4b0cde167424b401b8422234c6ec86b90472077c102823b0c2e3764103842b0852370c10c801b046219b41ff423b9bb2234c30086b90d561aec30b842b1712370c24782190cc211d4118866d146620bc6928db4840b08bc0ad89fe83bf376435c86bd040a081c12c82e10cde19ac2658279003a055431881ef045e077a11ccdd90422234c35c86ab0d7a1aec12c82e113b60afc08d823904f6026c5be8425085611cc2758b890a960c8a11cc259057e046c5c7866d0cde03fc1918cc9006e385411b866108ea11c423985c717322df45b68496846f123c248842b0c75084646986011bb21ae435586bd0d76081c12c82e1005a00a41058615141e026c4ed82bf0436084400d866d0cde036c56c84731b860c8c3338ba5006e2b5c50988890a0e1f34418879d0dc220a2103c2e10d120964170829504f601cc5c3814900d6086c13c8155040e1af43558237006607ba11bc25901c2254c19188b084370964170821a84630964170827904f61d9c3188079043731d44ed421984b20b841498cf11aca09ec038807915be0384019811b03de276a108c6bd0fad07b601c825f063e00040f6831905ca0384160420384ce16242c5826b01de080c5e9420f8412121a0fcc5d50aee17220fbc21104a907ce00b866509d9079659b821716bd078e2338984838f0c0c14286990106141c39085ac835f12e41e184ac835b21042d841a5894a0484486407b84b6241c64d807a834730d42e4418f94ca29bc04a862e82eb0a2c6e0416183ca1f5a0aec7d10ef624ac3df41258cc211fc240800d035228ca08ec57d06b223f2088c67b0ef103fe15f82b902362cf207ccae3199a357204bc0ff0222051a03dc121094d010e07c81610fe605a435584b50cee1aec04b8043003a226c35e812508e22e244d68ab502ea0474096835907920e6c015802d00f62fbc023854d006609542e181da825b11c4255812d094d04760df811d07362e94504411d805600b403d8007031d03e60b087f302d21aac25a86770d76025c021801d11361af4092847117120e5c1c789ad01f22224255844b023a06140bd8137805e01be037800c823b0e3c2bb84710b42294c453861502ea01bc2fd854d001a0574019825481f3356461c80f7035200cc3208caa812f05843f9809717120e5409b4097971205843f984b5113605a409281a3012e22341df86ab11121aec0d2854d023a0c841c883870d7a03e46358855057503e6444850701f2025a0d2c4b508e2294c0ba40f98f6a20c440d87b30f922b8c07c41a382c21fcc25a889b024a068c0d289ad17de2ddc4a841a583462fbc25a847100f612420d1c4b508e204b6090812c812f12d409b809682c305a42fa85df0d7a1aac5c4816101061fac41741a1905e19ec407419984be1db209bc13702c106566b2802e82eb2a2c5514161896a11c40b04169896a11c40a28a4b1422177c04b813702c32b344444137896a11c4096803502422354645412d98721242092c5f10d72292a04bc471091d010e5bf889312c6010c04b8aa30a9a28a422781c7192103ee3018bc281f31f6c1628a6719de1ee43c240e386a20eca061c5890c9a1d740fc81b702e502e63f8880b09ea204a05bc52f191902462ef867280770ef41c483f88047030c01d802f00460a5c00c85e1182e058c0b080fb00d600341de838507f100ee01185e1016d008e06180230982133426984d701220a5c00c803b07de0f9c071812d005e01ac05c8dcb026a32040ba40e385d60a5c07188ef1bea097400689b50311038e17582970172038c12780f90685038e0358135001a02e40ca82eb052e06cc09b81690a8e066437c827903ae038c3318665024a0cf4516419982d207341a1831119f104de0358135001a02e401682eb052e00e407084050312369c0e6813706850626331866506d504de1758297039a0d343588cf5064900ee0618023099a0a5c00c803b04a6093c01780fb00d604d40068161070a0d941fc8363026e199a0b4c6b1062e0d1a09bc271053503ee1758091052e006447789e51bea097409b80fb001900ee04882970032077c0b488ef13ca096409b803b19f105a66048179052e00640ef82eb004602e40a681b2820b01ac00640fb870a00e41dc81048077008c26084d3007600dc11b8235015e1aa2061c091052e01cc09e89e480770a5c00c803b03bd02de0c18253181102a623d84aa8047024416e813700320a5c061806b00ee062447882eb026a003401180b7015200bc0c18253181217842fa8199032a22a42a640b787760ee4057c5490002) (ReplayFast.packedGroup 6 0x2f62bb85d5002e2b1205dc0eb01e6157204ec56f0aea14d423540938066046a048c09315ad022656b85b7012612aa040c12f0abd01f601589cb158d01761e3876880870404109827705e9006e044800119f208c40a489f301221aec40b87d7003612d426784cb00ba20ac4178803147a34942898462803702240008cf913e6006c04886bb029211cc118848f1546330c02a80d501ba036c540814700fa0204021829d166a20bc4158803104a2dbc3f3809d13bd02063d7881f12fe1e6203ec397114e31b202ec089000233e40a4847300360174044800119f20524239839f01221aec11884b50cd602ec006857d0cce01f41ac8d010eb62a24035407d801a15f42398001165601f41b08080817711cc00080dd04c221942b2854b0a9e30a412240918292265434484cf18d609cc4cb40898436068405d80df1006022405e87808113086c0d086ab017601fc08c8c7b03e608c441580890fae205c3518619145e093c14e80908233086c0d086ab017601fc06f82311056022417b831903e6205c40787d710061c0c5178a3d182a1fd45088799048e0cbc16189910d0d01fe35288c300fe343205ec6ab105902ee0d0821b0d56319c0d088250462086c35580890fae006c3d7882b103e06ec3cc811f017609544e581190f020bdc18d8319028600e464f80bd09762184401411f8342209410d86ab028a1fd4044880f0036047c4018afd047d051610d801b0f5e068404487d7101e08c441586ab03da205c633881f03761e645088169028a200c11cc50911c106ee123819d037507b610d801b0f5e068435582390f6e02ec50889b0824b18044d74119843608c40d086ab104a046435286a3089e18646fc803903da08cc0068c670d12272c63580e110ee10ac16088bb031104660d0821b0112203c3eb821b03421aac1288089104a1fd41298c671286207c09288030232186408f88dd0fce17d426842558f72135208fc21b00361ebc0d086ab102e13d4284811f1449046610d801b0f5e068435589930d46141c18c81f3102e13d45bc811884a7086c00d87af046220ac3cc819d048e094c40f81bb82de06ea129c21b082e0682128c47718ce2faa127c7e715361e62125c5310d41092631181fc8487150c60d423f902e1e044078a3b0f5d08ee0d4888e81bf1aac06f42398462131c1a0867484631ae45c18cf90d722e0c000821a8443143440b421b937e1f120a0c14109a615d20d1c1a30b8904a62ae81290ab5044e179811284330e342d2421185e6229a103cb3705e6229c5af40158c2a00520f9c53503e5081622780ae83e714dc01c41df801615fc51941cf8b2a12520e6c8390bf5015e0308605091601845ad858500ae09b4079884e835718745ce864a834b1b441b986e4832f096415f413b95020aea061ce130c0a030a09ac8630fe904961308b7282370afc15c811b0645047e33c8afd023e0a7409287cb16f21c7408c87e2824b273442f8de6824719ec417411f902a354c3fe411984421224300896b01f9044e4e5868681bf231443988c50d4a31ec2a2803881af11dc23a800d0cc203161ca80de8173044c08140ad870e0fd2054c57d078e129c297809989560694253407b842a0632035c2fb121900d618882b880470c4401c40178516005c01a82eb119e1ac4011827b0cca0262011c8cf0d620a2c00b803500460464039806b026a003403d809908f604941b185c9035627fc10d8cf88133048c333407d8b8a37f41ce407b82320bac09d8017051600d446786b10d8601cc035813500f6003403e866508fe09e40e68343170a0aec67c407d802e0a2c01a80d70ccd01ee035800d05160cfc03d86f919f101ee011828b039e09c403d80c500fa136203dc28b015a047c4ce81970ccd00d6331857d0afe04144774017919e04ec08c828b0d8600d42f084df002e01ec003800904ba11f447786670b6e356a03dc2eb051601ec04c827902f2003464d80a88133199412d8d2080f70bac1458099023e044c1a181cd04f2199403d407d88f6199a00bc6b1006a1754361828b0c02005c28e80b902ca1be403e4017806a1b0409d82eb02320a2c00b828104f217ac0f940178baa08540bc8cd7002e1dd427540b98a3a1624024c3990ffd00d636086b105d604641458049017205640ef866304ba238c64d839d006a0bec39641df85d60a2c30082790bf606560b28589103d058e25784a90786137a05cc28b0cc2199423e8b91042223ba03ec7bd1aed012602486c30d821ac41758119051601f405c8577172102e64b6866304b2238c05c83891a360e7205cc6650cc61e4417d84eb0a3a34146bb407d9396310c30b4049823204ec3098429084a10ac016802b0d86136c35886c105d60a2c300804907ea0ef447188ef04f217ac0bc8adf19f10126145801d182e058c0f7812305d623bc13c85eb00fa059415f80491aae14742c48821017229c209dc5df0409046614580d7023210ac2128429032a0bac13c8af302f200342be847503e20dac247801d078a326c0ef8163007204ec6aa82058d7a0a3a09dc6c3027630641a341df85160bac57985df160a13720cac07108ee125208cc28b14460b9c0ca40d784b222a467c40d1892e125423884dc8183150c2a283c303d200e2040cd57199613c2025c4c909210116215848e80370b8412c8dd90d761af435586b90036))) (q (ReplayFast.packedGroup 6 0x30c28786f30dbe0cbc0aa8131155e004a197c561179213e453a41fd88be193c12081fd14820f6c1eb8aaf156223642b0850f0a1613e437840c388be157c52381548043008406140b5816a2d7a090c4b30241023e0a2808e83a318dc0e8400789c2001a004c4e100110cb6270840e864b13c4407432389da203a06ec0dd101d0c86205880e863b139c40740d581aa203a06dc0db101d0c6e204880e863314f440743178a4e203a18ac539101d0c4e203880e8623335c407430d88f2203a185c473101d094e3218db481fb03f4244405d8afa017205ac0b5166d048612e8120831f02440c7424f88ea093a0f1c4c504a5074601b81e281270d440e84035806a024a14dc47105350c0e2be8ac8819b11c406640ad896602b2079c57b01e508ee2bf823a860313ac40742fd89de203a068c4f3101d006e00d80d085f7006c3b241638036058a05fc01b017d0be600d8d5485eb006c62e42f38036338a176c01b12b50a9600d82a485d3006c36542a380360a8a173c01b09b90b8e00d84de85bf006c2fe42dd803617da16cc01b0bfd0b5600d85f885a7204c167856085a3124424a84b316d901a600d806f00d2137a106c46707f106de6e2820c80cf06dc03340018002203a167c77d0fa5048647189d5077604844464155825e1bfa001c15500050b2e3e789650ee10b1e40189650f010a2627a881680b3016430782bc81370b7c04d426f82560c1c198426394ea0cd439a82cd0de105a60b4808e84470b3c5a182690d2a2ab2100ca931456218c1bd888b10be080448a816f149e1d6436e845f002503be2ad80810e221b8a047c49504c60e5c2ce8ac680cb023c37d8a6d00ca03bc5a0408f8dee1bbc04782230511086633188e304de0862162c0771a0d073e104837e83930e5c5ae41c58af2073a02ec3c70b9a01740e481c4857f289c21a855e85670dec22f888b0b0e05bc0b8848707ba015c5278cb0853f117c496832d0ac10506709837b122a122c243805b0282375a12fc4570c3a192a078c0f100c616141354243966e07e617080b0826f01c412f813682bf01c412f815e83e3190c0f7c6db0c5106b61d283ab0b5a128430e81ac80470c3c01141c1860220f20c5c75d0505055e36b870c821f10ec21989c30c9502360468285021e127201dc18b0162084c2e9839502ae0afc47c83bd007607040fc41d98a0e076428e419b88a207ba0abc5d302ae066c121403b831632f41ca85d30aee232c01d81f1087e38520abc5d30aee0e5447c8a4302ae090e2bb866703170e5414f8497098a174c2bb839511f2035c12183130316172426683a308e6318424d849f010e0aca15fc5d30aee1824465429f872a174c47c824302ca096e43387ae84870e54038818111f103162bd80c4826f01c42478491072204da0afc071053d01b653b8491091e01b403a83970af6057a0a7c2431355039e51888a681972edc0a7403f807e039c065422f979a2db202cc22f00b1078e00583c51971047612d8bbe822f266c3228862802f0bac00b40b58d06040410b802f019e10a42b681170856123c23a8071016a325c4548bf8816b15b408b8101005e047403b80b505ea078c0d78885142d0ae6310883c8313062442a42b784b20b52159c7790a121dea155c1f30ae10aa62a18e0a854311c4552429f801a124206cc0770522036214ec57d03e10a6e03882998352077a14ac9f70c550a4e3778ac08087010c2d241218242241a147c4cd092d0a1e06b8c02850305e412a420d928e20fc2d6415d82ba1ff20d9c1b3041909f62c3882284c30a2c130418f8982063c1e18749095615fc488427391520bac417828d0cfa1f1412c8adb11de05940398c77179e207a12ec8e30cca133403b825c84e3132435781e5166e362c2478d7d15d20bd20a9c3c30bc220dc39940918bc20f0c26080908133174c2bb83c3118217241fa88f902a6110c41c809884db16ac34c4263892a0e5c1c78aef198109862f6818704f2198c47588e2802f005c346425f870e123a12ec3870925095e5a6855c84ab0a2c37c4253916e00ba128c859090e2a4c427424f870e2f34249424588b2142c2ad423f8cca2efc41c423580f2229a116c60101a507461da872f06fd047e287811e834705bc4cc86eb0dce1cac36f81d105a1066e11688e282b717240ad81a281ff0ae407f811b046a171a057c037006602bc0cd423195f21f5a10dc9ff0579084e42a85fa83db05140f688a700f20bcc24a859d071e33020f6c21303da22b40b4c57b02d1084e0a2849503db0e5c56341cf871e16920e3c259028a234c453861300f20ce40e7866680ff1abc03f40898cc202220ddc61f06ad06be35186a1063207ca03fc07f0bba07ca066c8b31c16033401c40ad877602b20d2c3c91311068641b84aa812320dc25584a7012a02440354141804a107420a814114a237220c5c153031505a62bc800c816302c410d41498e222042026c0630099051e30d81c6828b28840c08070828714cc04a81ae828316242c3816b0349047635b81408187009406140e180160472054c47b015101c623a80e0801b01c4006406980d20032036c06d0019037606e800c808f011c006405180a20032070c4770019002600480e0800f001c070411f89ea100a08cc51f1645027609f809c81e705ec6b640b7897202da075c30b13ee1a6206fc7370769) (q (ReplayFast.packedGroup 6 0x4ac2488495070e0f7c471827f04f60a940bc81bf0b9624c2095c66500e2069c63940f981da03e208dc32514a60c8a076c4c501da057c248849705e20e4410f86170d1900b60168079020100b603c801d005a12cc0af882f0cf62aa4567802f096611c418b803703320c0456c80b71349040608d80f985d21a22016c02d00f203d40ae80f90202046e45c868c8203008c41740f58202234a076c145197900b600e84c5005a048c01bc30b025603d4247402d98b60074262815f00f200b40f1803582460c2a016c00b11c600b40be81eb033200d408d8007006e0c2c20683ed126e0c0203ec27f02fa09fc0c182fa80831f9c3eb8a7d1055007600e80b080671f8c41082cf11b100760768043194a01f43468b3704b20104657847117f600740988ba305ba006c019812d054a0bd40ac807a825b04b413a8179036500ce00080370066254c18f80090b0104b60fb8bb503b5010612c80ed0d1a18046528043166e04b4162804102a205942c48794825b1804000812d00aa377c0ca89eb05f106566308239102d03b60ca80ed0d1a023c0ea81d783ae20ba0eac0770992362c0ea849683af36bc381408f846a023a0cac82f02421a3434482e9117218040eb819518e5075e07681210d1a1a2417488b905f22ad40f3412d85ce075a076c0ed195e07d423884b1091e1a345b68359025907d646f807918ed03b609084710d121a34174860101da22e41b68ab504fa079e058867b01ad0486344812105d103b62388495091e01e425880ec81b301dc06c41df88e20b420ebc01b092207561ae8b6c838f19ec18541c184fe069e13d8179054902e656c80b9120d05fe2548c0b094d05de154874710e622cc6538df282d328fc3334151995e01dc652825900820b140888bc505b2077c0c64131974628fc24a40298d1211c4259815f00520a940ac402988e23294259815f1ac600a2021c145011e05a40e38079114e2b1c3468397008504863048145158e023c0b4868d005600b413b860a82031a24076c8b905d103661c8828e819b187444b40c18c0208f4308881700461a4430082f31a9902b612d839719d90256120860105fe2ec2049c50f1079011e17f81c0805311c42598acf0242019c577818304fe011c01440678c2e019a023c53105522b3c23686b1096611c404982d505da02b404a80470182085c07640c18f5e01542a282a9096611c418f80c10f8225643c44095801a2bbc0ac4093959e12cc080809315de060c09080ad077623fc0ea8278805300a456786af05521ab423684b308e2258c25480950202036461d8df902a1025625984710952129c1dd8d59159e1ac404a89d515de05f417a4095896611c425484a707763564014805500021ebc56580c1012a0334003817f0f89040601484710202024c2548acb1ab2006406680ab02ee069c12681d682030eec127801911fd03061c5826881271a6c4598471049a030404981e7008d03b62388acf09221a34563805501670b0c074409388e222cc34f869b0b220304023c0471261019e017849102021a32011c67b0262008c16d8d04804719ec09884830d1a180418781f51a0a019c1ea875f105616a401d88cd1396207c0598023062a024a059c68d0616028418e80b3163a21541c3829c8167082c01780df159e1c0a050c32510fa0af2033c30f0cf61a3409884830d321804193875f0fce20ac51e85a9119a23644a6865101da188c05982850506092454380a100ce1cc41ee8589041227e2187c67b0d1a0c2c283851306460c3c40183430642229a1a1c30b06460c0409889cb156a21f42478495096e011454089db1a090c3e346830b061e0c02190c0d51a090c3e2128339100612cc4b741f58cf60c2c180868d084a180419184830d32341406a88a7005e207c692882b03ea16a4466830f07aa258c049c8030b0e126c1048092861f20ac3f388d9129a03b438882bf8a0a1b643a6413186161a441748689058607e4682809b95d6373a022c6911a0a0c2c1798023061e27c419d813105ce1244022809b15020c8c223832482630c2c098830106460c4c19080d501360d144538bf905a10ae63328c8700e10a1e28084ff1651096e2bb89688493188c15c423d8d861a12084c2f708be0c9c34a894d11b2049c0768109068608f4328864f0c0a180c31182be81af035419240c596f6144c22f83d911b22ce424e8107086a0924543406f804e00ec44e4027850e009c1ca85ed0b460594419825a804f0314143857900de229c34682c30bda0e542d3816501ae05a402a8026868b03741914341801615f41e3883906d50cfe15d866506450ce61b08a9481c315dc2e780e10b3d0cde06e868d0af2197c63543358af626f2112c471149107f62f58196839f0c342fd4197832e254c00141bb8066000c01a418f80c21d544a741558bb2063a098c319062a00e202fc50100bd04ae1808d4f064903d652989a51b2e0c8a06fc4cd116d02ee2bf8d38810304bc09586f080830b8412c8be0807b2d5401e8081131e290407d843b01bd00f65aa8b3308b211741da87390da21b9401e8041025e13e405d80f482172364095845f01020004523869116aa0e9c08580a70c5608945d940c388be23640618081025604c2077c61f0c3a06ec3778731039e161c302864501dd04c637780fb1259004e22f8a410c96193c12081fd0752) (ReplayFast.packedGroup 6 0x1a0c06a8daf00ee2d240468b09027e1bc408183771579010e453868301aa0cfa01ec82f007a01066928cf6805b00b4469403d805219ec002825905c2234c30a88a701aa33d40cb8cb7023a00de13c8073054900a62a8800500521ebc417867b0fae207c3f3882b0fea295c0a040359b9a17ac56f4029800a207c00fc2e10d1a180409a87e6803b0c441a240058fae02c4002801d0f5e00a403a8029003e00141ca801d1ba100a60598005007a007c0008aab00523184284891d072a13340734029872a29e424a84cd00aa00d200fc0b3007a317c00e80050052007c01b866100e231bc0bd868d05be31ac1cb859e806f001400e803d0f5e00a40598047003f317c3f3801f0082318200fc60118be010440180430f5e27b424a805504d607fc0008825018e00dc22f825f053e13dc00f4043871e164c42a8bfa8083000428489710216209a014c01d0f5e0014033803d0166001462f80290c02229c309804308e201c4029804080cf019c03acbf518dd019e3d78213071e2d72029c5d50531010e0008213071e074453b8495065a01d41a082e6807b02c4417867b0086001401e86090616011e34681c918d5010e00e87ae807b00a4002803385d2006e63380b0800b0014058401381221e62002c01308e200a400e8c610036000462f8071102e2ccc5aa803307aa120c002882b103e1f5c2848046800b0a9c40f80010f5e20ac2d48b5507462ccc28483d50296247404f84cd0116010c0e587990fae2d5400285090136384c01e81a306a213dc20f40438032178407b883a806700a400d8c5f00263184000882b102e14243f380530fad007e04085610abe13e437280928027006c00f8013159e31ac15484b318be0004033832d02ee21541c383bb0311004e40f87d700660074014801b18be1ebc00087e7102e20ac70980bb08be209400980cd0c3e030c040850f017e1582019c01d0052006c62f801f0f5e000404a87d30fc6204c410845f006612dc04b850711b2291c248848f00aa0db4135826907ba07fc1948ab103720a0a019c7e31026208422f87d3059e00cc16980430a1e13dc05fc4f904c502563eb801d00361ebc0148c5f003e000404a84b7012e141c3f3899f1056205c22f88d9148e0a84112805506da25fc08640958fce20ac40b88e108be0004283850f0a1602543548619122e193c0b0832e812b0bdc43981a50509007e401881f003602540148001019e007c05f88171666126c1ea84830fae011e0238824812b006c00080cf0052007405f849b07461ebc00f881718be207c3eb899f0136207c59d891d099a25643cc85e100320fc441d836d085e161c04a86030de1033e00d803798be20aa00fc0290036317c153801d0f5e000440b80bf003e1f4c3e787cb0fb2080c59983a511b20f640b58036803f02fc014801b18be205c00f87e30ffe014c410401f817e0074014801b102e1ebc401899f18be00045aa809b003e014c3f34047875e2cec04580ef036d007e3f483a5148e0e9c3728759008e062c00f40bf8052006c00088170a12200a05dc60306f100de08387cf006e027c04581570265026e09784f911cd007e59d801e803702c441781c7105e19ec00d8029003a02fc04d84b301f22aa204dc0290036026c05d80b2817f133406f849118d601d408040bb80521f5c4018daf09362cec0758699004609b421c81f0816700a440b409b803a141c19180d5020231ac1c881d8803720bc0e3801b105d025e25384a9078e02ec488401b8cf620bc00e8029012e006c28384830fae1ebc40b881f133e088c04d8161054201d402a80b30201026e2ae8a83057d012e3ba82f28037012c1918301096e2a0455a801a812f02c4417867b003a00a404d809d117204040748491092a0b9c55a811b03620c0404b80db01ba344c1028cc7017e350c2ed80ce81d300a404e81010586007402a80e8819f06a42e540b585ce2a0408d848e813b035408d8495091e01d4173409b813600a4174801d03a5026e00e802905d21a24161809a810f123c1c3839115020442016c0d5114d00a601486af010e03b4016408788e212c4298817e805b00a45af81e5005a131405a8497072a0e4430b402d80521abc5af802d0992021c45386130139021e13880710cca13243578b5f03ca000400e861703a6272c21480cf0ada04e429a81f3000e21cc43d402d80521abc0438c67005a1f12043c029166e0b0c357801d0f5e2d7c0f2861703a6272c215842915ba099c4f681650cc2199403881af022a287c155404b86162adc1804029810e1324025882f038e01b433d802880db123c03683970b2e31b2025c82f003a021c264867b0616012c247805506da1ebc57f881e822331ac42a806715ca1a3207cc4911502046a076cc5b0161021e091808681b3272c1174087803a075c18588df062e2a0419140778f0220bc04387ea80a706b4085404388aa142c2af403785961f42016cd910e0500a61858037092100760fc801d005a3294021802904ba01dc06c868d0222185a014c029005a010c65280530039028e076800080a7028c34680530929028e33281c100e1014e1c8838700a6185a014c02d0086007401480a281db0cb422384491bdd028e0168b3700aa000440b82cb006b1e040518802805b00b400e80351735014e471807c805b007401680ed01f2048408080530cb2)))) (q (q (ReplayFast.packedGroup 6 0x2c2014c6ad029d00760588029000e0054018801d05c224d401b8488805300b400a8031003a00a4003848709120db402a8033039a238c1a080a30c2608643464033823a08443a7402d816200cc0168015003a001c00082e1126a28e401bc055169605940c3882510561e640ce8230805b007400a80330162001c000802d00aa28e2019c007003a081c40b402d8aee081c1708259015e199c5a5811d032e000c028802d13b500c6003801d040e00041448014805b074443940298aee0014170825911a6199c0e688a70c2608fc0c08037172a01cc11d82a4803b207c00e80070002001440b80b10fea28e402a8729169500761218006802713fc1074007824602c400380130c8620bc40b8daf0062200c00e8033104a00a43d7802d1a6d00ce30481cf11a621543d7802d01c100c6289803d0d32126c21d89f704da07ba016c30d0c12179c19a83370d1a0b0c133811b148900a6009801d0c12234a00ec82f0cf61f5c0028007005a007400986430fea205c5bc881f1b5e20945158699019603ac312885d0dd6010200ec7d7103e005400e802d0052004c321867d16f236bc3e28699006618643d78a2b133e2c0c100875903261f9c4aa8c910f3100a62d480130c86200c6d7849b00521a62016c00704421f5c40f80050026190c00e804d00621fd428986930f5e00b44124031803a145c28c804d000a001c3fa80130c86013c00986431b5e207c41280cb10f2031c5158031008302043928040809f099440f86970a32145c28988250c4e20f40658a4f009e027c0328488809f032c28b85190db61d1401887570f02058452c82570c0e218a026c81f009a0c3400e85070026001c002804f002a1ebc6d782850402020c3f3815502c5013e00980330161013667f801c80670c346b188d305c222e406a8ade805f384c46385170a3219f41018a9302d6011c128821d18fd00b62d68517029208041118c510dca1d6439c80e30b0d00a621c8028803f2de437184ff151d004e009800700650076003881680271f5c417867d0f8a001c41780131a4a20ac00e8499102e005440f88250b5e00842d68a55003e1ebc52b82b3161a1ce40168307060a1a545138462805b1d7c466851914ea038c1998555090d007e00382e905c2044c07a401d800e20bc009882b002a205c401881f12be2092009c0b1000e0ba46338005000e007c174801d005a00bc3fa88170f5e1a3c161881f031e1e04133820102de004c3f3401d803e001c002860113960074017c02f0fea207c3d787d7036a205c1008a6b0fce02443c0402d85c21a1a00fc00705d2319c00382e9003e234c34782c3103e1f5c41787af0b52205c401826f0c1a144c1338b0301d6022c0b7816b009d007e00a80050c02272c00e87af0fae207c401804d105628ac5498e13021e381460f401d800e0b8407a400b89fa2a42003c0ed016220bc3eb882b000e007400584b900cd001e00e800b0972001c2e9809901520e4c42a8c6b0ba60f0c2bb801f02b603fa00ac0050fe9002e3eb80b1105e002c692882510061f3432485210d2a259a005c67b000e15dc00e85d318ce1544002800b002a229c34180e501aa1ebc3fa88031b5e2d2403b813f02060154244848b0832375a00ac68d0386034a005c25905c2005401688d3115e33d44a98613116a210c005840d05f901061998bc7066100963778047004a0102023c83d0dde1b9407d8922800f02c4417801d008e12e4002800700a61f5c4158067828e2092029c4b90786007c3eb87f50f5e20ac40f8799048e05bc57c81bd0326003c02986191482114c4ec83f680a7172c2e68089032209aa017c81f135e1eba00fc3c30972054c11d85e10a662afc05481a103d221546c38233167a0b02003cbb9000a007402380071a4a20ac24c83d50aa200143fa881f104a161c32588c903560df407184610e761d0a003c2e104b2234c4e58007169609e401a80ab028602dc53283ed1071001e46989cb05c209640cb8215037600bc3ba84670856007c50380070bc20632023c82f008e00142a8804d0f5e1fd4415881f0c021544302860301e219ec6eb893b01f90136417882b103e1fd43d78e130cf6052402685890a06161a023c8d3105e011c00e80050fae0f5441588031a4a272c300855100a60bdc183830513b6082c01784110c96043c14940539a4a15443fa864b0c9a2d8c58d8b1504820a4a023c8d3105e1f5c6d78601003a0f542a880051056011c40187f5021e207c5898799127e00f44c78623162a1bbc020c7410081011e4e582e104b200140238035169601f40cb8179005e1dd433d80dd08560c4414e40478bc209641488d07003209e460b8197042a041431d83bd070a0832021c8dd0756045a020c0fb08c229d4328403d8a462c8a014c08d13ee07ba00ec01d0161007e18b830d060100760148005105e007c40f867b0039007e00287f510561f9c3eb882f0aa2007c3d78a570cf6050200fc005003d007618b830d003a0c8c156803981aa31da00ecc67061a010c3468301064631ac17282af0562335406d8313063617ec01c801d0af603cc16f84be806f073465b811d030200da014c82f0cf601040148577000a00f42a887af0fae1f9c41587f51006295c023868d058631ac133841102ca16942d0836d0baa121c3cc89a11bad011e00287f514ae2ce46338601114e) (q (ReplayFast.packedGroup 5 0x1f0c30d8dc50b5e008402f80468027003c6b8800f000a000c5f3800700020bac6c08265036a19f400987c10ede0b240068c130c36251c2d780210d1a05cc487400f8002001c14580030011001e6828003000a0a9c3fa8817002e144c41588030f5e001400182a70fea205c00b8507000e19ec0078d2500020c9c40f802f1049003e18685e10786058c0418ad901a208ac00787810322029200bc82b002b000419387810f5e03ac485894f059207fc1438128800f000c000800705163414004c00105d6096437c81fd11dd001e0008005000619ec40b82e3064e1fd400d80170f5e002400385070029006e40b88090fce200c289885b0189005e002830d0f5e205c00380150a0e0c8c56c8162802b1f9c415894d103e015c3c04007800e207a006c01700010026186830106462f0469a40039a0a000c002800105b60054145817504aa0a0412c82b911de012c0b281970376003409b8a2305e600242598601060216242838048802b000c0028015102e008c34a891c802b11c42598499010e3252001c0150006071c00282e71a0a0bcc24780d9092100560018d0500020b6c00282f30c02205c51e8db500461a542af86191a4a0bdc093805d03be215409d400380060014682800105e6005c3008d2504a5000e000828b05d6001440c802305ee0c243e38255056e22bc001822713b9004600082eb17e1002e05e8000800f218c3f3400580021b0c4f88cf8800300040028933000d00063eb801d000e1ebc00d8001002a002c27a84871472016c08f8a3b152620ac1228825018e19fc41e86ef0e0e00fc008801f144e1bc42848561155e106c382832b0ca1002e002800712661f5c0038001003a1ebc00a80050d22006c00584f5090e047c2d4882b048a0a541b68aaf14ea029c326822d0fcd006e40b80070d5e006c0024011859a099c0b3891b0da20d4c27140058062007401280070f5e00040028011002a002c40b80b109ea00a43eb881f104a2164243882b023e267c27d8375048a067a008c7f5102e00b43eb881f1006031c0084031803a009400387af000200c400a867f102e02c427a8029103e20ac42f84890fce06440318061090e024407e837d03461e62018c5a9003a009400387af000200143fa802d902e13d43eb881f1006217c244848710b21424031837d06ea213424d8267059a30543738b17164d00960588007004a27ec17b86af049614c4016801d0f5e0004002802910e610bc22687f5001620ac40f88251c260a146e280470106021425684bd0f010096016801d000e1ebc2a88001000a03b43fa800b1056207c4018825008604646e2851b004a1f5a016c00700fe) (ReplayFast.packedGroup 4 0x9c682801f1a4a005a00fc003004e001400085d5015a0a6c453867b0139003e006800f003b0054283867b000602c4186800105b600e4191400f801e3494001800500372aac00bc001018236d2007c00d001e005c00780030baa1ebc0028003003605940e7830d0aee099c13582c300aa1a3445386130172058c18c806b1a0a0ce406b401b861a15dc2d088f9114e0c8408d40178a1a005633e8013802a1fd2007c0030baa15dc006800508e2008c17b800f02f606140cd867b02f62aac2388001039e02b4453859d05de123c24a8a8100d20af470b400f91f2214c682400d800a205a001c0b11056207c0018001001a09cc1538001064e1ebc15a8202801b000c0008273000600141538817000219ec00687f5064e1ebc101816b02e2094414380c90b0e1804179400d80020a5c16d809f000a0c2c011868d05ee04244e580a10fce13342478237070e215416b40039a0a00340018005001e205c3c08db90cf6004c4fa88028027096400082db11a60c344e58d63006a01ec52d400f8006001400682590002205c01182f710960adc3188a5b00f2003c283850d154218b4180400f9b7224742388168801b000c00082db0f5e207c092868c800f2e8411489dd00b1000e0078d71000a003c0098003000e00345f385170a32360433e87c10ede))) (q (q (ReplayFast.packedGroup 3 0x154134862303f61b4c14383770919002633d800700060c2c53f867b000600140038d0506160bcc03688a7096e0272003c82b00060014003800b0cf6341400082eb1bb2002412c833b0576035445382f28017001c534800d002633fc006801d000f000c0f6800300de001c00282e700160c2c05a849080170b1c40b4007800600140038d250035001e238800b0546000c0028001007619ec0228d05039e000416d897910aa0bcc00386010ace0c0a005c003000a000400782eb001600440c38cc513ae09844718d25002a2e5c0158ac717ce320c5fb4015811e0712007c005001e005c40b8cff0029005e002800f0006) (ReplayFast.packedGroup 2 0x1ebc3cc87f502060154134826b02da0a1c244400b9a0a19ec00380010006002c00c85ed052e001416d8c6705e6229c09e80d5029a040c02a87af04d605940f081dd067a278c10d400b9a0a000400487f505b60a9c002800d036a19ec0038003064e0bcc30088a701ca04f406a87af0fce28f408189170ca2)) (q (ReplayFast.packedGroup 1 0x2c2001c82f0006001c00480051a0a000414685530c260bca004c82b14d21f1400082db001a0024002800b14d219ec0038003064e0bcc453813d01aa) (ReplayFast.packedGroup 0 0x186110001000e00180011572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h117 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),Z1852,Z2753⟩,⟨(R Z473 u66 66),(R Z1321 u122 122),(R u121 Z2109 121),(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩,⟨(R u70 Z676 70),(R u27 Z1540 27),Z2342,Z3417⟩,⟨Z880,(R Z1716 u2 2),(R Z2537 u117 117),(R (R Z4027 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4149,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2814⟩,⟨Z532,(R Z1424 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z730 71),(R Z1583 u91 91),Z2399,Z3546⟩,⟨(R u27 Z913 27),(R Z1745 u66 66),(R Z2589 u122 122),Z4050⟩⟩,⟨⟨(R u1 Z379 1),Z1172,(R u71 Z1993 71),(R Z2856 u117 117)⟩,⟨Z575,(R Z1480 u125 125),Z2258,(R u126 Z3305 126)⟩,⟨Z784,Z1625,Z2424,Z3689⟩,⟨Z980,Z1778,Z2632,Z4083⟩⟩,⟨⟨Z437,(R u121 Z1261 121),(R Z2033 u8 8),(R u121 Z2942 121)⟩,⟨(R Z628 u69 69),(R u126 Z1514 126),Z2276,Z3359⟩,⟨(R u65 Z837 65),(R u65 Z1679 65),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3865⟩,⟨Z1003,Z1828,Z2683,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1883,(R u126 Z2790 126)⟩,⟨Z487,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨(R u7 Z694 7),(R u27 Z1547 27),Z2383,Z3446⟩,⟨Z889,Z1722,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z4034⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4157,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2829 u53 53)⟩,⟨Z554,(R (R Z1449 u25 25) u157 157),(R Z2219 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z746,Z1590,Z2410,Z3602⟩,⟨Z928,Z1752,Z2594,Z4055⟩⟩,⟨⟨(R u65 Z403 65),(R Z1184 u8 8),(R u71 Z2000 71),Z2875⟩,⟨Z580,Z1486,Z2262,Z3309⟩,⟨(R Z791 u72 72),Z1637,Z2430,Z3743⟩,⟨Z986,Z1789,(R Z2644 u123 123),Z4089⟩⟩,⟨⟨Z448,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R Z2059 u72 72),Z3052⟩,⟨(R u6 Z644 6),Z1519,Z2320,Z3376⟩,⟨Z852,(R u65 Z1685 65),Z2471,Z3871⟩,⟨Z1032,Z1834,Z2687,Z4109⟩⟩⟩,⟨⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R u70 Z1099 70),Z1905,(R u126 Z2794 126)⟩,⟨Z501,Z1415,(R (R Z2166 u110 110) u122 122),Z3211⟩,⟨(R u71 Z714 71),Z1563,Z2387,Z3491⟩,⟨(R Z897 u66 66),Z1730,Z2570,Z4038⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4164,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2839⟩,⟨Z562,Z1462,Z2250,(R u126 Z3294 126)⟩,⟨Z758,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2414,Z3633⟩,⟨(R (R Z949 u67 67) u91 91),Z1763,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4059⟩⟩,⟨⟨(R u65 Z412 65),Z1196,Z2005,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z612,(R Z1505 u62 62),Z2266,Z3319⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u1 Z1644 1),Z2435,Z3756⟩,⟨Z995,(R Z1797 u67 67),Z2675,Z4094⟩⟩,⟨⟨Z457,Z1303,(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z651 6),(R u126 Z1525 126),(R (R Z2327 u110 110) u125 125),Z3384⟩,⟨Z863,Z1698,(R Z2485 u110 110),Z4019⟩,⟨(R (R Z1054 u69 69) u117 117),Z1840,Z2691,Z4116⟩⟩⟩,⟨⟨⟨⟨Z187,Z4143,Z187,Z187⟩,Z1110,(R u6 Z1923 6),Z2806⟩,⟨(R (R Z521 u67 67) u91 91),Z1419,Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1575,Z2392,Z3517⟩,⟨(R u27 Z903 27),(R Z1741 u66 66),Z2580,(R (R Z4043 u53 53) u117 117)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1156 71),(R u7 Z1977 7),Z2850⟩,⟨Z566,(R Z1476 u125 125),Z2254,(R u126 Z3301 126)⟩,⟨Z772,Z1617,Z2419,Z3644⟩,⟨Z954,Z1773,Z2624,Z4079⟩⟩,⟨⟨Z428,(R u121 Z1249 121),Z2019,Z2896⟩,⟨Z619,Z1510,Z2270,Z3327⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),Z2450,Z3817⟩,⟨Z999,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2679,Z4098⟩⟩,⟨⟨Z466,(R Z1317 u122 122),(R u121 Z2102 121),(R Z3103 u123 123)⟩,⟨(R u70 Z664 70),(R u27 Z1535 27),Z2333,Z3390⟩,⟨Z873,Z1705,(R u121 Z2522 121),Z4023⟩,⟨(R u6 Z1069 6),Z1848,Z2695,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4127 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),(R (R Z1876 u5 5) u53 53),Z2765⟩,⟨Z474,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),Z2117,(R u126 Z3199 126)⟩,⟨(R Z682 u110 110),(R u27 Z1541 27),(R Z2353 u62 62),Z3422⟩,⟨Z882,(R Z1718 u2 2),Z2541,Z4028⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4152,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2815⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z1425 u91 91),Z2201,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z732 71),(R Z1585 u91 91),Z2401,Z3547⟩,⟨(R u27 Z916 27),Z1746,(R Z2591 u122 122),Z4051⟩⟩,⟨⟨(R u65 Z396 65),Z1174,(R u71 Z1994 71),Z2859⟩,⟨Z577,Z1481,Z2259,(R u126 Z3306 126)⟩,⟨(R Z786 u72 72),Z1634,Z2425,Z3691⟩,⟨Z981,Z1780,Z2636,Z4084⟩⟩,⟨⟨Z440,(R Z1263 u91 91),(R Z2034 u8 8),(R u121 Z2943 121)⟩,⟨(R Z631 u69 69),(R u126 Z1516 126),(R (R Z2298 u41 41) u173 173),Z3372⟩,⟨Z840,(R u65 Z1681 65),Z2467,Z3866⟩,⟨Z1009,Z1829,Z2684,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4133,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z1889,Z2791⟩,⟨(R u27 Z490 27),Z1412,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨(R u7 Z703 7),(R u27 Z1552 27),Z2384,Z3470⟩,⟨(R Z892 u66 66),Z1724,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z4035⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4158 u53 53) u117 117),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R Z2832 u53 53)⟩,⟨Z556,Z1456,(R Z2220 u123 123),(R u126 Z3291 126)⟩,⟨Z749,Z1595,Z2411,Z3603⟩,⟨Z931,Z1754,Z2613,Z4056⟩⟩,⟨⟨(R u65 Z405 65),(R Z1186 u8 8),(R u71 Z2002 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z601 u5 5),Z1487,Z2263,Z3315⟩,⟨Z792,Z1638,Z2431,Z3745⟩,⟨Z987,(R Z1794 u67 67),(R Z2645 u123 123),Z4090⟩⟩,⟨⟨Z450,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R Z2060 u72 72),Z3095⟩,⟨(R u6 Z647 6),(R u126 Z1520 126),(R (R Z2323 u110 110) u125 125),Z3378⟩,⟨Z854,Z1687,Z2480,Z4015⟩,⟨Z1035,Z1836,Z2688,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4140,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R u126 Z2796 126)⟩,⟨Z504,Z1416,(R Z2167 u122 122),(R u61 Z3225 61)⟩,⟨(R u71 Z717 71),Z1564,Z2388,Z3500⟩,⟨Z898,Z1731,Z2573,Z4040⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1152 71),(R u7 Z1967 7),Z2840⟩,⟨Z563,Z1466,Z2251,Z3295⟩,⟨(R Z760 u8 8),(R (R (R Z1612 u28 28) u64 64) u160 160),Z2415,Z3635⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1768 u3 3),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4062⟩⟩,⟨⟨Z417,Z1200,Z2011,Z2886⟩,⟨Z613,(R Z1506 u62 62),Z2267,Z3320⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),Z2437,Z3757⟩,⟨Z996,(R Z1798 u67 67),Z2676,Z4095⟩⟩,⟨⟨Z459,Z1307,(R u121 Z2096 121),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z653 6),(R u126 Z1526 126),(R Z2328 u125 125),Z3385⟩,⟨(R Z866 u2 2),Z1699,Z2486,Z4020⟩,⟨(R (R Z1055 u69 69) u117 117),Z1841,Z2692,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4146,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2811⟩,⟨(R (R Z524 u67 67) u91 91),Z1420,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3245⟩,⟨(R u71 Z726 71),Z1576,Z2393,Z3521⟩,⟨Z905,(R Z1742 u66 66),Z2583,Z4044⟩⟩,⟨⟨Z368,Z1158,(R u7 Z1978 7),(R Z2853 u117 117)⟩,⟨Z568,(R Z1477 u125 125),Z2255,(R u126 Z3302 126)⟩,⟨Z775,Z1620,Z2420,Z3645⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1774,Z2626,Z4080⟩⟩,⟨⟨Z431,(R u121 Z1251 121),Z2022,Z2903⟩,⟨Z622,(R u126 Z1511 126),Z2272,Z3328⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z1000,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2680,Z4101⟩⟩,⟨⟨(R Z468 u66 66),(R Z1318 u122 122),(R u121 Z2104 121),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u70 Z667 70),Z1536,Z2334,Z3412⟩,⟨Z875,Z1707,(R u121 Z2523 121),Z4024⟩,⟨(R u6 Z1071 6),Z1849,Z2696,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4128,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1086 70),Z1879,Z2766⟩,⟨(R u27 Z480 27),(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),Z2135,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨Z686,Z1543,(R Z2354 u62 62),Z3425⟩,⟨Z884,Z1720,Z2560,Z4031⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4153 u53 53) u117 117),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2823⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R Z1426 u91 91),Z2214,(R (R Z3260 u123 123) u125 125)⟩,⟨Z735,(R Z1586 u91 91),Z2406,Z3550⟩,⟨(R Z921 u3 3),Z1748,(R Z2592 u122 122),Z4052⟩⟩,⟨⟨(R u65 Z399 65),Z1178,(R u71 Z1997 71),Z2862⟩,⟨Z578,Z1482,Z2260,Z3307⟩,⟨(R Z787 u72 72),Z1635,Z2427,Z3696⟩,⟨Z984,Z1784,(R Z2641 u123 123),(R (R Z4085 u53 53) u117 117)⟩⟩,⟨⟨(R Z442 u2 2),Z1269,Z2038,(R u121 Z2944 121)⟩,⟨Z633,(R u126 Z1517 126),Z2315,Z3373⟩,⟨Z845,(R u65 Z1682 65),Z2468,Z3867⟩,⟨(R (R Z1027 u5 5) u53 53),Z1830,Z2685,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4134,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1095 70),(R (R Z1901 u69 69) u117 117),Z2792⟩,⟨(R u27 Z493 27),Z1413,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨(R u7 Z704 7),(R u27 Z1553 27),Z2385,Z3472⟩,⟨(R Z894 u66 66),Z1725,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4036⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4159 u53 53) u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R Z1952 u110 110),Z2837⟩,⟨Z557,Z1457,(R Z2221 u123 123),(R u126 Z3292 126)⟩,⟨Z752,Z1601,Z2412,Z3613⟩,⟨Z937,Z1757,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4057⟩⟩,⟨⟨(R u65 Z408 65),Z1190,(R u71 Z2003 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z602 u5 5),Z1492,Z2264,Z3317⟩,⟨(R u1 Z795 1),Z1639,Z2432,Z3746⟩,⟨Z990,(R Z1795 u67 67),(R Z2646 u123 123),Z4091⟩⟩,⟨⟨Z451,(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z2061 u72 72),Z3096⟩,⟨(R u6 Z648 6),(R u126 Z1522 126),(R (R Z2325 u110 110) u125 125),Z3380⟩,⟨Z856,Z1693,(R Z2482 u110 110),Z4016⟩,⟨Z1041,Z1837,Z2689,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4141,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R u126 Z2797 126)⟩,⟨Z507,Z1417,(R (R Z2168 u110 110) u122 122),(R u61 Z3227 61)⟩,⟨(R u71 Z720 71),Z1569,Z2389,Z3501⟩,⟨(R u27 Z900 27),Z1733,Z2577,Z4041⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1153 71),(R u7 Z1971 7),Z2841⟩,⟨Z564,Z1468,Z2252,Z3297⟩,⟨(R Z761 u8 8),(R (R (R Z1613 u28 28) u64 64) u160 160),Z2416,Z3641⟩,⟨Z951,(R Z1769 u3 3),Z2621,Z4077⟩⟩,⟨⟨Z421,(R Z1213 u72 72),Z2016,Z2887⟩,⟨Z616,Z1508,Z2268,Z3321⟩,⟨(R u65 Z824 65),(R u1 Z1653 1),Z2439,Z3810⟩,⟨Z997,Z1799,Z2677,Z4096⟩⟩,⟨⟨Z460,Z1309,(R u121 Z2098 121),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z656 u142 142),Z1528,Z2330,Z3386⟩,⟨(R Z868 u2 2),Z1701,(R Z2487 u110 110),Z4021⟩,⟨Z1057,Z1846,Z2693,(R (R Z4118 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4147,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2812⟩,⟨(R (R Z526 u67 67) u91 91),Z1421,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3246⟩,⟨(R u71 Z727 71),(R Z1581 u91 91),Z2394,Z3524⟩,⟨(R u27 Z907 27),(R Z1743 u66 66),Z2586,Z4047⟩⟩,⟨⟨(R u1 Z370 1),Z1163,(R Z1979 u167 167),(R Z2854 u117 117)⟩,⟨Z569,(R Z1478 u125 125),Z2256,(R u126 Z3303 126)⟩,⟨Z777,Z1622,Z2421,Z3651⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z1775,Z2627,Z4081⟩⟩,⟨⟨Z433,(R u121 Z1252 121),Z2025,Z2907⟩,⟨Z625,Z1512,Z2274,Z3352⟩,⟨(R u65 Z832 65),(R u65 Z1675 65),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨Z1001,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2681,Z4102⟩⟩,⟨⟨(R Z469 u66 66),(R Z1319 u122 122),(R u121 Z2106 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u70 Z670 70),Z1537,Z2336,Z3413⟩,⟨Z876,Z1710,(R u121 Z2528 121),Z4025⟩,⟨(R u6 Z1073 6),Z1850,Z2698,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1880,(R (R Z2777 u53 53) u62 62)⟩,⟨(R u27 Z484 27),(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨(R u7 Z691 7),Z1544,Z2382,Z3443⟩,⟨Z886,Z1721,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z4032⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4154,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2824⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z1428,(R Z2217 u123 123),(R Z3261 u125 125)⟩,⟨Z739,Z1587,Z2409,Z3551⟩,⟨Z925,Z1751,(R Z2593 u122 122),Z4053⟩⟩,⟨⟨(R u65 Z402 65),Z1181,(R u71 Z1999 71),Z2863⟩,⟨Z579,Z1483,Z2261,Z3308⟩,⟨(R Z789 u72 72),Z1636,Z2429,Z3742⟩,⟨Z985,Z1786,(R Z2642 u123 123),Z4086⟩⟩,⟨⟨(R Z443 u2 2),(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),Z2048,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z638 6),Z1518,Z2317,Z3375⟩,⟨Z850,(R u65 Z1684 65),Z2469,Z3868⟩,⟨Z1031,Z1833,Z2686,(R (R Z4108 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4135 u53 53) u117 117),Z141,Z141⟩,(R u70 Z1097 70),(R (R Z1902 u69 69) u117 117),(R u126 Z2793 126)⟩,⟨(R Z496 u3 3),Z1414,(R (R Z2164 u110 110) u122 122),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R u7 Z706 7),Z1562,Z2386,Z3488⟩,⟨(R Z896 u66 66),Z1727,Z2568,Z4037⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4161 u53 53) u117 117),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z1958,Z2838⟩,⟨Z560,Z1460,(R Z2222 u123 123),(R u126 Z3293 126)⟩,⟨Z755,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2413,Z3632⟩,⟨(R (R Z945 u67 67) u91 91),Z1760,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R (R Z4058 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z411 65),Z1194,(R u71 Z2004 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z610,Z1493,Z2265,Z3318⟩,⟨(R u1 Z798 1),Z1640,Z2433,Z3749⟩,⟨Z993,(R Z1796 u67 67),Z2674,Z4092⟩⟩,⟨⟨Z454,Z1300,(R Z2062 u72 72),Z3097⟩,⟨(R u6 Z650 6),(R u126 Z1523 126),(R (R Z2326 u110 110) u125 125),Z3382⟩,⟨Z860,Z1696,(R Z2484 u110 110),Z4018⟩,⟨(R (R Z1053 u69 69) u117 117),Z1839,Z2690,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4142 u53 53) u117 117),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R Z2802 u117 117)⟩,⟨Z513,Z1418,(R (R Z2169 u110 110) u122 122),Z3231⟩,⟨(R u71 Z721 71),Z1570,Z2390,Z3505⟩,⟨Z902,Z1736,Z2579,Z4042⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1155 71),(R u7 Z1976 7),Z2849⟩,⟨Z565,Z1471,Z2253,Z3300⟩,⟨Z771,Z1614,Z2418,Z3642⟩,⟨Z952,(R Z1772 u3 3),Z2623,Z4078⟩⟩,⟨⟨Z424,(R Z1215 u72 72),Z2017,Z2890⟩,⟨Z618,Z1509,Z2269,Z3323⟩,⟨(R u65 Z826 65),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2444,Z3816⟩,⟨Z998,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2678,(R (R Z4097 u53 53) u117 117)⟩⟩,⟨⟨Z463,Z1312,(R u121 Z2100 121),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1534,Z2331,Z3388⟩,⟨Z872,Z1704,(R u121 Z2516 121),Z4022⟩,⟨(R u6 Z1060 6),Z1847,Z2694,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4148 u53 53) u117 117),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R Z1926 u166 166),Z2813⟩,⟨Z527,(R Z1423 u91 91),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3247⟩,⟨(R u71 Z729 71),(R Z1582 u91 91),Z2395,Z3545⟩,⟨Z911,(R Z1744 u66 66),(R Z2588 u122 122),Z4049⟩⟩,⟨⟨(R u1 Z373 1),Z1168,(R u71 Z1988 71),(R Z2855 u117 117)⟩,⟨Z574,(R Z1479 u125 125),Z2257,(R u126 Z3304 126)⟩,⟨Z778,Z1623,Z2422,Z3661⟩,⟨Z979,Z1777,Z2630,Z4082⟩⟩,⟨⟨Z434,(R u121 Z1260 121),Z2028,Z2910⟩,⟨(R Z627 u69 69),Z1513,Z2275,Z3353⟩,⟨(R u65 Z834 65),(R u65 Z1676 65),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨Z1002,Z1827,Z2682,Z4103⟩⟩,⟨⟨(R Z472 u66 66),(R Z1320 u122 122),(R u121 Z2107 121),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u70 Z673 70),(R u27 Z1539 27),Z2340,Z3415⟩,⟨Z878,(R Z1715 u2 2),(R u121 Z2529 121),Z4026⟩,⟨(R u6 Z1074 6),Z1851,Z2699,Z4125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)

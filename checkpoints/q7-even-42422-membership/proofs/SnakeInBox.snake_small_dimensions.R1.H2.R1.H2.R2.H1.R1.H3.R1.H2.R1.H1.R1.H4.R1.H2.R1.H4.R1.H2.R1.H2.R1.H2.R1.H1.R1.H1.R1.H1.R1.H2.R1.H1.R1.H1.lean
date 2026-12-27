import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727731888189) (lf 57349) (lf 57349)) (node (lf 10478020865789331144716) (lf 3342715) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 17114325167) (lf 68725987057741)) (node (node (lf 84122371432583) (lf 3358983) (lf 84122371432583) (lf 84122371432583)) (lf 57727112241189) (lf 110514274869385) (lf 876647)) (node (node (lf 95118293049483) (lf 3375405) (lf 95118293049483) (lf 95118293049483)) (lf 11142328850567594819598) (lf 131405532717255) (lf 16846250155)) (node (node (lf 46731190542357) (lf 3227987) (lf 46731190542357) (lf 46731190542357)) (lf 12416639143) (lf 1761367) (lf 1657386792662171752))) (node (node (node (lf 78582687194285503361908741) (lf 70927023726687) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 4228046863) (lf 3342721) (lf 4228046863) (lf 4228046863)) (lf 46734412128261) (lf 121510330736797)) (node (node (lf 6198790635083801870468) (lf 3293461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 828759099802173576) (lf 58829040082955) (lf 6778560549)) (node (node (lf 1171471) (lf 3326259) (lf 1171471) (lf 1171471)) (lf 11879686313) (lf 123709085573325) (lf 59930162339885)) (node (node (lf 1677910023) (lf 3318163) (lf 1677910023) (lf 1677910023)) (lf 12416639145) (lf 16577650887) (lf 16443547861))) (node (node (node (lf 4764852231) (lf 140204310388959) (lf 4764852231) (lf 4764852231)) (lf 55528894275589) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 10403029131) (lf 3293467) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 59929625468997) (lf 6912794663)) (node (node (lf 96216999387275) (lf 3350935) (lf 96216999387275) (lf 96216999387275)) (lf 1532087) (lf 123709085524113) (lf 61029808201775)) (node (node (lf 48929945346057) (lf 3539301) (lf 48929945346057) (lf 48929945346057)) (lf 8254873627) (lf 14564384969) (lf 16577650871))) (node (node (node (lf 13745036271623) (lf 3195139) (lf 13745036271623) (lf 13745036271623)) (lf 30239321546759) (lf 127007083520135) (lf 1843297)) (node (node (lf 42334217674763) (lf 3326245) (lf 42334217674763) (lf 42334217674763)) (lf 90673421238057828838834188) (lf 936861435992506508) (lf 1925227)) (node (node (lf 1224988445433233416) (lf 3244363) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 16443187381) (lf 5973385237) (lf 140203773452495)) (node (node (lf 3959660571) (lf 3277173) (lf 3959660571) (lf 3959660571)) (lf 11658617006051033448476) (lf 6376087627) (lf 68727732002875)))) (node (node (node (node (lf 1106053) (lf 68727329235005) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038557708) (lf 3506557) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12819308721) (lf 51132995575837)) (node (node (lf 110511187370119) (lf 3358987) (lf 110511187370119) (lf 110511187370119)) (lf 57728185999397) (lf 972891882211819716) (lf 1925351)) (node (node (lf 95117487743109) (lf 3522861) (lf 95117487743109) (lf 95117487743109)) (lf 7010555477762724118670) (lf 131405532717199) (lf 62129722712109)) (node (node (lf 46731190509573) (lf 3424597) (lf 46731190509573) (lf 46731190509573)) (lf 12819292311) (lf 5973401623) (lf 132507191877809))) (node (node (node (lf 13221568645) (lf 115457138711704186634747998) (lf 13221568645) (lf 13221568645)) (node (lf 1288081174635429910) (lf 1376296) (lf 1288081174635429910) (lf 1288081174635429910)) (lf 11953940565911115702276) (lf 1135030266232471708)) (node (node (lf 7379454317793767399556) (lf 3277079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 25841543503883) (lf 12175328513094859710474) (lf 15369543845)) (node (node (lf 25839664226311) (lf 3522869) (lf 25839664226311) (lf 25839664226311)) (lf 16174686381) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 3691175943) (lf 3473761) (lf 3691175943) (lf 3691175943)) (lf 1515701) (lf 53332287348809) (lf 139104664330421))) (node (node (node (lf 79187223900077411688054791) (lf 1148555360443678910) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 95119098552453) (lf 56629748359175) (lf 6376054863)) (node (node (lf 11476787339) (lf 3440925) (lf 11476787339) (lf 11476787339)) (lf 33538124898341) (lf 12249052438445024641036) (lf 16577781927)) (node (node (lf 113811198713999) (lf 3293509) (lf 113811198713999) (lf 113811198713999)) (lf 3825639461) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 10330428896601853558792) (lf 3260781) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16845889723) (lf 15101272277) (lf 16577667257))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (lf 10847144912192706764806) (lf 127008023044231) (lf 1585320401457348696)) (node (node (lf 24740957921293) (lf 3326247) (lf 24740957921293) (lf 24740957921293)) (lf 96768634470564) (lf 1695823) (lf 7315742763)) (node (node (lf 97316510998665) (lf 3375437) (lf 97316510998665) (lf 97316510998665)) (lf 1499191) (lf 7852433477) (lf 9372026984762366017742)) (node (node (lf 10404369013426366930954) (lf 3252619) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1564735) (lf 8255135771) (lf 13946306041455445885018)))) (node (node (node (node (lf 1089541) (lf 114852675792889672121417788) (lf 1089541) (lf 1089541)) (node (lf 120956816408724) (lf 3408255) (lf 120956816408724) (lf 120956816408724)) (lf 1556656) (lf 105181121531399715726983196)) (node (node (lf 110510650499205) (lf 3375377) (lf 110510650499205) (lf 110510650499205)) (lf 10920940888539839889416) (lf 972891882211819656) (lf 7852597349)) (node (node (lf 112711552868493) (lf 3457327) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 131406606491791) (lf 68727060930661)) (node (node (lf 10182981059645553156100) (lf 3359067) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 9076653869361651826838) (lf 7986667543) (lf 16174940336))) (node (node (node (lf 11074183301) (lf 115457138711701987074490430) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1671244) (lf 1351717) (lf 1351717)) (lf 125908377215173) (lf 69825498701915)) (node (node (lf 2885787659) (lf 3408153) (lf 2885787659) (lf 2885787659)) (lf 58827026554891) (lf 113813212455051) (lf 7986815079)) (node (node (lf 43433863553039) (lf 3211577) (lf 43433863553039) (lf 43433863553039)) (lf 16174686353) (lf 132505178595473) (lf 62129856897103)) (node (node (lf 118207768879239) (lf 3162467) (lf 118207768879239) (lf 118207768879239)) (lf 1515673) (lf 53332287332377) (lf 1684415537855905878))) (node (node (node (lf 13355786375) (lf 70927023841393) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 12027736550504854519879) (lf 123710025162959)) (node (node (lf 13624500363) (lf 3359007) (lf 13624500363) (lf 13624500363)) (lf 59926403964941) (lf 121509793849541) (lf 62129454243881)) (node (node (lf 927820697673220230) (lf 3293511) (lf 927820697673220230) (lf 927820697673220230)) (lf 4094074901) (lf 745557) (lf 132507192058063)) (node (node (lf 10330573028832560971784) (lf 3375473) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1126004372998013082) (lf 15101272265) (lf 135256306548920))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 40133315338245) (lf 40133315338245)) (lf 127005338443943) (lf 57730333745223) (lf 1585337444088905816)) (node (node (lf 42333143932933) (lf 3457321) (lf 42333143932933) (lf 42333143932933)) (lf 96768634421388) (lf 12322920480632667160590) (lf 8255266891)) (node (node (lf 936828446616682632) (lf 3539277) (lf 936828446616682632) (lf 936828446616682632)) (lf 7986421815) (lf 14832836821) (lf 9372026984762097385646)) (node (node (lf 15944730714125) (lf 3449251) (lf 15944730714125) (lf 15944730714125)) (lf 4228309039) (lf 68725987057755) (lf 140204713140459)))) (node (node (node (node (lf 4630618117) (lf 139105000128732) (lf 4630618117) (lf 4630618117)) (node (lf 4228079639) (lf 3178881) (lf 4228079639) (lf 4228079639)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 92919001391241) (lf 3490065) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222821) (lf 58829174317131) (lf 7315693637)) (node (node (lf 112711552966797) (lf 3195187) (lf 112711552966797) (lf 112711552966797)) (lf 11879702697) (lf 8781650092566125297806) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 1405154423445291048) (lf 14564384919) (lf 1675403389523623988))) (node (node (node (lf 1006706695) (lf 140204578889919) (lf 1006706695) (lf 1006706695)) (node (lf 29139809902597) (lf 2064508) (lf 29139809902597) (lf 29139809902597)) (lf 954875284611965060) (lf 6510338135)) (node (node (lf 5033385995) (lf 3522841) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 1679437) (lf 7449927751)) (node (node (lf 5301723143) (lf 3178813) (lf 5301723143) (lf 5301723143)) (lf 483383) (lf 132506252353741) (lf 62129856700463)) (node (node (lf 13745439023113) (lf 3309923) (lf 13745439023113) (lf 13745439023113)) (lf 4094124059) (lf 12691760790363645214744) (lf 17114783959))) (node (node (node (lf 13355901063) (lf 1729453183866994800) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 127007486189767) (lf 123160269340878)) (node (node (lf 24740152582155) (lf 3490079) (lf 24740152582155) (lf 24740152582155)) (lf 11068316684945203691532) (lf 121510062301325) (lf 57731139051561)) (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (lf 7852171285) (lf 1753300) (lf 132507191861423)) (node (node (lf 972878684850667656) (lf 3482023) (lf 972878684850667656) (lf 972878684850667656)) (lf 33538661785629) (lf 8265118743802991411352) (lf 2056315))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981128999046) (lf 12101532526851584983048) (lf 123709958062288)) (node (node (lf 81000834017453136196747268) (lf 3244331) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 11142112669538808283150) (lf 122609573945547) (lf 16846282987)) (node (node (lf 936845489248239752) (lf 3490127) (lf 936845489248239752) (lf 936845489248239752)) (lf 7986405415) (lf 14832803989) (lf 70926084202601)) (node (node (lf 51129237069837) (lf 3219847) (lf 51129237069837) (lf 51129237069837)) (lf 12819325103) (lf 68725718605853) (lf 139654822969530))))) (node (node (node (node (node (lf 90117) (lf 70926889492573) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 3391869) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 140200551866543) (lf 53332555702301)) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 31338833174537) (lf 114912455614601) (lf 194620672491620)) (node (node (lf 112710479093899) (lf 3391789) (lf 112710479093899) (lf 112710479093899)) (lf 131404458746027) (lf 113813078204559) (lf 15772246187)) (node (node (lf 46730922074117) (lf 3277139) (lf 46730922074117) (lf 46730922074117)) (lf 12416639127) (lf 6376071255) (lf 1657395039200723052))) (node (node (node (lf 9463472261) (lf 70927023726655) (lf 9463472261) (lf 9463472261)) (node (lf 6375530511) (lf 1179664) (lf 6375530511) (lf 6375530511)) (lf 55530505150469) (lf 139103053717661)) (node (node (lf 7379382255801213173892) (lf 3326229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828759099802157192) (lf 58829979639883) (lf 107598678076773038304034852)) (node (node (lf 1140973579) (lf 3391797) (lf 1140973579) (lf 1140973579)) (lf 97318390276241) (lf 132505178595533) (lf 68726792233005)) (node (node (lf 3691192343) (lf 3375457) (lf 3691192343) (lf 3691192343)) (lf 12416639129) (lf 16577650839) (lf 16443547829))) (node (node (node (lf 2617434119) (lf 140204310388927) (lf 2617434119) (lf 2617434119)) (lf 10773348927599102173188) (lf 56630151028807) (lf 6376087631)) (node (node (lf 11476770955) (lf 3326235) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 51132458639373) (lf 16577847527)) (node (node (lf 113809185431691) (lf 3547567) (lf 113809185431691) (lf 113809185431691)) (lf 12483739828) (lf 132505178546321) (lf 69826438094895)) (node (node (lf 48932092846103) (lf 3211625) (lf 48932092846103) (lf 48932092846103)) (lf 94905178124558541550600218) (lf 119311441666201) (lf 1144050110474928310))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 22541129293831) (lf 22541129293831)) (lf 56627600613383) (lf 127008023109831) (lf 70925010329689)) (node (node (lf 15944059559941) (lf 3211559) (lf 15944059559941) (lf 15944059559941)) (lf 11068532865973856010252) (lf 990906280989769868) (lf 7449976939)) (node (node (lf 149534722342924) (lf 3260747) (lf 149534722342924) (lf 149534722342924)) (lf 12148056213) (lf 6241820741) (lf 140203773452463)) (node (node (lf 6107144219) (lf 3309941) (lf 6107144219) (lf 6107144219)) (lf 11658900734477227950124) (lf 8255168603) (lf 69827243630683)))) (node (node (node (node (lf 1138821) (lf 114852675792889672658419804) (lf 1138821) (lf 1138821)) (node (lf 121506572181645) (lf 3539325) (lf 121506572181645) (lf 121506572181645)) (lf 12752191664) (lf 68725718556701)) (node (node (lf 110512261111943) (lf 3178765) (lf 110512261111943) (lf 110512261111943)) (lf 57727112224777) (lf 7969930299079227113608) (lf 15705358564)) (node (node (lf 112709673787525) (lf 3359023) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715651750) (lf 131406606491847) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 16577454263) (lf 6376054855) (lf 16175186128))) (node (node (node (lf 10000375941) (lf 115457138711704186634747966) (lf 10000375941) (lf 10000375941)) (node (lf 1288081174635429902) (lf 1409068) (lf 1288081174635429902) (lf 1288081174635429902)) (lf 117111747322053) (lf 1135028616360984732)) (node (node (lf 1138699) (lf 3293463) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 12175328519691929477130) (lf 134155788124324)) (node (node (lf 43431850270727) (lf 3473719) (lf 43431850270727) (lf 43431850270727)) (lf 132503030833297) (lf 114912858284177) (lf 62129856929871)) (node (node (lf 5838659591) (lf 3490145) (lf 5838659591) (lf 5838659591)) (lf 12416622761) (lf 53332287348761) (lf 1135041811574325428))) (node (node (node (lf 9597689991) (lf 1148555360443547838) (lf 9597689991) (lf 9597689991)) (lf 125905692598437) (lf 56630687948871) (lf 8523604055)) (node (node (lf 13624270987) (lf 3473693) (lf 13624270987) (lf 13624270987)) (lf 59926403964965) (lf 12249124496039062568972) (lf 15503777959)) (node (node (lf 113811198697611) (lf 3342661) (lf 113811198697611) (lf 113811198697611)) (lf 3825639445) (lf 8855446076609906933904) (lf 132507192090831)) (node (node (lf 10330573011789929414664) (lf 3244399) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12550758555) (lf 14564368585) (lf 16443449529))) (node (node (node (lf 40134925950983) (lf 3293443) (lf 40134925950983) (lf 40134925950983)) (lf 10847144912193109417990) (lf 1035945575865442438) (lf 12987084341976450695256)) (node (node (lf 42333143965709) (lf 3375401) (lf 42333143965709) (lf 42333143965709)) (lf 792728653582860428) (lf 61028197556295) (lf 8255299691)) (node (node (lf 114908697043081) (lf 3391821) (lf 114908697043081) (lf 114908697043081)) (lf 4228325431) (lf 5704818709) (lf 9372026984762366017710)) (node (node (lf 12483526811) (lf 3277175) (lf 12483526811) (lf 12483526811)) (lf 4228341807) (lf 104576584825608357357895706) (lf 13946306041455445884986)))) (node (node (node (node (lf 872488965) (lf 114852565098911132447113276) (lf 872488965) (lf 872488965)) (node (lf 120956816408716) (lf 3473791) (lf 120956816408716) (lf 120956816408716)) (lf 1507504) (lf 123709890928845)) (node (node (lf 92919001325701) (lf 3408145) (lf 92919001325701) (lf 92919001325701)) (lf 10920940896786378440712) (lf 972891882211803272) (lf 7047258181)) (node (node (lf 95118293049477) (lf 3506479) (lf 95118293049477) (lf 95118293049477)) (lf 97318524526761) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 86321931657349) (lf 3391835) (lf 86321931657349) (lf 86321931657349)) (lf 1515577) (lf 14967054551) (lf 2007157))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 1687630) (lf 29140078370853) (lf 29140078370853)) (lf 125908377247941) (lf 6510338139)) (node (node (lf 5033271307) (lf 3424537) (lf 5033271307) (lf 5033271307)) (lf 10994736874783114616842) (lf 129206509461643) (lf 7047274567)) (node (node (lf 3154239499) (lf 3277113) (lf 3154239499) (lf 3154239499)) (lf 8855234388183685070992) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 100065759912070) (lf 3195235) (lf 100065759912070) (lf 100065759912070)) (lf 12416524441) (lf 48933972287513) (lf 1684411688424226870))) (node (node (node (lf 10134610055) (lf 70927023841377) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 12027736550504451858438) (lf 140202833862871)) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 59927477723173) (lf 112713566560397) (lf 57731273269289)) (node (node (lf 927837190414786698) (lf 3342663) (lf 927837190414786698) (lf 927837190414786698)) (lf 7852236853) (lf 745559) (lf 132507192058031)) (node (node (lf 972861642219094152) (lf 3408241) (lf 972861642219094152) (lf 972861642219094152)) (lf 33539064438813) (lf 123709622395033) (lf 135256306548920))) (node (node (node (lf 22541666164741) (lf 3391749) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 57730333745221) (lf 1013431976714764496)) (node (node (lf 42334217674757) (lf 3506473) (lf 42334217674757) (lf 42334217674757)) (lf 1433647) (lf 12322920488879339945998) (lf 8255266859)) (node (node (lf 7674638247921714299016) (lf 3359055) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228309015) (lf 14564368581) (lf 9372022478413690945710)) (node (node (lf 33537051025429) (lf 3162491) (lf 33537051025429) (lf 33537051025429)) (lf 69823216672815) (lf 53332555816989) (lf 140204713140411)))) (node (node (node (node (lf 2483200005) (lf 16980590812) (lf 2483200005) (lf 2483200005)) (node (lf 6375563287) (lf 3211649) (lf 6375563287) (lf 6375563287)) (lf 42336097181701) (lf 123709890863261)) (node (node (lf 110511187435657) (lf 3522833) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802173604) (lf 43435877294091) (lf 7315693605)) (node (node (lf 6346382602072256233604) (lf 3227955) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 132503030849705) (lf 8781650092566125265038) (lf 62129722466349)) (node (node (lf 954862087250813060) (lf 3293533) (lf 954862087250813060) (lf 954862087250813060)) (lf 1405154423445291032) (lf 14967038151) (lf 16980549861))) (node (node (node (lf 1543577607) (lf 140204578824415) (lf 1543577607) (lf 1543577607)) (node (lf 55528894308389) (lf 2080894) (lf 55528894308389) (lf 55528894308389)) (lf 1026937276696404100) (lf 69825498701903)) (node (node (lf 5033517067) (lf 3195163) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 51132458688581) (lf 7449927719)) (node (node (lf 43433863536647) (lf 3195197) (lf 43433863536647) (lf 43433863536647)) (lf 168229171806260) (lf 123709085556881) (lf 69826438324271)) (node (node (lf 31337759301653) (lf 3342691) (lf 31337759301653) (lf 31337759301653)) (lf 4228341803) (lf 123709622509769) (lf 17114783927))) (node (node (node (lf 13356032135) (lf 1729453183866994784) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 113812943986823) (lf 139653010940118)) (node (node (lf 42332338626571) (lf 3522847) (lf 42332338626571) (lf 42332338626571)) (lf 11068532865973856059428) (lf 121509793800333) (lf 62129453998121)) (node (node (lf 9346855575561) (lf 3457353) (lf 9346855575561) (lf 9346855575561)) (lf 93091568025198314593222676) (lf 1744981) (lf 140203773485263)) (node (node (lf 972878684850651272) (lf 3506545) (lf 972878684850651272) (lf 972878684850651272)) (lf 68723570810925) (lf 6376104027) (lf 69827377979499))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652230) (lf 12101532535098123534344) (lf 123709823844560)) (node (node (lf 86321394720907) (lf 3260715) (lf 86321394720907) (lf 86321394720907)) (lf 11142328850567594852390) (lf 131405666967755) (lf 16040943819)) (node (node (lf 1220629) (lf 3539279) (lf 1220629) (lf 1220629)) (lf 7986405399) (lf 16443416773) (lf 70926084186217)) (node (node (lf 51131384569883) (lf 3244411) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 53332555767885) (lf 2072701))))) (node (node (node (node (node (lf 90119) (lf 70926889492541) (lf 90119) (lf 90119)) (node (lf 10478164998020038606868) (lf 3416479) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 140200551833775) (lf 68725987057693)) (node (node (lf 110510650499207) (lf 3424519) (lf 110510650499207) (lf 110510650499207)) (lf 57728185999399) (lf 119310502109321) (lf 1892581)) (node (node (lf 112711552835723) (lf 3457325) (lf 112711552835723) (lf 112711552835723)) (lf 131403384971407) (lf 131406606491851) (lf 68727060930667)) (node (node (lf 46732801155093) (lf 3293523) (lf 46732801155093) (lf 46732801155093)) (lf 16577405111) (lf 5973401671) (lf 1657395039200723048))) (node (node (node (lf 10000343173) (lf 69827243663455) (lf 10000343173) (lf 10000343173)) (node (lf 1288063580033433614) (lf 1245208) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 11953940565911115726917) (lf 139103053652125)) (node (node (lf 7379454317793297612932) (lf 3211543) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1400875) (lf 50033081278475) (lf 16443547845)) (node (node (lf 25839664226315) (lf 3473717) (lf 25839664226315) (lf 25839664226315)) (lf 132503030833321) (lf 114912858316945) (lf 110016824868412175078228012)) (node (node (lf 5838675991) (lf 3408225) (lf 5838675991) (lf 5838675991)) (lf 12416622761) (lf 9076798002144061472918) (lf 16443416757))) (node (node (node (lf 4764917767) (lf 140204310257855) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370608644) (lf 43435608825863) (lf 8523604059)) (node (node (lf 13624254603) (lf 3375389) (lf 13624254603) (lf 13624254603)) (lf 1053944579064422538) (lf 59928551661581) (lf 16040911047)) (node (node (lf 96216999387271) (lf 3178821) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 132506252353681) (lf 110621361578709332567834702)) (node (node (lf 48929945329673) (lf 3391851) (lf 48929945329673) (lf 48929945329673)) (lf 12819325099) (lf 14564384921) (lf 16577896665))) (node (node (node (lf 40133315338247) (lf 3227907) (lf 40133315338247) (lf 40133315338247)) (lf 30239724199943) (lf 118211393151111) (lf 70925010313305)) (node (node (lf 24740152582149) (lf 3260711) (lf 24740152582149) (lf 24740152582149)) (lf 97318390292645) (lf 990904631520952460) (lf 8255283307)) (node (node (lf 149534722342920) (lf 3293515) (lf 149534722342920) (lf 149534722342920)) (lf 16443154597) (lf 7852499029) (lf 131407143362735)) (node (node (lf 6107127819) (lf 3211639) (lf 6107127819) (lf 6107127819)) (lf 11658900734477227950108) (lf 8255135819) (lf 69827243499579)))) (node (node (node (node (lf 1138823) (lf 114852675792889672658419772) (lf 1138823) (lf 1138823)) (node (lf 86321998758028) (lf 3359103) (lf 86321998758028) (lf 86321998758028)) (lf 12752191664) (lf 68725718491165)) (node (node (lf 84122371432581) (lf 3326221) (lf 84122371432581) (lf 84122371432581)) (lf 57728185999369) (lf 936859236700815496) (lf 1876069)) (node (node (lf 95118293082253) (lf 3408175) (lf 95118293082253) (lf 95118293082253)) (lf 8781442908838841073806) (lf 122609439662223) (lf 68726792478765)) (node (node (lf 46732801122309) (lf 3178841) (lf 46732801122309) (lf 46732801122309)) (lf 16577388711) (lf 7986667591) (lf 16175186096))) (node (node (node (lf 11074117765) (lf 115457138711704186634616894) (lf 11074117765) (lf 11074117765)) (node (lf 1288081174635397134) (lf 1425454) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 125907840344261) (lf 1826911)) (node (node (lf 1006739467) (lf 3326231) (lf 1006739467) (lf 1006739467)) (lf 32438747488267) (lf 12175328519692063694858) (lf 1892455)) (node (node (lf 3154255887) (lf 3506487) (lf 3154255887) (lf 3154255887)) (lf 11879653521) (lf 132506252353743) (lf 62129856929839)) (node (node (lf 5838921751) (lf 3514795) (lf 5838921751) (lf 5838921751)) (lf 12416622745) (lf 48934106505241) (lf 2023543))) (node (node (node (lf 10134560903) (lf 1148555359906676926) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 47834057990151) (lf 8523604047)) (node (node (lf 11476885643) (lf 3490077) (lf 11476885643) (lf 11476885643)) (lf 33538124898317) (lf 12249124504285601153036) (lf 1108016365720617126)) (node (node (lf 113811198697607) (lf 3211591) (lf 113811198697607) (lf 113811198697607)) (lf 7852204085) (lf 8855446076609772716176) (lf 132507192090799)) (node (node (lf 10330573028832560988180) (lf 3260783) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16845856939) (lf 119311307448473) (lf 16510779608))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (lf 100617059377319) (lf 1646665) (lf 1585337444088922204)) (node (node (lf 42334217707533) (lf 3408169) (lf 42334217707533) (lf 42334217707533)) (lf 96768634470540) (lf 12322920488879339946054) (lf 7449960523)) (node (node (lf 114910844559501) (lf 3457357) (lf 114910844559501) (lf 114910844559501)) (lf 3825655847) (lf 7852433429) (lf 8855513644349823500462)) (node (node (lf 12483518602) (lf 3309943) (lf 12483518602) (lf 12483518602)) (lf 69823216705583) (lf 1810525) (lf 13946297033705294348346)))) (node (node (node (node (lf 1409392645) (lf 114852675792886373586534460) (lf 1409392645) (lf 1409392645)) (node (lf 120956816359564) (lf 3506559) (lf 120956816359564) (lf 120956816359564)) (lf 1613893) (lf 139103322218709)) (node (node (lf 110511187370117) (lf 3440913) (lf 110511187370117) (lf 110511187370117)) (lf 10920940896786378424328) (lf 1663051) (lf 7047258149)) (node (node (lf 112710479093893) (lf 3522863) (lf 112710479093893) (lf 112710479093893)) (lf 11879702701) (lf 8191291231262545068174) (lf 62129722662957)) (node (node (lf 99516339658901) (lf 3539291) (lf 99516339658901) (lf 99516339658901)) (lf 31339772715033) (lf 14564384967) (lf 68727329300565))) (node (node (node (lf 13221798021) (lf 140204578889967) (lf 13221798021) (lf 13221798021)) (node (lf 24741763391493) (lf 1835104) (lf 24741763391493) (lf 24741763391493)) (lf 117111747289221) (lf 53332690001999)) (node (node (lf 5033287691) (lf 3473689) (lf 5033287691) (lf 5033287691)) (lf 10994736881380184383498) (lf 128656552321162) (lf 7047274535)) (node (node (lf 5301723147) (lf 3473723) (lf 5301723147) (lf 5301723147)) (lf 450613) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 117659959222406) (lf 3228003) (lf 117659959222406) (lf 117659959222406)) (lf 1531963) (lf 53332287234073) (lf 13798732086115580952630))) (node (node (node (lf 11208351879) (lf 70927023743073) (lf 11208351879) (lf 11208351879)) (lf 1026919682362613892) (lf 12027736550504854511622) (lf 140202833862863)) (node (node (lf 1155085) (lf 3440927) (lf 1155085) (lf 1155085)) (lf 59926403915789) (lf 121509793849485) (lf 62129454227529)) (node (node (lf 927837190414786694) (lf 3375433) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557072917) (lf 185823505596500) (lf 140203907735759)) (node (node (lf 972878684850667668) (lf 3441009) (lf 972878684850667668) (lf 972878684850667668)) (lf 68723570860077) (lf 15101272217) (lf 16510550200))) (node (node (node (lf 40133852209157) (lf 3424517) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 12101532535098123534404) (lf 123709958095064)) (node (node (lf 42334217805837) (lf 3522857) (lf 42334217805837) (lf 42334217805837)) (lf 61027123585067) (lf 12322920488879339913230) (lf 7181262891)) (node (node (lf 936845489248256140) (lf 3408207) (lf 936845489248256140) (lf 936845489248256140)) (lf 7986470967) (lf 14832804037) (lf 1974385)) (node (node (lf 51129237069845) (lf 3187075) (lf 51129237069845) (lf 51129237069845)) (lf 8523341879) (lf 68725718605901) (lf 139105067163835)))) (node (node (node (node (lf 4630683653) (lf 16980541660) (lf 4630683653) (lf 4630683653)) (node (lf 6375563279) (lf 3277185) (lf 6375563279) (lf 6375563279)) (lf 46734143692805) (lf 139103322218653)) (node (node (lf 110512261177481) (lf 3178773) (lf 110512261177481) (lf 110512261177481)) (lf 792726454291169416) (lf 58829979623499) (lf 7852564549)) (node (node (lf 7527046286980775231620) (lf 3277107) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11879702673) (lf 8781650092016033906830) (lf 68726792429645)) (node (node (lf 954862087519248516) (lf 3211615) (lf 954862087519248516) (lf 954862087519248516)) (lf 1515703) (lf 16577716439) (lf 16980549845))) (node (node (node (lf 2617319431) (lf 140204578824383) (lf 2617319431) (lf 2617319431)) (lf 55528088969221) (lf 1026937276964839556) (lf 6510338127)) (node (node (lf 80396297311661228071944203) (lf 3244315) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 129204361732267) (lf 59929625469003) (lf 7986798663)) (node (node (lf 5301985295) (lf 3244349) (lf 5301985295) (lf 5301985295)) (lf 1499317) (lf 132505178579089) (lf 61030076637231)) (node (node (lf 48929945346069) (lf 3391845) (lf 48929945346069) (lf 48929945346069)) (lf 4228341787) (lf 15101272279) (lf 16577781975))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841275035655) (lf 127008023060679) (lf 139653010940110)) (node (node (lf 24740957888523) (lf 3178789) (lf 24740957888523) (lf 24740957888523)) (lf 11068532857727317475340) (lf 990906280989769924) (lf 13282160193960349040680)) (node (node (lf 1224988445433233416) (lf 3539273) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12416622757) (lf 6241853525) (lf 140203773485231)) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 6241869899) (lf 69827377979483))) (node (node (node (lf 40134926016521) (lf 3522821) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 12101532535098123517960) (lf 843877)) (node (node (lf 95117487743115) (lf 3309867) (lf 95117487743115) (lf 95117487743115)) (lf 11142328842320922066958) (lf 114912858267791) (lf 16040943787)) (node (node (lf 15944596496389) (lf 3162451) (lf 15944596496389) (lf 15944596496389)) (lf 93696104730989123407757334) (lf 14295802005) (lf 13577380161132323242088)) (node (node (lf 33537050976269) (lf 3277179) (lf 33537050976269) (lf 33537050976269)) (lf 12819292335) (lf 68725987057749) (lf 70926889607277))))) (node (node (node (node (node (lf 141837671120900) (lf 70926889361469) (lf 141837671120900) (lf 141837671120900)) (node (lf 10478164998020038606860) (lf 3473789) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1144019321196298414) (lf 68725718556749)) (node (node (lf 92919001325703) (lf 3490055) (lf 92919001325703) (lf 92919001325703)) (lf 57727112241161) (lf 119311039013001) (lf 1925349)) (node (node (lf 86321394720901) (lf 3506477) (lf 86321394720901) (lf 86321394720901)) (lf 131404458746023) (lf 122609439694991) (lf 62129722712141)) (node (node (lf 29139004465157) (lf 3342675) (lf 29139004465157) (lf 29139004465157)) (lf 12819292327) (lf 7986683991) (lf 1657395039200706664))) (node (node (node (lf 11074084997) (lf 69827243663423) (lf 11074084997) (lf 11074084997)) (node (lf 1288081172219478030) (lf 1277980) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 11953940565910847266820) (lf 1008927826794610844)) (node (node (lf 7379454317793767399558) (lf 3227927) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 32438747504683) (lf 58829174300683) (lf 16443547813)) (node (node (lf 1140973575) (lf 3506485) (lf 1140973575) (lf 1140973575)) (lf 11879686289) (lf 123709085573321) (lf 1957999)) (node (node (lf 30238247673863) (lf 3440993) (lf 30238247673863) (lf 30238247673863)) (lf 12416622745) (lf 1777753) (lf 139104664461493))) (node (node (node (lf 4765048839) (lf 1148555360443678942) (lf 4765048839) (lf 4765048839)) (lf 99517413531813) (lf 56630687899719) (lf 69825364418639)) (node (node (lf 10403045515) (lf 3391773) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 12249124504285601153092) (lf 16040911015)) (node (node (lf 113809185431687) (lf 3260741) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 8265082710607389065360) (lf 110621361574202983892762670)) (node (node (lf 48932092846101) (lf 3178861) (lf 48932092846101) (lf 48932092846101)) (lf 12819325083) (lf 123709622493385) (lf 16577896633))) (node (node (node (lf 22541666164743) (lf 3260675) (lf 22541666164743) (lf 22541666164743)) (lf 56628003266567) (lf 127007486173319) (lf 12987084341976450695256)) (node (node (lf 42332338626565) (lf 3309863) (lf 42332338626565) (lf 42332338626565)) (lf 792728653582860428) (lf 990906280989720716) (lf 7315742795)) (node (node (lf 149534722326536) (lf 3342667) (lf 149534722326536) (lf 149534722326536)) (lf 16443154581) (lf 6241820693) (lf 140203773255855)) (node (node (lf 6107389979) (lf 3228023) (lf 6107389979) (lf 6107389979)) (lf 11658900734477227884572) (lf 6107521051) (lf 67627146502203)))) (node (node (node (node (lf 9262121092) (lf 114852675792889672658288700) (lf 9262121092) (lf 9262121092)) (node (lf 990878240020267148) (lf 3383707) (lf 990878240020267148) (lf 990878240020267148)) (lf 1556664) (lf 105181121531399715726983244)) (node (node (lf 92918464454789) (lf 3211535) (lf 92918464454789) (lf 92918464454789)) (lf 10920724715757726105608) (lf 972888033719779464) (lf 7315726437)) (node (node (lf 112710479126669) (lf 3440943) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715651726) (lf 131405532684431) (lf 59930564993069)) (node (node (lf 10182981059645284720644) (lf 3211609) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 16577388695) (lf 5839052823) (lf 132507124760752))) (node (node (node (lf 13221601413) (lf 115457138711704186097745982) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613441822734) (lf 1638472) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 112713432342661) (lf 53332690034767)) (node (node (lf 1812045835) (lf 3375385) (lf 1812045835) (lf 1812045835)) (lf 58827831894059) (lf 129206509478091) (lf 7449944167)) (node (node (lf 5301739535) (lf 3522871) (lf 5301739535) (lf 5301739535)) (lf 16174686377) (lf 123709085573265) (lf 69826572574823)) (node (node (lf 10256777044238889312262) (lf 3539297) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1515689) (lf 53332287332425) (lf 69826975162423))) (node (node (node (lf 11208302727) (lf 1148553160883421374) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 56630151012359) (lf 105785658228184424664186958)) (node (node (lf 13624369291) (lf 3522845) (lf 13624369291) (lf 13624369291)) (lf 59927477723179) (lf 12249124504285601103884) (lf 62129454243913)) (node (node (lf 783705509597364358) (lf 3260743) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094074917) (lf 712789) (lf 140203907735783)) (node (node (lf 10330573028832560988168) (lf 3285391) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16845856923) (lf 14564368537) (lf 16510779576))) (node (node (node (lf 22541129293829) (lf 3326211) (lf 22541129293829) (lf 22541129293829)) (lf 96218610196615) (lf 48933166964805) (lf 1585337444088922200)) (node (node (lf 24740957888517) (lf 3424553) (lf 24740957888517) (lf 24740957888517)) (lf 95119165653132) (lf 12322848423038629232654) (lf 7449960491)) (node (node (lf 114910844559497) (lf 3490125) (lf 114910844559497) (lf 114910844559497)) (lf 3825655831) (lf 102762974726248130400518164) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 3342711) (lf 1286173) (lf 1286173)) (lf 8523341883) (lf 53332555817037) (lf 13946306040904549089338)))) (node (node (node (node (lf 2483134469) (lf 16980590836) (lf 2483134469) (lf 2483134469)) (node (lf 1812127759) (lf 3539327) (lf 1812127759) (lf 1812127759)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 110512261111941) (lf 3457297) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 50033081294923) (lf 7852630117)) (node (node (lf 112711552835717) (lf 3162419) (lf 112711552835717) (lf 112711552835717)) (lf 97318524526737) (lf 8781587041621250719886) (lf 68727060930637)) (node (node (lf 117108525703317) (lf 3244381) (lf 117108525703317) (lf 117108525703317)) (lf 31339638497305) (lf 16577667287) (lf 1675407238955302964))) (node (node (node (lf 1105927) (lf 140204578889951) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 1966192) (lf 55528357437477) (lf 55528357437477)) (lf 125907840311429) (lf 69825498701911)) (node (node (lf 2885902347) (lf 3490073) (lf 2885902347) (lf 2885902347)) (lf 10994736881380318601226) (lf 128656686538890) (lf 7986864231)) (node (node (lf 3154239495) (lf 3506491) (lf 3154239495) (lf 3154239495)) (lf 483381) (lf 114912724066449) (lf 69826572574767)) (node (node (lf 1253401) (lf 3260771) (lf 1253401) (lf 1253401)) (lf 4094124075) (lf 12691792317210438565960) (lf 17114783975))) (node (node (node (lf 13355835527) (lf 70926889525345) (lf 13355835527) (lf 13355835527)) (lf 1026919682631049348) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 15944059559947) (lf 3473695) (lf 15944059559947) (lf 15944059559947)) (lf 59927477723149) (lf 114912724033677) (lf 62129454227497)) (node (node (lf 927837190347636870) (lf 3408201) (lf 927837190347636870) (lf 927837190347636870)) (lf 7852171301) (lf 1761493) (lf 140203907735727)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 14564270233) (lf 16376332472))) (node (node (node (lf 40134925950981) (lf 3449251) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298439) (lf 12101460469257547055112) (lf 123709958095056)) (node (node (lf 81000834017446539126980612) (lf 3195179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 61027123585063) (lf 114912858300615) (lf 109412288176133265261412394)) (node (node (lf 936845489248256136) (lf 3457359) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691307031) (lf 16443482325) (lf 70926084202605)) (node (node (lf 33537051025421) (lf 3195259) (lf 33537051025421) (lf 33537051025421)) (lf 8523341871) (lf 51133398229021) (lf 140204578791611)))) (node (node (node (node (lf 4630814725) (lf 2089087) (lf 4630814725) (lf 4630814725)) (node (lf 6375858203) (lf 3309953) (lf 6375858203) (lf 6375858203)) (lf 55530236715013) (lf 139103053717709)) (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (lf 828755251310133384) (lf 50032947060747) (lf 7852564517)) (node (node (lf 7527046286980976582788) (lf 3309875) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 16174686383) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 1237015) (lf 3244383) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 14967038103) (lf 16980549813))) (node (node (node (lf 4764803079) (lf 140204578693311) (lf 4764803079) (lf 4764803079)) (lf 55528357404677) (lf 1630279) (lf 8523620447)) (node (node (lf 9597722763) (lf 3277083) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 51132458688525) (lf 7986798631)) (node (node (lf 81605370723237347941498886) (lf 3277117) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1532085) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 31337759301641) (lf 3506533) (lf 31337759301641) (lf 31337759301641)) (lf 3959775259) (lf 123709622509721) (lf 16577781943))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 118210990497927) (lf 139652943757518)) (node (node (lf 42333143932939) (lf 3260709) (lf 42333143932939) (lf 42333143932939)) (lf 11068532865973856059404) (lf 8117504253868195217548) (lf 13282128667113555558440)) (node (node (lf 1224988445433233416) (lf 3162443) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12416622741) (lf 5973385285) (lf 131407411798191)) (node (node (lf 1946378251) (lf 3178869) (lf 1946378251) (lf 1946378251)) (lf 68723570745373) (lf 6241869851) (lf 69827377979451))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 119310502125765) (lf 876645)) (node (node (lf 112709673787531) (lf 3326251) (lf 112709673787531) (lf 112709673787531)) (lf 11142328850567594852366) (lf 122609439695047) (lf 16846250187)) (node (node (lf 29139004497941) (lf 3195219) (lf 29139004497941) (lf 29139004497941)) (lf 12819308727) (lf 16443416725) (lf 13577380161132323242088)) (node (node (lf 51131384569877) (lf 3309947) (lf 51131384569877) (lf 51131384569877)) (lf 17114325175) (lf 53332555767837) (lf 68727732019293))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c5184b538f421f5a188c3111459217642e8006814b002c00680a487470e8c5a9489b90fe226a04bc0970116003a186c30d14592db6116822b03422b124dbc1a30342294a434c869136d02a6586822a814f02a400480a693731554452897393f225fa474c6831372001a436c36504a921ae436847710d6106c003487190e223a2441c15f1122220c4b984f509e6110c5b5c44116c5212615283cd05fe1c9c4244b6985720c225b3c4f315bf058456f897283ab0cec47189f91231024e0ea81db009a008c0074087810e024c0074b6583aa28925b1c49709322cb62aa8683165a260a5b0c7390f012d7e4268a3a85e30bc45154b5d8d821ad423d4b5b8e460f6c1714b5984b60fcc1804b57854e0fb417f4af585520bfa50cc68315ea28624dbc9b70d0526d64da868296ab110427a4b53874e0d0a5a8c497093629d25a7c7830f0e205440886af0dd61a445934b4d8c3e156204ac089012a003a450c86d11412d2e22a8b49800e25344fc8860968f156c2ac4b318a3e2cc25a2c3cf03d92d0e03e8164924324842aa8871130d2d0648e833a967f0d0c56bc79f10390c6e18d8ad6967b2c341124b3b961a0592599ca39166628ea59cc6db08f928fe27384e3005228fa59bc95911292cd64278a3a94a7294c19d4b338faa1f5c3dd879f06852cc62718b2b965612c425785c108c1236e43f88da90df001c438886e8ec31d8451d486390c62532597c33b0d062474596c9cf136d2cae25884af08c22ca62e5855890f321e44ad49cd90d22732593c7990d062bd44ef4a53800e294c48e430f861e28b2592c7390f092c8e4248a3a937321ac4d089b89487290c5184b21957a156258fc5cf0f3a1f5a58ec8d712ef27644bb4b1b934e25664f889589633035410ac215144d09b61898311061e09b415c83428c5307bc3144b1782560592291c52314651ee63dc8a3a962b18ec418404180ca11ec0208164962719f43a34b1182ca2c3e55b866c95872b0c0c74b0d91a22242585c33b10e22482584c753031d2c1e4d18b05941e25ca445c007111627d442e4b0394761ee43ea4b0183aa2a6c1c787d495ff1e7c40b4afd8ce22bee546878295f32a3433842bd857a28b257bc24705e12bd64fa89b095e714545194af187261f52577c5710aee1f5a046c08101192a9e0418aa695db0a940694aeb86021e0c574c90b141e2742549c5c9073a2a4a521ca4314652b9e0b282ff15cb2aa444847918f2228da45bc9ad116d2b8e43c889702c923064d088c095c304bc0b2453f8a7e28ba468ca0f11a12b7e441889095bb27943d94ac783d22b1c2aa48b3945209b451648778cd2268c4d3888310ee23444598ad095b71a443cc47558e4e1d542798a3295b3097417c486590ca001a56bc7570f192b561fd83ff06852b4e23e84770d661152562c00703d22b1443247518bd22afa3a5c74b0ea21a2a55ccab90cdd230e43888c295a3068c116836b039d2b3e4f48980959b06441a581ce95970ef40f4495592e6283c4aa4543945e150c3c84ac98b361b32555c74f15552afe55f81e9158f2604562c9e9117927ce4fa89f2922f245c19d4ac3913e2b06529800691b31704244487b90f623624bec1a904591d4e2aa889d13ea25f23a6c7530e9a1a2a04fc09f14512afe2d585b10aa92af63e785970fad2aee3388ab982ca2ade4d48ab593b2225a559c293156322d4478c9d911e12986550867090bf217c4be8554935726ac5308810955f1c6c556c783151a19b2555c7490d152a7e3168a9f146d2aa6507890a954f023c0074aa593d2246a551c66d15432a343c349d793b2275a54fc63f0c7a28ec519875510992a765198755146d2a6e0ea81db009a06d254cc9ad13552a5e2f481e8952b27c445941f183e2289c0ee817b01aa083247ac87f11e92a4e3e087d49523283c5064a8f8b921f52501ca05140502460488a2e951b275c425c9d91351203e4258a3a811b023400746b7905a20bc35b87b2813302645144697901e204434b879895171b6c3c34a89885e124a173c2e7145506e60dc81bd08f910163ce879f0f3615641a1875d0ca61ee4202884e94fb20643cf8a7f0807100c53e4a878c2a1562542c6530f72212a53fc79b14fe1d743dc88489507150430e8a44950315042e8849094ff1e742ac4847908e213c3f98a7d880a0d0a53dc79b103929e640c87d70fe60e8253bc17d0302295253ac41b082e29560038a550aa929ce3dc85a48b9316f42e44a718cee19ec2c985c98b921562537c1450282003a156c2ad02660bfa192c3250f211d8e3e382a28ebb1d743b1868a94db232c482c9d9120911862498491085a10bc3458461001d29ae29985c709261244339842b14d3166c2ac4401880228b2533c669099e29964d28a63940a25aa530c9ad14111e3e3c78a3694bf18f43344a5d93721a0a52dc2a705fd296634b869f05c5295e003886d10d529564c18a53939e219a528c8471475293e3a68a2c949b28144634a4b8cde234450789a287571f5c3ea879f0f7e0d0a1d0c3ab07420d0a2e3c5bb0b8e1562524c6050ce1291e2e885d5145e289403f81d0948b174433d42eb81fa0aec1754a43895e138a138ca2904e228b2520c51f085e144c51fc4b1001d0a7e14f8a2889ef139427b84e6947b14dc21684e68197032c25b44b58a26146c06584b488eb11f423a803f08a9) (ReplayFast.packedGroup 6 0x28cc2978a2284af28dc5118531146507be1638256823f0b1c0f781590972047a3baca2d14de288a3b4c4e90eea207c3b4476d903e1f0a235c4e908d50bce179877509d21db23b8c2f309d2207c3ba87708ed70bcc3ba881f0ed51d7651d875d14591eae3fd87aa8a2f145c519430b861628b2230ca2f08c228c225ac4b9096a28ca065c4e901951dce17984e9103e1dca3b7c2f309d2207c3ba876e8ff3207c3fc4a8594762a1451a41eb83de07aa423ca391476211c51642118422289a106c20d144d083e1078a268427084c51342c3858628b2160c2c114550af615e8a2a860b0c1451642e585ca28aa181c30314590aee51582bb14590afe15f8a2a858b0bcc1624817902e28e2183c30714590a5e14b8a2884df28b41378a2884f309f413c427b85e609ea13ac275145909ce1398a28880f0bcc40f8406836706dc0d944039476100c51642b9945a0ae451543ff87fe28ea1fdc3fb14750fe61fc8a2c87fb0ff45164401880228ea289c5131465146e28d8a328a3b14745194437886e28c2216ca31085a28ba520ca31146629045174433886628c2215ca31085628ba21ac4351461135e26b8a30885f28c42178a2e886310c45174439897211b421c42a3854628a20edc1db1449075e0eb8a2483b30764512448f891e28ba1d5c3ab147112362468a2e8927124c5174491892228ba540ca2f14462a0451a4489891228ba53eca3b145a29f451c42e985d228aa177c2ef1455207640e8a389037206c51c42ed85da28aa53dca7b14711526274877508da12e40ac85488a9719840ac84e90eea11b42a545478cc2056425c846d09d2151a2a6c6610eea11b425c81590a9912062408a2e811728bc0458a28813b28bc511809d145105ae0b58a22813728bc511809b144902460488a2282d305a4511409f813e28ba047ca29011e288a041ca23010628a20b7c16f1445028613e81b702b20282053c27d036e056423680a6814705640db846d01450cce179877502b209f4163833284ab09f412a4a47948e28d2268c4d11461134e2698a30896712cc51944b789d212da258ca31096228ca08ec2c703de12e408e411b83de0b1c0ac811a829f0bcc0ac814e82a70bcc0ac84e902a505c60b88a2282ef05dc51145198a3228ca21ec4b9087906760f7819c833706dc0cd443b88da10ea2e0c5c1145d16f62de8a34822728ac0898a26821b043451341119462288c0888a2a864728ac514832314450c4e5168a2b062628a2194ca2b065228da193ca23064e28aa18aca2b062a28b208bca2b022e28c2084ca23021228aa18bca2b14460c5c516465f89d2207c32f415785e613a40ab415585e613a40ac815482eb05d4511417382e6288a0bcc179144504565188115144d14965188a230a4a28ca290ca31146a148451941059462041451540ff946203fc511410b9462042c5114537945e288c29b8a308a7728c451a853b144514d651b8a2f0a6a28c229cca31146e14e451a453d946e288c29e8a308b93172451a46258c4a289a26ac4d51461136e26d8a308c2b28d430a8a388c4728e43118a268c3b289c51c861d14691e3651c8a87146918865188621144d187e518861f1471184e51886131469136626c8a308c3328c451a86191471189e0f784b90cc2189a314c6610ff618a230dca31144e186c51a46579476195c51946519466194451a46539476194c51a44f989f228ca32cc66109d2196232ec4e90cc2207c32e465b8cc2207c32d467b8cf628d2339c673146919e633c8a3485d728b451182eb14551e2e3c58a368ecb1e3451b462b8ff607bc25c862a863f28b418f8a36863b288c18e8a2c865f28dc1978a28866328dc1988a228ebf1d7c3b2868a821b288c0868a2a97831e7c3eb4bbf8fbe0cea5dec7190e36189651c862514612ca631f866e94f31fc453c879b0f3a1a2c2ac85c1075529e655e8b2914f12eee0b3816300f204b418cca29063228b25dcc07d00f228bc2e9c5d314492ede3f983a3081d2ed603d8166909b1fc43ad884c8b8f149c2e34bb38cf219ec3288a86909f213c32b8558909f146c42785a10ab12ec61aa818e975f17442ea8a2f00f628925d6c6190ba619ea5d5c12f02c52ea60988b5695bf2b7c27a4ba787520e741a1497388a615544b9894c817b048c05e488987be0bc205ec0d703be057405e8891141e222248ac25f04ba23a243fc87f12292e9626d810b01fe003c042845f09152e8e097864d0459145622b851483a7074c5124ba182c62e7e4ed8899935a22625b7cb6f06752e763098558973714cc2e3c5c70cf12e66103820307ba0604490c92106752e5e09683f715cd2e5630088530cd9102e1a183c508152e4e15c83f906152e460258b8f8192003a5c6c2a10536009c12b4b8b85be0b8c15382ab046608dc5974b89885610b42ac868b0b3a1b325b4cb6914592e1e20983a107f6104245cc87f11712e160f081df14a52dd60d28b749307260c2aa4b8386ba095204fc09f14492e0644d816696ff17e40f1820696fb25b44ec8a0696f71f6c3ee8b2c864b14b41924b53875e2d4a5bcc71d16ef10642674b758aaa260c4e781a110ce001a4aac4f512aa11ea5b9c44308822dac5b1897514c613325b8c1e303be29d24abca6312ad2dae2798b6b09e90e9e20983a715aa104240cc81914712dbe48f89a113090546025815089cf)) (q (ReplayFast.packedGroup 6 0xa6a5f4c81d0eca1e6c3a64be789ca14d45f2c57b08752f8e1d7841297c30ebc1504bdf820a0aec1764bdd822e0924178427d8d4e09f25edc25506c608524dcc9b9035d2f661e5821297af2f5c1624307860e10325ebc0cd04252e461858b9106212f5636182a1009a0e425e9c12f09e52f4603e80790bae07624dbc521118f1c5c3c1489782ba224c44b8a0513b2231c46b8209040e08b40bf817d03be26da5b7c22b045a07d40f081a503a215541cb8b6e979f175c2484bcd8d8e09e25e5c16717932e7c3c24a2f875228ba02ec19f04b201725e3c45b0a2d2f163ee8810978701fc36d82950f0a23bc4f889d4978312bc233c4670d152ef64d28bb9940a240a5dbc2a912292ece2cf878c975f17543eb4bad83ba08aa08ac115001d2e9625785129097225c425866e906b20d440b4b9d842a03041084b9b8262058a5c9cab502c52e361518b89809e09ea5c3c6230ab12e0e294879086c30d841b2829a96d3164c25a4b4d81f6041c007424d867a0cfc3cf83a10f9e2d341518abd0d9209343b68b5394561d925a6c29d06ba0a8259fc52f0f212cc62f6881c96571d5c3b24a3b899e105c51d4b1f887e01724b6c9d912d929e63fc8816923327e448c833a9477133c266841916c528e62e085cb0ab128ce3a5878a8aff0d9c2bf819a945b104420983f907411d7e519875f145928be5e08a38944f2ef45134a29945e28a451c8a79147528d65dc8a34944b28ec51c8bb7144921365198a39109a28ea2e3ca351466171c5174b01946628e45d98a34909f28ec4278a3294632ebc51a4a23946228e451a8a25175a28ba436ca2314622e94517427d84fa21b251bc27d17051d3651b874d14592bfe5a98a28812f28bc04b8a288a2b28cc28a8a2e8e9728cc3a58a36955728c45c48a2e945728ec5558a368127024c5124849945a2e4c51544e996d228aa236ca3b170e28a2192ca37145628a4519832514690256517809514490b1e1638b8d14510e8e1d18a24810f28940438a28874f28ec1d38a24836f212451d415994622e7451a40a584fa11b40db80a482a30564274815095ef28c451a8b9b145d2b5e5158af714512a4e5498a3484db28ac516826d14512b5656b8a38947f28cc51f8a30954f288c5538a28811b288c0468a24953b28c45178b3114652a6e59f8a38951f28e458f8a24951328c45178b2b14650c6e51b8a2d14760c6c5144543946e150c5114a8796022892541caff147129fe5188b4d147129ce54d8a2491b323645174a7194622a245174a6f95aa28ea3aaca3b0eaa28da535ca8f14691d863b08a328e9f28dc3a78a3a8eb728cc3ad8a3a949f293c51b474994761d2451b47f78fee28ea3fac7f5147120ee41d8a3a907b20f451d47f194721fc451d4835906a28ea41bc837147521064208a3a9087210c51d4839907228ea3dbc7b714751d8e3b18a288f4f1e9c51c479b8f3628e2184c30914591eee3dd8a3a8f3f1e7c51c47a98f5228e20c9ca250326289a0cbca25032e289a0caca27032a28920ccc19914490e7e514839f1449143e2878a328a17142c519445d88ba28ba22cca2f08b228ca231c4631465291651d8a3914fe28b23b3ca33145a1d9c51d4405947628b451a8405147120fe41f8a3a908b211451d47f394761fcc51c43ad875a28921d9ca29076628921d8c3b1144928f65178a39144e288c5418a348baf28bc2eb8a2484a7094c515424b9456092c514425184a228aa126c24d1451093e1278a2a85330a64514448b891628ba14dc29b14510a7614e8a28848f28a41238a2a849328ac1248a2885430a8451443a5874a28a21d0c3a114510266512809914450ebe1d78a2889c3138451844e589ca28c222fc45f145d06c60d88a2488cf119c5194085945e02145114089945e02245124081944a020451145038a0628ca286c50d146514462888a32828328b40a08a22828b28b40a28a22828f28cc0a38a22828728cc0a18a22829b28cc0a68a2c829728b40a58a328c2f28d430b8a268f3b1e7451c45cd945e173451245cf8b9e289232aca351476195451944579466115c51744af946612bc51845018a0228ca27fc4ff146514162828a328a0f141c51945098a1228ca27dc4fb146513de51984f71461116e517845b146511962328a32829328cc51681491445207e54e8a3a8eb328cc51b875914591d5e51d8a2d0eae28da195ca2b14460cac51b432194560c84514432d94460cb451444e389c628c226ec4dd1461137e26f8a308ff728bc5118a3d14611f0e5188a3514d628ba3c4ca35148a28ba33bca71146919d65398a3a8cc319d451a45d98cee28d22e9ca2f0ba628d22e1ca250b8628ba2e2c5c5144916fe51a85bf144916ee51a85bb145d121e2438a2e890b121451745d5946a175451245cb8b9628ba23fc47f145d174651785d11469151633081b708da176208cca2714620464515410f944e28c40878a22820328ac0808a2681fb28ac07e8a228417082c513416d82da288a083ca27020e288a07dca2701f6288a081ca310206289a27ec4fd146515063c48a368a5728bc511852b1465149e51a8a330a4e28ba241c483145d147e5188a2f0a3e28ca299ca31146a14cc517453f946a28bc2a08a228a6328d429f8a368a5328dc51785291465148e51b8523146114b651b8a350a5a28ca297ca37146a151451144b9946a) (ReplayFast.packedGroup 6 0x264e2e58c169323138c28c85170b3618824a0c31517a922364a0888c9147250445148e19282238247fc94111fd22b64a088ac930b26844c2498b9342266a4b2c9a112c925464d08950929326844a448ab934222aa4c4c9cf1391258e4e78962929f273c4a748df939e237a47dc9cf11f523964e788e4930f27a44da492793d2249a19dc9e9067521964f48864930327a44f3493593f224d2492c9f91249001e4fc8006928727e44fb493b93f224ea45dc9f9117524be4fa892e86fb250c1be435b92860d6a010c9430041233e4a188ce809326b4024496f935a25ba4bcc9ad12f123364d688cc925327c4494487593e221d20aac9f102a91bde50286f68d47281435145eb940a17aa442ca051109218650288609257283c4954873941e21ca37bc9c50ded1a8e4de86a292ff26fc351493793821a8a341c9bb0d0524d64d98682925f26c434145eb932617aa496c9950bd524ae4c885ea8adf262c2b74929931215ba2aac9870aa9249e4c08554924b25fc2aa43c3926e0f0a491c93507850df6497837c923724b41be488792560df21adc92906b52216491835a9103249c1ad487d924a0d6a19dc91b06750126443804890eb2214024487391020122010c87d00412186439802082ab21d4010400790c2001a0a9c155001a054a514c3a1145106de1e281b697ab1bf45ea4c2d825e32b25d4c743175126de4db852c948f169c5234487890e322260ac0b518592a262f08c14873f01f41cf4a238a3e2a22436c5331445136626c886c858f0d8416342ad87d60ab265fc5210b7d32a62938ca8945b0c645164cbd862a247265dc315189d32e618e8c4e996f0c842364849862a212265ac3290f210bae18b82ea9763006c5d845c38b86122208ac1030229188631085589967001422a4cb18962145a657c5d51601327e1f48a6f0456065464f45bf954a05642df86510cf1307e4b084aa8b9b173460f4cad8c7a2ae2655c42b0ab132a62e88c4498670f4c6194ca7854e247a652c2330529328e0d28639045906ae0d5822c99430dfc1098215078e0d7c1a14c9f83ba084264ec3b3082527ce21387ef13e6251247bc9f911ed326e2e8848a9933081c11588d1118928365078a0c992f05f41044c95888a11ea649c4cf12af255c23e4c918ca61562647c1cf03a2068c0d0817f02fa294a5a8c4cd16a2133a646c41708f9322e50787ad141b28344184c89810a0244242800f01fe137a643c43f0b4932166158166990712ac0d78961114f27a4453495f93ea257a640c5d5188931fe0a5800e98fb180463dc66d18f32adc0b14c77885e1232431c68308a6218c4d94c7592a226844734c7384be096c5974947887e1232485c9cf128d240e62a8893112228145078903121631c65ac8b8a98df03040f64c2d825e049c61684ac98db01e40b34c6b8212003a634c0fd028605d24c2c9850aa9319e537840c98cb1f644174c63856a0be2630c1a3039d2476209891d0745317e06a82ec98bb0ecc1504c5b899a133c24c849b0832106c4744c0b8d42302a5dfc7ad0fa924761fc841090cf068c0d081a5000e218443389f9139e279448e8bbf0d6d31663e78abd0ed9315e55b866898ab01e40ae490992862422629c2df18a32ee44494c4f88220fe45d38412989b097c1494c4b82f205dc05f811d0012055a624c04b02ad2ede5db82fe988f1724622c67b0cf2185c621c6510ab131062088a6f0752104a61fc49709362b1a61ec5d1092530ee2b5801d032130e605c8abe986f179c2f08226986b0f54619c2a705bd2d6e1198b5a923f247c19d4c318912124c028846a985f178431e8c15095a1084616c86f12cd30ae55b8670961f2c3c6114bd180be2f42614c63f1839309e537840e984b0ea43d54c2381da059a610c1311571307e29a8c16983b04b455c402b84260844015819a96e705fc0c0879893b32dcc27a496b804604724adc9a5135228144ec896b12b611ec22184411475306e1ca8292922f27d448b485d93ea217260cc7b70f99305e2158488982b18f431c8c13895a2b3e2aa8acf12c130463f789f311392e065c089ae981f04b40b14bb786020aac5db402596ca06740ec802516c92a962ea867a927b0cec552893c981b133433484950c5a144a2a2c7cf0faa1e742a24c038912300c2484c0b8d260a52604c5710c4d301e0f181a31241301631f8668980700a421e4c018c7e0fdc096822a97ff084c108802b0afd2f9e5918bdb8f3e29ba477c9f111dd1aa6354843a97b314d43c8491193b224425ebc4f3092a138a1cfc05f00f60e7c15041018bda2f5c40e810105d20bb4016827d17ce0ba42f6881d05da00b413e83a1082504062f68bd7103620740808bf10016030c13e82f097af17b4300860517ae0bb4178810117b22ffc16286870e06139401a8bda97ff002c06880cd09c6139410785350d5215f421d4be7820217b41768bd710360f242084bd78c02181408c41018eca1bf408086010c0a04642f68bd7078a1042080c5ed0f22207440d8bf10016030c068810105e2180c1258be697fb0464176410197e20334080821297ab09bc15c830307420a6c123824b06862f543454bfb86ca1a9c0f74bf987f20ff41a14bf788020c425fac3af0545293e527876497e71d643b24bf18e020f341624bef857a0bb25f6c1010226003a5f5c26f07420a82163c2c70d4e))) (q (q (ReplayFast.packedGroup 6 0x135e180839f9222235a128c0e90c0a31ea082c39f16561d946948be902020e7c3c88523025e28ac3a48d9700fa059455a89a9020a0bc43538d1114bd041608284d704a20ba435582c517e20f1420683b10f8e16d4407862d0cd109461288a6f0821365e12582f105d2041416283c51b2b0ebc2064d93951e15626c8c2b905d90e7e5f4839f19750c0e17683031af30bb468dc40d05722e9a1cfcd291a3601f41cf4d1b9af21d0c31d8d2917d20fdc68d8d90873f2fa43b28d790e8618ec69483af081a0fa468d82f105da092c15286fd078a1a2c5cb84070d8e0e7a6c8c2ed054a2e5a6c3c12d02c92fa66c38be91655344e221844514ba08dc14a829106da09aa5f4cd291af22f8c6c38d1317d20ec43b2874d0f362af46bfca7f10392fa66948be31b0e01f46bc8d131afe03a40b38ab5135218ec2da86690bda2fa2689c07d165618ec4298d13135e363e44d8ae0994f26e44c28ca715b136361f4840c9b0f361c6204d8b826201f40b288931772200c4038c53088634ac0728b8a9b0f34a46bc81311b0e2f8c03e88530c761d0c6c580e902ce2b7c5b38891112a2ad4220844511a22aa454a89a917522d646c685b50cd233fc5858d2f872e34ba6c6cd29172e0fdc60082a9055608b40f18c829b1718946764d899186259a6c3cc411a5235e45f1807d1b0636161d884129b0716d461045cf8b9e15626c0c5a70fad35fe3128be89afb0d2416d4d7b888a21ca5c6c2c70d0a1f545c687d69af3148c3c84d5f8cde357c3384b8d8d4e1eec5c64acf959e12aa6bbcbdd17be003a5f5cbdd17be0bb400782b917d5222e20083fd14f20d941a140f9911603e26b4cd6909e9353e6a781ae9aeb0a5447788949ae709241514d7184962d4a6b7c69908f934ae22084451a5535b65858cfe9ad718f40978c790cdd35a639387649acf0aac4344437886e003a6b2cbb905c5358e34386850ee535862fe85f10aa9357e2fe85f10c6e15526aec87908f5356e214890b1305308631d8c2098a7049406c82a918a6058a6acc00711c5355e2208b2c9aab17f431c89849aa712c428c4d518aae11aa6a7c8e51151353631d866e9a9703bc64b4d49830217fc104498f8be626122dcc98f0b712f162f88bc49a8f10b4270498183d21ecc4c088bc9a8b1f7c4174d4381221dd20e9c1d303b135060f48453129e22fa69fc13503be08aa69ec1af0f6622b44f745058ca205642824d3b8bb213545794d398302182c1044d3782fa01d40e84d358552037416f4d338c0a0f7c103820903c634c60ef8a769a5f05fc0e84d2d8f261f4a691cd2302f1055e004800b02ad34ae56085fd0be2260a694c53d0f21349e11a82e29a4b25444f647b5961627bc3da4d23804e0bc2690c42d1455347e0088bb68dd71bac40841d383a60eb40ce4d1d80fa2f2a68dc12f01aa04645d5889111a22aa4582822b05fe2f4c05c81e303c21bd415a84ab1a33259447e4d1790de259c2554d15930e113c4324d138cde16d448e4d118b4e16d41d887d69a1f2e9c2064d0d8f761f52685c42b0ba21564329867292830c444a083089a131244007845f0ab132ae0258caa8ed30c2418786c70ed12ce602f8085010616d459c4d078f3a1e6c21d4cd98c32148466c4d0592260bf2681c7330e5a2972680c7f3103533fe2ff85f30aa933f628f842d09b9046e004800d023533ee004800d023614940a3808302ed33e608580ff001d33de119817f072e21f4478829499eb1e045c58cf3921227723adc7610eb61a2a678c98513da1eca010c17d046a0082677ca39092133b6208881b08260f245d34ceb85ba0b6c06e83d314a533a6115822d19cf077c0f081a314a5335666a8ce59036338e3f98ba6921f0c0414988ef121d33860a38143001d337e3368cdd951a1e1266dca5710de29743f1855499b31724339865119af15643ce881c8e8f1d1c4c389ca99ab10345ed881c99a7215431f866c99a3147c2ac861f8c3e26f2667c401081933364c18555158222b409181df02c62244468822b044e0fd40d74ccb8f72195c5284cc98daa1b3c4344cc78e123316396878283df0ebc3ea8a2f0fae0b1c3cd838d0d9209ec5c4800903de0a8a661c16702ca03640728127158133060d88558858f0b1c3eb4cad8b92279e33d89e70cf132ae014800e993705d40bc814702863226048800e890b138c2428a9c97ab16d457c877c948305d40bc8143154d283e5cf81648a0b194428285590ae61372502c5d10ce527e626889f794721222242c5050a021bec2738a3f085a10ac242804d0d16156436185a48a0f172433c40bf8db62fd2017c50713ee27e4289845702b2138c26e80bf005e003a4fcc9f70a061744520848a93ef015c4fc45078ca2141c4fb49f98ba212424fac9f508b6115c4fb80c5001e174453849f782b232ac26e49f58a2e134c64d49f183c20f5c3ef83c293d326144c18a5d047a2b024f3c65102b1273e0ac89c98ab210d427349c5937e146c28c845b08ae12c40078159138310bc27349bf8ca205642ac89bd8856139a4ddc105022e003a354c0350d5126d627084e3085618a24d9c60510ae16d433889a51352293450189d71363082440a817f0ada2d3a4d6caa7001e1b6c04849a1876210324cdc60510ae1c6407483df02ce224c55a8899149a280c4d489db04122054338856106b22d3a4cac4b11321) (ReplayFast.packedGroup 6 0xcc2677c67702b2141632985bd0cf1136e08283290a0a136c08280230a720354197831f00fa04c40b0889115522ea433b84db020a0cbc03e831f004614e406a85ed0c3605641ef85bd0a0e18b42ce83f7112e14461d887d48a0b008c29c89e70a0a16f428881590bb131560ef8d1689b7008c2e8853915ee19ec0ac84db0b36236258fc6530ba230c2564c5a70ce514164f3850513ce176469d859502b11e9612f8cf08047008c2e6c3310209137640d87f30fe220743ce879f0f3609dc2ac83430d16211c13a8ac880470414011831e88d3148c3c542778f721eec2ac87a50685082e11681a119d1029e40f805d8a6a1e2a011c0d5020a0cbc10584dd0b9a04c462a889111a22aa45828023014e2c7c3128115103620743cd879d00ba1fcc3f88a2b15361a2c2ac87bb08d209dc366405d82621d0c31d84f5087e054c1fb8ba300ba0c0258fc4dd004616d406a8105065e0ca42e6813118aa2ad44d48895152a22445828aa911a201e41058d2f163e2dbe03c8d2f026218f46168ad10cd221642ff85f314362dbc1f58918966329ec5154b1f82621d0c31d8ba916b213d43348b0b088233fa011c5cd041614d4011862502062c7c6d88d210f152c7e10580230c4a206c3ec8115006e14d406a84dd020a0cbc2e6813118aa22445488b05155223443a1863b16b213d43c586f90ee61ab41fb822d034a20cc08dc4531a4a1eca011c4dd020a0cbc19485cd0236008c58f85350f1628ac3a7842d091a124c2ca846a963f041419784dd0652046c011853501aa17340988c5511222c143a1863b09ea10fc67745cd8a46322c598852309ba082c082832f0652173408d8d2a8b9b008c291878b0e9610b4595848c89bb082c082832f0652173426e8b1f1b670ec46d98dca9b9b1e6c5158b229b97206c40e87f30fe21e6c3ce868b0ab217141d54db3876229fc69ec5c516052c7e09880d500fa05844488a91155223443a1863b15be2d642218441088a2c7c312881b0fb20ec420783e9174634f44194daf87d2103a58fc13101aa01f40b085c391222c1455488d119051376105853509ba189408a81030112206c2e187f11b65170e26e81150112173409880d50e8618ec0a98c0f07ee22444688aa9160a2e8c18084f5033e096458f44dd8b9a04c41058105065e0ca406a8163112223445548b050c7a320c29a878b0e4e28ac3aa84f5085a125421f84dd0b8629fa641c63d02621d0c1fb8c0117a62d6427a8ba305fe078c0ef858f008a0aac64145cd8416148c2e68b31191534ae3128d2b10392cc606a8c0f0c7e2ad44d4852304161e2c6a4874b0cd21e6c5984d499a2234ae3c5879b0e95283621f85128b9b148c3c585230e962cac6d785cd0ab1082e082832f06520354506807d041616d46368893112a2ad45268a951352372c31e8c2d1a9219a408a80371a55372e1058105065e28342da807d0a46322c614c853185135261ef860516fe352410382090cd207840ef817f0c72323c4c28395123d322e40f878a841704141978a0d00fa0ca406a8c8b026205844498891156a29345dc88d115522c144d4863d07621c7c08a8103006e372c6e88d2b0cd2169c049820b1b9934ae03e813102c2224458288931772200c2f8880705c6314c38682351a56345c2774dd18c7a03540b0889111a22c442f68dcd993e103a6e5c63d00fa04c40b08891155223443a1885318520fdc6008b5916ce16a42d78ba30bce26e238fc63d07be18145bf870d041219a42d485af0aaa260c45189631762371c171871f10d136c63c584dd0e9212da645c523020a0cbc506807d01aa1e2c393881f10a630a4607863f07ee0ec42d3889119161f52506c535020a0cbc19480d50f161c9c0968a0d0c7a303c4488ab5160a26a427a843f1b62045401b8dcd1b9628ac6e7c42d13ed37360448bce9b6314d43028dc90cd228ac2d38db0941b04b429a878b0e4e0414197832901aa207c3a588530c7e0fdc2168a0d00f2373408a845b13ed37361ef86051932078444b4a0d8762175c3ea81630f5a28344484dcb80f204c40b1889511de2244554863b10a62ea45ac8b8115be2d9c58885b10b5617746b089831616253c1cb823308a6097c1474dc98c76214c1284dc78e82097c27982fd017612aa6d6cdad0ab1008e01180a09b8b01c44304db59b6a247a6e1c73f14b937064c289ff0fd936fe11b86a29b7b2a444144dbb80e22b02386c2ab0e1a0b7a6d5c73b1b5536e6346868a97032e043374db7846e0b8a6dac2a914ad36ce2eb846084c3245c130885c9b6310b42444daf88ae10b42e14dad8866137427380c5096d069e43781a7161536ae155870d0fb61bda6d4c5a708f9369e098864d07ee13cc27a8301174608ac2f380b9088611141bb84ab04d221c44b34d598fb620424facd5904d100be01789f5138936962e9867a946b017c51a80790cf6186c0ac861315ee167c2cd81d3085e122a082c1050a721e426d1c0ab10dd06c60d881d696932d24229430b861e01541854da1801600340504d9f885e31fe0a68c7e9b3b179c68b4c5d813e31726cdc29511ea26ba6ccc3f71061365e48a82909a5321ec50a4cfd90d229744c181e514ad2f6611a823314a52c9e074860505be0b8c104881505560d5c34f856d164d04160828bd898f7017c2d3849097d3249c0c488649657115c2808a7f19f9)) (q (ReplayFast.packedGroup 6 0x103c1098c2907120f1c1a14dfd86962e12574c30115d21e126fdc331082537e619384129bef37dc33c4cf381ea2d8467982e29bef167c2ac4c6b92de276a5d9c5d5154a2ecc33c40fd81fa31aa6dac2a71b6937d66808a9a9be704f41154df18c7216a43344def8c6626126f6c63f0c7a207a6f5c5db0ac615526f4c53b0ced379e37a84ad1a320ada6f2c1231581378e38d878297432e843c34de1865e1d926a6c4011a270c642064bcb90aa35324c7cdd1130a239e4738d128acf159c0e8463781d201e442a8c6d156a22644d489db1b3e36b46ee8bcb14ba18dc4c74bcb90aa1cbc3688bca9bbb1c546e4c6d70f0d36b639487090f05367e2ff85b10ce1263e0748c6d156a26a403c8b810cda16ac2d8898e9b170e34364859d0ed9360e39487090f0135d62f6881a9a93172c3ce87d68d9b1f34366879b0d15347e2e5879d0f99322e4778231051d18de3188637130932265c4829a990701bc11a8d7502c131ee0318a569863308448f4c25895a1332610c949084d301661a8b4086fb096c1be486788b6022c248410590ce08b2011c10500460cc24f3cbd9051d14e611882ee8047279c01185390ced279e082831f004614e467780230c3630144f38743026205642de86190bda14e4082867907ee1934610807b15c22b9c4498891149a23445828ba3045613cc0d081e303be1bd41948d1707be352a610c02302b216742cd85bd0c26186429c88d9183b1f343ea842d1849301601181590a720ec4535c5bd0cf2167453549e7804605642de853913cd2dbe0718c96966303740ef820694bf09a40f488c111cd28ce38f89828fff1c9c3c5471f8bf217ae32285ea8cb304bc5884541949a081220ecb85123e10744c24023820a008c198453d82fa2b0226ec5ed09b911a65af85c30cb10eae3db868a8327302c214405d8c5e17cc334402380ba064c0118469020a0cbc18f8db300fa04c42da81651122225455a88d1152a26a45b786251036207459887f30fe21e743cf879b174e09dc2ac8a6f0d160eac2c98b348a6b30a45378523944a206a234c5231915008e29a80230a7a1e2a011c46900ba064c011810506520cbc18f807d0262150438f85b502ca224444a8ab511a22c1454a8959135218f460e8ad10cd2362c23b84ef082a1254272471f8a820ec438f8c29184d1c7e098807d02ca2ad44d48891160a2aa44498bb9149a03a438f477384660d2c14a4541826201f42f685410b6a1d260b286c5956a26a452f454187622bbc3148d3d0c4111a62348535820a0cc40c98757103e04c402e81050a82008c197807d0a6a05944488b050d8a138c24a863d0ea91b1603e813102ca2ad44d485b50bda297a29ac1050326207c3a48a2b0a820ec469e8dad0c420ec457786288a23097c18040a794721f3202ec0a7020a0cc419781930a6a008c02e8a2b0e921d3c21684e709c212dc51c89f90016003461884930b42028428845c396be167459140a7814e064e0828193063d129609d825d0601119e0bf8a7715821f945a04193820a0cc4082832f094a01f419487ff08ce04c43a1863b00460594448889515522c144ac84f3092a1b142728415032616d423e86d9103a341c1fb8d1e83271d0c098863b00fa05944488b0509e6125427285c3103a08540c98d068b8701f42e146c588ce04c431d8105065e129403e816511222c1455a89a91552234419487ff0bda189433485b519051296082832f08ce04c43a1863b004614d402e84a509c6125437d84f30ee625ec362889b02ca017c03c8bce894b008c3ff8535020a0cbc194846702621d0c31d85ed0c4a29fc0748a390b0228cc0b38b6715be224c4488ab5092a10fc5268aa9135213842488ba916b219a42178c05014216c401b84a50412080c1ec85e7124112960bf817d1616247c2aa84a514ad30163ff85350c4a119c082832f14fe28cc19485c381d2170c0b347ff88ce0414194832f180a214c03e8d83076204c43a1863b02ca2c446108893112217f42d385a91a222c1454887d50f2613d43d6844308de20a43ff8ddd16f530a60ca8214980b041423381310652372442987430c76008c29a805d180a138c24a86fb09e61dcc4bd8b050d8a226c4d1816518f619ba602c535020a0cbc2f68621162228ce2e0805f00f212441d885a10fa9173621f84f488cf04142338a330b9a0cc2519c5230046139c40e86a514651736233852300460414273878b0e961214352832f1a2201f4614446788ce1732280c0851911119e2f68523020a14043128467065e01f41948d4901d2059c55a89a9180914060828467065e01f442985ed1369119e291802300ba1d2c21684e1086f14044fc443592ca2972219c4370ab210d42198467001d26462708d9f1321377e0a6800e9abb35744d4445f88be02142484ddd8db236fa4cac143132917ae3ee81e30bd526d631f812d162126464da89909bb72a742738a43147e0144215842d0d16013c2ac87bd0d99376625884e10aea1562658c14b196110de2318465086e1a2a6ebc7df0fba24821f9c3f304b6243a6a2c3ed1a89375614a829304ba2f626e9c79d0ab1374622085ad08f536c60f083eb045534ee3dc8b349a570f7c3868b7f165934963c48af70ca6056226dc44315bd008e01185390f16008c29c84db0c3219da690cae706020a9c63944db804614e40828cef09b6) (ReplayFast.packedGroup 6 0x21c1518231054206c450f865d00460484096812f05c21d644598247182209b2043c0230cba180c50f863f0362214c33689af113626945018a631772293444b832f01d6017c043815f024204b40978759052e151c39183df05c213345e282091022006c603454785760ba2170c12f025a180c31f88530cda26945018a63177229340758e070e460f7c2668bc51bce0b8214bc231052e0c3415282bb0e460f7c170430783c6077c0758b7113063714560424d8d96016c23541b1912e0ecc1978a1f1bc22a3c2a3809f18ba175c12682a30d8e0c1c0f787d504920e340ce827b03621db22a3c32f0f22378450f863f0cba008c07586030a8e1d2c5c6879b156a34447074c1187f20d0a5c6cc0f0eb1287e44b8e050b4e287c1d98e1b0eaf0cbc6f08b53171a1d5a50fce05112e197401180eb0c06387450f8e0b0c7a04bc5d5889311222ad45268bb914c6280c58289a91c0e19b46088bd3099a13bc37187230e421ae46294c118b4e0ec43eb87930046180c24b849918222a3c1d880230c4e372a608c72307be133c10482e31026157c6088bb0984b29bc1b38a72943f197470e8e05112e008c07586030b5216bc03e81671126224444a8a4d14c62aa44778e071c3e04b450f8c2519d218cc1f48a6f0aaa0d147108b0b04b60be41558a891b2d287e32e8e1f025a387401180eb00fa059c55a89a911222c144498a631772293470285af0b52225c301863d0cda34cc24b8555130a228c50f88590e460f7c1048bb105c534ce277846f099133a632e8e1f025a387401180eb00fa059c44a88ef11222aa44498a63149a38142d785a9112e180c40f8c250c5a18cc59a85550f6e228c6748e21151213246cb84730836385c53a8d3315b2087c1014e21800600147094ce99c3e387432e802301d601f40b388931772293470285af0b521a0433f86e11a561a2c3cd8d10984b197470f812d0046180c0758e1d00fa059c4498a4d1c0e2ad44d4889111a2298c5dc8e050b5e16a43368c2503c6081c11583d907be0fc46744d9785560aa426684c90e420b2c239841b1b2d387e44b83b1063e333a6f3c0bb1bcd387644b83b11c0a386e2d388429c33115420c84789c2b0784112484386521d943ea88430819384e451886f03be081c10183d9031d381e0f08e069c0b197401180eb0c06384c70a832f06520c7c4b9807d025a224c44a8ab515762ee45318959135219a46f886330c7a01f401180eb1c09385670a881f0ec9385e20b807d01d60a541498bb104ba2dc41014e159c26197401185470f21384e32e802301d6180c70987910a5218f433489af11362eaa709c65d004603ac3018973156a26a4708c6691c1318f47054e05984a105c267847d0e461c8438786d318a7286442c4c25804603ac4c28927143e258442c872307be1c346298c249be719a46f687649a670d2c5844973981e0c7a44bc65d004603ac3018897072625cc31f863d190e34cc33889af113637ca699c8970726197401180eb1a66232c55a8df39776104a699c9730c7e18f46438ded0c7218cc44b865d004603ac3018de1072a01e41cb8e0b1a6633b40c08555130a2c2c50f81e110b20f5c1034ced8406086c0e54c878b6a382a4b9c8970cba008c075860312e60cbc18f8bbb072a0e5c096889311222ad452688d1135236c4334891f0b62071c2d5820303c62612603c6f1182925ce70288978cba008c075860319da37cc704863f180e1d945f1841108261e44643872707d22e9c29481e103c60fe40988d8715be225c448889503e623445548a951946129418081d104be16c44b94e099c12301c6204e0f935219a2603cdf30cba008c075860306520c7c5dd812d1126224444a8ab5149a234454a89a91b6219a42d885ab1c1a082410181c907b2301a706cdb102fe06f4113822d03c60fc44904e0b903e380a704cced0c7a37b4701c5290f1537ee0af812f170537ce32e80791ad30cbc5f14d37865e11b2676c65d004633b4699c5b500f603ac30188b1116a2a545268ab5134e380c0af86691be2049c10e863314ee080a676c65d0b6a01ec0e8817f1a6e073c0d181a1170a069401180eb0c06321c194831f177604b444988911576293446882071a6630041e98ce990b22c2c5104c878822104c5d383fb07f2361c5868c00971f05e40ba804b004e2e3a4c0c17702ea02145a6414799362d34042814702ed1c761f48df3080119761988d8500460cc4707854304ae197431e8e090cd226bc46d88b91352382c7068d6907d237ec1c983af174e073c69b8d2f076a068c6748b408e171c74385868290ef1ecc0d18371039d19761988d850662310412b85430046383c32e885319721d0c20883e9027a18f42da8e0d0cda21dc4d789a91346236c4bb8a910456328c27a84f3162a3514221849b092e260232eccb918821d0c32e813d082218f46768413170e0e4c1d78ba7076201fc1e485b5102e19a43e587c7135e26a445c8977039e13d40cf8c869c1f17b43008cec9c1b0cc42a1807f17c5382e19884109ad325dc6b44e098b6a3612703c3d3040d095e19882569c0b0e4c2094dfd840e37f41044d69888a04e46b44ce999d204d45604e038246036c0af4e0187de247a12bc2570f210e9e19483a694a71c8c52944d789ae08b26ffc393081d33ce38d8cf294a736d416d82dd07aa038452943898c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x18f460788931122225455a889b1772298c4688b0511de26a411582270e3a0fc41f581c103861d4458582f706521d945a98d950e4e1d5434684f516c61acc62642f780460bdc1d78ba716b60a5c3f98dcd0f991d460118a210aaa17bc24b866d125a13343fe885885ef008c3ab87d5052e18043918b5b099a2c2c24b8554823f169c04f80870cba008c08f878f190e18f46078891112a2344582889d11de08b46f0876507e20ef403c8329187e13bc5e986b905ee1cf44568393072e1f5458582971ac21d42456c293051e1a541198b2e913b008c4688b05045a1d541de8c3e8ea3008c1948bbb0e46224c5dc8a630ea11e3e043865d004631041d3897311262ee453182190c021c8c61a84cd0172179c563421987620a5c2078bdb0fa1047e32e8087013e086408f821b00461e3c1d78ba7076201e46c383b50342321c2da8893112230fc5318b05099a13242778bd30dc61a6435c88628f1f067c2d3878f16ca0654613478f8b4e008c64381c102be1f5442188931772298c14b87230ea330d461f84cc852f1eec3dc8b871be9047e0ee80230bda18042f7881d02c6155444b8891115a2aa417c837700862ffc0d7409f823e18fc32e83f7004635a40b1889111a208b40cf8c0111262ee404f8bd1052e17b4300878f103a16046e94297823e18fc32e83f7004635a40b1889111a208b40cf80870ea22f446008ab5135222544778a911552224c5318bb9013e19a42c484130652227456c82f9052e096c45481ae913b169c01188970bce17a46cb87d5031e1eb44194897816e0efc5634751823e19746b48163112223446008ab513522a4455488931772027c1fb863f010e328c03c878f0cd2169c2da87d5031e1eb417f8833077e02dc3a8478f810e197401185ef130615544618101052e0efc05b81e8852f2e5c39d873f10d2054e11b872105b904061948100823f19746b481631122234460081dd0c7e2ad44d48895152a021c1c983b100f2047c33481d10bda05ec108411f87ee027c32e802302c622444688c01174e0ed4043863f045a0ec40d18ca303ba2ad44d48a91160a2aa44498a630b6a047c336885302a62e1c0c782ff016e2afc2f384c917a61054294845711b1063e39387431c05054e04383b117fe207208fc5ed0c0217bc332881b124a1f644f286b6813f18fc32e80230bf6027c2d88669135e226c607409f804617ec2a8854f07ee18fc32e811f013e058c4498891156a298c4688aa9135230041168669033e15842af84c9099e0ec405c86e717a2104c4be8861046a0ca204fc0230bf60fdc31f865d0766027c607411f823e35a204fc891156a23444d4822d0cd2067c2d385af013e076208fc0230bf60fdc31f865d04ba058c4488ab5155226a418086690e4e1d0c2d78e02810f1974011860301d6225c50f863f010e047c0a982970a9e15440c7878f113a0fdc6008163045a077c4498891156a29345318aa9135219a42b0855f0412132426786e712fa097456c8301059e1d0c527c329170525f6560886f1152259c53c81ae913b063c50f863f112e197401180eb0c0622720c7c153031e197214bc1530cba0a5c0c7c12d025e0c7c0c7429782a6287c31f88970cba008c07586030f1e0a5c44ecc791139227e44d8162913b19a433685a710a60ec45c642978c7e0fdc6008163045a078c55a89a9052d1e3e32e802301d62e4c46b477387ea3802170c1271bc90a5e3348589124a16e20c7c7590a521e3a0a9c11f010e287c31f88970cba008c075860300fa054c0b388931122225455a8a4d1772234447789a91c0e19a46f885af052e063c1ec823306961dcc10382e3051e1b640ef870f122a0b820c7c18f1612227444f81e3122e0fd4114822b0352379214bc5af1c0e18fc104820307b2077c0f18a4f0aaa049c58583f512f9054e043865d00fa047c50f863f112e008c075860302a60a5c4d7889b02be04bc3ac83290ec92b0e2a7841715a5293e56085a90b5e260c0f1820704060d4456142978652008c301866d10a60ec4527840c82a701f431f812d1b0e0fdc4488ab511a22aa44d48db1180219a46f881df03c616bc666898304ba2b6447d83010e760ad208fc087143e18fc44b865d004603ac3018001000601bc14b811f0836054c19483b1081a0fa4527812d1b0e224c4488ab514c6234455489a90992133c600822d0cd237c437381e30b5e260c4dc896314f32d643a184ac949f0ca41fc83fd06861e7c5278a7882a7008c08f841b052e021c32e806f143e18fc44b80eb0c06059c11a889311222ad41d8886114c6234455489a90312061c26786691be21c3c39085a702a62e3618f874d881a0fe41fe86cb945e0d0a170c1e303e6260c16c88fb056d054e09683f7180234840f1873f1659047e14b80870cba01bc0088a1f0c7e225c01180eb0c060b844488ab511a22c144d486690b4e0ec43ea87d7151e09f43cd843d0d96047c3a687650f160c7c294812d07ee30043a1815315ce13d40ee8bd3054a10fc24a8b8c8e9b18fc393874b0e9a2f4c0978c01172e054c24a84f503ba0a9421f8b8d81a6025424746cb86521d9420682e90e9a0e2c2a3c3c5080d0b864b98dfa852f021c32e806f143e18fc01180eb0c06214c33689af113625cc0af8d87025e2fca0d8c41b08f9021e32e802301d6287c31f81b110a631f419788970766) (ReplayFast.packedGroup 6 0x16a42f9889b13060b840b2436b8d0a1a1c03e80230db61c9c6c3876b156a22644d489db0f0a215c3cd881d102e17b453f87f30cd22e9c2da8d3c80cb03ac01180e301d2035c06a863d0c7218fc032872710861d6c096868d158e10dc36d807d09ee05945978891112a2aa4477830105220a4c1b583eb06920914331c8df168110de28f842d09c210dc27340658c7e18e4319863d01d6008c07180e901ae035412986ab0b5e198c2da898311be0b845608065161211c45978b5306422b5c53789a096a7059444a889911de276c14882930f0e0d2434d82449613035407580e904a61aac2da863f00462b1c27b8adc960f11e434c8786953f0c4c6bb46ab81aa03ac07482530d5601f456346ab81aa03ac07482530c7e18e431e802301c6035c58386ab153e1b6c23e8b2f16122d2e0968cba961305944488895155223bc5844b2f8d82011c5a54b0985220a4c11883490d420bbc1788245054a0c5446e82f907d60fc448b4b0781aa03ac07480d704a618fc01186ab08f61b6c54f46ab8c7e18e4319895d113622e40b286ab025a2b76200831513412b1e31f8cb6953f0ebc1908ad718cd1aae111812714ee072a27bc07d0db618e43198d87112a22644ac89db08f211ec2d78663130a1e1c3c286991a05094e31e862d14f212bc258851f04a6146c219ca23195627da129c63d08b6115c22c8433001e156434584f704a615dc3554a798a3e144c22d845709c2138c2178dd9001d2966096816515ce224439688d115522b6419cc865000e23e44528339170a28960d7822486730ce412d8c6294432b54541879f14fe20e42e287d0943f100418a84108317082410381e303be07844c1818b03122d0448a89cd87e20c024e0c7350c9a13d24bec56b003a2c224b9c5310f1524c6384872b0f0124b638a8db691b3110c6ab489f99ba19ba44ec10b0a6e27023f3cb850fce17fc2f98d5a8fcf081c10281810852251448b885d10be24bc05987e71255216602f847b0a01210e31f863d0ecd1ff61d487a318b11e3e22c82788ae712442b9848c812b003c04a845b09211d9635882928eb330ac636475783460732024c1a100ce097409b80488eab08c46b247518f261aaa1c2c3850ed91d166c484ac8d87124401484888d77115c2ac465d8346069448c8adc8a8f0434176452980d6325215ec687057a2fbc174810904a9148e67081708773019c43743a783c226144ff87ee86ff2d6c52c879886df247c5ec8a5701e60b8a0f3c06f01ce059a04fc09f0cba04b40978759063e1d92080c7730459027e04f831f08260ea404f8bf9063e104204fc65d0046027c07683290202079c1b785b500f6361c55a89a91be50dbe0f3865d0046027c07680d506520bb4178810101b6039c1b78b830c7a0dfc33489af113608646b8437f86522e0c31e865d0046169c2d885ab16a61d94421824b04a61c9c5d38079057e361c0078891006e2c145608bd3092e260a1b7c1e70cba008c04f80ed01aa0ca417682a5020218fc1fb8a4f0e861d946b186fd0d161b0c1b789af0cd2169c3ea83af00f22e5a1b7c87f05fd086603c8d8683cf1974011809f01da035419482ed074e047e208841306fe151a04fc65d0046027c0f3811f0aa217ec10c85af082e0dbc03e8d3686df057c4498895156a298c4ac89a90992133c23b847d0cd21b9c34786b30c7a29744b28951196612b210cc02303ce047c2fd809f0cba08642d8836f0cd226bc44d815f00f234da1b7c09f1c11086601185fb010e19741d38c0f11262ad453189a91c2217ec2d3855f099e1c8c10c41e7813e160431c81e706de19a42d385ab07621f543eb839b8f763094207436f98f219720f3c581004617b43008cd6823f027c32e8023023e079c1b7839b00f201ec030806d065e1e4429487650772260c560849b0eaa227c4bd43b9804617bc24b8669160e1d521cdc36f023e027c32e802302be2ad44d486690cde18042f78925143621621b7c1e7023e027c043865d0c5a18cc31e8ded130615546f088a3129e008c03c8d871126224444a8bb915522a544ac82f706de2c2c1f5839b1c160ee423d847d1876106c0e581a11582115435c82ac87730a143b282f9054e0ca21cdc1d1039e30ec0d08ad31c150dbe011834514de2cd43b2832916b60a5a17bc39518c1079e08f809f010e197401183a71a6e303c4498891156a2ee44688aa91352079c17b86330aaa0e6c58583f106dd0e6e69b83a700460d145ad8a6f144a2a7a1b7c09f0736008c32e8087023e0e9c607889111a22ad44d482f70c66260c4e6890b0c7a2aa44498a631a6e096c18082f905520aac44b8a890e8a0894264867d0d5e06a41b78a751906109a1cdc087004617b43008d010a6a148c537819518de084217bc6690bda180464f852283cf0ce419b83eb05ee08ac11681e7194d0bde1f582a705f20bfc35d83370672008c319863d1306329c4e682250e8a0ee438782de823f008c32e82f7013e021c1d38c0f112a23bc44888d11126298c5dc811f0b4e0ec410c87570c021c8c5ad8c35099e13343a88e0b00fa11cc1cd83f104b608941b7829287372c2c48c85551262127c1cd8dd48ea3197417b809f010e0e9c0118c0f11262ee42d382190e4630d41d8875716b62ad44d4889111a2298c44d811f0c7a08ac3a883f116150bde08f85a7013e021c32e8023190e)) (q (ReplayFast.packedGroup 6 0xf1409683f103a60bc4190825b05f2244c43d836b0c5a2bda0e9c2a505ca10341c983b107e214cc01181a3044a235c46a8911152a0bfc0e487270e72017c01740898a660cfc21d81d3062a0bc4127836306ba003c6c681d7011201e41ca81c9115e23441128121025e0c0c4e240898112174c0ed41d78346174c0cf81a30112075a0e9c533054a04b416283f104b61c0c17c84e309c2244c0ac8613085e21ec2dd800f044a067c0d1808903a51ea615282bb057e04b41f883430876096c17c8913113221ec115862d0f4f2d0c57b443b86422b5a068c619103a206c1e6834306ca1ea43d382f1062a2fc400580d109c6139421d853286d30da41b98619060a12de40e881b02b62fc400580d109c6139429986a517c9056e30c881b103a0bb4177832104fa002c01a84e509ce1bfc0ad437387ae0f7448f4305867a2fe418a83411a1d056e25b852080cb0c1409680eb004603a40ad806501aa0c8417682a508da1cdc1fb82ff122621ec54c894104550c1607580e902b60354189830506e525060fc8cd286e70354074815b01d60c4c56b837317d62f745fc8b908d671acc01f88e8860b0c146c883a0860b0c4c56b8bf906e60c1417646eb8e0a3562371cd15183d0c16189830505761b8c1248941001d1b8e189829a86e70c4c1378d7686d708ac1b9822685071b8c375415b80ca03ac01180e301d2035c0ad88570c0a2e0c33689af1352226c4eb872513122c2443782830e521cbc3414283850601e456e428385060daa4e3c29305220d2412249899a0631ec6c347258dae1c443c345b9880210ce18a840c86d7361c56e4283843232ea0adc28301d6008c03280e301d2056c42a8b9706d604bc21980790e3a287c57087391122234455485b88e3b170c37ccce3081d16e61f48a6f0e3a08b4252834519cd10ce1d88d3c86d72e5c3dc865719962cd43f98a6f08022e9c56a879f144217b43e882190b4e315a0adc0eb00460dac5cb858102b601f42a5843282b70dac097815b0506019407180d70b021be40318ae1185a2c4444885ff03f217cc4688227124a06842dc46f98b0221bc67f8b1100f21be43f983a31a791be62e184f7950629ba219c12f00ca03ac07180d701aa2b8458888910bda07e467f88d1160a138c113886f092a0114277436b82b603ac14180d506d6147c66884570cae144c28d84b108650dae075802300ca038c07480d70db601f427b836b024e05945888ab91122225444c85ff03f217cc2d488d112b2276c11389830f0e01144c486e3153a1c921b5c02300fa1b6c27b885d10ca21bc4e389cb06d626bc4d4889b13ae361c3c386e316261c921b5c66f0cda16a467f415b81d60a0c011806501c6035c06a815b0e6a1ca439b872f0df22f44093836b000e21bc36d894d0d062c1c2d4866f1352275c43c8d6f0f0d2c1e67f84550cda26a44eb8879160d2a7634c84788df3017c03e8a230a3e33442708457085e145c6588dde82b703ac011806501c6035c0ad812f17a201f4031886f0df21e1444f8cdf13ba07e467f88db0b12089a37cc0e301ae001c4a6886f025e03ac011806501d21b4436b8b8d0d061e0c37289a1160a25dc4d18a131652334c414858719fd056e07580d502b62f4402f807d00f2147c66885d7086f115c248415b81d60a0c011806501c603540ad836b0db613da1b5c1210a3e334422b851713ee13446ed428380ca03ac01180e301d2035c06a872706d60a0c42a8b83086e04bc096875f0a3e2cac6e7443781d603a406b80e300460194393828310aa2e0c06a836b17a2017c031886511f21be43368cdf135e26a4143897713ae1e0c4d08b53086e1d7a37cc02301aa17b454e8bf310361be43b74bf3862a0c0a5e8c0eb01d2008c42a806501aa0594588889103f22344600822b062a2f161f48d78970718143368cdf13521b4436b89d70f061c14341886f1613049c0318b1085071c9c075802300ca038c06b828316922c24302866d19be2c444d486d10dae018c4eb886f0f061c143414b49825e04b43b34b0981d203ac14180d501ae038c032836b172e17043dc835b0eba04b43ea83b1174e01e43f98d7516210a0e06a80eb01ae03a4071806506d6008c42b8b970f721704141835b8f361f32141c0eb0046035406b80e901c601941b58857172e17043dc85810e4e1d743ad812d05061b443ea839307622e9c03c8219076a224444a88d1160a2a5427a8c8f0b6238340e4804516910a0e09680e901aa03ac06b80e300ca0dac393802316122b8410c80630bae0ec40038a57114a25345c1828304fe096c12f8b8d16c226844bd88db1b62247c0d787d1044e1e4c0f881f706b52e5e53f8cd6971b27744e889db11b62c1454c84f508a616142c7866903f2089a5c1c86511f2008c5c18b6113ba274446d887f160a36c417e84f30dea0ad25c1c86511f22d4c4bd89a189ea26842794b5391b621fc6d882fd0dd20ad2584c0231122226458289db09ea13cc5b089a100c6097456349a18dce345c2a989a0958f2254477889115520bf414882a50a71268642e8007138e2534392867d08a50dae39380230db601f427b885506d61d743ad812d1b0e224455a889911a22c144d489db09ea13cc5b08441088a1b9c0038d17114a01740f18c370b6a1aae1158373035d0dae1b585af862a10046bc44f78f0a227c66f89dd0b5e) (ReplayFast.packedGroup 6 0xc546bc403f942e284c44d89d702ca1e0c009803f1341118e28f84851bb500c6018825488bb18941c1cdf5052e29ec40d881d0fe21e743458a390ab21f5422e838107061b3441d85a48867186456a881b06d31fcc2e483a106c334341a143399a0e1392182ca850ab107f6299802309ce138c24a8d0b01d31cd43268bd281af1e143c387111a05028e2fc860b13090226324844112a901960748cbb01aa03ac074806501a2022407180d7014614cc65b83af0ba21f543eb81fd071a1b246c58b89060a12420fec3af0a660c84068829b06c2092c3d581fd0c262812133c2ff06020ad447c898704ce2192182c5330b420564339847f09cd0b964188d2904590b160308ac085671e0c38289870d0623e4437812d00c206840b28ae711220ad44688e14849f238c13440a3804604b419080d1049e32fc03d81651122226455489db075e0acc65b885107ee1e0c3c28ae706021c4438286cf054a096434182e7054221bc124803701450ace0118737196d093e01187390642327417282a5049d09863828782849f04b403d8ae707d23652068c619096e0342122c5ed0ce5085e122815b91c21a0a044c0eb0046022403280e301d2035c06a815b10a2098436d807d049e32fc290821702b20b14397872905661c94341886f09c600dc25889cf001d0ace01182c50e521cdc42886db00fa093c4e989dd13ae226c45c8b43024e0b845a382b2858b056401188510db601f412785210f0a274c4ee89d113ae226c45c88f515222d0c6c3812705c2217400388dd11c6176431685590ab60acc340867f0fb6271c41783f504d50ace432896111f2295c15984a9058a16b451942c585ee34bc5a08b850ee61f7c491424f8e6a2f2457042178b7a1604130807d00461b6c4288cbf0ca219cc2f6824f1686048409382e110ca295c4b082c50f0a274c4ee8a4d140622e437584a90bd6260c53b85b3040a085c0e542c580461c9c39787290a32146c52e84af08c636e2127c02310a2224c44c8a0313b61bac39287850e5e1cdc52e831517be295c1788d79006e2fe4127800e84c314cc51a819304c22bda157c45713f1098601188510c5a09842c08651025e1cd457088911132234458289db138213cc3c287830e4a1b4438288630dc6068461b41fd8ba214cc0dd81fc84c314cc0fec65f137d06ee2ce87d48327174429983b10cf629ac0ac415b80ca038c07480d701d603540ad81fd0caa194c2ac815904c20abc097802316861b6c03e8891112a22644688b0511de276c2dc8db10376064a130c02307260ec45d38079076a2b8444a889911de276c15786db052a08c413081bb83762d82157c533137907f60fe8af684c30c5415c82e683fb32ec0118b4b168622644ed889511de224458288d100fa1b6c6d8819303762d842908cee83a724bc48a88dd138d06ee3888705122a0a4c4e38395072e198a0c9c023197e0b1427a8b61088a110c388870511d1056e03280eb0046022407180e901ae03543168b4b03262bdc36d815b168601f465e8899058a276c3c087110e0a2454563415b804618b457b86db169601e41ca83970376246448b891f1682267446e8a570342056c4498895140623bc0e981fd04ba32ea0fec8ef10ea162c2228291138e193c34f85e30bf2204a0ddc62d1696078465d83eb0f4e224c4488a4d11a208940d081a5037621bc10285db0c1615520c9c0eb01d201945a5808901c6035c0c983b503c22e9c0fe82610342056c44888d1044a0fa41f5843284c32d2c0fe81e110de18b457b8cef1686148444986490c86293453b85550c1608120fec3370c5a008c65f8cbd15ee192416283eb16861b6c03e8a59121e2244157825d11a22aa419c419381d601943168193076217543308b0302b1064e07580e900ca2d2c04480e301ae07f442e886510de25144c6899f00f218b40c98533140a17b40ac858104c22b8c45a4261991e16dc2a885610c9e0724570821b0a82224a0c9c07900462d0c36d8895152a23bc4ac8c8f0526160c2d985550c862cbc0c9847883fb01e4075802300ca038c06b81a102b6225454a88ef12b207240c0817f03ee1b6c149804704c211e44a2819283ef14cc692415b824e01e40b2408980ca03ac07480d503ee07f404483690f52250418a81a1024e056c5e2822481a30c14068415b80c2049c59d40d181a2056a4a0c1a100c2049c10c8891112a234454a81c9072636bc11247a981d216ee1d7843b8642104a205c165078b2e7c3c343698606049c0118063197e32f439c825d1b0e2244554830107d20d8e1d8840e83a71c4438289c704c621a2044c1f700ca03ac07180e901ae03544328a5711f202240ad83d706e6074c65e812d06c6244c44c887b06d618b43d382e486c70fc40eb825b06070c8464e41d381ae038c52b80d501d603a4032808902b60dcc1eb886511f207dc0d181d3025a0fc411288d71222075c12d82e586420bb20ebc2f906021bbc15a41d381aa03a4044831505d9022606a80eb01d2019406b80e314ae0da40fe81f701a20dcc011808903a6075c65e82a5025a0fc41628ae700fa0c8456b840a858b008c39c8cbe83af01ec0d181d7025a0fc459e8d8683af01ec18a82b905e20d0c11882470db60e5414a8ab10391074e1c983b100f6068c0e488b5156a361c18a82b905e20d741a140898f520a9404483430572))) (q (q (ReplayFast.packedGroup 6 0x276c1c5837910a2231a1bcc03b025a06ec032816311220ec444c89db11a217545478a2f0faa00942d1837887170fdc0968737037601940b1889115520bfc46880af1132276c582803b071601c401d83f7025a21b465f864d138203a405484450dea345a1c5c8510762104c0c987850f061b6c38c832083330cf40cc8a7286f300ec39b83f7025a067c6fb822d174618b4330878d10a226da0ddc3f7025a1cdc01d83790c3606ec42887170f06277443f82ff13a22a4444d89d314c60f342ac85ed0baa01c41d88a930faa103c20387ad0b460ed4418882b03b2191432686f300be32a40b080ed01b60b941338419098d0de601d85d506f200ec0dd83cd0baa06541d886610faa103c2ce838b0eda1a143d58bae879b065c30b85d506f3085410880c10762024a0ddc03b0baa1874330862d037619442ac819716320fdc0968163112223445d68210837700ec30e85d50cc20ce41d885d50376156219cc5570cbd0bbe3288d92853321442ea861d0cc108065cf816083ab1e0c63584ce831319140f440af83c61914115407180761cdc1fb812d050e224c44888951132293453188d115522a544ac89db05fe0c04057862d0c9619143268299044a0ddc19c87830f02214403880e30d6a000c00081890c32148465f8a050ce601b453b86db0b4e08040e88269076e0d1c0ea418980060bbc0c486f5182501c635a80010c3a171c33b86610db601c429085a704d2106c63a8ad286730ddc4ac86e9067221443bd8cd901ce1c6c1bc861d0b8e1984038841b1b510de600180010312249c4dc88f914ee0ad41db820083130624304820286730ddc54a80010f0a1ad43478869126a22a44c188e3035e09a40c182850db6291c2938678853302bc32686450c961cdc09683f7050e2244554830105fe22644ed8893149a2254001803b077e0a643c287830d6a1a3c374898710d222f447c898303d20ad407181890e360b3c16587190c3214841048aa50ac601b40aa4299815e0fdc0968737050e224455482ff077e1934322864b0c5a224c53180030076214414c833901ca0aac66c82ef095a25844b38927118610840f48609099d0ce600182e5019a3364177c4cb099a106c2f6852714090b9637a82b51a3212b214cc3bf00061ba466c80e70e360ad447c88fd124e25944608421095a07a430484c8815f1cdc09683f7050e2244554830105fe22644ed8a91160a23444498a4d112a000c01d822d04560ddc1df803d10a202bc3c086e904920a6407182e510661fb44fd89fd13fe0cec47d89631316061c15a871b059e0b2c255820901d2183c2b18565197e05540df888085cb1ba41bb85910d7e1ecc4f288f7126a1c5415a429983ba000c000861d03d2206c40e88bd0fb22ffc45388330b2206ba124c1e30bce172430e80e9103a19843ce8c42815f0fdc39b8003050e2244548889913b604b455482ff06022344115803d10a207741168b051126298c01d877b015e078c2f385df0b9218740748c450426148406a84cc815f1cdc4488aa906021ad417f83bf06ee225454a8a910006000405786f31066164467887b313ca27b44f588bb123222ac47281e9030e06bc13480e300f234bc140855f02a902be39b889115520c0435a82ff077e2a444498bb9000202bc36a86d70ba209a41d788e30faa250c3d687ed106502be1df800300021cdc4348935130e22fc5a088e311f207a413482b501c60f64638403d877e20bc3c28783049217a4379868f10d2261c4fe88f90fda1c6415a403b8e6e0fdc09688550c7e00ec1728249053202bc01e828711222ad44688a911352300411688311652177c2c4855d19e10a1e09681630026361a057c63f0e6e0fdc09680a905fe244c44c887b02c602bc60040a9816202dc0548162807b04b41fb873710aa18fc1728299049200f412e800710de229417782ff050e1e1444f89dd1136236c10c822d0b1206ba143c2870dae361c34188990dd2276c3c142ef92262aa444c89d11b0e0a1c3c242e5807618fc42a873707ee04b457483011226244443d8a99142630041168b291062177c2c4855d0d620dec678403d8c7e215439b83f7025a092414c89f5007a010c6c38b0d04590a661bc837705c9092635a86bf0f0a20c4107ca9113a100ee31f88550e6e0fdc0968cd3136a337c4d789a31136236c43f8a9102c6300411683011062004c057803a819b019406a803f001611fc06d80e70bda1874066885519a6268c548863f0e6e20c44d788db025a08b44d489d710fe26d43c28301007700ec14386b506f227d2066c45d062a0cfc5418bef0ff1002e06a820f103620741e780cd03da0bb4177800b04fa0c82107c06501aa084a066c0cd03d9033e00580cf067100c63128ad514f6206c40e879d09521a2c24283cd079e00c4177820f0ab20bb414c82490f7a1f540cd85c489531bfc38084e50d520bba018c3cd079e0bbc018820e890b18943fc881a8607167c1c8403f807e019431280d501a22b5440d87d908ba04b41818535052e3354537807b0b6a0c840b286db112a256423e841509ce13942a584f909f62cd2181c63f08fe1cdc181445d862a2fe46bc430390aa20bc5098a1513ae2a643c2866f0db616d4181403f80ca189406a845d08c604bc39a864d01a2215440d87d908fe20bc50b8a1311b625dc11589c1015e00fa23fc3e907ee) (ReplayFast.packedGroup 6 0xfdc326874317462f4c27a822b15ce0c0424d8497088a110c1df837714bd0906011806502be224458284f5088211140ef8a7508862f4c24c889512b2224c0d18a77048a11f42d98883060e2dd44c28241123d091653180650046091434a868f060e182462d4245926a270c36e423f94ae23f2105c3b1154a2bbc62185c6832f14c4058418f8c1a1c8c408418987b22462038c12d07ee01c40328163112223440578b051552224c53180cd0016008c0cb822b045a36c40ef818f149e1d0c5e984f505fe0c0424c80450b1e06220c7c071025a01940b1889111a20fdc00580cd1126298c55480af032e08ac0ef8db1045a2c145dc8023031e1d0c5e984f506021264022858f0d820ddc43184530e4225340038919047e06ee1ec82e2831f01c4096806502c6224446883f7001603344498a63155202bc0cb822b03be36c41168bb9149a2254298802301621e2c0c78b590e960bfc180868d0556010c12f8bb70d062f640378b0b030e0f641048155098231c20cbc64d149e1934325853100460fdc058878b031e1d2c17f83010d1a0aa4155825f122a29744b28985095a182421084c883131b0415a845312a223f2066c00b013d01c6005809f001614c403880b1865e1e42038cca90e861934005802307ee02c42988070816304b46c38ae7112202a44688aa9160a08ac11684a506022f4c27a83bf04be125c2c78d4080e3174402f8079179e19e42cd865e807f17b430d8717099900f60cb81da807708940c4822c806315b40e6400b80e21cdc1fb812d0376002c4ee889b10fe0c0412c80310342068c01d81630432361c06d80ed13ea017c33e868104ce0ed41d08321054100ee0dd80310346068439b812d07ee002c4ee887f06020bfc4e88b05113601c401d816301aa0194058861b0432361c4fa807b0d82270423140318e6e04b41fb800b13ba21fc17f88db113606ec0388225045a0efc05b8645025a058c6c3806500c22b12005c1bb00e21cdc1fb812d055a033401f800b02c6224c4488a6311a22aa417f8301006200f40578245044a08b4325820a848b2dd425486090dd21bd4266420b87ee04b439b803b055a06ec005816311222aa417f83bf0602033401f8031007a234405786b5112a2a544498a6300e22e8c116862d0416091437486f508ba132c266807b08e607d40e54245930e29741338961130a1c6c25686090999082e38986d50d2617442938245099d00f639b812d07ee058c4488aa906021ad417f8b0511a2224c5318071007600f4105864b0c8a093c2548225077e07a445e88bf130e258c3898693095a132a254c6b50342068c52b89f5070b1b5c52e424f8dd21bd426584cd0ac6249c4cb861084171ad4115822d077e06840d18b6d049e21bc4fa85510bbe179c33f894b0db607f621384c8807b01c41fb812d0c9a03a411586f5077e093a018c03b055a04b4005816311222c1430c803d0416046401881fd19b1082e156803d007618640668737025a0fdc0dd800b02c6224455483010d6a2a44468803f00e2034440d89bb0fb200dc52b89ed0416193466c420b841608b44198335034a1eca01ec0cd0e6e04b41fb803b055a06ec005816311222aa418086b505fe225454a8a9111a200fc03882ab095202bc1c2820b045608b419a83d9007a06843bd890313e90e1630c86b50c5a192c32683850a4201ec36a8cc90ce629744c185a714ae060402181ca89530fdc096873700760ab40dd800b02c6224455482ff05562d5c30c830111a200fc0668071090a093e35a822b045a2db40d081a5034615444fa86d719f9002e01d82ad07ee04b406a80650c3a093c44888d1001603b410981dd04561216316864d056314842ec400b8076019430e800a849f00ec15680650c3a06ec6c3805f00f6093c076800a849f18743e1403f855a1cdc1fb812d049e0bfc489889902c6036c06c803e849f06ec09680b707ee00ec15680b11726235c115864d044a068c66c80b1056202ec00280cd055a00ec39b83f7025a02a40b1862d0c9a224c4488a6315520c0435a845d0daa1b6c49a824e88bb17442938a050bda1e342648457082a1222066c03b055a06ec038873707ee04b422e87810e0e1c6c38980cd02c6224455482ff095202a4316864d090a171a25bc18102fe2482254c3f7060224542dd448580f61cdc09683f702c62244554830105fe22544ac88d11126293438987070076001405480b70c5a192c112847f0b4e06f433085ed0406187223fcb5d08f624d44a6845488bb00ec15681bb0e6e0fdc096845d00f61e046c38ae711221ba44688aa9160a3364038873707ee04b43268da701d202a411584a51b39117601d82ad079b18641c5c5330f110e1630c85330ba219cc3288c43085627dc6a48d1f06f311641c242b3926a270c36f42ad90a206ec038803b0e6e04b43c287830d1e1c5c3828719055a186c08c82b31122058c6c3805f00f628c4030853301f2124c53880ab08563422159c0710e6e0fdc09688d115520bfc18086b5126a1a0c4718379016e0acc1bb822486f30c0417f886f04ce010c1df822485671ad41fb812d000a02a4134864d0db6118a156c8510e6e1e0c38c87050f0a1a3c03883f7025a01940b18893112229344688aa9015e0bfc18086b514ba0acc05482ad016e192c11280a306ee2e620ddc737025a06ec03281631132)) (q (ReplayFast.packedGroup 6 0x228c5d880870e360b8a347c4990e7a13ca331c25d05f9197e03d8c23166e11ea2f5c739088218d427a459f846617aa2c1c5830b3d16de12d839515660bda2c1c5830b6e19165d387ce8b6f1fcc1fd88190b6e203a307c25d03420a4447988b7039517ae1cb8d2f15620a522f1cdb519d5173e3c38a8d0cdd16de2c98a7e8b4b1fcc1fd8b228b3f1f342c1c7b91afd0a7e1d787d684f72bec337405b94e21f5c3ea849117f61eec3db829f00b609ea01ec03d0ab115e61328210807300e40728ac08073058c0b380391b7515960378a568abb1cbc3c24183813e060a2a8c5dd0bce080a2a5cc3718aa089a2a0c12700c2057a136c24704962fe4136453585ba0b7c1a782428a2b29b4171426d8ebe09b227dc2b711fe1a0a26dc8571491132618c874c878b215c302866c84ef1f5c13b87d4816302c41e243b3897a0e6a128c85704a102c605883b3097b17142e743b387660e6a22eca2f184d0e6e3eb8d3d07361f5221ac5d50af22a1a1e5c5f10c6619b21e2c31919390c961e28166860f1ca452e42f9862a186c08c821318522fe420683a307960bb2172c1db032a0b3e5fc840e855b1cd43c1426781da32f2132c6170ab1093e5cf8782848b14542ac42418f0e36b46ee823d8da229720ebc4cb099a158c21341b980e206be18f8c4e83531b6420c82370e4224dc267824105c5063603e84da83070c7c298879082ab08d420d8154815314b43c54071825a002c03880b100fa059406688911552060c0c6852d035202a43ff8b58835314b43ff8b56830f06940e540a9801601c4058807d019a0634296812d07ee060c05482a90ffe2b9a054c00b00e202c403e80cd031a14b4011812d07ee060c076816511222aa44498a63015218b43258645030e13e40d784c90bda17620c3c0a90c8a192c316800b00e202c403e80cd031a14b4011812d07ee060c0b2889512b222445548495030e06bc0d486d30f161c9c57382ab086a12b20d7c41b082e2edc4c281d6835308f423e418780461a3436c84190e96283423c40a9801603340c6852d0ffe0fdc0968071016201f4005802302ca2244468822d045606340c180ed112a2564554889314c6293457383010556097412f8bd9030e13e45db8a5d037206ac054418794c629342f3824f095a06ac4b0891f14ba219420c818710c106360058023025a0fdc03880b1030619340c640a9825a0fdc0058071016201f40668183004605944488b05155223440d4864d0e862e8c2528bd309ea2ea411580a916b2125c22081e9035e229c45e423d8b4e19e20d5c0af12a206ac11e84fb130a077c3048ac30ac2080a11ec64b045608b40ef85890b1e21aa0d5c0af000a13ec32581aa8477169c23b41e5872e08ec14a4183801603340c1852d196906e60d281a112b201f4073841b03ca297436c823d0372055211cca5710de29744a986d91c31060e03880b100fa002c011812d02ca22445828aa911a222541fb864d0e862e8c2528bd309ea08ac57380a916b2125c24c8441077e29d415a88f9114e249c19d8865035e060c11c80e702a906363a1807d01da05845b38adf1126224444a889b0936125c24c84450882110c5dc8a6315522c1453a8ba916b22f640c686d90e4231c451d8937048317b43c98809103906365db8b6b0d0605540c68b0a815304b405480db05fe2b940b141a98a5a3202058c00b00e202c403d83068163002c0968245019a059444888d1035236c432680b083af1cec6e141ad8c12060410141a9825a0fdc122800b004601c40b2889111a202bc44a89591552224c5318a4d019a01941568241035206b432581d7044a06840d1891f0437254413341d78c9618b42968a9500460fdc0ef821b09f6247c0eb82cf08322dc413288750602112439d8a5c859f008c19284ce83af17b40fa8ac9039506b6115822d03be068c0d284fb123d06a60058245019a090429682ad025a0fdc011807102ca224446880af112a2564554889314c62934032845d03ae08ac11681df035a06a41bb84fb14ea0c0417c88fd0e761cfc15a8a5d0e42133c2f68aa483af008c4ac845d07ee02bc316864b097a075c10d8377040e080c17c897d099e132416780bb05c9075e011895908ba0fdc057822503be075c26684cf082e2dc44c1826512c60c0439d84ac83af008c0ef84fb11fa0c945b8897d04ca082417c82cf03ad0c9601184c90dce0c9225ec52d0046183465743258a5a008c24a84ad097a25841928265060221d43938a0c864b21945f4820902aa0b4c19244fb92ca26143048417099e132437384ac88bb0fdc057891f16162d044b288ab11ca23ec22e864b130a182420b84cf09921b9c256800503be289222ec3f7015e08ac11681df08ba0c040eb873b0e7e12b434184f988321c84265445d808609a40d7858916b9090609683f7048a002c0388165112223440578aa90c9a1d0c5d1822b060209041bb845c855b04b41fb8245001601c40b2889111a202bc19a82ad0c9a1d0c5d1845d048208aa156c00b05591176038812d02ca22445828aa911a20fdc3268743174613d41808045088609a42208d4e860f0cbc64e424580160914156c0cd016314b405841e592a20794133c9850b662b0a0f2c1e50bbe179c52b841b099100ee11283bf0075093e1df85e70dea1d140f442458016008c038812d02ca22445828aa911a2) (ReplayFast.packedGroup 6 0x18a40108a2f16ea295c12a87d503c62e9c10283b50bc61b961ec891e83b317b431281d9101500863148020802f02ac01180170dae2dec66d8625004328bc12a87d5174e178c0778020802f23c44eb85ed00461dfc14a869b0dca2dec66d89e90c4a005c2f482028e7f068c1fb8d990e7e20ba3a5c76b0d5a0fdc248809d00be215439388d711aa21ec4788a95142a36644178af10392068c39fc7b319e227943f187e5126a140c32e450d81360e3c39384d50a4a2bcc3168c430b02195c2c9859d09121054248805f013a140422f8cf9085a1d7c011876b0d5a13fc0c285ed07ee02ac42a873f1b3220bc39083710346096c2f589af0cd6135c09b850d0452235c478828f05261d1600d86d719b51cfe0bd85ed0cae0e3c2928593091210b43af83f709221404055802308be33e462188550b02026c3168a17142a236c54c866b037a08a411681dd026e08340f18a768a1b17a41e0850c8e430fdc01188551b3220bc3d98cf113ca1f743f2862502fe24620c2c5ed07ee008c42a85b10cd626bc4d189a7117217ac5488d990bda21dc4f7818503a224a41c98d2c830b06040c286251a8a2c2a27fc52509aa2bcc2c9845f09fd17ae43f88db0346096c11482fb03ba2bb22f1c327057e0b9a2e2c0ef07b2178a286ca77157d140e36b81e4871f13541c785030a4a145c22d84ff99f2138a26ac4b10a02288a1c7c5030a4a1354286838f1472122427f84e08a1b140c292851b0a32115c25784b10ab214042b884608a0714946708091021610bc246850d0a0629e22d1ca6f16bd1356292810b19f213546708bc68a2b08d407785151a95161e11484d183e607321d3c1e3074d119e4c28d02886f244417d443583c617cc103440787ee215421b8229045604cc203866b0386070414988ed11de29344ea8434886f234c46b8a4d13ae10d616b877e880f26944d789a91346293446d89d7152208a43bf882f0346068416b817d08cd0b5e10282d70405026e04d85250bae101c21584370ab1101e04d852509250e3e21584d10ab2115c28b42458856134412243898c5a18f43ad8a5086f71b3c52e422f84be096c3d941d98f261f320b4c7830f0a1c9438286d10d05025609b825d15d1014e57d8b94804b1b6c66f40099b0a0cc419380090e321c6c02981690a760092029cd85065a0cc418e8009064e1c6438d8053012a0ec4513810f045e103c40d881d042607641e481ed019e026a0b4c3891b0a0cc402988550c7e0cb418e8009064e1c6438d80950e6e0fdc38483b1080e1e1466f838f13a217b42ff85f3033e2c1454881d9106205bc0b4809b01020dec2f58a3e880f1b6c29b809b033a1c821c7c8550c7e1e1466f89dd13a217fc2f988db152208a4418882f03c2161c6e0419d876206721c4cd850662014c196831d00120c9c38c871b012a0ec40da809b0e4214dc0ec822f033b2a3c5178a71033908be0878388836b215408ec63f0e6e1afa04ac73707ee17142ea85d714fe18fc42a86db0f0a27445488c651035014e6c28331064e002438c871b1b65002625e8d8506620ec40298009063a117431f88550e6e1e0c4e88a91177e366202ccafb19a5014e0048d8507621754012816f0972076402985a3071e1e340da8661081e211419c8cc080a70ec42ea87d4804b17541d88bb30cf619e430e86150f1a1674012803d8f3e1f42004c3b1086a175c3ea80590762175c04d81d90faa168c1c781b500a600340048d85064e00f429f8193023a05c202cc4350e420ec42eb809b03b2101c2d1838f036a002402c8095033a15f42474095876210d42eb809b03b2168c1c781b5001a00242038343076a36141988857033e0c741968c270c7e0fdc117852b012910d625e84348e771bd415484aa8a47149429144359b0a0cb419886db086a215c3c389d11522101c18e83b10faa1cec31f8c268e771eb442b8c2707ee1cdc41844359b0a0ec42ea8435007a1f542d1859d03b205bc33c403d8baa36141d882650cf605bc01e44358baa101c6c283b10e7e10d43ea8025071e009439d819d001206d221ac3b1080e175439f8d85064e0f7c198832d0db60c742ad84350cc219ec31684b90a7604f439c8b6119e603d430689d1046e2c144ec473f8aae1f542d180248e77076c5b28a7302de155c6fb44078762101c20747218762175c04d81da880f0cf419f8d85063a0ec420383b286cf0d9c3eb47018bfa260a36fc96513d916363c18a8d078908be09e87370f0627744e888db10fe2c14548822f060212944e084f3106202e42f3825f0b1a350236ec7190e2e2ff2366c6db0f0917ae36d813d0bd61e9457446c9827a13ca35fc6db113d1ad612d825f0f691aa61d78d4c8897180c35f4087827a18f407a86030d520fc41f580870e361ce435a8b0509e6125c22586bf8d7e08244658a4d12da2694267855f0cd11afe2b0856b14cd1aa604f860301ea18f409e8c9903be078c0f0871b0e721afc12d8301121a244c5268a6310f60824267822d0ad61aa235fc7390e3604f407a86b511a22aa4582822d094a0c0434784f517b2097c2c78cf30db61b5c431444b827a18f407a860307e2021c38d87390d6a2c1427984f50d7e16142258669177a2e2a35fc555161608cc67986d70da22d8a35ac90113a22e2c3688b608d5303d4301890d122629345dc8a99041219a42c481bd0aaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b601188550b0602fc3cf855914de023632b8d3a80a3160c05f879f0ab229bc69d4019802e00a4040800d0022008c19186db10ae01442f686050bfa17c400c89dd13aa276c45c89591532002403f847d08f619bc2c58983042a242c4a7817b0852072c33e81a108a902062da800880a300644ed8a990052008c42b8670803300a40118857002e0c8c36d80190e321e1a00cc525064e13540ba400d828600a400686050046215c670801706461b6c0128525001216d403f8671135221e423d843f0a2e146c258862d001e00dc0288173009e0062028c857064e1c642e740198a4a009400b802300520c8c36d807f0b6a215c3028671135221e423d843f0a3618b428b849508fa26bc45c82f71a5e236c4d28a4d15320064243865b0e3e0c44186858107d20a944f8841d123208ac5cc888f015a04fa00cc62d004616d403f86db10ae181433889a910f211f44d788b91a5e275c4d28a4d0cae15642ad8bf70d7e13fc3928d030e6621a44a48b4108520f5c00c400d99c2005c011802906461494006845f0a461434004400d848a33840148525004621540b88081082a14946708029004a005c01180510c5a023400684b1147e145c2cd8a7e811b003c04685b516722c6c33740818a4a338400b802300520c8c01284e109ce12c453f800f08ca146c32b8171010214362868174890f215424345238cae374c2c1450f8b6a01fc6ae866e8287009429289950a4601442928ce102ea005c0118029064602340a1850d90aa16d436d84870639050e32b86210ab208542be84e680a3338401285250286003c028851a8a1316cc0c081d089ff1cb4382877e89ab338429283271a450c8e292832d09aa0c8c2038cfb19f11356292810f080d0e1e1c3838d1669121e39b82728647149408883231481117e01285250286146428d8bc1001d0dee52e86ad0d150a3e36a837a8287009429281431aa502fe3ce8582804b005c011828f004a1b6c22f8cf9021e020c05f445f8046149400b828f004a1b6c203c32d1481009600480250051006600c8c96804b008c39380170b6a00943b082738c7e227a0c2c30105fe097c6b340bf8a4a0cb40bc8cf919f60442012c525195a002414780250e4e005c01185b508be0cb424380d5021633e4088810f030a101c1d7863f113e02fc1508bfb04e6316222fc009002e16d4011828f004a1c9c29286db00fe1e1444f89d513b618fc4ac8a990eb611f43388245082a17b4302810f08be137a243c0250a4a05e222fc50902e10a3e22f802884ab09ac10bc8710d05006e149829504be0d5400d8216804b149465680170046009404186db010200dc006805f0e4e16d422f82550c7218fc31988430eb61b3434689dd13aa276c47a895915322ce442c86710ac6260c485894f0852115400f825f0521095601280810046005c393845f0b6a1afc0414099863a05d2012ccf90a4a28fc01480250962023401189ad0bda117c00b85b500461c9c57c878480531494656402580be14940148255013216fc00b80230a4a33e427185ed0e4e117c1478af30c5a0092147c02308be1c9c36d878513aa256421f8479082a138212ac0290a4a33e4271805f0e4e095422f80170b6a008c2f6852502ea0a3c36d832c88bf008c42b8855080f160c1c7c79b0eb50a3e3c289d513b6256454c847b0cce10fc3168af284ab00a42928cf909c6184c0ac8c4315e6165433c40298a4a33e4670802909c1012e025805115e509163cd8582830b1c641ef89b281371c6457d40178a4a0e3c26a801708b6143c2858cf909c60914270401789aa149404d8ce1002e15cc60b8571090d026e0488c76802f005c2ac402191b608a200bc4d50a4a2bcc621809b0c5a0e3c39380230b02195c2c9859d10aa1224248845f085a017c04e850119f21d7c05583f700421bf452180d303ba06142d88af1002e08a427f88d711aa21ec12d891b11e22a5450a84d70f5e0a4c14781c9105e04dc3a240179886026c2d885250cae0e3c2c98489085a1d7c0118491013a117c67c850100be1b0c42a85810c5a1c9c0de80170da2097c14988ef13aa1dfc12a86290e320c9c36e425583ba17b40118625145e07ac20382550bc513fe1fb80230452235c46a887b11e22a5450a81c903b21c820c2caf10bda008c42a866b135e23d445c8491013a017c0e8818503b31b44626418593462a44248809d0a020fdc4d785eb00be122420a81850e41008626a852515e6195c1c78593091210b43af83f708be33e42488501013a017c20a8023188616742c0809b0c5a1c9c3b586ad09fe0614286874b002e08a40ee80d3054a0e3c3af80230ed61ab46218855013618b4393802115e20722010c3f7116a22bc4888a9105f63664417825b0bd233c200bc5ed0cae0e3c2928593091210b43af83f7092214040558023013a117c67c86c3188621542ce8581013618b439381a30342005c4658a131b3220bc3d98cf113ca1f742f480070c4a28bc10182550faa03bc2f18ba6802f17b41c785250b261224216875f0922027402f80231886195c42a8581013618b439388f1002e19ac4d18a910e7d005e478809b0342195c1c785250b261224216875f0046124404e845f19f2140402f84150d86310c42a859d0b0218b439381c30e7e284450b8a4d1406005c010862503b21c641938c9a804306840d185ed0156) (ReplayFast.packedGroup 6 0x225444c88ef13b60bbc06a826705f2186c6148bf9063e0b546ff8294863f1e0439a8cbe84cf0bbc3e1807104cd0bbe5a1889913b61b6c12487c300e201f418f84410f020c94428829907621cd417744418e3632f218fc2490c3632fc36d87c300e21cd468e83b110a22074207879f17f109263e1807100fa01943e2891d197a0c7c0b386db1122225444c88d1160a23bc4ed8d830fa61f8430c8cbf090a03a43658441088a239c4b288ab049212ac00181df0d56152a124c071123a0c7c12486ab186d1f8636d806500fa059c44c89db1b0622544ac889111a2224c5318bb9149a01c438d8781064a2084411872f0e6a08ac0d581e103be23f452e82b702a51f4e3e180710f8a247465e831f0db6019403e81671132276c6c1889314c629340978127197e1c6c3c0872f076217543e985ed05de19823e9c71b099e13fc20b841b1c261a0a3e2c0650f8601f43e286db10a20c9468e87170e6a196a3e2c1b90f8510a617182df125a08d4214460b863e2472214c3df16fe09f436d89310f021cc44978987128a23e42148e0716620ada214c60d0c16236421484788f870d8c1fd83a3076504ae0958a548f7b162c4c145d78b4e17542eb807d190902d605a8af48c6318c42f2882e8f77180c38d8afc819f0ae406747b593ae0902323c5850c8e13d23d4c23305b11e9e15587ee8f4b18ec39a858c86eb0dd43d9444b822a137a1aac85707be1c6c301866d089626944d48a4d1772280c4eb820905c60d545a74771960a25a23b7c497093629523b5c0eb0e2e2e82391cb43173e1b32029c71700a513f624984fd091d1c662f68605103509f639187190045045e08b827c847f08fc15b44b79c0e081c10481e3096d1d862938672842308445ce8b448e971c3c24c84cc80d7111403588728a870cc42a147458f3620d41ad438d94262c5214dc29b05460e345c4473f903a205c2f68a390fb219b43e689a30f5a36f2390c2030302081c1a8892089d31dc4344876e86831a046e34019803219520d4c9710351014e42b805284e7215413940cf868213a2060c0c1019d1c7e1fc888a84170f6467b41558a4e082a03bc07702a900fe01f861c862f0cf43fe42bd862e0af237ec8531abd1bae58f86548dbb1fcc51446d98e721b3226ac60909a90e2631f8388831f0f7c0c746cb825e27020ccc557033116562ca8b68890b18fc24246bb90a21baa14cc855053119f630c8de8805f1484017466b80ca2eaa0a3c52b028d196e2908cac8c8b14ac64d4197813e065a314c4190db211f22f5c2a505cd17a63c387850e2e1ce4006447f8e6e11fa2f1c7e1123d16fe31686608b47078c11444e989d22f34187432b86562cfa2c7c6db0a7e30f22b9c80f0adf1f1c40b453d8f36205a292c7071989143e36887310f0914363d687d289ff1c4c5bb44d5882e16cc0c0856e88ff1c9c39a8c7f061911b625c85c916010df6006871b06fa11b4233c467103911b642a8ba707f20f2439b88190f0617b45468cd288cf2bbc590437d8f3a1e6c00b8cb9041f18fc42a800d0e361cdc13d85a7010214ac35d8c02814f215431f80258e6e36641078782802f005c1be8025014e1eec40b87f314721b2a21bc3f104b610dc05643ab970e2062012c017004a0df63cf879b14de010e3ad8b35109a0eaa012c08106fa009400b80430019119620c841708cd0dde6198a6d1c0d010e07a86030e361f5c5178393174e0ec41d783b50fe601fc36d85a30b3e324c39384170f02274c4ee89d5149a298c45c88f512b213340e7829308f6163c1bb804302150df60128017001a0df423287c9081e20e423f4465802e00941be846d09aa119440744d5801a20f423fcc09103111b62d2864486fb1e7c3cd87c50eb60df2012c017004a1e7c3cd875b052e0df65378b34804b005c012832306fa11963f9864488bf255c263437d901e1f3c1fd8ba686471ee42ac40258c46207200bc6570ab21e74316800d001200941be80170646107651c875b10820d6a1bec32d08d90c8e00686570ab21e7401280090c5a005c51c8029106e205a024c13700920974682431180ce04dc0d0825d10e5071e1ec817f041106ee07a8e071212236c47a811d038a2c2c500855503761fac0f184cf040625a4706892b026e042a0e2c3f1072a068c1be41bb929615540f1820302fa071c0e28c0b084d047611981ba82172c2c5a085550aa2127c29e40ad87e20e540d1825b110d014602f85010156323a014c5a5174e1f4200bc081002d00965c38819107e1be200bc07f0db61c6c30180f50b3e19a464989a5135e26a420c8a4d14c622e44eb88791c0e133417b878108f62c2c37686b90d050036011801706461b6c014800d19f20444087803701020094316800900a2173c42a88570a45014631680230e32148c42a866f135e26a443c807f11720bdc47a88cf00461c5438487190db6167c316847b08fa01442c0865708fe215413982910cde1ae416982350fce268a028c5590cb602fa012c01700520034191811102163384012852508be146c21f808100461b6c004807f08f625644ea805110aa215c122405180461b6c28787870c7e1c641224019804618b432b8559017e1c6455083c4801b005c0118029064600942928081003202b4006811d02920262006c525001a014432b8a7f139101460128050828729bc09fc79f0b05)) (q (ReplayFast.packedGroup 6 0x27c42b885518820c9c0648ba70fe60ed420483930e3600dc31e813d001217b45c386230b0217043dc880f0b361f343c98c0302de05b42478415087a0044019820d03ba03ec24c868f0ee2131a07dc71b0e7218f409e80fb0cd216c4083897512f6298c46d84c7044e06843b741078e3613d4279839b09361dbc4c18b75089e21a411386d7046e21ec4bf40fb8e361ce409e89a5135e26a453188db11ea25dc4eb84cf06d6089c27a8b6101c2068425486d70d66279a064c40f14de28e43cf87d1103a1ee45c3408f821e14dc0bc408390aa18f4489891112f221ec54c8a1309e608ac5e5882f0c620f0461c4037865a2f8a010c02106622cfa010c021010600dc193816f02ae008401b816f064e020c064873900be04f4004841f13ba274447a887f15220eb436886d7042228f43c4864d07ee21445ac8265030a36642c089eb0f6500de0418021001200dc280853f0122260407d80c70426083430b819b06be104a041c0210106023c5a6832d0591032606483c717c503261e380370a7e0ecc1e38021006e140407d853f1302032417680ab00be0f944e989dd177223d443f81e5188100de01080370a7605ac08386db00121c6c1b34037804200240528c4902ea043401b810e878f0084196832702de0f1c4ee8157083f00840b7832707660f9639c871b0f0608444288a3c878f00840b78327065a017c48488f510fe055c28080ab076608440f2c71b027a1ce41d8800907ee2d6425280b106020bfc5ec825f0d061b5c0f28b61122e36d41b789d3127203cc21183e514c61a8c40484ce8767186c3c44157806e186c33b40378db6002438d8b61006e0842010c13d00120084297853b0a7e1ce40ab832d064e01fc36d871b16c227744e889d511ea21fc5828959063e0e6c1d685550b6632321d6c3b107460eb41ca8b0a87630fac52d43ad852a0a4c11b823504b62edc1d2c3eb16150e8e1cb8ca48737125c32184f282af0084297853f0a7600240ab871b17c61b6c1b3cb61006e3102164c009082610441d083a519420f1c30b819b0419055e08681079882047c176402180420c9c0868178804300ec0104055846e31ca01dc10702ae05c2010c05500420cc401d85d10cf619e4132859b150100ee01d82118cee1414132403b8db6002401b86d916c22144513881b103a15fc108403787ee1b6c03f8739027a27744ea88db11ea21fc4ac8b5716b2129418082ff01620aa46ea839718e636d448f841f118211f40e1803a8043104c3c8817702f22d3402b8a81006e043c06a8c4107ee1d0c2088055027a00241c98ba707520f1c01085ed0c3a099430b84390b02163c13e807f16a2243c4b8825f04b6242447a887f17160a5416482fe80ab0cb40bb8179169a01545f040218bb20ce40154009804200221b1c63d0b190bbe17782b6868309f4405881507aa1fba18fc64916a90c1e37885e516590be605d82b485df23fc50042bd864e0fe415c82e905da0af401687750ed10b9631f8cdf05aa1cd400642d986821cec331845285ab180c38d8aa28533180c38d8a6083b718f444f407d862a1d32037c85700ca26944d789a914c6226c4eb816302ce1c94093812300de0b3c437816900fa1c5c26687870dda08f203ec8571352275c03289af1136058c091812702ce01bc43781690e4e01f402f81210cd626945dc851f1446145c28c845b033a07d413e83df00320a2c171419d8a3e26ec4c8419982d20c0412d8b0a82ab215c1e283cb09b61c9438b87830c72340c4c2855f099d02c6155872d05fd024e22c84908043024c1d882990126066465e83b102aa027c0108065016221540fa89dd13b6226c54c866b02ce334c594805f00fa180c2d381db0a3e06720fac63f10aa01946ee8dad04ce261c4978a5d10d223e44a282d502460b3c037823502ce2e044498891156a2ee446889a919a6180c2f985ff130616a42c4842510c207d40ff822905b20fbc15b42d590aa099c6ee8dad130e23e4434863f00ca058c4498891156a2ee446889a919a62ca42f985ff13061624116822707de0fd40ef81fb056e1ea45a042cf824e048c52b41998126055404f802100ca02c442b8605033226944d789a9149a226c4eb816302ce1c94093812300be01bc52b886f02d20ec42eb81db02f608241ef85b904ce0c1a0ccc155013e008426d85a70c0a334c1d8839a81270d8c25e807114de0fec1d183ff012506565178a6e812701c43ea87b906ce29ca010c3b1004201c41d940218762055404f802110aa0a62010c19901aa12f41d8815506c60fa42008bf90c7e06540498b65041a26bc0cf81dd0041018e13e82cf0bfa35842f8898510de260c1208063173e330a167c63f19a62c244d48a570f6906661d8819905331004207419982aa027c1d8885503322ad44d48093059d099e368855c833312f41d8816700be0b920c9c63d0e722ab2049c195075a055404f8cd3165217b42d38c29173a024a0aac0b10f86066403881830ba60a640c9844102aa01c439a82670cd5064e0cc81928533066414c85330c36369214cc19900e2060c6548735025e32f42e9844101da058c133c89913b61e0c42883b1049328bc16741998f8601c430582490f8601c403e86db04ce04bc16a8441197a03b4192829907621754621840f03322fe216ac267025e32fa133c6db04921f0c038807d1686) (ReplayFast.packedGroup 6 0x1edc123829a805b10ec2d3819306320b1c2da8035012e02ac2d3816d032600b404f805f1336215c13e85b10b5636043c98d4d0256052c2418457090209e44498ab51132280c4d489db0f06040c3008b95104a202a081c10304a109e60b38c2301aa0946258862109bd04ae42b827d055a27744ed889b1532059c0b281ef01ca04aa0a5c7d504e20c642068d4d17f2362c18b868b0d0e1d7c0a584b30a3900d62d385b502da064c18c82a3054209c4459826f0fae2fec1b286a7006a0d0c5fc87ab0d16123c2ab82c308d61d7c27e830e805b0c6404e802d05460a84138826f0fae2fec1b286a7006a1eac6a8848e83df18bc2f8866c83cb1eac345857b04f1064e04f85a703de064c1fd8276832716d40b68193005a04b404f81ef0b4e1f543db87d710ae079457f8aef0af609dc34587f70eb62d7c316825104f203b463e42798a3e264c257845b0895083e42b85b10b5627744ed889b1532066c1e589828327027c42b827d0b6216ac39c81930f0600dc2f889dd1306226c0cd41ef801600da0f2c09f04fa1eb405383228337303c661828701b20b120b6c09f0b4e13240f7832d001611720aac63b1729051e4a2842680ab0e8c14a8055052503164a488fc818703140a4831d021200b40cd8081001a03d429580c306aa18b431f88430a362fdc22c845b070e09e2061c31d005a00342e380c30ca90316084802d010200340cd80f50a56051c4838bb912de2a644e980c50c1a05520a3c109005a066c040800d0012051c0b6885701ea07941aa87bb0c6608420b6c19b001a14ac062c18f018a171a0a3c19b010200b4084800d0012051c0b6419b8a560cc43c8416d87be03d413e82e3046e1c3452e860d06ee2d6c48f89ff1a0605b4428818f8caa171a0b6c6d101ea09f4306837707be1dfc4e989dd149a280c0e28b7f031e1ebc3f74147801203d413e860d06ee2d6c48f83f107be0b8c11b870d14ba34d428a809f10ae340c368829905aa02542d885ab0c662952040c02d021200340048147063a0cc438d8ca902da18040cd808103cb066c300885703ca241c4828a99140e0f2c3388211041d0796399872d0c02215c16c81e5140e28244eb8a991bba19c4179c21114b90b66399872d0336215c38d8553079626bc4d489a313ae37744348a5d13d625443d88451038a0c441648b5b18090b2607980e114ad0796399872d0336180442b871b041e2594108867114c2269436b8a6310d227f44f0834103ca1e642b484cf098e038425641e5866e0792108c5b10b562612107c72d0c02215c38d89ff1a060d046ee87950d3a274c4ed8a631532133c263866d01c22a22040c85700121e0c4e989dd13b62ee45018a99079619c42d385b10b56260c4c289ff01021f543eb87ad184e1e4c0e283451016178c1a0408193da27fc43f88f500120e4c5d383b503ca247c12d83f1038a0c040408137026601cc56041e584660f6c40887a705b5066e39b863f00a505b6654814706620034084871b063a005c39b88550c7e029c3c1827b0f5a276c2d3835b1532334c2f6881d0f3a083a016c09d065a14ac0b6852b033600b4203419b813a0cb45fa4109864e04220bbc09d04960a8a0b7ccd502de1fcc40b879d0c4d05be66a8ba715de189a0b5c1a504510316316873700a6310c32887890ba215dc2ba84890f9a0de457740c38c8a14ac0a481770a02024404280c50186066c0b5872702de11fa0cdc3fd06120e04206416b8c8a14ac0a481770a02030c062808502d60c340b7c78f0a2d05ae322852b029205dc28080c3010a18b4084850b0ebe2f34184816b188617442188488821319142958c69021214040b6cce102ed05ae029837c82771b4436b8682821f0c041dd82fc81f71ce42f784970c5e19b466f89a90da21b5c4bb89d709e613b4292813b10c503263c187850a4a1c4c3688868810308bc3b287b0806714dc048842f02e2122c09085cc8043002409e8021013e18f439c803700660204087816b0a6e020c620832701f603242d8816d135219b42f6816f0f0627744e8887f160a13d427985dd124a260c4a6896305b105be62083270a6e043c004827d113a04fc30f819b042905b64bb89d709e61e0c24a8a2709c50326337827b1352289c06440fb8b0216ac310866f135203264bb8bd6810718f409e83f7010616ac5258ca2810704f431e873907ee020c17f8157094a0c040b580c90dae121c66f87850b62277446d80fb045505ae2da86be82af1ba437a8783020f13cc4bc89da8193097c1fb8739027a24d443189e5138208bc4bb838c81030024010809f0c7a1ce401b8033027a02041fb808306020bfc12f82a501921b5c083827b0e360c9c2a341078c7a16c42d58b6309e625ec58288db134608ac66980fb8bbe225a064c3f7090e337c3c285b10b5617bc4ee889711b608aa040c0330042027c39c863d18820c9c38d827b032602042f68601070500ce010809f006e1ce431e813d001221546208327006616d436d807f12aa110c064871b16c227744e889d511ea21fc5828959075a1a3c31486828193008404f885710aa189401dc14319ca103a019c021013e215c42a80090066043c29b8625027e02fc10a819b012200ea019c021013e21546208857019210245d387f300661a1c342879b05e61c741d540338042027c42b885501922e9c3f9881b0042))) (q (q (ReplayFast.packedGroup 6 0x26c33689a5135e26a452688db10fe25dc4eb8ddd008a1e0c12287090eba04f427a84f31c1a05440bb409b974e1fcc6ba4093805a027c031863d00562e9c2da85a710aa1cd4022853701261c5438480dd01de17b404d881b19f203fc3fa808508c103be04f8855005a0ebc031863d00562e9c1da85b10b56334c17289a5135e1b4452688db14ba21a44c281e3086a080c1ec81bd16820fd411440dd813e024c384871500562154031863d005a0ebc39a80450b6216ac06a80dd01de026c66982e5135e1b4409d88db14ba21bc4c281a10272078c113409b805a00ac5d385b50bda17cc40d87fb04221fd41bd409380c6027c39a8855005a0ebc31e802b174e0ed42d885ab0f06274c4ee89d113b62ee446d8a911532334c67f85f30422260c04980dd01de07e45ba8ac10272089a049c9ff023a2c2c3b981a3105e08a43f681fb0de60b7a031c02b005a2e9c1da83af013e16d42d885ab02120034061860301ea1c6c00b8cd310aa18fc4d289af13520b940228bb911b6275c36886d70e5204741208869168226140d183f50b45013e04d83c4808b180c557402b8b6a00ac0408021197100ae022863f013e215401683af00f2013c031802b0bda2c3c312402b87522e9c40e881b0f3a0f3c0154063808a013c01683a9013e002c5fc83af00f221545d383930b6a0ae418a81e500c606742f682ed05d229ec0898a3680c71c9c31f875f0f361cfa027c02d013e002c1d78079174e014c02782b9062a2ff2027c02d075e01e404f88550b5609f40278167156a22644d489db07960844120404f90aa03640728062808b00b41d483af013e16d45378c41008a04ac18a831d009e052c3b3808d012507be3108462825700b41d7809f025601bc1934045988200b41d48a6f174e0ed41d78393013e16d42d885ab0b4e1fcc0f3820f03de1c9c3e6875d0eb60e243c98021027a01e419982191122225455a88d115522c1447784f309ea06dc1e881dd044e0dac0de804503b2114c4a6893b124a24641f3849710fa046429c41b7876a0a940db82fd07e2097c12e8453129a249448c84a30a0624d20f7c7c703dd083e3cd835b03df1ee41d541e7974e1fcc1d48a6f0326170c3e383aa83cb0ae4424830f061609640908bed02ca0b9c645889480df086455a88991352276c03741c181da1c6c192419d90aa18ec2748cb900f219620c9cbe7005105b609e89dd13a2236c47a8b0502da13ca0bbc2d70aa205da0b6cdb102da0612053c13d0e7216c42d588d115522c146d88e0d09ea13cc0538185034605b40aa88cd11e506161138c3702ef077c567416d8386070402a41558b56154425b82110dc9029e09e873901ba03bc0538b6113a629346df815181de037409e86e3122a078c17e82cd0409029e38a82d1122a0bf2041c51f08ae120431084e6809f180442b827d00f203b46118b0f064a224c44c86d10dae298c4ed84cd0f0600ce37685e105e500b6016809f006616d42d885ab0b4e029c13e8857009e1f543eb87b90f26020c06180791336024c0768c230c020c9444986d10dae298c50184cd060e202a041c083014e00b404f80331972052e31e885704fa01e40978165162222642f889db042237743c181038e621cac52e40938c42024c22d811508c5024e28f89930ab1013e04f80a710ae00cc13e8083005a16d42d387d50fae32e403c899b02a2014c28f8103067a1e8c3af804f0eda1a2c2ce85a11749013e2da807900a6147c2d3804f0125040e28f814b02061eac2ab899308b21db2081c6850d4a040c3b6414b8f7e1f0431081e50f421562053c0830b4e0922041c033005a027c2d3812b145e020c005833318cd020e2d3802d006604ac3ea87ad013e16c42d5845d10aa1cdc31f83f7014e366438d8715142e003446d887f027a020c0578185130504ae04f85b504fa215c09580c300421ce41b1412b841e086455b806e818f1b441c2406f90ae1c941e582111a061e0c3c28705047900ce04f803300de002c6fc406f805a027c01985a708ba1f543eb841310ae1edc1938219025a103c4488ab511320fa45378aa91352276c3d183cb0e4a1a2c10886e11a06144452e40338b4e16e404f85b500de042439a863b00fa0c5401685b10b5604ac08880c719a626a44bb853702ea00cc3ba40c7822214dc2f6860502f2084c0ba80c70a0104ae39a863b10ae180438b8155134a26a44d18a0313ae2a443be86d10dae2dec40588290f261432037c5a70b7201f4016809f0b6a16c42d58079029601bc029851f14461244249845b085a1d7c0ce40538c7e215c300805280df00b403c809f0b4e01f42d885ab10aa052c03786010c7e014e6698b0900a62c444d789a90e5e1ca4095414b90aa04bc0a88165029622644ed826680df05b42d3807d062a00b404f85b50a3e18fc037811908c62fbc31082af1a8e1a2a037c60500de0f120b6c02d013e169c027807c82971cd431d88550e221c144348b7b13d6260c0f789a3152220a41ba882e809f1ab442a80790b6a169c31f804f025e054458887110e0a17c4179404f8d0a1a246d0875f0a3e116436184890296028428d804f1555054639a812f141e1e0a0a5c1511956147c244412b8246226c4eb81e70e4a23a2081c5a1091103f61908177013a0a84138826f0d1603f45f740ab854209342474035864210343ea840114de) (ReplayFast.packedGroup 6 0x1641f480170e7203740068603001200b4399872d02121b6c03f80eb0ce219a46f887770c661194649845f08fa03c406f895d10f22a2425688f509aa15b44b081d30d3e183c43240eb80fe1b6c399872d0e7226bc4d488db11ea21e40bb862908f6074c681800502662544651845480b31ce406e87370e4e005c07583270b4a10343e4805881d7005c5d3832708190376004802d0e661cb439b87390e4e01e403282191126225455a8a4d14c62a544d484db02261ddc06e808d0ab2156c05f8603099e19a43168ced0c6618e4021817d08ca1a3407540dd82261ddc004802d04322ad44d484db112223444498a63025a019439b83e90286328c30184cf0cd218cc23280dc822700240168219156a26a426d8079112a2564477812d00ca1cb439b8ab91b3e18cc31c89851a06031c192869b0d320a5423e8dff01bb28e40ca40a38e4a028c68180dd0409038e68180dd801201e40968d87156e00ae004802b07962ae46aa8aba8147002403c872501ba1b343c1827d0e2e1c1452e80a30422044c4d740a381ba1c943c1870514ba259438b86cd001201e407185d10a66002c032812d1b0e224c4488a4d1406234455481290bda17e40518673034a18b432a8b67044e02e425541298e4a03743c1870510d205a4092812907ba2c2c1f88198825304944f089fd03162dfc104854f0fde0542092c3d703c2081a071c00900f200b430284db157626bc09281291136295c07182028423002408c820f005619c433785ed0bb617f423186351309083e2e8861b0a6619ea102c7390e6e195465486db0f0e1c5c30d82b082d31c9406e86830e5a05a2101c16302ce0494094856480831e343b0403984fa0c943c38a610b9e03644ee89d50bfa226c4ac804108f600e43de41fd865a10320fcc7cf071e29420f7c64909e5079664482a2838b35cc00741bb8c9a1b220dbc009072e0d141c981b717f2344a0dbc009072e00dc1a3834900120e5c038812d196e09f407681b185c631440b1419d8b66159a03bc0f300ed05de03a81b082df1cd46f1408b84de022c150416d8e5609820aac73905fd05460bf869682971a0c398816881ef223407b886f00c22c5a0a3c7310e5621a209cc8931132280c4ed880b10221e1c1a98ada8257100c02141178eb6332a089c89b1b0d03fe29287870f061ccc15940fb8626053413782a1053a0e8412582b90ebe0c32077c3a1166503ae434892f130625142f081fc81bb1b443998784819b1c4c6e4409381e6349a037c45703dd00ce2698462805b027c01683af008a00cc03780931975029e176811705d100ce04980450066026e0668cba806700b401983af008a01e404f802b174e0ea42da85b10b5629bc3f98245172e1c642b987b90b8618b4291806516921c9c3ae866b16ce2b7c4498891112a29344688aa911de38340db820303ba0f42049c033005a0ebc022807900562e9c1d4809f0c6e266c53782450b061f1c2d2875d00c70ccc2084033805a0ebc0228079013e00ac2da85b10b56169c0198062810f1bd424e82dd10be08d40a34063875e03ac0b3889913b62ad44d4889511de180c5d383a90726018c0438a6f0fe601642b988410c5a10741ad875d03b204c45b38b630dae1c4c3c0408781d6059c55a89a90c06334a031c72719a601665d387f30ade064a019c02d075e027c0228079005603ac0b3889913b62ad44d4889314c6180c42b83c50e2e1c943c384cd0f061b440194045805600b41d7809f0b6a16c42d585a700c618f402288570c0a0f144d289a914c6275c02c80470e2e1e0c39287310e562d8c49784cd098e2514078842680b300ac031863d013e01141e289a913ae26945018a4d0c0a215c2d885ab07be09f402787a5050620445a783a702fe0812023cba7064e0162022c02d174e16d42d38045064e011c02cc53702220bb416082bf0a021182023c02b0c0601141938063013e011c0b7805590aa1cd402c40478056180c0228327005a018c31e8ba707520ebc04f85b50b561c1c389816f10aa1cd415e80fb19be084411e4045805a0ea40498a6f008a0c742084045808e00b41d48063012629bc5d387f308d21c9c1d7863d00560ed409e808707b201141cd8211123e068c12d83f109ad0116031863d008a1994023802b01ea04f404d802d075e021c1ec80550752024c5378ba70fe611a439383b50b6a16c42d5897512f6293453188db10fe06ec2668e0d0d6a27340aa409b8e961dc4347404780aa0114332802d0752018c0498a6f174e1fcc2348727075e027c31e802b076a0e4c2da85b10b5609142c1875d0f2604f402382ab013625d44bd8b05177221fc4e882fd04ba096c05382810f01029e16d85c505b9026e155868100c604f401683af0c7a00ac5d383b5072616d42d885ab09ea13cc2518211124a27b44a687b108a610dc12e891f05fa05fc11983d9110a2432023c13d01361b4436b813b126a29744f289850f62078c053897b09ea218c02381a1044e135c46b83f111e2019c45640a7919e236c0e28e0d16160f64102409b82da1e0202ac0450cca00b41d48063012629bc5d387f308d20ebc04f863d00560ed41c985b50b4e1dec38d87091036205c122853714fe1e4c3e3875d101e166c248848900be105402a80a711d5011601683a900c6024c5378ba70fe611a439383af013e18f401585b10b56)) (q (ReplayFast.packedGroup 6 0xac44a8a95160a186c10b824b881e09261d8800907d229bc0588301068a33245a081a306da073a10bc5a708e216fc27a42158cb600ae1098023001201ec0168857185a00aa109c20b0802000418c8d94841700040fac0711459035e06b8001006d035e01181db0016000465b402b8046002403d8d871132276c55a89a9025a00b410283cb0cde19c426d86390bfa00ac4c180d70daa3324681826083b7000451641bd8c7a00b4337413f800210ca095c245027e04aa0ddc02d1ad504ae291812a836b1edc3638b3483331e0423d89310e2a2362060c0c10d050616380867081a31cb4399868281831c1437e872915f5029e6da82fc803302cc05d82de80030004004807f00461b6c00c80a7001a030401080d10b061e4c105867d001204f439c807f0db600b431e85b701122554221818512621e0438a8869168206366d8839f076106164ee89db11ea21fc54c83ad19fe19a2068c00d00461ce433e8009005a09ca060c0a7001a008c00c8001001201fc36d8111064e0344178802d046206d431e814319aa10342f683931b3619a2053c0190002008c053861915aa206c0058b970fe616f45d38360814f008c00c8001001201fc36d802d001608640a18891112a2ad444c8b0512b226a44ed847d08f6066439c863d16c22f4c33486990dce158c2ee88d88033006465c405d8e6a09ca01cc31d022200e200cc0010046002403f86db018201940b38891112a22644688a9511de25644ed80190c3201741d1865b025e24c405387350c9a06143c0818d15a211f434c8869168207841f7822a830b16cc01186db00fe01940b3889913b624c444a89591ba204bc4778891160a23444498a4d01d227040c2898f037a1542053c4010b0629143f9840480bb207418a8ad5014e2fe468d401980460004004807f018201940b3889913b62ad44d4889512b223bc36d802d08f632ec0fa84010032081431e8dd100ba24c447386690bfe261200cc245185a006402140c18002030400441578c4a008c1028855080202fc122813f0eba11a43f887f30ab20a5c6fa868b174e211c13a83028183189440e881b17fe03045a240dd862a046401cc2f11b222fbc38f8d0e800b22644ed80a28003008c00080390db6001429d800d00421ce409e8cef0c9a21441fb86d915d227744e888db10fe2c1454880af04560bfc18f81bb1b32077c0ab84ab0dbe08ba002c0390046000400486db000a09f410c889913b603743c040058046000401c8009043222544ac80dd1132276c36686db0f02200c4028891160a224c526800b00fe196c6e8800500ca086c2228310800b186c08c82150b92196c33085bf0ca62f4c2ac84950afa1392000ccb9197609f40118039001201fc32d812f02ca224c44a8899149a2ee44ac89db000201941ef84288003008c65d827d0db6002403f80390cb604bc0b2889913b624c444a88ef0746256454a81db10a21004000847d08f6239c4508c3b1bfe0742000c61b0046196c36d800900fe04bc0b2889913b61e043988931112a23bc54a889111a210042d386610b7e194c1098001088a37fc149829504d608dc10b40018012008c36d807f025e059444c89db0f021cc4498889512b223bc23c824b00020014124424b880237fc1498c0b04a909262d9802300fe1b6c0978165112a25646e888ef11222c14468847909de2b3c61b81a1038621bc6058682842700240d1839502f70dac0e481dd02f615e20edc0230db61e1c4ee889b0cb604bc5a140398012008c36d802d10ae00e4109800d0e72076a109c85700120864109889913b61c9201cccb90012008c016807f0db600e465d423d84b6306a01cc85704fa00e42f88a608427215c09687230052038a0a2c31d02ea05e40138774820f0d9435387aa81971cd4127866a805f18640ac802f001a14ec011831d02ea05e40908145028232ac4d684e1092a032c37d86ff0e060b9c13e821310a2193439a81070f0d084e20085c282bb1404217877502e500be30d815d11962ad4004806502b22ed42e8806502ce19ac02f802e82bb186c30c81590b0217b40ae402f8a42115c017848b085a1d7a0aec21300ca081c0ef8b7f04120494004821b0302049c0308983130a23ec4f1823d04fa05744498bb914060b7c15b86f30cfe2dcc409423d862a0bc210dc20704122dfc698421387be0c54444414d8e521cbc43440338a3e0534157803313ed053628f8a39001a008c28b85130cae002c0a68cb10d86003a108c17f06920742102c85510ae080e0a181998a4609140214195987615ac3a9418b84ba019c149415180f201940ae414f845608940d2864e80531cdc39c87270012005c32a805900f20194096815d1126298c01480dd0e2e183426684cf092a10540a885270ba21464289845b029e368424941518e4e1ce439b801700b20194014800900f204b40ae8893149a225454a895901ba18340928a630e2e133c26688910e661cb436d8b7908361a0c68180eb08de044e69782f7161503ae188847b10de16b424f821a80af1464289843f00ae0c446d1814e81bb1ce432d40298e6e005c01487b90f1a335a014c7370e7219543938b3514de17243cf802880b3195400684b90cf2176402c878d0b2a165c3f88a5080b315c4315800c802f002439c802d01ba0034301801710ae030c38b86db14c1005e06e87370e72) (ReplayFast.packedGroup 6 0x4c14281d080b7005401d8021001900ee0118035002a016c0a1803b00c600d40a183af081d00ee01d8015006a016c1018131001200b40008b970b021704019807902ca224444a8ab511a22a544d48d2f0c7a2b446d88d6d0cd100ee02d8625006a00ea02dc023002a0024016885700ba09f4041812d00de1c9c39c805b01c601e436b840a80df09f442b878304f627744ed86330c72226c54c819b0309016e0008a390002147c1d7801500ba008c004802d010604b442b803500b6219c02f8097022a2ae4258862d00de144a041c27d10ae136c02383df134a1ccc5268bb914062c9a02ec02310ae0054004802d006a04b402e8605196e01e455d405d8046215c004801500ba0016002821880bb00d40008a390065011e13e8afb09b500d602e804702b200d400085370a0e16742cd86130c32174460e848880bb011c01a8de8808f00d4006801500461cdc00088550c7600241fb813d037a26bc4d489a311b625dc548822d194627046cc81a303421af408d403580e20052017ca57018d00560008015005e07da019c3af006900be0178033000200541e6402f800200542e885330f12056426c8145005d00ce0118851002a00041078533197609f4065805d02b2115c023803280bb0054000838a809f2a4446889eb168207843ef8229034a1ada023cdcf0ebd00e647c82b6802b008c00a831d0072215c42a804e8073005418e80470072013e20082450b061034687875d0f8e169201cc015008e00e40118009001a06f44d18a911352275c4bb89af11b622e402e863d005a000439a804f1bba143c6d6868314ba24d44a889e500c2019c039886f026a077c4e08227034a114a030c63d1a5e0bdc58583ef03c22c5411485910f65013e00a831d00020182023c0230012005400681bd1352275c4d788b9134a280c526805d0c7a00b4302804704fa0f7c5988d4b102a1e4c0418ddd014e013c0a3886f13c206840338b730395020e00a831d000214dc00683af013a022c1508abd19f209c42358171091a10bc3ba4061875e02740458cf90105011e0308401002a0c7420680011472011a030c015001200340de80610242000408885370131018600a800d00461cd40008061022226a44bb89af11b6017431e831d09e6125404780910a0202143ba82bb01a6077411583e9019e07aa047c01502220c74041c0010a6e00340118173024205044e0815d128d01861d780fc80bb0c7400085371302350c04740158046005442b8855017e0914200875d0e3a156200ac0231976002400a8065005a35ac02e812b0c6e28b202ec023197600540328009005a181413e899b09b60f7c3ac805f134a0c643aa8bf4802b0024016800100c2017403c8c2d002a04ac312863f170203542314015801200b4011801500c2017403c8c2d04fa020c59483cb0cde19c420087670c5a18e42fe8b5f130a260c3ec89e31986224c44a88991772280c54a89db05ee37743c18787018e1bbc06082db101a08cc3cc40c187b60f5448f4083800200240168023002a018402e8079185a147c4d789a91136275c09f816518da1e0c09082cf01aa1c9c1208401109e172c21589930106124a030c02310ae055a02ec061075e008c00a8009005a06f46b58c2d1352039406c897713ae353402e814b0d9636b438a86b280c300041d78023040a03040308a39099103061d78009005a2ca46a64061804608141d78d4d002a09f401189a913ae1e0c3c386af001226bc44d813f134a280c5dc802d1b5a030408080f90c7e00244d7889b027e26945dc827d063200b455c816301ba017c03080d9066e2fd4432823111f20adc16d41018c7e26bc44d813f11b622e44d28bb904fa0f6c1ea80dd02460b841678b4111fa29743b981a3056e1a540e6822903e20b7206ec63f135e226c09f89a31522236c55c816300c2036452b87730209030635789af113604fc4d28a03177209f406e80c101f3048c16788fd14ba1a4434a880d05b61f7c15b40c18c7e236c13e8ab9018206fc1a6822d104e203206ec63f135e226c09f89a31522236c1ed83d50182048c17082cf117e2d043b981a306e208a454b882c818318fc44d813f11b62ae40b18061037e036452b8100802b002401680230002046406e8857033201e46168015165219bc3b38252802b00240cc80790046037418a802d135e26a44d1889b1172275c548816702ca0bdc091812701f200540e881cb07260e5c0d282230442333c42b872504ce030458587df105e1adc0a689ea83330ebc189800101162a7a0a5c7350c7609ea09fc06d01ca059a06bc9ab0ce1029e6ee816d029500ae585868308921b04053400183b60004105802b027e00ac1098001075e080c0a181fd0c7a076c0118739027a002401680d7000201ec6168d871126224444a8ab511322ee44688aa9160a2a544ac89a913b62b441d88bd309ea19a422184450bba06643bd819d0556129c17e89f504d2039447182dd05be0d3c48c419d80461b542ee80d703b600241478cc911b225945a0819d0e760d1c6be419988fa158c0cc421383b60004105c071006d00ae000803701ae09f4004802300f6084c0968d871126224444c8a4d17722c144ed821516c21ce436a86cf063e00ac03283df1a7234aa015c0d70046002403d82131b0e2244554812d04fa085439c889913b62d8400083af0416)))) (q (q (q (ReplayFast.packedGroup 6 0x31b451640cb8f3e119a03ec5d10016014c00480a700f2059c44c89db00fa32a40b78cba80fb014c00585d1014e002403c81671132276c13380cd112a2a544488a91160a051c065812f0c9a1cd4074816f01b2094408a886913fa27ac03e8393174e0ed43f68c8f105220bc3238374828f014c083c5d10a4e2c02053c3af0991014e029809f00a6029c055c5310f16141c515874f192210c437540a780a600e2051c763020e02aa036c02d0eb1014e029800900da01e407f8ca9014e028c0988200814f060c029806d001201e407f8cbb1952024419281671132276c109816d014e1b5c0818949114623fc0a3800900f2059c44a8a951126298c5dc8891012204bc001809305be0b8c0eb80bb050213ac43781a110e5000e0ce840100120f546ff8b4103460bdc0e485610322000c11a82b705b9060e029806d001201e407f8cbb195205bc6c789dc81ff002407b802d190901b6048806d03aa28b2036c1f5001202440298ca901ee00b433889a51352298c4eb80b30d5203fc3498a6080a701b4029809d001201e40b388931772298c5018183013e14c43c58cb5145609f41ef82e30166205411884150ea1060e029803880db065c029c00900a6024404e806d00f20c940b386d10dae224c44c889b149a298c4ed8125012e02cc3c186ed125e21a44ef89fd00521d1c09581830fde15a409c406d812202740f7806d025e001c335873104220a14127889280db014c0368211025a1aa2036c1ef00a6024404e86af04ea00b41348cb70dda0f7c0364275875e174429386550ce62bbc0b141ef80a602443c189dd1136028660786a880db0a1415980b30d2209d2029c0090122032c048809d03de298c0598415149a0a0c397872904f601e4192816700a61a4c06388910ba2149c4a488d10912124c0af845b01420044167806c84f710541428787064a276c02f8a9919a609ea142c69305650a0e048809d03de298c05984150f0627744ed889b1532059c669805f04f7149c61e4279840e09cc10441ef83de224c33541ef813a269466985d11126002c293816700be01e41d7831917ea124c3eb81078af6041a0afc00304f6109a036c94912ca295c0eb81a1186e12b2003c6810e5604bc080809712e225a444d88cf160a15040af825104f207bc0368453129a001c492827b83be06b200fc01f05b909e6395810109e109d65be8814830702444ee8a0b0f06202c39a87ee807301c40c1401984fa2ee400c82e3033a024c3508c30803309f45dc8a63033a0b7c05f833b0032040401c427382fe2e12138c5310c3a206c2e8867310761e2a137c02d039d09ae33786710c6604fc4c242698ce2299404b426181c6036452e4255855214d2127ca630165075639c824f173500060ea8000836f06dc00040cd819a0002129c2c9000101de03b8000810f021c00040ff81fe0002075c0eb00010326064800082df05bc000425187360002126cc4b000105de0bb800083830704000409381260002029c0530001091622f800084831eec000423f8532000211dc629000108e627f800084671494000422188ca000210bc4d50001042e0858000842b1d2c0004213918e0002108c76b0001054e0a98000835b06b4000420f89f20002105c239000108163478000835706ac00041d783ae00020d4c1a90001080e32f800083fb0dfc00041f786de00020f8cb79000107ae385800083bb294c00041db985e00020dfc95b000106f64b58000833b2d6c000419b984600020cccc0d000106165a8800082e7300c0004171992600020b4c54d000105962a4800082c718ac0004161947600020aecb630001056e5b5800082b3131400040ed81da00020abc4c10001054625f80008297130c00041458c1200020a1c6070001050620b8000827f17ec000412b892e0002094c5f70001049e2fa8000823717bc00040e181c2000206fc0df0001046624f8000822b126c00040db81b60002088c4190001041625080008203126400040f381e60002078c0f10001039e073800081fb106c00040f98842000207ac0f5000103de300800081cb180c00040e38e26000206ec70f00010366383800081a71c6c00040cf898e000205fc4cb000102ce2678000813b18340004099896a000204bc4cd0001024638b8000811f000424b864116cd022e0008161112a25644488b0515be13c431684bb04761982042c2e305be084412182ab02b5020e000877908ca162c32f406f86423652031c07b005a074202ec00100f604c46e884430aaa125c278405b826200044488b051126298c34184990d1e132c26684f10b1637aa028c0010832105c596404780ce01cc52b403b83be00d45ba8874806b07840ef823e80472c74279401597362e7c592400d8e7204c427a4001800200d400681f6802704b40a88895152a224455488d100f2019456f8b671b620be417e825d18e6218c2c28d2e801b00ec0068015000200d40098583027a18f4004805b00461ce429b802d008e0e4c5d387cb076a1fcc0288d750cd101464d789a9117225dc27a843f00a21242023c001006a004c51c845c80270054011803b001a1ce4004802d10ae016c023803b001a0054011873900b604f4004802d09b626a44bb863d09e626bc46d8db113ae21fc45c889b134a280c526860510ae00d401b8169025217a40b688ff01660ad407b82fd02fa) (ReplayFast.packedGroup 6 0x59c44a8899152a23bc4ac89db03a208ec3c0872d003500560e581a1034a1152002c79f0f99000e0028003013e02aa007c35b1a3e29a40b940058072000e0028003002a01bc004802d003203b451c800f103617b45c387b906b6064c08b875d0d8a2e6a00cc015000600140378009005a010403c8a39001e14f400c85ed170e045c0978748803328e4001801502a9004e30e881a800b00540018005002228e4004802d01ca01946078ab5135219a4008863d0c5a003c29e84f7008500462e8800f10361e343dc8a8507f629bc5d3803c801f1fcc5d38b32800b00140328003002a002403c81671126225455a8a4d152a26a400680e5005a19a46768cbb0c6618e40c08e0702261552006c401081e00345d386150fe60c12006c4010df229f2002c0150d51000e00a8005001e215c62080030ba200441998ca90e7204c400480910432224c448889914c62aa458289db0f02003406d80e700262f4c278862d0b7e10fc1328675152606cc02685ed091e105406740138dae1ce4080813b122a23fc17e810f05f10036002801510ae17440078011000632a439c80910012086444c89db0f021b5c368813111222c1412888d100b6230c00685ed028616fc5e9811502ba06941138acb04590036002801510ae17440078011000632a439c80910012086444c89db0f021b5c368813111222c141288895152a224c5318079012e02cc08080c71292004c13285590b7e156c0068427130a161400e8186802716043dc815d0faa15ac2af839303a100461d78c27067e09da007c00300120244032809d001e0f7c008802918da14544498899149a2ee453189db04121c3449680b30f02060461080c68023001442b85d1053e1e4c00783df001202740328003012200540968c0f06ee06c44498a4d1772298c501820916de2dfc38680b31026060435089f2801f001442b85d1002a00cc001800900520244032807902ce22644ed87810dae1b4404e889314c6025c007810100b6031c47f8012801f0014001800900520244032807902ce22644ed87810dae02744498a630166105404b84951122215c2e880150caa149c61e84891b42012c21f800f0622004400c86f5017600ba00cc09d00ca01e40b38893149a0494096889115522b9c17e83f104f2001e1ee837318e6041452b40039976001442b8015000e32a40048a2d00f22b8444a8a951126298c0768401012237fc00c85ed0166000c2b5855f03a1006600280150802215c003840f174e0ed45168dff197632a4004807915c2225454a889111a2224c09780ed0ba219842df86531922156c00188070032068c0bd4003800a00542008857000e103c5d383b5145a37fc65d8ca9001201e4570889913b622544778a951126298c5dc812f01da024404b80b3042a045460580030f02320c610810280070244368813b10d213ec47f88a300060b7a003ccbb01da0024048809d07be007c0038c6d0a2a224c5268bb914c6082410382df125a02cc10a8181077e02dc15b80c5084d001e00f8cbb07be0014004809d01da215c2e88091002a0ebc18c829f0faa0b1c335812f000e1e4c3dc8259112622540518a4d1772280c02f8b6f0412081c5bf82df1026060401d8035089a0e9a00fc005002a215c0c7401580e2014c002800910a221542e880a700f2059c4498891112a22645268bb914c623445828a9513b632ec06980150e6a193409780e90f02023c08081150da21b5c09d8a2f11862fe400f840f174e0ed40f484fb044e0dac16e81a117b1007e09d88ff0dae1b4443480d3003e05144c181a5028d0056002885110aa041a002c01501da0194002809900da293c03e8271001201e40168c2c80db002404c806d019200b403c8219025a2ad444c8ab9157626a44ed8633027e033405040c980fa001400a806500df17440c14041875e01bc5ed80408133005407685ba800b0264002809e8133001400a80ed0a6232d2002c09900da0054032800500110266036807d013203dc00a80ed00120ebc0168321081a04b45378abb048e017c5fa409980fa005407685d1006501f6038806d802a014e0768cba802b0024029807d002a01b40dd8e0a80db17444b98745145501066a483230f9d005600a8009005a35ac03e805300120054020806d0bda0262050c66f0c7209ac4c18d030191026640d87f3174e28e4599404180a601040048015005a01f435483af181e2ad44d4866f0ce218b42f686dd052e07e2020c009002a03940368015001200b40728671135e226c03e80a0802b0264004807900a601f402085d102ce22644ed80cd0a1e05b400a81d50466034c130813b11fe004c0c1c61d02ab37d41ce845c802701e40b38891160a1ce409882511552224c52680130c9226140d681e1043e077c15a815482db0264004807902ce22644ed85d100a601f465d80d302da1e0c39381e708b905b6029807d008204bc04c807902ce22644ed850f019a225454a889111a2224c5318bb9149a034c0e08783003e1cac0818129028a04ec4c288ff034a19240a3c227045a07ec1de81df056e0b7a00fc0d3042a381c04b80b3018e04ec08981150abe252427d801f084d0266029807d0082174401986a901a60752020c5d10caa149c02084570f720d6c3ad81170fe2026203ec07d007103ee07d8313038901f603e800b001200b459489af1136)) (q (ReplayFast.packedGroup 6 0x1ec0cd889111a2224c53180d301da08e4059809714ba03f40a082cf045608b405c85e716e9007e001800b0032002403d819b1132276c44a8a95112223444498a631772034c076801f0db604745458d830f021cd44108823005204a40a2802f125a054c10783d31bcd00be397814d0066260c0f0816a80530064001800900f6066c44c89db01a6007c54586db0f02208c39787351b0622544ac889111a2224c5318a4d01da08e40598a5d01fa0b3c0d5401f8016007418c83af1b2a032c5fc401d803e027c014801f005e34dc0d78c41003209f40768003001201ec5dd812d1126225444d8bb9152a06a461a819d003a17b40a18127006a23640198741011500d65dc827d05561c3439e810110021bda019ca5d0d06261458585ad05ed007600c80ed0052007c69b81af0012000c6208bbb11262ee40ce827d186a226c0d4889512b22a544488b0514c604b4017807b0166025c10a80fd028204ac08a8c73003a2dd46bd82f70b5a0612017c52d0caa141a00fc01901da000c004807b003e215c07f401f8052310400c827d01da00240018bbb1126226444d8bb913b600bc36d833303522a2c3c080330bda201c33b82df02ca1bbc00f40338006006413e800901da00a46208bbb1132276c01786db0f02226c4498bb903520ccc44a895914c601ec059809702821bb400f8dd10e62057200fc7270052100400f80190012000c32a808d0e8e099435c86610b4e080a017c00900060064076802918822eec44c89db11222c144498a6304fa28b4096802f02ca1ce45b0831f0cee1b3c2f68160805f00a45168009003203b46208bbb1132276c44a8959152a22444688893177209f432a802f0bda050c09386610b4e00cc40382df006a1e0417a803c806b04b41d7800900060064076802918822eec44a8a9511222aa403d8779049500ce0968019003e09f40768003001201ec1928cc7051e33244508985126606940e581cf06960e6461d8ad10b1611da017c029145a04b41d78009003203b46208bbb112223444498a6304fa025c01785e10bce36bc115402f8006006413e800901da00a400f8c411776224c53180b3028203f40f8889913b6225454a807b005e1e041108d030b5a06944508acd039500be0048003003203b40148c41177600bc13e889314c602cc0968895152a2244554807b0ef211cc125402f8006006413e889314c603b40598141177230d444c89db0052002403d8325198e33244fe89e10fde04e2014c1b90032000c004807b10a207d436d81c0803f00a404f801901da09f400483df003e00a4017800300f6059c4498bb905be027453180970dea293410385e7077e02e41048181033a226c0d4889512b22244582851516ea305401a803900660e5400e4039892a14b432a881f095a015c4b340358dea179c1df80b91bce13ec01a88d904c621d2017c01901da0ebc6f0832f06361d3c5a481b1081a08c41ff81e48053007c04e801907be002413e80ed000601ec0cd8893112a22645268bb914c6280c4ac89db1a96082410382e305be07c404b818102fe02e41df85e70dea00bc46e89df048607f436d88130f021fbc01482ee805f000c03d895f125e217c25686cf1ba1007e0dc809d00320f7c004827d01da000c03d88510336224c44c8a4d1406276c4d840198012007c016800300f6027c0178cb70db6006401c8219112a2ad444c89591352276c23e815902961e043348df10c66088201cc01901aa00bc2d740198006007c04f802f196e1b6c004802d00f6059c44a8ab5152a23bc4ac89a905ee08ec23e8177028232ec00c8397003603640ab86691be218cc4c1805111be097c4e3401b825a000c016807b02ce22544ac847b087e11f444c89db156a26a444888d11126298c3c0801b01a20e94651401b800605a45b087810e4e088408d81988033000c03d8167112a2564016823b11de2a5436d801b003100be04d801e8037018c06c801a803f16ec0048cbb00e200bc620832900720e4c6ff83e914de00ec30e879f1036172400f403b80061b6c10c889913b622544ac88ef112223444498a63025a01c403d80910f022d84399872d0caa00f401d80db01ce074c088823b019e16cc2d681c3186e304a01ec12d000601ec2f681270cc2169c23e847b044206942c5822c8077000c36d82191132276c3c0872d0e662d8444a88ef112223444498a63025a01c403d8239012e02cc49a80fd133a074c05c8119029d00e600185bb197601c40178c4106521b6c0048219112a23bc54a807b0526096401c80e30122036414b801b0c3a07246fa819f07fe0e741c8403980061b6c10c889511de062c03d81d91132276c4ac878116c21cb401c80db01ce074c10585ad047500e60388003043222644ed86db16c219543c0889512b2224c531889100f600642d386610bda00fc11c80b31a06034407e846f01d500be00485bb1976086444c89db112a23bc4488aa9025a01c40178329188100ce0018219112a2a5403d850900ca25644488b051126298c526812d013a0494019801d02fe0f74104401d800607c4585801d0da61d0402e4033813a23440d183f104b60bdc03581c9044a16b40f9821a805f000c004807b00521b6c3668781047a038c04880d910b6286c49a81d904be0e5c0878918803f20e43e8401d96822c2c43481eb0202025a00cc00300f6) (ReplayFast.packedGroup 6 0x54435d40018e6e0fdc003827d07aa0304585800110020014325882e8003094c04b8001016a03f452b404f805e32d2026c31103be295a001c00300b1012e00180c2808b000c0844043800611b2020c003010100860018020807f000c126403d8006150a01dc00304ad00e60018cb8806f000c086403580060cb2019c003097100c6001853e805f000c297402b800605d2014c003064d007e0018330803b000c18e4013828216cc23e400b80ea01a452b400780060024009804501ee001c04f8cd3012226bc4d480d71172275c43c87db0fba1f7c00e877d0e6e1cd43978109001601fc17b823b08fa05340288b41034a06dc137401d8006004c04f8091000e03dc66989a514062054004804501ae1f7c3ed89a3152226bc45c863f0d22007466480290d9e27844f583f70e6e1a0c418802b16161ecc0db8359003d00ae19a81a306e200c43cc401d80060072014c09f0db60154005401d813e024407b80550185004e001801d064e151c08f8012803b000c00e832a804f16b4044401d8122027400380091976006439b83f70b761b6c03f86cd012a274c4ee8a4d140623d440a8811047a1f7c00e80df01e2295c48f81b706ae2f0a00ec001040e082407e8272800f001c04f8003012232ec39b801d0012001c02280f700420fdc669863f021226bc4d18bd511722a4436788311a8a20bc3ed8cc9127e27ac1f08335036e0d443d9801f834a073200ec007013e000c0488cbb0e6e001c004804509b626a44eb877d13462a444d788db11720f5c1ee83f70c7e366441786b10fb600740848cc90cba013c114837109a1007631f83f7027a1974116400780060c9c003810d003a14bc2a38b8f05e1007665d80070006006c39b810d064e00841fb810909721b340bc817513ba0484670887f05fe009c2f5401b800600da003c003064e2cfc0018cbb07ee0f5c04e832700121cdc0488be30826047c1c9801900fe1b6c3668bc3012a274c4ee823114c623d4173823d052603540f880b3012e03f400340198006030c2e8853f0cf619e419c81628027000c0868327082610445fc83f906be0d7410682eb03d9002e00183af029209b41758aa701f500160a181270aa9000e0058009000a00b400e801901da000c03d809f01a605a40cd8893112a2ad444c8a63152a23bc4ac89a913b6004c36d82f704761e041d182030e4e006c21f84dd0cd218f40cc40138032000c002800900f6027c0cd889314c603b400985ed0472007a009c3af003a004c002800b0012000c40d87f30fe2207454d80ef052e1e6c1ff85450d1616642c981b50721007e1d7800b1a9a00640018005001201ec04f819b1132276c55a89a91126298c5dc80d3005a03b433886690166025c6f8863d0c6603f40a0808310be1e0446e801f055614d2009c01900060014004807b013e066c44c89db156a26a444a8a9511222aa44498a63149a034c005802d01da039470386710cd202cc6f8863301fa05042aa898302260b841d786a9081e020c124878080170024002802d0032000c03d809f0c7e2154425819a800b007400580050c3a00366fa83ff073a103a002c01d000a002c006812d003203b4001800900f634dc0b3889b11262ee40d4889512b223bc4488aa9149a00a406e80130da6097c11e8293052208d416982cb05fa1ae4188847902ae37f2009c01901da000c004807b02ce225454a8899003a2974341886913fa004c0948145130a1fa42d6811307d60a9c0f083d30785004e00c80ed0006002403d8167112a2a544498a4d156a381c0e3801280530074002800b001a04b400c80ed0006002403d8d3702ce226c4498bb9035222445548c3300520aac16e823500562edc17e83f104ba2f6408280bc80571c9c39e80a8805300640768003001201ec0b38893177230cc08e812d112a23bc54a889115522ad400e8c7300261b4c11e8291122e08d44ef8797042e00ac188802917b236d405e402b8d7200aa014c009003203b4001807b02ce2254477823d11262ee4619811d149a224418882030b5a042a009c00300f61a0c4348b0b022627ac05685ad0f61002e0dc8005803200740058005001a0ccc6204005801600741d780290026103c1b488390b920012014c01d00161aa409680190006002403d819b1132276c4488aa911262ee406980ed186600a411982ab0162216c16f83f10312286a014c01d00161aa400c8003001201ec0cd889512b22a544498bb901da00bc094814500660704014885b0222286c23e85ad124900ce0a2812901a61b54367828f130a16b40d281cb02fa07fc042402f8032000c004807b0336224c5dc80ed01a6007400586a9186604b444a8a951122234453182390166025c07e80290d9e33242398683143a021442d83d9005e075400f402f8232069c61b402980160064001800900f6066c44c89db01a600740e0878110b61ccc50c401f81a61b3c147868312ca238412a84ac80170064001800900f6066c44c89db112a256444888d11126298c06980ed0016007c51686db1516360c3c087350e5e20844118029005e154c2ef85dd045208ac05f81a1024603f4105402f80060064069889913b628b436d87810e6a360c44a89591126298c5dc80ed005e24b40a9820f076e379a017c72f0e6a00740048003029a29744cc89510c22153c0a085b308e900a600c80030012))) (q (q (ReplayFast.packedGroup 5 0x15dc2ba80010ba2306437540018002001c0058743007100060008855013d001e00d800b0072001c00f802f007a00ac02740078072002400d800b000e034c007807f0db600163c089d313ba27545dc8a6311ea25641d1823d1ba2004c0028020801f00942e880310f1219e43c6859d001d001e01c801b001600940048029006e1044209811f0c9a0fdc09e8393174e0ed41e485c9009601fc36d802707e6243c12e825f007635d462f80071932078c53b8209118a23244658b05152a25b427985090472057201dc6db001201fc02b834f06a60a5447588ef11e22c144ea821716c2038c0ad40258002214400c402382fa01da005c00b000200ec42880428017000442a803a800b03d46198921025204ac04b400180120014000802d013e00e401080e5000a1cd4326866f135225dc01189a31522275c4d788db1172006c02a889f04ce033406c813b126a27940308073077100060028039027a0fdc3a180210c9a002400d8059031a0004003800b003e00bc015400b800a03d400d813d07ee1d0c32680d30db61b340128aeb13a6275412d825f1772256408e800a80030164002800100721d0c09e80210c9a006c0c683f7001200f4018878901a617b43c68783004a2bac2c089d3045e096c52689e5007e246202cc005000200e409e83f70e8600843268009003600a4208841307262e9c1e485c9009601fc003804f0db61b345e1809515d2009c4ee89d104be22e446d8b050a1202bc10289e8809700c43c4853d0cf218543c6859b02e5011615580dd05bd0016002803b00120004021802d00361b6c2438038800b000401d800900820114083802d00120394069801b01ea08fc12086710da21b5c00b8729134a26bc0a6863f149a2ee453188b911b6381c01f8b4100960e541fa8004806f00dc01484110c3a32842094057927a0f8a01fc0f5038d008e08a805680172c2c48f89ef001637443d94007822a34fc09a8022800b068c2c34001800a027c00080050c7603dc004802d0cce26a44eb816f000d00ae0048021007e029462481bd005500160028019805e007c3c8400580360024000800704fa1cd410989d313ba27545dc8a0311ea21fc4ac803900b2024c02d80190db601fc6e8823d07460174408800510de2c2c1f684a480bb01fc6e8827d0fbe375c0fb85b30a51016e07082a905bd006601c80010032008202cc0010072001c1ef802080af04d42794053826e2b62028c033188d012e16f8097017613ea000c03b0012006c025807f000e09f436d8a8b13a627744e88bb914c6280c47a887f15220e8c01c83f70e6e08f404a8001012636d40ee82df05f608dc07089151b56) (ReplayFast.packedGroup 4 0x21fc16e828105120a2c17e8133191d002e00180050036034c01686db00fe00e4005800f001a00444d789a9117223d44eb887907461e0411d847b08fa1ccc68188a112a230ec00a400d800600042f680f700190046001800f0db601fc01680050b6e034c3348df10c6600440b88141044215543c089dd117223d443f83a3032a2c2c0e5822307610046001800f0db601fc005802d000a16dc06980e101e600443c0872d044211f4122895d095a23d443f896107460cec43283eb054e014a008c003000a03cc070807f005a27744ea88b911ea25641d1801308fa06545ba81ca801f000c36d807f005a00142db80d301ca03d42cf801702e20ddc3c08141123e276c54c86691be237ba005c0210006001407a80e501a600b431e81bf0cd1001e00180f501ca0114480890715522334103821f043a02c2002c0290015000e00c80050006001c0284003800200143938003000a001e39c8038800b00040048007008600e4008801b00fe002c014801f0db6034c00240078012001c01780330062002c014801d006a008404e800e800f002433b85ed000e002c014801f003a00d40078021188d003e03f86db04fa1e044ee88f5074608f44e98a4d13aa274407a83df00460ddc67a8207096e247c223804c801700046204007800219dc2e886791922)) (q (ReplayFast.packedGroup 3 0x41404382dd001e06b413f80108003000c00086390c6618f4002801b0072034c07280f506ee005c00586d10dae001c34180c7126a25944a489e50f62004c0598097095a0aa40af843711962c2c482811c8027000c072800512e225b446780ad007e2c2a003c00300361b5c36886390c66001401c80d301ca03d41bb8017001600b4155800707b200344b880b3012e0414009800f00e6019c1468ac114ee1d5c5a0401380060014155863901ea22c445a8a4d1772244416e8087050206b4008c21f05f5003e00186390c6618f401682f70226247c4a9855508a203e40248a56801b000c00280e501ea0ddc01688b91212) (q (ReplayFast.packedGroup 2 0x275c3c0800d05520aac063813b008e044a000c003000a006c01c80d301ca03d41bb8017001618cc31c80010f02274c4ee8a4d1772298c45c887f0166025c003800f00ce076c0ef80b507e21c82007c0030c7218cc00280f501ca00b40898ced03021552003c003000a039401f863901ea0ddc340867f0556) (ReplayFast.packedGroup 1 0x24001809f001600e40008021008100060018039000a006c069802d01ca03d400b8377000219a44d789a91172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h15 h16 h24 h32 h40 h60 h80 h94 h109 h116 h118 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3168,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),Z3872,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u96 Z1588 96),Z2343⟩,⟨⟨Z172,Z3340,Z172,Z172⟩,Z993,Z1848,(R u49 Z2495 49)⟩,⟨⟨Z281,Z3527,Z281,Z281⟩,(R Z1173 u24 24),Z2015,(R u113 Z2725 113)⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,(R u89 Z1369 89),Z2170,(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨⟨Z61,Z3219,Z61,Z61⟩,⟨(R u15 Z741 15),Z3892,(R u15 Z741 15),(R u15 Z741 15)⟩,Z1730,Z2373⟩,⟨⟨Z188,Z3418,Z188,Z188⟩,(R Z1040 u116 116),Z1881,(R u49 Z2532 49)⟩,⟨⟨Z300,Z3561,Z300,Z300⟩,(R u96 Z1238 96),Z2058,Z2753⟩,⟨⟨(R u15 Z517 15),Z3756,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u124 Z1429 124),(R u105 Z2210 105),(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3254,(R u1 Z101 1),(R u1 Z101 1)⟩,Z903,Z1770,Z2396⟩,⟨⟨(R u65 Z225 65),Z3447,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1077,Z1941,(R u49 Z2591 49)⟩,⟨⟨Z329,Z3613,Z329,Z329⟩,(R u89 Z1277 89),Z2074,Z2806⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,(R u25 Z1466 25),(R u124 Z2257 124),(R u124 Z3035 124)⟩⟩,⟨⟨⟨Z146,Z3319,Z146,Z146⟩,Z944,Z1801,Z2435⟩,⟨⟨Z257,Z3496,Z257,Z257⟩,Z1120,(R Z1973 u118 118),Z2681⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3665,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u89 Z1318 89),(R u41 Z2121 41),Z2830⟩,⟨⟨(R u15 Z621 15),Z3847,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1521 u32 32),(R u41 Z2287 41),Z3114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3177,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z697 u16 16),Z3878,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u96 Z1637 96),Z2347⟩,⟨⟨Z176,Z3361,Z176,Z176⟩,Z1004,(R Z1865 u116 116),(R u113 Z2511 113)⟩,⟨⟨Z285,Z3534,Z285,Z285⟩,Z1195,Z2019,Z2738⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,(R u89 Z1379 89),(R u41 Z2174 41),Z2876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3232,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u15 Z747 15) u16 16),Z3901,(R (R u15 Z747 15) u16 16),(R (R u15 Z747 15) u16 16)⟩,(R Z1737 u33 33),(R Z2378 u109 109)⟩,⟨⟨Z193,Z3427,Z193,Z193⟩,Z1045,(R Z1894 u33 33),(R u113 Z2558 113)⟩,⟨⟨Z306,Z3570,Z306,Z306⟩,(R u96 Z1242 96),Z2062,Z2789⟩,⟨⟨(R u15 Z529 15),Z3761,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u124 (R u96 Z1433 96) 124),Z2228,Z2991⟩⟩,⟨⟨⟨Z113,(R Z3259 u128 128),Z113,Z113⟩,Z921,Z1775,(R u15 Z2400 15)⟩,⟨⟨(R u65 Z232 65),Z3454,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1100,(R Z1946 u40 40),(R u113 Z2616 113)⟩,⟨⟨Z336,Z3639,Z336,Z336⟩,(R u25 Z1290 25),Z2079,Z2815⟩,⟨⟨(R Z586 u16 16),Z3814,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1486 89),(R u124 Z2261 124),(R u124 Z3088 124)⟩⟩,⟨⟨⟨Z150,Z3324,Z150,Z150⟩,(R Z960 u17 17),Z1811,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z261,Z3506,Z261,Z261⟩,(R (R Z1143 u94 94) u118 118),Z1977,(R u49 Z2688 49)⟩,⟨⟨Z391,Z3671,Z391,Z391⟩,Z1341,(R u41 Z2125 41),Z2834⟩,⟨⟨(R Z643 u9 9),Z3854,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1553,(R u41 Z2295 41),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3182,Z35,Z35⟩,⟨(R (R Z720 u80 80) u94 94),Z3882,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z2352⟩,⟨⟨Z180,Z3392,Z180,Z180⟩,(R Z1012 u24 24),(R Z1869 u116 116),(R u49 Z2524 49)⟩,⟨⟨Z289,Z3540,Z289,Z289⟩,Z1199,Z2023,Z2745⟩,⟨⟨(R Z484 u9 9),Z3733,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1392,(R u41 Z2186 41),(R (R (R Z2892 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z3908,Z883,Z883⟩,Z1752,Z2385⟩,⟨⟨(R u1 Z200 1),Z3433,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1058,Z1901,(R u49 Z2577 49)⟩,⟨⟨Z310,Z3582,Z310,Z310⟩,(R u96 Z1247 96),Z2066,Z2793⟩,⟨⟨Z547,Z3765,Z547,Z547⟩,(R u124 (R u96 Z1439 96) 124),Z2236,(R (R Z3020 u57 57) u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3266,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,(R Z1786 u33 33),Z2413⟩,⟨⟨(R u65 Z239 65),Z3460,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1105,Z1955,Z2635⟩,⟨⟨(R Z348 u79 79),Z3649,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u25 Z1294 25),(R u41 Z2086 41),Z2819⟩,⟨⟨(R Z591 u16 16),Z3826,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1497 u94 94),(R u124 Z2266 124),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨⟨Z154,Z3328,Z154,Z154⟩,Z969,Z1826,(R (R Z2461 u16 16) u40 40)⟩,⟨⟨Z265,Z3512,Z265,Z265⟩,(R (R Z1147 u94 94) u118 118),(R Z2000 u40 40),(R u49 Z2698 49)⟩,⟨⟨(R Z401 u80 80),Z3679,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u25 Z1345 25),(R u105 Z2144 105),Z2838⟩,⟨⟨Z676,Z3861,Z676,Z676⟩,(R u15 Z1570 15),Z2332,Z3133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3207 u94 94) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z736 15),Z3887,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1724,Z2369⟩,⟨⟨Z184,Z3397,Z184,Z184⟩,Z1026,Z1874,(R u49 Z2528 49)⟩,⟨⟨Z293,Z3555,Z293,Z293⟩,(R u96 Z1232 96),Z2027,Z2749⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,(R (R Z1416 u32 32) u60 60),(R u105 Z2200 105),(R (R Z2970 u57 57) u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3250,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z897,Z3915,Z897,Z897⟩,(R Z1760 u97 97),(R u15 Z2389 15)⟩,⟨⟨(R u1 Z212 1),Z3439,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1070,Z1924,(R u49 Z2587 49)⟩,⟨⟨(R u15 Z318 15),Z3598,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u25 Z1261 25),Z2070,Z2797⟩,⟨⟨Z567,Z3773,Z567,Z567⟩,(R u25 Z1453 25),(R Z2247 u60 60),(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3286 u32 32) u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1797,(R (R Z2430 u79 79) u109 109)⟩,⟨⟨Z250,Z3465,Z250,Z250⟩,(R Z1116 u24 24),Z1965,Z2644⟩,⟨⟨Z353,Z3654,Z353,Z353⟩,(R u25 Z1298 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2823⟩,⟨⟨(R Z616 u80 80),Z3830,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1517,Z2271,Z3105⟩⟩,⟨⟨⟨Z158,Z3335,Z158,Z158⟩,(R Z986 u81 81),(R Z1841 u40 40),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z272,Z3521,Z272,Z272⟩,(R Z1169 u24 24),Z2005,(R u113 Z2718 113)⟩,⟨⟨(R Z405 u80 80),Z3686,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u25 Z1356 25),(R u105 Z2150 105),Z2845⟩,⟨⟨Z680,Z3868,Z680,Z680⟩,(R u96 Z1581 96),Z2339,(R (R Z3157 u109 109) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3172,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z3874,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1594,Z2344⟩,⟨⟨Z173,Z3341,Z173,Z173⟩,Z997,Z1851,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z282,Z3528,Z282,Z282⟩,Z1189,Z2016,(R u113 Z2726 113)⟩,⟨⟨Z474,Z3703,Z474,Z474⟩,(R u89 Z1370 89),(R u41 Z2171 41),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z742 15),Z3893,(R u15 Z742 15),(R u15 Z742 15)⟩,Z1731,Z2374⟩,⟨⟨Z189,Z3420,Z189,Z189⟩,(R Z1041 u116 116),Z1885,Z2548⟩,⟨⟨(R u15 Z302 15),Z3564,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1239,Z2059,Z2754⟩,⟨⟨(R u15 Z518 15),Z3758,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u124 Z1430 124),(R u105 Z2212 105),(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3255,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z907 u17 17),Z1771,(R u15 Z2397 15)⟩,⟨⟨(R u65 Z226 65),Z3449,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1083,Z1942,(R u113 Z2612 113)⟩,⟨⟨Z330,Z3620,Z330,Z330⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2075,Z2807⟩,⟨⟨Z575,Z3794,Z575,Z575⟩,Z1471,Z2258,(R Z3051 u121 121)⟩⟩,⟨⟨⟨Z147,Z3320,Z147,Z147⟩,Z946,Z1808,Z2441⟩,⟨⟨Z258,Z3500,Z258,Z258⟩,(R Z1121 u24 24),(R Z1974 u118 118),(R u49 Z2682 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3666,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u89 Z1322 89),(R u41 Z2122 41),Z2831⟩,⟨⟨(R u15 Z622 15),Z3848,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1522 u32 32),(R u41 Z2288 41),Z3119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3179,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z715,Z3879,Z715,Z715⟩,(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2348⟩,⟨⟨Z177,Z3372,Z177,Z177⟩,Z1005,Z1866,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z286,Z3536,Z286,Z286⟩,Z1196,Z2020,Z2742⟩,⟨⟨Z478,Z3712,Z478,Z478⟩,(R u89 Z1380 89),(R u41 Z2181 41),(R (R (R Z2887 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3233,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u15 Z748 15) u16 16),Z3902,(R (R u15 Z748 15) u16 16),(R (R u15 Z748 15) u16 16)⟩,Z1749,(R Z2380 u109 109)⟩,⟨⟨Z194,Z3428,Z194,Z194⟩,Z1046,(R Z1896 u33 33),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z307,Z3577,Z307,Z307⟩,Z1243,Z2063,Z2790⟩,⟨⟨(R u15 Z530 15),Z3762,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u124 Z1435 124),Z2230,(R Z2997 u121 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3260 u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1782,(R u15 Z2401 15)⟩,⟨⟨(R u65 Z233 65),Z3455,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1102,(R Z1947 u40 40),(R u113 Z2617 113)⟩,⟨⟨Z342,Z3641,Z342,Z342⟩,(R u25 Z1291 25),Z2081,Z2816⟩,⟨⟨(R Z587 u16 16),Z3821,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1490 89),(R u124 Z2263 124),(R u124 Z3094 124)⟩⟩,⟨⟨⟨Z151,Z3325,Z151,Z151⟩,(R Z962 u17 17),(R Z1817 u97 97),(R Z2458 u16 16)⟩,⟨⟨Z262,Z3508,Z262,Z262⟩,(R Z1144 u118 118),Z1989,(R u49 Z2692 49)⟩,⟨⟨Z392,Z3672,Z392,Z392⟩,(R u25 Z1342 25),(R u41 Z2126 41),Z2835⟩,⟨⟨(R (R (R Z667 u73 73) u79 79) u109 109),Z3855,(R (R (R Z667 u73 73) u79 79) u109 109),(R (R (R Z667 u73 73) u79 79) u109 109)⟩,(R u15 Z1567 15),Z2300,(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3183,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z3884,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z2366⟩,⟨⟨Z181,Z3393,Z181,Z181⟩,(R Z1014 u24 24),(R Z1870 u116 116),(R u49 Z2525 49)⟩,⟨⟨Z290,Z3542,Z290,Z290⟩,Z1228,Z2024,Z2746⟩,⟨⟨Z496,Z3735,Z496,Z496⟩,Z1394,(R u105 Z2197 105),Z2946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z3909,Z894,Z894⟩,Z1755,(R u15 Z2386 15)⟩,⟨⟨(R u1 Z201 1),Z3434,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1065 u17 17),Z1913,(R u49 Z2578 49)⟩,⟨⟨(R u15 Z314 15),Z3585,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1250,Z2067,Z2794⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z3767,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,(R u124 Z1440 124),Z2238,(R (R Z3023 u57 57) u60 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3267,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,(R Z1789 u33 33),Z2414⟩,⟨⟨Z244,Z3462,Z244,Z244⟩,Z1113,Z1957,Z2638⟩,⟨⟨(R Z350 u79 79),Z3651,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u25 Z1295 25),(R u41 Z2090 41),Z2820⟩,⟨⟨(R Z613 u80 80),Z3827,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1508,Z2267,(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨⟨Z155,Z3330,Z155,Z155⟩,Z970,Z1832,(R Z2482 u128 128)⟩,⟨⟨Z266,Z3514,Z266,Z266⟩,Z1148,(R Z2001 u40 40),(R u49 Z2699 49)⟩,⟨⟨Z402,Z3680,Z402,Z402⟩,(R u25 Z1353 25),(R u105 Z2145 105),Z2839⟩,⟨⟨Z677,Z3865,Z677,Z677⟩,Z1571,Z2333,Z3135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z3208 u94 94) u118 118) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z737 15),Z3888,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1725,Z2370⟩,⟨⟨Z185,Z3399,Z185,Z185⟩,(R Z1037 u116 116),Z1875,(R u49 Z2529 49)⟩,⟨⟨Z294,Z3557,Z294,Z294⟩,Z1234,Z2028,Z2750⟩,⟨⟨(R Z509 u73 73),Z3747,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R Z1417 u32 32) u60 60),(R u105 Z2207 105),(R u124 Z2983 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3251,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z898,Z3916,Z898,Z898⟩,(R Z1762 u97 97),Z2390⟩,⟨⟨(R u1 Z213 1),Z3443,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1071,Z1929,(R u49 Z2588 49)⟩,⟨⟨Z319,Z3599,Z319,Z319⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2071,Z2802⟩,⟨⟨Z568,Z3774,Z568,Z568⟩,(R u25 Z1458 25),Z2254,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3287 u32 32) u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,Z1798,(R (R Z2431 u79 79) u109 109)⟩,⟨⟨Z251,Z3467,Z251,Z251⟩,(R Z1117 u24 24),Z1968,Z2647⟩,⟨⟨Z354,Z3656,Z354,Z354⟩,Z1314,Z2117,Z2827⟩,⟨⟨(R Z617 u80 80),Z3831,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1518,(R u41 Z2277 41),Z3107⟩⟩,⟨⟨⟨Z159,Z3337,Z159,Z159⟩,(R Z988 u81 81),(R Z1843 u40 40),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z275,Z3522,Z275,Z275⟩,(R Z1170 u24 24),Z2006,(R u113 Z2719 113)⟩,⟨⟨Z459,Z3688,Z459,Z459⟩,(R u25 Z1357 25),(R u105 Z2151 105),Z2851⟩,⟨⟨Z681,Z3869,Z681,Z681⟩,(R u96 Z1583 96),Z2340,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3173,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z694 u16 16),Z3875,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1597,Z2345⟩,⟨⟨Z174,Z3343,Z174,Z174⟩,Z998,Z1859,(R u113 Z2506 113)⟩,⟨⟨Z283,Z3531,Z283,Z283⟩,Z1190,Z2017,Z2736⟩,⟨⟨Z475,Z3704,Z475,Z475⟩,(R u89 Z1371 89),(R u41 Z2172 41),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3225,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u15 Z745 15) u16 16),Z3896,(R (R u15 Z745 15) u16 16),(R (R u15 Z745 15) u16 16)⟩,(R Z1733 u33 33),Z2375⟩,⟨⟨Z191,Z3424,Z191,Z191⟩,Z1042,Z1886,(R u113 Z2556 113)⟩,⟨⟨Z303,Z3568,Z303,Z303⟩,Z1240,Z2060,Z2759⟩,⟨⟨(R u15 Z519 15),Z3759,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u96 Z1431 96),Z2221,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3256,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z908 u17 17),Z1772,(R u15 Z2398 15)⟩,⟨⟨(R u65 Z227 65),Z3451,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1094 u81 81),Z1943,(R u113 Z2613 113)⟩,⟨⟨Z332,Z3632,Z332,Z332⟩,Z1288,Z2076,Z2808⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,(R u89 Z1484 89),(R u124 Z2259 124),(R u124 Z3081 124)⟩⟩,⟨⟨⟨Z148,Z3321,Z148,Z148⟩,Z953,Z1809,Z2447⟩,⟨⟨Z259,Z3503,Z259,Z259⟩,Z1122,(R Z1975 u118 118),(R u49 Z2686 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3668,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u89 Z1323 89),(R u41 Z2123 41),Z2832⟩,⟨⟨(R u15 Z633 15),Z3852,(R u15 Z633 15),(R u15 Z633 15)⟩,(R Z1523 u32 32),(R u41 Z2293 41),Z3121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3180,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3880,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2349⟩,⟨⟨Z178,Z3380,Z178,Z178⟩,Z1009,(R Z1867 u116 116),Z2522⟩,⟨⟨Z287,Z3538,Z287,Z287⟩,Z1197,Z2021,Z2743⟩,⟨⟨Z479,Z3725,Z479,Z479⟩,(R u89 Z1382 89),(R u41 Z2184 41),(R (R (R Z2888 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u15 Z749 15) u16 16),Z3903,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,Z1750,Z2382⟩,⟨⟨(R u1 Z195 1),Z3430,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1056,(R Z1897 u33 33),Z2575⟩,⟨⟨(R u15 Z308 15),Z3578,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 Z1244 96),Z2064,Z2791⟩,⟨⟨(R u15 Z531 15),Z3763,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u124 Z1436 124),Z2232,Z2999⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3261 u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1783,(R u15 Z2402 15)⟩,⟨⟨(R u65 Z237 65),Z3456,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1103,(R Z1948 u40 40),(R Z2626 u116 116)⟩,⟨⟨Z345,Z3644,Z345,Z345⟩,(R u25 Z1292 25),Z2082,Z2817⟩,⟨⟨(R Z588 u16 16),Z3822,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1491 89),Z2264,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨Z152,Z3326,Z152,Z152⟩,Z967,Z1818,(R (R Z2459 u16 16) u40 40)⟩,⟨⟨Z263,Z3509,Z263,Z263⟩,(R (R Z1145 u94 94) u118 118),(R Z1998 u40 40),(R u49 Z2693 49)⟩,⟨⟨Z395,Z3675,Z395,Z395⟩,(R u25 Z1343 25),(R u41 Z2127 41),Z2836⟩,⟨⟨(R (R (R Z670 u73 73) u79 79) u109 109),Z3856,(R (R (R Z670 u73 73) u79 79) u109 109),(R (R (R Z670 u73 73) u79 79) u109 109)⟩,Z1568,Z2329,(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z723 u80 80) u94 94),Z3885,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1712,Z2367⟩,⟨⟨Z182,Z3394,Z182,Z182⟩,(R Z1015 u24 24),Z1871,(R u49 Z2526 49)⟩,⟨⟨Z291,Z3543,Z291,Z291⟩,(R u96 Z1229 96),Z2025,Z2747⟩,⟨⟨Z497,Z3741,Z497,Z497⟩,Z1402,(R u105 Z2198 105),Z2963⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,Z3910,Z895,Z895⟩,Z1756,Z2387⟩,⟨⟨(R u1 Z207 1),Z3436,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1067 u17 17),(R (R Z1922 u97 97) u109 109),(R u49 Z2579 49)⟩,⟨⟨(R u15 Z315 15),Z3594,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u25 Z1256 25),Z2068,Z2795⟩,⟨⟨(R (R Z564 u73 73) u79 79),Z3769,(R (R Z564 u73 73) u79 79),(R (R Z564 u73 73) u79 79)⟩,Z1447,Z2241,(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3272,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z933 u81 81),(R Z1791 u33 33),Z2416⟩,⟨⟨Z247,Z3463,Z247,Z247⟩,Z1114,Z1959,Z2640⟩,⟨⟨(R Z351 u79 79),Z3652,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u25 Z1296 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2821⟩,⟨⟨(R Z614 u80 80),Z3828,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1509,(R u124 Z2268 124),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨Z156,Z3332,Z156,Z156⟩,Z980,(R Z1839 u40 40),(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z267,Z3515,Z267,Z267⟩,Z1163,(R Z2002 u40 40),(R u49 Z2700 49)⟩,⟨⟨(R Z403 u80 80),Z3682,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u25 Z1354 25),(R u105 Z2148 105),Z2840⟩,⟨⟨Z678,Z3866,Z678,Z678⟩,(R u15 Z1572 15),Z2337,Z3140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z3210 u94 94) u118 118) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z739 15),Z3890,(R u15 Z739 15),(R u15 Z739 15)⟩,Z1727,Z2371⟩,⟨⟨Z186,Z3412,Z186,Z186⟩,(R Z1038 u116 116),Z1879,(R u49 Z2530 49)⟩,⟨⟨Z298,Z3559,Z298,Z298⟩,(R u96 Z1235 96),Z2029,Z2751⟩,⟨⟨(R Z510 u73 73),Z3752,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u124 (R u96 Z1427 96) 124),(R u105 Z2208 105),(R u124 Z2984 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3252,(R u1 Z91 1),(R u1 Z91 1)⟩,Z899,(R Z1763 u97 97),(R u15 Z2391 15)⟩,⟨⟨Z218,Z3445,Z218,Z218⟩,Z1072,Z1932,(R u49 Z2589 49)⟩,⟨⟨(R u15 Z320 15),Z3601,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u89 Z1272 89),Z2072,Z2803⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,(R u25 Z1459 25),(R u124 Z2255 124),(R u124 Z3033 124)⟩⟩,⟨⟨⟨Z139,Z3317,Z139,Z139⟩,Z942,Z1799,(R (R Z2432 u79 79) u109 109)⟩,⟨⟨Z255,Z3488,Z255,Z255⟩,(R Z1118 u24 24),(R Z1971 u118 118),(R Z2650 u60 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3660,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u89 Z1316 89),(R u41 Z2118 41),Z2828⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,Z1519,(R u41 Z2281 41),Z3108⟩⟩,⟨⟨⟨Z160,Z3338,Z160,Z160⟩,Z989,(R Z1844 u40 40),(R u49 Z2490 49)⟩,⟨⟨Z276,Z3524,Z276,Z276⟩,(R Z1171 u24 24),Z2010,(R u113 Z2720 113)⟩,⟨⟨Z470,Z3697,Z470,Z470⟩,Z1366,(R u105 Z2152 105),(R Z2861 u40 40)⟩,⟨⟨Z688,Z3870,Z688,Z688⟩,(R u96 Z1584 96),Z2341,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3174,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z695 u16 16),Z3877,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1605 u79 79),Z2346⟩,⟨⟨Z175,Z3347,Z175,Z175⟩,Z999,Z1862,(R u113 Z2507 113)⟩,⟨⟨Z284,Z3533,Z284,Z284⟩,Z1192,Z2018,Z2737⟩,⟨⟨Z476,Z3706,Z476,Z476⟩,(R u89 Z1378 89),(R u41 Z2173 41),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3226,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u15 Z746 15) u16 16),Z3897,(R (R u15 Z746 15) u16 16),(R (R u15 Z746 15) u16 16)⟩,(R Z1736 u33 33),(R Z2377 u109 109)⟩,⟨⟨Z192,Z3425,Z192,Z192⟩,Z1044,Z1887,(R u113 Z2557 113)⟩,⟨⟨(R u15 Z305 15),Z3569,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u96 Z1241 96),Z2061,Z2787⟩,⟨⟨Z520,Z3760,Z520,Z520⟩,(R u96 Z1432 96),Z2223,Z2990⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3258 u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,Z920,Z1773,Z2399⟩,⟨⟨(R u65 Z231 65),Z3452,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1095,(R Z1945 u40 40),(R u113 Z2614 113)⟩,⟨⟨Z333,Z3637,Z333,Z333⟩,(R u25 Z1289 25),Z2078,Z2813⟩,⟨⟨Z581,Z3810,Z581,Z581⟩,(R u89 Z1485 89),Z2260,(R u124 Z3082 124)⟩⟩,⟨⟨⟨Z149,Z3323,Z149,Z149⟩,Z955,Z1810,(R Z2456 u40 40)⟩,⟨⟨Z260,Z3505,Z260,Z260⟩,(R Z1142 u94 94),(R Z1976 u118 118),(R u49 Z2687 49)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3670,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u89 Z1324 89),(R u41 Z2124 41),Z2833⟩,⟨⟨(R u15 Z634 15),Z3853,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1524 u32 32),(R u41 Z2294 41),Z3125⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3181,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z719 u80 80),Z3881,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z2350⟩,⟨⟨Z179,Z3384,Z179,Z179⟩,(R Z1010 u24 24),(R Z1868 u116 116),(R u49 Z2523 49)⟩,⟨⟨Z288,Z3539,Z288,Z288⟩,Z1198,Z2022,Z2744⟩,⟨⟨(R Z483 u9 9),Z3726,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1383 89),(R u41 Z2185 41),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3235,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z750 15),Z3907,(R u15 Z750 15),(R u15 Z750 15)⟩,Z1751,Z2384⟩,⟨⟨(R u1 Z199 1),Z3432,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1057,Z1900,(R u49 Z2576 49)⟩,⟨⟨(R u15 Z309 15),Z3579,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1245 96),Z2065,Z2792⟩,⟨⟨(R Z536 u9 9),Z3764,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u124 (R u96 Z1438 96) 124),Z2234,Z3017⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3262 u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1784,Z2403⟩,⟨⟨(R u65 Z238 65),Z3458,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1104,(R Z1950 u40 40),Z2634⟩,⟨⟨(R Z347 u79 79),Z3647,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u25 Z1293 25),(R u41 Z2085 41),Z2818⟩,⟨⟨(R Z590 u16 16),Z3823,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1492 89),(R u124 Z2265 124),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨Z153,Z3327,Z153,Z153⟩,Z968,Z1820,(R (R Z2460 u16 16) u40 40)⟩,⟨⟨Z264,Z3510,Z264,Z264⟩,(R (R Z1146 u94 94) u118 118),(R Z1999 u40 40),(R u49 Z2694 49)⟩,⟨⟨Z398,Z3677,Z398,Z398⟩,(R u25 Z1344 25),Z2143,Z2837⟩,⟨⟨Z671,Z3857,Z671,Z671⟩,(R u15 Z1569 15),Z2331,(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z3206 u94 94) u118 118) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z735 15),Z3886,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1723,Z2368⟩,⟨⟨Z183,Z3395,Z183,Z183⟩,Z1018,Z1873,(R u49 Z2527 49)⟩,⟨⟨Z292,Z3553,Z292,Z292⟩,Z1230,Z2026,Z2748⟩,⟨⟨Z498,Z3745,Z498,Z498⟩,Z1408,(R u105 Z2199 105),(R (R Z2968 u57 57) u60 60)⟩⟩,⟨⟨⟨Z88,Z3249,Z88,Z88⟩,⟨Z896,Z3911,Z896,Z896⟩,Z1757,Z2388⟩,⟨⟨(R u1 Z211 1),Z3437,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1068 u17 17),(R (R Z1923 u97 97) u109 109),(R u49 Z2586 49)⟩,⟨⟨(R u15 Z317 15),Z3595,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u25 Z1257 25),Z2069,Z2796⟩,⟨⟨Z565,Z3771,Z565,Z565⟩,(R u25 Z1452 25),(R Z2244 u60 60),(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3278,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z934 u81 81),Z1796,Z2425⟩,⟨⟨Z249,Z3464,Z249,Z249⟩,Z1115,Z1963,Z2641⟩,⟨⟨(R Z352 u79 79),Z3653,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u25 Z1297 25),(R u105 Z2101 105),Z2822⟩,⟨⟨Z615,Z3829,Z615,Z615⟩,Z1510,(R u124 Z2269 124),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨⟨Z157,Z3333,Z157,Z157⟩,Z982,(R Z1840 u40 40),(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z270,Z3519,Z270,Z270⟩,Z1166,Z2004,Z2705⟩,⟨⟨(R Z404 u80 80),Z3684,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u25 Z1355 25),(R u105 Z2149 105),Z2842⟩,⟨⟨Z679,Z3867,Z679,Z679⟩,(R u15 Z1573 15),Z2338,Z3146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z740 15),Z3891,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1728,Z2372⟩,⟨⟨Z187,Z3417,Z187,Z187⟩,(R Z1039 u116 116),Z1880,(R u49 Z2531 49)⟩,⟨⟨Z299,Z3560,Z299,Z299⟩,(R u96 Z1236 96),Z2057,Z2752⟩,⟨⟨Z512,Z3753,Z512,Z512⟩,Z1428,(R u105 Z2209 105),(R u124 Z2985 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3253,(R u1 Z92 1),(R u1 Z92 1)⟩,Z902,Z1765,(R u15 Z2392 15)⟩,⟨⟨(R u65 Z221 65),Z3446,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,Z1933,(R u49 Z2590 49)⟩,⟨⟨Z323,Z3602,Z323,Z323⟩,(R u89 Z1273 89),Z2073,Z2805⟩,⟨⟨Z573,Z3782,Z573,Z573⟩,(R u25 Z1464 25),Z2256,(R u124 Z3034 124)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,Z943,Z1800,(R (R Z2434 u79 79) u109 109)⟩,⟨⟨Z256,Z3493,Z256,Z256⟩,(R Z1119 u24 24),Z1972,(R Z2652 u60 60)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3661,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u89 Z1317 89),(R u41 Z2119 41),Z2829⟩,⟨⟨(R u15 Z620 15),Z3842,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1520,(R u41 Z2283 41),Z3109⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,Z992,Z1846,(R u49 Z2491 49)⟩,⟨⟨Z277,Z3525,Z277,Z277⟩,(R Z1172 u24 24),Z2014,(R u113 Z2724 113)⟩,⟨⟨Z471,Z3699,Z471,Z471⟩,(R u89 Z1368 89),(R u105 Z2153 105),(R Z2862 u24 24)⟩,⟨⟨Z690,Z3871,Z690,Z690⟩,(R u96 Z1586 96),Z2342,Z3166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)

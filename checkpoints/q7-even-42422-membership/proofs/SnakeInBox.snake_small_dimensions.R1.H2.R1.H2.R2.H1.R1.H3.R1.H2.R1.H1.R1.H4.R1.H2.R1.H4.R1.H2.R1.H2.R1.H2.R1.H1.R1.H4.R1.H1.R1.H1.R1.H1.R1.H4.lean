import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s700597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 57731139051561) (lf 57349) (lf 57349)) (node (lf 30238650327047) (lf 3326221) (lf 30238650327047) (lf 30238650327047)) (lf 131404458762415) (lf 936861435992506508)) (node (node (lf 22541666164741) (lf 140203907735787) (lf 22541666164741) (lf 22541666164741)) (node (lf 15944730714125) (lf 3293529) (lf 15944730714125) (lf 15944730714125)) (lf 12819308727) (lf 712789)) (node (node (lf 24740957888517) (lf 69826975162423) (lf 24740957888517) (lf 24740957888517)) (lf 29139809902597) (lf 138550948823212) (lf 68725987057749)) (node (node (lf 113811198697607) (lf 17249050845) (lf 113811198697607) (lf 113811198697607)) (lf 828759099802173604) (lf 48933166964745) (lf 141302345441489))) (node (node (node (lf 2483200005) (lf 8255266859) (lf 2483200005) (lf 2483200005)) (node (lf 48929945346069) (lf 3326231) (lf 48929945346069) (lf 48929945346069)) (lf 97318524526737) (lf 495439394686681102)) (node (node (lf 92918464454789) (lf 9372026984762366017742) (lf 92918464454789) (lf 92918464454789)) (node (lf 10805813389) (lf 3211625) (lf 10805813389) (lf 10805813389)) (lf 66524279136297) (lf 5973401623)) (node (node (lf 112709673787525) (lf 66528440295513) (lf 112709673787525) (lf 112709673787525)) (lf 810742502202318980) (lf 69823216672815) (lf 16980353181)) (node (node (lf 88520417992845) (lf 141304358953151) (lf 88520417992845) (lf 88520417992845)) (lf 10994736881380184383498) (lf 119310502125705) (lf 1925351))) (node (node (node (lf 1006706695) (lf 62129722662989) (lf 1006706695) (lf 1006706695)) (node (lf 101715631349909) (lf 3195179) (lf 101715631349909) (lf 101715631349909)) (lf 168229171806260) (lf 122609439662223)) (node (node (lf 5033271307) (lf 140753663541424) (lf 5033271307) (lf 5033271307)) (node (lf 423372451913875470) (lf 3228023) (lf 423372451913875470) (lf 423372451913875470)) (lf 136901614280873) (lf 53332287332425)) (node (node (lf 25839664226315) (lf 9445854497302812229816) (lf 25839664226315) (lf 25839664226315)) (lf 127005338443943) (lf 55530505183301) (lf 69825364353055)) (node (node (lf 7674566190327676371080) (lf 141304359002337) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 59926403964941) (lf 113813212455051) (lf 15369543845))) (node (node (node (lf 11208351879) (lf 62129856929839) (lf 11208351879) (lf 11208351879)) (node (lf 10404224882845128286218) (lf 3211591) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16443187381) (lf 123709085573265)) (node (node (lf 13624369291) (lf 13724918087123332661300) (lf 13624369291) (lf 13624369291)) (node (lf 88521357598865) (lf 1294366) (lf 88521357598865) (lf 88521357598865)) (lf 1564859) (lf 123159866572952)) (node (node (lf 81605370723237347941498886) (lf 17114816747) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 57728185999397) (lf 43435608825863) (lf 53332622934104)) (node (node (lf 10182981046451145187332) (lf 3219847) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 792728653582860428) (lf 59929625468941) (lf 16040911015)))) (node (node (node (node (lf 1106053) (lf 66527500509225) (lf 1106053) (lf 1106053)) (node (lf 10256777044238889312262) (lf 3326223) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 131403384971431) (lf 1695823)) (node (node (lf 40133852274697) (lf 132507192058063) (lf 40133852274697) (lf 40133852274697)) (node (lf 15944663597068) (lf 3342685) (lf 15944663597068) (lf 15944663597068)) (lf 12819292327) (lf 7852466261)) (node (node (lf 80999653353768227677749252) (lf 13798732086666477617206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 55528894275589) (lf 1564735) (lf 68725987057693)) (node (node (lf 7600842263877932630150) (lf 69827243729007) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 828759099802157192) (lf 57730333745161) (lf 9445746397716005191888))) (node (node (node (lf 9463472261) (lf 16040943819) (lf 9463472261) (lf 9463472261)) (node (lf 252215324504653832) (lf 3277083) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030849681) (lf 114912858300615)) (node (node (lf 110512261111941) (lf 1974385) (lf 110512261111941) (lf 110512261111941)) (node (lf 8117288054694580748428) (lf 3309933) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8120639541) (lf 6376054807)) (node (node (lf 95118293049477) (lf 545000433883217976) (lf 95118293049477) (lf 95118293049477)) (lf 30239724216359) (lf 140200551866527) (lf 139103053652125)) (node (node (lf 114908697059465) (lf 140204578889967) (lf 114908697059465) (lf 114908697059465)) (lf 129204361732267) (lf 936859236700815496) (lf 7852597349))) (node (node (node (lf 1543626759) (lf 62129722466349) (lf 1543626759) (lf 1543626759)) (node (lf 119309428072601) (lf 3326251) (lf 119309428072601) (lf 119309428072601)) (lf 12483739828) (lf 8781587041621250719886)) (node (node (lf 2885902347) (lf 140753663295664) (lf 2885902347) (lf 2885902347)) (node (lf 105014032031895) (lf 3342711) (lf 105014032031895) (lf 105014032031895)) (lf 1116994424628740264) (lf 48933972287513)) (node (node (lf 43431850270727) (lf 2056315) (lf 43431850270727) (lf 43431850270727)) (lf 127005338427527) (lf 11953940565910847266820) (lf 15101321423)) (node (node (lf 7674638256168252833928) (lf 141304224751857) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 486413501586505740) (lf 13893197963) (lf 7986815079))) (node (node (node (lf 13356032135) (lf 69826572574799) (lf 13356032135) (lf 13356032135)) (node (lf 1270046982769172490) (lf 3244363) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 12148056213) (lf 114912724066449)) (node (node (lf 15944059559947) (lf 136905641205941) (lf 15944059559947) (lf 15944059559947)) (node (lf 123705863938201) (lf 1638472) (lf 123705863938201) (lf 123705863938201)) (lf 12819325099) (lf 1810635)) (node (node (lf 113809185431691) (lf 2072701) (lf 113809185431691) (lf 113809185431691)) (lf 468405150323884068) (lf 12027736550504451858438) (lf 6510329944)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 61026049810447) (lf 486439342458880012) (lf 1108016365720617126)))) (node (node (node (node (lf 1089541) (lf 7449976939) (lf 1089541) (lf 1089541)) (node (lf 100615582834823) (lf 3277077) (lf 100615582834823) (lf 100615582834823)) (lf 131403384938639) (lf 52232104534031)) (node (node (lf 79791760605869319544422404) (lf 132507191861423) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 50579481198604) (lf 3318163) (lf 50579481198604) (lf 50579481198604)) (lf 16577388711) (lf 6241820693)) (node (node (lf 86321394720907) (lf 140204444672183) (lf 86321394720907) (lf 86321394720907)) (lf 99517413531813) (lf 4228309039) (lf 68725718491165)) (node (node (lf 1187857) (lf 69826975227999) (lf 1187857) (lf 1187857)) (lf 58827026571307) (lf 3837319124235667931144) (lf 9445746397715736690848))) (node (node (node (lf 10000375941) (lf 1126030764498567338) (lf 10000375941) (lf 10000375941)) (node (lf 396347555212066824) (lf 3227941) (lf 396347555212066824) (lf 396347555212066824)) (lf 132503030800529) (lf 114912858267791)) (node (node (lf 110512261243017) (lf 7584202860) (lf 110512261243017) (lf 110512261243017)) (node (lf 52228882915351) (lf 3309935) (lf 52228882915351) (lf 52228882915351)) (lf 3825541145) (lf 4353854988144777674774)) (node (node (lf 6346382602072256233604) (lf 136905775554745) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 56627600613383) (lf 140200551768223) (lf 69825498701911)) (node (node (lf 97316510998665) (lf 9445881521099734106334) (lf 97316510998665) (lf 97316510998665)) (lf 102816082649227) (lf 1663051) (lf 7315693637))) (node (node (node (lf 4764917767) (lf 68726792233005) (lf 4764917767) (lf 4764917767)) (node (lf 7969822186296669536392) (lf 3277107) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852204085) (lf 114912858317001)) (node (node (lf 9597722763) (lf 68727597867061) (lf 9597722763) (lf 9597722763)) (node (lf 8191075032088930599054) (lf 3219847) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1531963) (lf 66526963769369)) (node (node (lf 25840603750411) (lf 69827243630651) (lf 25840603750411) (lf 25840603750411)) (lf 1035927981531652230) (lf 125907571875973) (lf 123710025097375)) (node (node (lf 46731190542357) (lf 1157564759124410608) (lf 46731190542357) (lf 46731190542357)) (lf 11879686315) (lf 51132458688581) (lf 7449927751))) (node (node (node (lf 22541129293831) (lf 69826438324271) (lf 22541129293831) (lf 22541129293831)) (node (lf 102814874558603) (lf 3195219) (lf 102814874558603) (lf 102814874558603)) (lf 4228325431) (lf 132506252353737)) (node (node (lf 42333143932939) (lf 138554908639412) (lf 42333143932939) (lf 42333143932939)) (node (lf 1008894837821505688) (lf 1966192) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12550774941) (lf 2056415)) (node (node (lf 96217938927759) (lf 68727329366109) (lf 96217938927759) (lf 96217938927759)) (lf 97318121824421) (lf 127007083520135) (lf 123710025179297)) (node (node (lf 98966516703364) (lf 3350935) (lf 98966516703364) (lf 98966516703364)) (lf 495421800352890894) (lf 121510062301387) (lf 66527500755017)))) (node (node (node (node (lf 4630585349) (lf 8255299691) (lf 4630585349) (lf 4630585349)) (node (lf 100066162565254) (lf 3211543) (lf 100066162565254) (lf 100066162565254)) (lf 8781505959783715651726) (lf 61028197523471)) (node (node (lf 92919001325703) (lf 140203773452495) (lf 92919001325703) (lf 92919001325703)) (node (lf 10537361557) (lf 3260771) (lf 10537361557) (lf 10537361557)) (lf 3825655849) (lf 4280059004650550493204)) (node (node (lf 112710479093899) (lf 136356019617974) (lf 112710479093899) (lf 112710479093899)) (lf 125906229469349) (lf 8523341871) (lf 16980386013)) (node (node (lf 9346788458504) (lf 572024230268092478) (lf 9346788458504) (lf 9346788458504)) (lf 32438747488267) (lf 119310502125765) (lf 876647))) (node (node (node (lf 13221666949) (lf 68726792478797) (lf 13221666949) (lf 13221666949)) (node (lf 119307280507029) (lf 3211559) (lf 119307280507029) (lf 119307280507029)) (lf 1080961228892078224) (lf 113813078204559)) (node (node (lf 1138699) (lf 141303419363505) (lf 1138699) (lf 1138699)) (node (lf 52228882882575) (lf 3277173) (lf 52228882882575) (lf 52228882882575)) (lf 101717107875993) (lf 53332287348761)) (node (node (lf 7527046286980775231620) (lf 136905641107641) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 10847144912192706764806) (lf 1144019321196232862) (lf 69825498701855)) (node (node (lf 97317584773257) (lf 9445881518900173848766) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064422538) (lf 1486246156249423882) (lf 6778560549))) (node (node (node (lf 10134560903) (lf 110016824868412175078228012) (lf 10134560903) (lf 10134560903)) (node (lf 17044376608779) (lf 3178821) (lf 17044376608779) (lf 17044376608779)) (lf 522448346657619988) (lf 123709085573321)) (node (node (lf 10403045515) (lf 68727329300533) (lf 10403045515) (lf 10403045515)) (node (lf 8191210140077751713934) (lf 3342715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 3959775259) (lf 136904298930377)) (node (node (lf 43432789794823) (lf 17114833147) (lf 43432789794823) (lf 43432789794823)) (lf 31338833174537) (lf 125358017388676) (lf 17114587295)) (node (node (lf 29139004465157) (lf 1157563659344281824) (lf 29139004465157) (lf 29139004465157)) (lf 11611234445) (lf 59928551710733) (lf 6912794663))) (node (node (node (lf 40134925950983) (lf 61029808201775) (lf 40134925950983) (lf 40134925950983)) (node (lf 10671579275) (lf 3342675) (lf 10671579275) (lf 10671579275)) (lf 3691307031) (lf 8855446076609906966728)) (node (node (lf 42332338626565) (lf 69827109511223) (lf 42332338626565) (lf 42332338626565)) (lf 1351717) (lf 16980025517) (lf 2056347)) (node (node (lf 113810124955787) (lf 68727664902236) (lf 113810124955787) (lf 113810124955787)) (lf 97318121824393) (lf 1646665) (lf 141302345474265)) (node (node (lf 47830836387863) (lf 3326217) (lf 47830836387863) (lf 47830836387863)) (lf 97318524510351) (lf 114912724033677) (lf 62129454227529))))) (node (node (node (node (node (lf 90117) (lf 66528037642313) (lf 90117) (lf 90117)) (node (lf 47830836371463) (lf 3211535) (lf 47830836371463) (lf 47830836371463)) (lf 131403519221903) (lf 990906280989769868)) (node (node (lf 40133852209157) (lf 132507192090831) (lf 40133852209157) (lf 40133852209157)) (node (lf 51129237069845) (lf 3178845) (lf 51129237069845) (lf 51129237069845)) (lf 12416639143) (lf 22683500628)) (node (node (lf 42333143932933) (lf 69826975031351) (lf 42333143932933) (lf 42333143932933)) (lf 55528088969221) (lf 138550948823196) (lf 53332555767837)) (node (node (lf 113811198828687) (lf 16980549853) (lf 113811198828687) (lf 113811198828687)) (lf 792726454291169416) (lf 57729259986953) (lf 123709622460577))) (node (node (node (lf 4630683653) (lf 7181262891) (lf 4630683653) (lf 4630683653)) (node (lf 31337759285257) (lf 3162395) (lf 31337759285257) (lf 31337759285257)) (lf 132503030849709) (lf 495447641359466510)) (node (node (lf 110510650499205) (lf 9372026984762366017710) (lf 110510650499205) (lf 110510650499205)) (node (lf 14832378013) (lf 3309929) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 52232775720983)) (node (node (lf 95118293082253) (lf 66528306077785) (lf 95118293082253) (lf 95118293082253)) (lf 1026919682362613892) (lf 69823216607263) (lf 139103322218701)) (node (node (lf 97316511015053) (lf 141304358887647) (lf 97316511015053) (lf 97316511015053)) (lf 10994736881380318601226) (lf 119311039013061) (lf 15705358564))) (node (node (node (lf 1543577607) (lf 62129722662957) (lf 1543577607) (lf 1543577607)) (node (lf 119307280490633) (lf 3244331) (lf 119307280490633) (lf 119307280490633)) (lf 1499317) (lf 131405532684431)) (node (node (lf 1812062219) (lf 132507124760752) (lf 1812062219) (lf 1812062219)) (node (lf 423372451913842702) (lf 3252619) (lf 423372451913842702) (lf 423372451913842702)) (lf 136901614280857) (lf 66526963769429)) (node (node (lf 43431850270731) (lf 1121531563521802424) (lf 43431850270731) (lf 43431850270731)) (lf 100616656707719) (lf 42336097181701) (lf 12913288357932668993614)) (node (node (lf 7674638247921714299016) (lf 141304358969585) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 59926403915789) (lf 15772262603) (lf 134155788124324))) (node (node (node (lf 13355835527) (lf 69826572574823) (lf 13355835527) (lf 13355835527)) (node (lf 1270031589472165898) (lf 3260743) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 1482917) (lf 132505178595473)) (node (node (lf 13624500363) (lf 13724936101521842143284) (lf 13624500363) (lf 13624500363)) (node (lf 123705863954585) (lf 1376296) (lf 123705863954585) (lf 123705863954585)) (lf 1532075) (lf 136354476007576)) (node (node (lf 81605370723245044522893318) (lf 140204578791611) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 57727112224777) (lf 56630151012359) (lf 53332622934104)) (node (node (lf 10182981059645284720644) (lf 3227907) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1433647) (lf 486439342458880068) (lf 16577781959)))) (node (node (node (node (lf 1138821) (lf 108807456308923179341512744) (lf 1138821) (lf 1138821)) (node (lf 10256777044239291965446) (lf 3178773) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 131403384971407) (lf 52232104534087)) (node (node (lf 40134926016521) (lf 132507192058031) (lf 40134926016521) (lf 40134926016521)) (node (lf 414347110381682700) (lf 3211615) (lf 414347110381682700) (lf 414347110381682700)) (lf 12819292311) (lf 5973385237)) (node (node (lf 81000833945388945089052676) (lf 13798705064517816729654) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 10773348923201055662084) (lf 4228341807) (lf 68725718556749)) (node (node (lf 7600842271574581174410) (lf 69827243728991) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1400875) (lf 468422744657674308) (lf 8302034753247350751392))) (node (node (node (lf 10000343173) (lf 16040943787) (lf 10000343173) (lf 10000343173)) (node (lf 396330512580509704) (lf 3293467) (lf 396330512580509704) (lf 396330512580509704)) (lf 97318390276241) (lf 122609573945547)) (node (node (lf 92919001391241) (lf 62129789829224) (lf 92919001391241) (lf 92919001391241)) (node (lf 1302559) (lf 3244399) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 7986667591)) (node (node (lf 112710479093893) (lf 545000433077911608) (lf 112710479093893) (lf 112710479093893)) (lf 25841275035655) (lf 105015642808479) (lf 1135030266232406172)) (node (node (lf 97317584773263) (lf 140204578889919) (lf 97317584773263) (lf 97317584773263)) (lf 102815948431499) (lf 972888033719779464) (lf 7047258181))) (node (node (node (lf 2617368583) (lf 68726792429645) (lf 2617368583) (lf 2617368583)) (node (lf 6789122479188201341064) (lf 3162419) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 8781650092566125297806)) (node (node (lf 5033385995) (lf 2007157) (lf 5033385995) (lf 5033385995)) (node (lf 105014032031887) (lf 3162491) (lf 105014032031887) (lf 105014032031887)) (lf 1116994424628740248) (lf 66526426865689)) (node (node (lf 25840603766799) (lf 69827377979499) (lf 25840603766799) (lf 25840603766799)) (lf 1035927981531660455) (lf 11953940565911115702276) (lf 17114603743)) (node (node (lf 1220629) (lf 141304224751841) (lf 1220629) (lf 1220629)) (lf 59376648142860) (lf 129206509461643) (lf 7047274567))) (node (node (node (lf 7305658333200028598407) (lf 69826572574767) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 87421711769739) (lf 3293515) (lf 87421711769739) (lf 87421711769739)) (lf 16443154597) (lf 132506252353741)) (node (node (lf 24740152582155) (lf 139104664461493) (lf 24740152582155) (lf 24740152582155)) (node (lf 123705863938193) (lf 1671244) (lf 123705863938193) (lf 123705863938193)) (lf 12819325083) (lf 2056413)) (node (node (lf 87420906365063) (lf 68727732084845) (lf 87420906365063) (lf 87420906365063)) (lf 468396903785332744) (lf 12027736550504854511622) (lf 6510313560)) (node (node (lf 99516071190661) (lf 3293443) (lf 99516071190661) (lf 99516071190661)) (lf 61026049777679) (lf 3984911093423145517068) (lf 66528037642343)))) (node (node (node (node (lf 872488965) (lf 8255283307) (lf 872488965) (lf 872488965)) (node (lf 100615985488007) (lf 3293461) (lf 100615985488007) (lf 100615985488007)) (lf 7010555477762724118670) (lf 61028197556239)) (node (node (lf 84122371432583) (lf 140203773485263) (lf 84122371432583) (lf 84122371432583)) (node (lf 88521223397517) (lf 3162467) (lf 88521223397517) (lf 88521223397517)) (lf 16577388695) (lf 7852433477)) (node (node (lf 95117487743115) (lf 136905775440055) (lf 95117487743115) (lf 95117487743115)) (lf 95119098552453) (lf 4228309023) (lf 12839366271999003951132)) (node (node (lf 9346855575561) (lf 572024230805094494) (lf 9346855575561) (lf 9346855575561)) (lf 32438613270539) (lf 468422744657674248) (lf 9445746396616225063072))) (node (node (node (lf 11074117765) (lf 68727060930667) (lf 11074117765) (lf 11074117765)) (node (lf 88520954929301) (lf 3260709) (lf 88520954929301) (lf 88520954929301)) (lf 797232803100295312) (lf 131405666967695)) (node (node (lf 6198790635083801870468) (lf 7584202856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34636696870927) (lf 3178869) (lf 34636696870927) (lf 34636696870927)) (lf 8120639529) (lf 1777753)) (node (node (lf 7526974222789667537028) (lf 136905775325369) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 30239724199943) (lf 860289795624386718) (lf 53332690001951)) (node (node (lf 97317584773261) (lf 9445881521099734106302) (lf 97317584773261) (lf 97317584773261)) (lf 129205167055019) (lf 58829174317131) (lf 7315693605))) (node (node (node (lf 4765048839) (lf 110016824881924623630630988) (lf 4765048839) (lf 4765048839)) (node (lf 7969822190145161576584) (lf 3309875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557072917) (lf 123709085573325)) (node (node (lf 10403029131) (lf 66528306045013) (lf 10403029131) (lf 10403029131)) (node (lf 8191210140627843104918) (lf 3244411) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341803) (lf 66526426767385)) (node (node (lf 43432789794827) (lf 1702428837122228282) (lf 43432789794827) (lf 43432789794827)) (lf 1384489) (lf 125907840311429) (lf 140202833862815)) (node (node (lf 29138736029701) (lf 1157564759124410592) (lf 29138736029701) (lf 29138736029701)) (lf 97318390292621) (lf 59928551710789) (lf 7449927719))) (node (node (node (lf 40133315338247) (lf 61030076637231) (lf 40133315338247) (lf 40133315338247)) (node (lf 10537361547) (lf 3227987) (lf 10537361547) (lf 10537361547)) (lf 3825655847) (lf 123709085524113)) (node (node (lf 42334217674763) (lf 2023543) (lf 42334217674763) (lf 42334217674763)) (node (lf 1008894837821505680) (lf 2031736) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16980074669) (lf 1826971)) (node (node (lf 113810124972175) (lf 563017031416119388) (lf 113810124972175) (lf 113810124972175)) (lf 101716168335525) (lf 113263121064070) (lf 141302345490641)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (lf 495430047025676302) (lf 121509793849541) (lf 66527500754985)))) (node (node (node (node (lf 1409392645) (lf 7449960523) (lf 1409392645) (lf 1409392645)) (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (lf 8781505959783715618958) (lf 61029271330831)) (node (node (lf 110511187370119) (lf 140203773452463) (lf 110511187370119) (lf 110511187370119)) (node (lf 10537361549) (lf 3309923) (lf 10537361549) (lf 10537361549)) (lf 3825655833) (lf 6376071255)) (node (node (lf 112711552835723) (lf 139654554501302) (lf 112711552835723) (lf 112711552835723)) (lf 125905424130181) (lf 8523341855) (lf 15101304989)) (node (node (lf 1140965388) (lf 572022031244836926) (lf 1140965388) (lf 1140965388)) (lf 58827026554891) (lf 110514274869385) (lf 194620672491620))) (node (node (node (lf 13221798021) (lf 68726792478765) (lf 13221798021) (lf 13221798021)) (node (lf 101715094462601) (lf 3260711) (lf 101715094462601) (lf 101715094462601)) (lf 450613) (lf 131406606491851)) (node (node (lf 1006739467) (lf 132507191877809) (lf 1006739467) (lf 1006739467)) (node (lf 279240221072211982) (lf 3309941) (lf 279240221072211982) (lf 279240221072211982)) (lf 136901614297257) (lf 66526426882121)) (node (node (lf 7527046286980976582788) (lf 141303956054201) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 10847144912193109417990) (lf 1144019320927797406) (lf 69825364418639)) (node (node (lf 114909770817673) (lf 9408965512754617893054) (lf 114909770817673) (lf 114909770817673)) (lf 1417261) (lf 1486246156383641610) (lf 4280131071041755185188))) (node (node (node (lf 11208302727) (lf 1957999) (lf 11208302727) (lf 11208302727)) (node (lf 32437673631771) (lf 3260741) (lf 32437673631771) (lf 32437673631771)) (lf 1515701) (lf 132505178595529)) (node (node (lf 11476787339) (lf 68727329169461) (lf 11476787339) (lf 11476787339)) (node (lf 88521357631641) (lf 1179664) (lf 88521357631641) (lf 88521357631641)) (lf 8254873643) (lf 123709622395033)) (node (node (lf 43433863536647) (lf 140204713140411) (lf 43433863536647) (lf 43433863536647)) (lf 57728185999399) (lf 1630279) (lf 140202699514015)) (node (node (lf 46731190509573) (lf 3162371) (lf 46731190509573) (lf 46731190509573)) (lf 11879686309) (lf 59929625468997) (lf 4353927054535982366758))) (node (node (node (lf 13745036271621) (lf 69826438094895) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550660251) (lf 3178841) (lf 12550660251) (lf 12550660251)) (lf 7986405415) (lf 8265082710607389065360)) (node (node (lf 24740957921293) (lf 66528440279127) (lf 24740957921293) (lf 24740957921293)) (lf 29140078370853) (lf 16980025501) (lf 1126021967398912154)) (node (node (lf 113811198697611) (lf 68727262249052) (lf 113811198697611) (lf 113811198697611)) (lf 101716705222821) (lf 48933166964805) (lf 123709890961569)) (node (node (lf 30238247673863) (lf 3178765) (lf 30238247673863) (lf 30238247673863)) (lf 105015240155303) (lf 121509793800333) (lf 62129454227497))))) (node (node (node (node (node (lf 90119) (lf 66528037642281) (lf 90119) (lf 90119)) (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (lf 105015105904807) (lf 990904631520952460)) (node (node (lf 40134925950981) (lf 132507192090799) (lf 40134925950981) (lf 40134925950981)) (node (lf 51129237069837) (lf 3244381) (lf 51129237069837) (lf 51129237069837)) (lf 12416639127) (lf 6241853525)) (node (node (lf 42334217674757) (lf 65427854778423) (lf 42334217674757) (lf 42334217674757)) (lf 55528894341157) (lf 138550948757660) (lf 68725987057741)) (node (node (lf 6420178585566483398790) (lf 1153060609606975708) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 828755251310133384) (lf 48933166948361) (lf 141302345441441))) (node (node (node (lf 4630814725) (lf 4501501009324950503466) (lf 4630814725) (lf 4630814725)) (node (lf 48929945329673) (lf 3195163) (lf 48929945329673) (lf 48929945329673)) (lf 97318524493969) (lf 495447641359433742)) (node (node (lf 92919001325701) (lf 8855513644349823500462) (lf 92919001325701) (lf 92919001325701)) (node (lf 10537312397) (lf 3178861) (lf 10537312397) (lf 10537312397)) (lf 3825639465) (lf 6376054855)) (node (node (lf 112710479126669) (lf 545000433883349080) (lf 112710479126669) (lf 112710479126669)) (lf 1026919682631049348) (lf 105015911243935) (lf 123709890863261)) (node (node (lf 88520417992841) (lf 141304358887615) (lf 88520417992841) (lf 88520417992841)) (lf 102816082665643) (lf 119310502109321) (lf 1876069))) (node (node (node (lf 2617319431) (lf 68727060930637) (lf 2617319431) (lf 2617319431)) (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (lf 1532085) (lf 8781650092566125297862)) (node (node (lf 2885804043) (lf 1153054011731607728) (lf 2885804043) (lf 2885804043)) (node (lf 88521357582479) (lf 3277175) (lf 88521357582479) (lf 88521357582479)) (lf 136901614182553) (lf 53332287332377)) (node (node (lf 17043571204103) (lf 1153058410315055288) (lf 17043571204103) (lf 17043571204103)) (lf 127005875314855) (lf 46734143692805) (lf 12913153249393488019486)) (node (node (lf 7674638256168252850316) (lf 141304358969569) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 24741830492172) (lf 13758980235) (lf 1892455))) (node (node (node (lf 11208417415) (lf 62129856897103) (lf 11208417415) (lf 11208417415)) (node (lf 1270046982769180699) (lf 3293511) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1482901) (lf 123709085556937)) (node (node (lf 7453250302387237781643) (lf 139104933028069) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863954577) (lf 1409068) (lf 123705863954577) (lf 123705863954577)) (lf 1532059) (lf 136354006106264)) (node (node (lf 87420906365067) (lf 17114816699) (lf 87420906365067) (lf 87420906365067)) (lf 57728185999369) (lf 12027736550504854519879) (lf 53332622934104)) (node (node (lf 10182981059645553156100) (lf 3252619) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 25841409253391) (lf 414373501882368012) (lf 16577781927)))) (node (node (node (node (lf 1138823) (lf 108807751456828358694338600) (lf 1138823) (lf 1138823)) (node (lf 87421443301511) (lf 3195157) (lf 87421443301511) (lf 87421443301511)) (lf 105015105872015) (lf 61028197556295)) (node (node (lf 40134926082057) (lf 140203907735759) (lf 40134926082057) (lf 40134926082057)) (node (lf 50579481247764) (lf 3244383) (lf 50579481247764) (lf 50579481247764)) (lf 16577454263) (lf 6241820741)) (node (node (lf 81000834017446539126980612) (lf 13798732086115580952630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 10773348927599102173188) (lf 4228341791) (lf 51132995575837)) (node (node (lf 7600842271574581174406) (lf 69827243663455) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 32438747504683) (lf 396356904081195016) (lf 9445746397716005191840))) (node (node (node (lf 11074084997) (lf 16846250155) (lf 11074084997) (lf 11074084997)) (node (lf 396347555212083220) (lf 3326235) (lf 396347555212083220) (lf 396347555212083220)) (lf 132503030833321) (lf 114912858300559)) (node (node (lf 110511187435657) (lf 62129789829224) (lf 110511187435657) (lf 110511187435657)) (node (lf 17044242358287) (lf 3260783) (lf 17044242358287) (lf 17044242358287)) (lf 66524279119913) (lf 5839052823)) (node (node (lf 112711552835717) (lf 544999333566283832) (lf 112711552835717) (lf 112711552835717)) (lf 56628003282983) (lf 140200551833775) (lf 1826911)) (node (node (lf 114910844559503) (lf 140204310388959) (lf 114910844559503) (lf 114910844559503)) (lf 129205167038635) (lf 972891882211819656) (lf 7047258149))) (node (node (node (lf 4764852231) (lf 68726792429613) (lf 4764852231) (lf 4764852231)) (node (lf 7969714099905612644488) (lf 3195187) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639461) (lf 8781650092566125265038)) (node (node (lf 5033517067) (lf 68727597867109) (lf 5033517067) (lf 5033517067)) (node (lf 105014031999119) (lf 3187075) (lf 105014031999119) (lf 105014031999119)) (lf 1116994424628641944) (lf 66526963769417)) (node (node (lf 43432789811215) (lf 69827377979451) (lf 43432789811215) (lf 43432789811215)) (lf 1035923583082487942) (lf 125907840344261) (lf 15101321375)) (node (node (lf 15944596496389) (lf 141304224686305) (lf 15944596496389) (lf 15944596496389)) (lf 59376648093708) (lf 1053955576194228362) (lf 7047274535))) (node (node (node (lf 1122313) (lf 62129856700463) (lf 1122313) (lf 1122313)) (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 16443154581) (lf 123709085556881)) (node (node (lf 42332338626571) (lf 138555110105268) (lf 42332338626571) (lf 42332338626571)) (node (lf 123705863905425) (lf 1687630) (lf 123705863905425) (lf 123705863905425)) (lf 16845889723) (lf 1810587)) (node (node (lf 96216999387271) (lf 68727732084829) (lf 96216999387271) (lf 96216999387271)) (lf 468405150323884040) (lf 127007486189767) (lf 123710025179345)) (node (node (lf 98966516727957) (lf 3318163) (lf 98966516727957) (lf 98966516727957)) (lf 279249018239107086) (lf 486439342458830860) (lf 62129454243913)))) (node (node (node (node (lf 1409359877) (lf 7315742795) (lf 1409359877) (lf 1409359877)) (node (lf 100066162573463) (lf 3326229) (lf 100066162573463) (lf 100066162573463)) (lf 8781505959783715651750) (lf 61029271330887)) (node (node (lf 92918464454791) (lf 140203773485231) (lf 92918464454791) (lf 92918464454791)) (node (lf 10805813403) (lf 3195235) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651826838) (lf 5704818709)) (node (node (lf 112709673787531) (lf 140204310323383) (lf 112709673787531) (lf 112709673787531)) (lf 125905692598437) (lf 8523341879) (lf 12839492372788570325020)) (node (node (lf 9346788458504) (lf 572024230805094462) (lf 9346788458504) (lf 9346788458504)) (lf 58827831877675) (lf 468422744657657864) (lf 843877))) (node (node (node (lf 13221601413) (lf 62129722712141) (lf 13221601413) (lf 13221601413)) (node (lf 84122774184073) (lf 3309861) (lf 84122774184073) (lf 84122774184073)) (lf 1080961229026328744) (lf 122609439695047)) (node (node (lf 7379382255801213173892) (lf 7584186472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 52228882915343) (lf 3195253) (lf 52228882915343) (lf 52228882915343)) (lf 8120639513) (lf 53332287348809)) (node (node (lf 7527046280383705464964) (lf 141303956283609) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 56628540203047) (lf 1144019321196298414) (lf 69825498701903)) (node (node (lf 114909770817677) (lf 9445881521099733975230) (lf 114909770817677) (lf 114909770817677)) (lf 837765199746654346) (lf 43435877294091) (lf 7852564549))) (node (node (node (lf 2582715319200744800263) (lf 110016824881924623630630956) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 7969822190145161560200) (lf 3326259) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852171301) (lf 132505178595533)) (node (node (lf 11476770955) (lf 66528306044981) (lf 11476770955) (lf 11476770955)) (node (lf 8191210140627843104910) (lf 3277179) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341787) (lf 103971162662587912732344344)) (node (node (lf 43433863536651) (lf 1702429936633856058) (lf 43433863536651) (lf 43433863536651)) (lf 22542605918217) (lf 112163609419908) (lf 17114587343)) (node (node (lf 46730922074117) (lf 1157564759124345056) (lf 46730922074117) (lf 46730922074117)) (lf 11611234469) (lf 59929625469003) (lf 7986798663))) (node (node (node (lf 22541666164743) (lf 69826438291535) (lf 22541666164743) (lf 22541666164743)) (node (lf 12550643867) (lf 3277139) (lf 12550643867) (lf 12550643867)) (lf 3825655831) (lf 132505178546321)) (node (node (lf 15944059559941) (lf 69827109511271) (lf 15944059559941) (lf 15944059559941)) (node (lf 1008894837821472912) (lf 2064508) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16980074653) (lf 2056395)) (node (node (lf 113811198713999) (lf 68727664967788) (lf 113811198713999) (lf 113811198713999)) (lf 92919941079177) (lf 126457260597382) (lf 141302345490593)) (node (node (lf 17044108140551) (lf 3211529) (lf 17044108140551) (lf 17044108140551)) (lf 495430047025643534) (lf 112713566560397) (lf 57731273269289)))) (node (node (node (node (lf 2483134469) (lf 7449960491) (lf 2483134469) (lf 2483134469)) (node (lf 13745439023113) (lf 3277079) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959233624260750) (lf 495447641359466566)) (node (node (lf 110512261111943) (lf 131407143362735) (lf 110512261111943) (lf 110512261111943)) (node (lf 14832345243) (lf 3342691) (lf 14832345243) (lf 14832345243)) (lf 8120639543) (lf 5973401671)) (node (node (lf 86321394720901) (lf 2039929) (lf 86321394720901) (lf 86321394720901)) (lf 125905692565637) (lf 34638576082975) (lf 16980353229)) (node (node (lf 1140965384) (lf 141304358985919) (lf 1140965384) (lf 1140965384)) (lf 10994520702001000833034) (lf 119311039013063) (lf 1892581))) (node (node (node (lf 7231862348606289805445) (lf 59930564993069) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119307280507017) (lf 3309863) (lf 119307280507017) (lf 119307280507017)) (lf 483381) (lf 131405532717199)) (node (node (lf 1812045835) (lf 141303419117745) (lf 1812045835) (lf 1812045835)) (node (lf 423355409148067854) (lf 3342709) (lf 423355409148067854) (lf 423355409148067854)) (lf 136901614297241) (lf 48934106505241)) (node (node (lf 1171471) (lf 1153058410315284696) (lf 1171471) (lf 1171471)) (lf 100617059377319) (lf 1613893) (lf 52232641437727)) (node (node (lf 114910844559497) (lf 141304359002361) (lf 114910844559497) (lf 114910844559497)) (lf 24741897609229) (lf 13893214411) (lf 16443547845))) (node (node (node (lf 13355786375) (lf 69826572574827) (lf 13355786375) (lf 13355786375)) (node (lf 32437539397643) (lf 3293509) (lf 32437539397643) (lf 32437539397643)) (lf 12416622757) (lf 114912858284177)) (node (node (lf 13624270987) (lf 13724936103172250566708) (lf 13624270987) (lf 13624270987)) (node (lf 88521357631633) (lf 1245208) (lf 88521357631633) (lf 88521357631633)) (lf 8254873627) (lf 136904298930329)) (node (node (lf 43433863667727) (lf 16980599019) (lf 43433863667727) (lf 43433863667727)) (lf 57727112241161) (lf 47834058006599) (lf 1843297)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 11879686285) (lf 51132458639373) (lf 16577847527))) (node (node (node (lf 22541129293829) (lf 110621361578709332567834702) (lf 22541129293829) (lf 22541129293829)) (node (lf 12550627467) (lf 3211609) (lf 12550627467) (lf 12550627467)) (lf 7986405399) (lf 8855378520966094717072)) (node (node (lf 42333143965709) (lf 66528440148023) (lf 42333143965709) (lf 42333143965709)) (lf 24741763391493) (lf 16979959965) (lf 1810525)) (node (node (lf 96217938911367) (lf 16980599029) (lf 96217938911367) (lf 96217938911367)) (lf 101716168319113) (lf 40136939708425) (lf 123709890896033)) (node (node (lf 47830433718279) (lf 3244301) (lf 47830433718279) (lf 47830433718279)) (lf 97318524477583) (lf 990906280989769924) (lf 66527500738633))))) (node (node (node (node (node (lf 141837671120900) (lf 62129453998121) (lf 141837671120900) (lf 141837671120900)) (node (lf 10256632915856673923078) (lf 3293455) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 96218744414351) (lf 990906280989720716)) (node (node (lf 22541666230281) (lf 140203907735783) (lf 22541666230281) (lf 22541666230281)) (node (lf 51129237020685) (lf 3277149) (lf 51129237020685) (lf 51129237020685)) (lf 16577405111) (lf 5973385285)) (node (node (lf 42334217805837) (lf 13798732086666477748278) (lf 42334217805837) (lf 42334217805837)) (lf 55528357404677) (lf 138550546104476) (lf 53332555702301)) (node (node (lf 7600770206283894702214) (lf 2089087) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 828759099802173576) (lf 57729259970569) (lf 141302345375905))) (node (node (node (lf 2508919334607006007301) (lf 16846282987) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 48932092846101) (lf 3244315) (lf 48932092846101) (lf 48932092846101)) (lf 132503030849705) (lf 4058707078016750108686)) (node (node (lf 110511187370117) (lf 9372022478413690945710) (lf 110511187370117) (lf 110511187370117)) (node (lf 14832345237) (lf 3244397) (lf 14832345237) (lf 14832345237)) (lf 3825639449) (lf 7986733143)) (node (node (lf 112711552868493) (lf 545000433883349048) (lf 112711552868493) (lf 112711552868493)) (lf 1368103) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 97316511015049) (lf 141304358756543) (lf 97316511015049) (lf 97316511015049)) (lf 96218878664843) (lf 972891882211819716) (lf 7315726437))) (node (node (node (lf 4764803079) (lf 68727060930605) (lf 4764803079) (lf 4764803079)) (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (lf 1532087) (lf 8191291231262545068174)) (node (node (lf 5033287691) (lf 1153054011731607728) (lf 5033287691) (lf 5033287691)) (node (lf 87421577519247) (lf 3309943) (lf 87421577519247) (lf 87421577519247)) (lf 833265998702641304) (lf 66526426865737)) (node (node (lf 25839664226311) (lf 1153058410180837560) (lf 25839664226311) (lf 25839664226311)) (lf 127004935774343) (lf 11953868503918762827780) (lf 12913288357382309134366)) (node (node (lf 7674638256168252850312) (lf 141304358904033) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 59376648142884) (lf 15772278987) (lf 7449944167))) (node (node (node (lf 13355901063) (lf 62129856897071) (lf 13355901063) (lf 13355901063)) (node (lf 1270046982634954762) (lf 3342663) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 2007221) (lf 132505178579145)) (node (node (lf 1155085) (lf 139104933028021) (lf 1155085) (lf 1155085)) (node (lf 88521223381137) (lf 1425454) (lf 88521223381137) (lf 88521223381137)) (lf 2056379) (lf 1827037)) (node (node (lf 96216999387275) (lf 1144052860663447738) (lf 96216999387275) (lf 96216999387275)) (lf 252224121671548936) (lf 12027736546106405347334) (lf 6510329948)) (node (node (lf 86321931657349) (lf 3260675) (lf 86321931657349) (lf 86321931657349)) (lf 61026049810471) (lf 486431095920295948) (lf 15503777959)))) (node (node (node (node (lf 9262121092) (lf 1925227) (lf 9262121092) (lf 9262121092)) (node (lf 100615985504407) (lf 3227925) (lf 100615985504407) (lf 100615985504407)) (lf 131404458746023) (lf 61029271330891)) (node (node (lf 79791760605864921497911300) (lf 140203907735727) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 50579481247756) (lf 3293535) (lf 50579481247756) (lf 50579481247756)) (lf 12282290327) (lf 7852499029)) (node (node (lf 81000834017453136196747268) (lf 140204444672231) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 10773348927599370608644) (lf 8523341883) (lf 68725718556701)) (node (node (lf 7600842271574514024582) (lf 69827243532351) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 25841543503883) (lf 468414498119122952) (lf 9445746397716005126304))) (node (node (node (lf 13221568645) (lf 15772246187) (lf 13221568645) (lf 13221568645)) (node (lf 396347555212083208) (lf 3178789) (lf 396347555212083208) (lf 396347555212083208)) (lf 132503030833297) (lf 131405666967751)) (node (node (lf 110512261177481) (lf 62129789829224) (lf 110512261177481) (lf 110512261177481)) (node (lf 34636696870935) (lf 3285391) (lf 34636696870935) (lf 34636696870935)) (lf 66524279119897) (lf 7986667543)) (node (node (lf 112711552966797) (lf 136905775554777) (lf 112711552966797) (lf 112711552966797)) (lf 30239321546759) (lf 140200551833759) (lf 53332690001999)) (node (node (lf 88520417976457) (lf 140204310388927) (lf 88520417976457) (lf 88520417976457)) (lf 129204227498123) (lf 972891882211803272) (lf 7852630117))) (node (node (node (lf 2617434119) (lf 59930162339885) (lf 2617434119) (lf 2617434119)) (node (lf 7969822190145161576596) (lf 3227955) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639445) (lf 8781650092016033906830)) (node (node (lf 2730307288387953983499) (lf 68727597867093) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 7010483411371519295630) (lf 3195259) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1116994424494424216) (lf 53332287234073)) (node (node (lf 43433863553039) (lf 68727732002875) (lf 43433863553039) (lf 43433863553039)) (lf 1035927981128999046) (lf 112713432342661) (lf 140202833862863)) (node (node (lf 29139004497941) (lf 141303956250849) (lf 29139004497941) (lf 29139004497941)) (lf 97318390292645) (lf 1679437) (lf 7986864231))) (node (node (node (lf 13745036271623) (lf 69826438324303) (lf 13745036271623) (lf 13745036271623)) (node (lf 10671595675) (lf 3162451) (lf 10671595675) (lf 10671595675)) (lf 1499191) (lf 132505178579089)) (node (node (lf 24740957888523) (lf 136355885383860) (lf 24740957888523) (lf 24740957888523)) (node (lf 725166411895472272) (lf 1835104) (lf 725166411895472272) (lf 725166411895472272)) (lf 12550758555) (lf 1827019)) (node (node (lf 113809185431687) (lf 68727732019293) (lf 113809185431687) (lf 113809185431687)) (lf 468405150323867656) (lf 113812943986823) (lf 141302345490649)) (node (node (lf 98966248267908) (lf 3326211) (lf 98966248267908) (lf 98966248267908)) (lf 495430047025676326) (lf 114912724082885) (lf 62129454243881)))) (node (node (node (node (lf 2483101701) (lf 7315742763) (lf 2483101701) (lf 2483101701)) (node (lf 100065759912070) (lf 3162391) (lf 100065759912070) (lf 100065759912070)) (lf 8781442908838841073806) (lf 52232104501263)) (node (node (lf 110510650499207) (lf 131407411798191) (lf 110510650499207) (lf 110510650499207)) (node (lf 86322065875085) (lf 3228003) (lf 86322065875085) (lf 86322065875085)) (lf 1515577) (lf 7852433429)) (node (node (lf 95118293049483) (lf 139654621749478) (lf 95118293049483) (lf 95118293049483)) (lf 99517145063557) (lf 4228243487) (lf 15101305037)) (node (node (lf 9346788458504) (lf 572024230804963390) (lf 9346788458504) (lf 9346788458504)) (lf 58826892337163) (lf 114912455614661) (lf 876645))) (node (node (node (lf 11074183301) (lf 62129722712109) (lf 11074183301) (lf 11074183301)) (node (lf 101715094462613) (lf 3326245) (lf 101715094462613) (lf 101715094462613)) (lf 1080961229026328720) (lf 131405532717255)) (node (node (lf 7379454317793297612932) (lf 141303419363537) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52231030431771) (lf 3228021) (lf 52231030431771) (lf 52231030431771)) (lf 66524279021593) (lf 66526963769431)) (node (node (lf 7527046286980976582794) (lf 141303956283577) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 56628003266567) (lf 1144019321196298398) (lf 53332689936415)) (node (node (lf 114910844559501) (lf 9445881521099197104318) (lf 114910844559501) (lf 114910844559501)) (lf 1053944578930204810) (lf 1486230763086635018) (lf 7852564517))) (node (node (node (lf 9597689991) (lf 110016382146554406048989228) (lf 9597689991) (lf 9597689991)) (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 7852171285) (lf 114912858316945)) (node (node (lf 13624254603) (lf 66528305913909) (lf 13624254603) (lf 13624254603)) (node (lf 8191210140627843072142) (lf 3309947) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8254906427) (lf 103972048106303450790821912)) (node (node (lf 25840603750407) (lf 140204713140459) (lf 25840603750407) (lf 25840603750407)) (lf 57727112241189) (lf 125357748953220) (lf 14966972575)) (node (node (lf 46732801155093) (lf 1157564758855909600) (lf 46732801155093) (lf 46732801155093)) (lf 95119232770189) (lf 51132458688525) (lf 7986798631))) (node (node (node (lf 40133852209159) (lf 69826438291503) (lf 40133852209159) (lf 40133852209159)) (node (lf 102815008776331) (lf 3293523) (lf 102815008776331) (lf 102815008776331)) (lf 7986421815) (lf 132506252353681)) (node (node (lf 24740152582149) (lf 69827109511255) (lf 24740152582149) (lf 24740152582149)) (node (lf 1008894837687255184) (lf 2080894) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12148121757) (lf 1663131)) (node (node (lf 96217938911371) (lf 68727664967772) (lf 96217938911371) (lf 96217938911371)) (lf 101716705222823) (lf 126457663250566) (lf 123709890961617)) (node (node (lf 30238650343447) (lf 3293449) (lf 30238650343447) (lf 30238650343447)) (lf 97318524510375) (lf 121509793849485) (lf 66528037642341)))) (node (node (node (node (lf 4630618117) (lf 8255266891) (lf 4630618117) (lf 4630618117)) (node (lf 31337759301653) (lf 3293463) (lf 31337759301653) (lf 31337759301653)) (lf 97318524526761) (lf 423381800648753166)) (node (node (lf 84122371432581) (lf 140203773255855) (lf 84122371432581) (lf 84122371432581)) (node (lf 10805813397) (lf 3178857) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 7986683991)) (node (node (lf 95117487743109) (lf 66528440393833) (lf 95117487743109) (lf 95117487743109)) (lf 125906229436549) (lf 69823216705583) (lf 14832738461)) (node (node (lf 1140949000) (lf 141304358953183) (lf 1140949000) (lf 1140949000)) (lf 10994736874783114616842) (lf 114912455614601) (lf 1925349))) (node (node (node (lf 1105927) (lf 68727060930661) (lf 1105927) (lf 1105927)) (node (lf 119309428007063) (lf 3326247) (lf 119309428007063) (lf 119309428007063)) (lf 483383) (lf 131406606491847)) (node (node (lf 2885787659) (lf 140753663541456) (lf 2885787659) (lf 2885787659)) (node (lf 423372451913875478) (lf 3211639) (lf 423372451913875478) (lf 423372451913875478)) (lf 101716973658265) (lf 66526426882073)) (node (node (lf 17043571204107) (lf 1153058410315284664) (lf 17043571204107) (lf 17043571204107)) (lf 96218610196615) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 6493974569610265067656) (lf 141304359002353) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 59926403964965) (lf 129206509478091) (lf 16443547813))) (node (node (node (lf 10134610055) (lf 62129856929871) (lf 10134610055) (lf 10134610055)) (node (lf 32437673615371) (lf 3342661) (lf 32437673615371) (lf 32437673615371)) (lf 12416622741) (lf 132506252353743)) (node (node (lf 11476885643) (lf 13724936103172250435636) (lf 11476885643) (lf 11476885643)) (node (lf 123705863954589) (lf 1277980) (lf 123705863954589) (lf 123705863954589)) (lf 549473243359428634) (lf 136903761928345)) (node (node (lf 81605370651179753903570950) (lf 16980598971) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 31338833158153) (lf 56630151028807) (lf 53332690051161)) (node (node (lf 10182836931263069331460) (lf 3195139) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11611185293) (lf 59928551661581) (lf 16040911047))) (node (node (node (lf 40133315338245) (lf 110621361574202983892762670) (lf 40133315338245) (lf 40133315338245)) (node (lf 1286173) (lf 3277145) (lf 1286173) (lf 1286173)) (lf 4353710855362368028694) (lf 8855446076609906966672)) (node (node (lf 42334217707533) (lf 69826975162455) (lf 42334217707533) (lf 42334217707533)) (lf 55528357437477) (lf 102266662387868) (lf 53332555767885)) (node (node (lf 113810124955783) (lf 17249050869) (lf 113810124955783) (lf 113810124955783)) (lf 6789194545579406164104) (lf 57730333745223) (lf 141302345474209)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (lf 105015240155279) (lf 8117504253868195217548) (lf 66527500738601))))))
set_option maxRecDepth 524288 in
private def p700597 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb45e486fd17fd301619e8b2b12860e042468913062a0f543d1888508292ffe3b58225033a0ad43b34bc985022b7c0e580e704ae0aa45ff8bc88403144c10082c298071dac34581e118031a0c5058acd14dd2ffe5f68aef05022b7c0e580e704ae0aa408486fd01fe2b945ee8add03961dac3b386b3056a2fec5fec24d090a09525fdc06d03392fde44588850f452fd65668a22816302c45714bed97ea2fb2130c6c517ee10f41308bf9944e27945398bf297ef07945058a1313ba27b45118abb04c213745d74bf595de0a0456f81cb01ce095c15480bd04c6289c4f28a7317e22fce35c86c50d052fc637e8bef8ed62bba5f6c28115c204240e580e715be095c1548add17da2f2407f8ae50dce2f741078bee97db0a040e580e715be095c1548bc915de042456e8ae10396039c1408adf04ae0aa437e80ff15ca2fb45ee4bef89020b4a5f6c20f049e2fae359876a977f251457949c393ba29bc34141098396039c1408adf04ae0aa44e18443088e11bc0848bbe97d321244584be391021e8a5edc72d17c62bc2084c1cb01ce0a0456f825705521bf405e801b12d214041dd810913f627f44ee89e51446292c5078bda97cf02840074be589aa099a5edcbc517b311045e7c1e509ba1a5c4bb49c39386072c073828115be095c5c18bdd08b614042688ae515ea0aa437e80bd00362e944288bc98e3e2baa5d6c26708822e9e5138ac3149d2e965dc8ba712f5270e5e4828101ce2b6c05e801b175a072c56f825705522f745728b8315ea1bf438f8aeb10a22ee45ec8af1179e2ea457b89c315e625e44bd84dd119e2e925e7c1cb15be095c15486fd17062bd45778bdd15ca086c5e7871f15d621445dc8bd915e21bac3738be317a62f6a5f1c7390e6e2bdc576888d136d2f6e56f8b8315ea2f74572885117b62f86465897a97b7251c5ed4bdf95da22345784bcf84ae2b843738bce97bb13dc2788448979f0b4c16a816b042d2eb60e580e705022b7c12b8b8315ea0aa437e80bd00362eb4085810910a22ee45e74bd7849e095402c821897ab270c5794bc9803602f414081cb01ce2b7c12b82a90dfa2e0c57a8aef09c2112422584f715ca2f645788bd517920aac29b8bd713862f6e5e88af297b3211c4bc897b09ba2e9a5ebc1cb01ce0a0456f825709c2112427b8ae508962e0c57a82a90dfa02f400d8bad021621445e74bd58396039c1408adf04ae138422484f715ca119c2258aef17062bd456d82a90dfa02f400d8bc9055614dc29986e70dd21c7c5758851179e086c5e88af3128e1b845e9873715da05d432e889f0c952f4e359876497a31b443b54bcf83be282c4ee8a2304ce2f3626e8978979713741334bc98396039c1408adf04ae138422484f715ca112c5c18af505521bf405e801b0e3e098c5758a2310a2277450581e50d2e25ea5e3c94d04ce289c4f28a4f14e611040eb8682978b10f413340a381462ba25e1c9b515ed2f06396873505aa05cc5764bbf8e422bd25dec09f001d2eee24b84b31762092a5d6c9fd175a279421e8a0f03bd2ee622b897a976f265c4cc87cf12152ed638d82a8976712042244bb181562b8a5d7c97712f21ebc4704bad93f627745d5ca2304cd27fe4f489fe975325e44bd894d08ae2e9e34b8ba584ce07945d1ca23159a282a5d0c80711692e7e2a785ae973b121c24089b49737111422384c6973326d4499878c972f1d345cac7190f1d2e4e376878e9723047c0908ae510922baa5c7c74f113e05d4330864c96df216c4348b6f08312e36176825296ef149c5bb4b8792b22e1a58ac6730e4e0bac58a4b8b8ce61b642d64b8991ca2d745c3c74b136d2e163a786610f112e0e27d84f508912e061258adc96ff2dfc4728b7d127a2cac3b884e713692dfe5ae89b913661dc44be893c96fb239449f4b7b912a255c4d9476d8eda25644da4b79936226e44ad8b778a5a11225bac1cd03a22cda5b9c27305512dc62a1853f166f001c59b868296df05d45764b6d8e961e3a5b5c16d02ce003a5b4c13d02ea0b043a08aec96cf11045268a4f13c2279451c8a4316ce0fbc1f9833905721f5c4cd4b6787421e64410833913320ae41fa4b65810e2b8c5b1c42d11912d8621888c896bf24c41c44b5d912a226c3d14b5b911e231a5acc8cd12592d5e2d785ad0a9a153c3d18571001d2d562bb87490e321e225a9c03d001d2d460ba81c2969f227c20c4b4d925a24a43f5890c9697198c3b1873715d92d264628af0968f2a6c3cd4b45871a0fca5a1c70916462c5c5378acd15652d063a78788967f1ebc3db83cc967b001c4f689ea96770e341e24b398ed21dac39b870715da195c5754b3794ea2cd655789e6966726c457b4b31910a2b9a597c88f15ed2cb64a3894511ce244c2244b2b898212ec2244b29900624b2593c80512592c962e1860296471c0c3414b2185ca2b6a58fc7090ed52c763b587690e062c1a58dc7cf08fa1abc3418a7114ea27844f48abf1532243442e879a96331b6436e8ae915ba02341184b178d1e238a58ac6d913961e4a589c113074e0f82588c5bf0c052c3e2498918961b200c366892496170d14188844886832b8c1a08ae6961317040074b078e5e1a0a582c49709660e161c28ae29607200c366858a960319a42a6860695ff217c432879a95fb212445a4afb925a249423b890c95f316542c580470ad5) (ReplayFast.packedGroup 6 0x273c57889c515ee272c57a828115be02f412b801b0396039c15486fd0e4a2bac4228ba89883139c27089b298572c445764bd980de08ba159cbb518be2b8462d8c5702120a0456f80e705460acc57b851b17b22bcc25a8c5318822bd427e8ae501fe2bac0ce8089043a2ba416186650e8230aa631c8bf15e1310662b8c5b18be2b845ec8af3096a3104629c0bd003605141568193000e08bc4f386bf0d9627a4607ca750d052f6662f8ae105662bdc28d828115be2ed41518c5b18ae04246078c0d18a62bd427e8ae501fe2bac0ce8089043a2ba416186d90cca2f62629cc5718b6317c5708c0f181a31060ce8261850202f400d806f18820982606c281017a006c0a282ad0326001c11789db13c61a2c6064c0f923a317c57082b315ee146c1408c5b18ae02f400d849b094e088c0ce8bad09ba051415a8007132e26644ed89df0f9e27744f08a0b157e0794340890a96ff087c28d82c318c61cfc5a0c691181e1a0a338cc57050202f400d8145000e30bc63142b38502317c5708c5b18ae02f400d867109aa0acc0ce806f187119c662b828115be19c457a84fd15ca03fc5758b8308de13ec4c38bb50546317c5708c5b021202f400d80e718a62bc45bf8af3096a2d040ce806f044a001c4ed89df13c627744f089e514162afc5138267087a0794340869716992dfe05e82810212315c62d8c5f15c22b7c5da82a30ce22bd45c184fd15ca03fc57584f512222dfc5a0819d010e02245718ae916561b644a24b41829a064c576865316812dfe56f8b83122211bc27d84a7043e12c45d68ae309b22dfc573814b07e60b0c42d872d12b226c25bfcb7716fd314e237866b0c0e31ac5798c5301122ba42a6895911de2612629c4b5130e2d045e68c0918a624a4117892d03ea1f24003890d13be2b4455f4c6b8cd62444639874b0f121b646354c73829605345738aed111e1d3c5bc467198be2b8462b80bd00360a043388c2f000e051462d8c7180de06725e6c1f905862e9634d822e8ce3316c33884b5179a2bca338c98718be2b8414080bd18e20a0456f8bb50546317c5708c5b18ae042405e801b174a19c4575826118e6194c6308aec98e731cc5a0c2ad029a2d041174c7383fa314e3598c5317b31cb43c441fd845e0ac40fe4261850202f400d806f000e276c4f189dd13ca282c513826104cd19c61408adf176a0a8c62f8ae118b6315c08480bd003603fc4228ae515e22f74237867117b12d0657686b3168131c626a8513175a115c637c97712f6204c4aa826718db2b5c633ca9114552f361408adf176a0a8c62f8ae118b6315c08480e7179a2bac63686530cca319a636c6030dde16f43c48aed0db20534635cae918d302240ce4ba592f213745d24c638936129c5d684dd186a09843408a15175e27c455e4bcd98ae0a0456f80bd01fe2b945ee846f18c62bc44228bb9179a2eb2631c28115be315c07f8ae517ba11bc5da82a318be2b8462d810918c619c6338865f18cf2ba45768c6581123182631c0ff15ca042414080bd00362f665b28c6115da1d3c3c486b317b131860a6819c976b04241408adf04ae072c0738bb498bf04241408adf04ae072c07382df176931763388ae898b704241408adf04ae072c0738c5995ba0ba45da4c5782120a0456f82570396039c56d82eb1769315627084489767116c2708bb298a708841614c51827a05740e2842915cd313e55f890a989b099c60ecc1d0d05312e571833d15cd31261b687a911c1223642d888d0c462bb2613cb8309f6309a623c32b07d9311624982169887278c0034c41985e001a61fc88f118130f62ca858d0f9615aa17ac81312a907f617a81fd13ba282c1308bad089e08bc61dc1f51873001c1338c119836278a5f2c88311121e8a5e7c8c915e12eae1338a2d93e228b217ac1f7058611c41174261887a2f3a0fec9db1756001c26a81f5028a0b0a084cc11032204245778281017a006c130821b05ea0aac5f2869103f909861408adf15de30441308af50212006c56e82db15c2300c34881e109fa283c57289e501fe30de542871497f313f45724be58ed62fe41314a23958629ca130c109182206445f2821b05ea0aac5778281017a006c130870103fb303c617868304c62fcc00381fd144601bc4ee8a0b186d09860848c1103222f9410d82f505562bbc14080bd003609843b54c3783ca113c11742618da2098261ac4dd181225da619c88f16ee1052618c3d507012f961408adf02122b7416d8ae1003602f46088aef18061c046078c2f03c21a0c0038a0b0e66051410189dd0586288c5f24c0398061ccc3b34c2f8d22276c60689e2985b2bac615caed185316f43014c2792222de2608c28115be2bbc0848adb05ce2b7416e8ae1017a006c6088691181e2fcc3418c258e661da2607c691181d304656f82e718222b72611c6cf0da22ba4579867513922322610c08d045d2f8e4438be2983f2fcc1338c1d94e6306e5618a26918f22344634c19896a12c45798ae313922d82565cacd1595305e33a8ae8982b292c2204c1395d219d44644c118ed61b145f98c0f94de29cc606c9dd13ca282c5138bc503c9302e362876a9813115c34b8c07980207925ecc19d028a0ab4003822f13b6279c22789dd13d2282c5288bd897ff13744bb4bed94222f2659a800682132bbc0e580e705022b7c12b82a90212)) (q (ReplayFast.packedGroup 6 0x2aca62cc5310eb60b5a601c2dd04952cd6382876a961f001c59a8a50950b0aa406c80df038a198c5768737057a0afc0ae8509165e26d620c8ae68d471e8c18a83e0849709ac15440ab8ce2300c3518adb15ba2bbc227801b19762b6c5778a8515c62c3c62c8add0156113c24b801b0396039c12a824b0d6626d262ccadd15c62bbc24b8cbe961f2b74227801b1976072c24b8add161e2b8405580e7049631640838ae5085606fc1c3805f191d3166227810900362b7c5c184fd08de2b940798c590d223232587c0ab01ce0b84658824b15be08345874cbf8156072c07382e11962095456f86b3196532d643688b2978302ac2128ca8936726cc57b4a8595ba2b6c227801b178232d45428cbb85ce32ea542cadd089e125c00d81cb01ce095412586b3197e26d65708cb912d2072c56f81df05522e0c50786f30df2124c24589e5136a2a1457b8bd90d221c5265fc1cb01ce32c465eccb315bd32de32b8cac996b126456e844f0212006c65a82e105ce2b8456f80f118b21a2c6594cb589322b7424b81090036072c073825504961acc6598adf055232c45c184fd15c2124c2458ae501e632da659c2870ed527ae4f58a9115352f0656d844f19662b740568ae9100e113c5e08adf09fa2bf45724cb395ba2b6c00d8bb501722f040ef810b1857283c56189fc9783006c65c48bf98562baa351caf118062b6c3388aef0d462bac33788bf16c32d8457148bf81ce19bc3018add089e125c00d81cb09662bcc5e088c9117e10a46598cb519772b7c65cc287191932d617382a90382092c070805f0c7a063a659c5c5176931066208af69783039c33786030b62072c17088bf10b6171437b86ef0b7a1bd45da8aed130a070412a824b027a0b3449789b515ee2f0431146a395e22b6c227849715de042400d8cb315c232d414380f1020e2b942178cbb19722b8c4608389165e0c44279844908de1a8a65ccadb15e2041c572842f01e2113c084801b197132ee2178add089e02ac5718cb99182232424c866315da1cdc6408b2f8a36145c5974cb599662b8456e844f092e2bbc084801b0396039c56f81df05ce0aa45058b8309fa27742378ae513b6292c079800708e232d412a824b0926122c65bc6b3089e1bcc37c89b515ee2f643488c58996b2b7408480e701562ed457180d9196e2b9c2148cb5038932de2208157071a311a65ac66315da1cdc0ac82c099672b74577801b0396039c6588adf050e041c572844f15ba10bc140867515d231e663c876a99630b84657c26f0551300e3388c0315dd32b61708cab82e60702654c2e1194b05c40df4c9380362bbc1438c92980732946014ca798ea2b8a140c2e105013296143801b1925328e3458c7698072bd456e8adb089e006c0e580e715be077c1738a0b141e0aa44ee89e5149629bc4fe826f15c211c400d8c03177b042400d87010e0a042c5de868288e311c4286844097e3107c20d8419067a0e9422446718ce22fc2650c3150f45327e0398c9d82920672597cb2f15cd326e32a8aec8e431c8456f4c998e6a266a64bc5950b261a542b08bec992b1b343b54c93889e3236646876a9907222c44287a3062a320c1c04c9180e6164c026819c97bb092c1078bdc991f123c10c4bf18036323c5f84bed97da078a635cc6b1415323e57786fd089e323634581e31416277453786830d361d9a645c2bb167204f40e24c89889214ac2094c878f36152c5498acd14b1321622089f114a9320e20483e099030afc1608049000e276c4ef89dd13c2282c50c81e30d02082263fc85b11652ef63998bbc98fb1a2c35b8c7698eb10c463a4c7b89a2112263cc68b0d6a31de60081e298eb19bc46446a38d461daa639c42f118d1a8e084801b0d16078c62c8a0b000a02ec4ee8a170d4531be08689fb800e27ec635cacd13b5317e345876498b3078c50589dd13b6292c53780070882143462c868298b71aa410446a385760b04351820898b31ccc10182be98af1ce43b34b0f820e2b9421581bf02ca2c3c1c44c53901e1e6a61ac86d185f201c459450790d222ca140c28101260722282c507088a14121d4c3a915cd30365668a9298131bf43b54be78c8e2bb25ecc7390ec92ef605d82c0976b024c5de4bad90d622c25d4c16b001d2c4604a8be6961f0c4c0074787929a25e2338c22717e10ace4da89b70fba2c3a140c1c5039205945de41fd900a22b2084c10905022b7c0738c570566316c5da82df0f0a1e1c3bf8ae103fa2bd427e89c115ca2bdc07f851b15d6180c338819d00da022410e8ae905861d045768b110b822d5a338c0e70c060534130c5bd15d907f61408adf0396095c0848bb505be2b8462d8c570ce22bcc5d480bd00362eb457b851b04c230345e68b41186a07f43658c4c975b0a0456f81cb04ae04245da82df15c2316c62b867115e62ea405e801b130e302426a82af0a262eb422b8c6f185e2d0400386bf17b130260e5825705022b7c0848c570ce22bcc5d48bb5181a261c16f8ae118b602f400d8261179a2d0461a8c0918dd30361408adf02122ed416f8ae118b6072c12b8c570ce22bcc6298ba981ce12d462c4b7f97ba2b92338c2b318ae04241408adf13962bd45d482e905be2b7457082610ce230340ce467185660a0456f81091752271457b82df15c20ba456e89cb15ea247405e801b0ce22dfa5d4c1090566) (ReplayFast.packedGroup 6 0x32ae2928caa99ef12f4261844899eb15742c7452b8a562b9a679c0a9013a003a2b9c05d0ae5105e20b8ae699e3251c5794cef939e12d45794ced8da608c220ec41d15cd29be0918a6e99d70c9c479849498770b0c61d82c09823304400349e39586278a674c8cd12f5338641488c294df19dc2178ce093d327a45374ce7841633963418a1919c72b4453849eb8f3627ac0034ce185d6071266fc72d0e821e2c16f8ae099bb053c0ce4cdb829a065a51fc46b064527c64f88a3e99b326644cd894b19af23dc47a8b4a99ab15746644cd3874a104a668c5170581108e2118af0849f093c12a8059199f00a40074ccd813202940074ccb849e2b723a8c2e30ea21e2a664c5b316971a0c3cd8b4b14e9330e4e7893c997701cc03f800699731d4c4db4cb390da22ba650c9b715ed324e428884b061d316e3ec87cd0b2530ae42883cc981b0ca429083f4960f0e3428f83f294df2a643cd4a4b952e1e6a50bc75115d9284e2ae862493db16d45b849dd864e1fa2338c1c50392059458844fd916222d44bd89790f8e20643d48c0c844f1ce428d82c0844706fc45e81c083bf026c053800e821727b450940ab8216089c27e8aef015619c46598223033a088c113844f0036039c05d8cbb0d22077a238c56b000e298456889de83bf2bac0f28a0b142227744f489db14de296c0038b07009a2bb46458cc2821713f457780ab089e006c0858cb915c2113c084801b03be282c4ee8a17149611c46498c2b000a316a615cc93089e006c0ef8a0b13ba292c23889db021230ac6508006992702ec0c98c2a8217039c0e5867115ba042c6498ade99872ba4614c6511851316e15d82c108ea316a32ac14b029a195261fc08b033923160a78ae7084630fa32acaed15ce195444884231189295652a868313e229e25eec89117b9294652884409983001c0b189df15a2280a652c1e5194a296a641c42d190532f62138c3e960f2c1c3b44c2b889e30ac227801b01f632f2615c01b021e30ac0ef4a0f9586283a65ec1df141627744ed8419000d32c657688858caa2c22351c42d074e221444586a2995f158402a4ca593d22842584c6070c0600bc5844c6b828e06725eec655118913f657780ab0212006c07e80ed01fe2b7c57284fd18d62f724dcc9b915ed2f765728adf089e125c0e58add03be282c4ee89db1496001c5ee8ae108e2051420c8ca180860aea5eec2db17b931ae1138b35128919d60858ae089fb02ac07f8ae501fa2b7c07686710036039c33a822709fa2bd459a8aee961f2c3c220467580da113c0ef8a0b13ba276c33a8006928b13f457a424b85b6092a33acadd15be072c0858ae1083305140ce410b85b632ba055c419015612c45718227043e2b6c3388aef01ce19d45758c6b15c22514576865716a22b9c6598adb15d6195c0854b51884a2d42635c227196632c25fcc85b10d22fc42988af69753195c0b981c293fb109465249e58cae27f233acaef0ce22b6c05589e5083219d457884b115c6089c10f821b0212039c5d48ae1128a2bb46358ae50856328413f82f1037e2fe40ba8ae699432b9427e8ade98d72b8422781090036041c0798ca1084a2b9c28b82bb0ed6055c348800718d60792650cae1092e04246508ae7020e2b7c66583869943125c28b884907120be41e382bb07d222c2647c84918eb21b44584ba995de072c0738c8f19792a160b28ba89193225c573467589622b8c57784311192198c576867515c225161138cc48ceb12c457184970862232433a8389070e089c57780e7128a32f4193843105ba06fc09e817102d62e0c573800f068a0c6c3d188c11102216c57b851907e925162588ae3096a2bcc63a8aeb0862086c24b81cb01ce00346018adf020e2b944608ca10fc20d4424886e1128927be00389f113dd106656d80ab09622b8c58882270ce22bbc073841915d633045708cc5150a2bb2660ccc115b5322e2c685930f56152a5a7c217059d2a1632b85c10c051066577867115b602ac4f28a8515e212c45718b110446089c10f821b0212039c6608ae1198a2bb40b48b4f04fe0a1c08382f117b22b9457b842b17f22b9c44f83a7083213e45bb4bf98a2e322a5a7cadb162205a40578ae90212072c0738adf17f206f40dd82a901c2037c27e8ae51092330c284851b0a2e2bdc5a78ae699870afc458876b0e5a216c2ee8cc30c9d2fe656d8b1102d202bc5748bf9085610945728cc915cd331639b876897f32b7c56d8b11015e2ba40b48cc517f1226644c8af6998b21246648ae7198e2b7c66285090836332e19e8b829993212428b8cc5198f216c45849e193c22982662c109057e1dac39685dd0c9a330e2ad858c998312c45718b11044e072c0738c03197932fe3f087a299130dd41888c88995714ac2244bef88821e6c5288b4b955e2a62542c4b115c62c44113821f15de10c45f78ae1119206ec542828716952a1608481cb01ce2a1456f4bef89622b8c58882270396039c6018adf050e2fba650c431162622144458ca0977b05cc3ab864a82172b6c084801b01ce2b7c4fe8ae10a2e0aec05d815713f6042a4fec2dd1955279657780ab044e19c46598af5089e006c6588ae119761c040f28a0b141e27744f28a4b14de27f42388bbc9977089c3b54cb195be2b6c0e580e7191f0b746574aad93d22ab2646c7f90fda3036470879b181a))) (q (q (ReplayFast.packedGroup 6 0xb2e1658ae08a770f8c15589870a7514d61f189870a6914ce1f182ab0a6514c657b8ae10a622b9a295c52b15c114a657b852915c11496570852515cd0bbe13f821b03220aac17746458c8a2bb2326c64d15d9193e3278aec971f2bbc57b8adb15ce2e3c57645538aa62baa2a6caeb0a9a2ba22cbc59715d117e62fc8aea8a9f2bac2a78ae88aa3154457445558b9e15e42aa49d7923a22a43ae898713ad2da656d8b6915cd2dbe56d8b6f15cd0e261c48ae292832504579425584aa2b72128c25115b9094e1298adc971b2b745778b8d15b5250e4a18af2927f24fc579493d927a2bca2d5c5ab15d12cb65798b2d15e916a62d48ae88b5f16bc57445ad8b5a2ba25c5caf315d22b6c5c58aee8b4f169c57440b7843615e41a980b68cfb182445485790b9e064433e46798eba18242e788a90af219e233dc75d0322173c2bc86090cf50f861f08ae48b37166c574409d95d2027457140af95d22b6c0578ae2835306a456d437d86fa2b8a053cae9014e2b7211ec23d15b902b65748adb015a2b72051c0a315b5027e56d809f15b902a657480a915c5029657180a515b906c60d88ada834b069456d40b181622ba2050cae301422b6a04acadb012a2b8a0dcc1b915b506f60de8ada81670d4c10d8191016502d60c8821b0af202d221ac35307c60eec454843486470d4c19144cd86a6247410d84cc96332bbc58c8af28be717cc57545f58bea2baa316c62d15d9172e2e58aec8b9b18242e785cc8c5318a457645c58b8a2baa2e1c5c315d517262e48aec8b832bac2e08aec8bdf17bc5754139877609fc2e78138826309fc1dd8191026104d61dd85cf032204d20c3c60903220aac0c3418587c60aac0c8818483130f8c30481910311062e1f182ab032218240c541bf837e2b6a16ac2d515c10b6616c8ae085af0b5c57041c183822b6a0e3c1c715b5192e3258aec8ab3173c2ac41f184fe07c20f7c21b03dd155e2bc855687a70f4c57243dd87ba2b9227bcadf09ee2b924a2cadf128a2b921e8c3d115c904a6572812915bd048e0918ade824f2bac56d812715c90f661ec8ae488572b94571842b15b5107e5738ae5083e2b8a096cae5025a2baa08fcadb023e2b92210cae515b61084573418f87c61824155818e831b0f8c15586090322063221bc3e3115206441dd843688670f8c1a98191077610ca0e2c1c515b5070e0e18ada8393072456d412b95d604ac56f465795d62b6c32b8aec8ca72bac577865315d9046e575811b15c90456575811515b50486575812115b519a65748adb0cd22baa336caeb15de19b456d466795e22ba43338aea8cd72bac578866b15dd19be5788adb0cde2baa2f8c5f115d51ca63948ade8bef17dc57545fb8bf62baa393cadf15ea1c9c577471995ea1c6457747778eee2bba38ecaeb0e3a2bd238bcaeb0e2e2bba391caeb15de1c8c57a47218e422bd238fcaeb0e3e2b7a151c2a315bd1c965758adf0e4a2bba395c96904fe1d742e7872a9303260457a477f8efe2bba3a5caf70e962bba315c62b15d91dc63b88aee8eaf2b843ab8aec8eb72bb457b875b15c11d6657b875915c1269e4d38af68eeb1dd4577475395de2bdc3a98ae0942f2bbc50b8ae08e9b2b843a68aee8f271e4c577478b8f162bba3c4c78915dd1e463c88aee96272b9c56d8b1315c9230e4618af091832304578450192d20eec28049d592d21d74454898713a927464b4891d130e22a44e849d392d2261c3ae891d13a526de5708af5172e2bba44bc897113a1e8a167c2d70de60b3a091cadb02462b924a3c9bd11ce251a4d8c9b7091a26c26bdc84710921ca657a872915d535e639c876897331c6c4b28b989aef022c0438ae90db71b6c56e4d758112067a6b9c957112626da6b8c6590db21e426b7c7190f2516f63aa85bd0c9535b622981e29ad71b6436e8ae901122b726b4c14d0335359e0a78b0699c723dc47a85690d06338c530433d841e0cf425c84949acb12fc0f482549ac7233c4668cd6972b27345ca4d6183a2357e36582309abb1a0c68b8a7506622f226adc32d065627aa323c5c10c8d35663478d5783a20a426aac51b1aa705343a082c29aa316fc3234d4f832a0a4404381cb049b093456e4d4d92f225ec6a5c94d1a93233c4688a54999f03446674d478cca1c5c3c74d458392048454281c694ab29542204d438e0a1d9a6a0c05701b6003a69fc06d070d34f61c38381005a0c9269dc6d10ed134e61e583cd071a0e4417d82ff17dd34de2fe859b0c9134d628485171a670b3c5704d3189e213cc3954cd3805204ca655c17704ee149416a42d3899632ac24282d2899f334c57344cd899e110c2664d2f939e251a696c25b04b22c3a695c1f91a0534a668b89789a4f117419142d185a22b82692c2d315c1348e2688ba71a4309a40ec8c109a3f095c14740b181622b72172c2e502ca071268ec1f90d7e08ba674c84b19d10a061408ae09a3703f40cf4885999e221268ccc1104d134160058d049a2f252c5a54ba788822e9c1344d15829e065a689c42d1185344632f8b6298371e6c1348c1b152d343e28c89989a1b1a0c6718a389a17157c3f885929a13212c683c5410bd9341600680b49a071a0c53a8aaf03ea279c0034cd58c4633543124d0180ae061a67fc55d0d42164a303c60715d5106e20d8ae699fb276c0034cfb8016003405b4cf995ce) (ReplayFast.packedGroup 6 0x2b8a18bc31715c52cae5798b2b15c52ec656e8bb115b52d865788b6115b518063008aea8c0b1814575421184222b722b8c57115d1025e574809715b5026e574809b15b9026656e809915c5024e56e809315b509c61388ade84ef09dc570427984f22b82135cadf04d62b82201c40315cd18e631c8aec8c831904576416795ce059c56d416d95ce05b456d416f95da05bc56d416995da05a456d46338c662bb20c0caed03022b9a0bdcae702f62bb20b2cadb02ca2b820bbcae702ee2b820becae702fa2b820b5cadb02d62b820bfcaed02fe2b820bccae102f22bb2162c2c515c105c65708ae702e22b6a27fc27f077613fa3a7caef15ee1d3c57645c78b8e2bb22dfcaed0b7e2baa31bc63715d918d631a8aec8c7718ec576463d8c7a2bb22b7cae90ade2bb20bacaed15ce05d456d488995da22245784b9797be2bda448caed15e22244573418395da2b9c0c18ae082e72bb456d817315c1223e57b8ae7111e2bc20d6c1ad15b510062008ae6835706ac56d41a7834e2b6a212cae715c6109456d442f95ca2b6c2178af088472b942118ae6884f2b9c578842715c510c65788ae308622b6a45cc8b915e110a65738af108522b6a216cae515e210b4571471b95de1c6c56f4b25964a2baa130c26115d52d565778b5515e91d5657b875515d91d26576874915dd09ce1398ade96e72dcc56f46038c062baa2fec5fd15d517fe2ff8aea96032ba456d8b0115d52e165778af715b62e145764b6d95ee2db4577478d8f1a2bba5c9cb9315dd1e3e3c78aee848b091456e424384862b7236dcae90db62bba11cc23915b909261248adc8b3b167457445a38b462ba22d2c5a515d116862d08ae88dbb2bcc57786dd15b916662cc8ae88db32ba457786d915e51b863ae821b0af21b82371c21b0eba24743714935926a2bca49dc93b15e504be56f8aeb025e2b92092cadf15d6049456d43d787ae2b92152c2a515bd0f7e1ef8ae485370a6c56f411795ca045c56f411395ca044c56d41b7836e2b6a14bc29715bd047656f811d15b5068e0d18ada836706cc56d411195be044456d411995d6046456f46318c622bb245dc8bb15e119765748adb0cba2bb232ccaef15da1964574459f8b3e2ba2328caeb15d21944576466595d62bbc3328ae88ce72bbc574867315b52e465778c5d15e12ce659c8ada8cb72bc4574865b15d92c865788c9b15d5197e5788aef0cbe2bb233bcaf115de19dc56d466195de2bb43308ada917b2bc460b8ada8cc72bc456d866315d922a645e8af08cff1d740c885cf0c1222a433f42e395c22b741718aee85c32b8456d82e115b90b7e5708adf05be2bba16ecadf15c20b7456d42db95be2b8416d8adc8ef71dec57749d995de2c8457047838f062bba120c24115b906be0d78ada8343068456d429385262b7a123c24715b90a5614a8ade85430a8456f429f853e2b7a174cadf15ba0ba457742e795be2b741738ada85db2bbc56e82ed15b50bae5778adf05d62b6a0dac1b515b51df63be8aee837706ec56d49a193422bda4cfc99f15ed1dbe3b78aee933b267457b497f92fe2bd23b9c77315dd1e063c08aee916f22dc57847798ef22bba4d1c9a315ed273e5788bd515ed27165798aef138a2bda4e5caf315ea272c57749c195ee2bbc4e08af4939b2bc457989cf15dd27265788af313922bd24decaf715e626f457a49bf95e22bdc4df8af4926f24dc57949c795e22bdc4e38aee930f2bc457789cd15e91e163c28aee922f24744c389168dcb24742bc821b0dc925a648e896911521d744ec432186a60eec190432587760c9209dc3bb04fe06442e7813a826709fc2e7819102652dae5738b6b15b510e61dd8353032222a421c413784fe0eec2e78191026d0bce13f875d0556064417942f784fe1d740c8821b05ed246e5c88ada914318244548987114122964c3891a8aeb15e42ba45778c1215da1f1c3e31152182445248a387c622a44c388a296bb2bdc5ae8ae691e325a447848ef923a23ba324c64915d92e1e57a8af7170e2bba20ac41515cd2d5e5748b5715d5229e1f18609130e229a4b3c969130e259a4ddc9bb15ed140e4b4827f0a050bc63ae827f04360aac1784b7995ea2bdc5bc8ae696f72b9c57a8b7b15ed1db657a8af70eda2bba154c2a915bd0ece1d98ae6876f0eec1db43ad875a2b921d4c3a915c9102e2058ae6879f0f3c57243f987f22b9a1d7c3af15c90e9e57283a715cd0ec61d88ae687570eac57243b587c60eec1da43b987c60ee24c2c98515e910462088ae6881f103c5734407880e2b9a204c40915cd10162028ae686e70dcc571437586ea2b8a1fbc3f715cd0cfe573833f15c50d3e1a9834e86e30dc457143fd87fa2b9a1a4c34915cd2c2e5718b0b15c90d1e1a38ae287f70fec573435187c60d421a2c34515c50d0e1a18ae2869b0f8c1a9834c86f30de4571437786ee2b8a1a5c35307c60d2a48cc91d123108661558218842b086c1558214842f086c10b41ed843609fc0f64b7795ee2ddc573450592d209fc1dd8504898f086c1a984c691db25a448e88ec8997247410d84ca899324741a984c889e72bd42798ae4874b2b9c1d28ae492cb259457b495f92be2bd213ac27515bd09ee13d8ae08a4f2bdc2938ae68a6f261c1558536881b103457343ff87fe2b9a29cc3e30556261c29c49a5934a2bda166c2cd15c1)) (q (ReplayFast.packedGroup 6 0x110c4e48987137e35dc04a8bb111861f841a888911b031cd469d4d7f8e6a1ce40b98d7a9afb1acc36685ac9af71cb439a864c9aef118c6b9c45b071135c637e87649adf044408e800e9ad716fc3254d0f90f6343a69fc46307112f7e33b84fb117a2f7c69f86cd0cde3596383876a9aa31cd43b44d47897e35160f48b809a7f110c22288e713922cac49f845d07121f9418c88a51a7b2f8c4604bdf88862f7c5c14d3784d60b525efc6770cde1c1c5d88bdf0ed534c64d5898488bb0e0c22e83869a5f117c23483809a4f047c5b54d1385c2071a688ca6f071133de2b7864c952f1e6c5538ac3152d33ce47a899a95e717b429f8af299df07cc10e806b19bf156c2c94cd3823e2c440078bf7867e0e0a5ccc7f112552bde073810705ba06fa526cad1149a110257ac33f001d2bce2f685e90a823322576c9bf19352b9e13f8c6295c311b40f7489795da225c57342cf859e2b824a3caf315ea251c57b49b193622bda56fcd7b15bd2bbe56f8af315ee2e645774b959aee2bba575caed15ea35cc57b4ae995de2bcc5768d7115d12b8e57a8d6f15dd16f65758af70b7a2bb256ecaf31ad62bba19ecadd15c62b9c19e8ae095e32b7c56e8d6515c528fe5788aef172a2bd2323caeb0c8e2bb21a9c353147d24761a98d2685a72bc46778aee84372b9c10d891d05a62b825f2caf117ee2b9a572cadd19ee2bca56dcaf115e634bc5774a6f95d233cc571488595be337c577460995de2b7c5728adb14de2bc22e7caeb15da2214578457995d22bac69b8aec84ff2bb45f28af0832309fc0c885cf19a515ce30485790ae5341610d81910af234125f1caf717c62bc2661caef15e2330c579424f849e2b725a7c21b169e2b8267cccf915c1133e2678ae49a0334fc5714b6395e22b8c5b18ae499f72bc45728ae315da34445774ce195e22b8c6898ae499732b845778cb915ed32ae5738cab15c10b965778ae105ca2b6a0efcae903be2b721ddc3bb1a7a2b8a666cae115d6351456d4cbd95ba3334571475195de2b8456e875115d932de5758d5115d91d763ae85cf1a622b92658c3530af2086c67d42ab83220aac3048d00995b33845784ca995d62bbc6a38ae88d472b945738af10d462b8a641cae515ce2bc46418ae297e32b945738bf115c523165788af7118a2b9232acaeb15ca19545784b2f965e2bc262ccaed15ee2b9c62c8ae096132bb45848aea994f2bac6588af096232b6c5888ae2976b2b6c5da8adc8ceb2b7c33a8adc98532bac5748c2915d9092e56f8add04962b82601cae115be300c56d467195b62b8c3388ae081571d7405542b395ee247415949e595b62bac5708adf13ca2bb25d4caed15c22bac5d48ada97bb2bc45738aed17ba2baa5decadb15c22ef4576428195ba0a0456d4c45843631125a8caed15c62b6c5a88ae697832b745738ae315b62f045704c9b95e22b9c57b8cbd15c5304e5788c1315b5322656d8add15c232b457649fd95c62b9c56d89fd15c131ce56e8adb15ce32a45704c5d95d62b745768adb196e2b825fccae515c62b845fc8ae698a32bc45758ca715b530ce5718ae715ca3224570422395e2088c56d4a8595b62a145704c3195ee2bb45788adb18e62b925ebcadd05562f5a613caf118a22b6a60ccaf115b6306457a4c2395ca30c45714c0595e22bcc5718ae5180a2b9a5cfcaeb173e2ba260bcadf15ea2bdc5738c2715e5223657b888d15e12d6e57b8ae716b62bc25fecbfd15b92f7e5788af518462b6a463caf115ee231c5764b7f96fe2b7a5cecb9d15ed2e6e1a9821b17352f565788ae718662bda5ddcadd17762b6a5b2caf116ca2b9244cc89915d92276576889d15cd226e57b889b15cd221e578888715ed222e578888b15cd23264648aec91272bb44498af6912b2b9c44a8af696632cc4578488395da220c578488195ee2204578496392c62bda4b0c96115ed25764ae8af492af2bd44ab8af685330a6456f42a7854e2b7a4d4c9a915ed26b64d68af6935f26bc57b49ab93562bda48ac91515ed244e4898af2921f2bdc4878af284db2b7c1368ae084df2b7c1378ae0925f24bc5794b5f95e62d7c571493192622bca474c8e915e523ae4758af491cb2bcc4728af492fb25f457a42c7858e2b82119c23315b90b261648ae08827104c573491195e6244457b421384262b8227dcadf09f62bd2473caf311ce2bd20f3cadd03ce2b7a0f4cadf03d22b720f5c1eb15b9083656e820d15c108d611a8adc841f2b741078ae089732b8c25c8adc8c87190c576463f8c7e2bb2317c62f15d915b6574856d15d92e2657b8af515e62bbc5c48ae692b32bdc4ac8af4913f2bb4573889f15ed256e57b895b15e914be57b852f15c114b657b852d15cd24e649c8af2926724cc57944bb95e612ec57144bd95e612f456e44c195e6130457144bf95ba12fc57144c395e6130c56e44c595e62b8c2628adc847708ec56e4237846e2b7211fc23f15b913e657a84f915c92e0e56f8b8315e9260e4c18af4853b0a7456f44f195be13c457244f595ea13d456f4b1595e62ba457a8adf15b62c5457746df95d22bcc36f8adc863b0c74572431595ca0c54571431b86362b8a18cc31915c50f561ea8ae487b70f6c572437b86f62b8a5becaf516fa2bca1c0c38115c50e0e1c18ae286ff0dfc571431195c60c44572431395ca0c4c5714387870e) (ReplayFast.packedGroup 6 0x38a639c852302960b026d6c2fb079932ee3338bce92ff32ec4a28e2f1c5232ec4bf86fd0e0e38b471089bf1c2a36b43de8e3192b22612716cb210c0622fc7164e2f87b225fa714c97f07b232ec4bf86fd1c521c1c3338603105e38b607184f3077138a665d89449c4716b42d787df0f821e8a6d6c4e307b236b43024e1b8d9e1da26d6c82f01c60ee265dce090e0a25fc37e8dad164222fc65d86029b5b36b43848e230f3e386a711cdad1c121c24382897f0dfa388c65d86050f822dfc70e8e29097238ae0448cdc9c5338740a78bfb0711388e6d687091c37053c5bf8e211a7a1b3470e8e229c171f042ab4dad9c121c144bf86fd0cce180c4178cbb81c6279e27183b892ff386c71489450e0e1bf44f38667179e230c4df897f10b629d413f8e0b029e1cd40738b238c4616c43014a75862a36b24f3ce29128a1c1c70d8e2d16422d8c4e489bf0d9a1da43988b2314ea2abc4f38cbb01ce0f8418a8e2a9977066c0cf8141197538b671484f309f211244a287071c36388470a831507c204b408d800f0686384466e4e299c361bf438287091c1213c427b8b7f07c20c547158e290cce180c3038bcf118632b45f187a311e2274c3f087dd16560e1c2d289429c572c8413f88c29c53053c7108d3d0d9a388a713c2991a49388e0ce876900da0224708872d0e6e12e410782db0912349414c8b809c43053c43d87350c4a06742c087689a7b273c69e4e1b8dfa386c38287091c1213dc1f08e2306461f047104e25922224fa711c03b1c43181c59086671c3b022c66e4e1b928a1c1c37e8e1b1c3a199c3cf8cad118609fc3018e1f81ce367a70ec9450e0e1bf470d8667179e230c4e489bf12fe387413f854d0c0e0f7c3e14e1d99ba229c6a8806d0fbe35f270dc08b1c3627245e78cdd1641386e40484b31b82022c073836f1c330be41f04e178b7e20c270ac9bf1a79384e4e488c09c2301b40448e0f89720e1a706c7310ed1382e6cf827e9c131c14384812e9c0f11ac3df83249c0b193437786489c0729bc1c14e01882e106c27483b69bff1c1c6fec705128937ee08b8129001d37e620a841317ca0c541f08383199f015c6674df787761efc1c04df583e22e026f9c3a90f450d4e3df835299cb33941044d41882a350420d4df180ae003a6f7c7dd070e37b602c84949bcb05343114de380da022c043865b1b7137363298dcb908a22c26e0c08b033d36e636f85ac99df14c420e4b6f862212fc1c24b1d802a1a2c5f64a998fc20d3a110c087033d06d6073844b036a06bc4ec82e11b9a08846dc8a99163a201c27c8707109235943598db10b5d2c7658e800f15fa044a58ec0e70896003409c870709620a4445a8d65039a074411288410d720dbc54dc683061e29dc5488a34953327641708dcd0962088454281af036a039c0938115001e2a6c6e08a9895ff21ac5b74a9995320234117823106da0c9c6774a999166216c3b4872d15fe2a645578a75163a33da6e0c7fb100e1fbc6e0879b15322abc53a8b1d18a5370641b83cb103a22c2629c56f04c22fce3ab8be695371acc3678bf314ee2a4454d8aff0ff61fbc6298b5695ff22d445988371086216c57f879b0ade218c6e54db981ce1c24148828f039a07446dc8127022a211c00783cb007e37026dcc7091aca211436884fc84430b846e681b313b206bc0da844b1b72378c1108de49bd7274c5e7422184422c7a6f4cbf515651ed642587b512f5379e44888c284431c2435986b90d9e1b142d682210226003c2b78d5d8e6a1d9a110c4b101ce04e442880b905220a3c1e683cb12f20734110822505fe13646ae836d1a2e2e9c3e4851508fd37966ef870917a1378e28281269bbf273c5e7498b9252262c4bb4db985c237342588463036627640da80e71bba377c4e486d11b72049c08a800f007e378446189c910b6378c13f8be50e6a343c28c8765133633cc38188f91a72204c66b8b3f0f4e24b26f1c8eb1b593786368808d101208bc118892b08fa1abc0e88ce69b7327646ef89c9036a06bc6dc4ddf836606d45e74ddd937e2f3a6edc497071137662ac85a89b9b06bc4ec82e10366118c0da8dcc9baf1b446e74dcd888a11746e68bdf0e122f446e74dd5972e19326e6c44b088a37346e7cb2b071137363688dcf001e01a46e688031ba71b8c2d64dcd8da212d4495892d1b9a1daa6e8c5f50b51373e6b281149b9b039c3838127167e2d0c35387689b971d6c3264dc997ca230a6e3cbe3118537163ad864a9b87035c3254dc189b2032468c4dbf871e356a6bfc7350ade35fa6dec9c9169136e66dc8d649b77085c16c4db98da236dc1708035027613e26dbc6b30d9a16ba6dac6b30da60bb43c94db38dba33c26d8c53d0bd936be19383f49b5b15343e14dab8cce230a6d4c12b001d369e16d82549b4b03540074da38cce36345904da186220e026cfc14f03352f7e27c8bdf08862e0c07d846308b636761c48d9b80da067a2aac02f0aa936661a08d8a9b2f03fc0cf4d958712364e02d83509b23196c5e74d8f897e34fa6c6c7351aef1b343b44bdf97be35dc5b04d8b88b6118c1c04d8988c211ac1c04d878e5a1d0454289d905ad36166a888909aef36145d88987015e27243698769130e26fc6c38d770e6a09fc18c845b0701361e5ef88c29b0b35dc22e4d838e5a1cd439c81730c9535de5ef8b6117be)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3e42188ac9e9b05bc0b4800e955721fc5258aaa9e971a4c2a54f498ca630b27a3c6511d193d1638e8c289e871fe43f689e89e8320dc79fc86111613cf63998c0e9e7737dc6784f398e923cde1308be69e6b1c5c3c94f33838a072431e816f02d21804798c02f001d3cbe3738be69e5b07140e4816f02d23cae051800e9e53170431e8b1103853c9e0e281c902d22c42792ccbf0c0d3c8e3038b090f82016c1c048278c6e17f401a854d0fbe15bc3d1800f104e034c37d4f218c6e374278fc0f5032932fe1c483870f8232fa78ec7491e3a098438b86030bfa034401a800e9e3b018c7464f1b84c21d243254f198d7e3c5e47b892a860729dc6078b4706062f2278ac7170c053c4e3a4864d0c9615bc2e0800f0e2e3c462a786069e1f0984300412d823604b40074f0d9ba21922705c03b1c153c2e03083869e13098430086030a9e153437386eb0c8a018c2b6800f0f46036c70b4f078a9a16a2782c6031e071b9c3254def8e12334e367876a98871a5c27e4c0582de2bbe2b78ad184c21922567c181083601a43264acd8b822b0e38f8602958327145774ab7884e3012462c9cf11892abe3288c52952312d46f74a578226334a504ca571411280652b8a0093f3295c4fc4a1594ae285251bca57146d292652b8a489443295c5104a77952229da547ca91151d2a065488a8094d72a445354a659522299252eca9114b9281e5488a0693ef2a444fb4a1f9522287a531caaf14c528ce5578a32948b2abc5224a3b955e28ea525cac31495293e5618a4e88832b0c2204ab59586310a54ecac315812a565618ab694632b0c5184a7395a229ca4efcad113bd001e568800695272b445674a7995a22ad2512cad1144928365688a0c94e32b34538479b953a1e6a539ca950f3529c6549879a8d0729e43414a4f94e61a0a4efca710d0511065278440800f277c003418d8502044c1708bb51d09062e0c6800d03152d9e2918b669c731e7471c4aef8e962bba602c447180933b625a8cec87771e741dd4f01909a399277fc9bd130915e6328857898a705fc6294df9884e37e26f7c08919d930ce20f8c32982f26f460b4345868a37ba6b3c87b1acd37366e6865e98470f446114b89937a2e223b6c9bd0ed9334e2128cd297f321b45fc4b6996d205c258cc6b316313a2e0638e8a9d133a247424da1883e3682708c08b1c21231e4e788c695ef03fc57b4c19917a30626dac6cd1b69309e0a68c269bef36246fb4d878e6a361a618c663186133460a58cd0910b1cd44424c7d8da231f25ddc4b517752c9e2598b269dfb196472e4e8788563a1a73dc42b1cf5398616f8e60963b089458e4efb939626da19ec52b0679279609289e498b3060c62c4ef9938a2db25c3c9c1170d2c9638e8b249def108c5e74ef5884e3662628c427179d2d864df8b60980727246284b418222300a141c28316812c4e2108b129adb00846b64ef3850204545da4ef184de0aa2777c1cb05513bb60ef8b569dd705f40074ee982fe003a6d4c1191b513b9e07d819e9dcb079c1544ee3841e0b5a770c179001d3b7e2e086489dbb0ca46734edb91a224a276cc53d1b6d3b5e194836c9dab0ca41f64d039a3a340c1174ed3871a294a768c41b01b60eda767c2fb06dd3b360fc873305853b2e47b899a9d930c941c14ec78da235e2762c9591665278e00389e315a529065688a409d87335c4954ec18d661b343c84ebf85220b0c10e8eb69d7b0bf41e64ebb839a0a4275cc5610b253ade117823103ee07d40e781cd161d27b62f489ed0bd93ad64678bec9d6723e44954eb19d5e048408a8b6b176a071a757c1c9038a059c5da4ead8dca1e4a1ddc34107020e1c1dd83171a813aae39b8d429d531b6c7274a1b9586286a753c4e3076d3a960bd800e9d470264750c33f070d3a7e4a5887113313a762a785a893c31e6c2b489e115293a6e5328a9114793a5e3e58e969d331f3474bc79b10162a4c5668a9e9d2b0cb41948bee9d27156c2d44a5b955e296a748cc0d1a713a3e2d4838308ba153c1924e8d84c21912745c14d028a393672685ba93bb23cc4ee4e85838e3a140e44e89812e028c542800f02260712743c6711cf63a1608f8a849cfb3a045da81c71cfa0722741c11f001d3a060898169038929de53b86829cff1d3c3264e7d823e05bc0074e7b838e07140898b109cf307dc1174e778ece1dac39b86cd0cb539d609e841a9ce7285c0bf864c9ce31ffc5ac4b6596ca02245c849db845e347411881f703ea001c4ed89df159a2b445058abf121a24a446888cf03c934060438d009cdf17a42f685b30b6a15042a189ea9cdb0c446e74da186823682735c8a5127d28ae13483a314562a445234e698cbe22445a44e67810e0652732c2ff0799398e0e481c701a204e4004818e9b7f36fc1f94e618e36397e3a6878e9cbb1c6c72dc7490f1d39662da8c4c9caf1b642d74e558d2a008c0f24e53871a0f2a728c2fb1855294e52984409c9f169c2d7805d0aed39364f78a6c9c9709bc6924e4983d2332a723c1cf03a22382722c029027130565668c1499fb2b3467e4e438b76288e3418a2314d139065658a0a9c7f052c0cd4dbf87ea0e446df4e3d999607c471dc2530056332a71cc6df1c5a1f8c5df4e3782f2192a71ac1f104a138ce36e87929c5f1cb439c890f16651b863708bbe9c5b169c2d6802f0ab1) (ReplayFast.packedGroup 6 0x96c0fa81f713de3adc6a48683043a40ea81ec25904b607dc75b8d490b0e24b281dc70f0d3140e61768eaea03b1d0428d86d3201a405c341901d206f054c81ac259058140ce7f6866f2063098478a502d8cde15146f350278cde0bac3928fa11d6207240e28cb11ee2181a80fc6f705513f8e39190088a8b3fb42a2866f1e6727345e74ebf851e096c12c8ebe8a8b268c799887b02ba1d042918fed0cde151436986bb0d8e0bb47f181c91eb600fc16183f508f233927f1c87b02ba1d042918bb107ea0cac1948ce5058515164d18f3310f605743a085231fc6039c09281271eb600fc16082c307e62c1c1fa8d0f19e6266c12c86af072211e480f8ce504122864549800714e6254c2a287fd060e2cfc811c84d0f75407e25a902d2036278c4a94fe39e66268c337815d0e823f8a80ace0b07c13cce7f6866f202a1b4c7995015a03e04847ad8f4d205d3cce7f68f33204e268c7f6866f202a039c09281211eb63d3481784b5206207e447b8f19204340cc68e50159fda19bc81489a30cde3fb480f84b5202a406c8139023096a406c80b90192042340c0fc88f71e3240ce2c186b0a04f3fb48138f33824e19bc5e788c311063ccc13f877f0c0e180c3e085c113cd409e80a89a30e7e3fb4337902701ce04847ad8f4d205e40c68169028a05f0bb404981c6a05b12d4810902b907621345cc81d10e1e0a425ccca7719ae2e645a350279fda19bc8139029930e2f3a813d015134619bc7f6901f096a406c39f9021204720ec4269022a04b24b46b1892aa04719bc7f6901f1346148c4618bcf10b63ccc3bf86031e522024046836d1b7e05446ad5021a02e406480e8682a03f0bb40e481c5013e3d3280ec4b5203627bc03b8d02a03707340418230a0330e3c07783caa02f233c387897aa02b3fb4337812505d61c940e481c500ae2c22809ca5d15754046384900f851e0a4412c8b74a01b07e4805c55d11ee1ac2804c9851ed217f2803c9850dea17f27f7c7391fdd3fde4f78cd910ee1e6a7f6c9a30e7219bc7f68ff6a00b204c1e54fed9fda04944d190038e723fe2800c7090a361ce4148828f0eca096c12c86cd0d9e1ad436089c3181e1a0c5058ab3179235b40ec83cd190a2ebc4268d1710ee24044cd4fff93323fcc4a589e89ffb12bc7fdc1cf04613fce4cd899919b223e44a681d11fe629427f6c66f13461ce47f68ff79aee3f7a7f6c9a30cde3fb40e287391fee1b3c1738ff98e121d9a7fbcd7913453fd65e7870913913fce25782309fe3181c30188bf0b82230c13f87c113cd3fbe38487649fdb268c39c866f0ece1da437e86cd0d9e180c5e780dd13922ed43848fd29fd713141c44fe986260e227f3c79f0f3a229c4614fe58012002c0c74fe390f6148c312862313320b042af85610b62032c40f86010b723e14534801114961e942ab4fe18e7235da7efc9c9179d3f7637e8c2c9fb7216c4614fd990ee27a27ebc66f1bd6268a7eacbb51fa70b9c0e44f9997921c046074dc7871e02f41e549a38cde377c7cc8bcf138e371c4d18121022a3d6c5428097038e0b8446188811f3f1b8c5ab4cf7972e1d6c67b4dc79f3219bc6ef89a3024a04847ad8097179e26fc3848fd31faa1cdc6e38f9e9fab2e5c7af4fd381ce06847a6805f0e6e0a443b281cb0d661b441264dc78a9a371a7e8c4630645268e3378f9913462c046e34fcf8a2e3b3460789e91f970e4443983f29f771f9c764c45d1d913eae0f2822c9f371c2464a4f99934619bc7cc8f9b138e27643a9878e9f3719bc7cd8ddd024a1c247dd4f999f3604943378ddf1f563e645e789c70e1226fa7cdc9a30cde181c7cd8bcf138e26fc7dd870905ba33340e2802f15093e6e3378ddf1f963e6c7e6c7371aed3f2e33789a318593f265328ac69f8f153c7d74fc5805e3eba7e1c2f101593f0628b82c10586096412d8c0f148a0e847dfcc4707da0ca46724f9b938e2f3a4f3c9e707c13e360b98dc4934719bc7cd86fd1f1a2f3c4618be3134626942a68faf01ce04940908f5b051e2a1404b825705b2019c2d44fbd84ae0b427ddc66f192a377a7dcc4b509660b845d88ccc9f6f19bc4614fb58da202b46db4f9b9f1a3e6c33788c31f672f8c7d8c54d1f5f1ba43004fad8a9a2f8a7d5c66f1f532e5c4614fa7896639c4495892d1b7e233c43e8aad181d21f63e7887d10763e9640c89789f1b1bf43378ddf1f1a32544e34fa3911e230a7d0c1c9038a059c5884f9b8dfa19bc6ef81211eb617dc2fd8f9b012e2f3c4e38f9f0e5a1cdc5cb8f4d0c953e7e5e789c71f3b36dc3b24f9b9f322e5c7a68b490c96271c3968f969f332f3c4e387371f2f1b343b24f959b7e02147c9c2fd06dd3e461c6839117dd3e3e52d8a509f1b19bc5e74f8b908e22c27c4c74b0f113e1e5358a469f0b27bc53685b88ac7292c2b18ab49f0724445df4f8181121b4c7ba4f7f900a141a7bec6ef0f1d3dee030805f092937b602d8dec9ef3170c5ab4f7786820e0a7bac8030b293dce04485ac9ee3015c7984f6f882626d43f088a09edb1bd47b5c6ef19413da647285569ecf219c4308b469ecb1c0c3414f638ca215342fe457983be035c2bc4f6183023d7e3288aee9ebb002400681309eb7048408a800e9eb3060419f841a9eaf2df47aa89b312fa24fa7aac89911261e8a7a9ca77158e242a7a8c2c10586096412d81f7161d)) (q (ReplayFast.packedGroup 6 0x300e33780d9180605c41408ef30d9e071416e8ecb9fea1daa658c1011d75300e6018127050219bc06c8ef31346146465882dd1d9612c48278fde9d97300c0938ecaa0ab0e241898a84a0a7110c2814c03850219bc06c8ef30d9e268c28c8c03096235440b98bcf1392413c092905185ba0712827c08d0d9e08c411787092036073c0e887650e6229dc6078abb175e26344a68a5303f630341948bc9018a0fba601c9a30a3219bc14080d91de61b3c6018ecb01ce04947ad8c1f0e1200fc3b28291051e1cc40e68c0f1792230c1c780c310b60fca765c281180619bc4d180d91de61b3c33882dd0e121d94396873502e62ea458880950b8238dc32388890ae913be27783b69bc323d447c8c1f1a72335c53b839110762aec1e282fb11c532c66668ef30ce20714658813d02e63dc439a887b0c0216c431142818cde03647798fb905023b2c0928f5b007e3784826c0d902e23d6c0938115024204943378ef316220cfc66681b519f2106c2098b31076e111c794c4cb070d3bce1708ef319993b2e14081250cde3d6c01f80d91f723784337828101ce049409389a3183e1b3406c8fb92036354428c8f5b007e3edc42d827f0f4a3ca43f8904d0e623b2a826ca771732151451a839108760c341e24f2992563c6447c88f50a89307e0e88703052115165cc8a77072228f419c83ee85031b344d18d510cde379c3378bcf0cde268c06c8c1f1b1a1b342a282dd13a619bc46180d9175201b433782811f7209fc3d28f2910123ff480d823103a224b44718abd06de28dc1874f299e5226043014c1f81b219bc4d186cd1f72151416e8519050235445d4806d045e3ff467681d11f6e37ac366885b04fe1e9460f876513361bf447c88f7161200fc6734c1f8d9a1cc453b8b99147a2aec3cc839111c60fcc1f78929125a012423d8809067115160e28d5102e503664d1866f0a8a036428d8c1f01ce04947ad803f1976230c4e689c910b635c638487390522266c3b2868b0d3e277c8088a7d94fa1b5a60fc54501b2307c4e68c12983f15143378c1f205635c482680ac9ae303643378545183e40ac6b886df209b0bc438f8fee983f151406c866f183e02b436f8db903862e7c0318f4d118632b63ef8576983f19bc4d1851b0e7203642a28c1f05e23cb40e481c5184e21ec7f2806d012e02bc00784b10172089c76683f5181a266c12d87d71ea61b1475b4c1f8cde268c28d87390a8a036465d88c31392216c656806d012e02bc051800f096202e44cc894d209205741138ecd181a307a824c5c104fe15343004cad90b6146c39c81c9038604f46569049031e018403185ad0b521acc49d854d0e3e0e1c30188290f461f147668c0d13361d943808f52a09303741518602953b146c39c82271d9a0b0c58383f507e6266c0fb87d7071e2a72656cf4d0c863a7260fcbc7183e08c254ec26712162a7451340d9995a151433780d9179e412409081151eb62dac04b81c70f0a40fa825c87519e54126656866f0a8a03645e7902b0efe3fba6b8c1c311a72e7c5b540d99346146c656854501b204940938f5b007e35c43a0815d10f60b0c160899b19e60fd41f98b070d5e09641c886250ad2338c4f08a6114ce234c0038a21060e412423c8208a09312d40fb81d108b229326b8c66f1eb6025c0908bcf1e9a329e2b781c70f0a16b206cccad0a8a19bc06c82ed1ae103663378545195a036481489a30a3612d4824806d012e02bc051800f01723474461885b194e1d040ae82c30582343c4cd8cf303ea096c4a58eb70d962484181836e994f19bc5e780971e5a1dfc65350498cde151465681c303922f3c3bf87850c06411e06e8f7881b30bac3928f2d0392071404b80ad0146063c06c9045855240f623281eea06725344cc4cad8cde151465689a30e72146c81980e7024a04540938f5b012e40f4359903ea0873d941485041864e105a81fc8c316622d5a81ec9a30cde230c42d8be50f4a266c4cc87650e06401666b8821200940ce4d1866f0a8a32b4816cbcf13a626047f7502b8392409e0e2901d81462daa7f7c66f160237227e9c98508ce23ba656c66f0a8a32b47ad8097024a049c09089a31fa63fbc6f58fd69fdf19bc7ad809702423d342b78ad11fdb3c1c13f4fd38a461ce417886d1038e3fbc3b2813d1e9a1c0c1138ecd10f6343c53b825b07e62b5c7e0c39112a535c605681c8995b268c29187390a8a19bc7f6815d10f63f4c6b880ad0392070c6f58fd7195a407435b86c307e6343c4108fc0a03b21ec29187391d964072656c71d1186180c06e8cad16ae0924792501d90f6057429187390586266c3b288f90dfa1c0c3018ce50b62014602886269faf21ec0ae85230e720b0c1f983f5160e343c4cd86af009e0e4423c89530412288456c4d7185e21b440e481c5012e063c06e8d710c053f4e2a2866f1fae02b47e94fd78cde3fb47eb87290c0616c42a289a3128a21ec0ae85230e72089c1618ecd07e60fd4583862719e6013c1c7900d84ce15a45318a289fdb15144d1866f179e274c7a245458cde3fb479985451fda268c337902701ce049409081271eb62dac817902d20521d0425a86d3201a40ac80e50279346146c2a28fed0cde409c8198741207212d43699029201a406c81f82c1058640f481d503f827a05640a981c3179201b411881d1181d40ee16082c304b2) (ReplayFast.packedGroup 6 0x25344bb50af801e32f47f4508193de2f243418a1d03a2420284eccad16421b346628051195a2c848578089217e33740ce8d3b0d9a185c84e88090b2542fe04490bea15f01446568b210d9a42bc86190c7011642743b450c983ce2e02863c051195a2c8485790c30d9a067c0ce80fb027a1da43968735215614c44df888f04d609b465089b512ae0eda862c8f31255430e0288cad16421b3485f807300fe430c07590b7a16e1daa861c6cd0ed23254397908313de43060a1819aa17f1b340cf80eb01ee1da485d876aa17b09bc16a50bb8e5e1c047cc8c0f14b6322a857c051195a2c8436690b12172337404587690e5a1cd4855826b04da42ba85cc6cd19ba01cc03f876b1b3e03ac85bc9ef216b420c859c72f0ed142c607d8d9ea15f0b6c5ef8cbd089214bc25c820f05ae3c2c0c450ad8972083c5c050ab85b62e0c297820f1a4942a610c8b80a14f223c46050a59962307c59b50a383ce3bc2849c8d121253e662ae85611f3142864f782ff0f35427e09e8196a12f1da43b587350e12425a84ec735212f26fc84b509b990a3d9284cccf9059d425e39a8c9aa12b00cc1c45093895a24b2848c39113d13e8e13f8fa302fe18f40bc86010aa6003a7d1cfa30aa61d5c16a82d704d6423e106800ea11b16c4300508b918640b413f805b062a0e02844c8d1210f25344a58beea10b1e7c3ce88a6a1071c0434150818462128c105822aa0ff1c0482fc7310d053f766258e109f471c7c3034e759076252c4c9891f12e932b63668051195a268c7ee80510116067c0ce8fa3017612cc04588090d9a0dbc2c9859519221da401286a50c2e417a656cfdd00a232b473a907501162024366819d027a053c5cb875b20fb164c2ad864c9ceb3f7425980510116202465690750a62223c1b6819d064e39d283ac08b10121b340cf819d01d603dc2c985950ed21a94026873520bd3f76461907500a23f74073907d1b3e2e5a83ed07500a23f746568bcf13a62f7c83c806d011201cc83dc07f01ce1b340cd8c950ed204f40a0872d0e6227bc7b28da905b60834168826d052e112425c8b80a0f3039c0cf5075a0ea230a83bc33f02fa106a83ac6cd1b093f7646186cd1fba36166c2888ea0c709b42244fdd80a2418c7108fdd192941ce124907185ae13ac168506380a2230c8388cad1bba2e5c5f1814f033a1b340368c09029e216c30186070b621f041c1832707e218840cd83c10abe418a838c8c3195a1b340288bcf1346223c5f28c8313a60c545ef83e119f22514279840b089212e4242906f85ee0b3a836c6070a7a1652835ca5114660c32831d06b20c641a607b819ea0c741ac8348c6b20c541ae834807300fe418a834c14120c9418e3668bc9192a1da4380906320cf1cbc607506581d6066a831c6cd000e33f459e8a8b145e296464a87010e8e1a9c35290630ffa2d1c1c883c7061a113476d50638b16152c830c8cd1249417e0038cfd14c229642b5879511ea3d2c492505d9f5e181a82dc007147141665a38a5d1e953ad64bb88d11d69415e2ae8b4aa05b230c1c4831504fd32b67f08051195a3e8a7fac31107c13fbe3e28af8995b1b346ee80d9134725fc3b540d982961b3471f819d01b23252190c5c10c950a06355890c81b31da438080eb01ee01cc3998b3680a319bc06c82811f6e276406c866f05023edc16e8ef31346014465680e7024204540938f5b035e06d401f8aaf1976230c4e4885b1f7240fc5f28935127615343e185a9064201a41c34fb98e121cd428c8cb1183e0a3c4cd87650d3e1acc60785ad1792156c0aa80cb0c4d32b6140866f195a230c7f78fb117c932b61408051134603643378fb705ba3bcc28c8cbb1fea230c4e4885b195a070c04b80af0146003c05c90490e6a343c4cd8765129a1b1434f8a77149e303c5138269051e0a3400d81cf1792294c0ad8c0c995b2a140b9816b034a153c65685a880a3036433782811f6e3bcc0288fb9022a06bc4618b311f3d40164cc900513353ee64d1866f050201448164fb7999a025c0518f5b150a0712028cfb7024e01427dbc9a30a3219bc06c8fb91de61b4402880e7024a3d6c60f90571f6e1cd443d87651a1e33cc4cd870911f223dc69c8a7710262b5c4a98cd7071a0bfc1e24fb78502025c3378fed1f6d415e1408097007e268c33780d91de61b447db885b1fda1cd44cd88f911ee277c67389f5045e08b400a808e9fdb15bc7f6405185020364337805105ba33340e280a3150901464d185190cde03647dc8ef30da20a0482b806d012e028c1178231001e0744461885b20921cd43b2899b0dfa23e447b860319ce16c40ad8050a0af19bc06c8ef30da2268c14081c317522a1439a854f0eca29e637e860685030364337828113b229e44e6904d8e2e397a7e2c7170f1d300e392860694f319bc06c8ef30da60a0460189d9199a01b44d18fb914f205c40e28f5b209a00fc404822f06da24ac78c847911ea082c19d8ecb94762872601c66f01b22764666812705ca07145428f711f8a181a53cc9a30cde03647dc8ef30da60a044ec8ccd00da33b41178c0301ce049408a8f5b1ffa0744588803f101224ac1b7892d1e3223e447a82ff041634e450c8a7914e620ec4714c039346146433780d91f7227640e290290ce204f454281731ce2004443d8dbe850319bc06c82811de61b3c6018ecb0249))) (q (q (ReplayFast.packedGroup 6 0x2c8a429c51910b6199c13f854d225216a42d3806d0d66214c39491150772181c25a80e71b5200fc1178231032a052c0a08edd13361d9447c88f70d22339a76ec7311dba27bc5e48683143a1a5c88b48538cce09fc2a691290b5201b407d8853032d44a631b871d1ec5214e07d827f0a9a1e9428c885b0cce44ac8948cf31336266447c8d391026292c5538852a25709fc333871d077144a63988141028e03ec0cf806d00fa36dc4f78f650ed537ae13a86671bd5449e1378d32a24b0a941538602a2471bbc301512188ce118c3e1511f8ece1da435b9082a17f2f2463b8a29119e42fc134511d8dc6169a88dc7010ec9446625b8231045e3b744f78bc90d0628744679117841623e44944edd85fa075476e8366a22b09fc2a68667222636a478751138cce026c7f650498cce02747f64f2184fe153433390490c0232b653786370b510ee62a68f630c0e3c841b9c5c114dd09d61b98cad139e429c1b98cad139e2304028827506e632b46ef8b21118a30fc0288cad04ea0dcc6ef8b2117c60c5466e806d01123faa1b9ccad06e60ee47094bdd827a053467c89b487730ee413a8cad06e627245ee873517ca23942798e1b15ca33c45fbc6b30ed10dce1dc8275195a0dcc5fb50d39b160cfc869510d99f22fc21b9c05100da0224045910d098a04b41c3838918960c4422484e106e52fde028819d00a209d41dc90ed17ee42ec8894bf7877243b439a8e1b00a2053409e83b904ea2fdc88751138e6a04f40a68ff9221d42ee36784b12175444607a8b3ca21f0b6c27b8b7f19f2083c167510d8112022c885c4c51d4544264a68baea16736bc1c343b980a2388459083b91185422e0ce8767027a1cb432543b980a2422c045827512fe1dac35a86c100a209d40cf80e7033a051c0a08c0f179203d438f888304fe2c8430386030f8217041f084f10771422e6568b2104ea230c444827f062a42cc35986cf098a422c8168381025a32f46c985c1092218043de8942a16701444d18275a16609d46569105939e429a13ad10500a209d4883c08b1aa21ad43608c0f033e03ac07b8c9d1791441685990eca207170470051018abe15845a382ff06de0dac239833aa1ff293c4e18aa7141635b487ec3c5079a0e444294ed399ca29dc7698c469ff712ac7fd50ef84ce43965168a6ca167014413a808b21c93cee35a90b29e4b1ad48414275995a0144877806d011213141c382751e4a312c1a090ed21ea131439a87670e1227247098be5114a2df2792c27500a203ec6568f251bbe367c5904f2584ea014407d8cad21de01b404484c507120be403f80731c422c845e789c9078a1c241c787670ed627bc34d8fa284eb32b413a90f5195a0144877808904ea43b403684c5070e0d046258ea3071201fc0398f3b0e6a3c943d1880f21fa05346bc8581044e187c0658f84a1fb36a423182db064a11240f3826d0e3e0aa2792c7351b52312c18c831b0892003c13883b1017227bc79290fb1af21ad48418766a1f733e40bb89b49e4b10444d6c5c501c909d66568f251bbe2c844e790ef00da014404484c507120e1c69e88c10f3a0c643df885b127e26bc48889ad13521c7c1a8844904ea019403086fb05b216c439b8de49e4b32b40288f2513922f3c7108b209e4b146402890ef00fe01cc044806d1c423c927d1c6c10d053c965908cad098a0e1c19380511186216c1fa814b02820b6c79289ef1b523e8c10686b304a543be0288ee721dd43e647290f78d6633c2877d0e5195a43bc87ac9cf193543be87290ed0e6a386c87750f38f4a2f92877d0e521de3cee65689c9098a384c5f2888b11ca2df467888a50d66312c6bc8f3aa1e332f400781e704a943be87290ed00a2354435a819d0e6a05240a18767210641a44f750ed9642379a875cb2b127d43960288cdd21c943a64888b82a1cf083c5c14f3b898a0e1c79d8cbd04861c7c08c824a9b2b1e745df8d9519e143960288cad1642377c5e789c9033e03ac07b819d028e43464f78bc91f4641fe35a86c1181d3e8e3b4907f0ed53c9616d84c51642230c444827f11063e8c7928381070e1f0465e85c10c013c9626284891b261c7c7924d958f7e24446ca4a23944616e284bc38f078932b602886cd195a2c8486a90969fbb13cc7ee84489feb0f5c1c14373874a139c1f08df9062a0c4c1b9833f06822f943d1800f1fea0374418509d874e32f284bd09d21a232b459086cd212d434e188845b1dea119c1f08389075202d43d1802f0f852fde5fb8405880a2f7c2798cf921a61122202c40502fa05dc65e90e3801e438618990df87c2138c203845d0a05101620284bf19f2140c1d284cf06e60f82202cff519f210141888c2307c13fd66418bf1136a0c441d38cbd0711101667c84051fe92fde08d812d07be32f45fb50dd899e112286dccbd07062dbc86cc3d719f2104a84ec051195a2c84366909d21ab20240458593033a185c3b4509da13a2514868909d16fe312c0288e1121a9435e0038b3d1432294c104894d11ee265a86accad16421b3466290d1213a01446568b210d9a435425a90bb833e08c40ce87690ed6006c0a190baa1ab2dfc29590d38972312c6118df8a1a3014484e897f1929433e294852f08914336188837ea197096414750c787be0e224fdc9fb021d0a0649582810b253b2e19c8ecb0411430e51b8a5ea17f) (ReplayFast.packedGroup 6 0x220c13f888910b6359c13a866b00a2465c3e08cbf070612e4193835107ea01840a5919a8a8b09d44c3889104fe1e9442d89cd1ace19ac02885450fe23c8c07380fb01d603dc60187250aa6180c2d885c1001e00fc4f7879b233f0e4441d919d92962092791c27504fe22442db80510cd6065409e814b142e1c5c791919d0f8209848cf51a1888614028cfc60317ce36a402e80690705467613085fc9e4709d46b3889100a2065409e814b0e2e2224335919a8a8b09d4448851904fe1e9442d89cd0b6e01446b3866b1e46151407380fb01d603dc60187250a7a1f042a986030b82003c01f89ef233a0fcc1fa8391064e1e6c1c188f501321b4c495519d8296462435985948a8b16dc13a898711223c8c28c827f0f4a216c4e680511ace19ac0ca813d0296051c50b8717233a0b7c3c586b3125624b447a88f911ee233c2a2519d84ea22246b3866b00a2466e1308a172333180c5f38f5d0ae9465e13a866b00a217f430385c11eba173c007831b22030e0c1c4848306a13c8e448888304fe09d40288d670cd6125c169910101ce03ec60187251e4632fa880c195027a052c38b87510d66098479c85fd0ab614f42c845b784ea19ac81485b722ed33d63a486448b6f359c13a89cd1012014404584b306de0bfc17e866b0b6e33740cf819d1b56039c07d8c0307860ef40a487250a7a2cf430185950b1e33d451e85b10d8e157c30c91011a2e20922dbcd6704ea273440484b30b6d440e881864a8b6f01446b3808b06de0bfc17e836d04ea19ac87688c30a320cac42d8dbf02820f944f7913b14da20ec4a585b71049354e0a787410a46188c31283f51aa60b04065855f0ac211e42dc9195867227c45365193929625e28c8c6db2319463e6d4824aa31b0b8c8c2518b8b4a17142ff518985be46163a6878a9ddf1acc36d878504621bdc777517f85be1acc36d876f204708bc13790229d1f252c4cc4d67a2fe014413a866b11862f3c4e689c7130e359c7478be511161534601918500da16a42d786db0aee0cfc1c3845d0996461e2238500a30b065409e814d230216bc53787170c0e035c2fe51818d661b6c3b787850ef212d42fe86f723093a3e42d8519029e42141fa83f3064e0e3c8c0819500da3a3c22e83830fbe0c940048576a3030c9c842814f10b6039c07d80f718061c9430185b11052229c3e287df1d1e1694442899b0c4e23e4029905ba0b60ce26b3c2750cd62f3c4c389c7139a230c42d917f00a212cc6b38be5111615346019181230d300e07380fb1805461e0ca813d029a1c5c2fe874d0dee393c35986db0f0a4616117902383e60b426b3c4b30a32053c6b383f507e63034195838f226a46140368b9500fa0d742d78dbf0a7a23348115185832a0dbc07b87ff1b7d3c7678e8f1aa30709842ff517f84ea19ac461827f22fe1c5c1dc517f80a209d433588c322fe09fc2a6917d230301b45ca85aea2ff039c07d8725185145f60cf8050a2f71b6c3c951798e9a32a28bbc27522eb19ac5e7511f90a6447c3979161a10645b434148539b56214c038807d13dd36ae07590c090a7067c0ce80eb01ee05244f7427590a6458444782751b5545ce1268bfd043145c60c18dc4a2df04f40a58dc4a2c309d43339161118545b6361876aa2d71d1c8b4ca4f1519459e2d481df0b8245963aa8644a2c71b444d1516180a209d43338853172e2f8c2a68e1f20b941267b0812c9bd712241a7498181ce04c40cf801100e2066c3b3876902861c0c35b8b3690a709d43338bcf1bd6272482487351a7609d44298deb0cce230c5f2854d179e2724824873500a2457c03681df22c2046c4c08606a2c341e43038ee70e51457e6db8768a2bb26d40308414a2b7002c00680b2a2b31b8c2d751578a9e3a960c08ea49bd709d43338deb118545560438735044203ac07b819d02921d9c3b48bc90e02454e35c8c0e9bd709d44298deb21da1cd43338be50a9a45447fc905d0cce2f3c02880e71b5204641108a6f067e40fc49d8386a2a31cd436f85a70b5e01748a68da90c0e453e37e8766a29b1cd47fc514b945209a28a4c5770b51451e66b8926a09343b4429c05110a625fc6ae9048a28b039c0cd51438dce180a88eca670ad141268a1885304ea199c02888c304fe153488e905d01ce04b42b790491bc6065288ec27510a6199c461826104fe15343338601025a15bc88e9112a28701440a5813d04ea199c42988c3228309fc89fc54d0eae09843008be70ade04b289ec523133544ee1b7836d05fe356a60acc151416078a89cc6b7226f1b0c6074c7d8d861adc63e868305f6425c4f7513585fa0bec587513385fa2cf2898c8cd109a25ea608cdc7032a394c1e6804304ce005c60849dd87ea27744cd5117827a052c65dc7570c99214e429805104ea199c65d88c31392216c28c8f210e6a053c3129115833a1da42ad806d0d6616b2790d117225e4454790912d01ce399a897c0fb0335445e13f854d10b6199c09e814b0eae445c8968da91e6f15bc79b512d8e3e30a2790cf21209236a288bc141028e052c07d870905220a3c88b899b13321d944a6868b0d3e307660e8268a22f1c2414782910e62429436f85af01623b745138269129a0e34729899512ee0fbc1e2883b0fae1a5c1814edd949e076c55a485380a209d433388c310b637ac4298735029e367c07380fb0e52)) (q (ReplayFast.packedGroup 6 0x36a4384875b1b8a38dc66781310a9e3e72829c051117222a4739826122dd3c7e02888b9115239cc21989d301ce1cb47a3856f0ada36a4384826122de192c0688ccf030a04c4008854f173e00cc2fe86eb0dc63c7c28489bb123212e424883849e3f1cb47a3856d05220a3c0ca8f1f10763ffc002804507da0e2c1c68e1704d21e8c63387c315ae232c81fc95512ed3ffe04889f5141a001c6b6909690770e4441d83ca9e3f1a0446790170e8e25dc41d8a8b09ba2a4c4aa4e73834606c47ad856f1e191516438919e880b233c34c4275871e2cf2028c2750cd601445e7418b8ea60b8c7e2405184ea19ac02889c7080a062c7398741029a151439286030b62230c42d86229d373a6c2b448578db602c42d6454584ea19ac46180510a8a09d44e689c7130e10147398a1b17ca1e9442d87410a363364467870f12ee25ec825894b152e215a50dc14d0e82146c43d8d5505820fcc1fa8d0f1336013c23c825b04b2252c47b83a11486286c55a820900f63c7a739ce7321d93fc682985369ce7014413a84050296271c28d85450cd627340c58ff11186216c13f83f307160f8417c83150966022c7394ff1831645d4614418b80a209d420289c7130e27342a2866b01ce04bc08d812d03163fc481f8fff1185469e2ab85fca2fb1dfc3bc824d04a6117c0f84fff9b8205343a0851b10b62f943d290d3096a1b4c7ff8cd90d1a3afa869ccbd067e0c541c1503fa1da3fc607380511c7e1012548c0670499062e02884051522053413a89c70e82062c4c38545025e039c28d89cd0cd6230c42d8be50f4a153481f86b30db612d466c870f1d7d2a46876818b84ea261c2a2812f025a039c0288405138e146c0a5819500da2a4443d8741031635541fa83f30582343c0f9832704b609644a5806b0742156c523862714d616e2548c2750cd63fb478e440584ea2734202917515223fc42a2812f04ea19ac303917d0dca46227f8ca9122ea101413a8987139a151433580511fe2181c29e917d0b6e230c8698c83234b132c22385028b6f022440485b69fe3101402880e71aea3fc27ffc6d30112342c2c681970c2e3ffa6c4cd8911d93fc65488545025a05f42028275139a01447f8806d010e0cfc1c3845d1fea104c8c0c48109953fc654882750cd646043c28ff1207f1514096811b04ea19ac81f805d0b4d46068ba82750cd646145488545025a05f413a89cd0cd646048bec2750cd63fc62a68dc8952345d413a840500a2271c2a2866b0a322a4409786071fe2053c43d83f307160f8401d917789ee340616f81ef1de12a46028840522ea2a44680808919ba3fc62a282750cd63fc2739c80906dd34062a2917504ea19ac54886030c0e261c02889cd080a12d44e385190a9a153c614814f10f60fd41f9832707160f8423185030646111c26884e509c2132c6808387032a027453780e901ea03745a7877505b207cc114828722ed2a4613a8051139a101425a89c70a32151433580e7025a00fc8d3917d0f0a2a440a7887b07ea06541f9832700da0224043807b08ba0e1c2d684cb00ce018c237848105b2095c14481cf044a4692548c27501ce469c8be87850a8a04b401f898700a2273420284b5138e14643358e7301121b4c548901b032a08bc0e8814117924054461885b04fe1e947f950158d52303a739c66b0ade405473951a784ea1d328bec545025a00fc073827500a2273420284b5138e14648ba866b0f161acc8be814f10f60fd40ca83f3064e01b45ca807b08ba0e1c265846f0902121469282570512073c8d2c39914720ce447a87cd12550e660038399149945f60bf8f390dca15ba8bbc1cf21b60e845218ab50666110286dc94b102e25e280ac27f0a9a169a202c2750cd60b8c80a87171dca09d480a85450e2e19ac02890db0c0e46448c6853d139a1acc2028b951012165286dc2750e9a1514096820d202a05f408d80e700a209d438b82e30cd61e2c16b88c3081e436c5ca819ea02b09d44e3851900a227342a2866b22ea45dc0a7887b07e60e2c8be819b01ce4054303517d84ea19ac8c8517785c6285c3a886b30db609842fe86030a7a382c096817f041a0b5c1688f3904f6156c034805d0a6a38441c188090b2145d613a87169dcb463473ac7251cea09bc0bb817d001e36a47724e758e4a1dbc13782d1047208346b3cda90551300e130864a8a8b09d42a289c722e915162a2917683f727bc0fd8c8496b31ff45ac454584ea19ac2a288c28b6f1b4c2ca45459ace01442a282750b6e19ac42d8e7500da02248be8b3117ca469407380fb1806064c39282e9197e1f042a98603097e12e41c185b108920cfc311800f0e5a1d0465551a5833604f40a682e30e2e469465f84bf231a33e43b7823f05ad469617185fd0dee1bbc8c682d105aa08fc2078386a2fb216c28c814f210a0fd40cd832718060e0c01d8ec89ceb216c6b380510a8a09d44c389cd0cd645f407d80eb01ee300c392853d19ba2f943d2819d029a05248c489ef0d66342c2ca858d0f36185c73a51a3801e32f48cdc31b0711151613a866b0a8a230a8cbc1951e4704f40a58a170c95151613a85b700a219ac42d827f112214642a2806d1e46300c0c987c107ea0c9c1c14f239ace01442a2808900da09d44488519111216dc33587171e46066c174813d0296285c79c826f0aea019c1684f239122) (q (ReplayFast.packedGroup 6 0x45663ac826f1c96017c16a4f379b5205fc79b51138eb2392a7d1c75905ad3d7e8898f5e9e0703440c445798cce0364631827f0a9a456206cc0e700a2036421384291b8215e2780c725231925ae51d833a8af3014406c84231e06261c21389cd0966271c2bc8429115222e407385050e4a36a408c803f1f4605343a0851b1aaa065c733904b03e601b45ca82e9049a16bc5ab878b04a607a42fa880f09923c044f486f108de28744188209071623dc35083cb125225ac4cb4fa380a222a406c8427084610a478189cd130e14146d48725096605f48c8808722fe46227cec94b10de266278bc02901653c0e02880d90852109c0738dc100a2036421485790846109c0738f03137e272439a89811b521cd4110809b03361da409e814d0d660834568498181ce26040cf80b900e201f44f787670ed21adc7b24f0380a2036421485790846109c45480e70442447c4e7914d0dbe36a404d8db900c6019c6b48ad185b6093416781e919f115e62bc91aa926b1aec78b45cf919e1b1c496457980a203642148423084e22a445c8579137e272483a89350b9e36a40c08ad08b9f014406c84230af210a44e488a9084e26fc83a893511723d742e7864902f6333c74e81308b9f014406c84230af210a44e488a9084e26fc83a89350bee17d42e085cf0b5115e602880d90852109c0738dc10af12bbe35a8fa28af33c0c4e7805101b210a421188a90af206040bd8183199e36a409887390e122f4c5cf457980a222a445c857915de36a22bcc05101b210a42118427115222e47ae8f9d005202cc2bc81dea38333e4699516789220d3a7cec2610c92192c2b68f9d0b321b9c2fe4f9d8b5e2e7c2a681310f4603543788e169e07014406c84230852109c45488b901ce274c2598dc12382399c0ca8f6100da01c403e8da90e120a3c781817b03060ffc09882590a9e2f248b38f9d1b6e098432087330bfa303c37588cf137646b647989289e0746b402845798b823c0c2bc51c180a204f48d6c9d3115222e42de40d981b20f740284ff7827a052c67b40d980a222a407380d9139a271c4c38519235a21ec70f8431036206cc09281211eb612cc01f883b1fee30341fa83f3160e0cb41c791351d2221346df89e914a223440ec84589fef039c259883b007e21ec0aa8ff710120f9417e82ff167a356c5a3855f238145f6396878b0d66446649688cf1d853fde0aa815d01ce1464259883b007e21ec8be87172232412c687899b11f234e4426896f1fee0a4288cc15502ba21ec396873b0c2e1e2c3598e712232020459e8d5b168e1fcc8e0c8f50fb545f6106917d232146fe0a7887b0a320fd41f9904b133606541c788f9237b01ec82d427584ea294a8ddc519096a0fd41f98195071e01ec59e8bc9147a303c467892911ea23e419c51b98e2e1b6c171878a9d872d647614ff783a207347fb51b799b246d643b8b46a35b03648d5c051115222e478e519f83a207345e4901481b3014445480e701b2467c0d18431036206cc0928f5b235a26fc4e485190e6a21ec25989991336412c47c88f71a72204c8d58b07235e1c0c8d9ca7723632b5c4a951af8e6a0a443b281cb0d661b447eb91a8a3571cd443d8999133623e469c881311ee00fc0aa91ab0e06401418187ff07cb0f141f28368a35b1c2454890a59aba273a548c70909660a440e591ab214a1d9435986d1152235f2852c28f04ae0a4401f872d0e6e429416882d500060e3c0f9820d0a1231f41f683c506aa08ba8d5c291039605740aa90a50eca1acc36891a9841a0932852c28f04ae00fc396872f05a24294106519f9c3e036278fc7ff06e70bfc3dd40d980a222a445c80e701b226fc4e4851906e61b3478f81a3086204942598809125a24ac59f90d10e5a300a868c7650e06335c4389004a12f01fc5e44f1f81ce066c0738e3f1e3d41ee0738e3f033e022483d4f0d8282051c3668c95033e1c0c03f8bc91ce71da43988c0e86e703644e48051115222e47398433126a0dcc0688ccf0b5a16a42a7854d0dc604c4007806109f60c941c28e2989722e0a49ac051117222a4739856f0ada09846d4871d0bfa3d8c2a787a30262257406a8e1686e73c341b9864881b3039c02880d9139e24d454e81a3086206c40d981251eb61c2401f900105220a3c0e58257182207cc10686cf184312c46104c1185a21cb43b286b30d9e093254ec19f00e601fc0cd814121a124d606c89cf0a32014445488b901ce39cc219883b212e065403689351e8e36e42d6872d0eae3b3403786b3058638a4808876518222a74380884d10ee2d2a49ac2610ade15b46d4893502620354068864b0dce1bc47b191759c2e1e8a49ac2610a9e2e7c01985fd126a24ec3e183850dd61e8c1938e1707160fb284bc051117222a4739814b1e3f04f4556c261151b1d5c32540d980a222a445c80e713a63c7c36680d9034610c40d981251eb612cc4048709051e20ec898892b125a1d9412b86a7119e1cb46078a4f1baa2ab44f48a8d00ce21f419687471a6a0ad41fa40d981ce10cc06c875b212e1934876c13d0335425e3ad80e70336039c09e8c950e1236a4033805d033e022416d82d71a8e433a78fc9d300a222e478f90538eaa3d1a78fc9d300a222e44548e7320a63c7c073856f04c236a4384909705e6145c14882c3032a1d940e581f300da0874359824ca12f) (ReplayFast.packedGroup 6 0x173c0ca8cd90caa2a4417150ff81ce3d74868c2df05d2052c0448194a00313ac33580d90af13fb6275866b1fda15bc6678f389d5340047548f1781ce01446e08d9f084d12b617d84ad06dd3aa68008da9025a216c275866b01ce0144754909b1a1a109c4458be50a9a45240368f17032e0534171509b8e821cec171909b0442109a84dc14f0a3210cc1f983f5032a0e3c022807b237627bc36586829d5340046d4812d10b613ac33580d901ce0144654872d1a1a109c4458be50a9a3aa4827cf17229134360a7851908663a7c1fa899b19e640240ca88f911ee21340228339202e3432800cda9025a216c275866b01b2039c448827f0f4a04c428c883b20121cb48008fc4a01333644cc899b19e61c3c4a688f90f360a440ee8c84a0032a44718ce3f05c52a4604486d319da12d480d822f032a074480a8981828e05045e445798e923f12098cda9025a15342bc80290262170438b8f628af316a431f8717104d13ae54889810af219bc06c8c6309d6368e5f18c2191ca2f4e38e8e3089d72a4406c85790cde318c4c08051085e04947ad8121036606c421881a30852368c27587351a1e25243b387690dfa1b3c8048fd70dde3042275c51910b609fc47284eb1332266c4a488f3130a24f437e8bd289d71cb439c8c1118420b4416b84eb0a6a3ee622184fe984307cc610820c9b4701442bc8429024a10bc28c8a9101b219bc631885b13023d6c08a81b3036210c40d180e723a21cd4687871d133625244c2846709fe134427284e11b461c0c7dc815d1fae30341fa8ecd065a3d4a7dcc7030a321cd44cd8d0f007e34cc0f9820d00ce30642d686b3045a073c6f088ff1202426a6f0c1cf1bc2240c2208d3915a6204c4a94de196ea3d4c0aa8c0c9b470a443b286b30d161a7c5ab8a77101e46c2608c6b30d9e083416882d704a613ac5724a918af204940288f5b036606c40d1866f01b2039c5488da318c61c245cb828f05221dac3b3825703961b3c39b820d1821368e5488579024a1c240288115036219bc06c91d511022fac5ab4a918af20494384805113023d6c01f842f036606c421881a30852039c28c828f0522095c0e58a912002304410684b1209d2a460288579085e049438480e708520a440e5851913023d6c01f81b3036219bc06c91d510b63fb46b88fb90dbe46a24c0c98100a215e4092842f086212cc7ad81b30362068c337842901b2318c5488be30f4a368c3668809125624b464a87690d4e232c5a1c6fd16862614225912a9b47318c5f18b9710b615342d4855b00ce1c742fe85b10dde1bdc168815d0e6e189a548c98100a215e4092842f086212cc7ad81b3034610a4073851915221b344048935125624b459f8de121a21cb439c820d05a2095c144828f0d2243fa548c0510af210a44c080d90cde318c092842f1eb606cc0d880e723a21cd46879085235e252437e8fd29303260402885791eb604940d981b10862068c3378429085e03640738a91239526060288579085e049421884b30e1244c40738429107626042bc866f00a206c47ad8125036610c40d18429085e03640738a911fda318a4c0c6cd101224d42e78b988af301442bc80e701b2368c8a889810e52401c6e08426a00f199c8ea8be511ca153480351518af2476c07385791b464544028842701b247628a8c051084e22ec4488be5044237042a691509b4715e406c80e71b46223c631915f80a2109c6e086669b4726042bc8da901b2457c6d18c62a2bf01442118427117622445f290750e6a36042a6809b22bd476e4478051084e036407391d99b8247563338c62930326048ea80510af2109c06c80e7044237048ebc6670dbe318c4458be50a9a393a4c0d1d500a215e4211842701b2039c6e089810cce1cd44478c62a3ab15e44488a9ca3a724b449487f11219473614b8b80a38701743f4507b841a2e027afc2db22b115e60738d9f0af23c365cb8a9d96423d7a2bccb2100a23c3409784331b5215e406c80e7153a1ca483d8c6304fe23945c1900709760d0c3e08d9b070941ee7868051025e15e421980e71c7e36a401f819f00da022483d82db041a351a786c0e71b3e3c328a0c98511ca239c27f8c4109c6243c41887a2a257256c27f50bf81b22f8c472871d130a139c4d48b2b16f93c3606c8b212396036459090bf16c615e40738a9d0336052c786871d239942fe028843307b915e606c80e700a2199c2bc812f1b5210cc04e8c631b3e3fb2790c8e50f8515e670f85789a9f0b0c0fa8f508af342fc6a7914101b2199c631912b01b2199c85f85191a9e45045b180e718c609fc1dc86fd05221e9442d8c1f1e4215e466c806d14de1cc40ca80b9028e2dd28a0c66701b2039c0288433010e065409e86552282318a85fcb970cce3d7e06c8c629a9f03643338d4f16c602c48e8870901ce0a44147851918c6216c13f8f210a9a36dc3b287390e623d7c0ca83f507e60054022838f1ffe077485f4f5f828e050476e8a2704d210f41c690bf00420f126a7c0d900a210cc08d812d03be470c7af86550e720bcc02f91d101ce38245e98d4e9f5b3eb46314fc98ad23f2448551d19642318c13f854d225216a28e7c4a11dad47363ab8b2101b2318c444827f11ca401c2fa8035233346640688130a3972e5c63151c981a206128e3c757238b09bc16851c382fe3d7a8d5c09b1b71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da40aa815b0aba157c2bf896d12de345c18187ba93bb014406c88a92332181c2a790331392360c8a48b010c0621ec39a8519117246bc38485c5001e46a404b85990b861e8c4ee813d02ba0b7411151af8a9e1cd43b286b30b8a46a600780971ef146666c191758e6a453a8a8c1e71509452643d8735029e357437e8b229b07014445480d91b0630b2895c7f506dd0dce4008372a1fb07cc1264e8d83ce09326c1c05121fa3a3445488b901b21bf43738261177a192c6c18601034e3d340b781ab0eca00e435986cf22e543f602888a901b243f4616511985b608341548ccb09ca2b9287ec6e921f938ee16d8e3aa1ff052c0ce50fd9d1a014445488b90e3e1bf4373908b0c96022c09e912f08593a3606c8c2900a222a445c80d920ea3f1c3738e8c9f8f03642b78fc7001d41d62e086010a9a1b9c78286eb0c8a036c2b69174a067014445480d913a640cc2138423085241d47a287351b02453c30185c503be2fdc7bc50c58da2077c6be4d7b8e72060c6bd4edf82f63b7a819d0330d9a354486250d18b8a2ed40e08a850072407a862c9d300a222a406c871d1859426e036808d18b940ce4e98051115222e406c90330c0e180c2a7854d0b6230a484d887b0e6a146459286ef0b8a1bdc3d1800f0ae2025c2d686e3217e05744ee50bf950a083417082d0a13721ec39a814f0c45413e5cf8a84a067274c38e50078da202b46be4fed829e445a78fc94d14a93a7e466884d1e3d147e28f90329cd70dbc1b6832b22692a4635990c49103157435e85928af3096c28e82c089d720ec5a5413191ea23e419d40d989d619ac06c813118c50f764a58974826304c444084eb0cd603640288a911d3e0f740d98579111e10cc85f457981b213ac335888102622a4474f87230af2222c5f288e5130a0a8427384ff0886116c73545799c3e15e27f1c74d0f113a7e3918f7d0f1e17f401a86f11fc52a462bc81311d3e2a427cac7170f113a7e02881b309d6039c6b482e30112088468a8426952315e442d888109d619ac06c80e700a2413454e8741152210bc2148431024a3d6c28d815d007e3a7c16182c1160e30341fa899b04b244d419686af079a242c4268f3593d22b1254ec7171df12a462bc80d909d619ac826865581ce35a22bcc051026213ac33580d9111215e40d986550e4609842fe8749006a0a848cc83dc8cab014406c84eb0cd622042bc81b311222e5c42d813101ce2a44216812f025a022c28c803f032a19540a0871705c6285c258878916321acc0e681d1045e2f2480a8b750d5e266a548c05101b213ac33585790366224409890ff0a0a36a2098c88109d619ac06c80511522318c54e81310e46401c1ee81b308663cd47ae82a09e6b1b6439187891b523cd4177874c9e6b1b640588db90fbe2d5254ec0d909d619ac44086d90e962a743c4413180a2220454881b3026213ac36c866b01b2039c42d8f35085a108c097811b025a053c28c803f032a01b45b2807d0b5a2d5c171855b101e1d04160862704b23e1279ac4eb11021b6433580d9153a1e2479a8be50a9a1bbc2fe4f3589d6036433588810db22a743c4872d00a204c4548885b0366421428c8433133623cc6618bbf1e1b13044784a9d89d61c5a548c4eb0db219ac06c8f34826313ac3358a9d04fe3fb40988f5a910313ac33580d9152222043918c63111e2e5c02880d909d619ac5b68e1f03652cbe03f8b3c91032a44275866b01b222048278f0d18c62f8c3d2885b00a210c440484b3085e06cc21484eb0cd60364073883b213643445978f94a1a31d4c7e2509b82ba05541f2818b05fa023489d504f952213ac33580d91e1a318c0738d9f111d2206275866b01b222046315001967a2b5c5a38f1792aa23344ba4e4f8e9632a2440ca9109d60364028874b195206cc275866b15223c34440888f01ce01440a78e4f085a046c0ca806d172a2d5a727c05109d619ac5488f0d110e2f8c2a680d90e9632a4447814f0f4a220442d80e70866393c0068f5d013a1c9416f82e916ae16a42fe8b2f096a1acc2ad85b110760fcc1fa86271d320e3439e892b125a11ec6a44e4fa2922aa60368196952313ac33580d900a22a4455481b31c612aa60288aa907ba3c5c06c84eb0cd62a447188aa918c60144800842711162f942a68e4f0db60a847ae904ea0031464219814f210a216c39180e707e60fd40ca838f008a3f4c4a486f1132a1e2447a88f9237a1b6a718c7230f1e1bc437789851fa61ef42fe4aa989d619ac06c8a9118c6039c028889104fe400484d87a521a20f7427580e71c62014421984b50da6022480d81951ffa051c0a08b3d146a2aa418690fca1371c8c72d500181b213ac3358c6304fe3fb40984a9189d619ac06c8a9118c53b0643d909b1a192a46275866b01b2039c028885b152210bc214843103660494259883b1d5232a4760880922313aa628c883b0e5a266c67988f91a7221348044a9190b63aa4548912b1e2e4002895c4eb01b2039c028912b084604bc0a78a1b05c62d940ca512b807e039c7ae82df05d2426c0a68e67237e109a800ca911d5213ac06c805119524004211812f14361d32800c4eb0cd60364654872d007e039c7ae87250f261b6c3a686ef029a17f42a68be51cce46fa548cea910b613ac06c80e700a2224413f87a51fda400428c90ff085a04bc259808b1012) (ReplayFast.packedGroup 6 0x1d943538e710a2e29dc6078ab110fa3c947d383f502020cb42754f2582a2055c15a8bc902020a3a782cde1068e01447828f25085a387421150b98e5e3f1a792c34700a23c9404490bb19ba109a792c347050e03640289199084e42c40a790b9139e1c7c8ab8737033603dc0758c6b1e49455e8ab90cf235d46661a3828701b20144219808b223e46644e7871f18c214c48d7c759194226e448884e70892455e16d81e91de1441e2d88604a1a303ac4f750758eb20b5281ec6eb19413c166f08b2118c603646168287068e455c4e74de1868e0a1c06c8051172e3c14218903d0d9e02342588cd30dfa1c24118876903961cdc6f0503d80a23c141438b9717c6223c45d80d9207a1c7c30186070b62154c83a90d102ba2232868c2e721a140f60288f05068e0a1c5cb8be3117622e406c87091f3640f430186070aa61d9c83ac73705c22a140e085c5176940f638487670e121cb439b82e10ed61acc37486010f7a154c49e8a850dda26bc16a4f05868e0a1c5cb888f029e31a4143888f172e053c1a38be300a222ec45c80d91e0a30fc2164fc78d8229da782c14f10b610cc85890b9098a1c7c30186071c161ef42a9893f0b8a1bbc37b89af197a003c1c2832700ca018416c851707e9199e4678afa868f0a1c1a3888f0cce3c144df8c629e0b01441a38287111e10a421184270cce036463189cf223e3c121a3c2871f8e26fc1a3866701b2318c5f1871d16013ece3778fb29f9f02b436f85ae9f8f01441a38431085e3f1c333828701b241d48838c63139e12cc8d786030c0e153c81e815d0a2e1cdc16082c323aa1b443b28e710e023f3c43c832d07e9475612b80ad05ce070415480dd03d246a428086b309a2139c27087650dde26ec38088f3125225c44688dc704ce289c5278205088140f616e8a851f62088c04b800f207a2d028d7d0750e3d445643c89e8a20f41d41a3828701b22f8c38f8b00a0eb01441a38505085d3ec654280ad05c207021a3c287068e26fc7d8505d981e01bc03d8bc89f671bd459943479f8e053c333828701b23ecc30186070b62153c2a68be318c60d1c88a861e868f01447e38287139e41745f186670e5a1cdc1a3842d210a171437b9075001d42160438cdca0eb0b6c1068d2509ee433a1a3c7370e5a10cc2e285c314de003c7bc87a30ae20d1c37187e905b608344d08e4aa0bb417435b8b1e9f67199c14386fd1f66318c4e787671f8e0144397871f20bb367c07d80e901ea10b466e807113de45827d9c667050e03647d94fc781b230a4143875501b2199c1438b9720ea3f1a7e4c7c3224223b27e3c287172e199c7e386e90c893ec633380d918c62f8c2a6871d0c0d277606c8c6317c6153482e428780a20a1c213842308523ec488389dc9c43052459b49dd81b2199c1438fb10e6a27748a7860715c315345f28c628a8f22446314287a10a151c0288e210cde10bc7d889dd01b247a41438ae10d9e3542570c6030b62181c43d87351fae0b843118d0f027a25240e08985013e3da2143d08501b2388433791e90c0616c4303854700a214642188fb110f61cd44ee91d50a9e20a445387c50fbe0a1c60c91e71a1e266c4a4898515c22e0c2378de102ba3b347e486269bc30b747784c19815a36e2143c9dd0a8e42148ea8fb101b2388433791e90c0620a445387dd0f8a014428c8431085e21ec39a91e71a1e266c4a4898511ce13fc26891af18322e6c5df86b30eca1c0c143822d08fa1abc7a9428790f60a1c6f051afa10a151c0288e21085e46bc7d851e9a10a1c728f3c15b06560fd28d7cfd705c246ba8f2c1a71d1a2a128d7c66f01b202b436f904f038142160288e21085e10c43378fb101b2421439a87670dfa180c30385b10a7a46ba842d0850a8e3ec443d873500a2388428c899b11e610c433789dd01b2475458086030c0e20a445385b10a9e1f148f286b3177e24f423088f0a3cb21ec39a87650e121c048f28627181a1aac7a951e5827a057416e81c100da025c056800f23c712c4118914983962d02842c5471f6221ec39a8519133623cc4ee86fd0eca1acc5df893d08c223c484291d48a8f3ec46c680511c4210c42178fb113ba03642a3511b8382181c2a78a848a8f151c39a8d0f1292446c5808fd2a2371c742a3c4b30a3221ec39a8d0f1336252c6b1911b0a8d213609e8dbe8a8f266c47b892d0d86303c66c8a5b109a0bfc3dd836f0032151a88dc7ff1242446c66c4a55839e2952710cfb11c423ec406c8667229147864788cf0a3bf31748eec5c11769476e17381c098d701cc6354fb19f62476606c8b211859474617f836ea37f09ac1684f2b812e3caa7d8c9dd1642318c374827f111227747d886fd1642036430087bd0ed61acc678893d237b121c4524fb19f62455e3668c08a2ab082c6738a1903aa001a7d8cb2113ba3ec4631503394d62d1a7d8cb2101b23ec413f49dd81b2014445c88a9206627244ee8427084610a48ab873522ea181c30191551b82022c07580f7033a0524792c9ef0ece3c943b451558a9e15342e2800f22aa170c3d151558ae245548d551bb81ee27aa8abcf05185a022c3749156a33303ec6e04e8d85b63a328abc6fd21153c1661486e91b0718048ab8f0493bb40cc4e48051115203646c19149085e10c48cc86070c0614f42d889dd235f21ec39a87670e021514311861d1a1e)) (q (ReplayFast.packedGroup 6 0x21344048d01164236d474d8ea9011a41b2754c2ed16d93a6e5a18d01109a0a1c33585b716420144218842901b2146443d8e1d0c063a6c0468ead13b20bac676815d039e07341fa832b1ea13a6e1768f7c9c3b1cb43a089d90f1d34361768e5a9a0301442db8431109a20242598429085e0a1c33580d9138e261c28c85cf1642180c30385b10a7a151474f8b4310f633643a089d922f921362db82870cd6213459080d91602180c2d889dd1dca2c848ec80510b6e10a40ae887b0e82188a5e6c2ed22f5286e07790ca93bb27648bc484d80a216dc2188429085e0a1c33580d91172271c4c38519109a0bac39286030c0e16c4680853d0a9e151474f8a1b10f6309c3a091e71336412c31388f713c1213602885b708520a1c4e38519086210bc4c388b90cd6036459086030c0e16c429e854f13ba286c43d8d0d1d3e2f340368081109a088a686c87b037227643c285ad0e8205742ad8626979b01442db8429050e271c06c866b11722c84303854f143621ec4ee89870a3210c4259842f0c0616c42a2853d1a1a1e2c8d4872d1d521d3405c899b0202309c5e6903b124244ea686c0510b6e10a414389c701b219ac45c8b210c0e153c50d887b13ba146421884b3085e261c35985a5046239c411181cd1099286e7a68f1293bb0a1c33580d90c060bb405686db208e088a2dbc0510b6e109c50d89dd050e19ac74d8b43164203647158d0c8b6f286c4ee82870cd63a6c59080d91f5a14f42db8d0d8c060ba47be4a1b9686014470e805116863c944eec05116860a1c3358e9b1436109c2168d0d16422b848068ec113b9400641d8e5307960e3c8004ec18a2e053c43d87411aaa0b0458383f507e6412c0fa81f7071e0ce41338c671479343668682870cd63a6c4ee4d0d94360a1c3358e9b1642036468686030c0e1bd42a68fd29a1b01442138b4310f610b407d82870cd63a6c5908ec11a1a1cb43c7500d85d245ea570c2df1cbd286e50d82870cd63a6c5708fad850e19ac59080d90c0d286e143866b1d362d0c59080d900a210cc30386030a9a16c47d68a1b22ee40343a088ef1292343a7d6c0d9050e19ac7d686069dcb2f8c6314a1b8a9a10cc50d86f511df261427c88ee9d372d0c59082870cd6036402889c7130e180c30385b10a7a3a6c7728427085a21ec28c814f19ba066c03f807301d627bc2a283f30c4618841de83c10d4a157c2c186830f36233c3dd4ee5a3d22d0c74d82870cd6036459086070a7a180c2d889c723d616dc77291f3829a30fa772c2e91dc947ae0458809029e21ec31185950d6622128f4ce9b168601447928e1c9d370a1c33580d91642014430185b10c0e271c5a191e923d6109c0a7851910f634043a08d5507ea189c825899b009e11e419c86ab1d3534062a791910e9a340416f8445088614d413785c51a4a0b548f7c05f001d47ae8f482870cd6036459080510c0e180c2d88987138e2d0c259900d084647ac0a6851b0e82355416091ef010e347473381f501ee03ac0848bc9046247c63658c0ea3df0ba436d91ed8dde1e2a8f5c4b3232246240438eeea01b053c219851910f645dc3a08cd123ce0fcc313899b0a3e412c06486ab201945de2a79177232147a65a180511c3a0a1c4c3866b01b22c840288603138e2d0c50d842301f647548c886db029a065c03691df8b8a3de28eac0fb0441286e259814f0a3221ec50d8f9923ce4644043819501d203d45e48ff30d961afc6074ff3943a39c41178ff3235f1aa4105519985d2396a8afc7e70709455e42d8c62a1ab0a3c148825b04b213ac59e82f592f625dc56b82f49f4f2f9c770c17f1dc1286e2198a1a9e4b022c66e8ee70845387621390b108592d0e8ec8b21850e1c5a45dd1e7041121f607d814b1ccd19be0e081e71e99170e1b6836f065a0bfc5a340ab8e122aec5298baf09ba0a34055828e89d71a5c22b8c76868f008c5f64287868e0a1c06c805109d626fc43e85c3085e19bc2188c6317c630843d2880909662c84366892d0ed23254465872f1685170e14384eb137e014479288bb0846223c2e184fb17062ddc4888da392b226ca45dcf25068e0a1c2758e1d117643546d189bf21d23e9a86ac4eb0e520a1c4df834701b213144ac8985170623944888be31f6626cc30284891c163da485dc0a5070922ee0288e1d117610b22e1c71d12b22f4c8a088e51f66170c855c90f0f453e9e3708c411655368e4df8da29c3b0d1c14384eb137e387443e4f998a220ca41fa4f25868e0a1c27589bf10fa01443668f2521aa10b2792c4eb050e26fc1a386cd10fa014445d8f2521aa109a792cfcd1c563c163ac826f215522ee2758287137e22ec631887d216203ec8af4de18eb2256465048bb868e0a1c27589bf10fa036402888bb111e2f8c70e842d21622c863948607141b1ef45e9487d9642472a275c347050e03640288de11e0a10bc214866f0862318c4e784eb096620243668769192a1cbc37e870114ee180c303892d1ce216c429e897112da16542c580850abe18547cc8b47071e2092275c051086212cc1a388090d9a10bc2148287125a173c738892b11a213ac0468231045e0db41b7847d0d5e0cac19682fd121a2afc5068a73000e0794077883a89d70144218842f0cde10a414380d910fa30b414383470d9a202425985cf09d61c7a43ed1df1f1913ae259892b0e12) (ReplayFast.packedGroup 6 0x49646a2925f0155498627c81f0a4bf095c92ec76b0d6609540e5828ca1731d9c85c876aa4a70a442f2853f03c531ee0b891fb05a902ae036808d010a01e4045835f06b2126425984a5247631e46a2925900a202ac0838c7b04ea0f1263dc42902e2071c3318d5d0a6241d2055c42f031a198c036849718f61dac3b386b50d821cd453b89cf015531ee27c876b0d661ad4360825314ee083c63d8a52a2a30c744f34d45892e4964137924b1a8a454439086e724a6497c21781bf150a079c5c0925b841e2dfa8a8c49704de3514028925b24ba10bc09182a922a206fa92fc05124bb214413a83c6a4b709bc92a872d0ec13516214817118e635bc1068d452381496602886fd0e0e1c141378f0524aa1d5c14d86fd128a0aa40f38b83150a083c0df8d330852142443d827507dd495692982a903ce2e0c542820f05a1494e6b7811d217d09d61c68274a48723944c24c79a4a61bf424b806d011a021403c8499094a48ec0458365096631e4925925500a21c144e4829b2496331433181c1027a3d340b781e721522e04154924304ae089a92bc12504c2195c3015255a4a249543b487371587098432b8ac2a4ab1c1457e8944a4a7125c036808d010a01e424c84a5247631e4929524b8d6a492a929d23924961daa928c12515fa048a927c71f249b2114390524b8d661b0412982550d0607a40f389ef190a02e4268800f04221122587c4d901922c3a924c6c10ed5491e28b815d058149165f58254a487122c48882111ade490692086eb0dce2f0a920c2a90df21bcc5e1523f82a6188a91ecc57139d48ee2528499011601e4042808d05da0b9c63c82e0a4731ccc918c6b50ec531e69188c79246f34b41464c7998f248c63819231246a31da918c70324621434529923514ed48c66968703051248c467292358e6648ce35a8768a4630afc15d8733245f02ec59b522d8e721cdc5cb4ca3851a328c3b5522383d2079c224800f09a202e45874989976a05940929223219e07a44c4522384d634cc11a89898e3e092a1f3c66d13822db21f2c8230b763e1c1d142a19af21adc341429b81ce2e0c15282a107ca0a6c6cd8bfc85372e0c27a829b054a251415083e507ce039c35989890916083c24982111b52488c6bc86dd0db635a43a492272457197c51f522790062bf2911c6b3244633149135229827e2f22913c9590eaa26ec5e1885b17d226fa911c9c10e962dee4ac8bc29313039c6cd8b8088731d3416843e781ce120c24384850972120487680e71a6638fc07383e71312035400783b7005220ac126841b0872488c4df8b7aa4471acc6e08d790db5262620e8413087235a444843e78012003409a80510872104c20d882b076d0f965c1846f05422514152829b09ea044408e8d6f024a2ed4108824d1702125c5728483090e12e424083e707ca262469ac805116526265b5922508522cc4753841287cb1acc01f80e7244e34d40358d33131205740a8856f101224b41f28b3f05fa44d41c683ef079620f46ad49898d66488c2b7880907e624b41c6838f167e26246df522781ce04f45428f4d2447145c35983f307ea0e341c7832d1a72213c6df8989198a1b6a4c4c809010a39aa1f3c6b301ce216c91183e7137e368a1f3c85b2446489401f887710e2146443d8f4d00d634cc2b78d391012213c49589e90f36262491383e7077e0da2913c3c505fa0bec4f78a5104be137a912cb6b0852106a911c80515f9488648c89b2a243118c09683e1074e0ea400787a30aa6448290fc86b10d2060a90ec48f059d486e2d18602a43308fc90bc7190f1948560f38237208e34ca909c177001d48463488230a41f210c906c7fb1169482e42e9209906e22c2605c7031815481e35c86c514ed481633e8a170f19480e3a6878ca4031aa467351ff927a1fa48fec8e50f4547ee3968766a3f3111c222800d02ee0ec487d8a99082547de0cd819f0082058c03d91f5956a28128f5c56f001d47a651b830c877319441dc51d980de01ec59e44ef81be13ba8ebc21705ad46fe3978762a35301b41c15103900634426b5cd6b220545f636581e4a2f720240458594a2f31cc453b517788120e0a865cee720db01f4038828f03361d9c3b580c30e621b0c59b504782ee3baa7ffc0510dfa1d9c3b587310d861a0c79287209ea305e48df4f2581fa066c0cf8141028e27bc63ec01505212d0e897819f028e0a443b5801518fa1b0c7ff4b218ade19ae04e85ac8b6f214407f8d970bda01b4250c53d0b5d0a1e250832911f211fa06cc6d91f110146143866b0b6e273463182870cd63c942db89cd16422d0c754805108623d440468fad085247640ae80d90c0e14f42178ef905d6145c42d8be323ce0fcc7cc87a5071e0e346df9135020207340134b43850e19ac2db89cd1e4a3eb402884291686057443d8b211c3a03645914fad93b241327bec4b106dd3c960288b431e4a109c7be814d1f5a40ee043819c9f5b01447928423084e0a1c33585b7139a2c8471982e901f6370479282870b6e27348eb8b429efb01447928423084e0a1c33585b7139a2c847308e5f23aa0b8a792cb43029e3c946348f51850e16dc4e6866b16421b643c480d922453c96143866b0b6e273459080d90dba448c3c44f138db23f8a756c7490f113a6e3db897a9a0303d475d484da1b6356a2dbc2870cd6036402885b70862))) (q (q (ReplayFast.packedGroup 6 0x1da43b386b30d421bf437f870714ee2b5c56392e703ee07d436886cf176e2f2445e80a309ba032c05e85af12a614f440985e6a5cf00246b781e705ce0aa2972c7690ece1a8437f8c0ea5c71da43b386a10dfe303c970c19b033a03b40388bc88543014439c819b033a1da407680710d8627bc1504283850622a439c800b00a2350c3b487670d661bfc38381e7251e2ed417392df97fa2e0a947c0112452052c0a68c0f11221ad494751db9ade476a141c8a924f61ce40088283009207e43b486c50d06303c4f7922902a23b662148c12850712c439c8011057e030c3b487670d8a1ae414186831db208a296dc15113dd49ee39c8e1aa4f312245bf40b78386071405b82e69f87070c7e181c4989f07dc0fc8a4d189d3b1e29f85411695339603c8eb891534afc9618ce5137e1ce47638429085e22a493c927b25b61da26e9c56f1ba54b762b78e04a5b71acc36886cd200e0b9c337c0ad0ade45cc6b7866ea5b33d340e0527b8e72146c6a8924702ba21ec36186b7189a0fca763d2c319ca26fc96c8ec724f31ce428d80510e0e49e408392930da21b0c35b8291051e096453b8683181e291c50a8d6d079a0f14427883d200a27a443b83a29d8f4b0c67289bf0e724afc76382e724f61da2763d2c319ca3b1c4df52d999ca26fc4a292d78e724aa27d5c0811f55339602887050ece4afc02892c30e0a33944bc8851085e39dc91688c299cb01446728b349db301d44f74ce5a57648b439b87330e5a014438292c3096639dc67489d3257e1b4436186cd015a29dc4e18ad714b24b6c4bd8ed925b2248c4aa843f25ae339296dc0510e0a20e44288955085e49c421e84dd05ce0a3c0818ca2a5b31b3436180511db2255428684dd057604f432585b10bc617a400f85489db3014440f8ed90bc54b5e021804f06d94b5653b92d395ae2552961d2c300a14b46028899912f2216c42892cf885e230a966c1f5057d4b2e7288b3f11c14b26073810723b54b1e5299135167a04141e652c5885e49c295fc051257e4b0e4e489cf25831c1462b52bf80a24af44df851b0e724adc3b38d790dfe1adc607868324520b0c0cd819d008603b44f752bd80a24aec39992bd256e2cd49149136a57b014459a86c30d06066c0ce80ed00e24adc4f752bb9a86014295cc0ed16794ade03e80f9033d4ad65088e54a567312c1c352b1918219ec4484e79810e43fa24fc49f1cf12fbe1b683670f5a0bec5f74c4d8192136462652af90b621ec94752ad8cb640b2952cbc913de287453692a5041148a60a2922894fb277c53e52ab8d0214fc61e52a980a24a9e3838766a54b303443d85baa2f71b348bd52a38a861652950c46903e14a7e3f380690aed4a7624888a4a5370e2c41843e5819a0f9294cc7370ecd4a5e5cb88c0a52b113c63b529384b60a3a948cb97251f196c63151538d8a454a946c8912517196c461528980ee3ada943c1d10d3147be12a825301a200c48f746198c32164a941c94b10724a0a942d2750f36252c941c5b310de2092940c1c7038a025c6b7527f9e5a35bc04b816f038d49f64388cd8a4f71b4493d508999d225e4844897aa4f71b3405688bd0392071c36688bd1ade018c80352798e0e1d9293bc663179d49d642588390f3549ce0ae8dbea4d70a3c9358290a4e3198c73e526f81ce0f32936c45112f549ae2278d2ca49722d4459884910da195a91dc74d05ad402e3858b3698bb1d3416a43658d76402a055c365092e126425984a5247602ac62e808d00da1b7412a808b24d2119492552698dba499e33b89cd18f249963738790a497023403686dd04aa07c401881cb01162e3403c808524964994330926724d21c4491b52699a5a07cc36e89cb24d22cf4529850d0e321e3439682bea4d307cc0a992170e5a0af2933c6dd0e9a498c90bc9cb242d4996925925d24c7211445a525d9396494638c8e32a49707cc36e866d038204f454e9223248a34b415d52458e2e4632911c51b0a3205c263dc9cb0e4638ca62ec08d011602ac25986dd24761c6c63c836524a2317263cc677139a1e4a62ec6dd18ba1c6c33691230f15317645a835f909221144a240ef8e961e32055d23b094a12641b2808d00da125c63c80ab01de0d7c62e8b81041e2bf45bf4c5d80da0234042807904de022c0f481e718ba2a1469991c719f219e40e081c7086a048a1afc49700da023404280790932129491d80ef249631e4137808b0e3e04944f282a903ce0d7a62ec20f041a488a587c759219e0b521afc26f0ed63cec6a8835f0e023c121c9c20f22250d7e6078bc90172003c85f83598e5a1da2077c0ab18f2129424c836506be022c03c8085011a01b41ac87070e062c3c63d80ef18ba0e4c529810b03c60a221c9c39317da0a2262ec3c1116903be1e280e701de31745e48f3b181d2c3e3838285161e0f1463dc12724be32d462e4359810a01e424c84a524ba02ac63c923b06b20d7c045808d00da125c63d9244a4bf10846395245a4be4914148525f961e039c05e8b3d000e294c50184d524be10841f783ed10da057a63dcb0f04ae0f1407380ef020e317459e8a5324be357421a853118f5497691d808d00da125c92e524583964912741c1131d05497e63981bf0a1604f40b9925990da0fd26a2c20d058e003c08f81be815731e491d84a509320d641af808b00f20214046806d092e) (ReplayFast.packedGroup 6 0xa3c4bb819509ba051c0a08d1888db196c947856d030a2e5c448827f11d6014423080870022214438880fd260a051c0a08bc9051e394c8a54461830a09fc2a8800b0cb60144537831b1cae118409b846c88c310b495687c308c223b2475c05101fa15440058009130e2d545e785a10db2371c216831b026e07b63e1803d11d607b26e3c4b50d6600445ca8433045e065418e804902821f0c84088cb0ef323dc49442238e321e220c2c74904461de432d928f0ada4bf4008800b001201448cb81df0b5e14f42a88039006a1e8c40785c70c9604f40c2875105c64c440c186fd0dd609541268bfd0f2203f40f989c7139a14641478ce91b8e230c418842d0716132414383f307da112c43b8d5b13d209745284dc780a2214472993031b8e0fe613490e50b7506163a485c70c964bf4028818522e60ba438892cf10a2230c1fc8831129225e2967c4231185465e3a482230ef2196c947856d25fa002c0048051259e230c631842d084627340439197030a052c32581950b8e03f43d18551063a1f0c27b88eca32f021c98985af0aa200e401a87a32622171c07e9196a627021c01580291a364c4638d826f25f54b3e111800b259e4c3e537930da5ee0142967c22300a203fc32d928f0ada4bf442887490ef200442d785510f46171c32592cf03064c3c8c4871126194c3e3a4864b0306014407f88510dfa1c6c986d19700de0a3c72990191a314b3e3a485c70c96002c00481850e92171c325813d00a203fc73392c284471de432d928f0ada4bf42ad80110012028c2d7853d0aa200e43d185c7177a4b3c111929b85da45ca111c5c7177a1d2432581750a2e4c34461805110a227344e387490b8e192c0ba843103563a7c3c582230dd64a6c1e5530d969206ac3c853078dea3ecc97cc9b112313f2676d91008ef31b6c36c928f0b421acc32d92fd0ab6004402888c318c61e1416989c70ef210bc21484310a3239c476d822380a2039c0798223027a05cc6df887710e21e6c6ad89ef03ea01d402a4edb9ce22144728883b0796394c1e69025071e1fcc1b1879b03f608ba3bcc65b18c6271c36d82d311861b6494785990b421acc2b692fd002201443bc8427085a03fc428883b07960f34812838f0f5a3f240378b3d146a2d1c18688f51db53f2636d82d300a203fc3c287490d66196c1569197032a18e40a5917e8ef3318c3bc82d30f0a1d2435992fd172a4be40738033032e04f432585c71f921e8a156c2d300a21c44147822f032a095c15681f3027a0b4297cc8c30016002402892f50f46171c325813d260a108c0c28231032a072c07e8ef0a5eb11b417c831d185703fc615446d807a1f0c23688eca51f196c979928f25ea1b643a492f90c8a171c3d185510b5200b47e492fca60b03fc0cb52f9a5ea196c97987490db61b6498392f90d66002c004805110b62e5c448827f0f4a15442d4806d14de028c01684b7260a4c34118822f233e3bf438d8eef05522f9c0c2826ea61b1e943598051096e08c4117919f261739e416f519f8a3203f40e8819519b2051c0a0919ea60b12dc3a48051147e261c5e787c3119610cc118822f125223dc47c930505be03f40e88195028e339a982c2ef12894bd632d92f300164bd45cb889104fe15442d4806d014e29bc05182830eae4c14984c13d03394c1602886b317ce1bd437486e3166a490e4e492428507145c14152f58cb64c1497a8e04a60b196c9828e04a60f00e401585a8a5eb196c0b992f511854c1632d92f30d66318c028876b0e0a1c1c4e489bf00a204f44e9819b25ff03fc4a252f9805200d42d452c3884e230a947c65b25e61acc97f928f00a222246318b3513914a3e32d92f90b520144979888925fe00d401c86b30dc64a3c3ab86450dd21bdc6b292bd85b60aa2947c65b11124be42d492f31c0a4bfc961803b0d66002c0048185260222a495e928f0a12146c3b4895917b54b0e32d92f311124bfc97c85a9006a00ec96186e319124c140e48b49049222a41c45305a5fe4b0c32d92f90b5200d497988890dc6322497ad2f508614b0e32d92f90b524bcc44492ff0076002c96187570eaa4c1428d828308614b0e32d92f90b524bcc44492ff0076002c326864502ea05cc28b930508624b0c141890f1f654c165a488a91276344297fc65b25f216a401a8039007614f444492f30e92193432285b10dd21bdc97f930503921e145a4530580a210bc0d582a90f1e041c98152ff8db6196c444800b0012014497f80872602061497d80fd251610b4631930380a2261c38888510bd54c062138f76a5ff222497f52f99112196c97986b3001601b40538a6f014600ac01492f90e92193432286e90dee4bfe09e805118c61e1415480fd032d4bf64c38c62a5f70b7c15452f980a21dac3828707128a4bde07f8220a5eb22a463152f38b5a00bc2d352f1937e4a42947c051251e03fc7728737050622a46e09290a51f3b9439b8283251e108c454929125df022c87f528f9dca48b445488c09dcb22a4028928f0ed21b3c77280871cf2365c976cc6125d7196c77b4ee5a51e22a414187690d9e1acc45e80a30b5e154477252e991524a42947c00b001201443b487670d661bfc38381e7251e2ed41739172a51f0044454928f25c7014497182c2a5cb10bc6c8428380a2004439c8283044e0b0c97192e504ae1ce400880511a86)) (q (ReplayFast.packedGroup 6 0x3bbc2d6431f805a196c028879d0ada1d2470285590c8a03746f885a885a7273c63142a3885e0144043819f01fa03e4076819d028e2f246fe8283a2a61daa016c65b00a24a3c2b6831f05060a7401682a305a610bc07e822085a74a3c2b6831f0cb60a74151802d1686039c110811e8547002c0048a6f085a0a561899100805b00b4141829500a21c1c00581df0cb600d4169429d91224b3a14ad28f0ada0c7c141802d0cb601445a1842f085a03f414a855104fe318c45490ed17d50a5614180510cb600b400581df0e0e0b4a141d28f063e00b400580090cb637ec5a1842d0506077c0f3829504fe318c454829d07b600f214ec2db03ce002c0ef859917fa2dfa14ac551063a00f2141c31f0cb600246fd8b43085a108c016834d25220a0c14e82a3128a0a54278887c869b0c7c32d80091bf62d0c217802d002201446fe834c9687002c461889104fe220c8a8434d885a22e4043834c90fb4a3c32d8c632522220c31b863f12ce1bea1a6c051259e1dac36286b9033e03b45a1819c853b196c43e831f251e00b402889450e0a0d345bf829d0c6a344c461842d010e422a689c63f0c86439231ac6350c7243921a6c31f001237ec1a68ef09687051c59b434d805a0c7c4a280510e0a196c01c802b05a50c7e005865b03da0d3443e831f261e029a18fc1ed0cb60d3443e928f0ada014407f90ed063e2fac2d7431f8cb64a3c1a681ed10fa00b418f8d1305b616645a14d1383da196c1a6887d00a203fc87681ed0cb60d3443e831f251e15b40048beb1a26432c14d50e585a2122c16a50cb8eae09bc851c2d105aa3b6e24582169a27196c0f6834d10fa0c7c39090a30cb616bc01681ed069a21f418f8b4380a203fc1108b4318c609fc18d87c30dc623925a1c6e3139121f600480a305ba35bc0b981c0863f21f402880ff04422d0c359805101fe00b442887050016196c0ef831f0b5d296e6078a5b0a9121f60058a6f0cb621f42d786b3168700b459a805090fb0144428802d0e0a0d340f6865b006a0ed407f831e876b0b742188670869b002c016834d0a361ce47728a6f03da4a3c2b6865b00a235e435985af0aa209fc3d185c71a8625744618831084e13d41da434d805a002c32d8051069a077c43e80ff2522273c4df870510a20c7c6db876a90fb07b41a6800b005a002432d8d6f1faa4ba4218434d805a014494889cf137e1c145e8405583ea01d4195815700a907b6016928f0ada196c0f680a3069a344c178887d08522d0c2184db194ee2b5a689c1ed0146196c947856d02e62fac2d7802d0d6635940284d11896a041c383828f05221d940e7873122f21a0c55d8a2d1836213c41e88e319ae24a260dd0191ca609a25f5c65b0aa209fc3d18aa98eae171c325434d83da028c0288107005a1c1c947856d0022002432d8aa9085210c41a68beb02e632241708035006616bc7e78b050d661d5c14782910eca095c16882d503e6083c60d8d110a0a26fa60dc5090e6214d414384eb09a224a449688f513221ffc69c8dbf107a030c60d4d118eae2e5c9838bbc97d707b45548431085200b45a1c28325d12aa6016865b03da028c947856d001611b443e8aa9038600d401985af049234444548b49172e0a0c4484aa98c86230a43ec009038e0724321817500662d24454910088db05cc68941ed805a11b40288851001607b40ef81070e0e196c18f82d288db07b40168051020e1c1c32d846d18c6230c4e489bf1686432c213446d83da002c0ef8051005a041c383865b112209fc2a885af16861b7a0f6c46d0016014409b802d020e196c43e827f0aa20884537831b03d921f6028870718c62f444e4446d80a200b4383810710a20c7c005865b05a608845374461a2f22aec965431f9b620142169cbeb0b5d061617c83cc805b4a3c005865b030a224413f863f0aa223ac236831f005a0b4c554887d08c10b4e016831f08da196c005818504fe1544475928f0c7e0b4c554c2ef147d0b4e0c2827f063a15443e1865b112211b418f802d05a6395c23388ec85a7014407e814b155100b60c2889108da0c7c0a5865b001609fc5cb85230f4a4a3c31f888310b600441698a6f005a00a42d08dbf13ce22e474cc71b0f110b4e0c2889108da0c7c0a5865b001609fc2a888eb172e148c42d85af1cae1acc16984b507e60fd476d8e99063a0a7c01e4e9990b60fd41f985510f4a00446df839106363a6276dc5510f4a039c01981291cce0e4474cce99125a232c3e142d3830a09fc2a8865b0b5e1acc72b800b11d60c7c4488b97251e18fc2b680110012014451f8efd11720b4c872431fa51e061432180090cb6028c18f82eb1ade070218fc18504fe154432d80a30b5e1acc72b800b11d64a3c321863f11222e5c2b6805122961e143bd92e5096a041c76d8bcf036607b418f87bf1f93261427384fe9db7004400480511db610c418d8fc8a297014451f914b038111b632d818504fe154494786430c7e0024028846d0146276451f81c11ade452e08f80330e2221445f087c288db196c005818504fe1544475928f0c7e22445cb856d00220024028846d05be28fc77e89cd11720b4c84086b30b42439697a80e700663f24094508185be371e38d878a91d7077c36d85ae88db014407e818504fe15449478891172e15b4008865b11d61c44230846d063a1f0c4658d19810e) (ReplayFast.packedGroup 6 0x22e43ab8be717d616dc7ef8fff1d6a09ac16d884d1a2614d4653c4ed0df516de5cb865b194e014438285b70505329e4e986de97d7014497b82828e571c1442885ec8c7722a4141802d0cb60144007856f0e5622e45f5863b17e52fae79581c3038e04e416e463b80a21cac37b863b0cb622a4016800f19ee15bc141930d041a46ac1688eb505b51cae32d802d25ba003a31ac0ad08d90b966b790508547014438288a9020e0a8c147897b183637a496542a38e0a1b443b242838cb60a847d482830cb60a845e7805105460b94150928b0546196c5e7863500da216c01680510db6261c57485ad001a02e431f86431be22fac388806d0a3201f403880fd17922cf414782911452291c0e5872b05c6052c12d83f321b60e82395c25722e62ff413482d509a214d231ac2a3054200b432d86350db62ba43958beb85da39f2574c00f03be259e2b785ac8e57196c1508bcf0c6a261c141928b0a320a8c02880b90e56039c08b80d701a2034c0ca8711028e052c1478291142e0b8c5f382d105aa344c0f98535050e348a395c65b179e261c36d80510e9217246f880fd0e220654147813d0296095c5f382e312ce039231ac65b05422f3c14182a300a20b9645489d3031a3ad44a242a385420a0c945865b179e00b4151806d010e3d340e18113001e374c31a42a390b60a0c25985190cb60a845e7802d00a20a8c17288a90da23a2416e87070e5602e40078f2b1ba50b960168f4d04fe1e9432d82a1179e216c14184b30a3201444c386090e2218d405c811305ca2ba468e83291a9a20e46ad81031d7518d67a6800f1e56329a151c27f0f4a216c14184b30cb60a845e7802d00a239e48b189870c6a003c0bf82a301fa1c445f5819501860a3a31ac65b05422f3c1419163130e014413f87a510b639e425980b902f218d45f5c71101fa06540a38d01052207448cf89ef045e1afc34146358cb60a8e16f917f10f90a0e32d82a1179e00b402889cd139214644548705054612c431a856f001e02e40bc88c310b62fac043819d256e051c5e4828297d702e4744811305ba070c036872b0d8a1ae4574832b06522dd4673822895d30fbc1b3838b1c311cae3b28231045e1cc45ba832b00920fd231ac65b05422f3c4e68051139218d43598b348c6b196c1508bcf139a0a8c02888a90b5a169c716865b0f3e1f043ab86351e5605cc74481af0e5518d6036915b033e039c4f342a38cb60a845e789cd115200b402886df031a0a8c8d58de30b4e18d40078d1b04fe1d5c0bc8dfb0f821cae5f380e307c10a8e32d82a1179e273402888a9031a2724016856f001e230c13f87570c6e1e9439542a1805a196c028842f05460a8436f831f0a323fcc42d827f111222e43d28beb069a052c661856f0c7e003c5aa8ae90f1202e417486fd01fa0fcc1fa819521b601f46ad4cc38dbe196c2d387bd1b663fdc6614beb9fe622e4444827f05420a8c36f831f17d6239449e8cf11fef12f44524beb85420a8c36f831f085e01447f988b904fe00b432d8beb1fee1d5c8d58de31b72169c0078d1b0f7a0b6c678823b1ea13fde3d2856f0c6e18fc395800e97d74b04028472b81721c1413c8beb01fa1cac68d86fb00fa01c44a48bc912ee0a443b58ab90d12115c4704beb9bf62faa7f9c2a1054600b432d8c63139a22a431a856f001e1d5c778c5c91c6d18d6016865b2356003c0bc8cba863f196c169cb9705a50a86150842f00a20a8c18f80fd172e00b432d819b1fee45bc2e4800e863f2e5c217865b1de20c7c95f8c62863f3bc431a831e99ef05fc67b484d82f234da31ac2db0eb63bc4016865b1fe621340bc86351ba92136426800e9fe7045c6fd884d8ade431218fc051166a4bc2150c2a3085e00b432d8051063e4adc1508eb5109a1acc792cb351289213642682db0ade003c6fd86349d6b1c1c3b3876b0e621b0c79286828543052c1504beb85b605e43ab80e51c6e259e16a83ab1a2614d231ac17904d62dfc1e8863501c921362d6806d03be067c87f875701fa0b6c92d8f50863f0a8c217802d0cb6014436d884d18c64bf477880fd0e220a3c148825703960c7c4b3856f013616b24b3c7490f3e1b6c00785c91c6e3c8c0ca806d22e61dfc37d84e712cd0c7e32d831f25fa0a8c778842f00a203f438882910db600b43d18beb0ade003c05c83af0b963c8c4188195129201f40388eb49de31b6c777c65b1be30ba443e4beb9c5a014243ec7491b8d213615188b9109a0ba477e484d885e196c15186db11720d340a5827f0f4a222442d8519005a014407e819507e60fd4036807d0b5a15bc5aa800f0e2202e4426434d942e0b8c3c842a3885e00b432d8051010e12c4151834d10b62e5c13f88891172146443e8df101fa39e450b8195027a2f9c77786b30db203f40ca8141046208bc5a18bea9ddf1ba43c44dfd890e116c2634df1a6163bf243ec7a50a32216c25880870ade18dc31f8643001e02e443e86b30db208c41178b4317d637ec1398d1987a203925f5c0fd16ea051c0ca4b4391ee1aa44cd487d8a3212c40438b550f121e4437e871b01fa0bbc14782911a02065468c814716ea2f245148ab904d2391c21f86bf1fe50d36151842f005a196c1a6856f001e1d242e48e791c6d0d36258842f0546196c6318087005a01443a48e05222e191406e81950dd2003c07380fd00ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c40787a3062a468c1d383e083272a9407e805101ea03ec074806d03264d7c3f688070ff2022403984c513de2cf43cd880f07b61e8c18a838507120c9c9b1841e87b713140289365070e0f6c1c25365864e0d049b1c5171ece0fd29afd08b154a2b740c9806d01fa014407386650b5a156c9918fb9268b19944e2871701b140ce3f587f7102a38c681985b8954b039c07e80fb2116014407480f5154a38c49a2866526be20149b1535f80a24c8c3328cb5116a22cc408886526be4d8e9b0803f232d4d8667e89f301214d7e2598071000e27bc51c879b0f5e1ecc493836908f60cea9aecb7708294d1607e80e701d203ec07a908b18c24d7a8cbc7172189258e4b18830a18b181c301854f0b8a003a82cc1f5045138c617780fd2116039c07480fb01ea2a940289059032601bc4f78b3d268a38c442f886910ca393c4e0879b0fee465a718c9ef0cca014445888b30f4e1fac3cd88331c6227043a090c4a68b01447a2936110b622c4459935d10664d129b0c6651e39416607380fd01d203ec07a908b20b14d7e5529322a6bb01443fb88ad107e3d129aac50d0a26294282cc2ef154a199402890590fd61fdc20c9355116220cc40a87231c623d244e093598e8237929aac05110be4c8a82cc4b505de2a943328051116a22cc4089059083220fc3d787231c6224b44e086b30a0e4c6220ccb4708322cf282cc85b0cca01444328f1c954b01444018aa5096a02243698f810b2622cc45a8b290f621f444089058954b0144401935526b222cc45a84191022014467e8bc9154a21643d88f750d8e1aec6075359a6aa022c036872300a2200c9ac935726a6141c329935b9c16181a9acc72300a232d47a45357883e13e42798449189612e41bf535580a2200c9a7905726aa4d5c20f935900da0f842718d730a054d66028880320ae067463088b5027a05148a58653107e39fc67e855b14b2164c2c786c70a954d5e40184b301160db461f919f116622d43e9814526054d56028880305f24d4c259808b06dd4d4e18a831106263dec00787171c164d462e28604a0af22cc45a931f10c620fc5a38b3d028a415a7bdcb7716ba2fc420f915d07520e943d18449122a12e47bd534f829606740398b3d269b22cc45a883f1ecd4d2e36386bb14ed4d263878a76a68f128c2578a528efb18043be8604a68b1fac5a3534383ea0b0a9a0c79b14920e7a99fc6651e294cf63c18f38a6770c54478533987e60fd41d08a4314960cdc55a533794921a0a99ac10905754cce39f899aa66334ac15d4d29a02e34a2997ca3906714cb6189837ea65720cc4585329900632d2993c1cf045115963cd8b4713de29942b28054a64b153c2ff51838e2e460a991c71718514c8633285aca63f20cc42e88ac82630db40988926a63b1d2438b878aa6370c3c51b879aa6331d243c553179a3a29da98ac58f0b261a1c2a553138ca640c2987c6bd181d4c2e5388d5b145e4a3a981c83313d54bde38b878ca5eb0fb41fa881d0741456e3db830ea117422c8ad814b0a2e0b041428766a2b74bdc42d92f5211603f402880f501f603a48ad814d028a452c44b8cfd0a361e9455289991162204c42c515ba2b6089c1428c56a2b74bdc8ad80fb25ea107c27984f90892312c5ae83152352067297bc0fb25ea13e484580f525ee14245bb8d7918ae1c0c1428227057e48a43508c0ea5ef03ec8ad92f5083e13cc8458449189610541d392f7070e12ec69d84b8a5ef32f470d8a6ea5eb422c7fc52e98c0215347aa52cf8f96011c4f551939066464a95fc41f07013e964088fa4a55b101c1f0515ba1163fe48ad528f86da0dac226830ea33f1fec8cbc83f116945fe48889b2a2b745fc07a80e9232e27bc0a6908b22b61d9c14282bd0d421da28cbc07118c145fe07e80e71e8a422c07a80e9011610644f79163a466456e7b28766a22f445c44b5153922245462798448984326f4610514b829a052c44f514191ca24f2862c623102a3e12845c0fd01ea03a407387370e72422c31d8f55218a4bbc88bc6510a9a3c3a862c7370e723d548628651195b153430085c11959431631d814b0e66445c0ce508b81fa03a407a80e71ffe43143af908aa18b039c07e8fff0e6603d407490c5222f01cc4f78f652115432e2c1856b0fa222ca862d0c50ed511c63ec805308e1431639980f50e06303c914819ca1171ccc3b586c1181e48a45e4905780e606727ffc7370e5a09847f94ff78b3618027f9c6511e133c243254fb990d21d043124fa9911e108c5a44ef18d2a008c63b4edb896612c436e4ebb8cca3e2275ac83710be22ba70cc8431cc937a61718de38ea61e326e9c9bd2281348e2238fb89a23157c82b4cc38242181c301802f0b62070c09e862298db04843348f1097d71a9c3e78b4a8c771ce439b889e8b6f0b6c85e4461a20201941c142a3805a22a47708cc30c760a8c2e485b685472fac01688a91dc2330c31d828300a2118469182a3020e27244df86d1183e3442230cee10cb63ec4056846d01ae22e432542a380a2214438288a912f2348c083828f0546394c41d895518da306a151c051020e307c382885112f6274c23082a29a47003416e8cf79ea23b6c4264461820e307c2304cc3805a22a4770865b112232ec016856f001e2244454865b1de22fae45487568b6f22a432d8a8d1152196c028863b172e) (ReplayFast.packedGroup 6 0xe8c524879aa79744dc3b453c9806617fa9e3c009001a04ca9e2c91117854f0e10c806700be193a9e0c74f0f214efe7a08c0f14ee4eec4218f6713d24ef63f588b2a77722d445887f71ecd309635b8c24a76f110c9db53b989c626d29dbcea3071211a485453b581620e229d9c85d168d4ec607c807d033137c636d86591be14ebe45a920b241e1fbc5a3468d8bce17a43468548a75b201445a53ab92962652013c2fd0a86009a9d3c6930a913f7e32f8fde9f0f13647c34ec19d824bbc19a814b274e1ce4028819b01fe10b44bf8766a74f4d9c76090ff01120cd40a593a72752066c9b390ff066a01440768ec100e601fc5e48a2910f61d04291814b0582099c26c83f2a753197c9cd53a79d8201cc044807f066a0144291814b139a261c0cd80ed01fe2f249d3873f181e1c2c4678ce912f625dc41c898d129a4ce29d3cbc91452148c16082c3274b099c21f843d21ad46d643891b4a7471c340e8828aa74321c45a3539f8a82213c2f3539d860a11548a3539b85d239729ccc7cd0fb2163a9cbcb3d148d4e564e69384a7272dd49c8c01526c14e3e388885112f14e363888290a7171a4c34389249d83052c9b48ec0a5af0cd496b53898e724a9a760d389066a3b0439c8523029643fc03e92e2a7130cd4760938b0cb64e246b492ff00a14e2e19a8ec100a21ce49c58e3f01fe2d8c6a189c8a7173b0419a814b0336014407f8b6313a625129c4c33500a24c163828d5c9d830cd45c893051d821b6443d8741029643fc03685ad254b156c3124ec1866a2e44952930510f61d04028814b1bca18942da855b10ae3b049c48b6503394e2643d8741066a148c0a5898718c201ec28f8c3aa54b4c1419a90ff254a2e444e68087270f1c6c80652a590f61d04291814b1cf23184038807d05820b0c1f98de52666032441192a4a60b0cd40a59387260a2e44028814b050603fc7338df0a60b01445ca930505054e1e19a8523029601440ce819b01fe10b4945885b04fe0fd418a832723514e1667d82a11b214e0e4248944a7031bf439288450bd14dd632c887ca69f21043cd53198e1e101219ac523029621ac19a83f2895f1c9433286db095d470e3fb8f4e866b43fc6a9936f10060cd4402934f26ca21ac291814b19534d8402283f4895f0ba498c4335a69e32a41c6839123860cd4291886b1aa64ccc9b287eb0fee4dc45a3879b167a01bc1998c85095e08a40eb8a76866b0cd4435806f1952052c45683c103290cd6654839110d64d3c9b28b3d066a2cf47a78b46866b470c6548391071a354c3ca87d7066a2b5c43585232117254c4ca4f958d9629da654d37b0296148c4358d53269e4dd49b2908b096a0fd47ca8ca9032a064c4fd804f05764dfe08482289f2b4d3c43585230e823e549234ca98112274465482ef26fb1c940978f4899531d24654537b82964de66f6819aa68f1a5c1164335a68e2d1c19a87d714a6234449353758296066c435937511614dde13382baa6eb03fc4228deca6e720d45a353718f9a07d40fb8b3d20b64dae3fd8b469aa7052c6a9819aa6a707e44854fbb878222c26a9d08b26d6064c9a98d5326ca39e487f806d01122b7403792ff01ce27ec3328b250b5a2e7c2d7854d086e3eec3d14a5583a2295262dcc5b0b2629cc530856aa6df21ac45951eb8bfa169c06b91ea954329cc550880ca6db1b64096856f0b5a169c3a48ccf0bea2f9a9b5c86b116622c43d38833108e4d94435852302960fcc1fa87cd0f364d3c1fa83f313de4ce402784d905754d3e0a5934ea6d3064c0cd4d539aa64d9e0c98e3e9aa7148c6a9936510d6052c0cd819d07e60fd445880bf008a211442389fa9aa7422c17486dd0e4e272c3c6874921160ba439389cb1c66422c435814b128a066c0ce80ff0cca022c7a08d52a66723dc999447388e611e411441db83b61c341454f8790460e847c385ba9f2b13644cc88b311623e5441087a713d2292c56a8a4312a6211c1d0508ba6a6422c9b2c14b0336004c87f535390d6148c0a583f3269f02fc0cd508b90d6470c84588b306ba43fa8e1c86b0a46052c1fa508b8e7221ac2918f9520ae416c02290fea0af11ec4cd4f958f9a22ca7c1c919137537b60c9894492bb37b44ae87a29bdb257c59640d98cca0362552cf83089115ce3a58bc283272a9407e8051211603d407d80e901ce064c8e1857320ae141c20c457380a23e542b991f3196a13e45bb841f09e62cac2248c4b12220e041c3831326a637b405a45739f2a0534028934f187e15cc9b1cb5d11361fa618a909c8ae7107c0a69363213a243c1a087e90ae60e0a9b1cc6926a54d7e1f083a50a054d6618884c11b42427220cc65308313e5632989c50e9e2a7417786dd1f29470e84580fd01ce4d7c8e143db8e9e3e520c9c0fd2116039c0c983db23873184991512190d24d6220cc72318590f6e0c990ff01fa03ec1ed80510ff2201c3f68193154a03d407480e7213a0c543d1880f0831427620f83e1074a2cac1c08c4b067e448422443db87b603f40288807154a03ec84e813d029a052c44e841f0682105c1d28b2b1b420e1c1c084490626244c8e180b4a13b064c0ce43db81fa01444038193154a03ec26283db033a04f40a6814b113a107c1a08417213a0e1a1edc0fd00a2201c55284c50ff21fb40c980f501f603a4073819d028a052c4f7841f1d46)) (q (ReplayFast.packedGroup 6 0x4ffc14882c30ec61a2ca08541382ba1cdc161541182ba1cdc0838707055e0fd443c940305fe501642783cca80727a460786a10ec54ffe2d988730c454fe64ac875916654e7629f8d10a37f1ad48df4c1d922243a44de9151130a1c6422484d11d864e749488c1d111d4f462bb806300ce0b620eec29103ba0a3a3ecc7d913c107761348ba7144e07745274c1d820e261437e8291051e4f4429e85e50b6a30729e8c9850dfa1f0c17c83c5071e30763b587670d161a6c5ed8c1ca73b2124373922b998e32828a8c4f922a143de4de8ec31dfe1c643908bb321ee359290cc08d0c5a08bc35685929127255c44989b2a3070e9c08d83e09da33b4420a50eb85d619b454e4ec38e3a256477f4c5b900e43aa412c86d0aba1cbc312478186d60fbc17e82748c5b201c04686cf045e0dbc1b68593116622d43b4804f0f66204430a8c5a881f26f46628f5685972e7c6788bbf0b5a381c488890f070a01a41a8423f889a4e7211bc23f046e103c50b808905c601b4316882504de0b2c38c93ff04f61be4224820f04a6500c9fb878110d626c262ac27708910b2e11f82570596315432942cb8112103c11b823f104a285c1718ec30e2e09843c787510c96191436e817f059615d44e886f9215b1f8c4dd4ec384ae315607e8711051d2096028865f04de1bdc07e8f23033518b611f8089011612e49f7423f881e285c04482e301162094316823f098a200c76190ad027a315416a50ad811248ac9fc423f847e0224171806d2306095211fc40f104a08dc50b808905c6022c03686dd10063b0c107823f0892501416a8ee126de25944dd93d10fca0e1c1c2843706253b0e6928c55a6de433a316c825081e285c04482e3011601b438d862d1d86349477484b918a93b0e107820d047e08e422492bd194e2dfc0078437212918b603680890e36285c17190811d86083c22492190c5a18ca761c2d11d1a3b82412d411081e0224045865f142e01cc03f9081104a09148c148258cbe285c840871b2752271c4e6898705c601b4988882509c242b4224482581ce1acc28c805100da0b54725813d02fe3b84107823f1bf600cc224885109ce1bec2d88385064e17a438585e70b0e504c7618391129621c44125413893a12a413a83eca82308dc0288a170cbe02241718a3f0e2203f4207807300fe43b4168864d0c9608342ba85b103361f142f48141281b27bc93a522b9b9a194a8c1ca1701120b8c03691830e363ba40f3820f041a003c6538448a30702242078a1705c6460c915871927fe200ca06878d26de2702a06c08905c6285c9ff840f04723494a02d401219d500e3c789c1280321ac9fb51838112285c1719401047207c41688039006204f40cd80fd0ca6460aa00c06d0112072c11b8a1705c6022c129820d03e200dca00878b0dd219148af8574a803194c9fdc71101fa0a42319c4e70df508de0368089046e500c9fd82e30c66095c13d86ed0dee11241078b81039607c401c803128021c4414654018ca617fa319c06d0112022c11b940327f6285c171940104a6349416886dd219e04f4319940503361e3c07e8716a80301b4044823728060b8ca008255281a07c2a07c65324895036045808905c601b412a8037041a083c207940b06a20e12a05c7e1070950060368089046e0834a03820f01164fec2078a170dba500438b86e90eee2f9c770940d06a2502c13f831b86360e12a05c85b2815503642d88892817200ca04c845115d501e3ef8574a8030224107844901120b8c50b9400a80b274489788b92059329e0bc85c9194e0b52a01ca1705c61c6c1378ee9041e50042244ee997023d4416881e71dd1500627384e10df618f416a53fb8112285c171871927f64ffe56e89cb0f194fee04482e327f54ff63ce88a2a7f7285c915885b27ed08de50b808b011212e42248237027a18cc9fc82e304f6138469253f9942e08fc3a890810e2e373607e819a846f285c04482e320e208fc11b80890116131442d8a1705c601b41268dcd2433138416a4dcd942e095c13692191b9a1d4437e871701fa0a3a90cc2e32432261c9fbc8031165103e50b808905c6060c2078cf927e70b5c16a820f27df09ec2244377936a0ddc20e440f81120b8c045806d097e103c234c4651701103e50b8183011201b404582e3041a4fcc23484bf27ee003c18b840f0b6e4fbc5f386530c9e224416a86f90f021ddc44b823927e203f409b8849007a14f43de85ed0e2226129fbc08900da022c1718a17041a4fcc25f818304f20b549fac463081f4fbc207864e88d312fc0c1825503d611a49f7864f04f2103c16a53f38112022c25f82e300da4fcc2e481eaa7e70224106808b097e060c50b82e300da1b742e482610dee003c16a831727de103c326865f244e4fc620f8388881f103c200837e83d7095412981eb211d4fbe2ba83410709418e67c82d705aa083c83153eda12e03dc5e450978336067c0209096a7bf1b34431885d192a1da4381917927bd4fae0f493e999f24f9e3ab85b6a7cb218c9de53e380fa2cf29f0c86311654f6628d87391af23094361920b14ee4f644cd886327bf2d1c9eec84327b71fdc45a53d9a416248466b884311694c967a3864b0ade36a499253d7828a01bc0cb53d5914a250a9e9c19b033e01ec91453258ca205ec31c9325001d4f463aa8f82a79f1e6c47c8c84a79b) (ReplayFast.packedGroup 6 0x129c116543584c2195c5f387570e92513c7e98051286a3d6c0938125012e16a42a69445112d513e1309453289e195c324856f1eb6180aa29c6e7289e514632b8c02a89f195c7a680a30242153c2d486410c723fca79acf351219513617f83c6a8971c044bd544994ee3d9aa22c2f1086a071aa0aca4f11fe292a7e9d41518520984a0a9445015a195c0738f5b024e04942b78e051e722f9c42d872d0eae1bc43aa8c190b52153444b805113ae512441d8fd2a893148c02889d71fa61c248989008a82b511432b82610dce1bb43258be70ade3d6c300854f0a9a003c44b941501c9511605686571e9a153c2d48f4d0a9e048432b86390c014be697c8b328ccf2d1c4f48a77158a199aa21d1311b7d50d632b943184c23cbc61454158c0215340288ff317ce3d5441587df11454e26189935109722dfa9a8cb812152123c1bf524f884205d40df524d8e5a1cdc7aa8b32a497256c57240b7816e453c39b924d104902de5da81111762027c9258945108a209439b80b7162613dc19187c126a1492e0db8847109226f48748b831d8620944728737016e25f429691ab96ba26ca05bc093013e2c240568bb502222ec405b88072356492c4a251ab976a02e40568845104a057443687670c461c048d54b099e9a1cdc09e8b09249e477604f81e705ce4b9c12b84e515ca2e040f982bc961304f439b81b716d621b431186250b62205494c86fd0baa049430186050cd2510c3808f691d850ffe09e88250e6e049417381b703920ffc5b5886d1587188c2d88403a29e180a1ffcfe507fe100c2108847137a3b0c874897d136520960928ac2836f20940db891b02ea3014173835f0cae0494a0a81c10842024c56f8b08980b4e24412891b02ea06dc32b944123ba50c44649435180a3d6a8eec739100e1d9c32b81750dfa511421081270c0647740e154458e0620dc42188b30ed2218c35a8b4aa883195c262842517622d44591cea31eb5246e0db891b1646511462b8707288219a2a22c91b16462094a258669289204f4a228d5ca8970d7c0db491b836e246c09288490245246e41281b712362dac43487390a36315c38187090e0e049c41b944119322664459876928961a7c48187ef1ea5512e41284c5084a3a8ca258b23287a19a49c482e6a89735bc9c48f5aa8930b9ca238425176250f40e386790249511e4348c2ea88b21a40db87390c46189440a85d5024a2c8c33494430d8235e2a21c55d1a22270c41f8a830e29510643487390e06510431191ab04b2089aa20c8690e72054c8d5861d1af215fc45951ab902a16e45349233149d330e3f68b46964721a44128739164610945d881c903860b9c5b58c570e0e1bf46614b2390d206dc39c88b3100e30642ad861d18ae16c42ea86fd0c0506de9c1882516460b9c0db91ab1d5e10940ba81c1287f2e8405651ab836e2c8c1738825022204746b78bb516d6071c9c1842522172e842b791aa836f2c8c41293830cba50fc0db8d6f1742442aa1fcb2305ce20940ba865d174250f62129429976206fa591d38316464e2432b4b23904a4e0c0ba8b23285222c442d8ba1271250d6a1882610c961b9c45f5429964620949c188b110b64e247ad8ba11ec12c8e9c18825098a2ec45a8938916454e0e43488b0964710940738f5b024e0cfc0c2837e904b21ac458942327062094435873918ae1bf4384870728523f5c0ae8127164550a69c19423104a315c38387090dfa2ec4a1490570856049c30181c3117e17047a6831313cd415e4358c570e121c0c39c851b106e266c4cc88b30ed21f2448186b51ea528ee21581c2904b315c43587390a361c0c38386690cae057431288250abe15846078a3b07ea415c19c5383a8462ec4262886b0e720b9ca1a943d17ee094c0f988b10e72146c161815d2706195aa1ec2e728462ec4a1dc739287550d6173942317621ce4a1a943b93aa50e65fb91e0a86f10ac0e451e1898a2bc41298bbf092622943ce91e0a86b508c262873917ee0b9c5d8825303e61ce428d829b038204f4161543388fa0822a18cc191f9e15b42a687a2a85f0cb4194890aa85b29241d083f307de055c196832913de3d4c64281d90602236c2528458a85350a460c542b89320ca41b454298ade3d6c7a25427901e1e8aa11d4272845508645888b3233e20cca10542790d61ce428d88b118ae50964b78998a84721ac39c851b116222cc3f78c570ed2266c4cc86850d3e204c4818f52a8431fbc3cd541f81ce04f40e051b3973e07c2481c43f120646caa0ec489069543de4d590f6a8371acc92bc76b0e12495aa0cc823071e16e296cc65725b1495e3b587690dfa1c1439b9256a82f124c4a14913892a106c209891310562282a0ac6571d61504e0ae8622a82307a486785b6a80b238c53b8aba954b251c5524bef820e0a440838bef087e501414783cd079617b42f488b104b220743dc83e520d716ec5358f6697df041c2f685e925260f341e588b520d6208c1ab83630fde0d845f75405820e10ec289828f079a17b42f488b104b2008434a860f0c26353c1008beca0d7008c22987b920d5500e4478fcb884e384a62fc517282605747e58707020e317ca0a8737051e096412d9411065644d419694052805317e383810718bd504638381070e6e057414793ff2822317e14887370e0e317aa0ac707020e1cdc0ae828f0652))) (q (q (ReplayFast.packedGroup 6 0x195c0b483208b7b014445a88b30f5e219c7b38a5d14ca3d2c57c4359842a195c02885f70c761b3c2de812708562b3c178835916a228ec7a683130ed21ccc1c484970ed62ea45948803116a1ebc347944911652ea625d8b7e86b3164432b81a5162217041ac864a959f164432b8f8d1752170458845bd8c7617dc2c88657159e0bc40b985bc959f2b3c028863b0bee08542c88657024a0b7461688b51c5f014436788030ed21dac3998e2f0e023c32717cc21137a25645928e2f0f4530b609280510cae2b7c6164acd824a195c5664acf8c7617dc32b8acf05e204945a88acd959a2c42567c4250b22195c7c6875b0a6217045678b111eb62d4231dc5f700a2164410a865717620b84173863b0ef62d442128f5b1eb20cfc865c45d16ed1dee91a8f411ad61dac360877a9ad73d04381877b981e29dc7a188b3116a210c7b3463b85c22ec402882150cae049c91b842b14763d34189863b0ed21ccc1c48497098a0904401803d0a7a16542c5892b125a22cc45a804721961f543d7886114ca2d1a31dc3130d9a3faa2fbc051042a17dc17087391aee18f22fbc591042a195c02885f70c76192c32685c1162228ec3bd8b51084a35ac0348f5a8ef721ac70d87390e620b7490588b31816334a31dc21524f605ca2fbca0d0429164610a865700a216443ef9453100e1dec31d85f717622c4436783590c8d17de31d821500a2514c403865714761dec10a80510b222264a2988030bee227431e86cf0ed21ce439882dd18163c367a08cd39e86303a31ec1b705c118ee2fb877b0b2222640b9945b0e72453a2fbc5f70c7a17dc10a805128a6201c42d86571cf6334ca2a80510b22227410a877b28a61fe440187df0fc222643e280e71eb6049431d81b100d608343678f41183e3c32669c051038a071c6698f5a8bef1dec2c888990dfa1b9c2fb8c5702e53c365a3877fa2f21da231ec6571e9a18f409086028ef716443ef86570ef63ce438b8f4d024251522fbc21500a2514c40385910fbe195c3238be7162217dc0e0477ba67a08540289453100e200c2c887dd0f3a51743bf877b177e3c3449e545d8b221f7c32b945b1e7128ee0938a3aa67b08540289453100616443ef86570e46272c72d945b267a3ab2a2dc21500a2514c40385910fc2195c7a6863d034206940d585ff00760e0aa2cc05115be181aa2ac5910f3a085432b86070c0618f40e0802f0aad514e42d944f91660142a20c84711594246029804d07e9415e1968368960b0fd41f9832d212118ee10a805110b6049c09288b31162201c423863b20ae2c1231dc2150c76386ca20531b8d2e0a4291bc1750842070a8d3c33b22d327c43cd4f2f86da0dbc196845300424c6a705d1690e85334e6178094960b30847aa495f91ca3d52451c72d17cd015e02b805d17cd1646451859104c2085432b895f00ae017479c8be7141b1b3c1ac495f9146098410a86571eb6180c37e8cd30e2d228e2c88261042a195c04f8bb501263d3408a94071e5e180a2c8c261042a195ca2781211eb6049c0928f4d007e257c50691a7205e3ce43a487170ab6019c03482ed0f161b74359945510b6014445691c3106e17f429e8e0b0aae16443cf8b05114624d4594892b084a10045cc868f0d2e235c47c8085246e0b5a8d3d44f12be28340908261042a195c02891a728b21d5ca2986cd036d5166a2781270cae085413081211eb63d345068be700d2216c02888b11166211c38e9454a34f014442d88a3234e203c35a8fc58d82303c6f7cf4311652836093885b042a3d5402888b11166211c4018c2092bf513c0908f4d024e3d6c130885b042a195c0288def1e721c5c034895f1eaa3f1442385fd138228327e2c0e7079a22b417c8803100e0e0c0d98ef892bf513c0288def1eb6195c0908f4d1e7201a438b826110b60854a2a88ad289e37bc32b821504c2048438b8f5b1e9a3ce403494550ab6049c02888470bfa14f470585570f3e228ca2b808d12be272c369859092bf0854090865704c21c5c2fe85570f3e1ef47ad8f4d1e7201a43a48125024e04547e28985036627644af8d231d4e14dc209545580a217f44038e0b0aae0e0c3cf88a3084937bea2781211e9a3d6c130885b042a195c02886cf181251543ab8be700d237bc8d385fd1c1622cc4039457884a0e0a6f7cf5b02423d3413086570eae2f9c03382150d9e04946048f550bfa1ef46f78125024e04845e98959134a1bec16b827b036a13faa2ad44f042a1b3c0928f5b02423d34604803f01ce098432b9453234e3d543aa8be70ab617f429e87bd0d9e01443b4873320222c0c76151a780a2228c604879f234d514e31d8768a89f098442d82150cae0144301871d289e3d340ba816f185e22c4423842b0529513e32b81c3042a014413086030e3a216ca278f8b0855513e42d8c2ea86b302430142158cae513c13082150ade15b43218f5b0c063f4c300543186a2122424782d89fa71bb42a7854d001e1e8c41580e49d3b07cc1164d71896208c2481c82112a9085632b89031e9a0852481c0a31d390856130944f1fa6195c5f3872d0e921d5c3aa9435015e16a42d6854d0dc6225c10a81252861085605785ad1206039c10a812692070bc40e04215815e216c7ad803f0a461acc6b88c1f227a2664691821500d60c9c1f7882109b6240c4a98ad3149e11040fc9445839e) (ReplayFast.packedGroup 6 0x138c1f050a58e121c1c847c4f309f226f476190cf089225f43ac93c49c4b21b46ae87071c49407e08f925f05c20844028842f24e21c1c6ae800b203e279c3cf8d3ca03f0c7469e4fc580a21c1c8524b098cba407a453ca2d07a30a4414680bd04d10846173821103ce09545c086b30dba496c92b89448423229c210842f05ce048c5858b09038225145bf83d11f8a08442e2c6730cda09ce4228ba084230b9c8478211001e09cc07285c50b92426e4228c74a11f506c1294fc585ce083c12991c7186a1b7a712cc2f0cd12c26453842f08423d344368a85035a0b9c4a28b090dba2e3412a805f031e03746e5912496132a1458488b0914f0b9c09181bf1c4a2a147a688a700be094c3598cc50db9229e71284f7114d38961738123039206fc09e8b0b03ce09545c086b30dba1b7c4a28b7f041e122c2498e251f8a2cd40d54fc58cf21cdc38f91dc9c4b079c173812324e222a439b92410a363b92453c2e7024606fc00780db05ce048c0df8a8516162dac7a681c9114e0f841a98b7f1c4a06dc39b89110ed21acc4a14e258dba505c5c64bf79616229c585812307c20d4c5bf8db3127e508c48848a7824619dc4548bf70f3e1e741f088c106a62dfc4538e2497ef0c8c1f04b0b88562ec42628b0b070e0e241898b39218e3f1409182e7037e2a1439b909b17ee094a7e2c42b1762131458590c707120c441898fc505c22a140df8df50226423a863c9cd215719dc5e7509b80ca42aa7e2cbb1098a2c2c59c8ea18e6e4aa259cc42b0cc640b2585cbb108562c2c26290c69617426c75084c5176210ac1c38389064e0c5458587a3101e49ec17682e705c24b640e19259035619743838b3924723f144338707167248e43608a77185a2d1c42088b4a67b232c67852598a2e057492c52d98a2e04f492c8f4ca4f70c9c96c81be961710ac5d884c5070e0e24585927b121e4cf40df81c305da0b9c17084f30e121d9c59c87370d6606ac4a1884517c14cf684d842b176213141c383271d424b6609e8a851e9a145c92c527ba13613145d8842b0c7a06fc7a68a8512361b74129805f070e42ae2478218a13713145d8842b1fd118f631e82ec9d4313145d8842b1fd210ac5d884c521360bb431e8ea116d6003c08983a721562ddc4da8b5d24570c541f050ab862213145d8842b0711426e2628bb10856426c0df8fe916d5426e262842b0226047c751800ea0fb0a4414780cb16e93d2e3ea86ab1695341e4208d069d4b216c4348ea5082d3b1627c875d0891300e38c8e5a8caf1d540d588490cae331c601465792b206ac3aa865721ee26f4424922a980726f47624657937a239c4728aeb219e164432b4aeb9eaa26f44dc8aeb21552ab64ad8bc28caf3d548748ec48bff3d54762459190921c1c5f74215839e0a420d5c051042a17fc1ff92d90eaa06ac32b859102423d3460148bf8962283431643ff835604847a685910cae2ab20d5c21500a217fc0d585910cae3d2c1ff81732136407c36788bea03f027c64448bf900e20963b4872d20f90ffe10a80510bfe06ac403882507fe48641ff927b117e17fc02881ab1e96002410a88070cae027c8ed81750ed2467c459876b0e663d9c651c70114ed0ffe45f85ff00a206ac7a58009042a201c32b86c10d9a1b3c04f919f116a407c1ff91da904b22fc2ff81ab1e96004410a84a509621264412870924f648e43608a7714a6096c651527b917e2c7c2ff48bf835622fc259927a917f3d2c32b82150b2217fc004805103564b6499e94490e66201c45a88b30ed6204437e927b117e24ac5948a610f9e1ebc5395449842a01442ff86570b223d2c00492d9267a1da293dc051042a17fc96c8f4b0012164432b927aa67b1b3493dc9bd24f54b6639c87690d9a1b3c0db4fef91ce3b0a45fc607117e14f42a98fef0f4549ee3aa826112b2191459987e30ae93d2e7a685910cae3d2c601501f80a217fc0d58215100e195c384876b0d6a29dc80f92372063211c45a501f9ece22ca7a5c65704c2450a793d01f0c0538be21a894495f71b240e88230959b1d3c6014a0d8962023435e81f9045d1dee3bd82ba8bff195c2ff903093cb218441988ac8ef71aa4160440f90c621745a543598e9e18e2190cac515f22bec3498c0e835708541ac81ab17622c4450683208357103c1ac81ab1e96164410a865700a23c543bd81731559103e99e805103563d2c1ac8591042a195c0928f27084a2b340e089e525b205a40b78e2f098a06dc0f390f121522e0435984470886124c2458501081d38be028927b1c5e51244238b8321d226f425d86e0a89322d4028533d86b208543668051100606ac7a585910cae22cc45a93dd0ed21cb41908b111e2a219c7b38a65267a1dec0b98c02a67b085436680511006195c092945913ca14f46128af8a46b0c341e34f4b8cae049c2158f269e2b05d421281c699eb25544ba4cc3a0b60fb231cc9c10e461e3a1acc3590bff195c2c881211e9a3c6a2fbd1c320090d661ac86571622170478a43598cae16441308cf50cae06ac0e086391e2906ae2c8865700a20d644ec85f70a36330c09e8f4d02ea06840d281ab10d60fd41938f4b0c720e0c38b803b0bfd3d2e1308cf49e1b1b4c8124cc386b2164432b8f1a985b1fe466145f786b217dc0d0865720612b3e2ba863b8fce0e0a2fbc3590e9e1644a2843218b22)) (q (ReplayFast.packedGroup 6 0x69c1738211176a044c6c380ad186a084458581a70356251413980ac834f069c17682e1042202b45858807203e084405681a705da0b845da863d034a1abc0898093013e26f476288e51ed20c043b3872d0e6e17fc7aa890f0aea1932180c70714f1069e10880ad16161abc5da811300da361c92e929b034e0c04412530ba80e2f9a76bc9c50ea61e42412c807185e22d442d886d10d64cf40d58825108a1acc552c9bd15490c061088bb50226361c0568b0b100e02e40368ed70602502412d8c2f116a21b443088670356210498589e90206150c0ed858f0b2a1a746074301900e1294459886d03560db41b7934f06560c044f74ed789323b5aa04c211176a044c6c380ad1616321461a81ab269f201c61788b52472219c9a752bb8dba1e4294dc1131b0e30d473e525d842213440568b0b253612642528c8524ba13cc577caef163d4976585929b093213442528a5104222ed40898d87015a4aec92e533d8dba21b44359408a577201c4f2919f185e219c4f4529b84222ed40898d87015a2c2c0368ae29b0f10847574ae38172134494d84f2914f272c57146af84221abc2178b0b015a2ed404f809315ca12f445384f3186a09cc0d546af9616084404f8bb501262b9425e88a709a2125c05c80ad00da13cc94d8b0b0422027c5da809315ca12f4453824704762ecc2729267257639f40ae851716fe13cc26880b900a2377c6c3887b1bea4ffc89e83f50d5e50bca168ac8a5772c2c108809f176a024c57284bd114e091c11d8bb309ca499c24b8b7f09e6134405c80ad00da4a6c028924d0cee1c4494c529b900e467c61789e506de0db44338e9506024c2a933ca851a65229e1d5842116d62ecc1ffc4cf153226d2108c21115ca0ffc028924d24ce13c43838d5d25760ffc94d88bd24ce4934217805104222b9427984f109a21c1499e8a8500221d9c39790b90ed62b5c3608683114e13ac9e2c97b12ee20e44aa533d85c206fc99e8e82a5770ffc926926704222b9439b92bb09e54f0620a915d121e0d3a94dc3ff24ce10bc585818d11522f3a933c3ff0dba0bb4933524d885e2c2c3319257031a171645489cc87ff0ffc36e82ed249a17140d58661108a349c94d88ad10d627149e0529b8b8a06ac926884516160ffc3308ba105da1b749e28b8b0ade3a0c64481c1253600e47a65409938a0d322e2c21107fe0bb45858ae528121714093866d1a4e070427890fd85da19b477c8869185e43f22e2d24d0b8a505e4348dcaa8130ffc38d924d07fe2c2c2e294091a4e19cc62a866ca81317144348211249a0ffc1768b0b2812372c6178127038243f617686dd0986413c3a08fe51bea07c487e45c5a49a0ffc1768b0b282e1714693c42105da40e469381c6a82f21b4a048dcb153950266178672a49b4934108539d81e216d4310939d0bc94f1640386731cad4cf610691fb20e10ffe1088ae507fe13ca934c65d191149362798ae4a47320d479f4a8189e22b921ffc21115ca13c41088b0b15ca1344384876b1ff21acc13b8a81221621141ff812724be21b46178669173e3ec2885c277233e22d445889790fde263468cc955180b27a456a427790663e9445842119616084413b8d1924d2301491c89bd22162a069e28a81203f4b6480f88b49503467c38488070fde2d1c540876b1ff21a2439986d6a217084413b92691a322c2c6029239137a20cc92688071162217c430865d22163a0c91b524d906622d291ccd1924d2084413b924d24724cf49e2c70912f621140d592d98e6e3fe293dc7ef10ca22ca926c21104ee49a468c8c051d8a23944ac92770d6624bc9268768a4ef13cc5524ec59d8624fc48889591d8a2612934cd1904ee2c2c45492570e6e34649548210a4af10bc93b5125911e222c4524df58a2e05741614d1985da49a417686dd04aa072c5c681f304ee08445858d1924ba37d489289c524831d2c3c851258a364494073938d024d44960e081c9027a1084161886b0e8222b480fc845035537d64038fcf183200e403381f10433110c10c4d19961619cc33088070a0e2c2c33988070cda498c17686dd0e96485a234c8f1242d09de17082770dba2e341068e8308d22c262178677039111a613b82e10dba09545c6820d1d062c242348b0b100e0834741936f24bd2c263398fb100723f3a315c84512f511a613b86dd05c22c2c4e287530f1a1e4438c87170cee09cc339427785c208445848a850c5637d4106820f001e112413b8b0f04220b845848a850c5637d4106800f022606fc234925f085e07047128b0a98ab21a440394088c570b84315846504a918ae920821088d32c2454282e1042218ac3ad8c5508d20b845848a85041a003c08981bf04f2172468c4c55a19e37d416a820d041e3154007462b96122a14170862b088a110c2328b81041a1d5c007811304f2497c29a82d48c572a1417082111bea0834107800f0892044c13b83ab09c20704072862b05a92c2617082111616002c08f925f203e44940b98b0924ae3b8c938c86b185d3b8e3ad90cf1dc6477292bc2e103d6490627c92398d662c7a8eed0cf0892139416a51258422449408f901f24be002c1708b0b23ba30d436f825504a607ac01c820f089209ec58781ad1f9d47764368d5d0dfa1c1c6178c6ca24b0b8408f81bf02e6407c92f800b161630d436f825504a607ac01b820f0892) (q (ReplayFast.packedGroup 6 0x1426cac051016e00a406f8283029e066c07e91ef25524a84225872d0e6a1cbc8678c0f0dfe3654874914117c626e2954c0510296145c87f92b701164b8c39b8282a543014436e86b31bfe1daa7f5c6c11302303a60ec9a91839365621e91ef0ece1dac56a8a7f0e5e1b5c34493c49b271c6c6f44cdb8cbe0d3229dc71b240511a643d8c9881bf10b44608b63089600a406f842d016e3b0426280510a762efc67887dd19560c5413f929d070e02c433d82e30e9a11a2655c381071212446c9453b805210b405b86b313461b7206fc4c5085a02dc0288ddf118234f45cb8315070204ec6ca867b0db900a6211853b01be32ac4608ef70cee33ec5c8842317ca0c547f592a100522cac1d283e101ce336a014cbe5062a108c6418389070234140148af4a543108c77b867717ca0c547f58cfb029a1314641926181ce065a655c53b01be3bdc33b8423242a2f9418a8cab1fd701b45b28fea9957037c225921517ca0c5429d842324c21d3426290d305c60e048d18cab2537312c22452618a76129c06f8ef70cee112c67c842300a22f943a6831d039e49840288ef70cee4fec11886b315b649fe25d9150a4c303f49c688e4863b0c7419dc2df2179037e29d842301be39a477b8b9123e60cea18ec40b02fa05dc6fd800f063a0f8219dc0510116346c252844b033e03e40768c9f033a001c5e4813d143228e419d8cff8e9a418a19dc43b24c24c3c21d822f0462082c2298cff06ce1fd419d52618d021b24105822e8a7714ec77b842301be4ac4028453b8846364402888c1111e1cd46ff87668813102419f83e101ce08546fd413b898a4ed209bc137001604ea29cc539088e14ea92ec15327393f4e7e9864a855b0ab44c35255a29e1c8a926c651264948766048716a3d719448f552198e76284a7d1c2db1f4506ee16d81ba8bff0ba42ff5215884623028fcc807243147be9d892e09a8b0b846a24c118d9a30427abc9bd1ead40b6216902c904f18bc4134027810a009a8e3d3810e4d46a6329936c9e2719947894241848248528ccc2dd24a946461e98ff4a1a700348694e7585d239d28b8c2db238d2b8e16d8ae2a18f10c48634c5b9006316a831c2db20c545be0a68fb8a20721ac95750bf81fe4b222b9c0fd25fd14864e2857283b7040c0ed42a18542108a1b2c73b06c90a1e29082869af71cd46bd43e78e460f9a4c4c2dd1311407e04391a8a00f1b348034fc5900a440a7dbc6532331387639a8e1c9f6b053c8b74f23829e3c8a5eec14f17b93eb633291909ee701b47b94fa18d9a3ed278ec6531e393e1e0c98d6886b3194c1ac4f3983064faa78dc6531e353cb666791ee9d8b197493f46358cba18d2752c52523f13a863368fac979b19cc5e64d87801242fa686c6611a192fde44f91709617194c79c4aef884a3e8254cc65d1e5923a63348fb6836b06d416e46af81923e1a01bc03725410eae2a088010b29084639a876281bf10844608ef724ae02dc33b888f0e6a386c45e40b7961602dc028924d01be17141088ef70cee1cdc954823d9a862512108c0b7085e42ac05b842f01be08f4926815d0a2e230442d821107160fca108c211013e2ed408980b7085e2f3c06f924d0d5e29e45fb423d816e493475080df842202b405b924d00a210bc3578bb50226027c58582e1031a2a1433b8a9901be06ec3838fc515de083c11e8d8707560ebc2248bbf19e223a43d18d5d121d2bbe13c8d32837709ac92d8d3281bf014406f89cf1f8a2724135925b05a206ec66581e90e0a09ac43d87350a122bbc1c583ab089212344a188cb11e21e944bb83ef0ec20cb435a86c11a2d037e75280df09c211242468bd7127d037e86780510756037c224820f091a0b445df86e704860aa43838d5c9d4b111422185351a7a230447489af127d2a6605b842f0422027c54282e1176a044c0498b0b074e2a6453c8cf8953326d4209921d1531389642d886d165b0e9c4da40b7892608440568b0b100e2ed405b83a707ff22d4459884510da06aa0ddc2430dce2dca05bcb0b0422069c21c81a9037606f40568807176a044c53c83ff16fe2cb405b88b4965b083c1358b2c95df1bbc0724ae3841e09ac69943ff8872124c10881a7035206f40568bb5012601b45858503088e134427083ff15c612642528c8515dd29e623183e0892729e424984390422069c0de86af161606a40dd8bb50226027c5eb8d871d8a08f40db8279165b039437782d094f3124c10881a7037a2c2c0568807176a044c04f806d137a0f8417c836b11662506193882590d63a92249c211161602b44038bb5074e124c9b789bc892708445da80df07560e9c58581a70d5e10e40d481bb09f211244128a79128224442468493284634ca53cc82504222ed41d583af0d5e239459687a2904b08445da80e3087202b4089809f0d6620947b4894513063594302482584222ed40d383a70d662c2c21c89451aca06ac7128ec2887308440d381bb037a1abc5da8113013e2c2c36e8825087229e44e58d87075613e4224820f1c79361e5eb8cf094f3069c3368845042250fc5854825834e19b43308211037602b458588070d5e027c412850704e6271436e8a79177d2f5e1a983e094f31b74488926117ad209613989448c7b1cb43c68741138917fe38d82a888730b9c5da809f150a09ac92d843886031d5c16841a79616) (ReplayFast.packedGroup 6 0x1447aa8d53112d0aae32885ad00da06ac32482ab21fe3b7a787c6cf0d6632de32885a725e63b843ab8be70beb17cc2fa8c2881671b3c3598f0f0166153432881ab025a17d42b785ad199e015c32487571eaa3b0444b40b38d9e3c3c2a7854d035619443598c290dfa17cc65b87a30ada16b47b980b314de521c9a78edf1fda0672a43c179290d32de78786cf185217cc2a78cb70ade003c1d786eb0dda385c32180e4996f3c3c2f986fd0d9e153c2a681ab0ca21acc2d6806d016629bc65b8757033a052c44b8ede996f153c2a68651035601447a38cb711e23d5419a8ee0816702cc8fd80569e1f1b3c32886b30b4e15bc0968f0ea9cf17e42d554e5908a22c48cf886510be332453885e90bc629640818548a9c729dc9d74b4f801a05945a745b98c3a189406385b8a9c303042dc54df91625376432885f168d536e6d48c28a9b31e74452536b8fde4daaa6bc8b1233e52244198b469ee319a45b581a5173d360e32882610b5a16bc2b7854d112e360a155c2ab1ee219442d3516780b6459aa6ac11b0c01521e3ab9486a9a712444a154d1931a25ca478c79f112e05ec2e5864e88d711ac3df88f0a99f52bc07580f718e326046388bc8a99b26041f954af833e066c03d898095cf196c57344ab89560dbca57836ca997050c5b854c98fe2157c5278a690b721744a62858ea98f05240cc54c580e601fc9ce546580a217442da8d110d7616342c58b2f0fe22d1a597c073165d3c964e694648bff17fc0288dcd81fe367a2ffc14f00a2373471582db098a17fc6fd820d0132094c3598f250db9530e16f875326771c6c3c64db380564c4269ec42d062a34f22ffc42d00a217fc33d8d2fa60a377a2ffc4c505b610b44e686dd1b662efc6c991e1197a026413584910bfe0e04697933a9b271b746c954c1a40e2d1aa5fc10501e62cf2a11c43d05f625e4a1183c6914716c4451449189221f941a854bda20215b42d454bb815e0c541c44a9995321974740811f1e563d340e354b98ade085aa5bc7ef0ff61e6a269c3f509a60fc2a5ac86d29671ae43628c0f296322c4459923910821fbc4f447d58c4618743ea815b0ad1415e82b843b28093b3e31188b10b622b7c3014b45824a19a40e4451d8a3a2d12255c4ab1d9d52be17f8e94a95b04747f281c0a9571c6c77c54a9908e1c4408383cb0bd24b849c780cd09b62554a4ad4950745529e17e8368a94b1b1c3334a138e7a284aa51c81f1695135e4bd897911a223344f48a5104b6135c16054a19d5e349c0898bb4a93f20fca4ec7f711553a7e2a08e9ea93720149b754998d861bfc3b04f4f900a254c5698f4f1495058615f82c304b20582a4bc3a1292b292456c4eb18cd23ac26c1c651025a360aa41c7670ed61cdc7ff86b3290604b2a49c39110c20fcaa48c19b033e01f49145137984a44dc3b5548f8ade04b47a2548d84b60a229b4c193241e482ca448b4726d2522c03e819ea917051409f8b3ca9131fbc9f054878ca2191aa42c6511dbe003c0c08e04a907026c2b786510b5930de5278c36a1a301c486840db8836036c20a471392ea25e43478712a1430bf485054818e4a4032a3fc7490f1949163329244a8cf07ac0bb827918b938861b28e2083d7094c0f59466a8fb09843ab86510c95280e00389ef167a280c3cd8f6710ca058aa3dc177074e104aa3cc07f004a1652888c0e9222151ce0129472a8ef233c4bd5475997a2e02a39c0f7079951c63a68e4a9c4f389c665546f841e449aa36c13d05ad0d1e14885ed202e25ec22b8346a4fb2e0414c8ee8a36f49f48db546b83364adc4c0546984aa094c0f49467841e1122a32c6dd2405518e7ad820d02d60b3aa30cbb1071200dc5c04bf597ea306aa2fc81f12a551760f3826f24cd516e1359266a8ab238c49254518eb22f0aa24c6f90de23492a1fc7190f1d50b62728c5c93e733f44f9542387222552a0dd10b1ff150260f39046a36746cc12a53eb9d2a0db29e2c6b7276b1b0c53b539d8b6a2cda9cbc5af0c6216aa428c85b10d63282423c851108e01427c9d397074528c62dd830d146229a253dc8051f251b5636a89c314f529569498a5505214e063a4936d8cb21e229a7c8991d82227299ec22d0462010c1055325877a0efc2f6530f871a142c1f9505794ee501456382fb20ae243297fc8e519e14b8e19687f306d94b8641e85b30bd14abe66a90ab8e7a29da70dc4291692223c39a8890805300a470d842f2155386e014925701be4abc39b8e1b00524ac62178c12a55f037c0149257255e0b7495852af80a210bc38392af259322f46ae8ddea563037c0148051047a1b3c9578f259e4a0142957c6cf1ac908f621788bd1d1100a606f8051005203f40e7823d0e0e0a4211ec0df0052014407e8b65033d00a611e80df255e2d940148c611cf233ea957c02901be4abc73c842d1c264aa49168768847b08f49578944a5534aa402852af81be00a402887050ed64aa636286b90d9e41fc66e8d9f00f601bc950c0ed166d41fe6c882a1854210b211ec0df00522d947308cdd0cbd037e05b80df254208f483f82e90a764ea41748c6101162e4438d8e32a0ff08f401480df254202dc02880fd1b3e4e549778cda847b02dc06f823d011600a4028819f01fa251495b808b033a26043828d95a0fe1daa11ec0b701be00a4141814f00a2066c07e8d95047a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c0ce90ff027a2aa2415d239116a22c44338aa08c67025c68d80b28aa3012c1b6403b8aa21acc367803b0b5e01b470b80b30c661d7642d8dca8c67025c09a83530165154636786b3007616bc0368097026a02cc2a8835386a6067a2e5c06d074e105c1ba907907c11546059870523f61b3c359803b0b5e0ebc2a88bbd14dd15460369309012d0ebe04b81350166088414a835381fa251214ac0b30e0a385c13ec8450da21b1427e8b250ecd00ee367856d0b4e025c09a86d10d6609f414a87a30aa200ec1a98323001e247422185cb075e33c44a1834f114a3d544cf89a11c6e39e420a45518d9e15b414a87a3012e04d43198087075220ac73c930915510a5604b8e170b4e04d436787a50f8215440078633052a0e9a319c3e101ce088213ec6cf0b3615b42d3813501661b4491586370c7e4d3c65f87a316561544007827d0eba18ca9a7c6cf0b3615b42d3813501661e7c464934f22014a860bd8416a4571b3c2cd856d0b4e04d4059922b25424d3e1898558a5431b3c09a85a724561e8c04b80b32202375c1d483e11bf600d427381330b9620c2915c3150aa244041c4800f074e05ec5d983769c2f169c09a86cf0d66196c1508dff1c2e3e9e2d688a38b5e15b445188c29c2f169c36786d1005a003c09a907f1bfe196c1508097016601b470b856d0b360a7487f88c31dc2346c13f863f04d60c54a1887c3126e0e0270bc5a70d9e1b44016800f016604d483f89c91bfe196c1508ddf1a861cb439c866b1dc2035c071864d245609fa335c72d0e723e9a2d3c1350d9e1acc2b785a70cb637fc33545a78d9e04d436880b31c2e027478792390b4d3c3e20f8181067e0e1c1c18b2b062a0e9444b84168b4f169c3af86b30d9e1b4470b856f013a16ac29e8097007e04d405986c50d724a847878841269e521e279937396562a929a7c6c522f221ac56b8b4711664bce28c87cd0f9226544a992d389b60fba787c53d007e3c3a950c75f241b025c05986c50d72211478751bd916222d443387a91541454e3af897aa087481c96945a78b4e1d9a787c5ed01f24a8276fc91116fd385e0598097007e021c36286b91c2e4adc59b4e1781da067a52dc7ef06da1f4c45941b18fde219c45940978d661b3c32e8097026a1b3c35981b114b637fe151907e94b71acc367813503623a0c32e8a5b246e02cc5f082949bfb13e48a94be19082483252dc5a70d9e19740518f2b1e9a47ec52d8bbd8b92192a52dca5b0d9e04d435981b110b652cc0594a5b8d9e028c7a68f2b0b4e04d435981b10cba02cc3628421074e1d9c39686f110b6227c44b88b1291245e43d293728de326d420b864d0fce37aa2d3c1351bfe02ca155c8e711ca433c575429581661b1435c9207181e3d9ca5841b19d06197421580af16a216b40e1856d052a3d3209ac6cf01661b1435c85a701ce06c44248135055635bc383865799620f342f687b914b50aae36781350cba1acc04bc09712cd04d605985a70cae0aac004800d0269195e6cb80b283631acc36780b30b4e06c45f086b30d9e02cc2d3802d036215bc00780d101ae15b432d82a30cae16bc37884311ade071c1788bbd114709fc44887c122011bc636786b30166169c0d8856f01ce0aac0cf46578d9e0a8c2d380e700da067c05741b18cb616b403691bd00da196c0738bcf033e06c2321c0af0b5d169e0598edf1b2e3b7c2d3864301661b3c36286b90da21acc05786f08c8702cc42486c50d721b4470b8d9729c6195a2d3cedf01661b3c359865b005a190c2d685a70a7a46f47878dfd01fe3d3482188470e0a350c45185e2a0871b4436786b30cb6410c0594dfd8d9e196c36886b30b4e14f4059872b25e64bfc6fe9140a5e71b3c32d86b31c5a02ca787c65b1e1e16b28dec2a31e1f365c05746438d9e1b44016865b1dbe1b1435c856f001e2f844e482a30b923c3c45c88910c86303ca6780af03853c3e05986cf005a196c6a1872d0c9604f40ce8f4c97c302cc35986d10d9e442c3828be119e23c3c49e4be1908e2f82787c6d10d9e15b4787510b8ada0c7c57392ff237a4502821c02d0b5a169c057904311ca1562821c9c919e237f449e5011820a3af2787c487114a0c7a76fc06d01661b3c36286b90d663b7c01f856f1e1e03fc03d85ad0b56196c29e88491fdb179c112819a9ee71c142f64f0f8d9e3b7c2b7806d0d6619742d64edf80da1b3c36286b90556197476f802d1e9a003c0e180b9086201d40408b369dbf1b3c03680b30d8a1ae436886b30de2385c32b884929c5385e42486c50da2350c38284fd164b10f488546f1909219745a885af0a7a2eb432b87050bc625ec4bc8afd11621ea43e394a2855702cc36786c50d7201bc03d82aa8beb1f1ca6042ab81fe066c34189ef0172031400783cb109200b2112c0c7166d02ce36786b90d6606ac32880b3055615bc2fa912d01f63b9c036806f00f608945cf800f017227bc82145f58bea1b3c155856d0ade02cc0d586510d6636a4773806d173e16bc770854d0bf61e8c3ab8827155117d635986d10d9e0aac130856d0ade06ac2fa80e71b3619445cf85af001e153406a80d11aa61e8c70b86f10c9517d635986cf01660aac2b6865103561ae489681930bea01b403785af0a9a1e8c8088b248beb3b9c0d542ab8d9e194436886b31e1e169c2fa86510b4e15341558d538356) (ReplayFast.packedGroup 6 0x377a3dfc6d104be16e43af908500751d7e4e786298846429a2dcc25f00a24c1401d45a7956e2dfa13ec33f013a0e1a12fc6b904fa097c3628a4f14d2481c382875f00762ebc131883f116a22c43d48869208625d21cfc4a70936321212fc6c50d7209f45278a69240e1c143af803b175e097c41f8263968e21942dc87cb1165097e367803b04fa481c3628baf0f7e097c35c8a4f14d2277c5308c0f0e0a1d7c35988b110ca21b44f488b50f5a1ea44ba84db078e2aa40cd813529c2169a12fcaa326562a8c12f827d240e1c1401d86cf0d661efc131814f1f162682131c6cf0da200ec13e92070f7e2a8c09e825f0d72420c5168a490e121c143cc814304c622c4423896f1c120e7c314850f09bd2a8e09e825f0d7209f4903870921061c1401d86cf0da2216c436885f0f7e1e640a1814913de01ec834910d1c124d623ccc669024a1094828425f84fa481c38487050ebe00ec36786c50d721acc3cc850d04be04f40a6815d0cd20494551885f0f7e02bc21281c2954722c442388330f7e2aa212fc9df14c20b04161825f03ea2a8c432885f0ad2288c30f4aa39162188c4198a22901b21b41f9479984fa1ae4382875f00761b143cc886d02ba145c31182c1116220540658a228f33481c01d8799108e22c445a880d10be4daa406c03b108e22c443288b52706481c55186cf0da22ef482189750f5220325dec84710be22c23ccc03b0f322ebe42f932a8f3309f43af803b0f3221a49c1851b28491e6601d827d240e1efc70486b90d8a303c38487050da2410c3cc47bfa33e49ec5a347998c5222c445a897510ca1ea44f44629a6b22ddc20f883f168e1f1484e831516ba1e8c1d484150beb312c5bf427d80764a6413e45a78ad2187a13ec03b04fa21b43cc88b11026211c4598dcb0d9e1acc903936b134200ec0a7886d0f3222c441f8813108e372c314819a84fb17d413e844b0f3200ec36786c50da213f413b8767108a20fc90387350c522b5c5a389550f8a49ec26e828f0b4d17d636286d1108e13f44bd8277116a22c446c85f48ebb0c4c7bb427d84fa107c3688cf90f32252401d86b304ee1d9c903872d0e6a2b5c4aa84d1165611244888c4b1376250c1c087bf16b909f63ae827d233e088413b86288ebb00ec36786c50d721acc3ae8baf024e53940914baf82e2108467c8baf01463cac1d38ea508261124281848f05ba516a5d7c1bf03860b74a7286688ebb05c44d0875d22192c961898315001e1e8c41480e495632ddc5f843d79d06295c19f83d70825267e36780af133e2ac40e18e7b02463a0c52b82f1067e4362558c6cf015e05c45b5811f06262bbc6eb82f109e12aa6057866911a628ea3ccc799107e22d43d48972934319a4057904f14751e6636286b912f220cc3cc8b4a923b04d40cf819b00f623c60a18b3c90ff19a421082dd1d111e6601d8865116600ec3e286d10d8a25e46ae8799108e02cc36787ef0ece1cdc9038abb0b4e0a440e78bae8b4f04bc2d3819b0cd20b74743479992f220cc42380b30c5118be3cd8865284118a601d86cf0d8a1ae43688767240e293c39a8737168e29a443294e1116621943e280e726d61f2c2d3862089db427427683131dd5169e09e84ed029e19a40578a3a89db4d6484e910d062a2d7217bca01021a04d44f742958626484a09ac06f193902ce4228978812f219442f89e880771b4436780b3012e385c01d8845116222d43e38135240e1ae43628c0f15622a8c319887f0f2e0a544064135816600ec70b86c50d7204d417b886316960bdc059803b1c2e1c1442288b51a861ea4a6842f79c2e02cc6e5803a826b2114314403b9c2e1b4436780b3240e2a8c2d3803b0f321e5c41a880d116900ee36886cf0166385c90382f7026a169c317803b09e6107c59584f90892312c1c3840994de02a41d3882480771b4436780b3012e385c90382f7026a169c317841f007622c44598841168e1f143e4840909a2143c595899b09da1cb439c87a3112e060c478910d14de267a204c6d10166481c56b82f7026a025c70b85a7116622c44208b470f92224c317841f14a6254c2258993132a1d7c39c850903062fc444b84ed062a2cac20484ce912710fc28a908a8c5f2b5c4359239116222cc42092f3168d169e17b8e170166169c41a862990ba22c22d3c2f70d721b146078e17016652245f089e885ef02cc04b86b90d8a303c31980b3012e1acc368803b0d721b1460786290c5e43a407e82f70b4e31149e98c588c632ddc575462f937a45045df87a31766224a314c9bd0f4222644878bbf127a47fc24188e7098e18cc1a044ed883e0c541c4806d06a5121e8a89141090e4bfa1d7c91109763d5a01dc135007618c4367859f0c5e18a42b6891d075e1b442cb89a10f4613b404b80b30d8a1ae43198c0e89db107c4cf84ec93430c5479044ed97e2107c1d48831082e13b494d491d875e02cc382803b0c5e1b3c2cf8631026a247420f899f221a2fc462b8b76933f11141888dd6923b02cc3828e17108a1b443679239237a454c3b34633a95e03e40768c708077025c70b86b30d9e02cc319806d00de16bc29e803b0e0a483201dc03b026a251201dc3af026a00ec20f80b3012e03f436286b9295e303a319c1351c2e02cc48e88450c66251248ec13500760ebc20f86cf0da215b404b8e17016620ac3d287a31162)) (q (ReplayFast.packedGroup 6 0x1b7437e87110f1a2714434886b191d05e622887050c5605e2608c17721e105e638284a9094e11440bc80b7108e25ea0bcc4a9094a1c14253844d089e10f424b8c2b01be10b44e78f4b1aba1d9c3b5872d0e621acc0bc88c30cb61b043418a2d07a20b6c7ab809902fe30427abc2db21e221347a8848b16fd05e621688b7111209fc816831500da32f404c83811a3605e413594309e9712a4253844d1856037c4e784a508964c147524f218626003a752c1831122443272fc847079937de07f83cc991f060c50b906297af481472f4adb8dba109c4e68adb01be2efc6fb834125391eee2a087ba96f31b749224ae98d924842541c6dd18f126be3fa939906d5009e08280268e5704046d646d184d20a3a362c9990f9e265a35cc65b005a2ba2131c705108e03fc0cd80410e5617a46a18b350d0e006434d822484bf04f40cd81748373020c951403b83721b1435c803b20ba097a01dc03b04c61b444348735037226860a1862312bb03040cd47cb817e203212fc1b900761f2c0a481430da21cd412f86c50d721a0c4e189ef1506067c07a80f90e2a1d9a3e5c19d03711b460dc825f00761b4435989bd0f9645044ae893d11ce06744de814d029e1d645ae8b7892bb1acc368825f0372021c9b98447170606e401d86c50d721a0c037807b13de050c3ea47cb8d721b1434186d104be06e401d87cb00f601bc4f7814321d21f56074819a8f971b4412f90e90da2097c4de81b90d663b9c3e5893124ed1f2e68d8ec28d9f2f947e5426384be1b444e48051037200ec1318d9f01fe4aa2131c6d104be1acc4e4826325fe2f9446084230d9e109a131c03b04c601440dc825f0da21acc3e58b2b09761f546cf80ff09e51f562138e1313922f9444588a522811f2e12f80510372021c1a986cfa61a06e2131c25f12b2097c36889c90d66098c8a08be3177e2ecc4d9426384be1b444e486b3122243a413188e511ce24c45f1844912ba49dc4c184e11ed6374a131c6b30da2097c4e48cf10372014487480fd122200ec22d84c71b3e500a0dcc25f0d9e1b443598263137a1f2c0dc88bd18c62f8c4d788e525fe195e22d8c1c8373098c36887cb122206e43ea825f137a00ec36786b310da195c49889a117d20b2e05786690595268613186d10f96097c4888657240e243c47287a3101e1f5401d886d26d622ca3e5c6b30da2097c13189bd0d9e45044d081b90faa00ec36286b9177e24f447389df14c23c844368ea51e962f0c3ac8c8f0a2e2f5c45985ad0f9602bc8f385689e971f540dc803b0d9e1acc2408bd7098e02bc2d64f21917a2f8c5b089b30902131a752c55b137a323c70dcbb31785323e436872d1c361d625ebc8bd191e19a24d0c25f04c625623eac25f04c6256436886cf04be312413189bd0d661f545ae88e52282244432b47d58da2097c13181b90d9e31244d089bd13661f54487891123fa195a4d0cb770a5a14c47f7859117051f5636886cf04be312413189bd13663284488865711ce11241d986ef1061195e0dc86d104be098c36786c50d723b0c5c188490e0e041c32b41b98da2097c13186b3037210843ea89a112b226f42438b5d09f22ddc8bf8448958726cc8ae8415121e24441a749a1937a111c5cd83a50a4e4bfc5df8b5d27811f56368825f04c61acca4341b98da21b3c12f8d2f04c61acc0dc87d5290d18ee00483130c7644023ead4b5007506e612f871d04be1b441318fef00761b3c6978669024e1f544cf90cf1d861acc636860313421cb48ef8a851e56038c0708bd703720b524d0c1270d9e19a412f86030b621b441318c6d1fde07bc01d8d2f133e21b4359861d0ab61d9c33485ad1e5642945a0499f90da1cdc0ae8ac28fab049c12f86cf0cd21acc057842b134228ec0e485ad00c60bc439490c484c700ec36786b30faa01443348263024e267c79080af134216b42ad8ea49e431464028803b10d21cd4362876711661bf43fd86030b62343c4cd88b10c3a204c7a5499f8faa098c093825f0076014443486cf0cd21cd4210899f1e4204f45b586230a9e4232790c421024e19a402881c301463cac1d3918314f225141918fc30f3e1e7445090fa9d9319a405784250c862e7c0e1854d1eb60cfc7644ed9824a0b740e04ea590d21cd470dc15d0c49098e3ea803b04c6375a70bc2dd11d1098e0288837108600ec39a86c50d72481c5278a6904c5375e9c18050993b13cc638c44916564aca62cc4f32536104a3eac03b0e6a097c36786c50d721d9c383920713be2b5c5308c71193a0b7462c851910f608f44cd89990faa175c2ea8e5328bd3276638803b10f61cd43b3870704be1b3c36286b90da2057464e8d2f248e2c1c72c86229a5f27249584c9d8e6a4e0c2ea862298e300ec39a87670e0e097c36786d1189231665de89449893272476c4bbd90d22fa2551c8bd08524a023dfc3870b7313e4279929a84bf00ec36786d104be014438285b90f7e10b4964803b04be01449828aa2956f03e495c4aa38da2097c2dc87bf21ea273c95447bf8b72097c028870500761b3c36286b90da2211c3df80ff033e01ec037939d0bd11efe02888bd086234ba2dcc25f00a21c1401d86d10d9e1b1435c84b10b72211c6a18735139e481c3418ad7157640444bd8853259622f40798e1b13de508c03a832b189116e612f86cf0da216e43df88bd085e) (ReplayFast.packedGroup 6 0x321e7f790cf22a5163e121858f0486014499d9447137a30842988c86a6770b6c0c191279706083c2959126990f1d645ae90e91371163e3dc8051288e163a3dcc9bd18423b0c298875916ba25f4650458fa676163c9b680e91b81163e02888071166014442e8863009b00040458051100e0674025804d06d6163c2c987b90d0e321a9b6c08b269f06740cf816301ea47d299dc53122a5090e028880704864cde81880b6a6571d642db530d818a02ec1e55013818203341e54ee98dba27146f44ad980a2211c5d049778ca61d42121c2430dba01444bb944715b125de36e940e848701444038977196a4c3481882db00a204bc938875b20261c7c13782a9048608e41228ee8a61b25dc045805103621c2407480f504ee06746358c2f233e280a809ca81025e404c7708e3b03ce0b1c38f92bca0270b6c27b8ee292ef014440390312026022c028880712ee413a713c53105b604bc713928f8e3e494e137911304724af24bbd01312ee01443598e2722331c2485c927b175e467c5a34e2795021d6416d853116fe083c713501380a2201c88c89770eb6060c298808b20263b9c2db5013a0261b0435a897722d63fe24bbc051100e141c028880712ee44668188b1f202704bc79c871f0ce925de028880720621acc02888072026232c88c870911661d9c4c68976a2331c7c88c501381160144403928f0dfa404c929871ea51f1acc0458051100e404c88c870924a7067c5d0925301d203d441f8a3713de4a3c025819ca23304bc79c92bd2232092c136800f16fe2b941078e3aa0271acc02889d5092e33c2556d01311c524c64988aaca5ef157c4f452f381ee522a1edc65307b54b26075814303314ae609e92b38e9a0cea958c8530d05300625b9093180208c2954c06d1ef94a8e0c9929da7ae403a90fc85b10d2487c325526d92f6405c4668c0f1a52477c3f588aca40f211c67c844b247a0a3c14883cb087e032490341eb883e4d7c8c18445097e32f40f5525384ee467c52d879aa47b211c1478d93079548ae795854f16d6070a909c8031169484628d874110d2266a906c54d112d481e42383cb12f225ec4108697266e0e8a902c6510c053c2661486df0ca23c242df85c11dd93c2632886e71e1147fe90593e527ba1e6a8fec03b033e067411580eb0092058a8efc85d10c627a281fc0b7207e32f444f841f0b9540fe44f8ab10622111420f8dce9b07256c63bcae515492b663a982e3138a4bda4c7c65104c22abc3ad8b9f0b5e04b47708fd31851134e523897b04ee20fc5a38f6711661f3426983a107e10ade9ac910c83bb1c243b587670d3600ec0ee828d051e1a2c07a80fd00a209dc5278c7709d62b4c21e8977131e25520eec69b056e13540ee810901d22b641e88ba7131e289c4bb88db149d07760cd80c303b92916384876b0ece1a6c21d843f148a14546c18ad903360a440cf80c300822c7256cc0fd021201441e88277144e28b45278ad90d1240fa6c1c7090ed61d9c34d803b1b0546f60588b56948b10fc21d87090ed61d9c34d803b148a360e146828f0d1603d463b4a45948a03a4061819a948b1c243b3876b0d3600ec1348a27145228b46338a4f148a2b643458689052225ec4bb80fd01f6204c4aa80510742263441f94d71496014443187091aba22cc58f8f430f9a1acc05883ef1b0545fe50188b2a2a71d546108aeaa1f72104424830e980f114c0108c069803395434a8c00a1b30cac03a836c8e870b0415d81f90e8542be3a7905ca14f3d9c430948b0282051c50141b18e1209dc0d8919f168e42360cd819f0282051c9f1505d8e324db2827c593116618543b450438f3a107c18a83890702427402d812c9dff0a241e681cd0619257e40388ae92731c643a789591272257c4978efe92bf26f449f895f166524e649c8efe93e71d3c33089bd04450cce194849b066608bc116801513e6023a059c71101652e8e42381070e220a4414783cd12f61a5c60d8ba31ad93fa64238e52936f261c4db4fcb85c61b743a692169eef0fbc30983ec9bef294c5d3810b0b6a494a6c9c4d901922e9a59dc00305fa2cec5d344698a3211a269ec03b166930ae16d946895b73b84a0848c7885a34f44638bbf0702026424848c7885a34f41c4444f98d62adc226c19b033e050459740df889a113c4638c2b02f21c1425484a715b648f406f4bef883e3a8c8574aff9fd2003a56dc44f0e0a211493648c7889e1c1425484a7016e211c93644518e6e1ce433188c6889f05e425284a9094e1b7456d844f016e0bb422889c51b2621143888bee88a302dc1768bb1108a1142412c741282520665b5943c8c5721ac2128afe88a322c45de886b0cc23c52227cadb108a12a425386dd02f212942268451089e125c7bb862b05d220644e28ec1116237dc20f8ea321e2002c1d385f51049206617488450dba3bf47e591e100da32f40ce819f0172051407c8975116222d459e881918593f2e3a7933a9eef505c4e293fb1ed70ba47abc6dd1b271c6c0774adb894a12a4253844d139a431c61580de8c57113c9fd4179894a12a4253844f092e05e431589cd15b6037c7ab938c95b7431c36e89cd19b639846c98b910bfe2b6a7abc0e701fe041c33b83b48c5718ac0bc874c8c57211425384a902f21144225862b11613d2e04c820d04a53046831817d182118ae422897b05c6))) (q (q (ReplayFast.packedGroup 6 0x1cd40ce85890ed102ee00f871f0056014405d875b046a10dc19d85b702fe3b846d4922e8677131438f90cf03d2463c69f423585b62dfc115c20f0a5e444a05dc51910d64dbc3fc87ed18d622c4423883316fe1e6c237820f13e20ce41fa813d22e100ae028801f045608d4044802b10061b4c9098ced033e006c7c08c91033a22cc3d880bb273100ae00f822b046a022401584fb19f24ae40ce402b8456329400f82df00a20cec0158b2b176613c49008ac0867708ac00f8235058b022483c402b803e08ac11a808900561d4c2989309067500ae1158ca5003e08d416f872500a2480420f8b7f189614ac01592fb04d64afc1ea83131dd6104a015cb7f189613dc14c802b04262b62015c2a5005602d2152c41f070d08d616f8725054a08d473a8f4b21e236a412584650e9a3042152c2df0e4a12fc5d98ae909ca090497d8da9041a2b6211ac2df0e4a08d46d482a5013241ea11ac2df04de4bec232874d19f214ec11c8d248457014411a808904560b1440188be858b08ac11a803b058a0e4c3eecd510f710e4e79d876b0e02296c60742c5803e04bc20f8b7f09ee413c625852b097624449b18495156241dc20a80db058e0b1400783d50e3e0aa4015837e845708d4028801f030608ac401917f09ee31fc886422b846a007c1c98c8b04561ee21c9c12f09ee1fa211ac05105b608d440186cd0fba3544298912720620e4c5c151278a620b6c1c98b7e8fbb0b6c00f81831e721f7427d8b8319f212e41078ae328e91f7600f82350fba014448bc80320611f760c182db16fe13dc19e8ee3221a1f7448b423585b6007c8fa871f24be449c16d805124be47f404c8cbd1b5209ac1258465046a47028fec2db23fa14c4995525f82fa05dc6d4800f245f079c33a51fd93aa1cd4a1c51f5803e3ce438f91f5231f02648c78cbca3eb007c26282db1e72060c5c08757041a418c2db826127e92a5e0448a970a3221ac9b78bad093606740cf87ed0782051c0a080f720b60fba2dec03b011201444018d3b096a33b465a819f003608bc59486a90b7945fe01d80891006484c4218837033e03dc0758691992245fc0ce422b80760224634819f0ed61da407b80eb0e6208ac3488c36845700ec11591fd009247d2900c8472705329616f8183142e09bc78d8b0b05a2019ca034c43988625ea645c051007602248189201033e03dc3b587690e0245ac35486a5045608bc64584a71949480601d920b0ed61da4616870122f146ee3668803116622d44f28c950ed220fc8a9c9710e022fac4924475811211d288cc39f0f3511d60ce8147028200ec0cf89fb00361dac3b4822b04621c0423a9200a09f00ec6a847e98306443444b889d0fd13dd6170942898f705f419f841f18f63a8a750c2e30dba1e3230cc19d0c3222ca6b3c4c50dba3d2a63dc4bf15d230d667c84ce95d312e425f844895b333e40be8d32952f00ec044819f0ed21dac398822f04622ba40ce8049003648ba52dcc9f1b564fb24c4c3eb0d9a200c3d78c950ed23d94353892487d72184433879a865f0fbc1fa80c5102e2cbc616404b93aa478200fc051100e007c259804b07d626240d5899d0e4619b428389c11b6a3aa40469213093e0dbc1b688b30f6630d4197498987d6012c00f84b300a2201c0458dc11bda0dbc1e188b487d70fac0d5804b003e12cc0288807133a26224d7c2e128c607024cec6cd125a24ac45988b50ed232543d7868f10be2faa4c4c66d13b2141c238c7530c710fae00f84b300a211c4045880706da30fc1f588b288e3022c025801f00a2201c23888bf131214c463f8b869313014400f8f7f08e122fe366904e88e3022c025801f0966014440388bf0d9a37041b7836d0b2611c461f4983938237a245fc72304c2194c0cf80e70c0511c63b494790d4a02ec238404b80a2201c02583ff009622fc3368051003e2b6409384210e2e40e404686d30c0e14f47ba48bf809606ac00f86cd198a014402581ab2232201c1ff8051003e012c36681ab27ae04940d580511aa2262492f8859908e4eb2025c01f00960142316c72500a2098450b8fb70b1e274413786fb133a51248ac82391acd0cbe3e9805110be469c5a380010ac2297498a404b811612cc4038dc106de0db461f93ad233e296c00e804b01764c0a121ca9710b1007e00f81ab00a230d4197801f0356090c02888070a0e26f46108ec31fde2d744be8983009a2ddc4d98ca1117e43a424986ef1ba50dae33682ed18f50cbe00f81ab04860144403832f0cda141c8758a9d05da12c40468a0d15f6296c8cf8baf16950cbe40388bf266d01365bb8b5d170d007e121808b21fe007c121808b009a3fbc5bb8c6122a501360288807116622d4408808b033e218c0ce8ded009a04fc90791ba803f090c045801f0326067a00fc243011643fc1218051100e22d44198847233e0cbc045819d033e04fc0a289fb003a007c1b589af234d0cbe04588070932067c1b7836d187e22d48cf8a5b003a0cbc09f930284874f040d58243011a12c40288807110222cc3168869138a3a8220cc0e708314f5e04688070076413a9e0c243011a12c4028880704423df41b68c3f116622d452d801d009602ec40887b313d54e664088a029bc727146f1458f8ca6285c3c5424380a2090c2c781ab288e30d43dc536d93963a822c7c0510b1e090c4038cb524e2) (ReplayFast.packedGroup 6 0x200c65a8051056e200c00f802b17620b840d5842517823d6c092833f041a267424b8bbb006e0dfa15bc0b5005606ac00f82b71aa23b0c7f789bd08321d6449790cf16f5124e4978b7a856f0adc00f84c50056014405a849317620b840d586b30d6a094c87384191ad6357220cc2e117621314129871d21ce083c7a58f5b04aa3fbc3ac81f1006e00e41c491dd035a181a05ac02b003e014405a88030832062c1ff84248f63211c987941f1ca5106602880b5100600ac0d584190d2312d44ce461980ee3ae220cc0b50d9a0144401802b003e10641ff8bc0889b23442548b2888332c7c09240b580a200ac0d5801f016a21b420c866d13b23e2c7434419805606ac02880b510da3e2c01581ab003e02dc01d904f163e049c16e8e8716fe12ec297840f03522c441359074881f10ac82a81be816b00ac00f8425016a062e33689d9199a19c404a8f5a816b00ac00f80b503160adc01d8b1f0a62049416e89fd162209ac5a7844723410ade00f802b084a2f042628b22831705c40939363056d02d6028802b0356413c90080b68057103c0158051016a200c20c936f089a270445988b5196a21844338653031602247c08ee70f62090a20cc051016a200c015841901121b4c0cf80e90c3232449a74419881e106402880b5100600ac00f82e30d221ef43a989c10a622e1c4ac889b05662f0c16b891902ee12e46918bee8f7b200c283469185c6014450b865306b2098490f88b28833014405a88030056106404486d3242633b441f8833033e073407486908833014405a88032062244c0cf801f081e10643de8c7b00da04b400f841f00a202d4401802b116622fc42d8b2f052a29e405c846508ba0c441d4800f0682154e01e85530f45244e20784190f7a014405a88030056014445f8c9f222122fe45988b5175e219441f8b468f7b194c2b5c26117ed106602880b51006103c4e881eb0a0e194a0f5c2e3209902d6207802b016a11d439181eb011206740cf814f083107ae4e581ea88eb0144226c44d269a30b44198f3e889b31ac888844c816b00ac23a8ee7016907ae3a68ea0816b007c0f584f919f215ac02887b91582107c2798b2b0892312c95f831318e202d402c817d122507ae2b584750056014400f81eb0f7a22fc83c9362917f14c43f4c41f117d1ef64348d7501d203d45d788b3185a04d459e456b803e11d483c93590fd107ae00f841f0056103c2628ea3025a131436e841f17de4d640bb83a719f2104c0f5834106ea427223ac40f00a2022456e87171dd225dc43484751162211c7e54475803e0224262806d081e2b74171825500562b040f5846519f107ae1718d67025a1314129820f28ce0a9422283a506824fbc0f587bd08222c92207c02b00a22ab4207880308ea32d40ce8147028215ac4c4c0f5033d15ae366880313de299c2c988b30ed21f44352856a88eb11d40748141033511d6039880300fe27bc45989891169103e0158c431dce00ac62180fb155a11d4028840f1b3e321a621caad08ea00ac621908f033a067c0a3814101ea2f244f791630e62303c7b2924898872ab423a802b211e01fc028851926de21ac3fc87ed0b1222c43b5876904861c0c3988817299a303a556cc430056329407d819f005601444018aad11661b343b4861b225d2ab6028802b1cea1b3464a87690e0645ac35386a50056014403f8c950e0611d49ee89258d9a01444018b03125624942a584a915593b8e0c1889f0eb614c420d8341189611244ad8f829ceb4f7c9fb4ca588ea310c0288ca51cea007c366880309f2186444f8183156139d600f841f09f23f72652c01f0d9a01446a8818327ee216c645c4f92219310e0158c431aea03ec00f847509f2310c01d87b901ce35443f44c4388ea1ee4028802b158230ce2078ee68eff0324515440f881e30cc3bf920b185930ce45988b5106e210c4318b470eff1dac381877e881f1ad43608589116622d4421840e9583007c20f8a97197a05dc1d3918309e630ca54bc41f09f232723eac41f1d4511d6028802b1f3611d4384827718d62c7c3ea819d033e050407a8b3d185a4d323eac07f0b1222d49a688b3107e2cbc85387d488eb11d40158051003e18b41978a5b883e14c4262904316ba22fe83b87bd825a4d6414ac41f221a0a549af462d9dce40c42c48b1e8b7b0a44272cbb9188511d6015870900a23e6c23a936f23262c7c7fc8c2d0d8245e223ac02b229a0cbc282801f098a410c20f8183112e443419d85cb19790cee18893f0865f00ec58f40bb92221db2015c32f011202ec015819f033a039c0a79312865f02ec0158051065e200c19d8b8326de0e4e3a982df041e14bc725433b80a202ec16f802b065e4ca4316432f85be1c9400f86dd1ace13146d490f104d6092c232874d1d42272c197850109c2139c16a80dd0df50cbe135800b003e13145bf820f1a4a0b4424680dd0c0a250c3de8556817700ac00f8051017616f4197894509f62e0c54b90cf122226f4761875912fa2f0a197c0bb007600ac23a8393191502ee028802b003e02ec401936f237613ec5c184b9041e32d486782db1dc61d6c4268ee1197a432205dc0510056007c05d8945170611bc115851910d64dbc5d687f90fda20dc3cd8c6b13e20ce419783ef0782067a05dc051005602ec436833b04563e2c5bf422b85b608aa19dc14f26de)) (q (ReplayFast.packedGroup 6 0x4f747a08cb511663d9c1ac886714ca1b3461289e906410786015805101ca0784044830b1bda067a0f0c02b04a201440728e3f032637b48dd81e126f9094602880e51006144c12880890da612d47c0859327ba22cc45a8b290fa220443498a7114b241a42a542518a260144072880300564f744598251029a53746d5837084a301440728803116a22cc408885b0a264f7401583b104a22aac3e887cf0ca6067c12f807f1e362c0c9c589248ca7014401580e50a260ec4128819301ee0d644928c950d1e2c321acc2e906b118b6a45819a8a2709440158ded1aea09440158ded003e0144072880309f213cc2248ae9189622cc42d84a9883e067c0cd806d027a0dfc1ea841688eb12fc866425180a20394015830b122e0942185c80301121b4c25a8f810b2622cc45a8b2912562d6435587d1106611344b889e919da4a8c95a4251805609447c381e180a20394909802b029a01440728803003e20fc41984750a2614340ce88b3117e01fc432810b13d21e6c5288a3711a212a418584590b9e078223ac051106620fc07288030056141c0a6819d033601cc03f89fb116622fc05e886505821cf4a528a7684a3094423a889f00564df40c9825f1e3511d602880e507ef1b3440188b3116a32543b4883f1066454a128c05101ca200c01589d1116a4c7c41f85571fc21c5c7db8193033e066c09f8b2e8317138427f40eb981e29440e8948c81cb00ac0728517029601440c58e3f033a03dc075807304a227bca498c2d116a22cc42183ea87db145c0a5819d04a24d34a498c2c831700ac072937b031600ac07285170296014423a8e3f033a01cc03f87cb13f5062e01580e526f600ac072814b18d200ac07285170296014419a801f08ea38fc0ce818b00e601fc4fd80bf017a0fcc1f68cd10576219c39984791d95062e32989c527350396015862d031603941fb8c211fde2ddc5ae804d0e6e4954318c9bd12b232844d986ef1ba643a2316c0e507ee0f6a2c4d48b03390f6e6108fef07b50fde0c5805100560ec61fb8843106e0ec42abcb47185a4f822a9c03b1989062e01580e51bda35a4072802b1bda35d40c543db8eaa18c20c5c01f09f2107c01584c52086354c0c584f30892312c95f831307aa4a84007418b81323c3a072c02b07b6022463083db01120394028802b0316211c1fb8653113e4c2456643db81ca0144015818b108e0fdc36e83db00561b744e28f870e4a140617480ee87b70394028802b0316211c1fb89c507b50fde90588b5185a0ec6128819f25e60672128c07f165e522c832418b8056062c0448c6104a10cee2ab860684a3062c044819d027a00ac00f818b0112039412890431aa63c6a128cb2b033e064c278418b83160cec6eb8250867700ac0c5814d003e131419d8bef017201444198c2d06e32cbc0ce433b80a2062c28382518316007c2629043083e00ac5ae8251013232f409683a70b9629e414f42518056062c00f84c52086107c128829f0622460c1bf833f030d0a7e5ae841f16ee3dec0c383a701ba036c1a08c4b0f46258c2244251803e410c5ae899c8317007c26290430056354c20f897d003e107c0c5818102f60a7c09690e28317007c821802b1aa6107c19d8bf109c231c2072c0510056007c0c5884704a20394044803b198a40c43fc83b1116220741e580f706e2129c1188453078d0ec63f687f9155622c2072c0510056062c42388b501ca31842c48cc481cb01440c58847003e00ac12888b50fda1fe4458889f155620741e580f701ca01b465e817b0aa60de41fb8b77083a0ec4280455382f6227c423831907ef112c1b8c19d291628d491a431996ee26d420d83b1253503960c580510056211c00f8251116a22c43fc87ed155620741e580e7101e131431683190aa61f0407283fd07ed039600f8319113e131407287551646193c2e08370964715d4231915e8f830fec1fb40e58632227c2628b7701ca0dc61b8800e8aa7211c458881d067e0fde1c282f9078d0dc60f383711d4e10721b8c34106e2154a072c00b0b8203941c283250f821c7c3024271803e1314015800f03ce461c85440e598960fdc224827101c90c6644f84c51d460e1c1c483410f460c648d1817b098a0e1c1a08ea316ee31c44da8ac187620ecc8d187a2955b2084a4a4251908e35e435a86c12416334c45a418b831600ec58f802b031600ec662801f04a2227c5d484f7053e2ac24cec33b1561094601d8d790055062e015899d031609440a68bfb133a007c348c12f083e1a42128c01f098a410c20f802b1aa625f400f84c5053e094481f429f830205ec0078b7f0626312c95f4251803e1314821802b1aa60cec5f88b7f053e35e424586b304a12676015801f20063e1c15b418b8056062c0a68bfb003e107c238801f098a107c9db802a8317007c2629043083e00ac6a9818b12fb32f40bd85ca8317007c0c582b68d234d64238c4f118e10ade262903f02f62fba0c5c01f00a250ec01540b5a10651dc341402b8056007c02880b5056e19b44ec936d031611c4401936f08490ade01581ab00a20adc4be88030d2125f615b80b5005606ac00f8051209e1ee47618fef137a1d648678419122626744be8bc3125e49da4cec03b1e7635ac3b54931921e1f844dc4913937a24c459544199fde433c3ac89bd1d8625f48748bc2856f014401581ab056e) (ReplayFast.packedGroup 6 0x443467c841306ea1f8484e47b98c6e014420f801f00961b6433285ad0f7213045958cf90fd21f7c45088290fba04b40be833f099d1f7600f804b267d1ee600f8665083e09f409691968f33007c02586d90cca1c948c4468b809618ba31ec01f248918be00f8b7889db51ec537404b89da216c028862f00963e2c3dc404b8c6e413c025862f10462072025c0510c5e18dc00f89af122e012a317c637003e18bc43f80b700761f72317c4ed10b6014431b863d0f721a2c01d862f26c638243b5462f807612c4043822f11662ebc3b4876b0d52328c9b544ed89da18dc317803b0f321f7658f87dc8f3326bc0b8801f0cd200ec76c879900da3cac6b8871f229126be31b904f0f72267601d8dab026a258c85b497da16a1daa4b1c07b20d118be276801f0c5e208c2988917125f19a40b880ad135d245e48b88230f721c2442380fb1b5a291491e491790461ee400f86df0c6e245c384801f01f63b9c63e89259b56066c0a493609047007c36f8637104624943348171015a0b840e08f5b041a094c2619098924b0144336886910a64824a5b4823803e1b7c411891782e23b22411c0fb00a218dc434801f1b56066c0cf814926c222c400a8017106e204614483c509b228aa317c01f09da18dc028881d0097012c3dc871510a6483c5d7862e8e2b0b6c36f80b1098a2bc43ac8c108097207431b8735009620446a8876710a61a145448714903b0b6c00f8669015a04940b881c090234804028404b85b6007c36f805101621314615804b09e91d760438baf24f6467c09a819f22222d1a276c63d102204f40be817702e204b4007868b2076007c20f84ed14de1d72345c68b1c4d204631e87b910220cbc345c7b90e12014431b8a5b04ee49ec8cf862f163e3fe44f48a2d0e5e303c3458689051a2ffc1e848118c7a1ee40288637003e389c43f8811003700ec2588087046204d40ce819f233e2ebc317801b028627ba31ec637209e18f2408c4f7221918f631b8735003e1b7c408863d02fa05dc0ef800f1ff2204e92d8e8c902318dc00f8945102202c454b481180a221a4458866d00a21fbc3fd873510d2007c12188131aba1c0c6a88a7d0d3e264a336c50700a118f6887914d0c6f007c0c1863d0db23c6c44b8717196e18dc7b1463d80a2060c00f86510c7a15ac33647cb803e3d1231ec183003e194431e913f112d1aae00f86511f5e30a231ec183003e194431e948f197518f631e803b163e1aaa31ec56b0c791f067b188968ca7007ca3e456b8ca6007c328856a8d57007c097912c8c7b18f40288183003e1944336c2611f161c747b188971519194e028801f0ca209843ab921e8c7b007c36f86510c62232444b854d196e3bb431b94d48c63007c8248f0887ef05b40e34359967a5372138c6231426528a072c6b30afe18f431240a18d9215fc53b8621104630b2015c6e510f9007e015801f00a203940d580a1100609c41ac8fcd0cda1c8c1fb8cb504a10fde7e688030a0e27046da8ea9096a484c421901b0c322ca449588b311e6216ca6e8097167a2ae46208a1b09fe112c58b435980a2028440180e5035632d4050835901ca049c00f842b0cda40e436982710e46181c29e84f909e611246258051100616540368a3b16d60c4c1c1435981ca02840158fcd035509c60288271122e0282138c0510142200c07283ff01ca09c400f830a84e302841fb805083170c4c0f393508143039405083590c623b0c7f789bd04e219b439190eb12b2062c290892f1f1109c6072802b03560144138886d02ba1cdc31288b30afe1da2318c0e5005606ac028827110da145c0ae80a126de1fe4a49880d104a155c535941886b303940d5805104e221b47c580a084e3028413883590a971c74289cfef16ee30845ae863086b30394015827100a202840d5801f0a3621a43a082850e46272c12885071332482c4a48f43130a2b5447384ff09a2254a142d04f036d09c600f80e5084a0144050884706b209c43368a9d050a039c7ad81a1067e0f2c458838b10b6105a142c0510142211c14288b089bf07d403b8cae850b014400f802b01ca06ac050884706b209c433690eb153a0bb414285090e2e271442d8f6d0c050a164238baf116222d47a18c2d10b621943fc8ad50f36292451b82850e7a303c9a481d112f20fb6146825b12a90a16142813d16d60b04161801104b207d459e4285908e10940e18b1101720c6422583ed04b625541d18979050a0f2a1f6ceff058204041b8c159167909c607281ab0056154c07281ab00561cdc7fc8125003e13140728bb1084a028401582e7037e05b40b393b704e10d66072833b9bae06aa128c12504a10c863fc8f432682294412d894d09bd0c2e09382510cda10ac18581270cda2bbc128842b162206941d38b1314f20dd428184e10825094633682eb15dd028607281ab00a20284015851702ba02dc093801f085620342a9838b0cda0f8418a83130e2e0cea050c0e5016e049c00f842b0356014405084f909e62cac2248c4b257e0c4c5b583d5082614b4246904f0cda1c8c4e586070a0e3da462d40a181ca049c00f825126c64d645588b6b01420c4ca2b834121390c2e51d90e116d5094607281ab016e049c00f842b209e19b49ac8aef0e2e0bac9ad935e83c300ec3b440e5805601440728251029607841f6912f18d2014401583351006)))) (q (q (q (ReplayFast.packedGroup 6 0x3d52317c01f0ca20cec08d875b009609846e28e371dc2153c53793c9297917ce00f856d11323d1a2c7c0af1715069e2e08ff68237046c0d38716887307cc7de41a7834e10e40d541a780a2012c08d8ec1034e17cc39287230b1e18ba2f9c1a7087345d408d41a780963b04028811b10d6069c7c5871c834f007c328811b0d2204b4355854f0be61d5c770800f0c8e15b47e9411b823606ac3d3874100960574291805110d610e440e81a7248e37d428e91e7101a0fd4a49913d1a1e03240fc832d285e313c55f8a93144a001c539895304ce20fc39541a7903a10e43d381a7023606ac025801f015e2e2c2ad80510e820574291886b1bea20341fa8627227a07dc0fa94190fae465240ec7a708720144025811b03561d040ae852310d620749238df5101a0fd489e8d0f09b203240fc942f10422afc52083a0903b046c093801f034e19a40578a3b1716018c8624439803e069c36c811b0cd206ac025805108720bb4056881d086a07240e38b4521fa3cb240ec01f0db219a4176878b015a131442b8b8d00ce3d6c89147a7803e069c36c811b0cd227648c242858d02082a0d3c051023606ac142801f023619a40d5804b00a2069c82786859de610d4342477b8f9a0fba342c01f015e19a436f82e1098a2e7c7a58f5b1f61069e028801f023619a40d5904f034d1436325882717cd0c8e00f8c288237143408d804b1d82007c028862f064620742c7c14f0a3221ac9b7819d033601ec03780e907ea2ebc45889ef0f9a1e9c3cd432380963b0408d801f0db20c8c8c4450d803e046c36c804b06463b04028886b12ee285c2c7878905be272c34280870a1a03ec41d9441108e06549b583cd2032051c899468580963b0408d801f0db2163c16f80510646285c3c489cb067632dc2b6850d086e3d2407d8847079a0be488080a90b3647aa286c01f235230a208dc50d1aa200ec025814f02351436028804b06463b0400f86851852143407386911b5244bc0a38141033e2eb49b7807d106e2cf49b54691803e314a342c05100960c8c760833b0a1a10dc289803b0d0a03ec89781470282067c03d89ef0ed21dac3988f648d0b0cec00f94da8a27007c02586df0162131409d8b9f070e381ca69450d80963b041edc33b06d7007c0968c288677007c55743238096007c328814f0cca413c08dc04b0e6a0144435801f0c4a1f746a840f7803e4d12025c0f7003e012c9a240d9938a007c39280d880970144025851b07b606ac3a0886901ee046c191850d133623cc00f8b1513960dac36c8bbf127a2e6c47384fe864703dc391801f0cca049c2108513160231b430384f924560c8c8c1411b87b6046c423833a8a1b007c07b86d90cca02bc286411b87b603dc02585130e2e1084093801f0236028c7958b011fa2460a31bc421024e007c33282eb204e2d12289c01f01ee1b6455443db80a2012c00f80f70cca0f6c289814d0e8221a4897854b80a245147674513803e03dc36c86650a261c8c4e58eac8a270f6c028804b108e144c2a580e7079a386417d82fd0c6e36a434287ef06c60654a458abb168e252c8c989750e1e2382342c8470a360f3417e8e1928824c7c431879b168e522c0ca807113de096450d877b269118de00f80f70ade060458545138096007c07b86d90cca144c31b80b105de4c7231bc01f01ee199472b920d1e39152e07b93128a27007c33286d916421c946d48f4887b703dc025801f07b6144c0368c608a2703dc00f83db00a2012c36c86650b5a156c8b743dba3524c8a08dc01f0cd206ac02881c3027a059c7dc922b1d2503de02580f70356154c02883db023603dc0d5804b036e4b642a5450d91a63b221edc11b003e03dc334804b00a2049c0d3842105e23f0c80e81c88237012c07b81ab0aa6049400f86690dbe02b417388d3038103de02580f70076046c662832f1af20f6a08dc0f70096154c08d4219807635e208dc0f70076012c00f8d79113e046c396871f04c2493208dc1e101ef012c08d8f870096046c31b868501ee1ca428940f78d0a012c08d8051108e1a44342804b0236053439b8051003e2ebc3b38dab033606743b480f726c20864021861f05860af4a70850d21dd1a16025811b0d0a2514345c0510d161a4634888b08fbb08643b34691829a1cdc028801f033606748cf87690ece004c03894dd04322cf4060861e8d17053439b8051107e20cc3458691168e29ac6f294e103351a4693d80508d170144419883f029a1cdc00f94dd14d6066c3b4876729c2086430f4685803e02c4348463780a2007c8b792991af2086634e868514f9046e025811b0c6e064c179868b07b61c247738c7d00da08647fc80710e66435210cc01f0ca21b7c10c468b809618dc179811b0326007c32886df00a2067c0369369043313146dc8253236615bc10c4637803e194436f86371192225c776854d02321aaa31bc01f0c623d846d44631803e44b208dc01f0ca21b7c31886371192046c7764637803e445c318404b803e012c36c863713b21c5c00f8665230918de31b801f00961b6433280510d161c5c3f492010fb91fa63a989c50f111ee69008ed68f33007c3328f008d17014431b801f00961b64332868b0f321ee43ae87230fbb272c7f147b9803e012c3ee87e90f721c8c40ec9cb1e251fa600f804b26891f7620f801f14de046c0bb83a726b2) (ReplayFast.packedGroup 6 0x144484883f3102e27822b8c2cb196a014219ec41f003e02c4197910d02ee05f4007854f062600f49ab90df03cd0cbe20f864684670b2c025855b065e0cf42b882330e6e34ec1658737009601444028cb5003e02b433485b1059610840e1813d0c3d15c62cd823380a2012c165832f067a201465a8233007635441e7c5310dde1bdc37a89bb0fc64f42119c04b067a0144402832f0596007c3e683cf0b3a4a7c119806301ba15c2119c01f083a0e9c41781df04661664776459d803e4a7c373841b00c615c600786e91e210f3e028804b05960cf440287cd065e156c00f85f10b3e165c3ee929f0b3a08ce20e83a7079e1bbc37b82d527a20b642b8823316a51f7619785f100a2012c165833d100a1f342ad929f0836167603186ef0dea15dc3ce87e30b3a26ec4eb88ee8f9b141c29846e781c605dc20b433d865e007c19e8669015e28ec03180dd001e172e00f86e918d916762d8804b00a225a42ce8fb2867b0cbc2d8855b059601441d6841f067a1e9c197801f0dce29bc0bb85ca8f4f154c16546e7883e191c886806301ba003c189868ba55a0e0a19ec32f0b62156c165801f01620cf4334842b1476063409e87370c3d0cf62cd855b065e16c420182cb0dce13cc27c8449221a0cf4031868a8dcf0cbc2ad85b10806166c165804b00a225a42ce85311ed91676028873510d218722cdc32f0b62156c165801f1ffe053430f440380a20b2c1d6c86d029e1882197c32f080600eca1a432f80a2100c02582cb003e180430185990b361bf46ae832f16ae1e8438e89690dce1bac97c432f80960cbc0288805059632d416584030c061bf46ae859d0759100e00f85970c0a100c197468b8fc615da2cec01f2905100e02580510596201437e871d0ed64f1445f43ad82ee0e9c0068cef0fce15da197c59d0806156c00f86010c06153c2cc859b0d16003c5ab806900ce1c7c38e86eb10620eb41978b6f15d238d2345c6fd05961a2c51d929902c91a2e37e82cb0ece1cdc3454691883e0e9c22e862e8b3b167401d801f0b2e3024302436b8096007c1b581771ffe34ea317c41f26b9167600f85970b3a167c33484030ab60b2c30286fd0ece1cdc345862f00c60624007841f17de0c4c4098ae921be13ca317c051059618bc348814f0c421cae0a7895d0e111a2e02882cb01721a2c09e817710da1caa345c0b900a20b2c345836b029e1cae310870980a2012c459903311611aae436814f0c4918be3178ab08d2321b43178bf886d7107c1b583188d1721b45fc841f074e29e2342c735092734ec025440389260b2c39a84028c8f0c446b9462f897e2fba249c01f0b2e0b2c39a914f0c090dae18891828597014402582cb100a0dac096826118fe007c2b78493003e19448b24493803e15bc0d5865109a638121b5c04b00a20b2c402945306d50b2e00f865109260b2c096809d0ade16fc2e0cf071ea916fe00f856f20a50b2e249801f0ca20b2c6568f548597124c13082ca8927007c32881ab092604b404e856f09a6144c5f385bf0d6635e43ab45bf803e19445904513803e19446e844d383023b040bf449386d6098420cc01f0ca206ac90286010a9e153444b8ec10eae3b845f3856d0ade3f4a1b5c261003e19448a18ff28597007c3aa8ff283631b8c02541a7803e19442df85c114de2d5a08dc71f2409043e9b7805081ef01ec0378f8481b3007c90d86048097012c08d80f6809703640d5810f0aa6043c01d8051009603640d5811b034e06c458f8fef0eb2433c1658f4124f6483c3b48c0b13d2419a165c01f02363b0c19d89bd0096244c165433b937a124a0d8c1a7021e00ec0d8876a83bb243c5bd41b1823642920d3c051009603640d5886d0236007c70b81a71f1610620d3c0d9021e00ec025842b128a01440d587690ed61cbc3808a7707fe2ebc9b5410f80a2012c06c81ab10da007c087815d0e6e18943ee8768821f036405b801f0cd2012c342805081b3046c00f81a7021e06c42a98665153a0bbc08d81a7021e06c42a980d88363043c0d38f870096043c28b81a7029e014443681dd0362251419d8e3f07820fca19dc04b18ea01420eec11b003e19944e2948083630144025810f0a2e069c436814f0d1638fc0ce83f3002602fc1b5410f83ba06c4087804b034e42c408d841883bb06c408780510096069c4368f8a8363046c00f86650361043e0ee811b021e0cbc847410f928a077402581a7210a077402581a71b3e012c0d38cdd00f6043c05f804b029e0144436801f196a2ebc458883f15421f341f8410f8076043c500897c83bb046c19d908f03ba012c0d38d9f034e012c0a780511ff21cbc384801f01ea03a40ce8b1f00e229f459e868909a50776028804b034e053c43685130a220772289c19d0336004c074836b803e32a40ce433b823608d20d3c33b034e012c9b3871e8677069c025832301ce38fa0d3c01f0ca2046c0d381b18db21c5c3f441a78236321c0d3836b06760144025871f01f606c20d3c36b0dfa069c1edc03b0ed5069e00f86510d2204b436f811b196e15b44c781a703bd0dae08d8c8707b6211c19d8051003e194402586910646039c6d48fe90e12506a19dc11b190e007c328804b00a20cec1b5871f0c5e10dc19785128c5f046c3ad833b003e1944096826125d23fca1b5c11b003e0cec028804b06d610dc31783b98772)) (q (ReplayFast.packedGroup 6 0x834090803d003e0b8405886b31e96093425f81f081b3026c00f86691f62036490e801f18d9036600f854f0cd23e84025403d803e026c3348ef305c206ac058804b024a3b647d8854f03ce00f41bd8fa1173e2e046a882cd0ad1026e04d82a501ce367c152801f0162012c32880d90bf60cf206cc26100a60a9406c83d31eba014404d8437003e02c41dc875b0be6007c3288dc51dc200cc88043d3803e02c416d8da9041a351c8679158854b026c02982a52162026c02882a510da0364029843708060f4c2b490cf1f1613ea201c05100a612e47c58b8287a7007c05882db15e2433c04d804b00a230ac7a5838709ce13d4248896928a10a9606c809b003e02c4025865104c218c408782a51eaa153419ecdb724390b1e7118b2122010a9602980fb003e19447da819a81b3026c0288053003e21ac7c580d91aa2194413082a501ce0cf4897819f027a01040a093610ca600443b4871d058e19aa19ec0d91aa20a94130801f0ca236a42b784d317e50a9606c8261243a043e00f920481b3014404d886b00a63e2c00f80b10d66043c06c82a5225e04f4329833d0e3a0b1e31f8826854b007c3288b211b51043e04d804b021e248423440d980a2026c43580531f161f2a04dc01f08320f4c06c82a501ce026c2018052854b14c46d4820d02fa3e8a06cc4190136014c028804b054a0b1c3f587f701b21da43b5872f0e06303c04b920913d1036620c82c707a614c400f80b10ad20364396834918120b2a2b4c2db251d106600f842505c223a21e9c09b07a6354402888690e6a007c058804b0d6e1b0c33687eb0fee248419e855b0c3a528c4c943d381363544163c04b00a20a943fb809b00a6007c35986b70d860b1c1e980fb08073b9c6d58925002a005c1e283cd102e20421e9c53100a2014c00f80b101b21cb41a48c0f0596025c56f88b0858f0a9402586b700a21fdc3f5809b00a61cd443488b1106e27a49e542a580a222cc04d805100a621a415282c70e5a186c8978531003e02c416d8c090596494c1a4c2db15e23042165cae904da090495e42c78ed20a9602586c30d6e026c028886510be014c9ee8b4a81ef005c1e640d9803e02c416d8af101b205dc0be800f1d1a079c163914f257903663ac90628137007c058804b0ca209840c1809b0ca6225c2a685a91b6e15bc8948b1f1b51026e00f865117ee060c20c8a8c80a70b2c0298127025e3e1c165805301ce049c06c8d9f0442012c06c8051100a22cc029812701ce0b2c04d861b0335026e165805110d2216c025805301b220143e6812d02fa007c04d80f70f4a0a941e98cef00d21da419ec04b003e1acc2d585f91af90a9620d89b5069237ca07bc04b01ee1adc3b440f780a20b2c04b93cb009503660298127025e0b2c7c38053024e039c1658d9f018304b400f809d067e107c0be845d083e33e47fa841280a70144025805310b634d4060805100a6036407b801f0cd2267c16540c181b2030207bc01f0cd202bc51d841116d60c4ca2b40d980a6216c028804b1a6a014c02880d910b6166c02540d980a2014c42d82cb00960a7c5ae8735092603649c180f70d6e1b0c6f289a1102a288a14fc41f003e0c548c183e114de45da06cc41f00a6007c05882a5067a3fe414f84030e3e09bc06c92bd0c0e20a41228cbe8807007c05882db053e168c38f826f0c0a4af419786ef047233e4692433d8596014c152801f0162107c396873516ba0c54323838326be104483142a5803e02c427c84f308922ba462582a4853f007c121c0b104672dfc27884b91855014e029824305961cdc1198769003e19a4803804a8487014c1658051009603044028cb50096014402980c1100a007c33482cb084205c43e681c3136a0e9c79540c1803e19a40578a3b150a153c2e5860080a70b2c028804b00a60534060880501ee1adc36188b30806467c9bc40c180a61e9c1658053029a007c7ff8051009603dc060886d0ae218946f288b10fd61fdc2cf40f7998a0b2a060c01f0162014c7ff82330596014402586b301ee24842d5854d065e0304434851b133503de029801f00961adc361805101620b2c459850708060cbc3d280c1853e2ac2029c2cb00a2012c0608805196a0304121876904860cf402584b300a2201416586b70d863dfc459927b116a100c3d987af124e03dc1b48ac508f6014c4b542438096014440288b3009612cc02888050596217c43285690ed622d449687af12e2090a2b4c2cb00a221943978735009612cc40286c3181e277c04b8abf01ee22d219ec04b00a2201445987690596014402586b70d860cf40a181490806467c4a293cb179201f44c4440380a20b2c1b5ca7729b90cf602586c30d6e0b2c028885f0c3e257451140f78f661ebc493890d08f60da2060c33d06d60b2c0a7805110da00ec025801f096a354406081e10e5e1dac65a88b10fd61fdc2cc8569158a303c3478b4c81830b2c028886d080622c41658815029e367c0ce80c101ed0eb61d6805086d70cf41658685083e14c483b833d003e0dac537800f065e0c4c345910c867b0b2c028804b067a21b42cdc5710fd61fdc2cd88b10b3a167e165804b0c1620543b493c5168d1676028804b059621b42cd85710fd6053c00f86230e5e15a460786c30ed61c0c38089448ad3298c2b480470339166e02882cb10da1cac2014599803e) (ReplayFast.packedGroup 6 0x36ac9ee83591f15043e04d8051003e00f4332874110d23b3a005c03d04a21c9400f866500960c8c087817d0312002c3c7832f03421e742a6829f260e1df20d0cb7716ba26e4650896112ca1e8c48a8448801700f439281890f0a002c4e04189803e00f4332918b14dd002e01e82510136019c392801f0cca0cbc0c4800b030e00240f78f268017002c0f78b728313012c00f88ed156229d45ae417d81360144033804b003e1d0428d8869289e4ccc3f587f722de44844cc8135103e2782087c03d04a21c94191809b029a2fec00f803d0cca0dea04dc17d021e026c01e82df003e19940338725031202bc092911a831301444368e1f003e00f40288665262211940f780fb116105f6033803d0e9a04be02584b5003e00f43328e6105be1c94028878b0d6609bc0958da902fa0b542988cf913a213ea095c2df2622072c2328cf91d3a392a087c03d05be007c3328e87025e026c7308067009601441379311021e13dc4a281ef13a200240058189161d043e00f812f023209bc08780a914de411c1d389ac823300f43a6410f883e04bc01e82df00ce012c137931109ee2dfc10d81ef18964cb204dc03d003e199450b82610c6236a42b7817f17cd019e01e8725003e199404d8067024a180c00f803d05d2199436d872523d9019e028803d003e1994392810f00ce1b6c174878b00a621a4396814d0a95043e00f803d0db61c9433282e901b31d2c3c5409b803e02c401e82e9013610ac5a2409b803e019c029814d007a1b6c392866505d21e2c396809b254a215a04dc01f00ce00f436d87250cca0ba43c5805110d21d2a033c01f007a12ba029c01f007a1b6c3cc403d8136019c39b805100a600f40258805184a1da490788b30d860daa033c1ab01360144029803d009620142598c25241e22cc45a885b106e043c06c819300ce2aac3e7892b022b1b0ca488c0e81b3014c423801f0ca203ec06c9484821f01440258053007a2014459920f01360fac71f936521a243fa07dc01f0a9e04aca2c40d9803e15bc6d48f44813703ec0d5809b007a012c06c84b7007601440298805092624ac90788b31d6a302c5f540fb80a600f406c91d5013700f40258051100a026c65a803d01b200ec604801f01f619a40b88ed900da478c79540fb81360364249872f007a012c01d805100a6447c3b58b270d1e30da04dc0d90136012c028803d17a212dc01d8053100a124c9078f4111662c9c495868f17d503660288053007a012c40280d9021e483c4598f6710da06ac07d908c821f00f402880d90096201465a8051009600f440280d926de007c328875b1e6e007c328805100a600f40258805021e3b842a794591169043e028804b007a201406c936f0eb61c7ca08867481b3012c01e805100a6201400f809b0f9a483c93d8eb50f36214c497409b809600f402888050ad622ca01ec03d013603640d5805110da057402987370a2e0fcc1c787090c45036601e809b03561cdc249809b007a06ac39b87690136109400f81ab015e1acc06c810f084a007c75880af0cd204547ad81a1067e046444a91bc8233432c20d410f803e3ac43348f710385036602586c30d6e014c02893830a0e210c41b87eb1695026e01e80530096026c0a5810f0e6e03648978118821f00f404d814b1d82014c00f8261225e06c40da8729021e36a42df82939ec63d520dac05300a2012c612876b0e024efa0d8c1b10135043e394810e8363012c36186b700a64efc028409b807a026c7c3803d0136036439b804b023330943b487670d8630da06cc73700a601440258c250ed21b0c60793dd012e3e2a04dc03d0136064c0338261113e007c328875504be192a04dc261003e026c44f87550e3e493204dc03d00cf014c02893d9009500f601e805300a2012c03381ab0136036469d872f18164efa06cc0670356014404d886d00a6007c0578669024a3b64542854f28b222c204dc01f00ce02bc33481ab007a012c212817111d2070c09081151eb634ec0da833f0e6a33e420d88951f3d019e029806701f603646cf803d00ce03640d8803b0136014c07d90ed0eb6007c3288dc517ce04647aa41b1809634ec60587310361069e00f86510a190366029806701f600f406c809b00ce00f401d87570306007c328864b17ce225c08ccb1f22510366249872f1dce01ec0378c1f1b562cda04dc0d9034d019e04d80e71b52019c6cf801f013a19442b7817f0679019e00f809b1b52027408c803d00960cfc0be83ad0926360439685310526019c10983b90dc6007ca738b56877314c43d08895123233bc41689ba85270b6414982d6875b05f400f809d0ca215bc19ec51317e506c60288053277e012a04dc04b007a026c37181b08137026c0368cdd003e29bc135806d007a026c01d804b209e14c40bb84b5045e07cc16c872d1a7506c600f81b1013600f48278759075a16b42f78053007a413c19e826f0df626744ac43ad803e06c401e833d0b2e0dee8628603001a3de20d8c03d067a007c0d885aa867b00ec60441b18ab6026c0d8910707590a9613789590df506c604d803d0c0a413c29883cf0fbe09bc3ac93d082370cfc1a085768137026c06cc1b10079026e00f81a7023500f600f80b1013606ac33482e11de600f406c80e71eb6068c10682a51aa21d646c3907104ae2ba45c081cb05110a9604d80d91eb6))) (q (q (ReplayFast.packedGroup 6 0x30600f801d007a01a44e08e4f018206c40d781b302423d6c086833f0706381c5e941b1809600f40348723003e030400e89c1179a12d402881a116ba06c4402803d13821c8c00f866500961d2c4ac878915222cca0d8c03d0e46030400f8665015e10940e18f1116d5043601e872301820982034c04b00a201a442c810c825b025c9aa410d80d2012c25980c1003a007c01e81270e2e31b45808b6b16ba0304210812700960144402801f007a19940e1806d1e560db41d3904080d3030400e8053003e00f433280af084a0434423812d11362d742a685a90aee01a40b6838303860be4937412d821a211c0608425025a039c7ad816d067e105c0c4c38b079504b60608425003e02bc01e866503861c5c6368b6a821b030401e830a8183026c01e801d0ea614c4029800b009603040868189138225645c38bc31136348c48c410d8096030425a803d003a1d4c298801f0cca043439189c10f121acc4ac8bd31786232c8d6410d80960304028800b00a604d45d7810d293e22cc3f5812c821b0144029800b01821d7420f801d0a62007c42d886503623894537810c83630144029804b001603045d78135027a411c0cd801101d20bdc888879b0fee22fa086c01d065e2ac2060c03d003a1d4c00f86652371007600e800b01820944029874100a221a4025851b096a40dc67991c3021a06c441b8b47052601d40408b3c8527012c02888050016014c81b84ad14f60dc46a7410d8096002c128801d021a00f400f8665015e109414981c31eb60cfc1c3845d1a46132a149c00b00a603043a082510a36012c81b84b5021a007c09e8b6b16d20b0c008825b1a5607d400386cb13ea023c75b401d821a00f400e872304c3007c3328127084231b40d0860716d648ac0e18b131fa202ba128c10d00a603043a0803d003a1c8c02888690096002c00f8665015a0bb428d8d271d62109440284b30362210c41b8c6d206e33cc4cd8b6b168e23e40e08f5b007e469ca538b3c821b026c060c03d003a1c8c029805110d2012c00f8665018227640b881ab084a1084402810d238622b441b8251230a002c02584b300a220143598b271256356466b425181ce0f0c95481c0821b00f408640c180a2012c029800b04a20304773807b00de36ac4f791fe81830074128803d0e46007c33282610442107c06084f909e6181c67c84490a9e067c625904700da104c1ea838284c30074028804b04a2002c029803d0e4621a400f866501ce181c2a79047026a3dfc9f288b32222107c27c87f7168e33e4886880f11421f847b783a707aa380a128c01d043700f4391810d803e3eb200ec01d03d604320f7cf2b07ed07ae00580530e82211c02888690096146c908944111ee1fdc936870f19b1043605f801d108e014c0288869009606ac0fe8424803b014c02888690096002c00f803d0cca02fc0938421207206ac3a0851b096a4ccc4cd899911f2252c00990090fee20fc81281b10d662aa2009c04b1a962534005805303561d0481b80131d6e1b2c6078f1f13fe073c22c801d0219004e0058053035640dc093801f007a19940368013038631bc09e9342835700f400f89d911d102fe04d80be832723d49e740bf817e002c029805110d2012c09a8baf27ca527c096cb472222247205fc01f007a1994025805113a207aa04dc00b032635a4029c12d0356002c04d803d0e921c5c19180bf1eba014a0dac7eb13d5069e42383cb12ea234413a412d803e00f433287170e920c8c13081a71dc2153c2fe409b807a098438b809a824b1afc53b410f92ea234418640fb84b609647c940bf84c200f438b81ab003e1994096856f1616191426982928137007c3e0803d1e39014e8e4805280cf23ec4954053807a007c38b832304c21994286400b8016019c09286550135002e033812501ce002c11080528137007c0338da90ade0494073800b007a026c36d8b0b027a399a04dc03d003e019c6d4856f2642333c585406780ce00f4392801f0cca448a033c631009601440058805196a012c00584b300a218c4402803d003e026c033810f0d661b6c05f82eb01f606c41f38b271256424c73888ad119e025c58d8a11045a08bc00a81e483630144025880502fb21a445640fb807a0bac00f866501f651645b5812f8b4a070205fc03d021e002c0a680be821f002c028804b100a00f4392801f0cca1e2c3c482eb05d2062445988691381026e0058631007a18dc033814d013602fe5ca819c81370534005803d0e4a007c332878b20760ba2033c12f00a5002e04d800b00ce039c0928d690361019e005872d00ce026c028803d0e4a007c332817d0a2e06d4436815d248e0fcc12b80bf021e02bc17594ad208906d601e81ab1d821d3a0bec03d001606c4128817d0e9506c601e87488017026c01e801f0cca002c07381251b5202746b4856f03623d1c76085c08363007c04e803d0cca15bc0c0851317cd002e04d804b00a2007c01e86650016145c318886d02ba0fcc05f949323864c3c1c7810f05d606c431c884728821fac4f48ad5150e240c38941b18e82412c1608bab0f35043e4368fbb1b3d02fe01e801f017e02bc21582eb168902fe04d80671b3e02fc9b2813513f5002e033809b007a1c94128800b0c6205340878189138225640d08b5d13622e0a0d0c01f007a19942a68606831301440258963026a) (ReplayFast.packedGroup 6 0x7407f80bf01b211146ce80dd9aea2ba206cc00b003a03fc67c90ed1369030620a841719f20c5c82340bf8016007442380ff0311026e00580891b2d00f638d824a805f107c1888313007a33e482390dc803b007420f84f909e6112462584f908923844017403d989633e420f83150626411c886841316ba225c1d383a9007a2282017c35300150076005801d108a331c017403d801e1f7c109834506fa01aa017c41f005e00f41888a790c8e13041d383a91b420e0423387a3067e3cc4027403d883e33e48869077208e0a5418983e116fe101c25d8380805f002c00e884524250076005802f083e13e467c84f30892312c6fc8ea5003a19ec4618c8308162ba4242906f12890076017841f09f233e42798449189637e47088ea5130e230464d8be519060074205849716562ba424289450e9a012c16c804f04ae232c00580fd0da6065c0a181490ef22dd4144402f807a00bc77b841f11862f946418315098224ec49b935f0b4d01a64e68ef6805f00f420f801f005e012c476804f1b91014e00585b3233901463698b58807b002c00f802f1d4a19ec3a68cf9083e00f44e688c117ca0c549af831c807b007c017804b083e23b40278be5007a2302027c3150f8500f600f802f19f2107c45b803d20ee0a52025c555001500f6005801f005e3a9433d88b7221a36cc823402f883e0c4453c83a707523bd4233845b0f461f0c611802f15e9007e1978013003b107c5f2831522ee0f82009ccf9083e443483b8295208e0c4c5bf838909060e0a005c05300a20074436801f007a012c0348013009e2014259800b0e4627044ee8bcd02ba145c7cc880d01364c3c8e1838f1cd602046df409b807a004c05f800b807a026c38b800a8137012c028804f100a0074029886d2881002e0258051009e20140098069003a014c43681270136057428b83f307ea22b44f2832d107e1e6c4f48a4901b2002c39e91f10ccd002e029801d02ba002c2bc90370741026e0098069003e00f4332875313b21e2c63680f50c0d013e0098069003a0144029886d0016007c01e804f0e46270407489dd179a057428b83f5101a030428e9493071e03743598eb7008a026c39e9393045a0ac4144810107824dc4456409b803a0144029801f00d200f40278723002627044ee815d10da145c5e6804b00160fd4060851d101a0e3c07480dd0d663adc02289591c9e1dc48e1949301360b040fc82570df616c43ec862681bb007c01e804f0e46004c4e08eba8183004c01e804f017f27043918069024e06844ac80c0809f00f438b80bf00a2002c00e805310da0574025851707e6007c03480af007a199402788472882524c1c791c3202e1fac4f480dd0b5a156c7188c0f0e7a189a06ec01f00d20074028800b017e145c029886d009e510406c804b23861fac0ae94930f3627c44f48847202e0fcc1c7851d01d20fd43598eb7008a303c19c81f9066503660098069003e00f433286db05da0362027c01d00a2014c05f815d10da145c00583f5064e012c00f8069015e00f4215804f05da0e1c22e91a4817f00f438b8069007a276402788470356004c3a9800b003e02bc00e80510096014c436866501d21e2c35986db115a1fac05f80e71eb6068c01f810d039a400205fc03d13b2007c06e4013803a0144025805310da002c28c8013017e04643a0815d206e15e44068d0f19e620847a7949712a5046601e80bf0e46004c034801d003e199402889d9035610d40938607023231b43c580f5950a04ba05fc03d0e2e014400e804b00262014029886d0a3212cc456883f13ca2744034801f007a19945e68e1d19b21b2c8124013803a1464028804b00a621b400980bf238603d43a0815d0a3a343c6799493180a254a07ac01d00a2012c28c803d00261c8c074800b017e01a4029886d003e19944ec81ab043603d407381a302321e2c359810d03a217dc39d93be821b08b421c828881eb01a4009803d13b21c8c00f80af01bb199488d40bf807a004c39180e9003e01a4057801d0a320144025805310da002c3328127085628ec02781ab0c0604f417687410b620374999818f007e37d42bc9037101a0fd4313913d1a1e33cc0fb8b6716ea208482d89e119c6235c05f40e9803e01a4057803d0cca012c24b84b50db60bb45c6878b03e61cb431e809b803a37d4029404f803e02bc01e8665024e50da009c01f00d2007428c80510096014c436800b007a274400986fd232627743a0815d242237d467983f511f2013c19c84d7147220fc5394013803a014402585190016007c03489d10136014c436803d0cca27745e68e1d02ba07ac9088df52666147c81b8d0f19e60fd421588f903ea35245ba894b20b6004c5b39009017f0c2422c409b80d2007c01e804b096a1c5c5e64069817e00f4034809b0ea60074029801f0cca012c02887231382256407480c10f3e1e742a683e3260e17f2074c00b00a642c400e40c1807a1c8c477804a817f002c029801d029e0144025886d19ba367c65a949f175e03d407487eb259e2d1c3108a6b29c101a600e80510096526c029801d1c3e002c025805100a600740a78519017e00f43918ec110da007c33286031f5a16c46cf936f01ea03a43f587f707ea188431181351162416c3528598803b007400f803d0cca012c02880690e462704060874b17a61e2446586b3164d)) (q (ReplayFast.packedGroup 6 0x21d40f494c71cdd07a643788750096026c06c8cf903d212fc22582df003a039c1a986bb11ee093c24e81990292081c5a387fd20c1081e50f820706c9093e005801d05be012c04d80d919f2112c25f81e906a61c2c4378875108e039c127879b28ca28dc1e685e70a860c321a9c00b0e1621bc43a884714ee2d1c466824f093a3c7c4ba424f801623343fe870b108e039c81286b3049e332c3dd80b903e60c1c710819881b3109c16f801d06a601b406c826f0e9a0b5484a904681b3002c1a9804b01362ba425f84d1191e138c1d483b319d203621dcc9ed00150ece005804b0136323c213870b0766157439d86250c3a2f742d990f328c90ece005870b00fe01cc00e80e7273a1a0c51689ef04ca050c00580cf273e0e5c1d6cd110c410ea6005804b013612fc6478073108e007407388751cde012c04d84bf191e21bc03f8073108e0074073839900161aec385804b013612fc6478497108e007407390250ffa161ca3285e68733002c385886f10ea4e740f585e686fb060c9594353884e0d4c00e92b3208e333c84a43538096026c00e80e7097e066409e8cfe86475324664404b803a04a46fd90470096013e27b8cf880970cfc213907708262f948c8804b1b12013a01ec1cf061a2fd4517401d803a00f4185c00b0616113c91c88411ece0c8a01ec03d06a60dee005870701fa08960cf819b00e601fc1124371846208bc72a86ad0b190dae25d8b8286b311541e6435380160d4c01e801d18d60d640cf819b1b3e01fc09e814113de1d5c2db82250e0a1bfc34184fb0d6a3834867422580161dac35a86c10b0a08942f24359801603b407c80ff17920cf46ca4353807a0074044803b0016067c07f8345885a268a19ec42d12fd0ac600580fd1ae900f6158803d003a0cce00580fd0016066c185819f0282051c420883500fe2cbc4f783eb064730b44594317862e002a18ec7271bc613ec5c190cf01750ac600582df056200f418e8efb09f6251433e82371b2d0c76005803d003a0c5e422830b8016113c45a923918590c2684d800a856300f400e82b1001603f4401819f033601fc45a88b31082429a158c2b1007a200c17b8309170612e410781a08613002c2b98d7485ef498c00540f581ea002a158c03d100632d400e429f84da2ba214acb2f14a50a4e04d8cfa84a31c9c16f8987240500f601e898704a2197c67d809b04c30b8c4db4251801600746e6800b007a00744a280f581fa367a01ec00b003a00f42ff89cd19f603d46cb410d939a1b7466d40f5939a022456e8cda807b03d401e89c70016026c00e8ba301360b8c137871b257a37a40f48239219e51c2033c847021a1aec80087f100cd086e00580ff1a2900f600580f5013603fc00e81210cbe2e8c50b82e3007a068457484bf20e208dc84f403d807a4202090c00b01fe053c43d92191a2a01cc03f810d8016211c1e589ed071e402a07ac42d01ea048410d810c8497271c6cf8cfa8437002c00e8d1b033601b40a78d8f046d084e1f983f507324cba0f5cec7001506ce005833913e249d20d1c00b0bae17646a641a1942e0b8c7a88cbd24f9048600580fd021b03d4171842d003a04345d9812100da32f43a6925b19ba3d42090d279070d043617181a116fd03d6005801d1aea03b407c80fd021a142407a410d8016022425a80510da608bc118844f18d606745e489ef029e28745088a6719f64aac4e381e5236e10ec8d740f5801603f416f86d3096a02247158a17045e06740f9946c81bb002c46088910cf6314205fc9b508360ecc94d403d84724c4200ec00b017e109c07a80dd003a00f40908119021a30cc29889bd0eb225646508b5d21f23592086c10d034606c627d8cf883470b6c0c2d46f170504360058427109203fc0c2810c824300f405f842701ea04820d0c20f28e100f6005801d01fe00f4131819e825f060c9f3403d8016007405f842701ea037442480ff034233e4225812f007a1c44903868109f900f61718d670dba07a401e90f08343002c07a82e3003a02fc21380dd025e1b746b381a10e22068c0d5867d0f7106ae50b818305a9068e00580ff1a3d068617190f102ee09ac62e412f8016007405f9227084d043682383fd217502fe08680bf003a04bc0d0853119f230cc27d41a1801600740868849198e007405f80f5021a037409781a1034630cc4de8de0834713ec5c184f518e2312c0528d408343002c00e80ff0d9a366c6b2818f870e312c5c1412f81ea043405f8120824f1b744e588e719e10486005801d244e002c17186dd13961c645eb4119a44e002a06ec00b01ba0072086c00b017e2f7c07a801d021a0464090888f112219ec39a8c511aee2722090c00b1d4633e41dd88c30cf6060c4da841b18962b0422441199d462f7c67c898705c623045f291a302ee0464a1684fe82332b8c5c1410d81ea02fc00e84c5021a1b346c2800b003a02fc07a810d15d22f7c67c88c30cf6060c9dc410d80162ba45ef8cf901fe0b8c0cd813d285903d604d801c817f03d405f4101a0260e8a07ac00b003a211c07f80f51b3606141c440f58016007407f8d7501bb489c26240bf8016007442380ff030a007405f888f17ca22443d280dd071201b4074cd970015037600e80d9801603fc6ba84c501ba1344423819f00fe0f2c1e68dab165e28d4523830d074623441ee40bf8016) (q (ReplayFast.packedGroup 6 0x289c559910904d104a602589cd003a398432f85ff0252026c33ec2df0e363c92094c427025237ec823833f242a2f9418a8381098230d4595400b9746002a33dcfed0015037e06f800a8cf334f40054675a71a002a336cbe1001518ce319800a84c7098c005466ba82e002a059c0b3001519a687d800a8ccf2adc0054665a97e002a32acdf70015009e013800a8ca71eec00546519056002a322cbe9001518fe7b9800a8c7b52c40054639a932002a31bce9f001518c65eb800a8c4f4c140054607977a002a302d4a90015180e731800a837306e40054601a022002a2fed2c1001517ee992800a87570eac00545f99a0e002a2fbcc55001517ce91c800a8be351ac00545efa73a002a2f6d2af00150d1e1a3800a8bd74b8400545e9a54e002a2f3d3c7001504de09b800a84e709cc00545e5a4ba002a2f1cdcb001516462c8800a86bf0d7c00545e1a762002a2efd3a3001517769cf800a8bb74ffc00545d99bb2002a2ebc68d001517569c7800a8ba7317c00545d1a506002a2e6d2cb0015172e963800a8b834a1400545bfa56e002a2dacb35001516ce85f800a8ae715cc00545a99a12002a2d3d1ef0015076e0ed800a8b4b422400545a39a86002a2cfd27500151676722800a8b37394400545999cb2002a2cbce2d0015163671c800a8b0f39bc00545859d56002a2becaf7001504ce099800a827304e400545718f6a002a0c8c191001515ae33e800a8ad319e400545598cf6002a2aac5cd0015153e33f800a8a9b2bcc005454b9992002a2a1ccd500151506649800a8a7f33a400545159a36002a289c5df001503f607e800a81ff03fc005450f8bb6002a286c5d1001513ae2f0800a89af175c00544af8bba002a249c70d00151216385800a88cb14fc005444f8dfe002a21cc5d5001510de2e9800a8833176400540f381e6002a078c0f10015102e2da800a81db03b400544078a82002a201c5b300150416082800a8207040c00540f981f2002a1fec5430015041e083800a87ef1c1400543e78e0e002a1f1c84f00150f76420800a87b320e400543d3907a002a1e7c83500150f0e424800a878317ac00543bb8bc6002a1d9c5e500150eb62f3800a875317b400543938e22002a1a9c5e900150b165b8800a852b2bf4005424b8ab2002a10dc84b00150666422800a8097002c00e80e700964f1c09b842d0332261c5ef8cfb04361d4c867824b1e0635d417193f28497261c64d421b801600740258137085a06645ef821b0a1214641ec84f30892312c6fc421b8016007402581370332261c67d80e71b3e002c00e804b026e10b40cc8bdf19f213cc10d8449011212e40bc421b801600740258137085a06645ef8cf9130e33ec073821b032e04f40a4814317e2216c5f281210f4a002c4f682911dba2dc455385e50b6621520bcc2e31896083c0bc8ccf2475086e005870d026e10b40738197027a05240a18bf110b6048434189ef002204cc1d38c588333002c00e804b026e10b407381990496002c00e80e71aea04dc28c821b1a3601b411b81b3862212fc1c4419983660664149c9c7193506ce005804b003a04dc21693c7030622447528a170cbe1934188864b01ae064456741998096066400e80e70436066c28a850f028606cc14a4199803a039c02581990437002c6ba87111a36066c039807f0286425c4f78347051e28a493a887511ea26544a6826883331454287801d01ce06640a181b314a6002c63387110da106ce005801d02860524287871101ce4e34690828e8333498400e4179885a0e1a060cbe50181019e005807f00e6019c3888ce9271a05e490c89ed107240241c984eb0d8e262a0bcc00b0e2221d4437879b13de16d42f285850b0e4092090cb4306c90366216910d136a12fc1d38bee80cf002c38880890da6340468581970292050ca068e6e8097007402582c50535012e00e80e7009603644e381b3033201b4044807300fe04846fd800b108e019c0bc849d04ea0f2a090c2df024106ce14993a883330b7c00e80e71aea086c6fd8099024308346a390cf0331036602582df003a039c6ba80d900da01cc03f8121142e197c11b93a90886112c25f8d4715e208343598dfb1a7e118c42388b9070a0d448af86450b620f2c1c88275093a002c81285870bcd048606c804b024210b4005801d01ce01cc43d814f24320d4c1dc8ce91aea04846fd820d00da0b7c0d9849704de1d3478582d08367002c41c851910f6053c90c807307ea0e4c36388cf0b9e24a43f888f903650e4e00594c507590d4e005851910f6053c90c870b298a0d4c005870b109620e44b78cd713290d4e43d800b0bce15f4310419985be51c206cc01d01ce012c6ba82df01b2048450b8199027a09bc2db824f05a10c8e50b9080849f083c103c4e10a69036600e80e71aea0b7c0948dfb041a036450b81a11dc207a68388ae881b300740738d1480970074213804b111e14c44e3875320ee26e46fd809b07264acc8238ccf00664c0448c404b884e012c04d80d919f212fc10381e900da34fa103ccf9097e109c0c18891142e197c0d0864d041a36642ba41e980160364284804b108e007407381e9040e33a412786810e763362127d4c70771081e10388f70e76266a103c01d01ce002c3858683108e0f340cc92c90292532c4f785e7060e16cc19141e98016012c423801d01ce) (ReplayFast.packedGroup 6 0x60c83147118e2219ea07bc0db01ee2512389c8b511621fac3fb885f0f351c4601d8d3b02c71dac227917881ef03dc06d80ff0786066c0cf82951162010440281630a621c4c3884163a7ba0f0c8ff86070cf628240b18a5d0006031c2eb47118e222494309801907591c4e1e188b101fe04ac0cd80f71a76186c98691f68e231d6c0c185b6856b309415a40f781b61c4407b4709916a22c43fb94dc866b107c3df40f7866a066c0cf80f70cff036c4a242b5856a44da2aacc250e7219ec1bbc63914ed03de09f814507864eb407b9360866b04ac2b982a580764f4c3b58769089e3cf2095c0db0e22036c15282df0256367c77e837713810a9609580db0e4e0cd44e08713053338fc87f936501da01bc8ec89ef277619a43f5867e84832ff46158299048104ae38480db02561c4438b412b93821c9c16f85310ea63bf43c686b30db612d409582a5170e035c41485548e2f1c244e0868d03351c4e36d85008d1b04f40a6914b0e9e1964346470981b61c24388c0ff12891c3633d91d90b1119ee9f2867a8e13036c39387090e1a0d3430389448e1b1c2406d870d10d224749f2870f8cd222c2386c1b106f91c2e11882290d7e082a384c0db0e0e1b6c174819b029a4dd2383c19f00f61bee0cd93e5291619ee33488b511621fdc9d9466987ba0f3c5a345f18ffe47421f8cf2f04610ad62278c0e85430e3c1e541d38a3a27c4118822f03ea07dc19c8c8507e2075c0e9838f1a55036e06d86fb07ce0a843b586b70d8603f42f842a181b60a8437d86690cf601c403e82b507ce03f4382c19b02862f2489c876a8cf7223c4df8ee724290ad61f380fd051e066c3b587670d6e1b0c15a916a8cd3036c40286690cda22cc07e908d1ecd19a606d86690cda201407e851500fa01c433d94dd116519ee8608b3c8cd3036c40288b301b60a8425988050e0a1f4c3e7836901fa036c15086fb096620140cf807d00e21c143ca892b124e1adc361845511c62aec55c8a5d14661524334867a8e0b201469a866d15560f3c45a47038012092a092c6cb02491bee15080db0df63e1c31686db0e32260a37dc0db0542270407e874f033e2e5482e42a181b603f415086fb07ce1d9c3b587310d8617c62f88c0e8df7036c15080fd1b3e526c1418433130e19645e742a181b60a841f380fd20da067a150c0db05422e444c386fb04c2021c7738ef68df73e1c37d470191ea2c7449546fb8542224437746c58d8a2d1a150c0db01fa0a843168f7f0dcf1c641a6462d81fa08821a6c65906990a8640293ad033e22cc1ee83cf00fa218c3168b4681b703f406d86e7054211866cf92f085431b9c07e8d9f01b61b9c37d8701085a0f9c5e892d701fa366c32d802d1dc20a84444827f11061d5c18a902d058e11848398ae88e030f9c07e8767225e067c39881410e010a8637386fb25ae036c0168ee10cb603f41f38cbb0ade003c46180b905421d9c897819f0e621c060a3939305211bee06d86e701fa1bec6cf898725211bfe1c682688df71b9c07e80db17223b0413084b51b3e285c377827f0f4a216c4c38cfb0a32066c0cf94cf12c605048ec8a29157228d437d86fd09261e248028c0f0d6623dc3548929288a2c5a37dc291039e0c341e2838d0da11bbe5c892fc8dcf036c35683e70dce26fc6ae86848dcf036c64d80db084e038c35686e387ce3572356cb910d4b261c6284685884e4a32254c7a911c5038e448865b1691036e07e80e307ce036c148828f033e066c3b580150186051c01d936085b31fac3fb8b4681b7038c1f380fd01b6366c16c84a909db107c2dc802f070512a607e83c306a6066c30988b085b3038c1f380fd06f203f46cd841f05b2225c18a86ac85b3036c16c437987860a3c1e5835309b20f9206dcf8701c616440da889f0d0a107c7ac85b901b6003c1898190836b0f9c62b40e381fa12a407180f506f2216c1bb89c11eaa0c6c3d2819f033617cc459807b00de05040da43798cb2285c1bb89c1033604f4791868b0c990dde32c886b033e066c2f993e5116205040a383dd168e2cf438c807b069b1b6c3a8431b8cb21b6c1a640e38952038c20f831b0b7200bc2768382863713e467c40e38786331c25480e30c0e14c45c340e3895203f4071841f0dc60b660c18c8a81c7038c44f86a481c70f0c66383c30952285c0c1865901fa192c2d880e319f2112c1d693dd23fe0f34a3991e881c7196450b81830c9a15bc2b6864b06ee1b9c16c841d01c620bc537800f06361e8a16cc5b1142e060c32c837918960b642d7853d07590b6636d82170dee0b62373c9b501c620bc537800f23361e8a254c0fd1c7e12a233fc8b3116a0f741f544a99f0e03f433f841f09521b8e44b83151b361ab62dc8382895312a45c3868589f22dda254c0fd0d0a13cc5d98537189612a2342c0fd09f2066c09e8bf08cff19fc34286a593821d3c32c912f027a1a3673f864b0d1715b49834685878603f40cf912f028a04fc8ff80f713dd19fe1e18cc686ef0f2c12f838b06ed064606d8e028253012c4e6801d025204dc67d85ff1936012c4e6801d025204dc67d85ff02f202240c84179939a0b8c26286dd177e3cb40bc848d19f23684452417982f2449406c41918bfe007409b8029085a039c0c8921517ca19fc18a8dda832334140c8467f87260a3c6808afb032e05240a18ab519fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc0cb80b9029227bc52f854907660ea4308904b0b3d007e216801f19f20c445d98388813b0244009842d0a12007c0548a6f013a411c1d3874d082626d462586a301a636ea00fcb911dee10b46708be501b20c5400f87850ede0e0c2f38c4b0822475a06ccb910b5a10b45988e2301a3046c1c14013885a02c400981b319f1004e5c886db016216bc142801301b2034401a8132850b2e4442b842d17ca222c8698576848702441c980fd0966088428a8d690db60b8c036807d00e20a440cd81cb028609545fe834713de13242cf844b0fe61c02120cec10539029e053804504823b040c487ae8483029c0c48a17005a3b8407bc2df04de43945bf40c185061eba053c189008a02440538ec10a361d040a680c1065e12d46aa904b03ea07e40fb80f700da29bc0cb80b901f2068c4f7911d0c3d03de7608423029a1d045c8809101ee1acc2d388c281ef108c2d6855b1fb61892060c14d0e82146c6b48c6101da03e40438071156a35541608a272749029e0c482df014e03dc12080c1015229bc04e904704d61d3485140c1885a2dfc6258383062a0f5406042418db6090a07bc0a7085a06245c880450122146443d814f1fce03dc6cf8cdd01da03e4036806f07ea0c9c1c3845d0706132c189846f0bb2416c2ad904b0c421cec0d140a78312011404884b3054e029c0438221033a03b407c814919fa001c5058a19048210fc21e870b0c460a140f24241800e28e450c8cfd145e282c55a8a4317920e742e882410e0a2942120c43b11a21c2c09884530fe61ffc8d38366814f0b7c36d84f716fe13c467c8241014e1d3482385b6854f062402280910a3221ec0a78c0d23ce0fd42f0832d210a0b7c5c886db0f662dfc5fe82a723191ece36d8b9103be463405c86fd13de167c2d247af97220a723d2c1f50c4503de36d80b101ed1c16311847906da0d9c3ff830e8c4708a48be822e831302440c4826384c603a20c4c0450122274c0c4862725d5169e42d8be50f4a188c31284031d2e40920c4c0450122274c1fb87670e621cd432d8b630f3a16fc60789810b4d03d602f8c44808b011407e80910e0a03d40c481a7908e0e4c50d92930796175455689028313211c1c980fd1ca60a441e583cd0baa405c0d389031c8235b207ac0910e0a06244e3804501ea223c2988cb91292175207ac189138e011407a92908f53211c1c980fd00160a3c3008e67130228a460d4705831201143d387051722271c7d447a79722271c5b1470581fa1a466cf82828313011404880fd0312066c0cf8041108e0e4c148930d163e2ee458e4189808a02441c980fd031238fc447842325324a2a0c4c091008a0e4c5e88188856b116c2654189812201140c48531111e108c3b882b520ee02c406c8013208e00cc01a9301163e1acc2bb85aa8d1b03f40cd42b5872603f40cf807100fa1c120c4c39301fa066c3b3814f163e1e7435b916a808b024402289c7172239849c38189034e223c15a842716910ad607f93871cc21a3473341a781fe211c1e683cb029620ec729838f032a399c8ec806f00f62b5c51a8f17061a10ec48181a683132e444e38fa9138e2d946309384808b024402280ff05ea223c0cd8189029a196c96180ff0569062602280ff0122211c0cd813d05ea223c1fb85310312196c3ad864b0cff16c41a9418981fe211c0cd813d223e109c0c489b485eb211c07f83f706a6367c0cd85b10cb62e5c7da4045808a1dc404883f725320bd2230c4f716ed061e0c38b7f18961a42197c42301622dfc6258e0e802702c4197801285eb0114048912703770fdc5e84115814e077c82381ba808b02441fb804502961d9c39b922d0cb644dc2d38ce0808b011432d8b970506338207bc5af0b5a036e31d824a808b02441fb814f01b603dc5e8876701621cbc6cf819d0b6a1c8c8b080ed01f21acc52389ef0d0a011426892f481ef02441fb85110a1616d439186b71a920bd206dc14f07ee1d9c3b5872f0d86169c607409181b6251407f811501ee02442304115822a19fa3becc071ef9045606d809101ee3b0408a87990efa10cc1518d908f3303fc6cf477d8122036c07b8ec1022a03fc6cd819f03361e740a081470f324d8400b877d0ed20f341e283e307d214648bc8ad70f430f341e283d3071a335c845479d889e45b23ccc07b17a234ec3c6c9ef089e417a08ac727130e2e4457040f781b6251404880db01fe045407b8531033e066c09e8aed010e4caa07bc091022a26fc07f80f7056a35a409542b5a9220ad2095c65b18a1045607b812b0e6a04543b486b70d864ac208ac0f702561cd408a80ff01b6366c69d87690efb1acc27a868585b62ba4a34412b822a024406d868502564cea08ac0ff01ee024408a8d690d0904566bc86b702291dc6211928c8d1f1da449589290ed61cbc3ff868f280912a601d822e87932af434188f7125612a4494412b81fe088207bc0910d5a036c5c88727130e40340438ae1033e03fc976409181ee04ac06d872b0ee2251439589f701fe0f0c074819b11624eb4020809107d2005c1e44779984a4ed438ec71d0ed51dc608584b500762f443b4844f14ee1aa4353822d045e24a403d875d88ae07923a8c75b03ce2b6a395d3bb07ba19a47b393bc8e53058c3b447258e461c2638483dd0cd253749de4723a78a1c7e3b4876b0e5e1c762278a768e2f) (ReplayFast.packedGroup 6 0x3a62065c65900261b6403e83230cb2004c0cc819f033601b403d8e57116214f442e8e8b0759030638d8de2817f482c3e380c080fb01f46cf8013019602fc03e86050ebd02fe00980bf04421b7c03e80cb1ad245345c889cd05c61d343c8407d817e032c110807d26ce002c141407d819602fc11988470cb60e4c00982210dbe067c036807c846737fc3d740bf8026032c11986df098a02c413b8847085a04ec1c382851ad2367c1a080be850b196c04e427780260e4c065823304ee02c42628d691b3e109c09d838705f20d041e680bf884e2fbc18a831102ee02fa13bc0b10dbe196c03e42338026032c1198847050a09dc462819a850b0e4c009877107b64e52119c2331b3e004c065823321ea09de00980cb1b3e109c8a6824397223cca120cb9100d108ce06583930026081c0cf819b00f6260433a83a90ae225ec55c8e46840f004c21380e307b627320d9c9cd026b109c73440bf97ca1e8c67c80be81ef3e943e380c10751032e0cc8393002616f2060c7ab154102461a088a480e305ec596406f82f6134c007404394ba29ac2dd85d6802701bc021801300e21c1c07680f90e1901c604880fd0026010c0378091053201c407f841f0182032c09e817b0302067400783130bea407a065c89f09ee2ac2048c0c10086004c0378299113e02440cc82a50cb21d3c0cd813d028a04fc32585b1033e01ec4f78a5f27b6175a037c06f01fa03040218091002606cc03780fd0182032c07b853106f903de00980f7033a01bc0a386670e5503de06080cb0eb6010c03780fd01fe03b400991d90e56060c07b40cb808619e40484049809212a2037c043026a024400983930332067c03d806f051e0d4c29f819b116209dc0658a02826b024409a83f701820b7c77e801313a2024409a83f70182285c16f865904de3bf402190ed05aa0b4429789a525ba085a0d9c9d10cf2065616f8efc830f031c1a941358182010c04880130332066c09e867905be19fc05440d988060d4a068c2590bbd030602180130e1204d4333891c8087004c04880430dfa0fdc1c986db05d2030432c80d11df9010e048801300e203040218df101fa196436d80b101b1043e2d8864a81b3066403e40c18182004c03880b1012205340cd819d0b0a3e1c07680f90db60ba45789361007e011c7dc814d033603fc7c381991162216c43681871561030600980710122030437e83f707260d3406c85e28183004c03880b10122030402186db0cb20c8c2d780fd033204ca06cc86d10d20362060c013012203042f140d98db60362060c0430db601c4009886d10d20364009809101fa043c309868c80871dac00980910d66010c06086fd07ee0e4c32c82e9273603463c589d10e9d030600980d10121010e021801300e202440a685850336067407680f926c2011c068848509ae0302068c199116a248c068418990be100c31040c18c3e1cf436a40438d6601c4058804301fe03f41194043802601c4058809103320304021834d0dfa1964359807c826714f41d44043802602440cc80431169036638d813280870304359801300e2024406c810f0dfa12141c986d5008619ac099c0b10d0a149413682e315e21d4c1a490630596411c27380350b564f4444d90ac821f06641a940d980261fdc3f5840313d22b5449180710122036435980b107261a142688199116221a467a40d980260244068c19912f503060098091033222d41fb81990fd61fdc49183530d861adc1fb94a312e502a650b865904de007a053c5ef0662152a038c091002606649d6404580e2531a021c69b0d3a1aaa00fc64b05a22f9c68994b8802706245c8801f0086004c2138de6807b522c51a8a4707461e5c4a5810e8027007c021802d002606240228ec11dc23b04048884701fe0f340538393001632c4148828f226200f2053cec1142e0b7c13782d105aa122c1034043814e12cc00f80910026211c07f8189008a0f3430083cb05fe010c0548393051e286c94990db279a03ec3f9807106620db2054c0450122062400980ff108e007c25980a70796010c28d83cd05fe18042cd80c10db602a2060c0ff010e399c914948b1422188c15c81f714a225341ca86c48153062400f8eee8087010c1c9828f21b613643bf40a78966007c04880130312011476087a900870b7c50b8b91005a3b8419186b30db62e54811401f802606245c8801f0f32109c048884701fe0f3417c80430db6366c1c1838918960ad203ec4a10751010e048884701fe366c2d683cd05f2034200fc0450026062407f82210db62e44048884701fe067c036807d00e216b42d783cd079636ac0cd855b0a7a0bfc1aa8363167a17ec1d684850806184c5a38cd70fb5004e0c48b91008a004c120801303122e4414e8013003e00b47708189142e010c25a8cfb085a0244053839301fa2e440228519051e14fc12b80a90d661e1416882d5055a122c29a806d042e11140328f28815303f4048839305220744680802d1642003c05c809d00da06540a38981167a46dc80a8ba516e90276590842d1f4d010e2168b910db602c442b8b211145007e00981890181004e04880a7072603f40c480450486004c28d8741029a007c25a8ebf0d7e4a7200fc0fd029a0a3c12c82911aaa065c02193908027011405380fd0122367c0c482430726004c04e82911a0214fc0e8801f00da)) (q (ReplayFast.packedGroup 6 0x64429b844318961024638419181fe03f42784141883e01c400783130bea064203ec71b2701006603e801300320504130407d802601f400c81df02821b7c63b829d048e26f44478527194226cc39685e921d1077e00980190282077c130cd9f063d091e4de86d90dde2f8c8a089a90e32490a0efc07d0282004c00c8221280505061308d9f00fa00640ef81411e0a35a41304141802601f400c81df053a09840a089bd07ce3e1c29882470c8a216c145429d8dbe360a145d1fb1941077e11081de84c3077c00c807d0026088436f8261051638fc152428b913e1d5460b4261802600640a081df04421b7c03e89bd051638fc3ad82ab053a098457592ff2282130c60e429d8dbe26f42948ae519e10a2e44f82470b221d6c29882618dbe26f45758ca124964bfa123c6df09e631da0efc14100fa004c00c89bd03be1b7c26280b126e64bfc6788bbf128e111c48782470a9e36e42d787030aed091e48787a31eaa1d542e382ab21d24f0c1798e3c83bf050400c807d0026077c12385531b3e098213bc3c3128909862988b8309ea12ec9b9823b0eb20cea123c1df002601f400c82071c7e1d6c155836b047726f4874893e840f081c27d8b76840f0ebc5c141df854e05020c3c7690e661c746078f670c790506009807d003205040ef80bf1f0e061a0efc6d9137a1c9c28041878db20b8c0c34141844205020c3c753242d050e15e82c309aa09641d183ca828301f400c80130db24dcc4ad8445017e367c4de8b7717121c644c240bf8db226f485740458286102c30f4019808a02fc03e80190026067c0cd806d010e04f436f812b0e6a367c0a6876707ce439c568412b9392196c88585ac817f011403e8019172202fc0cd819f029a021c13040bf80260884103407ba5fe1b3a022c07d0032004c4e480450dbe131497f86cf1b3e2b9a022c07d0032067c03680450336010403d803b056a01f400c819f00da011401d8013139235440954045802627245c886d90d5a16b46cf910a803302fc43480450031032e16d86df03063ce406581df04d605048738cca8283130c11d91c081970b6c79c92de817f006412380cb00fa004c0cd819f0b7e010404386df017e21ac0a08b3d053902fe03680411982061c05f82db1e7209520c3c4bd170602fe1f380c3018e0a2c1d9835329121d9c34a91790cd1006600c80cb00fa367c0cf806d04ed006600c80cb00fa004c0cf806d017e1b7c26282db0d0a3d2c878826d0eae1c8465340bf848e00ec05f863307b6113c73940bf830e067c036819b0026032c8fb80b9018e02fc787841f15fd061e123819f00f600ec0cd8041030e0ad60a087690f1a1daa0c3c013165613040cd813d019601f48fb80c7030e02fe1e183ad116202fc14a418799f2107c2dc84ce8033091c1f38d5d048e0f9c03e80130336067c020806d056a13140c3833510d614640a08bad26c20f741e7801500320a2c1d988b30d5e1dec55041878082091c1f383c318fa061c9b042b5848e0a9e1f383da848f091c03e80131396032c110831b10d2011614e819b0b7e0114478429da9121c3a123c0130db201f44e580cb0336067c0368247029e09de30384ec848f285c82e40cb819609dc10c82470026066ca48813f145229fc28d873918ae35e422786d70d421a7c15f8bcb132d09de0658219048e01f40cd819f028a04fc9b08017128a0f0c1e64247836a032e03e8013139635a432c80cb048e08849cd4247802635a403e86d90cb2229c17782078db2196445389cb040e36e412392ff0b2d081e32c86d9139615b42b78b54819735a4065807d0e4e004c36c89cb2701032e03e8d6900261b644e58659114e2c8417784c510ae16345aa407d802601f4065820704ee273c153829d05460bd434842a784ee081c03e82a7053b004c0658277053a161418f429d840e032c13b8013139e01f45c88221270d09de13b829c85472e44730429d853a3b041038013019601f432d8283055a10cc1518bce853b0a7413bc62704ed0a7614e820700fa032c009865b055a098c6ff42ad939a398214ec29d0b0a09da14ec2070026032c2e2865b0a8d081e1038d9f053a004c06590f4853b0a743138206853b081c13bc0cb00fa004c5c889cd1ad23982103c013019601f41198207139e41fc17a812a840f032c009865b040e09dc423842d20fe230c0cf8889110601b4163893b205909de00980cb0cb601f411986790dbe02c42d7853d0c7d081e13b807d019608cc1fb80130ece081c39686df098a02c41a4427780fa032c2fe82338026196c36c89cd025606547608232819701f4065829d1b3e161413b866b054f0884298819b027a4caa13bc0cb053a16146cf807d002609dc2da803b0e290a7603e829d05be004c36c80c10cd6032a14ecd69019503de2358b5e819701f400980f704421b7c065829d054b1d6c3a882db0336067c09e806d04aa130c57290cf04da0b5214ec22103322eb479c818305b6067c036825509864fa2065c0f701960fdc110819900260ea43b587670d0e1ccc53e42998cb20c8a07bc07d0026032c13b85b50d6600ec26280b101ee38fc3a88da681ef032c2da803b01621acc13b83f70026066414c853d272e40fc14a80f711610a660cc83a884ef0fdc03e801313aa19e436f80b123c2315c16d40cb80fa004c36c8df10cb2032c4e282338e9e) (ReplayFast.packedGroup 6 0x4bc07f819f028a0504213811517be04bc0038013003a04dc01e86cd011204fc3b441458282109c08a8bdf007a001c0098ddd0ab23b8a09fc72d0e6a1c5a097c12f01fa04544a2412f802637040a08423007a004c3668007022a2f7c75285591aa2377208ac12f0079012e42383cd1cca0bec41d8e5327d500f6025803d01d3004c039c08b01d1012e003811501fa0504039804b007a004c0458cdd05be271c3a9865f0e361e3a08ac261007901ce025803d0966004c404808b0a321454039814f10f648641fa832b022a03b407c8bc9128a173c60741158026022c68a4073800e004c01e808b0096145408a80e701f204fc92d80731dc2079c988413f8966004c404808b000e1b4c7598c3f028e260450e822f126a082a08ac007002600f404585151aea496c84f8073942e0b7c8e2406f8e9a16da025c03d0966004c404808b000e050403789c71b82067402580ed01f21544660406f807a05040228629009712cc0098809011637040ce80f90292199c08a4045884639a201ec0070282012c0094007800e004c97780070282004c01e8c951c7e03fc19e403d800e00f407f8e3e807b001c7608141138e33ec03780fd128a01cc07e80f901da001c28b814b002631ac6308bc913de287401e813f19a237d41048a13008a21e426c8cc2827f1cf434182c504121b1c2429335080900f621d843f007901ce003814b18d2004a037ce3f000d00f6003851701fa03fc07c80ed0296004c0398b2f1792291c5298a2925ea11e49bb4007802600f407c806f0116001c0ce9229226e04c6257917a800f04c4003806f0026022c01e80fd0282318409ac9c7275104c603784b300262024045803d01fe03e461f81452916045651e8a3506de04c422a915a80df050401e80ff084603f4003806f16fe13dc25c8c4b18462f52037c0131fc2001c0a0803d01fe03f44a2806f000e00f407680f901fa05343a081150a36355416081351792435c5148bc4826b1d040a680130ac2080c0d1861e822b146c21f82c1040230e201ec261028200f457680131fc200f40a08134807b004c08a803c80cf02e45f7403d800e0504033803d138e35a49d440a583d6165201ecd6900790116009807f00e615740228c38807b001c0a0842700ce004c448806f108e067c0cd807f027a04fc1e683cb071600f44da841709a2312c29b406f91220ba42138b7f0972312c611841700de134c052818a80cf004c12f82610282019c09acd69130e04d2033c141052609dc28d814d00ce0a640cb40678026019c0cb42778282109c448865f04ed0a6624e8393002601cc03f926a84ef05044614007851603fc07e8007046719e44a240078516050407f84230026022400389c718c239a2003c51b096a004c3698089000e08c40a6874102120b02003c4b501f203b400986d30112347411781f5000e29841628c3c828308cc2b9814104c3370400941e983d2068211bc8f9112505060a0830b002505060a08237046603a44a24141846e004c0a0801d0466022414d4237833e004c11b825f87ce325211bc0130112050411982e3046e1d4c4e0853104be060c2b5943e84bf27043a982e305ae256415942378026050408c82330f7a004c27c8236828308cc0098803028209dc45a4141833e004c12f86bb0d8e0504607425f802601fc37d88031166216c13083cf07ba004c08c8233100605047c3825f15722aac55887d10f9e112c2c5938b28a90a2e6ba801284c3484c00942418e3618c2119c013032b200c17b41418026066c09f9096825f004c08ac6cd0b6903de139801281eb0b5407a8d2481832f8c472914121ee195a04ec8e71279021e27c8b9d089101f6499875912b2386a00cc6d108160eca009c01901fe03f40098944803703f44a24013803203f407f8013010e006c4e7907f00fa0fdc33c9299046901f6060807d0139030600d801901fe004c04389cf013a1e9c33c86df098a231a04ec013010e006407f875f0037021c00c80fd01fe006c33c8235003619e41fb819900261d9c3b5873314fa1a24a25407d810e006407e80130db2271407b801901fa19640ca8e792735006e009801b0332021c00c80fd18ea027200dc087003203f407f801300fa030409785850a62006c36f82db1502045412a9409265504be060807d010e006407e80130db203de4e294c3138a3dac0a6903a8183004c00c808700fa03f404e83f707b60fdc0cc919f116222d43b587670f8e1a6c5558a7d10361a1c1dd409d8db227143a786591d3101f6043801901fa004c03e83f7013a0f6c38a409d8026006407f80fd010e02742c2807c813b107c44f8ba904fa11840a0407d8026021c00c80fd0db201f416f80c080fb006407f80fd010e004c36c89c500fa107c0a6819d00da2ea467880f7177d021e00c80fd01fe004c043812f1d8202c41fb809d1aba0a0a04ec12f010e006400980fd1d8202c41fb8d5d013902c64e682a2813b006407e808701fe196c11985b50d6600ec058809c825f004c043801901fe09043138770810f06645d680870c4e021c2fe801901fa03fc33c804f025d021e3358087003203f46f840398072092a0efc19904c1021e0ef80130db2006407e8299010e066407c8261916222d442e819d29164daa0efc01900261b6407e866b0cb22c84191866b003203fc20f8013033203f4458885b0282))) (q (q (ReplayFast.packedGroup 6 0x1ad4360916a80cf0074086894500ce0074009808b00360fdc0cf876701f21cc40ce8feb01d9019e0338089001e08d400d8013022e156400e8007024e04a44e48ef68253189c00d4127a88e004a08bc00f0306019c5bf8099801e0224107917080cf043400ec0670026003c00e80e71b3e001c04484c50026003c00e80dd1bf602640bf813e81bb006c1bd801280cf0224009800f003a037429880671ebe37ea033c51500360f9c06e841f000e004c08b85591bbe022403388b511660f7485c94dc822f022409340dd800e02242628013001e007400d80dd02522fbc2ac81170292051a06ec00701121314009800f003a04c40c180dd1bf6026409f40dd8112037409b814980da145209bc0070112131419a4131800e02242628013001e007409887d51bf504c6371801a8253004c007801d0112001c2628bef01ae05dc20f8ea311223a946d0800f002615d43ab864e81db16d400d40e9a1d24fe2048c3f712890226048808901d22512044c679003501be2228e6c8037006c0098073000e01bc007801b0026007409b80890e363ba2044c01b0026003c00e8137000e01bc36e80ed01120942076c0ed001e01bc1718007098a1b7400d8013003a04dc6b390f102960c2450b81a1049e2132076c013001e007403782e3000e131436e801b026e359c87880d71e5a19f407681290ee615ac2db8c110a56119c098864f113a4f52098c007002615d43f189428253006c007806f000e1b74009801d026e19f4303832281db001c03786dd001e0b8c12080128113003c094801280df024400d40298cbe151a00dc00f000e00a436e82e301da006c4e6853a805300a4003801b0112003c0a682ad210a197a014c007001e00a417186dd00dd03b60868088808b319c00c803d87fa119460a4029829a251400d814d007a001c4e68045011200a40a7403d801e0b7c00389cd0ea6223c298803c805303e407684b10026022c0038029033a052433389ef179228d45088131028205147be830f0a823a6a0a2c7f51002051486d879a829f0884044414d8c5a02220a2c7f5100217020a0c4850d0504c600986bd06e1006e044800f000e006c17186dd0282043492d8131028a49c40094145845613c42244141800e006c36e800f05c601be044810d24b604c467c806f208e2a0471d413189863922037c00f00dd0436009808b0a29006e044801b01d30ac40094089801e001c009808901d2043409885ff1f9504c60078089000e03a4009801d02f204c2074c013001e0074044800705c6359c6fd86dd066603744e587190c6103760cc88b500ce1452044c0130112003c0a0407b87862e82007c00f01fe38fc00780e900f5026e4478da280f701ec00780ff0136211c1fb858507960d4c4bc84db07c9026e003809b084e01ec00989c901b9026e007801300e6026c03d800f0b22001c262814d028a26f45c1852d122225645be91aa828b053403d800f0786004c1fb8585052a22c43fc87ed1f4a2aaa03dc00f01fe38fc00780e9000e026c36e8145098a01ec026814d801e0ec4009414b800e272c009872705d2052c2b58e3280f7272c03d414b93961c9c36e82e928fd051600780ff1c7e0514074800e82030f2c1a985eb02010516003800f01fe05144e684271ad239a20a2c09b001e03fc0038013076227140d38f6a8137003c048c09b0025003e0a28007001e02442e28013011643fc3144145828a02448f98012828b003c76080070122171444892148123003c0038013085a02440a285591bbe3b0477b86271391051e2168389062a37220a2c007028a131400789cd0dba051c4638130828f003c00389cd028a131436e8bbf11e6024428d8741000e273421688c110b6266a0a2c013011231840484131800e273431440fd8726403a048c00f000e10b407b800701221314007842d1d8222445f783a702f601c420b8c4b09c214da048c007001e10b404880f7939e4a5a048c007001e08644e68cfa801f04c407e800f003703dc4a2400f8262006c0a28585026203f40488007028e003c4a283170025003e262841f207e06040bd800f197a0c4c2fa837e828f04c400d8679028b04c407e8091000e27147b5814518ca004a0a2c0070122271409880fd1ed6004c04490ff026203f40488007113e1d3c4e2814516ee3b7c4dc414581fa13da098c0131b8238fc048828b1ad2049a026c6dd138a251c97f804c824f001c15b4115949627a45218a51074207dc12c82ba8123024439c85a318ae0f9c4a2409180260244045826101f2077c2b94091822a006c0cf800705160454760806d098a1b744e5841f024e31c41c38bbf088e0242033c007098a019c0a34115833204c445a8007028a131407681151d82107c5f783a7028e31840bd814b062a0c4444b841703224a6a0a5c41f0bea0e020a3c41f002601b45978389070e30b418a8341284d051607c81990026022445a88b110ba16246164131822a3b04003828b0dba0ba46cd8af1083e11c208ac199002603f41c980b30a2a252c0cd807f1d160d4a01ec9b904de03d2003c03d0026001c08a81310026325401e411584c2001e08a80070026050683c801c825f147c4cc8cd91336252c0eb8192822b045400380130112022c00e812f026e0a6a097c013011604bc01e86cd02820d1209fc20d05b62e0414b8300825f004c09780ff1b82) (ReplayFast.packedGroup 6 0x10842098375162500be00389fd1d060cfc0178a568113001c4ec80990842006c5d0807080b3001c02c82eb0252022404c40dd9296253488c408990d230bc00388690e82011c05b851b0332020c58880b913363e744cc88ab185a3d0c4a687ed18ce2b1413382bf03ee4d4a041c007024610840df8b6b062617d4a2b4059800e066402c8ba1011221a406e810d01fe052405c8b1080ef020c03b8b3c8293001c24b81991742108407f8387071202e419f8f2081bb001c43487410726011c05b851b0332464c4bd903711563d0c3f687f915721e6c7238291020627bc03b90588113001c02c808903322e84330923700da2c4405c80dd000e011c05b84a7072606648c9897912f625341cf8a6d157a16ec1dd84070227119447040ff800e1fe43f68047016e129c24d83930a36066407f873f02261e1c1cf411395921e6c48593aa81ff1fb428d8e8f064103760038393008e02dc0cc919312f22bec4a68eb70d7a390c60783bb1e86101c8ef88aa8113011c0cc8ba100e221a400387410726146c02380b701ba022447f899a80e3001c741811316223c3a030c00701321b643398e83035e259a02cc0070ce6066402c9383000e0664210923711623cac42d807109c23fc202cc0070132011c0cc8e83035e4e0c00386d90ce6259a023c007008e01641fb806105ba03fc11e86cd0376084496240ff83322eb407f412f800e02b493440ff800e011c03082dd024601642108171037e0fdc64a800717a202b2030c05907ee011c0308c9501fd045e003925681ff001c11e8bd105c1018602c83f701da325403040ed83322eb2030c00700b20fdc023842117a2453431a4059800e011c4ec8059024601840768677085e08f43048b091d0e063409e8a8502e601b425988090da6004443d805124320dbc84985cf1535018600380590246011c4ec842102e2004c09481170c110166003805900c20e4c02389d9280219dc2178e851d0e063403684b310121b4c6768eb30a7e4b8c79783d90b490166003804702e210841c989d901fe19dc74281c501ce3a0c3a680591a3e0b4207fc00708420184023819901fe200c0c6817d0cc103b60cc921300c3001c02389d9047a19cc04c81991d0e21ac0fe40478bfa011a02fc03b0ec9011e003851b008e19dc217805f02460bac3048b09027a01b403080ed1faa528473e8bb101721d0443d84b3101248641fa832d0656176c1b785cf060503b6003806100be0bac0238123161210bc33b851b096a1b4c076853902921d0443d805119b21194242812f0809052600386d3096a01b41758e81162213344048b7f045e0db4495814783e633aa076c00700c212d402f82eb008e048c584806d0cee146c0948aef0e8220240288d1d02ee21bc43a85cf16950186003805f05d6011c0918b0900da182409e842f0a363b140568099015e3cac3a084b510f602e499992471f320fcc6878c4d178e357a02fc007008e10bc33b851b01da0bb4a508e7d10f61d040a38149029e086c0bb84b3176239ec5848fe51d06018402f847503e22eea0bbc5cf19b1053e28d887b0e820e4c29f901719b10526003804701da051c33b82ed085e20245d88e7b16123a0c03083df0705051e00382ed085e19dc05686db1612071c74180630b5903b60038047085e19dc28d84b5028e01fc3f8880901da0524461885b111209fc4419333062a03741f089e709c6140c006844306a2362a0a6c7f10da60e4c29f897b0b4a34a448f81f702971cfc81040ed800e1b4c80d83930a7e03b43a090370b3e4b444f7894d251101fe36983931e3201fc6a683d91e1905260038047112210bc33b88c2828f001c023842f0cee04c49728a990f5e1e141418137800e02bc14241318726146c25a853f0e82412c0988f191a520f645a38f95204904c6003851b0e82412c81b83930a7e4b444a58a71153e202c09888c310b6402466c85130d96074498c4131872614fc4bd85a51a52358c49181f7093e1ac404092ce824f001c330939a808f011c4e88199024e200c086936f0253001c17581230842006a093c00705d64e0c77e4099800e108404c4047800e066402380ff05da045c3308e7d275a10aa08bc803021b06640be40ff90060e4c25a91931e19011e00389d10ce6011c1768bcd0db64992023c3930332146c25a853f01fe1fac0238d2910d64cca07fc199072612d478c926c808f001c1c99193033214fc80b8cd712f61fac16c89231a52281c39f933303f21ac468e8869008e058207cc43b03ee11dc9a388e081db34a42d281ff06c90376003839301ce3a0c01f900e80af016402b86f705a1026600386730026044c0f78e828113001c0738e83007e161a03fc4a31d6501ce0788b3c80cf018c030801d800e02bc1c183150bb1006e00381750cc20712009c0070ce640aa007c0070ce63a22003c089001e001c06e822b00cd001e03f8073003a03fc6cf86070026370400389c90036004c039855918a101fe09480738026007403980070112131400780dd05b6007407f807f04561d440cf806d04aa1acc0768b8280ff026400e80ff0036004c07c844f021a1cc4607819f033601fc4c0410d803603e42278099003a03fc009819f033601fc4c09233181d03e600e80ff003608940094099801e03740c1809900cf2e0c00e82630035007600e8089001e019c08682348117)) (q (ReplayFast.packedGroup 6 0x37c440486370b9e24d421386fd14ee46dc396878b0d6624ac81288f91076068c2a24427901224d42e7802f108e25e44bd8d4d1296345c6b18329239e2e6443b85810fb5052e0b481270366146c017807f108e12c4300814b084e023450688090da630042ca44278366016c1278efd061222e401683f900da0c0c9718d1d0be202e40a0856513de0e440ab8c4687f30ad41f2c24f043606b40b7d2dd0441052e0b481270366052c0b741b3849e086c4e68e5c82df00bc423807f12f625e42588169024e016c127821b1dfa273489888cf005a0ad40a681ad00da4b8c68e8d16829b00bc4238979129601fc300816901ce08841e58353007e0e3c726405b849e086c0c68175112205bc00d81110442016c02e84171c0220bc3244127805e05340b481b3024e274410d824f0dba21f2133c3b50b5906ce28d802f00fe05a4127821b108e12c45d093ad1f161b6442e88630c024ebc9078a6b14ba06cc37e84850f16152453b872d03f20b0c15f80c3167a16ec03a937f075906ce633802f108e25e44a6898d019a03cc3328267259903361e58353019a4f320b4c02f072605a41f2842d036505a60178847020e0e4c0b483e502e6094450b84271ca60a3c80c883b07f20d4a213c21b031a224400d81490c96035c2ce43e5872600bc083807f108e146c6d681b314360a44300883b07520d4c4bd85710d2e16ec7218a6914d61cfc5078a95236e391c0f141b3872600bc083884707960d4c2ea894d07c901fe21381b3032601fc0e3c1f3035e071a03fc02f029a109c0d9819303760c240b9807f07ee325433c81c50382131409fc13f0441109e03f83f7005e06cc213842d87b6002a213c427085722440f992c2836717f403fc02f108e086c03f82510366038c0e38bad035d10a60e0809519ee06fa0e3c17302de025417241b380fe05cc50b8251043600bc0b481af038e05242ce8095015e035c9858e3682d300bc4238bad084d01fe10d807f049e06cc0d7816f012a06fc1108169034105be06e814902de08820a5c4b50da62d64017884712f225ec4a588cf19ae40945cc81f9029506ce017807f01c605364358f8a81c7093c10d81bb00360d9404a822080ff00bc4238107072601fc1488a1b1cbe20ec1a9897b17721edc0108a3080ff086c017842701c606cc03f826303820d9203fc02f108e12d40a6807e81c722440ba81bb043602bc071802d03860d9409c87751b85109e1c9802f0603041c1bc404782460c02017c047016e19e40178209008e2734212c183179d0a7610880af01b903b610d824f0b5a06b43208dc680d308d414e81bf01b900be076802e80ab015412c8b3c80b308d4057841f1642013e31d8355056a0432017c047005e0824034402f844a01641288171013200bc0918129029e17dc0b8804f01fd001e00389fc8847001c3d8440f800e103a210c0071ee9107e003858e8823001c4f94409800e190a202c0071a5d0ffe0038c4887c3001ca5643d9800e52ea1ebc00707ad0f5600394a0876b001c33743b1800e18aa0b0c00702c10ebe0038818873b001c54c4395800e2a0a1bdc00715450dd6003845086e3001c3014365800e3c521b1c007218d0d560038e82816f001c05b4349800e518211ec00704790d1e00383fe868b001ca2e433d800e499a19dc00716710cd6003943c8667001c927432f800e48da191c00712350c860039456836f001c0db431b800e0ed218bc00725cd0b9600382e48617001c9404309800e3b12181c0071e550c06003905085f3001c8ed42f7800e18d217ac00708d90bce0038fb085df001c60c42ed800e3aa2175c00717990ba6003919885cf001c6a242e3800e401a170c0071f9d0b7e0038c7885bb001c8f242db800e488a165c00725890af60038d0c856f001c91242b5800e3d32159c00715dd0ac60038f8c854b001c81742a3800e40e214ec0071d010a660038e7c8527001c757428b800e3a12142c0071cf50a0e0038e8684ff001c6bf416f800e05ba0b6c00702d909de0038c8884c7001c1764173800e05ca0b5c00702d509860038a8484a3001c4ec424f800e0baa049c00701250476003811c8483001c5da4123800e048a11ac007085508960038420812b001c04a40ad800e02b2057c007015d069600381a48443001c6b7421b800e1982108c0070ce5082e003865c8413001c33b4203800e22f20f9c0070cc506a600381a8837b001c0de41f1800e36d20f7c007171d077e0038b8a8393001c17041c7800e19c20e2c0071781070e0038b508383001c5d841bf800e2c420ddc007084906be0038430835b001c0e041a1800e07120cfc00716d505a60038168833b001c5c2419b800e304a0cbc00705cd064e00382dc8323001c58a418d800e10a20c5c0071861060e003842e8303001c5b04175800e05d20b8c00702e105fe0038c7282fb001c5a0415f800e057a0b3c00702cd0596003816482f7001c0d64111800e0442047c007011d05e60038b688147001c051409f800e027a0a7c007037d052600381c6823f001c08f410d800e070a06ec007039102260038b12805f001c02c89d90132066402380890bee001c023819900b20224434839313b202640b8802f00da03fc67c844b021a22ac0038199008e02dc3f687f901ba25e2086c007008e02dc1c9819912f6464c57d8c8d115503fe0038b11074e) (ReplayFast.packedGroup 6 0x10f412d849303b632041464131900621a425a86d3125623d480d861911562cf433440eb814e00bc06f874110d2012c0dd8099042202bc009826301624ccc679899b133222ac47c83dd079e292c4f48ad312a610f412d817901d6039c08640a78376086c06984b527ca029c40186d324263c6409840a7815e0cbc1aa811f014d04c61e7866914ca07ac57c411383ce0eba07fc58300ee18742018c2c81bf05c467c80ff09d9034e13183d4816302bc0dd80b1033e059c1898fc50642120c26540b1815e06ec086835507ae460413e40a7867e06ec2b7801c809700bc28d804b00a70944028c209136d012e284851b00a2181c025405184a206ec00d821b03560d9406981be809714240dd82db0a36094407f83d7000d00be0258627005d00c609e857c805f014c0288393090a00bc0188519009621ec42380a70c02052c8f38bad17920824607873b0aba0484312815d0559029e02980510726093c24286fd005e00c428c804b10f6211c300814b23ce2eb45e48c0f0e76266c47b86d905bd014e0288393090a00bc0188519009621ec42380a7175a08241b18121181e02c402988d112ea252c06f8e5f01ce135c412831a81bf0c1411f87f113d1014e0a0848500621464025887b005e211c78f8c8512ea26541c680531ac502c61c986fd00621464025887b093a23e44ca899b12da22143598928814f08440288393049e121401780310a32012c43d8847175a06bc1b1829d024e039c1108741104a4ccc1e6803f200a0c1c2f74051805e00c428c804b10f6211c0538051016218040a5897912f6252c4a691e70b9627bc89a80df11b205146ad83688163014402580a7005e00c428c887b108e10ec24c832924e20824300814b12f225ec8f38c0d12962f2459e89ef027a2ae40a285c306d202341fd82ff0d0204844704051809600c428c802f108e044c0588050822700bc423897b0096029c018851910f610ec08980e7020e2eb41048363063644c4467874119b1044e01788470062052c025887b079a16a41d483fd08ca0c3451789c319fa056c90c40b19a9a169439d904a814f00bc42380a712f225ec4a681310226041c01788470062052c3008519009621ec8f38bad0b96234446c92730161044e42386010b363e3c0894131805e211c053897b0062052c30082110a32012c43d84990652479c60683ef19fa04f40ae8a5904a2044c07383bd035a01b41b3411387522cfc9d340a7805e00c4025887b108e25ec0898359014d044e0738107049e0a7445881ae814f0f341d487b70d2600940894051975a0d8a018c04b0c4e0534104818d00a2098c15180a704420e4c01889cd0dba49941ca40a782da0a92018c03102622024259814d0412063402882a301ce098c017804b108e39940b28171054a0524110806d079a0bf41a9901706da24d40534165809600bc423851b0e820d4c82585cf126a152a028c14d041204c4025803109620594046824f00a20ab428d8741141a3e740b486fd090a0b7c53b86b316320eac603912b168d05a601788470a361804506804b0e8225e44a6816901ce03cc6138c3a82d30ee42a681590662137a028c13102ca093c018808d096205340c68209005e012c42386d3101201440b881a105ca039c01f8ebd11020ee40a0839913de40941cb805280a3012c258805110121b4c28d874102ee21bc8124131805e05341048505049e04460dd82b3022208840df816d029100c60258627042204c40a6818d0026059413180ad0db60a8c0a48171033e05b4018917282cb0e4c01781070096211c6588dad051e0a4472f83cb12f61364064869705fe436c1d18a43152a158c2208a4f282a173439d81ff0d7e1ac2098c211009606ec0a6815f00260594098824282cb02bc0dd821104c61b6c15180c70b5e00d40cf4013849e004a0afc1bb04a205c4063414d8cd6012a0a5c0f30541049e185816504c20c0c08e80dc82270c348618548818f0844057814880270844009830b023a067a024c601261a01fc03a804880ff2ad4502815e80b7286c148828f182a2fb402d81570401016e1c5818d02ea224407d93cd136a105c01f87c51bd5012e03f802f108e016c1fb814b0096129424c8979018e1ad43608f1e818f01fc02584a5093200bc423805b07ee052c0b4812707b6315c0a680ab018e25e44a68c85157a25ec1bd83ab02261652063c02f108e1fd4400908712f1012e0b4812700fe016c1fb802f07b6315c0a68173029607cc42389791296031c02583fb0e6248c2025c8470c02012c079913a87f701b403c85b307960ea41c782c4818f00bc423805b07ee25e44a5807f0c0205a409383db18ae053428c814b0fea20045a380c70ec21ad47e340c790021fd45a38a6b0e6226340f58dbf0776031c2dd437b805e0fdc42384b312f62334213414d832e07cc0c6829305ea0444120414b82d2016c1fb812718ae0f6c097819302e605341bd412780b605a403f802f108e049c33c8ba1032605cc1058309086a02b417c856f041a01ac1fd93e6824f17f402dc16900fe00bc093814b00b606cc28c84b3085a20242e789350c6e277c53b8a8b0e8a46da216ca1702e6093c10d8e61061222e4016864d07f2068e2d09080829701fc017812702d2211c5d0824f043639844e886d910f9049e0b4824f043601fc017851b024e016c0d9814b0966)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00281af00c60f9c64a80af040608dc6ae82f4846f003c068c3e717a1003e0178243000b03440078005209e181c05b400581a2181c0178945001e02dc0318251005e3bec108800301a221ac002873b26de1fb43fc85f3050a07ac5148ab9181e1b2424981d10d320f4421e88dc800b000c28c80d110d64dbc3f687f91a1e17cc142879b15aa27c414c843f09b608dc00242999a1e00bc4a942858be637ba13ec1930422049a138c38d160e08de1f7815b0671003e001886b0c8a00bc4a280d10dc608dc0318235039203443de800e846f000c11a806328021c44128800e81a3000c43580d1046e092632280b6847f439c8b84237800621ac322802f128a00bc03180d1054e058e128821b1df50346031800310d603443228162831f09bc1744163839208d49fb839c81a31c4406881630006018c1288a17043610a4015825102e6086c0c781ac82c7000c1e1886b00c600bc0838e5320320f2c8e188ad07221fac16c89e918ce2b5411b8a51039e09a414440d1800608d40319401073a1c441284063800600bc29180d1035e018c4e480dd10f6057412481c1098a42ca06ec1af04f9018e001823f01a206bc01782490382018c0b1874104e235dc0cb81c1035e082414d80dc84e300bc7eb82090509058e03180d1035e00bc0f98bcf1fc2261a031c2490382000c11f80d1035e00bc1018163050a065c138830b01ba088403182e31aa10a160178fd704c60dc20b1c0d1040607040d78003005e2f3c0168163130e0ad4441888902920b1c0cb86b307ce2f6213ec1f3179d09c610181af205108fe12480b7005e034412187391aee08fa124c219005e0344121c1af041240a211fc02f01a206bc0578203179e230c4c3922d047e17a4091819701b904de057833b0596092409b423f805e03440d78203179e261c461922d1a761012068c00310d61914068420187862eb20c7c211044204742b783f90bb21e7c9fe40d181be000c435864501a105de131821b0531034606880b7000606d4a00823504c6084414e80c706aa018c42b40d1800621ac32281770006063c39c87410e7e01649b780d10be6077e3fc87ed185a1e6c53b839f0926074412d828c81a34dbc2f98c2d14ee2bec03b80f101a1016610d86d900b1063e0c7936f0005063e0bb8003031e125c0ef886b0a461fb43fc89990262126c2f9879b13e20e7c19c92d283bf08d405783d9070e0e24193831303be0bc492c839c83bf08441258e56831f000c4358523026244f40d5936f000608640bb802f0f92063c3fc8bad0be619a44f48ac500ee2cf40e6901b04521af40fb890a8357054481a418f815e08d410889cb03be395c36c80db890e036a0bbc0032802063c0bb81ab0e7208420c7c86b0a46063c999802f0786041c45683cb0fd60e445a389e915aa08dc52a849314ed06ae0bb8741000621ac2919333096a06aa0edcd5719ad06ae0578235003a0c9c1fa813d02a2055c15c810d16ea08b41aa86b316410076057823507060c4c15a801d034304340bcc56f06a900161f981791042136c0008005267105de001886b0a4633cc098913d133223e40bb418f87ba52720bcc3f507e60ce4410916882ef000c435852326de17cc3fb879b13e2292419c83f507de054426d83a082cb08245e7413182ae4d0a053c0052511000e01781bb014e2f7c0bb817119f2000c0e481650309000e001904f026105de017816502ee063c2628178831f029c0b28177032e044410180031b1a04c20bcc1c10376063a0bbc0030aa604c20b4c85b1c25059600186e30261058e0f988c2826310ac053c0a70c0e029c01781650262064c00181bb061205a414a920b00761fe40f081630aad05a60c98171037607040bf90e7044204fc6a3829f15b1059e0178c850791059600187390aaa07840db4131814e181c00183e70602029a07fc1070429029e01780a7128903ae14282b302da0d52053c003014e0a9c05b40a7814e037e0178944814f000c371800307ce3254053800303761c4417b40a7836a000e01780df014e181c001408f87960f1c082830c8083102c91f4003814e00bc1e181bb02ea038c10d8107079a0f2c905829511621eb41c5885b10c60ec420b8c4b0082272c001804b84a23bea001c79b146e038c08383c307960f3429b84d1279a033400182590dfa0c3414481cf057901060538119014e038c08381750786012c0dd815f018e098c1bc84b509260f348ff867b13f229dc39f8d1d03f20b0c0208017011d029e01780a701bf082435240a7805e029c27c80de814f029c01780eb10d204c405b804b0e82141c4cd8999128a03fc24d84a702c904c601784f9026105963f687f902ca242c55f8a4d12a229ca0b2c7ed0ff221a43a081f9029a096c15f414d8aba29444f484030c3905162ae86bd03f21ac207fc74110d2266c4cc874110d240dc07f88ab028a05342af861d0c4a106421c815916ea0a420a6c741206e19a403b8afb14ed051644088ff00ee19a207fc74110d21fe43f680ff15f609c40ac8141203608bc0fc8b3682831a7c2bf94a30c3904c601781bb015e3272075c9cb037605d410d8071065e06fc2799151074e2cac62584170826225c2468b7c814f00bc27c802f128a03ac053802f01be012c3a08869206e04c4401802f024233cc4cd8999115623e41ee83cf149627a45698953181e) (ReplayFast.packedGroup 6 0x479c2348d0f0c72528c671861c82cf014c02e800511ee11a2035c05d00a6001447c846880a700c40b0819301520174017817303e6014c03590e702ce1cb47a882d720e20b44120853504ee12048e64167815200c40b0819300a601ac16580031012001436681f302e612cc0b381f1125a18e402b82fb095a23540368b990b660f4c1e641f180a6000c40484b31269059e02980031012001436684b31d6501ae0018809000a1b340b084b3011a2f446768769089e1cc4603836e80a702a40f9803102e605840c9805d000600bc02980ad025e439c17c856f00d6059ca0e834b1a66120c8e6416783e6222496e405780060174259802f02ce50141c683e32899014e0028031015205840c9823d03e21cc4001805d0a3200ec0f9817309662f443ce86fd13be286402b933d0396301c0be8303035a039c11083cd078a09fc1e983e3071a216c0294057800a000c01d84b3005e10ec47c8eb300ae24a20f8cd3b0009058600283e71aba05820d8c3550219058600283e700ba146464a80a9006200bc5e887670f3a0724097873122f2293c4e18c0f047a039c56b8a2714160a3c1488c1b1ada0f4c1f18fd90f4102a60b0805d806200bc02e80a9031f439c0d88147839205c416740a9828e02a202ec0051b0202a40a38031032600140c7818d0d9a05c40f9889102920b9402e8d7b0ed1063e00180a9028e0d7c5d0414784be0012054c03102e202a40c68203028e02b40e48148828f0014054818d00620a9c09340a980062014054835f116902a6002803107ce3574054812f05ee039c1bc822481531c440024031800a3f8401840578ffe5012018c003000a02a402b851b00621ce43ce82191af230943418a21028e11a443d8df511f222ea0a3c6b3032e080c1da82e281530014001803111521ce46bb805080af06d400240518406012a018c555000b00bc002824f0062014402b8f7f0005015e0188057005e00143938a17031e086c127802a80af00c40178005000609f47178003100a001401787270062141c0b8827d049e0d341be80a908020f942e48302806300bc0028727049e000c259851b006214e40a3880900ae08244c387930f1e07c40fb887b02ba24ac37286f311e62e0c14d82a9048a08e46d7849483ef00bc0028727049e015c10489871cb5051e01885390006146c01780050e4e093c1088057130e403477e84cd10f61d040ae8df507ea44f40a38b8280af000ca4d803080a700bc66b8a7723622652018c02f000a1c9c127803100a608244c3818d0f261b9414d829280a7000c029803110120a52029c02f000a2512018c0050006004c0c688050a0e0014009818d049e02640ba8003100a0f0c00284b3115a216c42e886307ca01b41818a7b095a17c405c91df0f3628444f787a501590016017803100a6000c0028809006212cc017805703ee041c10e823704e20a1443d874104850a164c38719057909c60018809020e08dc259821d126a00bc04686d31ff6501449641f7805e00c44c382090849015e0018005101200bc0188987041212cc0c68057020e07dc3a0821d046e090c42d8b488487041c28d9004846f0f8c17f8b3f0ca508763638493263624b20fbc18d130e39a202bc031031a146c0018005101200bc4c382090966034c734808d0da61d0468e9037046233945ba4005805e00c4029802f006208244c3804b0006146c2128107000a21ec3a0815d19e615e44cc83f31d2220844a983e3180900160188209005e261c0018425020e012c259800504c6015c0fb8f1921b22954249868314ee303c10e879507c634e210ecad7236a146c001802f0f422c1417e92da83ef000c02b81070a361fcc3ff9103266634e452a83d309262d2a02bc1f7050d012e0c68bce806300c402b81190095015ea0080308097012c00188050a0e006e112817104a2285c10d801b0516015c1aa404b8062000c402940111664eb443483c30436089406986d3009500c60018805005e00c410e85070dcd03661e780d8843b00c41318003100a12cc01781610132041c1e18dad1c320f2c45691df10ba218c55c81db09262c5c8a341db820e4a4c50d93cc82c3526c00140318422000c402802f006209440ed8107078636b470c8507115a477c50b885d15721c643c586b3164e2c5c0b041db842200c41288003100a4dbc04c41618006201425981db1255028e0e788e28063000c40284b31e32141c01881070786386445691df23e2000c40283c3115a041c70c91df157236b42598f19005e3acc5938b1714a900c60018805096600c442d886b044a0374036830301460db41d38940824310f44a940dd82ea0cbc96e83548097000c40284b3125600c44c88b270a3600bc33d866d140e477c55c806300ea012c0b084931635018e6b08ffd11c5012e0368075065e0584073821d052100c669a8002800b08446014003805e018c00281af17be000c4e480310326251402581c1098a439c5c08389070e079c7038345064a24fc24494d8809700bc03180050006272406e904f001d00c601780050006272406e80630dc6003e104804a8007000c0178005035e018c28c800f046e25140e3887b0e6a413c0e08127024211a48258d0f0c720ddc47c8a3d15ae090c4a987970bb600c4802424390f609c20b5c193035e0c6c0a4816b0441049e0c98203024d071e0c981c6846f)) (q (ReplayFast.packedGroup 6 0x19e108829d018e0d5408f8066806319140a08263042200c4459414184221914075412b80021d4c12882111725045e36983931ac2021408180f11a05037e2f1816481b325ec4bc88cf25a9031600088470726041c72982911076397c2ea9131177200841868955159628ba042c4b50da64a4c05380851255010600080408163048c12781c1066a044c1d7816d271102162c388fb077101ae00080d912a9014e0008517029618041c981070baa44c4729883b1b7e25540ab89e2809306640fe4041820e069a018c0af0c8e02c2017c001015e08440f781790385009e0008b5a803f24cc29040058962041c001805d011a06ac098806b2275000e0e68026800300bc000801f00621cd4001887b03c2045c0c7400380820004001802f022e13ec06f91e70006001400080310e6a01040178053022e078427d80df010a02dc64c80c50156126425280490fae1e02024c003000a00040188735008200bc029811709f6037c04280c501560124020800100621cd4001800503c202dc042899919321264252890b157e2b1c526866512a229cc090c3e31cc9031624c84a503c2031405b40cb871a0e441c78e9507c6172a064c3e30cca2d1a062c8010fea0d6c7c883ee810b045c0178005000600c400087350082078427d80df00a602dc64c899923ce021406480cb02421f5c1f783f506d20e3406291348243242c55f8ac70cca017411b8a728197157435a861d0b1614343b040c990021fd40658761089e3d4c2ae861d019210e43004085800201040018117005e0014018873503c213ec06f91e71932014c05b8f9908f624040aa83ef072202148508368810b20040428b4722660d9a08bc0310dc6000206fc03100021cd40f0802f003e439c67c814681971b040a040858fea200403c80850b060326312861d02aa100c4f5406b90021fd44f540538062000439a804103c200143b48767089e29f434f8c988093157435a8592808300040188735008217a400f81c905b614240178184808300048278031803e00040028003005e003c12888691df630bc108401f80020014001802f0a361d0400f8031016e0c8c020887b10de21d41ff8f3b1af207ac3608a7715ae2aec5638b4707c60dcc46f843b00d50106024801f00021d0428d80c900a601044cc8d790d821a0c5168bcb0192000400f80531af21b043418a210a3632640188741044e0afc0ac943280a700c400f8001000a0c8c3a0802f00a50326018801f000200141918741005e3cec029c3ff0406057495282ee809306d400f40318432007e002802f0062098c00f8719072900c60178005139600043a0851b0006007c104804b02ba491c43d8df507e60fd44cd899909ba07e4410942f12a62a4c55f401f800600bc00289cb00021d0428d88691166201c3f787fb03221b64108899b133222c447983cf2282292c2cb8ad30ab6187421c84192526517a000c049000a00c405b8001003e00bc0298173039201fc3b3876b0e5a1cc435986c1149e270c5138a0b0186439c8388f5115ca0904a3440c3820e0a441478d6d078a0e341c7826880ff05cc1f3823e80a7012428c8005006202dc000801f000600bc39c805310e221dc6bc86b50d82303c52789c313be07ac4f48ad315662afc1f1880105fe0dcca1588df00d704845db405380021ce402485190006001401880b7003e00bc62b844f133626646bc86b514ee2b5c563942f07de0e347e040498006001401880b7003e00bc03d807e8063000400f8005000600bc258808d007600c428c821923f21da4029873104620eac3b5844f07ce45e4603836f0fea4e840244031800a00bc018806b00ff07cc0c688911b7900c6017803080a7272408b401f800a00bc065801f0dbe02b4095401f80a6030c0c980cb000a00b415a802f1392082c064872d15ce09bc390801f0dea490a024c03b09620124194832b06ba0d5c254823119ce07548aa81d704ea03cc1e2404987de0fd41c78049077e0d9c040807500fd03260f080008187086400040538006014c00080c90a3200ec002802f019627241f38107051e1d945ec8c1f00ba1cc48bc8683181e28b460d83e322062d1c582832d01861bfc1f740cb8192080402940c98006014c1058001000a00bc1ff8175078601ac0db80ad019616cc1f3828f1c320f2c9059489019213649e6406b80020f0c001803b0e524eba029c005005e02dc018c945054e00060028003005e058c018800100ae12c4046807b0366014c57d8107141a01740358a770b8501ae083805d000620043fa8b4a80bb0e441e983ca80af086c4e5826324a1014e0c68fde800300c4017800502c6272c0018117016e201c258808d11664dbc42d885d10c605d4094822506de0db433683270f36106c20b8a3709d214dc23791a7000207d4993830e806300bc00286d913961d2482e4005800612cc002805d0a32014c39a887b00621b34404892b11f223d447b806b125a479c31c8057181e12b446a80850a8602a60aa8bc880d7058406f403182c200bc0188003000a014c82790e7032602a40938203015a01ac35982dd04a609340d6845f09920a5c2408d3280d700c40548161032608f402e805310f6001439a8519000612cc017806b02ce07c4496892b23ce343c31c837715ae015c671843d28be18720f8c16700ba014c43d80050e6a146400187f30ffe) (ReplayFast.packedGroup 6 0x36fc695815701fa2cf42e58b47120a11fa014c001138a00a2001c0010062019c10489c50006098c36e92408007000401880670412031c06d8107003e271425880ff048e012c046815d00060174043851d100212aa06dc00101b503fe0638393020e32c407a851702ba03fc14791e71f3234b207ac001031a377a063c0010306377a033c03100ce092204ec001043627141278e5c80cf00040338031138a178c04e871903390276000893880cf191403340878a2e49ca033c0c70c8a00043a5800101ea007c2f18031138a04540338b9b0902021c26389ab0139019e0008066822b000400f80310db2178c4ac871901ea14244e2898509f2232c5bb895f02ba0f741e783f5065a051a07ac5e30062014a033c4f31549014e00089c50e96256408a401f80620d8c01882490002014c1288031138a007c730831d1f16019a00fc06700a600c47c580f500021d4c1288b2b12b614a400f921681eb0004018805300ce3e2c1288efb138a03d486788e7128e24fc3bb8d3081eb0004018805304a2019c7c58efb01ea06f40bd875302c60b5c16a8c4500ca06141c240f5800200c402980671f1605844e280f5219e239c49f890f08c632aa07ac0010062014c0338f8b02c2094477d875302c6243c07a8cab030b118c13d84fe82c700044e2876d177d0586000875304a214c40b881bb170e0b5c16a889509de104c625833f042d019e02980310bc6019a0a2c1bf035234da077c52f042d019e93f8001028a03bc033823504a20a0c4e2838907020254248893f177e239c867876c828b00043a989c512ae13e486781159bfa2f0a077c0010ea6271418a83110f46433c0ee4067800208d43a982510a6205c416a806704f206fa029c0010062014c10481af1bbd036e12794aa80a7000401889c500a6093c07280db04363972072c001049e27147ab40db8002014c0a2851701b63e2c3938031138a093c0b280ef02ba0f0c0a59493115e30b43f687f901ca01dc0e9879a81df0004029824f006227147ab800101b6014c1278145006227147c5816502ba14741e18517094e126c0ae8a5129263d0c65940db80a6031e2f189448143000410886d9138a1d2c11140538c8a00040a28031138a08d42f180530db2084420f80af01b61022029c031028a178c05380530141029e00080ee814302dc0ae80a107ba0f3c053843d02c1029e05080b702ba145c1f983f51426029c2af83370c4210e420c907c814f0f3c1ee8669022a29cc53b843b14721b2405383388143057405b8517018e10fc21e825b05760fcc50988af03ea02843f6901b0425031e65980b70a2e1fe40ae83f314260284053901b02c64ce406384930bc9058e0ae81890736160c75b40538002178c018805301df24e42084053806202dc24d84a7028a178c02983dd079e058c5288f4301dd058e0ae84a702c305842af862108721064949416182ba27a455c88dd028f2d1c50985ed03d61b24249928681df02dc2538517073e2af43cd88dd0abe03bc249814681df129c24d8a5302ba284c3108a77086e1b249434053828a32cc0a2815d006202dc28b805304b603bc144828d020603c4249933081df096c0ae821f0575014e3fc87ed01de124c02940ef8ff21fb41cf879b08060eec2328052817703bc0008b830a5a02ea0a6c5eb0199051e24d84a7073e294c341873d110240dc03b40538936129c1cf80530d05051601885e30c8a050693f8089819606ec04481bf071104d614682af0451037e39e8144803f000400f40cb80020c4c18a8311033e2d74558406f80022ddc18881bb06fe0cfc20681b080a71cf40a64049800206ec4e286d9083e02bc024806f16ed0126000802f0e960004057821103761e24375811b19420e0c44a8e2280630004024803104a21d4c0d981848063000406581a7101212cc02489c1006206cc1048183031a05643698163011a145c0b040498002014c0c78049138e082473040538002032c018805301be12cc0248183031a211c28b86370c02052c6df815d026a1b4c04692e313b5012602480de80a7014c0dd80c50469032e00081471382059412880010062051c4e08165049e050425a81a7036601440c18517036a05748f38f990a3a0fcc1fa838f019644d422581cf01fe116437e88cb1f9106d600092f0836734d40d3c031035e191411a41919d6e005c59e830d03ea5112029c049030606344238052828f000406f8211031e051c7308049138d051e000818f049e037c0188049138e060c0c68efd028e211c300851702ba1bf4a21418f81be00c40248505030505b600086db049e08443a58dc6804306640a584b501ce088402e8e5f007e2c8416c86b3167a005c010823081bf00c42f181ae8063000401889c70bc62702018c00101be00c4128875302da06161048a3e82db037c018825127ee05920b3c4f9219d059638c8146800f00040b88531037e001c1108123067e41dc2098895076d058e127872716d905860838005000608dc11782b91b7d0566000871905d900c60188164828f00041088b6c806334d401841418e320baa08fc3c3115900c600080df006208240c04031a7ee00c2063ca131a2217bc310406787ae053a018c645000200c428b80670e9602bc10880df018e043409e83f5064e000413180af12b200041c3845d173a132a063c0af06aa45441ef83430705))) (q (q (ReplayFast.packedGroup 6 0x2341d583f080430074002800f0252046400081ef02ea086c3a7824f0006216c1f285a11b8d0076000800310ca21b40088005100a12d4007824f0cda0a5404b8099158a1b4c046849f05010046007824f00060074436821b004a0f0c45a800100060074436800f049e001410d80250786484c77e89c1015e145c0a58861096a216c3fb82d900420fe454780ed035a0044359813d167a010c0fa8743021208b2012c12300d1007600781bb0026001408c8005001e06ec00980e30006219400e8669242500760078123000a06ec00986d31006038c001886510be12d41278619037224ac59e81530816009400e8257017a471c4a282a90b9e2d640e58b1b0459009600080130006216c2848b8716b21134096401d85760b040fc861503d6162a007c001001e001440284b70052436400180250e9e00c428b88670e5629945478567003a020459e805502a21d0a00ec4b7003900a60018005001e009401480010e9e086c001885b02ea192c0f7804100f6270434540298002086c001885b02ea07bc2ad84b7100a0894024836d064e105c1d3802906060372024c06d011a0122012c86510be21b425b88050cda1c2445a8097004a4d540e7804f042a0a2424982af14ee1afc116404f89d600bc03a8134804b12dc012802f009e2cf412c90370bbe42aa027c081039a0db423991a6805f040c0394025896e01d400ecd61262d003e000800f04361d3c0028003096a00bc4308517006200741e1810702960f2c1e683e9004a013c59f8305060e24b46a786bf0d96382a027c005005e00741e18107079a394c0a584b500060fac7b38a37024a0642012c85b0fee0b640218011004a0ad408783ac803b0004007874f005e00c4002804f0002256400e404f8002003c3a7802f00620014059894900390126000821b0006216c0d08e7e803b000411a839d015e086c3a7800310b6007402487851642013c2d6404980022ccc4d887e5123100c600080050a2e000c4308867096a216c40186d30e560d1c45a8b29125627041ee88f314e629c44dc8b33157e2acc4ad80630a6601dc23781ab0d4e2432017c001000a003c10d874f0006216c0ba81ef0c9600bc1e192130ada01044e09306805f000400181ef0ab600bc014c0010da6200c25a858b1256101c3e78aab079e484a007c0050006003c08383c310ca217c43684b524260f341e593dd0e121c4c0ed8a5d1492124c53b81f90e7a34740a180170c26175a007c00310da003c01480af019616e41904029800a1b4c401800f096a000c432802907ba19a404b8ab9203618645948b3d01e2096410e80a3051100a69098004801f00140018393001e084429f800f015e0e4c0cc886d0376537404b8a5d15aa00a49aa901712f200c4949806a8063039c081810d0a9204f41dd860f1a9d00a61c988d112f5003e1c98199096a200c4bd88cd29ba045c04280f100ed001600280db0422003c03d800f000a036c10882731289003e00089c5000a000c04e886d01b60844432885f049e216c00780290e4e02ea014c029090a0a5400083c30ff23d0c6888ad515722b1460786bd03f21cf43588907087e03e467a4029852a0f0c4bc87f9185a292c538879b148628bc01484e500620f2c26d8100806303cc332807720b100a6253839f09b6023a007c0010376020c0df81a909ee0c62002c005014e0014050800f0006219404684b1141a2bec5d08a770cd1003e00280a7000a000c436885f10ca050400780290002000c43681bb10b61b6420f93730236149c271841480530f0c45a8001020e0f0c1e584930ff23d0c3cd8d11158a303c52486bd03f21cf43588143120e054c21f93cc801f0014001886d0282041c1e1886510be003c36c8211003f04cc204400f820e0f0c94985f90199001600089c50006216c0cc8393000a1d3c0078ba10db225ec4bc88cb129232844d8801f0a662e6c678401f8002000c42d874f03322e8410d817503de0104030856f044a0cbc37883a70605003e00089c50006216c002874f07260664007886710c202cc4a48851136225ec29984d1003e01640838b3f1a31007e00088b51e862b544aa400f808200043a7821b0006216c0ba864b00e20cbc2e481be800b000c002800110be0e4c0cc897b12f219b404b8ad51572391c1f64005800621b402080010e960004002800310da271442d8001072606644bd8979119625246788ca10a4e2caa002c001000621b406580490376219442f83930332271442d86b3001e03ac00f838900da06a455884670009007e0008b2b1266149c4b289b2801f00043a586b3000621b402481bb10ca217c1c98199138a216c3c1800f00da06fc0d28ab11c4a119c5d98005889624fc47980df09fa00140ef8afa801f000406581bb001e25946e7400f80023284599893300dd001644080a480070004018801f000609440028209001e0ab476b80c7108e0e4c35986dd0db23b6c07a8107196202347fd828f2032394c1178afb174e07fc0fd8682800b000400f800304a200c44e285e302ca201c08f85e3000200c4001816700a5000e0008031138a019c10480030e9e001413192ba800b00040188067000600a428b874f0412031c06d801f138a12c404380bf011a001457d822300021acc11781f91c15021e08384b10a2e017442383931cbe166c729860120320a4417f8d5b03a2) (ReplayFast.packedGroup 6 0x1c8c33c876b0f3a2aec5638683144228545c1846f23a64cf422b8b17167e04140f24043800608cc020c00301a2007201fc6250bb64bda015c0030e461caa00ec01d005e00ac1e1801302e6003c0c9803f015e082c0d682210ade331c65d403f80020074009875b005600bc00282ab001e0a5400089bd09ea43a462d403187b6000a017c001035e03da015c01d001e000411a801302e61d6c0c98123008e053c04a81bf028a03bc7a8401d805e1cb400e801b005a003c0028001035e004c09389cf17be43a4867802b1786256c595402d878631d200ec003007600b42da801c805b004c00780030326048c1418569015e2ea4207401d8002273c11a8bcf0406454425d89110055006e0018013005e1cb41538007800206ec0b8853103260b54135826d000d005e3b480028027000c00b801b1152004c00e40298006211c05a8601029627ba00ec0010039006e0008003002e06bc00981f3172e006c057802d056a052408692dd05e2088200dc0010006005c00981f303020fdc64a8001002e273c00d801d83e6472a00dc0030002005c00d89cf0e6e05740148203006200fc00e8439111a318a01fc0030036145c0ae8ecc803b000c018844f0e6e0074008801b0a2e303c0988035829618045e440298006006c0ae8737003a12c4008808d0062113c014803f14ee00d402e85c2806b20043fa8034807f000c00d85171d9900d6001844f14ee176c5a3403180061cdc02f401d803a000400b81af139e066a00ec0010006005c0d78375003a0fdc1f390e906d600ae0018001139e1b82014c003089e004407981051a5637d200ec05f0005006e0008017139e000400b888f031a230200bc003003a005c4028803002216442a987790e56000410580af02ea227c0b781c2802f000c00d801d0ff600ec3b5844f030e000c000802f0e5a004c00880050b22005a00dc001000600bc399801d00220f0c01d801b0052164401582070ca21eb445885170ed6113c008814b079a0f1c08283e9189a4cc2017c1e1000500ae6628002805316d4001401d852a004200dc0030fda1fe400980050022164401d876b0ed2113c3968733181e27a42f98001002f227c60b40138aa6000a008c005128a003e1538002800b19e4001c001000a082400189c722ad00160018005001e004c436821b02e6006c0088017086a0a941724017800200440078003002621b40b9821b0ea6001413181c103d2083417c40118036000c007801310da086c00280170022065400e843505ed007600080050026003c001886d0022086c00b885b0562006c0ca81c104ee035c09c803511d5006e00080050006004c436821b10b6003c0b98e7f003605e4097401b801e000c009886d000a086c131828304e6005a009c01300360074012c3c32759008629881712655007600d8013001e04640af401b8002003c3a98531000a098c0b882d50dda3ba2009c001001e1d4c00282630a6205c416b82d50006006c1128e2504820b9a007c00504c6000c007886d10c2086c00b81990026007401284350c02052c03d8309020e008470c906a804b0014001800f10da007410d8017002603140b680050006003c436801d0436005c08c8012803b000410d874f04c6271495d4017800227040ac40138006003c436800502ee08d405b80131be206640028003001e21b40bb8ba10469004e0cc8805096621841c9897b0a7e23441f58f67146e004c1958e95005e4a4a009c36d06d2005c187400f804a003c1e193ad001e009400e81bb0232004a012c00501ca0076002800f04c600740208024803b007408c800e803b000400e80050dba271400781070786098c001885b0082056402b885f0052130c57284bd16ee256c4d9890f09c62b0c0bd81bd083a0d3c01f8065049a18041e581cb01f60a22014c001000a013200ec001000a003c26280410099003e0078945000a089400780b104c609cc04c400f80060014112817710ca217c05b82630132200c00784b304e62e841ee8669269629c45598ce5125a00bc00e88e3162e11942c5860d0765007621d8455234e0da2007c001000a000c11280b701a6216c00784b915d212fc29383a50c5e0d0427392210ee63e0a007c1c101964fc2002c001000a0944001885b001e21b410d81731cfe004400e802902320c242b78435044202bc0d6402980020074001885b000a003c4368173043639fc3a98251024606b40d18003000a003c436821b04a200740158010803b00040028003001e21b4008885b04360ac42d881731cfe1d4c128801d0786484c012839319620082012c00113820592010c10707860e4c80b83c12262152452e8f66803b156c0b98283003a15bc1aa81ad06060384851401d900a1b4c046859280230004001885b04360ac412886e91df1003e00080050ea60944298817105aa09bc0008005001e1d4c0b882510a620b5412b80110786041c909812b13820e4c1474011800200143a982510a6205c416b800310b6089420d848f00ca085a007c0010ea60944298817105aa000c42d89c50df232e2002c00f049e004400e8021000a10d403d8308800b000400880050042000c430801d043612d4007824f004a3bf44e080290d6621f2014c00110c2219c40284b51ce2424c496892b07d629cc4678a37142a2afc1f8808103ca0c3c116942b03f22432012c8050da6)) (q (ReplayFast.packedGroup 6 0x1b340038761000600140008013111e06bc00480430dfa0fdc4df8bdf16ee2e0c27a8c4b17aa0adc768882d062e1bcc4d84007800600243968737000d002e00d8009001a00dc00c80230016000400180050012004c4e7800d004600940cb80ad0dbe080c126825505de168c10684c315ca1cb41108577219e09b41798887207a0c5a011c00500023c12005c0030086211c005872f0296008c0ad8611058a0eea011c0030086002c397884712f600cc4bc80230a160e344a783f310f2183c0f583ba80670004423942311b636c2011c0030002010c423897921722b5c52989030a223b5200cc001000a0024012822b0036004c4e78197038213140d78b81070e1d641068351126208841668420801b000c00080050e6e006c00989cf0012065c00590e9001a02b436f820322820b841f0824a801b000c00d80430e6e002c006815d0032113c6fa92470046157450982050c3e21e421c84d71a71008e001851702ba1cdc0218009181e313401f8c4707c600d200cc003000a006c02187370016003428b815d001246fc3b186c11bea491c2ed80190b3210fc21e8ed28033010c30f857b0ac2157c1d980c90775003600080050026002487489cf098a06bc5be8e148017168c00140098006001402183e70012003400585d30f3a1dac35b8683142a28b4061400b8002010c00680130016080c00480c503010036000800b0086004c30289bf00a1002e001825f001300140008013139e01240e4800b0072000c0028043020e0f9c148828f001200f40098049001600340268019087e10f4285838d04ba2cec6ad8f77237e3bc41d9401980060134021810707ce0a44004803d00260124005800d0066006417d81d9078a0e3c6ad836906ce1fd403c89ea8033000c0028043020e0f9c148800900920064288804514a500660018009007a013400c89e910f2004c024800b001a1fd474a803300860f9c8df804f06d23e648f382fd0151006600180050086041c1f3829100922844514801908ca008c0f14039815a1b7c10180390182318a027c00114a2293474a89e9157e1fd443c855f12121f6a026c01300920024005800d0086041c090403d8006010c08383e70bd5003600284c5001900ce00280030016010c00480490392041c1f38013092e003424c84a5006600e4055828f0522072c12a86b31676364c32a83c504ba0d8464b4039800200144e786df04064bfc12a80390b5d00ce002800300260124004800b092e00342528043020e0f9c03680ad048202e4019838d05220f1417e8361007a46fc94a403d800600143608c968067000c00280ad00260124004800b092e003425284990086041c1f38a5318ce006401e8290801b000400281c9139e07040d78bdf070e0d2486787591262083410783508017001402180090092002a004c001000a012400989cf00860634447853102e2106c019804d013624444879167069e05fc004800d027100ce00284c5006501360008605008500ce00080050a62223c0c68171136a07040e29077071200cc6d240498006001402180130092006c0ae85170ba6070426281af070e0c9c0b483f480370004009801a8093161400140438006010c0028003002a004c0e4823d192a02da01fc5db222a00fa023c0050002223c0c180cb01122ba425f8527074a4d7c8ae835480870f9c048401380061c94009403b800a00940be8241032e439c7148b80805b000479a40138006004c016804307ee001400086df0075010e0028013016e0f0c00a8c75008300140008020807713d463b402d800a00b403d80b6806f000c000800507ee3c1200ad2990005003e0018ce50ec21cbc00a800f077100b60028013032e02dc1e181c1098a00b436f825518ea00c600281970376044c7518220805b00140018013032e02dc1e1856918ea0442012c0050002079c3ac8261282100562c5860b0775004e00280b7052a00140008003016e041c009807b0c8a21b443286df07ce0f0c3fd801518ee13440a6401580021812009c003000a02dc2c881c90382131400a81bb002615a436f8255006e04ea00ac005005a02da009c005038207240b881bb029100460008958801f03cc162400580020104002801325e200540088025001d004e0018001001e004c02081730eb6005401d808d101200c40f98cdf1ba900c60238010801f010c00a80110082004c00781930062012421a804706110126001800107ee26f40098041001e2e5c074404780f60052021c001001e004c02081730eb6064c29890bc8083000c0078015096200ec0218d3b07b60014397844f0d062854020843b0d1e11f47d584a88083000400180150022010c0028041137e34ec39783db089e011c0288683145a285451084b1181e003c009803b267a0124040807503ca17bc5e4843d071e05540798265019d0126001800f0076004c00a84b10d06288499e8c07045e0d9c1958ce6808f0054007808d10121df4676404380060004020800f0026273c01883f721d21d6402190cf11ce08ec03e893c808700044e78b7a8083000c00a803b24f619b438f866929bd00ae00089bf03150076000801b831a441200ac0010006006c00e84b5002600ec0158041038e34ec395879d02162a3c3a386a90d4e12a41168929002a1d72015c0030002006c00e84b5002600ec0158043035e34ec397800f024e) (q (ReplayFast.packedGroup 6 0x331c00e8001003201e403a80070006002c03d8014800b0004035800f000a01e400e800116fa002400e8010801f007400c80010141003600583c3000d002e00c8079003a000400280710142004402a40058002007403b4003800a00740014007814a0006007801d00320004030800700ce09ac045400780320004025800706be4eb2003c0050002012c02c8809007e0094043806d002e12bc2ca4001803a00640118001001a00640008007052a046400f40078032009c091809c8003003c00c801d00e2004c005805f0a2e0004043809701261cb437c80531705000600e8007009e0254000801780320074010800b002612cc027800700e200fc404809b002e24b4495872d0146006c2d885dc804f006402440218072001200ec031000900660168004801f1bf40024009810a0152002c00f000a002400e80b3007a0262007c005001e0104037801900fa007402880590e5a015c039808f013e02e200fc05100b2012440280a68033003c002801900fa013c020818d00b20434005806f003d002e0c6804f008201240a4800b0105007e05780270272035c06a801b009a26d200cc00f0112001c024804701220112009c04f0085003e002807d001e00340c180b70122066a007c00500fa0144006800f002603140214013801e041c02e8005001a01f4000810725260014423853f202e166c30083cb006a00cc02d400f800a0034038807d0a2e004c0d78091001e211c4bc897b1292233c00c86b3004201e40198065149e00a4029853315a6055c26880ab188d0066002807d0092016402880a90b59003e002807d00010036058872a8017018c1104005801a002c052802b000a003c00c83c3020e0144034801e8057019c052802b00a201a404680b5086a01c405680d7010100ae004803b006e026400e4007800e00aa002c007005d000e0018005000e01fa05cc00701b902de0028007026d016e002800700b50006000800725e102d60028007025d02ce3ce800281631de400140af800e07b2056c007000a1ae2055c001120502a600280070769029e0038364814b001405b40a38002415a050c00121d1027e2c88002813b001c199409b984a000a04cc007000245aa04bcee50005025600285b28127001418b40919152000a047c00505f10236002800705ed022e00282e88113001400382ca810f001c15a4085800e00047aa4083800a0a4a040c0071c6d01f664a800280f30004003875480ef00044de40758002305a039c0070add01c60038001172d01be0008007113d01ae00284c480d3001436f406780021d62032cbdb0005018e002809280c30014120405f800226fa02cc0050159015e003864c80ab00045994053800226c2028c0070415013e00381f2809b00044d3404b800a0702024c005032d011600080070315010e00081808083001c0ba403f8d9a000a01ec6b7000500ee36080028073113c00140378d6a000a019c733000500c61fb8002805b0f9c0014025800a027a010c761000500763b380028037001c325401980060004003800d0012022c3b3400f800a000400384c5038205cc3ad81c90456009409f8b812656083416490cf0552118c3748385000a001c0e0835128161f9c327400d800a001c00080b700160034007831f002b000c21a85910027001400381970611003e00280070002002c05b800d00f607cc169400d8006001c00280090d6602dc0e0802f0b2217cc14a8767032e1ccc006820b04cd003600186c119a5002e0038001000a02dc0ba800b039214c43ad82d504ae0104083828e801700040018007000a0024359889f02ea02dc3b3872d0016007403d85910416065c1da864c8017001c0018005016e0704262802f0b22065c018825480131dac00140078002000c00280130012002c0038203001a0fdc22789bf0302003c025873702ba145c3b486b71bea491c6268fbe801b005400c86b3001900660028013000e080c056800902d60094005819704aa2ff422d84c8801b0014001800b002a003c0098007040602b4004816b024e06340cb80430ec21cbc006850b071a108c014861b188d00360028043001e211c0098009000e049c0c68203015a05ac005800d0a2200d4014839102b6311a006c043001e211c006400f800200140048f04801b00cc0054007801a000c007844f0016001c40480430d9a0f4c1f1850f1a22162a006c003001e113c006800b000e202425980430d9a18040a58ce512562f24607855d11f623f42c584af1a71003e001800100321cbc006800b000e202425980430d9a006c00783d307c624ac496905708ca162c2af86150c2e3e64016400f8006002c00388090d9a003c021401b8006002c003880900861b34423800e801b000400280090042000c7e6800a800f000c00586cd198a001400384d115d2004c0d781c10012065c0128b81041e34fc22440078006002c3668009000e1bf41fb8cc50075001e0008003000e00dc0218013035e002c004801b108e377473b800c8037000c8df801a806f00040028013035e07040048197027a05742108025044204741068d471702433c574826d0679006e0018001000a004c0d78009032e006439b801b17be439c86791128037001c005801b006b000406c401b8086002c4398391003600ce6a4897a803714441f9401980063e5c005400d8e4200ea003c0030016) (ReplayFast.packedGroup 0 0x5800d000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700597 : (runProg 6 (evenMask 217) (s700597,get4 s700597 0) p700597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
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
  intro h16 h24 h32 h40 h64 h94 h109 h116 h118 h160
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u130 := (R Z3330 u207 207)
  have u131 := (R Z3340 u205 205)
  have u133 := (R Z3361 u205 205)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s700597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z529,Z3380,Z529,Z529⟩,Z1183,(R Z1973 u118 118)⟩,⟨⟨Z155,Z2815,Z155,Z155⟩,⟨Z676,Z3730,Z676,Z676⟩,(R u89 Z1368 89),(R u41 Z2085 41)⟩,⟨⟨Z264,Z3017,Z264,Z264⟩,Z897,(R (R u94 Z1548 94) u96 96),Z2341⟩,⟨⟨Z345,(R u94 Z3200 94),Z345,Z345⟩,(R Z1037 u116 116),Z1827,Z2478⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2699 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z569,Z3430,Z569,Z569⟩,Z1230,(R (R Z2000 u40 40) u167 167)⟩,⟨⟨Z179,Z2834,Z179,Z179⟩,⟨(R u94 Z711 94),Z3794,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1403,(R u41 Z2174 41)⟩,⟨⟨Z286,Z3060,Z286,Z286⟩,(R Z930 u81 81),Z1571,(R u109 Z2365 109)⟩,⟨⟨Z381,Z3244,Z381,Z381⟩,(R Z1067 u17 17),Z1853,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z603,Z3519,Z603,Z603⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2021⟩,⟨⟨(R u1 Z201 1),(R (R Z2888 u116 116) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z748 u16 16) u143 143),Z3853,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1435,Z2234⟩,⟨⟨Z303,Z3101,Z303,Z303⟩,Z969,Z1724,Z2402⟩,⟨⟨Z401,Z3293,Z401,Z401⟩,Z1105,Z1901,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2791,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z639 u9 9),Z3644,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1318 89),Z2065⟩,⟨⟨(R u65 Z238 65),(R Z2970 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z808,Z3898,Z808,Z808⟩,(R u94 (R u89 Z1474 89) 94),(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z323,(R u109 Z3145 109),Z323,Z323⟩,Z1004,Z1772,(R (R (R Z2456 u40 40) u64 64) u176 176)⟩,⟨⟨(R Z481 u9 9),Z3320,(R Z481 u9 9),(R Z481 u9 9)⟩,(R Z1144 u118 118),Z1944,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2648,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z536 u9 9),Z3390,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1187,Z1977⟩,⟨⟨Z159,Z2819,Z159,Z159⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z3749,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,(R u89 Z1378 89),(R u41 Z2120 41)⟩,⟨⟨Z268,(R Z3022 u57 57),Z268,Z268⟩,Z903,Z1553,Z2345⟩,⟨⟨Z349,Z3222,Z349,Z349⟩,(R Z1041 u116 116),Z1838,Z2482⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2719 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z586 u16 16) u140 140),Z3446,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,Z1237,Z2004⟩,⟨⟨Z183,Z2840,Z183,Z183⟩,⟨Z719,Z3816,Z719,Z719⟩,(R u32 Z1407 32),(R u41 Z2183 41)⟩,⟨⟨Z290,(R (R Z3075 u64 64) u188 188),Z290,Z290⟩,Z941,Z1595,Z2375⟩,⟨⟨Z386,Z3248,Z386,Z386⟩,Z1072,(R Z1867 u116 116),(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z610,Z3525,Z610,Z610⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2026⟩,⟨⟨(R u1 Z211 1),(R (R Z2892 u116 116) u118 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z762,Z3857,Z762,Z762⟩,(R Z1442 u96 96),Z2238⟩,⟨⟨Z307,Z3105,Z307,Z307⟩,Z981,(R Z1736 u33 33),(R u109 Z2410 109)⟩,⟨⟨Z405,Z3301,Z405,Z405⟩,(R (R Z1118 u24 24) u150 150),(R u109 Z1912 109),(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z644 u9 9) u45 45),Z3665,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u89 Z1322 89),Z2069⟩,⟨⟨Z249,Z2987,Z249,Z249⟩,⟨Z816,Z3907,Z816,Z816⟩,(R u89 Z1484 89),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z330,Z3158,Z330,Z330⟩,(R (R Z1011 u24 24) u148 148),(R Z1789 u33 33),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z497,Z3324,Z497,Z497⟩,Z1164,(R (R Z1948 u40 40) u166 166),(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2682 49),Z35,Z35⟩,⟨Z546,Z3417,Z546,Z546⟩,Z1193,Z1992⟩,⟨⟨Z165,Z2823,Z165,Z165⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z3756,(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,(R u89 Z1382 89),(R u41 Z2124 41)⟩,⟨⟨Z275,Z3032,Z275,Z275⟩,Z920,(R u32 Z1558 32),Z2349⟩,⟨⟨Z353,Z3228,Z353,Z353⟩,Z1046,(R Z1842 u164 164),Z2486⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2731 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z591 u16 16) u140 140),Z3491,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,Z1246,Z2010⟩,⟨⟨Z187,(R (R (R (R Z2864 u24 24) u40 40) u64 64) u184 184),Z187,Z187⟩,⟨Z737,Z3824,Z737,Z737⟩,(R u32 Z1411 32),(R Z2195 u171 171)⟩,⟨⟨Z294,Z3082,Z294,Z294⟩,Z946,Z1599,Z2388⟩,⟨⟨Z391,Z3258,Z391,Z391⟩,Z1082,Z1871,(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2754,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z615,Z3559,Z615,Z615⟩,(R u25 Z1292 25),Z2057⟩,⟨⟨(R u65 Z221 65),Z2959,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z772,Z3868,Z772,Z772⟩,Z1447,Z2242⟩,⟨⟨Z314,Z3120,Z314,Z314⟩,(R Z988 u81 81),Z1754,Z2417⟩,⟨⟨Z472,(R Z3312 u96 96),Z472,Z472⟩,(R u94 Z1123 94),Z1929,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z147,Z2802,Z147,Z147⟩,⟨Z652,Z3699,Z652,Z652⟩,(R u25 Z1342 25),Z2073⟩,⟨⟨Z256,(R (R Z2997 u106 106) u121 121),Z256,Z256⟩,⟨(R Z826 u96 96),Z3911,(R Z826 u96 96),(R Z826 u96 96)⟩,(R u94 Z1534 94),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z334,Z3175,Z334,Z334⟩,Z1016,Z1801,Z2468⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3328,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,(R (R Z1171 u24 24) u151 151),Z1952,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2692 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z564 u73 73) u107 107),Z3424,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1198,Z1996⟩,⟨⟨Z175,Z2830,Z175,Z175⟩,⟨(R u94 Z703 94),Z3771,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u32 Z1399 32),(R Z2143 u170 170)⟩,⟨⟨Z282,(R (R Z3049 u107 107) u121 121),Z282,Z282⟩,Z924,(R u32 Z1562 32),(R u109 Z2358 109)⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),(R (R Z3235 u64 64) u191 191),(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,Z1056,Z1846,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z595,Z3500,Z595,Z595⟩,(R Z1253 u96 96),Z2016⟩,⟨⟨Z194,Z2875,Z194,Z194⟩,⟨Z742,Z3847,Z742,Z742⟩,Z1428,Z2230⟩,⟨⟨Z298,Z3094,Z298,Z298⟩,(R Z960 u17 17),(R Z1603 u96 96),Z2392⟩,⟨⟨Z396,Z3262,Z396,Z396⟩,(R Z1094 u81 81),(R (R Z1896 u33 33) u45 45),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z620,Z3632,Z620,Z620⟩,(R (R Z1314 u30 30) u154 154),Z2061⟩,⟨⟨(R u65 Z231 65),Z2964,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z776,Z3872,Z776,Z776⟩,(R u25 Z1464 25),Z2266⟩,⟨⟨Z318,(R u109 Z3134 109),Z318,Z318⟩,Z997,(R (R Z1763 u97 97) u106 106),(R u109 Z2424 109)⟩,⟨⟨Z476,(R Z3316 u96 96),Z476,Z476⟩,(R u94 Z1129 94),Z1934,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z151,Z2806,Z151,Z151⟩,⟨(R u109 Z659 109),Z3706,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u25 Z1355 25),Z2077⟩,⟨⟨Z260,Z3006,Z260,Z260⟩,Z883,(R u94 Z1544 94),(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z341,(R (R (R Z3182 u30 30) u64 64) u190 190),Z341,Z341⟩,Z1021,Z1818,Z2473⟩,⟨⟨Z519,Z3359,Z519,Z519⟩,Z1177,Z1963,Z2640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z530,Z3384,Z530,Z530⟩,Z1184,(R Z1974 u118 118)⟩,⟨⟨Z156,Z2816,Z156,Z156⟩,⟨Z678,Z3742,Z678,Z678⟩,(R u89 Z1369 89),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z265,Z3018,Z265,Z265⟩,Z899,(R (R u94 Z1549 94) u96 96),Z2342⟩,⟨⟨Z346,(R u94 Z3203 94),Z346,Z346⟩,(R Z1038 u116 116),Z1828,Z2479⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2700 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z579,Z3441,Z579,Z579⟩,Z1231,(R (R Z2001 u40 40) u167 167)⟩,⟨⟨Z180,Z2835,Z180,Z180⟩,⟨(R u94 Z713 94),Z3799,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1404,Z2177⟩,⟨⟨Z287,Z3066,Z287,Z287⟩,(R Z933 u81 81),Z1573,Z2369⟩,⟨⟨Z382,Z3245,Z382,Z382⟩,(R Z1068 u17 17),Z1855,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2747,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z606,Z3521,Z606,Z606⟩,(R u89 Z1272 89),Z2022⟩,⟨⟨(R u1 Z205 1),(R (R Z2889 u116 116) u118 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z749 u16 16) u143 143),Z3854,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,Z1436,Z2235⟩,⟨⟨Z304,(R Z3102 u116 116),Z304,Z304⟩,Z970,Z1725,(R Z2403 u45 45)⟩,⟨⟨Z402,Z3295,Z402,Z402⟩,Z1114,(R u109 Z1905 109),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2792,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z640 u9 9) u45 45),Z3647,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u94 (R u89 Z1319 89) 94),Z2066⟩,⟨⟨(R u65 Z239 65),(R Z2971 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z810,Z3901,Z810,Z810⟩,(R u94 (R u89 Z1478 89) 94),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z326,Z3146,Z326,Z326⟩,Z1005,Z1784,(R (R (R Z2457 u16 16) u40 40) u176 176)⟩,⟨⟨(R Z483 u9 9),Z3321,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1148,(R (R Z1945 u40 40) u166 166),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z538 u9 9),Z3412,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1190,Z1988⟩,⟨⟨Z160,Z2820,Z160,Z160⟩,⟨(R (R Z693 u16 16) u142 142),Z3752,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u89 Z1379 89),(R u41 Z2121 41)⟩,⟨⟨Z269,(R Z3023 u57 57),Z269,Z269⟩,(R Z906 u17 17),(R u32 Z1555 32),Z2346⟩,⟨⟨Z350,Z3223,Z350,Z350⟩,Z1042,(R (R Z1839 u40 40) u164 164),Z2483⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2720 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z587 u16 16) u140 140),Z3447,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,Z1239,Z2005⟩,⟨⟨Z184,(R (R (R Z2861 u40 40) u64 64) u184 184),Z184,Z184⟩,⟨Z724,Z3821,Z724,Z724⟩,Z1408,(R u41 Z2184 41)⟩,⟨⟨Z291,(R (R Z3077 u64 64) u188 188),Z291,Z291⟩,Z942,Z1596,(R Z2381 u106 106)⟩,⟨⟨Z387,Z3250,Z387,Z387⟩,Z1076,(R Z1868 u116 116),(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2751,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z612,Z3553,Z612,Z612⟩,Z1288,Z2027⟩,⟨⟨(R u1 Z212 1),Z2946,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z764,Z3865,Z764,Z764⟩,(R Z1443 u96 96),Z2239⟩,⟨⟨Z308,Z3107,Z308,Z308⟩,(R Z984 u81 81),(R Z1737 u33 33),(R u109 Z2411 109)⟩,⟨⟨Z459,Z3302,Z459,Z459⟩,(R (R (R Z1119 u24 24) u30 30) u150 150),Z1913,(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z139,Z2796,Z139,Z139⟩,⟨Z646,Z3668,Z646,Z646⟩,(R u89 Z1323 89),Z2070⟩,⟨⟨Z250,Z2990,Z250,Z250⟩,⟨Z818,Z3908,Z818,Z818⟩,(R u89 Z1485 89),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z331,Z3163,Z331,Z331⟩,(R (R Z1012 u24 24) u148 148),(R Z1791 u33 33),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z499,Z3325,Z499,Z499⟩,Z1167,(R Z1949 u166 166),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2686 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z555,Z3418,Z555,Z555⟩,Z1195,Z1993⟩,⟨⟨Z172,Z2827,Z172,Z172⟩,⟨Z699,Z3765,Z699,Z699⟩,(R u89 Z1383 89),(R u41 Z2125 41)⟩,⟨⟨Z276,Z3034,Z276,Z276⟩,Z921,(R u32 Z1559 32),(R Z2351 u45 45)⟩,⟨⟨Z354,(R (R Z3232 u64 64) u191 191),Z354,Z354⟩,Z1050,(R (R Z1843 u40 40) u164 164),Z2487⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z592,Z3493,Z592,Z592⟩,(R Z1248 u96 96),Z2013⟩,⟨⟨Z188,(R (R (R (R Z2865 u24 24) u40 40) u64 64) u184 184),Z188,Z188⟩,⟨Z738,Z3842,Z738,Z738⟩,(R u32 Z1412 32),Z2223⟩,⟨⟨Z295,Z3088,Z295,Z295⟩,Z953,(R Z1600 u96 96),Z2389⟩,⟨⟨Z393,Z3259,Z393,Z393⟩,Z1083,Z1874,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2755,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z616,Z3560,Z616,Z616⟩,(R u25 Z1296 25),Z2058⟩,⟨⟨(R u65 Z225 65),Z2960,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z773,Z3869,Z773,Z773⟩,(R u25 Z1458 25),Z2243⟩,⟨⟨Z315,(R (R Z3130 u45 45) u57 57),Z315,Z315⟩,Z989,Z1757,Z2418⟩,⟨⟨Z473,(R Z3313 u96 96),Z473,Z473⟩,Z1124,Z1930,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z148,Z2803,Z148,Z148⟩,⟨(R u109 Z653 109),Z3701,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u25 Z1343 25),Z2074⟩,⟨⟨Z257,Z2999,Z257,Z257⟩,⟨(R Z827 u96 96),Z3914,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u94 Z1535 94),(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z335,(R (R Z3179 u64 64) u190 190),Z335,Z335⟩,Z1017,(R (R Z1813 u97 97) u107 107),Z2469⟩,⟨⟨Z512,Z3351,Z512,Z512⟩,(R (R Z1172 u24 24) u151 151),Z1955,Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2693 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z565,Z3425,Z565,Z565⟩,Z1199,Z1997⟩,⟨⟨Z176,Z2831,Z176,Z176⟩,⟨(R u94 Z705 94),Z3773,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u32 Z1400 32),(R u41 Z2171 41)⟩,⟨⟨Z283,(R (R Z3051 u107 107) u121 121),Z283,Z283⟩,Z925,(R u32 Z1563 32),(R u109 Z2359 109)⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R Z3236 u64 64) u191 191),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,Z1058,Z1848,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z599,Z3503,Z599,Z599⟩,(R u25 Z1256 25),Z2017⟩,⟨⟨(R u1 Z195 1),Z2876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z745 u16 16) u143 143),Z3848,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,Z1429,Z2231⟩,⟨⟨Z299,Z3097,Z299,Z299⟩,(R Z962 u17 17),(R Z1604 u96 96),Z2399⟩,⟨⟨Z397,Z3263,Z397,Z397⟩,Z1095,(R (R Z1897 u33 33) u45 45),(R Z2548 u178 178)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z621,Z3637,Z621,Z621⟩,(R u94 (R u89 Z1315 89) 94),Z2062⟩,⟨⟨(R u65 Z232 65),Z2965,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z804,Z3893,Z804,Z804⟩,(R u25 Z1465 25),Z2267⟩,⟨⟨Z319,Z3135,Z319,Z319⟩,Z998,Z1765,Z2428⟩,⟨⟨Z477,Z3317,Z477,Z477⟩,(R u94 Z1132 94),Z1941,(R Z2600 u179 179)⟩⟩,⟨⟨⟨Z152,Z2807,Z152,Z152⟩,⟨(R u109 Z660 109),Z3725,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1356 25),Z2078⟩,⟨⟨Z261,Z3007,Z261,Z261⟩,Z894,(R u94 Z1545 94),(R u109 Z2326 109)⟩,⟨⟨Z342,(R (R (R Z3184 u30 30) u64 64) u190 190),Z342,Z342⟩,Z1026,Z1820,Z2474⟩,⟨⟨Z520,Z3372,Z520,Z520⟩,Z1179,Z1968,Z2641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2646,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z531,Z3385,Z531,Z531⟩,Z1185,(R Z1975 u118 118)⟩,⟨⟨Z157,Z2817,Z157,Z157⟩,⟨Z680,Z3745,Z680,Z680⟩,(R u89 Z1370 89),(R u41 Z2118 41)⟩,⟨⟨Z266,Z3019,Z266,Z266⟩,Z901,(R (R u94 Z1550 94) u96 96),Z2343⟩,⟨⟨Z347,(R Z3205 u118 118),Z347,Z347⟩,(R Z1039 u116 116),Z1833,Z2480⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2705 u181 181),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z580,Z3443,Z580,Z580⟩,Z1233,(R (R Z2002 u40 40) u167 167)⟩,⟨⟨Z181,Z2836,Z181,Z181⟩,⟨(R u94 Z714 94),Z3810,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u32 Z1405 32),(R u41 Z2181 41)⟩,⟨⟨Z288,(R (R Z3073 u64 64) u188 188),Z288,Z288⟩,(R Z934 u81 81),Z1593,Z2370⟩,⟨⟨Z384,Z3246,Z384,Z384⟩,Z1070,Z1859,Z2522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2748,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z607,Z3522,Z607,Z607⟩,(R u89 Z1273 89),Z2024⟩,⟨⟨(R u1 Z206 1),(R Z2890 u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z755,Z3855,Z755,Z755⟩,Z1440,Z2236⟩,⟨⟨Z305,(R Z3103 u116 116),Z305,Z305⟩,Z971,Z1727,(R Z2404 u45 45)⟩,⟨⟨Z403,Z3296,Z403,Z403⟩,(R (R (R Z1116 u24 24) u30 30) u150 150),(R u109 Z1906 109),Z2575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z641 u9 9) u45 45),Z3649,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,(R u94 (R u89 Z1320 89) 94),Z2067⟩,⟨⟨Z244,Z2983,Z244,Z244⟩,⟨Z812,Z3902,Z812,Z812⟩,(R u94 (R u89 Z1479 89) 94),(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z328,(R u109 Z3147 109),Z328,Z328⟩,Z1009,(R Z1786 u33 33),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩,⟨⟨(R Z484 u9 9),Z3322,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1160,(R (R Z1946 u40 40) u166 166),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z543,Z3413,Z543,Z543⟩,Z1191,Z1989⟩,⟨⟨Z161,Z2821,Z161,Z161⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z3753,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,(R u89 Z1380 89),(R u41 Z2122 41)⟩,⟨⟨Z270,(R Z3025 u57 57),Z270,Z270⟩,(R Z907 u17 17),(R u32 Z1556 32),Z2347⟩,⟨⟨Z351,Z3225,Z351,Z351⟩,Z1044,(R (R Z1840 u40 40) u164 164),Z2484⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2725 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z588 u16 16) u140 140),Z3449,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,Z1240,Z2007⟩,⟨⟨Z185,(R (R (R Z2862 u24 24) u64 64) u184 184),Z185,Z185⟩,⟨Z735,Z3822,Z735,Z735⟩,Z1409,(R u41 Z2185 41)⟩,⟨⟨Z292,(R (R Z3078 u64 64) u188 188),Z292,Z292⟩,Z943,Z1597,Z2382⟩,⟨⟨Z389,Z3254,Z389,Z389⟩,Z1077,(R Z1869 u116 116),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z613,Z3555,Z613,Z613⟩,(R u25 Z1290 25),Z2028⟩,⟨⟨(R u1 Z213 1),Z2957,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z767,Z3866,Z767,Z767⟩,(R Z1445 u96 96),Z2240⟩,⟨⟨Z309,Z3109,Z309,Z309⟩,(R Z985 u81 81),Z1750,(R u109 Z2412 109)⟩,⟨⟨Z470,Z3304,Z470,Z470⟩,(R (R (R Z1121 u24 24) u30 30) u150 150),(R Z1920 u97 97),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z647,Z3670,Z647,Z647⟩,(R u89 Z1324 89),Z2071⟩,⟨⟨Z251,(R (R Z2995 u106 106) u121 121),Z251,Z251⟩,⟨Z821,Z3909,Z821,Z821⟩,(R u89 Z1486 89),(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z332,Z3164,Z332,Z332⟩,(R (R Z1014 u24 24) u148 148),Z1797,Z2466⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3326,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,(R (R Z1169 u24 24) u151 151),(R (R Z1950 u40 40) u166 166),Z2634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2687 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z561 u73 73) u107 107),Z3420,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1196,Z1994⟩,⟨⟨Z173,Z2828,Z173,Z173⟩,⟨(R u94 Z700 94),Z3767,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1392,(R u41 Z2126 41)⟩,⟨⟨Z277,Z3043,Z277,Z277⟩,Z922,(R u32 Z1560 32),(R Z2354 u45 45)⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R (R Z3233 u64 64) u191 191),(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,Z1051,(R (R Z1844 u40 40) u164 164),(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z593,Z3495,Z593,Z593⟩,(R Z1249 u96 96),Z2014⟩,⟨⟨Z189,(R (R (R (R Z2866 u24 24) u40 40) u64 64) u184 184),Z189,Z189⟩,⟨Z739,Z3843,Z739,Z739⟩,(R u32 Z1413 32),Z2228⟩,⟨⟨Z296,Z3090,Z296,Z296⟩,Z954,(R Z1601 u96 96),Z2390⟩,⟨⟨Z394,Z3260,Z394,Z394⟩,(R Z1089 u81 81),Z1875,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z2756,(R Z113 u131 131),(R Z113 u131 131)⟩,⟨Z617,Z3561,Z617,Z617⟩,(R u25 Z1297 25),Z2059⟩,⟨⟨(R u65 Z226 65),Z2961,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z774,Z3870,Z774,Z774⟩,(R u25 Z1459 25),Z2245⟩,⟨⟨Z316,(R (R Z3131 u45 45) u57 57),Z316,Z316⟩,Z992,(R (R Z1760 u97 97) u106 106),(R u109 Z2422 109)⟩,⟨⟨Z474,(R Z3314 u96 96),Z474,Z474⟩,(R u94 Z1126 94),Z1932,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z149,Z2804,Z149,Z149⟩,⟨(R u109 Z654 109),Z3703,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u25 Z1344 25),Z2075⟩,⟨⟨Z258,Z3004,Z258,Z258⟩,⟨(R Z828 u96 96),Z3915,(R Z828 u96 96),(R Z828 u96 96)⟩,(R u94 Z1536 94),(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z336,(R (R (R Z3180 u30 30) u64 64) u190 190),Z336,Z336⟩,Z1018,(R (R Z1815 u97 97) u107 107),Z2471⟩,⟨⟨Z517,Z3352,Z517,Z517⟩,(R (R Z1173 u24 24) u151 151),Z1957,Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2694 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z567,Z3427,Z567,Z567⟩,Z1200,(R (R Z1998 u40 40) u167 167)⟩,⟨⟨Z177,Z2832,Z177,Z177⟩,⟨(R u94 Z707 94),Z3774,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u32 Z1401 32),(R u41 Z2172 41)⟩,⟨⟨Z284,Z3052,Z284,Z284⟩,Z928,Z1567,(R u109 Z2363 109)⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),Z3241,(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,(R Z1063 u17 17),Z1849,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z87,Z2744,Z87,Z87⟩,⟨Z600,Z3505,Z600,Z600⟩,(R u25 Z1257 25),Z2019⟩,⟨⟨(R u1 Z199 1),Z2886,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z746 u16 16) u143 143),Z3849,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1430,Z2232⟩,⟨⟨Z300,(R Z3099 u116 116),Z300,Z300⟩,Z967,Z1712,Z2400⟩,⟨⟨Z398,Z3291,Z398,Z398⟩,Z1101,(R u109 Z1899 109),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z626,Z3639,Z626,Z626⟩,(R u89 Z1316 89),Z2063⟩,⟨⟨(R u65 Z233 65),(R Z2968 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z805,Z3896,Z805,Z805⟩,(R u25 Z1466 25),Z2268⟩,⟨⟨Z320,(R u109 Z3139 109),Z320,Z320⟩,Z999,Z1770,Z2435⟩,⟨⟨Z478,Z3318,Z478,Z478⟩,(R u94 Z1135 94),Z1942,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z153,Z2808,Z153,Z153⟩,⟨(R u109 Z664 109),Z3726,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u25 Z1357 25),Z2079⟩,⟨⟨Z262,Z3009,Z262,Z262⟩,Z895,(R u94 Z1546 94),Z2329⟩,⟨⟨Z343,(R u94 Z3191 94),Z343,Z343⟩,Z1029,Z1822,Z2476⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,Z1180,(R Z1971 u118 118),Z2642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2647,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z533 u9 9),Z3388,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1186,(R Z1976 u118 118)⟩,⟨⟨Z158,Z2818,Z158,Z158⟩,⟨Z689,Z3746,Z689,Z689⟩,(R u89 Z1371 89),(R u41 Z2119 41)⟩,⟨⟨Z267,(R Z3021 u57 57),Z267,Z267⟩,Z902,(R (R u94 Z1552 94) u96 96),Z2344⟩,⟨⟨Z348,Z3211,Z348,Z348⟩,(R Z1040 u116 116),Z1834,Z2481⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u113 Z2718 113),(R Z61 u130 130),(R Z61 u130 130)⟩,⟨Z581,Z3445,Z581,Z581⟩,Z1234,(R Z2003 u167 167)⟩,⟨⟨Z182,Z2839,Z182,Z182⟩,⟨(R u94 Z716 94),Z3813,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u32 Z1406 32),(R u41 Z2182 41)⟩,⟨⟨Z289,(R (R Z3074 u64 64) u188 188),Z289,Z289⟩,Z936,Z1594,Z2371⟩,⟨⟨Z385,Z3247,Z385,Z385⟩,Z1071,(R Z1865 u116 116),(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z608,Z3524,Z608,Z608⟩,(R u89 Z1277 89),Z2025⟩,⟨⟨(R u1 Z207 1),(R Z2891 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z761,Z3856,Z761,Z761⟩,(R Z1441 u96 96),Z2237⟩,⟨⟨Z306,(R Z3104 u116 116),Z306,Z306⟩,Z972,(R Z1734 u33 33),(R Z2408 u45 45)⟩,⟨⟨Z404,Z3298,Z404,Z404⟩,(R (R (R Z1117 u24 24) u30 30) u150 150),(R u109 Z1911 109),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z643 u9 9) u45 45),Z3651,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u94 (R u89 Z1321 89) 94),Z2068⟩,⟨⟨Z247,Z2985,Z247,Z247⟩,⟨Z814,Z3903,Z814,Z814⟩,(R u94 (R u89 Z1480 89) 94),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z329,(R Z3153 u121 121),Z329,Z329⟩,(R (R Z1010 u24 24) u148 148),(R Z1788 u33 33),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z496,Z3323,Z496,Z496⟩,Z1161,(R (R Z1947 u40 40) u166 166),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2681,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z544,Z3415,Z544,Z544⟩,Z1192,Z1991⟩,⟨⟨Z164,Z2822,Z164,Z164⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z3755,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,(R u89 Z1381 89),(R u41 Z2123 41)⟩,⟨⟨Z272,Z3030,Z272,Z272⟩,(R Z908 u17 17),(R u32 Z1557 32),Z2348⟩,⟨⟨Z352,Z3227,Z352,Z352⟩,Z1045,(R (R Z1841 u40 40) u164 164),Z2485⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2726 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z590 u16 16) u140 140),Z3488,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,Z1243,Z2009⟩,⟨⟨Z186,(R (R (R Z2863 u24 24) u40 40) u184 184),Z186,Z186⟩,⟨Z736,Z3823,Z736,Z736⟩,Z1410,(R u41 Z2186 41)⟩,⟨⟨Z293,Z3081,Z293,Z293⟩,Z944,Z1598,Z2387⟩,⟨⟨Z390,Z3255,Z390,Z390⟩,Z1078,(R Z1870 u116 116),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2753,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z614,Z3557,Z614,Z614⟩,(R u25 Z1291 25),Z2029⟩,⟨⟨(R Z218 u133 133),Z2958,(R Z218 u133 133),(R Z218 u133 133)⟩,⟨Z771,Z3867,Z771,Z771⟩,(R Z1446 u96 96),Z2241⟩,⟨⟨Z310,Z3114,Z310,Z310⟩,(R Z986 u81 81),Z1751,Z2416⟩,⟨⟨Z471,Z3307,Z471,Z471⟩,Z1122,Z1924,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z146,Z2801,Z146,Z146⟩,⟨(R u109 Z648 109),Z3697,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1341,Z2072⟩,⟨⟨Z255,(R (R Z2996 u106 106) u121 121),Z255,Z255⟩,⟨(R Z824 u96 96),Z3910,(R Z824 u96 96),(R Z824 u96 96)⟩,(R u89 Z1490 89),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z333,Z3166,Z333,Z333⟩,(R (R Z1015 u24 24) u148 148),Z1798,Z2467⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3327,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,(R (R Z1170 u24 24) u151 151),Z1951,Z2635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2688 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z562 u73 73) u107 107),Z3422,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1197,Z1995⟩,⟨⟨Z174,Z2829,Z174,Z174⟩,⟨Z702,Z3769,Z702,Z702⟩,Z1394,(R u41 Z2127 41)⟩,⟨⟨Z281,(R (R Z3046 u107 107) u121 121),Z281,Z281⟩,Z923,(R u32 Z1561 32),(R u109 Z2357 109)⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),(R (R Z3234 u64 64) u191 191),(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,Z1052,Z1845,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z594,Z3496,Z594,Z594⟩,(R Z1251 u96 96),Z2015⟩,⟨⟨Z191,Z2874,Z191,Z191⟩,⟨Z740,Z3845,Z740,Z740⟩,Z1414,Z2229⟩,⟨⟨Z297,Z3091,Z297,Z297⟩,Z955,(R Z1602 u96 96),Z2391⟩,⟨⟨Z395,Z3261,Z395,Z395⟩,(R Z1093 u81 81),(R (R Z1893 u33 33) u45 45),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2757,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z618,Z3613,Z618,Z618⟩,(R u25 Z1298 25),Z2060⟩,⟨⟨(R u65 Z227 65),Z2962,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z775,Z3871,Z775,Z775⟩,(R u25 Z1460 25),Z2247⟩,⟨⟨Z317,Z3133,Z317,Z317⟩,Z993,(R (R Z1762 u97 97) u106 106),(R u109 Z2423 109)⟩,⟨⟨Z475,(R Z3315 u96 96),Z475,Z475⟩,Z1127,Z1933,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z150,Z2805,Z150,Z150⟩,⟨Z658,Z3704,Z658,Z658⟩,(R u25 Z1345 25),Z2076⟩,⟨⟨Z259,Z3005,Z259,Z259⟩,⟨(R Z829 u96 96),Z3916,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u94 Z1543 94),(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z340,(R (R (R Z3181 u30 30) u64 64) u190 190),Z340,Z340⟩,Z1020,(R (R Z1817 u97 97) u107 107),Z2472⟩,⟨⟨Z518,Z3357,Z518,Z518⟩,Z1175,Z1959,Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2698 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z568,Z3428,Z568,Z568⟩,Z1228,(R (R Z1999 u40 40) u167 167)⟩,⟨⟨Z178,Z2833,Z178,Z178⟩,⟨(R u94 Z709 94),Z3793,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1402,(R u41 Z2173 41)⟩,⟨⟨Z285,Z3054,Z285,Z285⟩,Z929,Z1568,(R u109 Z2364 109)⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),Z3243,(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,(R Z1065 u17 17),Z1851,(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z88,Z2745,Z88,Z88⟩,⟨Z601,Z3506,Z601,Z601⟩,(R u25 Z1261 25),Z2020⟩,⟨⟨(R u1 Z200 1),(R (R Z2887 u116 116) u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z747 u16 16) u143 143),Z3852,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,Z1434,Z2233⟩,⟨⟨Z302,(R Z3100 u116 116),Z302,Z302⟩,Z968,Z1723,Z2401⟩,⟨⟨Z400,Z3292,Z400,Z400⟩,Z1102,Z1900,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2790,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z632,Z3641,Z632,Z632⟩,(R u89 Z1317 89),Z2064⟩,⟨⟨(R u65 Z237 65),(R Z2969 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z807,Z3897,Z807,Z807⟩,(R (R Z1471 u30 30) u157 157),Z2269⟩,⟨⟨Z322,(R u109 Z3141 109),Z322,Z322⟩,Z1003,Z1771,Z2436⟩,⟨⟨(R Z480 u9 9),Z3319,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u94 Z1138 94),Z1943,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z154,Z2813,Z154,Z154⟩,⟨Z671,Z3729,Z671,Z671⟩,(R Z1366 u155 155),Z2080⟩,⟨⟨Z263,Z3016,Z263,Z263⟩,Z896,(R (R u94 Z1547 94) u96 96),Z2340⟩,⟨⟨Z344,(R u94 Z3197 94),Z344,Z344⟩,Z1036,Z1826,Z2477⟩,⟨⟨Z522,Z3376,Z522,Z522⟩,Z1182,Z1972,Z2643⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700597 ok700597)

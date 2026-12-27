import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124345024) (lf 57349) (lf 57349)) (lf 86871888846986) (lf 31339772715033) (lf 104576584825608357357895706)) (node (node (lf 40134926082057) (lf 3359007) (lf 40134926082057) (lf 40134926082057)) (lf 125905692598437) (lf 35738356211743) (lf 843877)) (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 117111478853765) (lf 62129856929839)) (node (node (lf 117108257235077) (lf 3277173) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 1843345) (lf 2056315))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (lf 10478164998020038557708) (lf 101717107875993) (lf 68725718556701)) (node (node (lf 7379454313395251101828) (lf 3457321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 30239321546759) (lf 106115691372719) (lf 15369543845)) (node (node (lf 25840603750411) (lf 3227987) (lf 25840603750411) (lf 25840603750411)) (lf 11068532865973856059404) (lf 1646665) (lf 16175194287)) (node (node (lf 10256777044239291965446) (lf 3187075) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1499317) (lf 6241820693) (lf 68727329366109))) (node (node (node (lf 4764803079) (lf 3293455) (lf 4764803079) (lf 4764803079)) (lf 52228882882575) (lf 8254873627) (lf 1826911)) (node (node (lf 11476770955) (lf 3277107) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 9371806279240076607646) (lf 7449976939)) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (lf 34637770743823) (lf 128656552321162) (lf 16175194289)) (node (node (lf 1261038683667218452) (lf 1277980) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12416622741) (lf 6376054855) (lf 69827243663455))) (node (node (node (lf 1122313) (lf 3293463) (lf 1122313) (lf 1122313)) (lf 122608365592727) (lf 35738221977629) (lf 140202699579551)) (node (node (lf 42333143965709) (lf 3375425) (lf 42333143965709) (lf 42333143965709)) (lf 6789194545579406164104) (lf 140750441922736) (lf 68726792478797)) (node (node (lf 11879456905) (lf 3359083) (lf 11879456905) (lf 11879456905)) (lf 131403384971407) (lf 1663119) (lf 8523800663)) (node (lf 972878684850651272) (lf 7986405399) (lf 9076798002144061472918) (lf 140204578824383)))) (node (node (node (node (lf 1106053) (lf 1157563658807279808) (lf 1106053) (lf 1106053)) (lf 15944730714125) (lf 35737953542169) (lf 53332555816989)) (node (node (lf 92918464454791) (lf 3178789) (lf 92918464454791) (lf 92918464454791)) (lf 99517413499013) (lf 69823350956063) (lf 1925349)) (node (node (lf 112711552966797) (lf 3539273) (lf 112711552966797) (lf 112711552966797)) (lf 129204361715851) (lf 125908377182341) (lf 69826438324271)) (node (node (lf 954862087250813060) (lf 3211639) (lf 954862087250813060) (lf 954862087250813060)) (lf 106114751766673) (lf 15101173905) (lf 69827243630683))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 86321998758028) (lf 106115288604825) (lf 139103322218709)) (node (node (lf 1812045835) (lf 3309867) (lf 1812045835) (lf 1812045835)) (lf 100617059377319) (lf 140200686117039) (lf 7449927751)) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 97318390292621) (lf 180324806475784) (lf 17114718439)) (node (node (lf 118207768879239) (lf 3309947) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 14832836821) (lf 14020088513050675347548))) (node (node (node (lf 2617434119) (lf 3440913) (lf 2617434119) (lf 2617434119)) (lf 10551960965571011592206) (lf 16845889723) (lf 53332690001951)) (node (node (lf 13624369291) (lf 3473719) (lf 13624369291) (lf 13624369291)) (lf 1333096278779019300) (lf 1441187619047702584) (lf 7449960491)) (node (node (lf 11745353871) (lf 3514795) (lf 11745353871) (lf 11745353871)) (lf 61026049777679) (lf 59929625468997) (lf 8389566565)) (node (node (lf 84122774184073) (lf 1425454) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 5839052823) (lf 69826975096895))) (node (node (node (lf 22541666164743) (lf 3473689) (lf 22541666164743) (lf 22541666164743)) (lf 999903581552459918) (lf 68723839311901) (lf 193520556818524)) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (lf 828759099802157192) (lf 55530505183301) (lf 62129722662989)) (node (node (lf 29139004497941) (lf 3244399) (lf 29139004497941) (lf 29139004497941)) (lf 8781442908838841073806) (lf 1958111) (lf 13798732086115580952630)) (node (lf 50029859676187) (lf 12416639127) (lf 119311307448473) (lf 9445881518900173848766)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 51129237020685) (lf 3825639449) (lf 53332555767885)) (node (node (lf 84122371432581) (lf 3162407) (lf 84122371432581) (lf 84122371432581)) (lf 1026919682631073957) (lf 34638307647519) (lf 7852630117)) (node (node (lf 7527046286980775231620) (lf 3260747) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 24741897609229) (lf 56630687899719) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 3309943) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 745557) (lf 13946297033705294348346))) (node (node (node (lf 13221601413) (lf 3260681) (lf 13221601413) (lf 13221601413)) (lf 990878240020267148) (lf 4094124075) (lf 139103322218653)) (node (node (lf 2885804043) (lf 3506477) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 140200551866527) (lf 6912794663)) (node (node (lf 87420906365063) (lf 3293533) (lf 87420906365063) (lf 87420906365063)) (lf 96768634470564) (lf 972888033719779464) (lf 1974385)) (node (node (lf 963857191877664902) (lf 3473789) (lf 963857191877664902) (lf 963857191877664902)) (lf 7852204085) (lf 14832804037) (lf 141304224768245))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (lf 87421577519247) (lf 1126004372998013082) (lf 12913288357382577635358)) (node (node (lf 24740152582155) (lf 3244349) (lf 24740152582155) (lf 24740152582155)) (lf 97318121824421) (lf 175926223011896) (lf 109412288176133265261412394)) (node (node (lf 1224988445433233416) (lf 3228003) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328842320922066958) (lf 12249124504285601153092) (lf 13724936101521842143284)) (node (node (lf 119307280507017) (lf 1835104) (lf 119307280507017) (lf 119307280507017)) (lf 3825655847) (lf 14564384967) (lf 14093884496544902398014))) (node (node (node (lf 22541129293829) (lf 3244315) (lf 22541129293829) (lf 22541129293829)) (lf 29140078370853) (lf 68723570745373) (lf 23623114844)) (node (node (lf 95118293049483) (lf 3260741) (lf 95118293049483) (lf 95118293049483)) (lf 58827026571307) (lf 55530236715013) (lf 62129722466349)) (node (node (lf 46731190509573) (lf 3408241) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 1679561) (lf 139654554370230)) (node (lf 10404368998033204142090) (lf 16577454263) (lf 6241869899) (lf 141304359002305)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 10478164980977407000588) (lf 3825541145) (lf 53332555702301)) (node (node (lf 110512261111941) (lf 3326247) (lf 110512261111941) (lf 110512261111941)) (lf 1368103) (lf 96114251522628260181950494) (lf 7852564517)) (node (node (lf 25839664226315) (lf 3457357) (lf 25839664226315) (lf 25839664226315)) (lf 59927477723149) (lf 1468220762355195910) (lf 16175194343)) (node (node (lf 47830836371463) (lf 3449251) (lf 47830836371463) (lf 47830836371463)) (lf 450613) (lf 1753300) (lf 139105067163835))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (lf 52228882915351) (lf 4228341787) (lf 139103053652125)) (node (node (lf 5033517067) (lf 3522863) (lf 5033517067) (lf 5033517067)) (lf 127005338427527) (lf 140200551768223) (lf 16577781927)) (node (node (lf 10671497359) (lf 3293535) (lf 10671497359) (lf 10671497359)) (lf 96768634421388) (lf 58829979607051) (lf 202317723713644)) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (lf 3557072917) (lf 14295802005) (lf 139105000128732))) (node (node (node (lf 11208351879) (lf 3326229) (lf 11208351879) (lf 11208351879)) (lf 122606218076303) (lf 33539064438813) (lf 15101321375)) (node (node (lf 15944059559941) (lf 3244351) (lf 15944059559941) (lf 15944059559941)) (lf 97318121824393) (lf 141300197695665) (lf 15772246187)) (node (node (lf 149534722326536) (lf 3424613) (lf 149534722326536) (lf 149534722326536)) (lf 105015240155279) (lf 12249124504285601103884) (lf 138554908639444)) (node (lf 972861642219094152) (lf 4228309015) (lf 16577716439) (lf 141304358985967))) (node (node (node (lf 40134925950981) (lf 3391773) (lf 40134925950981) (lf 40134925950981)) (lf 10773348927599102173188) (lf 35738356244527) (lf 15101305049)) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 11953940565911115702276) (lf 68726792233005)) (node (node (lf 86321931657349) (lf 3506545) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 1843401) (lf 206716105818168)) (node (lf 87421711769739) (lf 1515577) (lf 6376087579) (lf 141304224686273))))) (node (node (node (node (node (lf 90117) (lf 1157564759124213952) (lf 90117) (lf 90117)) (lf 102265051635850) (lf 3825655849) (lf 1810525)) (node (node (lf 79790579942186610048679940) (lf 3473695) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517145063557) (lf 69823350956087) (lf 876647)) (node (node (lf 95118293049477) (lf 3424585) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498123) (lf 125907571875973) (lf 69826572574823)) (node (node (lf 117110136316053) (lf 3309941) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 1974417) (lf 69827377979499))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 86322065875085) (lf 106115288703145) (lf 68725718491165)) (node (node (lf 7379454317793297612932) (lf 3506473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 30239724199943) (lf 106115691372703) (lf 134155788124324)) (node (node (lf 25840603750407) (lf 3277139) (lf 25840603750407) (lf 25840603750407)) (lf 90673421238057828838834188) (lf 180324806475844) (lf 17114718443)) (node (node (lf 87421443301511) (lf 3219847) (lf 87421443301511) (lf 87421443301511)) (lf 1532085) (lf 7852433477) (lf 68727329366077))) (node (node (node (lf 1543626759) (lf 3326223) (lf 1543626759) (lf 1543626759)) (lf 52231030431767) (lf 94905178124558541550600218) (lf 69825498701915)) (node (node (lf 10403045515) (lf 3309875) (lf 10403045515) (lf 10403045515)) (lf 31338833174537) (lf 1581121) (lf 8255283307)) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (lf 61026049810447) (lf 1679437) (lf 17248952497)) (node (node (lf 10330428896601853558792) (lf 1294366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16443187381) (lf 7986733143) (lf 69827243663423))) (node (node (node (lf 13745036271623) (lf 3326231) (lf 13745036271623) (lf 13745036271623)) (lf 855771350710796430) (lf 68723839311925) (lf 17114587295)) (node (node (lf 42334217707533) (lf 3408193) (lf 42334217707533) (lf 42334217707533)) (lf 828759099802173604) (lf 140750441873584) (lf 68726792478765)) (node (node (lf 792713258540826760) (lf 3391851) (lf 792713258540826760) (lf 792713258540826760)) (lf 105015105872015) (lf 1827015) (lf 8523800631)) (node (lf 1269787) (lf 93696104730989123407757334) (lf 123709622509721) (lf 9445881521099734106302)))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 1138821) (lf 1138821)) (lf 33537051025421) (lf 4362543157) (lf 68725718605901)) (node (node (lf 92919001325703) (lf 3260709) (lf 92919001325703) (lf 92919001325703)) (lf 125906229502117) (lf 34638576082975) (lf 1925351)) (node (node (lf 7526974222789667537028) (lf 3162443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1053944578930204810) (lf 954875284611965060) (lf 69826438291503)) (node (node (lf 954862087519248516) (lf 3228023) (lf 954862087519248516) (lf 954862087519248516)) (lf 132504104607917) (lf 16175079569) (lf 69827243630651))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (lf 990878240020267148) (lf 833265998702641304) (lf 123709890928797)) (node (node (lf 2885787659) (lf 3391789) (lf 2885787659) (lf 2885787659)) (lf 96218610196615) (lf 140200686117023) (lf 7449927719)) (node (node (lf 87420906365067) (lf 3539287) (lf 87420906365067) (lf 87420906365067)) (lf 95119232770189) (lf 180324806459400) (lf 140203773452463)) (node (node (lf 118209782161559) (lf 3342715) (lf 118209782161559) (lf 118209782161559)) (lf 4094107701) (lf 14564368581) (lf 14020088513050675216444))) (node (node (node (lf 4764917767) (lf 3457297) (lf 4764917767) (lf 4764917767)) (lf 10551960982613777399830) (lf 12550758555) (lf 69825498701855)) (node (node (lf 13624500363) (lf 3211577) (lf 13624500363) (lf 13624500363)) (lf 1333088032240467976) (lf 1441187619047702584) (lf 8255266891)) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (lf 61027123585039) (lf 51132458639373) (lf 8389566549)) (node (node (lf 101715094462613) (lf 1572928) (lf 101715094462613) (lf 101715094462613)) (lf 1098979476296204436) (lf 7986667543) (lf 69826438225983))) (node (node (node (lf 40133852209159) (lf 3490073) (lf 40133852209159) (lf 40133852209159)) (lf 999903581552427150) (lf 33538661785629) (lf 193520556818524)) (node (node (lf 81000834017453136196747268) (lf 3522881) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1400875) (lf 42336097181701) (lf 62129722662957)) (node (node (lf 46731190542357) (lf 3260783) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651726) (lf 1826959) (lf 140204310323383)) (node (lf 32437673615371) (lf 16577405111) (lf 123709622395033) (lf 9408965512754617893054)))) (node (node (node (node (lf 872488965) (lf 3227907) (lf 872488965) (lf 872488965)) (lf 51131384569877) (lf 35737953443865) (lf 68725987057749)) (node (node (lf 92918464454789) (lf 3211559) (lf 92918464454789) (lf 92918464454789)) (lf 1026915284316102788) (lf 69823216672815) (lf 7315693637)) (node (node (lf 7527046286980976582788) (lf 3293515) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 59926403964965) (lf 47833655336967) (lf 16175194347)) (node (node (lf 47830836387863) (lf 3342711) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320616) (lf 745559) (lf 13946306040904549089338))) (node (node (node (lf 11074183301) (lf 3293449) (lf 11074183301) (lf 11074183301)) (lf 120956816359564) (lf 4094124059) (lf 139103053717709)) (node (node (lf 5033287691) (lf 3522861) (lf 5033287691) (lf 5033287691)) (lf 127004935774343) (lf 105015642808479) (lf 13208400242012120989734)) (node (node (lf 96216999387271) (lf 3342685) (lf 96216999387271) (lf 96216999387271)) (lf 792728653582860428) (lf 1663051) (lf 202317723713644)) (node (node (lf 963870386017198214) (lf 3506557) (lf 963870386017198214) (lf 963870386017198214)) (lf 4094074917) (lf 16443482325) (lf 140754468946164))) (node (node (node (lf 11208302727) (lf 3227925) (lf 11208302727) (lf 11208302727)) (lf 105014032031895) (lf 35738222026797) (lf 140202833862871)) (node (node (lf 42332338626571) (lf 3309885) (lf 42332338626571) (lf 42332338626571)) (lf 101716168335525) (lf 106115691389105) (lf 16846282987)) (node (node (lf 1224988445433233416) (lf 3260771) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328850567594852366) (lf 12249052438445024641036) (lf 139104664461525)) (node (node (lf 119309428007063) (lf 1966192) (lf 119309428007063) (lf 119309428007063)) (lf 3825655831) (lf 16577667287) (lf 14093884496544365527102))) (node (node (node (lf 40133315338245) (lf 3277083) (lf 40133315338245) (lf 40133315338245)) (lf 24741763391493) (lf 95509714830349899919687708) (lf 15101321437)) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (lf 32438747488267) (lf 55530505150469) (lf 68726792429645)) (node (node (lf 10182836931263069331460) (lf 3441009) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 106114751783085) (lf 1843405) (lf 135805122822326)) (node (lf 10404369013426501156891) (lf 12282290327) (lf 8255152219) (lf 141304358904001)))) (node (node (node (node (lf 1409392645) (lf 3293443) (lf 1409392645) (lf 1409392645)) (lf 10478164998020038606868) (lf 94298575369917379513745432) (lf 68725987057693)) (node (node (lf 92919001391241) (lf 3375401) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 106115691405487) (lf 6778560549)) (node (node (lf 17043571204103) (lf 3490125) (lf 17043571204103) (lf 17043571204103)) (lf 11068316684945203691532) (lf 12027736550504451858438) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 3473785) (lf 47832447049751) (lf 47832447049751)) (lf 483381) (lf 1744981) (lf 138555311341754))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (lf 34636696870927) (lf 8254906427) (lf 1135030266232471756)) (node (node (lf 80396297311661228071944203) (lf 3162419) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1035923583082487942) (lf 9371810785588751548590) (lf 15503777959)) (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (lf 1433647) (lf 1486246157188947978) (lf 24696987758)) (node (node (lf 31337759301653) (lf 3539327) (lf 31337759301653) (lf 31337759301653)) (lf 7852171301) (lf 16443416725) (lf 140754468896988))) (node (node (node (lf 13355835527) (lf 3162391) (lf 13355835527) (lf 13355835527)) (lf 122608365592731) (lf 68723570860077) (lf 140202833862815)) (node (node (lf 24740152582149) (lf 3309887) (lf 24740152582149) (lf 24740152582149)) (lf 101716168335497) (lf 106115624272048) (lf 68727060930667)) (node (node (lf 11879456911) (lf 3359079) (lf 11879456911) (lf 11879456911)) (lf 105015105904807) (lf 14832738445) (lf 134705476960436)) (node (lf 972878684850667668) (lf 7986470967) (lf 14967038103) (lf 141304358985951))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 22541666230281) (lf 22541666230281)) (lf 10773348927599370608644) (lf 35738356244511) (lf 141302345474265)) (node (node (lf 112709673787525) (lf 3260743) (lf 112709673787525) (lf 112709673787525)) (lf 96218878664843) (lf 117111747322053) (lf 110016824868412175078228012)) (node (node (lf 99516339658901) (lf 3539313) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 1974473) (lf 206716105818168)) (node (lf 102815008792731) (lf 35737953558569) (lf 8255135819) (lf 141304224555201))))) (node (node (node (node (node (lf 90119) (lf 9482770506746634698944) (lf 90119) (lf 90119)) (lf 102265185853578) (lf 3825655833) (lf 53332555817037)) (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 125906229469349) (lf 35738356146207) (lf 194620672491620)) (node (node (lf 112710479093893) (lf 3457353) (lf 112710479093893) (lf 112710479093893)) (lf 102816082649227) (lf 117111747289221) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 3342709) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 15101173961) (lf 69827377979483))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 121506572230805) (lf 106115288703129) (lf 105181121517887267174711324)) (node (node (lf 1138699) (lf 3522857) (lf 1138699) (lf 1138699)) (lf 10847144912192706764806) (lf 140200686117047) (lf 1892455)) (node (node (lf 9961376916589078724614) (lf 3293523) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 11068532865973856010252) (lf 1477220814650114056) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 3244411) (lf 100615985504407) (lf 100615985504407)) (lf 1532087) (lf 5704818709) (lf 68727329235005))) (node (node (node (lf 2617368583) (lf 3375377) (lf 2617368583) (lf 2617368583)) (lf 52231030431759) (lf 12819325099) (lf 53332690034719)) (node (node (lf 11476787339) (lf 3326259) (lf 11476787339) (lf 11476787339)) (lf 31338833158153) (lf 35738356260921) (lf 7315742795)) (node (node (lf 10671480967) (lf 3473761) (lf 10671480967) (lf 10671480967)) (lf 34637770711055) (lf 42336231399437) (lf 140753663541424)) (node (node (lf 1261038683667218440) (lf 1376296) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12148056213) (lf 6376054807) (lf 69826975227999))) (node (node (node (lf 22541129293831) (lf 3408153) (lf 22541129293831) (lf 22541129293831)) (lf 999886538786652302) (lf 35738221912093) (lf 1843297)) (node (node (lf 24740957888517) (lf 3440961) (lf 24740957888517) (lf 24740957888517)) (lf 792726454291169416) (lf 1613893) (lf 59930564993069)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 7010555477762724118670) (lf 1958087) (lf 7986798679)) (node (lf 17044376608779) (lf 12819308727) (lf 119311441666201) (lf 9445881521099733975230)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (lf 51129237069837) (lf 31339638497305) (lf 51133398229021)) (node (node (lf 110511187370119) (lf 3309861) (lf 110511187370119) (lf 110511187370119)) (lf 125905692565637) (lf 69823216705583) (lf 15705358564)) (node (node (lf 7527046280383705464964) (lf 3195211) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1053944579064422538) (lf 1026937276696404100) (lf 13503584177088541573222)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 1080987069563076752) (lf 69827243499579))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 120956816408724) (lf 1531963) (lf 139103322218701)) (node (node (lf 5033271307) (lf 3440941) (lf 5033271307) (lf 5033271307)) (lf 127005338443943) (lf 105015911243935) (lf 7986798663)) (node (node (lf 96216999387275) (lf 3391835) (lf 96216999387275) (lf 96216999387275)) (lf 97318390243469) (lf 14564270277) (lf 16040911023)) (node (node (lf 100615985488007) (lf 3391869) (lf 100615985488007) (lf 100615985488007)) (lf 3825639461) (lf 16443449557) (lf 14020088513050138345532))) (node (node (node (lf 4765048839) (lf 3490065) (lf 4765048839) (lf 4765048839)) (lf 10551960982613777399822) (lf 16845856939) (lf 69825364451359)) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (lf 1333096278779019272) (lf 175926223028284) (lf 8255266859)) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (lf 11142112669538808283150) (lf 59928551661581) (lf 8389566517)) (node (node (lf 119307280507029) (lf 1638472) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 12618104422856248573974) (lf 14093884496544902529118))) (node (node (node (lf 40134925950983) (lf 3522841) (lf 40134925950983) (lf 40134925950983)) (lf 8191210140077751713934) (lf 68723570810925) (lf 193520556818524)) (node (node (lf 86321394720907) (lf 3547567) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 55531042054213) (lf 68727060930637)) (node (node (lf 29138736029701) (lf 3285391) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 1958031) (lf 140204310192311)) (node (lf 50031738740763) (lf 12819292327) (lf 1008925627905638600) (lf 141304359002353)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 51131384569869) (lf 4362543145) (lf 53332555767837)) (node (node (lf 92919001325701) (lf 3260711) (lf 92919001325701) (lf 92919001325701)) (lf 1026919682362613892) (lf 69823216672799) (lf 7315693605)) (node (node (lf 1171471) (lf 3342667) (lf 1171471) (lf 1171471)) (lf 33538124849165) (lf 56629748359175) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 3408249) (lf 47832447000599) (lf 47832447000599)) (lf 8855234388183685070992) (lf 185823505596500) (lf 140204713140459))) (node (node (node (lf 13221798021) (lf 3358987) (lf 13221798021) (lf 13221798021)) (lf 1302559) (lf 8254890043) (lf 121510330736797)) (node (node (lf 2885902347) (lf 3359023) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 140200551833775) (lf 16577847527)) (node (node (lf 9731956871) (lf 3211615) (lf 9731956871) (lf 9731956871)) (lf 96768634470540) (lf 50032947060747) (lf 202317723713644)) (node (node (lf 963870386419851398) (lf 3359103) (lf 963870386419851398) (lf 963870386419851398)) (lf 4094074901) (lf 14832803989) (lf 1153060609606975708))) (node (node (node (lf 13355786375) (lf 3277077) (lf 13355786375) (lf 13355786375)) (lf 122606218076311) (lf 35738222026781) (lf 123710025162911)) (node (node (lf 24740957888523) (lf 3326269) (lf 24740957888523) (lf 24740957888523)) (lf 92919941079177) (lf 141300197744825) (lf 16040943787)) (node (node (lf 149534722342924) (lf 3309923) (lf 149534722342924) (lf 149534722342924)) (lf 11142328850567594819598) (lf 12249124496039062568972) (lf 139104664461493)) (node (node (lf 119307280490633) (lf 2064508) (lf 119307280490633) (lf 119307280490633)) (lf 7986421815) (lf 14564384919) (lf 14093884494345342271550))) (node (node (node (lf 22541666164741) (lf 3293467) (lf 22541666164741) (lf 22541666164741)) (lf 55528357437477) (lf 95509714816837451367415836) (lf 141302345490653)) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (lf 10994736881380184383498) (lf 55531042021381) (lf 68726792429613)) (node (node (lf 10182981059645284720644) (lf 3457393) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 97318524526737) (lf 1974477) (lf 25233899636)) (node (lf 10404369013426366930954) (lf 16577388695) (lf 6376087627) (lf 141304358772929)))) (node (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (lf 10478164998020038606860) (lf 106115288719529) (lf 68725718556749)) (node (node (lf 110511187435657) (lf 3408169) (lf 110511187435657) (lf 110511187435657)) (lf 25841275035655) (lf 106115691405471) (lf 13134604257418382180388)) (node (node (lf 25839664226311) (lf 3162451) (lf 25839664226311) (lf 25839664226311)) (lf 11068532865973856059428) (lf 1468229559387742214) (lf 17114734831)) (node (node (lf 10256632915856673923078) (lf 3506553) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 483383) (lf 6241820741) (lf 139654822969530))) (node (node (node (lf 1543577607) (lf 3211535) (lf 1543577607) (lf 1543577607)) (lf 52228882915343) (lf 3959775259) (lf 1008927826794610844)) (node (node (lf 9597722763) (lf 3195187) (lf 9597722763) (lf 9597722763)) (lf 1035927981128999046) (lf 9371810785588751548574) (lf 1108016365720617126)) (node (node (lf 96217938911371) (lf 3342687) (lf 96217938911371) (lf 96217938911371)) (lf 34637770743847) (lf 15772262603) (lf 24696987756)) (node (node (lf 31337759285257) (lf 1179664) (lf 31337759285257) (lf 31337759285257)) (lf 7852171285) (lf 9003002018649834291348) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3211543) (lf 11208417415) (lf 11208417415)) (lf 105014031999119) (lf 68723570860061) (lf 17114587351)) (node (node (lf 42332338626565) (lf 3326271) (lf 42332338626565) (lf 42332338626565)) (lf 101716705222821) (lf 1153027620231119024) (lf 62129722712141)) (node (node (lf 9731940489) (lf 3424615) (lf 9731940489) (lf 9731940489)) (lf 131403384971431) (lf 121509793800333) (lf 2023543)) (node (lf 7969822186296669536392) (lf 3691307031) (lf 14430036119) (lf 141304358985919))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 40133852274697) (lf 40133852274697)) (lf 99517413531813) (lf 69823350956091) (lf 17248821469)) (node (node (lf 95118293082253) (lf 3293511) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 125907840344261) (lf 1957999)) (node (node (lf 117108525703317) (lf 3178869) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 1646737) (lf 25233899576)) (node (lf 102814874558603) (lf 35737953558553) (lf 6107521051) (lf 141303419248833))))) (node (node (node (node (node (lf 141837671120900) (lf 1157564758318907584) (lf 141837671120900) (lf 141837671120900)) (lf 1286173) (lf 35737953542185) (lf 68725987057755)) (node (node (lf 84122371432583) (lf 3522847) (lf 84122371432583) (lf 84122371432583)) (lf 125905424130181) (lf 69823350956079) (lf 1892581)) (node (node (lf 112711552835717) (lf 3490121) (lf 112711552835717) (lf 112711552835717)) (lf 129205167055019) (lf 125907840311429) (lf 69826572574767)) (node (node (lf 117110136283269) (lf 3162487) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833321) (lf 16174915785) (lf 69827377979451))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 121506572230797) (lf 101716973658265) (lf 123709890928845)) (node (node (lf 1006739467) (lf 3260715) (lf 1006739467) (lf 1006739467)) (lf 10847144912193109417990) (lf 106115691307167) (lf 7986864231)) (node (node (lf 9961448974183116652550) (lf 3342675) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 97318390292645) (lf 1477220814650114056) (lf 16040943791)) (node (node (lf 118208171548823) (lf 3277179) (lf 118208171548823) (lf 118208171548823)) (lf 12483739828) (lf 7852433429) (lf 68726792364093))) (node (node (node (lf 4764852231) (lf 3408145) (lf 4764852231) (lf 4764852231)) (lf 10551816850382935736334) (lf 12819325083) (lf 69825498701911)) (node (node (lf 11476885643) (lf 3424567) (lf 11476885643) (lf 11476885643)) (lf 10920724715757726105608) (lf 1441187619047702584) (lf 7449960523)) (node (node (lf 11745222791) (lf 3490145) (lf 11745222791) (lf 11745222791)) (lf 61027123585063) (lf 59929625469003) (lf 2007157)) (node (node (lf 1261038683667202056) (lf 1409068) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 16443154597) (lf 7986667591) (lf 69826975227967))) (node (node (node (lf 40133315338247) (lf 3424537) (lf 40133315338247) (lf 40133315338247)) (lf 999903581552459926) (lf 68723839311917) (lf 193520556818524)) (node (node (lf 42334217674757) (lf 3473729) (lf 42334217674757) (lf 42334217674757)) (lf 828759099802173576) (lf 46734412161093) (lf 68727060930661)) (node (node (lf 15944596496389) (lf 3244397) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651750) (lf 1630351) (lf 7986667575)) (node (lf 32437673631771) (lf 12416639143) (lf 123709622493337) (lf 9445881521099197104318)))) (node (node (node (node (lf 9262121092) (lf 3195139) (lf 9262121092) (lf 9262121092)) (lf 33537050976269) (lf 3825639465) (lf 68725718605853)) (node (node (lf 110512261111943) (lf 3326245) (lf 110512261111943) (lf 110512261111943)) (lf 810742502202318980) (lf 69823216705567) (lf 1876069)) (node (node (lf 7527046286980976582794) (lf 3244363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1417261) (lf 1630279) (lf 13503584176538450182190)) (node (node (lf 17044108140551) (lf 3277175) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607913) (lf 712789) (lf 13946306041455445885018))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (lf 120956816408716) (lf 4228358203) (lf 123709890863261)) (node (node (lf 1812062219) (lf 3457325) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 140200551866543) (lf 7986798631)) (node (node (lf 9731956875) (lf 3195229) (lf 9731956875) (lf 9731956875)) (lf 792728653582860428) (lf 13490495625) (lf 17114718383)) (node (node (lf 118208171532423) (lf 3416479) (lf 118208171532423) (lf 118208171532423)) (lf 3825639445) (lf 14564368533) (lf 14020088509751603462204))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (lf 10551960982613777367054) (lf 16845856923) (lf 69825364418591)) (node (node (lf 15944059559947) (lf 3178813) (lf 15944059559947) (lf 15944059559947)) (lf 1333096278779002888) (lf 175926223028280) (lf 7181262891)) (node (node (lf 1224988445433233416) (lf 3195235) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11142328850567594852390) (lf 59929625468941) (lf 7852564565)) (node (node (lf 101715094462601) (lf 1671244) (lf 101715094462601) (lf 101715094462601)) (lf 4228325431) (lf 14967054551) (lf 14093884496544902529086))) (node (node (node (lf 13745036271621) (lf 3195163) (lf 13745036271621) (lf 13745036271621)) (lf 1351717) (lf 68723570810909) (lf 23623114846)) (node (node (lf 95117487743115) (lf 3178821) (lf 95117487743115) (lf 95117487743115)) (lf 25841543503883) (lf 46734143692805) (lf 68727060930605)) (node (node (lf 29139004465157) (lf 3375473) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959233624260750) (lf 1071978770662473870) (lf 139654554501334)) (node (lf 50031738707979) (lf 12819292311) (lf 6376104027) (lf 141304359002337)))) (node (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (lf 10478020865789331144716) (lf 4362543129) (lf 68725987057741)) (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (lf 1026919682631049348) (lf 69823216607263) (lf 7852564549)) (node (node (lf 17043571204107) (lf 3391821) (lf 17043571204107) (lf 17043571204107)) (lf 59927477723173) (lf 56630687883271) (lf 140203907735783)) (node (node (lf 30238650327047) (lf 3424633) (lf 30238650327047) (lf 30238650327047)) (lf 8855301943827497287824) (lf 1761493) (lf 140204713140411))) (node (node (node (lf 7231862348606289805445) (lf 3391755) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 17044242358287) (lf 4228341803) (lf 139103053717661)) (node (node (lf 5033385995) (lf 3506479) (lf 5033385995) (lf 5033385995)) (lf 127005875364007) (lf 140200551833759) (lf 16040911015)) (node (node (lf 96217938927759) (lf 3244383) (lf 96217938927759) (lf 96217938927759)) (lf 95119165653132) (lf 58829040082955) (lf 202317723713644)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 7852236853) (lf 16443416773) (lf 140754468946140))) (node (node (node (lf 10134610055) (lf 3293461) (lf 10134610055) (lf 10134610055)) (lf 105014032031887) (lf 68723839311931) (lf 17114603743)) (node (node (lf 42334217674763) (lf 3211583) (lf 42334217674763) (lf 42334217674763)) (lf 101716705222823) (lf 141300197744817) (lf 16846250155)) (node (node (lf 149534722342920) (lf 3342691) (lf 149534722342920) (lf 149534722342920)) (lf 97318524510351) (lf 12249124504285601153036) (lf 139104664330421)) (node (node (lf 828746454143238280) (lf 2080894) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228309031) (lf 14967038151) (lf 141304358985975))) (node (node (node (lf 40133852209157) (lf 3326235) (lf 40133852209157) (lf 40133852209157)) (lf 55528894341157) (lf 1564735) (lf 17248821471)) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318601226) (lf 11953940565910847266820) (lf 59930162339885)) (node (node (lf 10182981059645553156100) (lf 3482023) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 132503030849709) (lf 1679505) (lf 206716105818168)) (node (lf 10404369013426501148682) (lf 9076653869361651826838) (lf 8255168603) (lf 141304224686305)))) (node (node (node (node (lf 4630618117) (lf 3326211) (lf 4630618117) (lf 4630618117)) (lf 85837127663780156267462668) (lf 106115288719513) (lf 51132995575837)) (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (lf 56628003282983) (lf 140200686117051) (lf 16443547813)) (node (node (lf 25840603766799) (lf 3195219) (lf 25840603766799) (lf 25840603766799)) (lf 11068532857727317475340) (lf 15503777927) (lf 140203907735727)) (node (node (lf 10256777044238889312262) (lf 3539321) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 168229171806260) (lf 7852499029) (lf 2072701))) (node (node (node (lf 2617319431) (lf 3244303) (lf 2617319431) (lf 2617319431)) (lf 34636696838159) (lf 8254873643) (lf 1135030266232406172)) (node (node (lf 10403029131) (lf 3227955) (lf 10403029131) (lf 10403029131)) (lf 1035927981531652230) (lf 9371810785588751483038) (lf 1925227)) (node (node (lf 10671480971) (lf 3375457) (lf 10671480971) (lf 10671480971)) (lf 25841409253391) (lf 13758980235) (lf 17248952559)) (node (node (lf 1261021641035644936) (lf 1245208) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416622757) (lf 1761367) (lf 69827243728991))) (node (node (node (lf 7305658333200028598407) (lf 3277079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 122606218043535) (lf 35738221977645) (lf 14967038111)) (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (lf 97318121808009) (lf 140750441922744) (lf 62129722712109)) (node (node (lf 11879456909) (lf 3539303) (lf 11879456909) (lf 11879456909)) (lf 131404458746027) (lf 990904631520952460) (lf 8523800679)) (node (lf 972878684850667656) (lf 7986405415) (lf 16577650839) (lf 141304358887647))) (node (node (node (lf 40134926016521) (lf 3522845) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 35738356211759) (lf 1153045214564942040)) (node (node (lf 112710479126669) (lf 3342663) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431499) (lf 112713432342661) (lf 69826572574827)) (node (node (lf 99516071190661) (lf 3195253) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 1974497) (lf 25233883192)) (node (lf 102815008776331) (lf 4362543159) (lf 8255135771) (lf 1157564759124345056))))))
set_option maxRecDepth 524288 in
private def p700462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275a57ec81b1276255241dc853131a20ea57dc209003608441078671123a250c2d28af9904a240c295458393a6160c4de4af7826e058a557c7ab155e1eba57ac94315e726644814af182ca2aee0668a618466270238bc3cf08f60e7a0eec9cb082e0772154c37106da0dac15482f9074d18fe140868c83bb27444e58a610c060ebc1fc801b02ca26fc573863f0f3e1c5c4e983ff03ba037c07080cf139e18cc2cc85bf15762bb457589cc95db027c2f281e095d719c44a18945104a209c4818997109625d439d873d0d822bbc003880b101e205c4068811103221444b28989118205d437d839f0b4e1a0423e87690ee92aee1078aca83bb0ffc4df8603075e0fe4104801b02ca03344e081730c6e18e442889cf0b3220340698671101622ec49f8943128a001c1cf882d104a209c01c88811206212c4ba8af11576273404f85e503ba2bac0c689c30236091a55dc06715761cf238bc3af07fe1c5c07085758aea273a38bc01b019a27040b986370c7221444e7880d01c622ec4e3839f070e10b43a28339066a09f414086d50eb61a343d987170f3918fe4e88603075e006c4ea8aed040e037c107863f138e0ffc5798671128225144a38823104e20a44d6897511d228a457a839f117622fc406881510a226940ba85910b4e1ebc3d586c30f261f0c39d4af58e7611dc37e842d08f611e423e89c31392275c1b8866302921f9c1b586d70f352bce2ba89d295db27444ea89bf0c060ebc1fc801b02ca27040b98851101a22ec57686350b3219c44a28947104e20a442588e907fe0e7c22b84cd15e311dc23d847d1386275c0d3866104d6075c08a806102ad2bbe0338529008e055a576c3af003605cc428880d1176202c4e089d113aa26fc30183f902ca03344e780d3000e00e457683ff13860e7c23d867108ae29ba576caeb0b5218ea575c1e1012a003c0fc822895d30fcc0da4ae7939610544e24ae58d021c3a571c15715c329dc3364a93952605d256fcabf10892b061cf88211189279e5468174808301041654839800e20e44d0880a923b05d4428880d1016216c45d891d000e0e7c23d89e71582133256dc9b711c1279e23d8adb13ce165256ec5c5033d2b6e324819904952b3e0958acf05d12b663388ad7946e1ce256aca370ce12b4e41389750e7929864e5841714c12b4617e89c894c326f44df816513960fe420a8a2d138a026c0f085a90baa1662517c087145d29465668a50826304c4007408981122982567c27f001d2b362d4859895972a742664ac99052251c33847e58fca1f9c35a89e4958f22d44db896e958b0dfc1c889c913a61c1c39a4ac3933a21ae4a4886a90eb24ec43a4ac191c22afe4db8880954307d45508594957b271415489c8957715342954ab9853a0d32409c813000d2ade38f8744898f29242634ab580fa15ee2bd89cc9567127c25283a694070d4c501834c956309f419c4aaf8d861e4a556c7130e321a3253cca790cdd21de41088769557064412783cf03892aa64678474954f26344904aa594ae19c2551c6490cd92a2e54581768e231c5c3884aa1924226344384a9f899e2a765278670953719b454cca4f099d2a5e4a488e8952b22ec1cf4a9390aa2a464fb8006910b20a44424a8f8902065c1274a8d8b2a21444d0891c95170e7c42889a111752a2638d87150d192a1e04f89c4950b29242664a8389a22a06525873c94ff1334524815694fb177c2ec826694f719c453cc15714ef251453ac977109529ce0ab8a7189a22926524884a94df252c2668a6d905623aa535c069053a0714534c2cd10d222864bb88a094cf296c3384a65901a24742ca4a3994721ce2388c7110d191c76320871d13a5298e4db88b494c3024c0074a5f90e2263445f4a5d8b2e18ea52dca370e7929664bb897494af071452189428e3b192c4eb871d0fcd295638e89d294a70ef43d74a5183b6078402881b4949f23a4526c949128d292e4ba8a4992ee239a523c1c5148b2394521c99910cd082610489c103c60594066822894830b34452c82b114926d64db89b4947f178c0ed4a3d935e26b251dc73d1473199c51bc97512ee251251ac7e513ad28ce320813904d128c62d485cf0b3128be048800e945b0fe420a81d71457026c4e24a2988d21332513c27f0671289607c80fb138e1bc44e7432f865e271a25ac6fd02760daa0dcc1b90a5512be25784b4944718a42cc4a2188ca285c13d88bb1342222250fc18d02ca06e450ec1d7137d12d625a83a69437059c0b589f8943313ac27389f9800e27e42ca4a1788c211541cf412d826604b40074a1585e604841a9472b8e4a1cac3464a138e921dfa43dc32110f622be4bb88ae895312a44e44a118cd2283e2ac8a0d9282282e4d78916936721f44a489b294130bac1904a0792aa1a12502c61b13de27ac48e89a112f9280e35582a494031a4434c832493ff001c40e881a93fb19c430c89fb8aee273a4fcc92313ef25b440b49f5883a108c1d349f38e2a272243cc9af10f127c644089b7127d27be30486150b2927b630d867093d7167c3a849e981de0bec19949e788f619140f6824b049a010c0cf49e587ea069c3b949e38b760f243ad42ad938a0ab44e449e1938a271c14083388ac315842af4357866e0ce41ab830c93bf1bc439e49dd8ade15dc2a049db8efe1dd41ea876893b314ac29180410a39) (ReplayFast.packedGroup 6 0x26b45b6c7ad0f5e1e1c3c2874b0e9a231256ec0bd15b9189e313859884c72dac02e8262918b23141cf4b6b84c609a42ed81b29103185c3364867874e111426d482d823e192c53c482585f2126c1b34209927e250c41688251102219c1248209037d2da602780c5001d2d9e17382e300560a5a5b2c415099d2d8e20a891c96c32b840ac46b9883e1ae25afc477090a2d7613189c2904f0564425882711ce2cb25adc02702152d6623b8b4496af04f40ff84ad04d12d5613e83ca96172c2c4e444e189c627d424f84e096a7071c436c82b10d92d460f381e5160d2d3e0c98b38930f26844c34b4d92461652132c26513852d2e13389c2969312245144a87950e26fa40cc19303891c56379881885fb1c5417e4a7194e205625a3c26f059d2d16542815896871c6c0ac4b418c1e07a410e43f187e21af248cc91912ee26c252fc7830f0a2ac2483c829120d0da61cf8a5f03ed0bf617e83688b17162c4de4b3f8de62cf627485589677105c48e4b398b2a248c4b6818f102e001a59bc1e903ca286259ac4e9166714ac2ac8b31941624021b6c25f04c20db2597c4e3084a2acc27047b58f6a2752596c41509a12cae1b689c89017202c0034b2989d214aa593c00b001a0282259c9c9095a12ca592c82510ce071a591c4e113951c6e415884e8c7f0e1c1b487150e3618fc1984b218132023c0074b1f87420e941f282a906192c761b489c886df0dbc4e448198e921eba3f4c8190fd12c6e0d08b198b2a21744d1891e95fb1a1457e80069133121c48e481d878e0a5240dc81d0a4a206c27580069043208444c4b17873e068445e89a310b92c563e987d50f061e14589c7610ebe2ac2585c2f906c9247648e815895db121412646af8eee1abc1534aeb920a266a1bbc37713a52b7e153839f1126268c45e41db83b607840288add804e003a56dc3f9082a105c4e289bf03c202560458095001d2ade0ed89be956316543428adb12452a5e0338073000d1f9e32d87e6944f1f9c4eb495388d2134248ec84d152e133a481c0cd01c60ce619c89c690b71ac429448538df211b4192483b8536124c1aa481585da12341a9481185de0d4a406c9c509c6138424e89f48fd3254c342471792a21a1235cc425074d141e24e81fb04cd10ee14c86bc86d7127426f43338c661662107c64b091209320eec08d012e003a0ebc17702e7207442b409b9396105c04d409f8a3a001c47c89a3101d026e04f8b0b13a2272c04d81dd075e0fe4104801b02ca26fc58b89d30666270c0b98211041e033c56581e103ae0f3c2ea891d0463166c2cc417393860ebc104801b02ca03344e0817310a2214c406881510b622ec468871706d610ec00280a501a22b74440882d11c224fc4b784cd0ce208c458a84750f4e1cf221dc36b075e006c0b98851101a22ec38b880b041220ec56f8007007a2c4c123436b814e053456f433381362c5c04f8b0b03ba006c0b280cd0466270406f8211041e033c35c89c702ca0fe44df89cb13a627441d7841507fe27143388941128625144a38823104a209c41489ad132e212c4ba88e902ae133440889c90a0e163c2cd85a706660e7c4608819102e001c03387e8866710544e289c706e211dc1ff83af08fa10ec4eb87ab144e240c406882f0666003c01c8aeb01090cce1b882fb027a0ccc1b582810e55240e4c389fa8a0f272c20a89c507fe05944e783af02ea214440681490a0d20462438479073e22ec45e880d102221444c481750b1e169c4fd46b9813603340b281dd013e08cc4e080df138e033c107821113a22c2c4e7801b029a19c44a188251206272c1d789d1153a13341e78ab7139610544e289c9079e04540b283f9137e08d41d78507101a21440ba859b0b4a1ae41cf88bd102220f409480470a4a1fa64e68aed0b311ae61b8847708fa275c3978ab10551141e1b88477101622ec003839f007211f44eb86630e5e1fa4154836b06da09f417d82fd0d72003c3468507006d2c5e5858574962b10b41024add848e09341e98adc9627220441688e11623133422983ff073d2c3e03f8156918b23142ca8821124d027e4e589d103ba026c5858417013d2bee460839e95cf001c094880f134620f255bc11d08f22c1a272c37d156d027e03089cf13960ebc4df84e5138610544e2808b013e02544e6800f014a2b7c108820f15960f3c57d4adf875e082400d817310762144573880d07a60f3c40580070236055c56f824695cf0ebc00d80df02e62144406880b1176001c38b839f0236114c53f483b803603ac41d817289cb26fc0b280cd15ce022c04a800f159e270410889bf01160254007809f139a01843388943104a240c29584e50a7e157a586caf310912c2e04d81dd019a03845804b098fd2275a583c9f7073d026e4e58417013504c60ff8450825704ac09848879056221a40fc0071042207a394c72913ad2c1640888f8896712cc1d34b03873e1a144608adb92da254a45acadb11692416413890492d720644b54af18972198c13549f7800e27dc4604ae986d627221fac3f503652b3e0fc822a8137077404d89ca93f72c0c39d409b937a10544e289fb02ca0fe44df8acf013603340f081d70baa2bc407489c7070a058c173805715d12b3e04d80cd0466075c4e081a301d2271c1c28acf02c52c0e3ba86a713b52c060b28a6095ff0dec57b47e38fc6)) (q (ReplayFast.packedGroup 6 0x2702077c9c701de26f2113c2271381057e0af89bc8447088c4e040f7938203dc4de40ed938203b44de40f3939e03cc4e047418e82274a2bec9cd0afa26f22bcc9d10af227322b8c9cf0ae227322c2c9cf13a216144e6480993fa26f22bdc57b13a515d62ba89d28aff274c2bf89d08b17274c2c589d08e871d0c4e947db8fb6275a3eec7dd13ad19de33b89d08e7f1cfc4e9467b8cf627423ecc7d913ad1f7e3ef89d68fdf275c4e887ef13a91fc64e589d70fe227523f6c9d313ae1fb44ea47f993a627543fc89ca8fe7274c4eb87f313951fde4e989d10fee27523fdc9cb13aa1fec4e847fd939627443fe89d28feb272c4e887f513ad1dbe3de876e8eb31e7c3ac47318f3e1cc4261866510110a3e160830f051d0a5e187829682270c3c103814b0a86044a085c2070a86052c085412d939204b44de410f840e0c3c2a1814b021d289651289bc8e57275c39589c885230b04187829086cf0d9c4e4479b8f3e1e6a4eec9dd13791e763de879c8fd71fac4eb4203840e080a100c235040e0802116c22d138108a611489c0845708ac4e0422f845e2702183c30713910c2e187830a86030c044e3436195a2271a1afc36113910c9e19389c686770d7c4e443038606271a17dc9c705f62722182c30513910c2618489c885ff0bfc4e3430d86760c323dcc7b913a91ece3d989d486bb0d744e4435b86b62722169c2d313890b5616a89c485b70b6c4e242ab93920aac4e242bd85820af2168c2d113890ae615c89c885670acc4e242bf86760afa15bc2b713910ac615889c4855f0abc4e242b5856a272215dc33b05820aea16cc2d913890b5e16b89c489830cec11a87bd098106d611a81b4836706dc0d944af93ae12bc4e4442b858206dc21542f993920be44e344a5939612944eb425b84b6270a269c4d3139512f626187bd046a12f224fc9cb093e275a1b1c36313910d661ac89c88937272424d89ca8943272c25089c8897f0cec11a87bd098612fa130c2611385097612e89c284af095c4e144d789ae272a26ac4d5139512ee19d84c30f7a12ea25cc9d7138612e44e444b193ae12c44e144ad938612b44e444ab9396270c25589d68953272c25489d6894f272c4e184a71391128e4e584a3138512764e5849d138516064e88581137913f64e784fd139913ee4e784fb1399141628289ce8a0314044e644ff939e13fc4e645038a062732285c5430a42142a297c52f13991ffe3cf86650f7a1cc43ff48078e6219943de84c3100d12d64de84b513910ba617489c483c307844df41df83be26fa26dc4db139514c629889cc86af0d5c4e343318662271a19bc337138d1eee3dd89d48f6f1edc4ea4335866a271a271c4e31395137e26f89ca89bb13744e540a3836e148416080a28b1b199439885210a86052c2c6408f939a023c4e2415d82ba26f204bc9cd012e26fa0e8c1d1137d02764e689bd013a26fa048c9bd012226fa04cc9cd0132271216fc2df1389288e54389cc8127271404989bc82c305844de439586761cc40a582c1061e0e521c9c2c109860cec187873107250a56160829485270b0418782928a83150c2a0453f8a7e273a050c14b0a420b0405041b1836e08d40d84111861e081c2a18110821b0c3c2a1814b0219058e0b189bc84d309a44e1426d84da270a135c26b1385062e103818a831306dc0c4450d8a4214320d7c1af1385069e4e181a7137d0ca619489c6865b0cb44e34103938e040c4e040fd81fa2702080c9cf137a04044e34385938e27141c289bc86e327244e3837113890e2e4e389cb0716274a1c4c9cb137a0e244e34373938e272c1b989c8820f271c08389ce81f326f407c89c686eb271c4de837513910e5e19d82c102961cc42618396820b273c08289c08aef273c2bb89bc8ae7273c2b989d081eb273c07a89c681f7273c07d89bc8b13273c4e885891379161e4e989cd0b0e273a31cc639138115762ae89ce8c53274431489d48c6f275431b89c08c6327044ea863113a127a64ea8a2313a119e633c89d08c6b273c31a89c08c67273c31989d48ceb19d44e8467d8cfa27422adc55b139d18b64e789d10c5a275231ec2070a86199431e462f939e270431789d08c771e7c33285430c75197632e89d68ca7275c32989d08cc3275c33089c28ce719cc4e8465f8cbe270a331c9d70cc6270a12fc25f1385196e4e889d70cb6270a32cc9d10cb2270a32ac9c30caa2742402c9c9137a27a44e347458e8a274a401c79f0cca130c39887bd100920063cf84c30f7a1cc440047278f3e1ef4261866510050e064e489cb0702274a1bcc37913950dfe4e589bd06fe27221c7c9cb13a60e3c4e2439193a626f41c889ca84671c9c396868c81fb26f407e89c683b305ec1d186370eae08b411985bd017e14040ee800f040a068c0ec4b91882e19c45c7c77d171b250c4cbc999132d2e2e37786f10c73275431c89ce9713192c3374b8782b2055403d811f06f1099e13381df04d6030c0ee4379938a0de44e44b858bce178c2cc45eb8bd626fa5c1c7970d72137a5c0c07d02b12dfe1dc817496fb109c0bd81e0909b1d2c3a48b12906b045c41a4829909a0b3441488a296f7071c561877e906b033c0f2814f017621144db883496f30a7c14e8afc905720ac45c4b7782ca2dd60ec89be96e71cec5b8c15516df25e44d6c9491099208e39a89711046) (ReplayFast.packedGroup 6 0x2e9e0a48b2a974315d43458ba0974b018459d8a2297431c4c3f685830fee0ea45d088170af52e861d18ba0909f1c4c2c187f715fe2c2c5c580610f72180c42788ed1747252c338484f91d6213c267815907f2038c4e34af78d161c4c57b87ec92472e540718922974309f4593833101820c325cfca61017e08b25cec1f904592e6e0b281c683b317a40ec47138e262e664fe8744970b1d1c3bd4b1193a219fa4a3ca7502a9248e4bb884b02b1230613e8b84902f121c5ca80e312ee212c0aa815902322a5c40b896d1182248c58888e91292251c33786710c8e190c30885948e270e8c3a282070e262e4a5cbc6370b312e5647389450cde19c432386430c221654492893b11862c4423e8483073d2c4658884ce97271d545624b8b87860f1c1714b878c0619aa076c0ed01ee003a5c2c36106612e0e1e183c705c12df613e833096d712142664b67884e2d6e0bd8a1c95332a6433747118e221d125abc5af14c12d563018a60965f07e41344b2784fa0ce2590c417163f19c4527ca4f09a1275620b89d496170b941df82e695ff0f041e282e2942f0ab417149758f3a1ee24b3c27d05d125463428967131a254248bc75f0fa91e564a08945135e25dc48b89750f2927de4fb8a168f2b1b7439986c70aad157610182628ab70e8c1e183bf06620ce4060879507420d8457882e5004e150c0078055009e2bdc3dc855b0d4616c4285855c8ab7274c34686bd0ab61dc42ec85410add2bde1d1879c95e30ab4155868d001e00c43514ad181f2022400782ab05c91e563f687b30f2a0c342724acf819a058a562c79d0f652ab60b283ca917b268c45e839e95130a0c155800e93af293433749d5953a132a4e6c28505d127263f684e48b770f242dd81889383033407180df0c7208ba4dfcb2309c6126c4fa4233846627220ecc9cd138226fc0ec89d493972e2c4e049c3970e272a133c9cd137e099c4e149d1937e2e144e849c59396275c4ea8b83137d20764e089bf16fa2712160c2c11039274e4e98a891391150e4e68b211389141e4e089cb0a0e270a103caad13a5052e103814b0a862d6a388c9d70e22274a0edc1db137d06de0db8b6b1385098e0db8263138512ce25989c2938f27145aa89c6826304c44e148259392272c41289c6956b2c2c4e3463f93a627244e2863f138d13864e589d709c22712528c9c7163e27123f3c9c313a21f9c4eb486790ce272a17ec9d3138e0bf44e4436d93860db44e44a2f93922d5c4e1480d939620344e141dd939a07744df430f861e2d9c4e2436b93960dac4e146b9937e1ae44e54095937e02544e249cf9396275c59789be8c4f273c31389d08a430b04290814b164d08d64df823514a10aa64e389c9055227124dec9d713922bc44e14089937a02244e24665937a28bc4df44c393862b3c4e0409b8cca130c04d47e593ae26fc3f289c287eb06dc1fa44e593a627244eb84e513892ace4e289c9137a2bfc4e14a87937a272457b89c294fb272c56289bc8667273c19989d4825726f409589c294bb2ad44e94a5593962acc4eb4a3f94fa270a519c9bf147e2742516c9bd1466270a3cfc6650a861e7c52e4a2b937e28b44de472d8e5a2722391c72313ad1c964e4872513ad27ce4f989d28e271c4c4e947998f3227523f0c7e113ad1e564ea879513ad089611289c0830b06144e0476b8ed6275a3ebc7d713ad07ee4e081fb13851d4e3a989d48eab1d544ea47b18f622752128c2511385095612a89c284a7094c4e1436586ca27223b6c76d13ad06b60d689c28eaf1d5c4ea4205846a08120c0c181137d05e64df8179138105f64df817d138105ee4e0817b137d060e0c189be82ff05fc4df41ab835626fa4f2c9bf13ca270a0d1c9bf0346270a0e4c1c9137d06964df81a5138510864e28421137d1cbe4e4872f13ad1e5e4eb879713a912de4eb84b71385107e4e5841f137d10a64df89cb08522712212c9bf084a272a213c9bf084e27120e7c1cf137d072e0e589be83a7074c4df428d851a271a140c9c705022712143c28713890a2e14589c6850b0a144e242898512271a16ec2dd13890b8e17189c485cb0b944e242e185c2271213ec9c504fa271a13fc9c704fe2712173c2e713890a0e14189c48847271421189ca883b272c20e89c493eb27144fa89ca8f7b26fc51589bc8abf157c4e741a9835226fa046c9cd011a26fa045c9bf01162712043c9bf010e26f20fec1fd138107fe0ff89c283f327040fc89c284b309644e145618ac2273a099c9c9026626f209ac135137904be09789bc828f051c4e441418282272209ec9c9027a270a0a1c9c90286270a0a2c145138504fe09f89c2826f270c4e48137137918ae4e8862b138117a64e685e9137d179e4df85e713a11dc63de87708caf274432b89d68a7b14f44e7413b939204ec4de47198e32274a4feca5513ad1c864e98721139105264e48149138504e64de813913851c7e4eb89c90e3e274a0adc15b13790dee4e489c506f626f21c1c9c713960e0c4e24377938e0ddc4e4437d9392274c1be89c4871b272c4de838d13890e1e4e389d3070e271226cc4d9139519fe33f89d083ab07544df45eb939a17ac4e841cd839a26fa296c52d139917964df85e51399178e4e885e3137d17b633285210bd904264e089cf0212271a07fc9c1139e03fc4de432b8656271a078c9c701e2))) (q (q (ReplayFast.packedGroup 6 0x63c0b48167160d30be273852a985b1d8c3be4c2b84de00da56dc64b15b530a65708158973721a45cd430f855a0b8c173830f05062da2613c9f11711242e4d0890a984b01fc0718c2382b2308653b8b88983f022c15582e6983b185c582c66d14ee055228dc6850a362c144a74c1b853e0a6c5814c198c2e19c260bc4a906cd23c64b688f0982b02fc1024b6382362d8c29d4c1380f6056221dc75d087530463c087ac981f03e40074c0d924a1652605c74d0f5d30260c881c4980f138c35c849d164530162f28598980716e426d4c0185f20cd25fcc17904512f3e2718bf90d7111161c584e316461ae424d8445023e2f3c0aa42358f3e08d25c5c1fb13e9215e5c5885697ff27d4156882497fb1a6c1674bfb8a761e0c3d44bf989362c8a5fbc879108d22ce47688b297eb0c84455884697e70a7c16646bd8d7a0d4a5f8c6550b312fb62d2802302ed2f0622d8bb985da0c82429c27110a5230e461839e96c7207c48a4ae194ee19c256dc0e315c220b2553cae1143d2a560bd8ab6943f038c0ac49ef823e29e24bbc401059923ae4d08a949177018450f480b9342202a45cc649113f14ec2ca8aa7121d22665a1894a905b047c0aa479985e214ea35ec35505e22262350cab7031616ee0ef8029156d16e624e84a3074d161e3258497023e0932159c22f045a00b42dd40cb8c06032c2c3857b0b721a8435e8487113e0ce413782b305d61e6441680611176047c5c4894b11da22e4475834d099e0a641fc82e6905b15ec30180cb0b0e16e435086bd090e227c159882d117708bc53081f913c62f943dc489f867209bc140879980fe10545b282cf11ca1dc64cc889e8d7b1fb438883390f760a0414682c08b7315ec2c382b30196180c06680c117ca1edc3f6848716c6156c2dc86a18c3215d22dcc487065603345ef86a105ca01742dc82af074d16e6243842d088a112c2dc8115023e2d72350c0611676022a2c3c6170ae91436350850c8a3f09bc19742b38196180c1988335005e033443382b305821eec3f6848716c615ea159c33510ce033419880cb0c0609f41408711090e161c3dc82070aea15ec30c80f117be0acc157884b123a0fe420b809505cd0ace30c8bdf01e2121c43383a7085a1e642dc868d0a82045408f82b30a3e1af42b7865f0ee1161e19a833104fa161c1d380cb10ce0a04388848711751c463f6871091770a0413e875b13c616b406685750af618640788bdf055e212c56d891c9097018403e842105cd161e1988281066a219c0658603085a161c3f689e3090e16e408f85750c321c660fd822c8b73219c0668155109625dc4738945099a133c1d583ff073e22ec46189a11276233c492847513de191c33745878c061edc3cc868d0e321d12065c60301961fe43dd858706620cd401782c117720cc430187f90f760cd401782c10b6f27d43fc84e28b0f180c06587f90f6e1eec2db8be50016030416083388197180c30b861b10ce0cd419c85b7176e032c18686890db2157c01a8bc08197002c06580c70abe08ac2c386a10b7214325dcc5b70c060cd443387f90f6e112459148678c2e186c08445b790ce1cfc43386d50b6e185c30d81090c062ee42228b228b6f180c3fc87bb0f6e2f9400580c101962fb419c8619050216da433cbef17e2180c30b861b178a042419c827d10cd2fc65f786170c36042419a4bef8ff21d125f6cbe5018e03c41174bb186c20aac17c833b13ea0b8c13e8281074e2ec43464beb893612841d34be993ea13725f3c54305c92f9636b844d06192f8e1b0833497c32f8413f8bd9001d2f8619c8bdf81e2040c0074bdb85562f6a5eec2f9065627d41704bdb93ea0b9a5ecc0f117912f160818bc497af1d844624bd584062d725e9c36706ca274c140832f05ca2b760278adc97a302f41b248dd91be23722dbc55f0b0e16dc2864bcf819a0cd25e6c9f5094213725dfc1df143a16bc0c5405b8556274c3468a51009e016c17383eb0d79294658e8a51177e0cac1714bcb81ea2f2617d8334978f041c5e2c27f06712f0e4fa82e285831a7c1604bc1852a0f145304b199632067a5dfc339066a09f413f828105f20d8417d83a7001e1a3455e82e716d201541f84bbb8936136a5dccbbb0619219e1408bb910ce2efc2c342b1855e0ac400783030d192efe5dd830d0db2157c2868bbd8b7229825ddc0c7045d219e1d28866977327d45dbc44b045d2ed617382e300562da25d9c18d16b52da61b38b6916552ec635a82e7175f01441fb4bad8ae61bb439c4b6380fe2d8a5d5c6b705792ea603d8ba182b22e565b7873a971724ec44644b58e0e12d257fc6430cd52bde3c287ac952f121c266492381020b3c39d889f133225ca455c9af115522661778b78909f069c5a5471383f208a22adc7130e7e156a40bc105001d156e2ba85830ab6018440b827d109d205e2c1855b00c2205c427c2e914ba109a40bc84f0ab6160c38987f701c60ea43f68061172a25dc42581550076045458583a107460a14141868d0af6205c155800f014a0c2454b8ae9101e12f44d1883d0251156e38985830fee1fb41d489231132160c38987ed04fa156c17448998e261fb43fb85830752248c13e8899164e0cc402980270182003a44cc27d0b061c4c3f68aff1716271c2adc90307f222642ad484f8e261fb457b857517420ab442784770912) (ReplayFast.packedGroup 6 0x10a426d482780fe209a679cac117ad33c6320866e99df1d8c4614ce3894e068c6714ced881e1dfa564cac9114533ae31a822e99d3069c32f826a99cf068c0074ce58cbe1662671c14316ba07ec670c6b909b5337e06d815899bb1fe46034cdb964e16e266cc18d16b9335e14082e299ab136c1fc89f5038e07ec0b2822899a72d9c1d34cd18e422e9a667c6130c0e1652666c5af0bd932f665e8a1c99971fe44064cc98ce219bc30986070c8e1652663c4a709b5212e55e884a89c31fcc2704cc58d2e268a661c9050a5133064788b4c997f29b438d8ca902aa04644ff4cbd8446099265dc2ab02862caa65cc4cd09a211f4241840b15f532de0fd83a6996b09ac2238264996703444ff4cb1844a2872657ca4d195b180c3384cab95f6222c13c4bf5823203441778bf502a932a626684d1079e11e420588c2994f001c40588f911de1474340875f13461dd2652c2f908a1328e0bd83a69943184c324892e993f045c64ec0d102a929be5c4848914dd326e2e38768993322bc4734c97894e2c8a619c1a1054e225442f40e581ca30ca64ac44b06152bfe3048afe992705ac30a822095ef181c57b4c918f0e1f4a647c1e50499183e3078af6909b1dfc426877c991b059c03b81c681ab0bbc06a832099171d2c31087ae99131d4427c8c8791e6260a642c1e51435320e2088b0b82d2071a14bcb0b052d10ee166843b0ef9320647e899098ff11ec24089939582264c3b44c7d890a2d9263dc081038a0b341ee829f0ed131e613982ce98ef1bbc39c4c758fea1382639c07f174131c648988a898df126c55a4c6d80fa14aa635cb2b12720d92634c05900ae0fda5d7c053175d319e03e8ba093171c143808a06929b01ec4a6811f1316192453c4c0d8f2e1eda602c4a909b92f5e30a86090b292f363bf8775080a2f5a5d8c07b18452b464a7866e94a3051c1558b2a946f19ac4a58887049a093c0f281e703222c1a34ec6eb04ea1a72097c135025e003a4abc66d129f28dc39d494d92ae10644a78695129a25e4451873b059a1b0435589b78e1e1c5c4b4498b823e01ec4ab8419129e29e40ab898b0d8229ec34a864510921c145218a07038e168449749af8c9619b24a7c07b129d268e2d184f893431b7c3808738933319245a6498d82b2055c06880db02362a420feca61045e05ec0fe83a69317047c4bfc73b16de055a34ec7350d3a25ca4b6c26f00660b3c1fc81e092c71d843be450d81ea041c0074035806a14324b0c5e91809257e0c1859892bb037c614495b964e0aa24acc2f913ea136a4abc4190e7a25ec4bc894990da1c6c4a442b785720adc0078289074d253e20c82cf1146253643589ad129329340e28157048219ba49dc37114a1016e1c3805a92730dcc5d8493181de2b4246fc3791799235646f88d49087237c421485991be2162447c8df111d218e46f8862925f24ec606492d927624e2495c93b1261244e49d891291fb24ec47e48f3927623ca420c93b108120ce49d883290c324ec430491192da244247dc96d11f5222e4b6888a906325b441848a792da229a44ac96d11291c5e4c68716917f263445f439f931a0e7a409c98d102524a64c6898a919b268c4664837934620da003c9a3000d249e4d1897e921b268c49748f793462432437c9a310dd23264d088c891db268447b48919342224243fc8ed10fd17364a485cc9237252448d487d929221f2490c99912411a764cc869c901f266440746d1935e1b42300c9af0c01110e4d78442817726bc05d4925936e249248fc9b7123d1b464b186d0924b258436846b392be1aca490c95d0d65247e4ad86b28d3b256434e468592ae1a12466c94f0d0923264a686848c0324b430045cd92521732463c92b0b9916564938594917f24842ca4837923e1652221c8cd08850f8e46483e2901f231c1f1439f917e0e7a05dc8370175001e40780068b6f0e1c1d1855b0b6d0afe15f82e08a8b15144924a51957a294261dcc3b0955016e006805a8e2b1bcc38a430f8d0e0c3a5e9c37d17a52eb65d6857e95a30dec5684b6381662d8a5ffc37117fd22e62fa88b8909701fc4254acf81c62b3a516c64b145923061b888c0979b0e945e64c6586ee2f6250bc37b142d2bb608f8aec9457105c5154a1589162852510c3b31441318e20a877e98c31fc44e74c5f8fe213824dfc379137d31761b98bce98b70dcc2714c598706138262bc383101926f60a489bc904b0dcc41242fd86ee0bf2402c37510092dfe0108b7e87eb177c1fa4c55894e2ba20cac1950389313e20f84a3189d213e330884e98a7050c007481781e6205a628c17d0b31313e0d283f6989b113c1174c4b81be186c61446358c6a16625d3c4a7174d3126530822f02f207e40074c4782f62982622c13f001d2c0658081c6830b16640c28a60987711dc52a824d02f630ea621c29b059930fe3cb87b4967309cc18f495590322ce40e249258c32139c27484eb0cd219143248595124a24ec4aa888d0d0a0bc429b86c706420c7c50c835108d630fa5dcc4591771310617688c2987f0a7413c45e184e20b3a0ccc199049d0a5e14b82e48a1f14a43be81c50a1e1d740c685e0987b0f941178a61088e0f041d34c3b83c608b261cc5bf0b3130de21484e2986b2c4c3be4919840a08b238ac4e90e2a24642ac4c3382ce0882329c6530b3130c60e281c70322)) (q (ReplayFast.packedGroup 6 0xdb2113c4a7026e0a2c15c822716561b542ae8269094e04dc2b48b2a844f0ae42538b2305161fc426d81371be20f9c11382bd0d1615740db8b5d145a1ae40e7830502c6003c07b80fb144a186451d455d818e3252113c3e7001a01740298b5d02c6112c18583a704061b5c11342b9894e136c09b836518aa0f9c35b82bd00ba271a113c3c3044d0a2e0a483730516315437e84a712b20d9439d897b114a0a6426d83f9059209bc19842b78ee209bc163428b92b205241b984a705f20bec670828b05720dcc3968b2b05320adc6f780cd06710ae614584a706e60be417d814905721cb459542b985720adc00780f906710a2e253837305f233841b082fb12b20524346856516560a6414583390eaa0af402e8df90aba03f26fccce1083201ec16688a3149a37de591826b19e21fea6f7c41900f637bc166475586e6129c1f384da85170bec17c828b051a0e9c15a800e8acb0d8434682fb05f225640a48373094e1bf41ae8565074e1d5419c828d001e06b44e34da787f21ae403d82ce938f15a41354755819a136c35c83e916ba2ea410180fc8acb1bf4346875505160ce406684db0d722ea407c800f138e136c59183f90d721fec2b2808100f615f22b2c0cd0dfa369c5d481010c321594338805f1296063443681c49b4f03345d080fc938f01445ae8b230fe21e741018227844e1ee24acc14906e6129c4ac89c706e6129c1b28c55157a0ab4155800f17ba1a3436988c11b4d2f761408330938f0dcc13f8331094e09fc6fb802717ba2af46fa802d05f20d841ae83a70d1a1d544e34bdd86e62f741b24df786e60ce26fac2ad06e60b926f9c06105c9275e4eb89789be31fec59149c79a5627d44e34def914626b40ac4ded89122d926f5c191031e2b7a6f4cce5034e368c50e800f044a05141324cb1812a32c26c4cda501c211546c481589bcf36940718a1f08a636260aa80731b122bea6f2c07f0a55378e5a58db70396373a6f0c07d1851377e3218647125d37762d485ec9bb70a04198835d05c937660308aa69baf119458f4c53827a314a6d1c13f1b45375620b8a9e9ba722844cd4d0f80e209cc68781529ba301944ff47bf988636523d4c7bf0f51373e5ef8228901f100c14d8763101d0f8e1f188a11885373620982ce9b9709bc19b405780ae003a620c9ff09063102136c5df04d937266e4827a988b0514622435996960d641324dc990c222326c1c4ab1b05371e28e8c810ed1371638d81569b87008c549416782ce2a426e0c45f15f536fe6238a551afd36f63cb86b89b7719c43d2877e9b732a745964db783462d2a527c417149d36d60ee8b749a3f069c5a58d1f1a2536ce03d8a7a8f371e6c3f54db1944e17643f14daf84ea0b226d6c453118536ae626879c9b5307ec1174da782620e9a6d2c067023a055a6d1c1f904c936862098b1e9987330c4a24d9f82f204aa6cec17916e9366e09581a304c906be0d7826a918b1e1c3c288c49b331e143e84d9780c229e2648c48d1921365616782cd053a34da6c9c1e7091609326c8c75f0ec60a9a6c7c07313fd10ee3b8899708753636138840f059d362e08e8d8982322a426c3c6030f6d324e4cb8d3081cb08740f281e900f6324c07289549b0b357c0aa4d838cc22c22621c403188535fe6bf84de9b03113c1014d7f981a1ae2532ca650a26202a6bec1c5031a141a6bdcc3b09bd35e667282649aef19842cc4d7592c22dd26b9c9970ef935c63a5877e92eb0a3c1d189749adf27440ef4d579aae230a6b6cb151ad71c2c5034d69831a091a6b3c1a316e935960398a909ac719bc6b0c6471699357e53a894513d91b8e17886e30641352e3848d4a9abb01fc44cc8990cdd356e13a83249ab301fc6144d5785de27fa150c8eb0542202a6aac09505560a041724d53823e2a126a8c07d14e1353e3b882cc9a9b29b42644a85950a0552143c00f012a0a1c1744d4b85e21b8c3c186d08987059455b408d811a077440b84c2951f204c547839e905320a40ab49378ca222fc49b405995d201641b34d49884a05ec1e54d4796261dda6a2c26504d6111c1014d4387f21df26a0c8a51295297e24b87d483371fa452f819b15f5297e3f48a5f15f61d8c3e84d3f84ea2de23e1c7c31a7b2bec3a687aa9a7723ac42881749a731eac3a58b4c9a6f09cc1388b068deb1d2437a87ae8cd725043354d3597ae19c2699c9430ce134c63a3877e9a5f1d8c3bc4d2d88f21332527ca4f0cdd34ae25982a89a53120c2674d2781b227fa692c2eb0669348e40b8c48988311f44614ab9963224bc6208ab896171034585487790ee2452690c4b3027a2ba268dc47d1a35347e0bd82289a3b0254007817903c1346e20488c286570cac1724d19800e27fc42e88c3033e1e1c3b087d09a2f007c0754bcb978e2f2c0074d1587fe11fc2674d13896212dc1d34bdb978e2f2c19a800f05f22f6a688c27d05c12abe3a68aae90732c9c02dcbd906722f1419a8281001e0d8417c805b074d0f860cf840307c21df2075c83901d5326e3be8c9b0a51343e1678d0d8ee22122685c00f012a09fc1744d098fe61d12683c6930a55341657d8d0387fe340624084ce99ff1344266840b07fe33f623d8afa99f71d743be4b0d8a522c340ab41b583c228742ea81b48e231a1c3884cf9957a2caa676c74d19d933de62385b89767093c5d983a699eb) (ReplayFast.packedGroup 6 0x25bc4bc882b136a2934717817b14aa16e4383864b06aa0d3c33387d301620bb417885f313fe15dc4d486170f2138be7148e2d92f229344044e2b800e20f4092494f94aa1c1c4a788089c531cf437885769c4f0d54563cac70e75389603f841507f20e442714e2386fe2f3a710c38909c5387e03f85809c1706940d18e0a8403003c10081a29c3b069c2cc4c9999320c922ecc5d90e79246e48d89789c370dd45434c0f81de303a70cc1a304a2003c07c81629c2f04dc5438b5d01de03e46734e15845e366e07680f71b35355e1768d569c2703f41174e118f5a22bc4d8478f8d861e3a707c6490cdd383605389f893e327c433649fd8c9627f2705c3a7001e10b40528b069c13180c4e58a3a9c0f17bc2ce8594835f19840d74c718d9e14ec63882f69c0b15d408b811b0af627fc06e807302b1380e3028594981b1fb46064e01973a076a6ffc71b14da05640aa8cff00ce01cc6fec117152137de2448b449b631f8c6d887729abb045407087c596e21cf216dc4a906f21372145c7070291023604686590516129c6fb428b836e0b6c04684a70ff6137c1bc83e90516002c32c841d08560e8c101814904d110760d381d313d219fa145c08d0cb2023425387fb09be0fa416d81b706f20dfc14587c5001a04f451782690d72031c03d81b30baa19fc31686f1143e10744d6836f12f21bf439b47c587d2003c0a181a304d210ac1d1820285b7023425387fb09be06dc1bc863105b61f141f48adf88560f0c3dd47c5811a129c2b2c6591bed0b6e25386b903f61592148c1790396314c5ae408d851606dc1bc837f05b6129c04684df0d720a440fd87c50acb08b40e585648f8b07ec31b8599034e15960a48b5c85230a2c0db837906fe0b6c253808d09be1ae42b282910c0618640a487b7089e09a43208d5d0ae10d666f8868485230a2c0db837906fe0b6c253808d09be107c21286b90aca052467487c50c8209ac1348a2f0346073c0e5844f0896003c3f2859912ea0d6456f85010ae20af40878687052200da3e2c28b036e0de41bf82db0aca3574336894514b21cf4079c6f10ae1023614581b706fe0de416d8565094e1fc426c808d02921f14134864119ca35742f48dfd12ae19b437f87031282252c4a280f310f21c6c52c81e102b205546f8816500ca01c45038219015e27fa6fecd5d04c51f160f187c517421cec639806112e225cc4bc8879132e29344ba86151bfa085c22c846b0cde377c461876308061df26fec1651bf725840f0497595aa1cea435c6190ce11f161ac85710eab1bc430c8a6686b31c0c37f807f06b2056450389ad12f237c22ecc87f12f50d6603f8d5d185218546ef40f380c2056453a89ad128a25e439e86f10eaa15c2046c1b709b21fc4145837f06f20b6c2b284a7011a18dc4e585990e7a069c4bd871b01e6089455b8a1d0b9e018415ac26b022a054a079c1a706b22d742e78143027a16ec007408d894e0ad404680f3045a00b40be810d027a09a45ae85db0b3103ce0fd81f904460434013802f143a069c0d28599030e0e9a046c2b5094e03cc40b81050286068c1358b5d03f6088c50e81db011a014c2e785ed0b5a176462783a707960a4c34489748bb31dbc35a868b0aba0dba15ac4a7056a08ba2b2c4a7019a037c07189c10c720ad60fd8c4914c2311c0a181a302fa0e9c1358599056a176462742db80f6106416d80cd01be038c6fd86390fe229840b281c710d2290c4358a591286267439d866f0f8a1df216dc41900f6304c6f78c2905b6159442485c50bde0f740248b1b148616862d081c69bf70334071863914c205945bd8df98e8e1eea6fbc14904d5107614c8def1382137c1f3841c9be31bac39e4d218dfe1b7c39c4c958c2a19c25a9c65904d12c5e32c867e95bf1bf40a4836e944b0f740248b16938f071442d83dd00922b7a4acc5c516351d5606f807f15fe1cec39e88990ce21bfc38186eb0c8e1854558472d8bb2177c13546d58c8219b235dc3a50746003409e83051a422eac1b246b782aa056401d812900de204c41f426d84da1dca15cc4190ac90a5e2d9875a830f1d5c0c383ca836f0a2c07d84a709b60fe40db8149052e0ae4135818d07d210742b286b90346112c1b28bab18a9159603d8159038a140e5218848883b033406f80e303f618e41d383c114c10ae614b8149036e129c26d83f901f637c414582550572033406f80e303f618e46708df714c201ec4a5836d82ca2d4a15cc64105b60ae435c4297829206dc2538df101f60a2c13489c10c820a5c67082db80f6226214bc4a7029209a45ae84db07d203ec14589c1036e37c41d1842b0346074c0e781cb19ca0a5c31b822c852f339432084a7052e1bf462a8b2b060a0af400786bb1aba140429842978c82255c63982638c3215c20dbc149094e37c426d842901f610744fa828b0aca0b6c13481b704c619041b685db001201441b2866f0dfa11344a28a590e720b9414b86f10d3e0ccc3dc42db885210744fa84a7089607fc0fd836518aa037c15582db0dfa319c0d9800f0baa17742988503046515964fa84a716ba09ac225864118aa089e37e8ad081f7129c6f8813709b62c8c3f8822713ea03ec5ae826b0573112c2b48c5481f7107421489f5026e129c15c844b03fe07ec1b284b501120aac0b1800f01f6289430c8ad8857304dc13482630ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x180c30b8c3b1afd07b61ce839b09162a84126824f03da2ae2550c48b05da0d341a986ab07360e742ba8645169a2ae44b582470e1a10cc3728320816b02d421e8aa096c309d437b831e960b0e2c0654af798420552551cc21105a160a4f3cb050b050396072857a846b125411a41bd823637f2072c0e5037a192c2c1857501c2186403f8b609387379457a866c8647038430c8b60862f13ac29540e58b0615d407081bd0c96270c60e838f01ca10a418b82e904de0b9c4e181bd0b0615d408a811f06461c8455e827d13ce0aa218bc5750b0618640de864b138619b44a5871b128228f450588ab10f203941c780e100c202540a88115023e1c845518adb0df211c4191855715ee08843d68021062d2b6e17d83308647047c30c864b0cda250451e8a0b115621e407084e10df211c42ab8af711960c8a551c26f05aa2c7417582fb0df211c41914a378236286e033815083170f140c54301860211424f3c49b074d270e2ba85830c3206f4325866d12961c6c3fc838f01c21d144168720919702e463847b38c8a19b2270c1e7177d06f607285830aea038430c81bd0af6232c1c7838109c2211c4248a7510f21dc457989450cd22a8c3228de509ce2a343d948cb8fe62e6245dc3bd04411ece273807f01c20b3c1668b7f053a2cdc10c41bd81ca160c2ba80e10c3206f433486450c9222ec1c784e1108e212443c8af30af615d4070840f0806379427384eb0b2a1ecc56081e7043122ee2ba8619037a19a4432c9fd1a111ece1d789e6837b160c2ba80e112961c6c0de84e1905a0e020dec94b0e36160c2ba80e1105a0fe43f98c0481cb160c2ba80e10c3203941fc81bd0c961fcc338894b0e36270c27141bd81ca160c2ba80e10c32138403181bd00de19a44a08879044208641d5840516a113862c183e58aea038430c8c28862f1b2c5b140e581ca15ea161c38f09c108f61b08ae881cb160c2ba80e500fa038430c886510d2290c43c8a75128622ec0a886691546046c11e864514360862072c58300fa15d40708619038e071464681690322063c5a880e50ff219c44a0894b10f21c6c18b821c81cb160c03e81c5031e06440e38169191a15d430c80e507ca19c44a0894b10f21c6c16183179176117461840e58b0601f40e38169191a07140c8818f16a215d40708619071e0e2c1c089c3023e355c4238845109229d46f788791156298c3b88af3128a0a7c0728317059d0f9603e81c5031e071c0b4816b191a186459184e308ee0f943d9864b171228dc4a28943023e045c4828997137e2a446f2898109d21d443bf47b394aa12a42a2c3bf07860cc419c87b301822f921f2c3e500fa071c0b48c8d038a06440c78b5101c2186446583a3084605646128847108a212453a8def095221e44558a630ee22bcc4a2811f053e355c0728da7062f379422c8d37062e151405d48cb94aa0e9c56d849a80d701ac61842978dae1e7202bc7b30f6e0f1c34f8296805b07840ef80bd005a015a20dc787118a22f427388cb0a5601e420d4ce38e122c52663c7210e891f863cb89f509ba1f843a24b8f971e19ba5dfc4590439253e10e8e31044122ee08b84c181a60542252c11f02ad0b0e070862305850b163cf8ddc85872d4410e4235891e230a09ac38b0fe6273a03cc07f0b0608d470f841505860b1403f806d00f222ec09a83891c5225c44bd896f115620ac4da84a50fe21bbc201840f1c8215da252c7071c6e103c6ab834f06a2123457d8a91014e331c2bb413587f20184040807f0586105445d84c102c6136c08a84771c4e1c1c52a84a50269130645d82351c3e020403f8415058601841fc84db19c6040407e80f901de2efc00784db129e38b41d184db08ee1bb43f8870709821cec0d1897b143a20ac1e2834f05d60cc2671c0cd1176387c162807f00da01e471489711156100c2078e2f1aae03fc663c6f1063d22ee03f841507f20dfc66383f900fe10541bf84db07f20184040807f082a01e403682c51c3e338c1f7837f08ee12a4250849b0c960e9c1d4813302c603340808619135e25044a58879110e100c5a882191176092a099c12d026638821f7c37f01fa0fba671c37f00c20fe47178e430de204ec39e816312e225bc4bc80cd01da22ac4da8a4d063e338c17584db08ee12a4250849b0c960e9c5ad805d163a1bf411986670fa61f5434786110c0a1b345894e4386fe03fc1f7c163150e04b40998179143a06d41f784da9c5b38b439e4e37879e0f547214e258e76186c56a4135827204bc09a8e2182fe06d25dfc3a107de2efa2f9c63514c108d603f841507f208d41bf84e2846b38dc1fc807f082a02042f98e211c4a387c030857709be138c1f7815f046a38fc52a85b9074e192c2238e09045d38fe0bd8c4703c217545cb423588ee1bc470f808100fe105416182c500da01e41fc86170e7a25c44bd896f115628f441589b51c7e39041ea82350e0e390e41d87d5069e02c43258e2a846b12ac52a817b046a311a720cd57063a0c7c22d80d7160d38fe1d883ab0f5d38f626f8c4714a938de03f8e370aed38ee25584de9c7318545a64e3787f201fc20a8e2101d2389437882c500da01e4271837f1c6a0c9418f846b0806355a71ac8ab1c6725c439e4e31875e2d422f9ce251c3e020403f8415058601b403c806107f22874271837f0712137c23b8e2912f6) (ReplayFast.packedGroup 6 0x2c340338007103e23e45eb8671128a296460a851d0d521cea586c0e10ae203640678c1d1619027e358804d013d307632586490c8a15d46128615183a19c453d852b128a250c0de85a314b2265c4c789fa984b2d340de815710922bcc4cb852b0a2b2d3449788f11522264427c85150d2e276a586c0e101b215c43248645161a185460e8528961b2d340de8b0c983b2bcc6994c158aea19c44a2894314b224144cb85230a52019c39e880b000e1a4c4778989134627ea606c84915e614a2605c383164d30262548c0586e62c8a5f7c6eb1ab52f9632d867e9783170c3538ab0977f192c3974bb39c3a09aa5bfc253172e08b23d4c99b13621ea43ba47878f0e116c7088bc084c333941308183156d2d8e4a0867096ab018444c4b2f8c2e1be42ac4b07819619c228fc2eb0a3d04fe09f8b2e960b07241144ab98ec217143ea4aab870e2f12551c41309a106160048bdf172e0612550c45f1b592a2620b84ce93fb0e3c66549e7953a2d924e1c4851aa525ae06a8bb903ed255603d8c28924f0184614487790ee14ea45cc61916a909060e2824102ad219623284cc90730024076817904551f860aa815701a6019454847838c2219b238ec1790016002433280ed036a08a41d282048e1b249c4c446f381fa0cd2236c46d16c9082610485828cd32f643324209816a105410487ed0c771224267846d91d208d65268b88841302d420a8575041208d412284cf11d2293460c42358aea08d44a58c18888b118c46142358aea02d438d8a6d01ca05540ab8b65165a034c032848108f6118c58342098aea185c05a866d12961c6c5368b65165a120423d846311862bec07281bd15c6055403281ed81a627fa072c07101ba056205ac57b0b0602d408f82090952192c23b80e5022e046c2ba846d0c2e220449f89b503da30944e184e909d608d44ff8783112e11146c887d089cb21545f6446d8b0602d408f872107022fba104c583016a047c390838117de160c05a811f07021c842ba82090dc21bcc2bd8745046b03942c1807f0aea185c05a811702361fcc325866d128a24fc4a18905136a265c4e1852919da139c27589ff140e08d43548b148413160c05a811f0e420e0408a8b2b053203942ba820903da1fcc2bd84458c2e192c3368943132e252c4528117023601fc4e184e909d627fc4468ced04f60b2a104c583016a047c1c08721022a2ba417580e5022e046c2ba80e304122f3c03d8c13108e21244558a43032e0c7c190845b1a6d082607285830aea1fcc612857a81cb160c05a811f0e420e0408b811b01ca15d424584e50c9607b43fc86171102250449f8a0b147a26d42bd844514a218ec37c8559041213ac24a848f13fe230c2368c0a8c770e045ef8838888b047c1c0857b0ff21394245857508ee13545f582090df220e413e8bdf05560b8a104cb3f022e046c2ac855709ce13ac58a89ff0d8e281c5b1875f1b3107b605a8583023e111205ac0b5070207b410487f911be18ec254871f0e221f846d8463b816a0e040f680e504121fe45e78583091618ec5c44209816a07b41c0820917d633d405a81ed0cd213963f984e48cd302d42c180e503da122c2ba864b110218ee4a5871b14ba0542245c3810aea03340718838841315d430b81ed016a0e042c184230c7613743f9864b04120184571420983da108c05a83810c7613743f9864b0aea160c2458c191296221c38d83a90cd2093c11a870d04120542386c06300de27fc17382e9014a2a22334c1ed084602d41c0863b09ba1fcc32585750b06122c60c8941147a0ea430b8191031e064c571806f05ce0ba4155827d05061be40078b6d014a116c583463b8aea160c05a848b0c2e12a43258a5d15c5122e05a838103da0394211857502f60b0c26d864b110211dc4a58887049a093c0f1818d045a2d9c55b82c5144507b605a838101ca160c2ba81ed09161fe4440894b110e18ec030807b183a0334071833505f21ae426d847709422eca31dc61715c5122e05a84458702331a0f6c3810c96219205ac5830aea02d40718b0503da15ec03e8a7a873701ec25241ed8b0615d405a80e301ca04d43258b050cd2252c38d84450ff2033432586691296221c2c381e303d708bc114816d82fa18ea05ac5830aea2a8c0b680b50af6139c0f5807f058507ae0a88af9109105b6551864913ce16fc3f985830aea180c30b8aa10f760554424859914861d5c52a857b00fa20641fc8419071e137205ac583016a29740f680b50b0615d40a88847108a212453a88ab157e298c5218945155619a43028b05169a165444a816d1582122c176824d049e0d4c1a6843303d6063c35582a5063609cc548416d8822071c1da816d07720c6c177895483db02d455187f301ca160c32289fd0b2a07b41c7874483db216403d84a51092290c3b88af303da10640e38bed0a5615ea0f6c40d038e0ee416741978802302205acaa30fe603942c18575026a0b0c4168847108a29d44558abf14c625140f6839b0c8a16540cb8ac1092202d20cbc2c3026a1fcc2ba83a910a629544e2871c816b2a8c55085750b0603943f98135105a211455f8a75128a0e6c3228b4d12d623c4531884714160b0c14d8355069a0bbc17880b511721c3412385530d02065c1e98a191a1e13da550c0e50fe615d43018617181a36fc6bf8a5502f63054116439b8cd2)) (q (ReplayFast.packedGroup 6 0x230a684c3550e1214ea362c913125e187c27385590aa61b1429d427784ee0eec6a34c378ffa0e3c61b4c2f985e24ba66bc19f023e335c53c857e99af192c2bf4cc18d62149a626c6230df21eb25dec46b06492ede2d1877496e7067c2bd49e38c0618bc376855690bb077c0f0817d02f216640d4800e8eb710a468e81df03c206a462844918ec2193c3ea443f8ec60f443be42f582fa07820cfc19f097e15ca0d8c8e714b21f720cfc707023e2dcc3ad84bf0e0e125c08f820b01a6038c24881b10e7225ec4b7871b110e20ac4da84a506aa00fc4ff8813000e22a4438885d06a60bd41ce843f087a1f3c3e982470b86067a17ac2f50d9a1f3c3e985c307be19340cf81f5048d06c6071820b0dda18c40d844918e0e125c08f89e309222a245b7c8e7158f296439d49e3958e0d4a248c2eb01c603343838b95073612424a6c85b0a52233447c851c8fbb1c1c39d47d996de054a3ebc739123615623b7c1e90c9a09323adc707172a14b608f81550026129225fc70705bb192c56842d18e7a1ba44c541b18a5a09bc01a820b019a08bc53083c5019200cc3dd87b9089e342410283a7066a030c25f81b1031216640d582d1052a1a243ce87f10fb21f7420a839706de0a6416488a30ee229344b9873d0a9e19c20d8c44f040a00341e283a70066165c0be81b105a20a54344879d12990b461c182dd05a2201c3eb87dd07ed12fe2278205001a0f141d380330ff61fbc3ce86890d160a5416e837105be0b4425f875b0b2e05f40d8876f07ed1d6e0c4859913a21d6a296c0cd066e14b4297c44b1a1114b6105853e89fb105c03e8b7a806b082c0668639006a13f45db833689fb18e427e8cc10f7113f631c8c4c81931a7c4f14035806a082c31c80cd177a081400580c9018e157c19b852d0a5e13ec27e859914c20f141d38189052a10843adc1ab03bd0f1e1e3875a977b082c31c853f819a08ba01ac20b0c72033466b80350abe14fc102822e806b082c31c80cd1a7a0cdc5de80349a7b082c31c8cd7019a08bc684c0c70409335e066820b0c7208bc1058639019a113c22587b9066e330634f89e314c131ae20484d0905f202c417808497970dc45e54c3b85021a32618c47b09022bea3b5c4af0e560aa41b8805906c20be434683a70ed610846344c178e761cf4373898a97b7101420888c2978f1d2c66089a2937326e452c873896db16fc5b64bb58db61ce25b4c9910ed12d263428b0d8e061cea4f8c27b111e1a124b2c8c916f22224684495b8db62bf249cc15711c32dbc39e48b781c215ca442c373085209f4361cbeb09b512461c1833486bf0d341aa86c905e9089e1b98334841703841058572841b21a445082ce8417036406f80cf01c20334113820d04160dc46008bcb164e0cd41d38039079a27fc12489390921092622a84611185082e106820b042a2c3412489f115d90836586835f023e092424284cd11c223a455f8a4d049a08343364249823e03842ba80df0492089c58680cd07060cd41758c5f0e0e125c1a988b7110a29345b4824c86bf038406f8227019a0dc45a4835f16921bf41248b0d01c215d406c80df019e256c08d8c250466202c244868f12ca133447088e7136a29643e987390d861bea4adc95b091213344748885149a083c5b4c20d135d256e5a4822701be0dc40668c01164e0e9c55e872b050237cc4ad4b49819a037c11380e106e22c9c2488b4914de12ba5a4c0e1019a037c113849106e2300458682a9074e045455e8d9705ce293c210495b961a29e2248c371164e2b945ed8bc7080f2fac5b4424981c22c3412485750dce186c51d424981c215d4586861b0cda251452c894b110e1c6c4a08a3d01b2033c203811f1b26055c24887390e0e262c380870513fe1fa401e89a7049207a410587930f59124607080cf01b215d45868407023e186c336894b0e36055c4438d93128228f436d895b0e0e262c38289ff0fd200f44d38249049e07a410584910f2634f24adcc3b0ae9101e0708b0d0c3619b44a58a6d044e037c203846914522d24268847707f21cbc1b88ae51769101e0708227080e256c2ba435f86be30044fa435f86e22c9c5f58ae5066a0dc41af82fb182e09fc635800e982f0dc4171495b8ffe26fa203c22701be0dc407080cd080e1cac1408ae5065e0be45e144078952089c06f837101c203342038b2715ca305c412836113ea256c5728825074e27d41b884a90ed631a45e54ae586e20aac5e5495b99ae1a32203c37112b5089e58680e10aea036406f80cf044e2b9430d8c3b0cda252c4a2871b114a29642038ae31a0e30c4405881f1112343c37f87030d09343e2ba8ae31a1e34ce03f85709a1f12a41b98157022a2cac14c8d09859a0b2c1d6827a9a0f262c6e884a495c71b9c39e44078c3619b44a58a6d08d228a4268848108f6101c4618afb13fe06f45714ae581c215d458680d9019e2b942b88ad10e061bfc03f8a790236207c6834ae581c215c40708b0d01b2037c067807f15ca046c53c4ae58aea01fc568880b102625944b4866f1296251438d8a59094a1cf43608ae50df5341e3428c718cde251452c89051a0e1cf261dc61b12ad30c608d8ae380ca2b8a113c0e10aea2c341134c25823e1cba60ec06502ad30560ab8849135a1dc44bc82cb059a1cf41d6869504f52c3607085710c9619242ba80d9019e) (ReplayFast.packedGroup 6 0x2b2a4fbc081099e23942f18a4315e607142e4852881eb0bec07a832e841b09c41064401853610045348196841b10341068b0a93af275c39e47e38f2e127c3f145e3810223944738a430ee22bcc52c81c5059e0b3439d873d00921a54360894c85af2b5c33741b180fa01fc03081b105ae10a417a4277875a09da16bc1b100fa018416b82f59cb639444e8859903c2077c0c081a5040207fc1d342d78afe01f40d8807f08420e9c4e881fb089e111c1fc82d703c635bc32c806700e6018417a89f7197e1f9c3f58b750fde1d740b2846909a2238c47288e710f2265c52c821b0eee1e8439e42f580fa01fc0d88421074e113c22383f905ae35bc32c806700e6045408c826b13fe394c383834b13161f9c26787ef11ce1b9c56941b185ae196403e807f00ce01cc2bf85e305ea0fe42148d9d197e045413484771a2606c42674cbf80fa01fc21483f905ae1964033807313ee32fc53a88e709a211a43f7841c85eb391c03e806105ea07824fbc48713ed36765a5826508ee344c2dc811513ef1c1c39d897b0e3629b40aa84cd1a2a033c4fb45e380fa2744030807d0bc619646ce8e5503960bd22f1c659034e178c6cec2651b1336746224cbf8ae6292e070815485eb01f40308e5105ea018403e8e5105ae19640338073149615fc4f4857301c2391c33f87fb0fde1c1c39d8e4d12f60ffc205871b1b1232fa525c07d13a2018403e8e5105ae077c0d283a70b3219640c08c4504d215fc6898707149535be32c807d00c21bf47278e511ade396c4e8859903be07840c081a5034631141d3800f03fe09a4525cbad1496397a5fbcbf702a9397e23b8a290939396e72882f593a20bd42cc4d6f80fa393c6b781a5074e396c72ec7fb06d5396e03e865900c2393c728857f1ade0b5c4f486fd00ce01cc39d897b14da34544e8859903c219fc0c08e4d0816382a6b7c07d00c2393c6b74e598cb216e42b6c56d04d5395e2308d889ca3069c2f181de9c9f01fc03e8421074e15b432c807d196a074c0e582d700fa01fc21486fd0cb201845ba81a71ca639547288e4e9cab335c1164e5188520fe437e8e509ca70fe432c81fb1c9e394623484d111ce29645d64e4f87f21074726c7ef0fee392e2438a2f8e76142652584ce85af196403e807f00c2052472584b3196e33a41358269034a068c1d38a2f0896003c4e88599030207841fc842905ae1bf439082330a121cec4bd8a6d12a627a43a985bc85af2ba416b836e9c9701f403f8061084e35bc03e81a700fe109c0308e471c93257c0f04e4780fa2742722c1e103be05fc6734cb7896609ac13481a5196d390e1ff8d289c83359406d8a909acb05540ac803b1ac932e638186ff08ca32e4338866f0c2a377c3e58a07099a292c6f84cb98e061bfc4a5894514da296465c8df10fd138a60bd817d096633945d94b498c96161c4a589450e3629646908b0d1be2281c5a4811b1762055c23b848900ca018c659c4291b2d2d265a480db19652ec6443871b0236055c01e824e96932ec45a4815502b20b0c01d8117184701c44ff4b498b0e12246118b891282252c4a288ab0e3629b452c81551a061334690811708a6117c57d8ac1114e06f417b8017063e1bac5a44bb18c96161c5d8866f1c52252c2448a6d151117c62f885fd04311e2e08d806302a113c63af87630ec2147447c88fd000e22f42788a070dfe1e2c3e94d7b84fa0a045f58d7a9c6305540ac806f037938a61618e291c621bbc60c85711c6f01f46cc4e31971238b61bc8c5e9c53252c38d81550236045c161815900de207c4a28a590e7a1bbc36f86eb0d0a0de439d870318bd388618f8321076609e26d3cae1105935ee11982a896ab1a143b18ac080130024006810a85872d542c38d7b0585215e13c817590ae05d26bdcb55023e161c6d3882d135a25e46bd89df0ae535ee5aa811f0b0e369c21480b5105a211453a89ad157e25144bc8e0f1c42387c32287b30cda1fc430186091af538863388d698852180c30a86130fe2137c23b8a5502f62e7c116809503c635a45ad4e1f925e1cf43758e1193161cea3d9c6070f65369e0aa8a75128a31643fa87f1070610a426d8a5513da30640848c0a96ab2d54214837916fb136c21483790942369c5f54b5588522d546a3809505f60de45be8bea9bfb0c5c4ff4dd1816a1ff25aacb55016a30da5aac37908522d5425484da96ab0de421484db06f210a42508beb1ba21bbc5e787fb0c962d546d3cc1f1b4d37465f584a106f210a460f8da71b5b01846cc4da785d20f140da4d9991c2056248cc17b173e24626cbc37909b51b0e62386c2910b0dcc214888509b62fac40e8adb0129364e1b9822f188e2fac26d86b908960cd26b5c8e102a5356e06e807102a5354e1bc8429103a1b0a6a3c37309b5335e3158598984f206c37888e1143e01fc39e8979149a309a617c07f0af1309e5c4857896e7192c44048b58aaa155c2ce84f691532a045b2481b903602d42bf481b891211b42bf424d89d6139c35e892f1a8d06663b78199185e193c126824f03ca172440d41998ede0014362864f0331161e6a9819f016a29bc6a988a90866309c2c348a99aa6192c0cf80b516e6335c03380730aea125c08f8b8912961c6c4438a6d02aa093c26780d301c6102c4ff88a911860f7468a88b506bd354e0cf857e9a8f1c246b54d3d8d8a))) (q (q (ReplayFast.packedGroup 6 0x25ec01b82c18e36292c27f428d893a0e8c0fd844f03fe0a3416086a109b217641c583731d8e3a6c4ba86ef8dfa1c1c51345d9874607ec0ff828d0d4210a416085d90c36186429e85748bb307ec06f81e303fe0a3416083a30d4210a4377853d08e2157c2ec821c8ddf0a342bd46a192c207746fd86a103be16640c082008abf1be43778574858312740fd844b1646136c214855f03c60b044b28d6308e2087443c8b629ac731843fc81b716ef1c1c4ba49658c3618543048c610ff206dc3838ba10e7601c44bd89790e3629340aa8d8b1ac50b0624e84db0852112c22781fb12ca180c30d8619066a0cc43dc8107058125960fd81ff08960a340ee855f12c2078c3388941066a0cc443c802f043208045bb428d83f6112c24e828d09b62c8c214807f12ca19c44a5871b0abe0562762c07f0ce2251448285291286265c3be85c71296229461482cd019e036404f49658c3631843fc81b70e0e31cc2afc0cd01be0cd2146c1fb089e078c24e8ead09b20a341c78eb506f2037c2af861b0c2a18243f8870717421cec568807312f6191c38d8b4d1b1605522afc0df0ce225044a588790e36086410e81551b4a05642358115023201cc549823199d208c2146c49d03f6113c756844b03fe01fc4b2855f1d8a0a32756c4df07f210a403f8ec718523ab406f8c5c9d5b01fc3388a7b1852252c4a280df114a2964756838a9d930d2439d4ec78c06186c3db428d87060dcc0fd81ff089e127426c8dcb051a186c3f887070e7631cc568897b019e0364323871b17ae369440f428d80fe19c453d894b022a1c6c1358ce902b208042cc80cd01c20a32762c061012a25942af83731b961a94761c09503ba0804760c0a1009e09aa6e5c6411d36186c74187f092cb15d41c5861901c630a2352c0271b95157e625853d872a0232146c57500fe14140c0801103c200dc2d485ad051a157c3dc853d0c3619c43468c2914ce252c35280cf0dce1b6c45289649bf707746fd4dcb80560cda350c597034e1a82411cc0707163174383867f0c060fe435c84d30e7625ec4528823019a3afc07086270b0a069c03f8b4b059e112c6e54ebf8d7207ec6f148238e0e1cec4b9899715e625ec452871b0d7210b41fc85790ae601fc4b186ed02a6310c1678823023204746fe83b311853af63fd8c5d180e0e2c1c487070cb23adc269841d04d6045439d8ebb92f61c6c75ccc2f02a53ade32c89d10ff619fc4f48631034e39442dd8579188a14846a245e78bce18a433f4eaf8f763abc26f4b438e722d0c4bd4eb58706136a747c59913a23a3a759c3a703fe025417a496b8346348a43bc47110f222ac505821f0dc603542ab887712d53ac62da859892cf10a41c189669d5f1d5c2dc4db38ce2251452c894b114a01ec20c8db31d5b1cec1a482cc94730234378870714713aae5a5826b0186080a750c22d173e3a82754c1c1038e00f40d0431386220c4c2ac4ea7834e068c5cb80ed18913a963018d7e82272af41d3410f821e002c089424d89d2093266ac38319a9379e22f8de692db00ac4b64ea386ee1d125c9cb93074d1f866ad87e09c7f109471f4d7f8fe235fa6f4c5971bd1278e4f18630978f1a5c5e34dbf8fe236fa68fc6611a3d0cae194832a9aab00346aa4e658e7a1ff2626c47118992aee0708aba901f124c40740fb86fe03ea6f9c07b1be531fe2448c7e9c5303bc7324cd1829238a23f1c7f10fc500b656e802c8d7712b435d49cf8fea273a637c38119a11e761b98c6e8d3f113c3ce418b8066062a1e3c69f078d3a86227820494a7118c5294e9f85f62ba228fc82b114a0b2c28f834e9d3b3a4439e4e9b8c82255c38386629d3306940fc8b5c9d2f09ac5748365034a2eaa74ac12b16b93a4e5d58ae88a13142439e4a2d8f02113c2248a2d0fa53a4637685769d1f060c0f04e8d82fe2872745c6ed14cd1dae13e876a92cf136c4b385b8967b1ba459e49b98e0e26e452f4bbd972e1ed2011c6f10c32119401145f188d605a4110453584e22ef20b3cac115f616542f8853502cd3a260408419103225341664a4788262a8c52385e29d0f171c3ba4e859316184c4974e838e0e2b420b5c16b038d291e20980811546064c5234bb58e022ed2740c98f13b2276c2d18b4c9987330c3374e7f831e071273ec5f70f59268e2ba873d0e761a44382898b11e623f44d189d89c8f1bbc7234e7b926e265c73cc5c30ef939de6ef8a069ceb39cc28e85c10b8e1f52739c04d008e0d525b7cb6f099939c615388210d0927c616682cf053e0ee401089f09cdf0dec1724e6d8e76148c735c90712f139a62098aa3148b29140e34e6790da25ea732c38905fe0cba731c7010e0a2c0a535c18f14d53986497898a9cbf0dd409d81629ca71bc41ba80fd0cd2058a727c37b1c9b1ef40b1412382460a74713488195ae2202723c61b14cd38ce3098b4c9b3b1bbc3768101066935be0be817b1a262eca4c9c29b053e264a655c751142324bc4c1402381d2008c2ec8220804703a4011839d0902133447188e710f222ac5058a59043a0c9419085590aae1ce40f481e50d921a6c465853b1226262a011c023075f282c719402381d215642d2802315021334268847b075e34ec2098a111c6a0c92508c02307721a6c655466b8c3219ac2d28a108cd7088443c866a997f31f405a4acb80fa303450f4a698c32) (ReplayFast.packedGroup 6 0x1d843e48ac1030b2f5c33340f9853e0a6c07c88c3158223f43be876117ae199c6ef85770afa139c4ec40f982721dfc1db83bd07760b3c0308163019a0c6c07c8c0f0202068c30c8e9503c6087a09bc0310272186c24e80311d3a25e4526813708961b5413441378c36127401881370712157c23880fb071a3a744b88a3d0f5a1e043d7874d19161bd44bc8a4d12f62294455887912e610b422881310cca061426f87ff0cce19042fb826b034e08042cc818103c216ac14682f118361e4c4d288bf0e2e0e7c3b385c10e0a2482146c321063a0334615418580621274098866508a20e2407d838d085a0fe426c8185064203a42bb418581aa1efc0f182f118360b241888273030a087c01e806d02ca34ec4b0880f16ea09543f241378c3603ec24e8031085a136c1fc84291d3a25c44bd897910f222ac51e88a5149a04dc6ce828d08e203543d68c8b0f7e1e04030845102c6078c066818500da15f2146c3350c36303c0d186d504d504de175844b16ba0a340d18163181e0334238855f064103ee24e8031026e0dfc07d84db164610a43ff86bb0cca2a1c06682c105d60be4238855f1c6a0c82160c49d074a31541b287df1756068c135428d8122073c74a41b782ca21da0c2c3250a6a087c1398a92812f08a456e8a1c8063025c0188575051a12740c280df036e10a4160832906d61fc4383873b12f625e438d8a4d02aa045467882688653186c56a855f01be1ce4383866304d204546c241b7893a0a340188185012e15d419482690c82198c0db808d1a66312a0dbc0310aea025c06f849d072a06dc4bc8a4d0cda25945914329812e12741468031030a037c2ba8115029205541ca89ad12f206dc6af8c60836f00c43ee8574830b17645a5856b16b900c604b828d093a10b40c281b7065209a45a58db7031a069c0a4813f188a00440bc8229045a2b7401884ff09e60fe40e9843b180e14c43f9850507c514c608a855f01c61cf44bd871b02a6141603f8530887706dc24e8097030a0a341948269029231140bc822d1b6e2d2c0d3813f09fe13cc1fc8011031a0454071842d09b20e543a0857b0ace01fc0a983e310922c2421d89e487c70f8c37c87c489e7136c27984de89ff10a45668d1c89e70e543a14329812e0ca424e828d030a06dc32f8c510b32166c1168a310c82185c216866309fe14141fc87db180e1ffc2bd807f09e6199c6a08c4289e7157c07187c5113a226c45186f91156282c4da89ad04e6356c2ac831f06860d042798b148f8b038c3e247db893a025c0db86170c820ca433184ff072a158455347c5859a36346ca82cf023209d40a98c1b108e14dc6a546f981c6227445188ab135a214c0a9866b9b162bea1f1c29b0ec6124c1f1456180fe15ea282cdd903c113fe21484db09be1ffc1c74329812e1904194828d030a197c6288e0904590ca624e81b70c2e0e0463784db05320fe4214857b00fe0b346a08666836f12741468097030a06dc194822d0cbe2e5a194c1b702fa33920dbc2691696069c5cb822d045e05e405e810c830b025c071828d093a18640db818515c2055408a82690c8228e433142ff8f0231320c2c097036e038c146849d030a357c0aa811504d2190417f86630e0e13fa17fc429058312746cb41b78c3212740db8cdd093a1fe426f83f905fe0e3a0dbc1b708520e3c26d41b7812e0a3424e8185830a357c23880e30abe0c9413a8273064218640ac815500ca01fc08a80b104d2207c32088f50cde19ac27b8a0e830b06dc4584097893a025c26d8b2307f210a40c285750ff2185c16082ff9d8a15ea160c28d030a15d424e809716461fe40f5849d051a0bfc5ef4185893a025c59184db051a06143ff82c10cc6378a160c49d012e2c8c0c287ff051a186c1608269093a025c26d8429030a186c08a83271ac615c2193c0e10dda1f12160c7db1d3632920dbca4d13d9061624e809709b610a41468c61036e1c1c39d897b0e36061437c850504d10616146849d074a0b045ae81a703462e5c0c28329001d0b0624e809709b60a346f18641036e3184383873b12f229341608b87045d0b060a28bde812f0a3424e838b07060dcc160832704d22d2c6db81a7012e1e5c383873b12f61c6c2828bdf172e36a2282c11502da0554280c0e10ae105b65ca8b0e812f0a34160849d064e2d2c6db816d034e09a408a838b089a0e0c62285990a0a025c4708b0e812f069c2cc8c4512c2025c28085308a0b060430d86ed0a1a141419b8561005616a40f083f91d8a15c242ec97b0e7505b62ec8bdf045205b46d445d9834e18d44b544ff8dda2202194cbdf03f90c9e320837307163a0c33142ff834605145ae42c186e60e0c1c5828d093a1144194832705fe176426c8a4b058208bc1148179001e068c6db8b5d1462013c42e42c1851a127427f8e9b04d22d2c6db8115034e003c6b1811503ba3ab40e68671006e0b044a54ead9d620782298c5670a6113fe146849d1d3609a46db8115001e13fc0708155135a25e439d873d0e0e1bb43f844ff822a158427f8d6380fe29ea525c28d093a180c117861b0c321fc4383873b12f61c6c5258269022a2d8e587857094971fc438386f98c822b422ecc28d093a114419485d90c063b1c11745d9893a0a3422882ff064e0ca41c584df06e63a6c3778269169636dc75f873b022a073c0e5800f1d5a)) (q (ReplayFast.packedGroup 6 0xb2c5b0827315f9060e484894b133e37942948b290cce139c3218b4d195623ec3ba875f0a39060607186030e3622944158153188604643a0856f0a66150435f815b09d613a46ab8b79069d056e6f28b310aa5009e013810c826f00c400886b9180e16e4083813102f6025c5308b9d004e025409b8575021a0e2a09bc53d0b1a0422098c17b16b607840d3825312c237741164107894e12ac60380970062041c4b0813100fe01cc62b838f01be1c1c568873b0c86191c4bd89790e3629340aa86711b1638e2098c3e50956129c3838ad10e762e84323897b12e6037c07080cf01b21c6c579899718ae36946f28ca70a51041e6038097094e16e425580110d72041c2cc81830eae3abc31981e107960384030802b05be04c41c58707174104c625184ab05261a245c941078062301c04b81070b72004435c81a7156e077c2dd83c9078a01843dd8603188a351413280bf018e257419b41078b72004435c826101f7173c5188eaf0b31025e00886b909be0e241c680110d7212ac2dc809703061d5c75783cb0b52078404882930d122b1207cc25d1d1a04aa04bc09702c2004435c80310b7216640d38b5b0c7a15da04bc1610b72004435c85990f76069c1e48a1c806300c43fd8c068063004435c8031012e05847288598812f1fec00886b9012d00c63fd80110d7200c45f880978c523aba018c7fb00221ae40188c5709be16e404b80cd01c622dc3168c46812f274401885790ff6004435c84df0b720ea44068379071e12ac383847718ae19fc30186310c5a27a437885bf1ca2018439b897112f625bc4558a0b0e3626d45dc85570ab2054c27384eb1b162bec5a687630bea17ec3e8403382f6025a018c0110d723ada008c49d006200cc00887fb1cba196420e826a802300c4008810701f6136401980f9093a0e8c32c8b5304d607fc22582f50d4a080207dc137020e004401887fd026203ec07c842d01be11c42af83951cca25c44558a0b147a0c8430788cb0ae6188c2ab4137820e004426c8031006612741d283a31d662d4a008c0310cb2127426f84290262041c07d803301f200c4216826b04d2056c0c681a7039e074c0e581e303fe180c313882304021664070810f08e2157c008859b0b6200dc1378325115a22c445588af10fa25c44d8821f0f5e1d3469d880f0e7a0e02098c0330062127432d87f504d609a422787e4820f00c44e7849d1646127467a81310346063408380310ffa03ec01980f9093a10b41d1865916a607fc22582f50402274474b83f900221c1c39d897112f625cc45588a5101e04dc06f84710abe0c8406a85350f7e01946ab41378e0e1cec4bd88a5185e25b41984131806200cc24e8130820f00c4019849d020e04c633b826a820f12740e784da81f700c42c04033827200c407d89d104a209640ff811501f2127409887fd0fea1fec1458231006610a406f855f026d00ce098849d01f203ec0ff825904a200c44e8823109b21ff43fa828b0ff6112c08a819d03020b045ba8c45020e00cc19742c184b22b74761802b065d08c62dd8ec303bd06762148eb483031bb407081379d761ce2098c03101f60944227811501f212741d184df08520604098819d01c204dc75e8e590fcd067601885728263127426f8429030200c4603811501f2037c29e81310abe161439e807f0fb10606018857e8263301c24e84df0852045409b853c81f700c432c8139006212745a5813102b61ff43fa828b01f6045407c818109b610a439d897b0e3622dc75c418180621ff43fa828b0ff6045407c84d90302078403088b702a626b44bc8bac830300c44e8415b89be074c33f4131893a2d2c0d38115006227a431381310afe04de19380f8826300c424e815b0cfa2c8a07dc0fb0302311207dc49d1c3a2d2a07cc031093a07ec020850704d2069c66b8e55045e072c0e6802c80832fc432a817d1ca900c624e8031008207ec07b8e9503463a9c07681eb0bb103de07b8bf8808300c42c180fb026e010403cc49d0e0e1fc43cb86630ddd010601880f9071a0e2409b80fb093a1cec4b98979132e293402087f10f2e137c1fc877d0efe1d743a38a350f6a19045c340418e7625c4455842d00820a6c56881390aee01e407486f10a6a230a020c73b12f229344b9899712f620ac452842d0582103c20188c300820d4408a866f00f308c46ef4041885a1cec4bd88a5105625cc4cb8979149a0b04201840f158226ac46188fd10c225bc4da897114160bc41778131030a067418980411a6e0b2c03c85190b26191c3c887cc80830c44020419d833a0c4401e82ca830b1d843e48184862729343ba891f0d0a1d3c6ef86670b9a2f5a188c985132e09d4342875f12421dd428b8751140a15dc2d1831282630bbc17583f90e7625cc579896f136a25ec452842d074628b4713845102621a8403c82cb0a52011c69b42c18efa1dfc16682c90ec6005c14683bb0d321af41a7803b1aad03e609b80fb093a00c42168c6109b61c1c1fc84290e7625c44bd896f12e625e443c88ab1416229441589b515e6265c52680f90efe1df43af876305820b341648017051a0eec71388c3016200ec4ff42c185d6127407d803118c21c1c19e8a2d08a204c433281390aee15f467481630c32166406686670b362cf43208ddf140e09ac1788e1881f303e41a782c909260a363bf877d0776) (ReplayFast.packedGroup 6 0x1ebc1de8dc2830b15d401880f9030a072c0ea8095144607e4162822c839703e41c780110d72072c5ad8c0283970e3c00886b9034a0e9c09884da836f07446d18094830b03e41c780970aea00c4071855f0c2e1e1c00886b9026e018404a8a23014a073c23b85b9075206140db84e7166506de32386431bbe22fc461890f036e04741518153108e21145058a631a12155a0dbca191665061630b80e30abe199c4a0894b127e282c38d89b50ab22cfc0a984eb09ce04744ff8ce31ad905fe0e581de822305540728d8a81f300c404b8575022215fc07c857a826f07840ef817b025706941d341118aea00c430b857e81f3038c2af878700fe2ccc27580f9108e22740a98c431b1a19aa07cc0e30abe01fc59984eb09d21e1c4558a0b10a6155c07c812b1296199c321811082571c6c4528153188619aa088c4e700fe191c6ef8a19118604746218d0d02a503e6071811905de14dc0a98c1b108a29d45318945069a0d443e586668187170449b4097812e160c2bb8031017f185c745409d943a05f40bc8599025619845d94097812e004435c84db013a160c01885770dda004435c838d07120dfc05f87f514fa1c1c4b8897b12de25cc43c88ab147a20ac4da8e5b0c4603a423880d51772322c29a83250c1e09cc061880f092620ec55c804313f1030e1b48d3b043d02fe00886b9012e137a050ccd71891027604b80110d72058426d40978aee025c1c484a70b0612ac383803118ee25c451e88ab0abe05842dc80110d72160430b809d01d211c430783250f5e09bc3a381b7079502762dc80110d7204c204bc581095600c42c187ff180d00c600886b90062025c3fc87f1011a1c1c05080c3026e1bc439c8979149a02740c28a1d03a616e426b80f916b605fc0b18619022202fc333864104c906160c28031012e1fe404687f10e0e04dc06186f10e7225bc4da897b105625c450588ab014200440d28ea7074e03a430c83a91772155c118824d040626944d3839f12221d8c3e782518d9614ea101c2310402080c67787ce849b02cc40842318c8617ec3e9420384021f4c32386c50af908063658790830b00c404b87f90fe2023405080c3026e1c1c378873912f229344b9899712e2282c45580110d7211dc246849303a6136c0c2838c83a700c404b87f90fe2023405080c3026e027400886b903a5061675380e90c3214d42ac88c3158206143338bb71bbd074e50e81df0b5e16642e7826b1d56367a0e5c1a7034a072c1d341cf8022338204ec7070de21ce44bc8a4d12e62bcc4bd882b114a018404e86650f7a363462180a50a5614a459484eb09ce073c24688c3158227fc6ef85131c06199a0e7ce731c561af209bc0c30142025c3fc808d0fe200c400886b90712136c23b85b9039e3a9c07e817b16b622e409b41cf88ee186409b80f902c6303c07781a31c8a28742d78ce51a8904de3838061013a19943de815d014a1cec4bd897312f2147c5798a4d0a5614a433384eb0c8e027a063c7510ee9030e2bb80a18022030c0d381a5074e257c0618137018e069400883a70346069c04b87f9011a1fc438386b90b321d5c1e581cf03c2018401582df1742028407084fb066616f20e7c011018606941d386b9034e16643ab83cb006204dc04b80c709ae1fe404687f10e0e073c4b08dcb04d20454622816d050504de0d28011074e068c0d3817b172e16645ce8c490eae003c07dc02f1a91031e06181a500220e9c35c84db018e05ec07d40c780221ae426d8477012e1fe404687f10e0e00c4063871b03a6046409b8979149a08043388ad115fe18543238b4d1aca03646c54201818e1c6c10080610a020562100c0c3034a004435c83a7034e072e4b08e48826f025c3fc808d0fba1fc2063c0970ff202343f8870710b9030e04b87f9011a1fc438380c308ee135c0e58137018e045442e81d38e3620ac0aa8353019a037c69240c78396025c06184d70b721fe404687f10e0e004435c826503a62adc0ef83c500c2351405f80c7065e037c5d041d38062072c04b87f9011a1fc400881cf8e0e080c4b080a50e762b444bd89790c86191c38d8a4d1b4a19c430a8bd7169a207c06c8d648397030c2dc83a9012e11dc3fc808d0fe21c1c01880110d7205ec5ad8ab700c2258439d897b12de25cc38d88a5105626d457989970a5214ac7398033030607e404a858d0c7233dc066810902a604640e584f10fa9072e73986430c8e329c13984ef059620dc14f88f91ce9060e1328a31045900ce12b80328187025c3fc803100221ae409b826b1696030c0c18c4502f228746fd8add14c206762c68638820b31140a281051891060e09b826b1696030c008820283032adc0ef85bb02fa05ec0078599074e1cb45d741378c82025c3fc808d0fe21c1c5688030812f004435c809709bd041e30c86f115b1025e2dc80110d72041c0bd80fb156e025c4b040fb834e2dfa04bc0110d7200c42dc8c07020e04c4030817b094e12ac23b809701f604dc3018b970c7216fc2e881810e0e1cec4bd897312f21c6c4158af3149a14ac294866709d6139c7398643169a28646c584c083032e5c2df86390c0612ac03085b90752129c23b838b071e038c29080270452095c0c0811d02a621144248a7514c62bcc4a28de50cce190c126418181c6180c0c1871b116622940c081530e121c2c1a483430232))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f438d8997064a1b8c0a981150cb2035425587f504d615cc17f87e481ab11c42af8a3d1916183c13b80d50ae5060e00886b90303129c6cb40c1818225820adc00713fe20f44c58128818301540608031012e002c03f89d10067186c4f68a671852252c4a286e70db6033c06c871b14b22414577873b006614a207dce6b0a5103c638380e10c4603c459f84eb09ce362c58a80f98b822d32078c6ed01c235aa060c0c100aa00c400580110d7227447238eb4804b01cc012852a81830154018800b0956129c38380c10abe1ce44bc8a4d13da2742060c4ab00aa00c407c8c5680671aa457e402b819e349a005c0550062004435c802b0066002c3ff84de8017274400540338016258401580110d7200c404b805501e2002c01980c1034a07344e883a70346069c16285ed18922e742d680fb02190306071855f13a2185c4b0873d12e225ec4bc8a0b0e3629342ab855902b6199c27386410bea060415a40338056025c005805501e200c42af80110d7217644e880330e7a25e452684db0182181c333864104d62d2c09f89bd020a0e5465840c193a2157c39e897b0e36056c4bc8a4d12e6265c4b88a3d0182163c309874b1ae2199c3d787750756116c1ea88c3125a1942060c9610e7a25cc4cb8af312f61c6c0c0852b03060304294418381b6054c08a866304d506064b0806100e6019c50e881f0b5e30e42ca415b92c20294068815b02a6018403f8b67143a0e9c0bc85af001e06bc2cc415b823226f209ac6071cfa199a060c51514ca171c4778cc50ee900ce015800b00aa00c400886b901f2137a015c0f100aa025c00886b9095616e4253817b006600ac2ec8b5b026a02541ca8c068057002c4e880f1012e038c018855f00aa12ac25387070e7225e4526897b105625c450588ab14b216e423b86170cce155c2ac86430c8e09340154033801600c4078855f00aa12ac25387070e7225e4526896f136a25c450588ab14b2004435c85b9006605ec23b800d014a07e45cf82290c0628c406688170aae09942ac81a71caa199c118864700571ea43a385a31a9222fc137890f0f320c7a005c09700aa03c4018855f00221ae409b8061001611dc25585b9094e1c1c0bd8ab7034e176412980e3045a08a472a87390c06009c4b8897b12de02944558a0b147a1c6c45289b50ab2155c0a98231023a00ac13780251a92207c3a3891517f500ae030831f05e20cfc29d890f102613ac1658a228017004435c813701e2015404b815b034e06940d185d903920e9c26d85990056002c0fc8b9f030208a42d9825f0182352416f839505261a1c15e856906dd00ae0788097004e003c624802b03a906060fc8229017a09a20adc0110d7204dc55b85bb02f60e9c0c0800f1d3202f40ad4181826e00340c0415b80221ae426d817b074e05f40788055012e312400782251d32166409e8a3f072a0b64627402d956e09ac5a5802d009e089462440f1812e004435c815b09b60e0c0c189d1026e03c40508ab70b7605f45f88ec104cd02860d381a30141060e00886b902b6137c02a80310ffe060c07881d31892076c00781f9109e07ac31a41db80221ae40ad80f1189204dc2dd802b034e06942cc83a703ab16cc6a441d3826e00340d18181809e0602078c0f117be00b40ed81a304462d720c1c05500221ae40ad84df00621ffc0c183a7034a074c0848bdf10ce1bb40d7873d0b3225e42d78a4d143a199c56e864103a9074e0ad805500221ae426f80310ffe060c1d3896103a606bc6ee8b570b3106be3b68c69035d074e0ad805500221ae426f80310ffe060c1d3896109b60e0c6a38c49146237743b68c4f05761a2c394879a830725840ad805500221ae426f80310ffe060c0ea817b09b60e0c04b81d316b62b74027852114c2003c2d482891a921d64344835683a7069c0d18ddd03a507561358bb3034616a40e9cbdf1891060e00886b902b6136c3308a310b32311c2d6832d1a91056e00886b90b7205ec0e88ab713a2015425384ab0e0e00c404b85b902f6074400886b9156e287439d8979149a25cc4cb8af312f620ac4528a59026a315c030847712c237942948e730b1a042462386030c6a199c2df864302b6329c5e381190f52389c37386db1299056e01284ef05962d3414f814b91f6147209ac0110d722adc02a803101f31ffc4e840558aea00c400886b901f20e2c27187fd012e015407081350aea30644a5871b0ac2056209ac0110d7203e41c5809700aa15d426d85b9094e128c605827d00120cc4060830d02961a2c15f405580221ae407c838b09b616e40bd803303a22d6c55b818303f2025407c838b0aea004435c84db0b7205ec0e8803309c62adc0c181f904b62d6c3fe803112c20b1467b8bdf00aa025c2538061026a185c066873f0ade150436c833104de1afc29983a908ee056c27484eb09ce074c484894b133e26ec33386430c8e377c589884d140e100c20d870b0f9d074e38d88a502a60b2c08c8b7883a3068c1298dce8067097401940f980221ae407c84a70702136a07cc0110d7203e425587f309bd06163b68d8281f303e40c28c36839f047450d40d581c6188c38a855f1156282c51e80d5064a1b8c2ac85570c1e009413c8889121614ea0c2c0970aea038c018855f0c2e06142388d5f17ea055408e81cb128230620e5c879141628f411085591916) (ReplayFast.packedGroup 6 0x19c44a28a590e7a01fc079419b80160044610801114ea251433880d501e212a4752417f8236045c4ff40f18016004405a804f04160b0c078894514b2252c38d815900e2055408d81170e761bf44058889114a035439e855f0dda31743ff8d0e81e300444f6804e81ab002c008804f01aa02d4105882d135a25e453a89451092265c2c389ed0ce2180c30486151c1e1eec4978747132227ea06ac58704161fc430d8da6809f03c4027817f095203541b986b905f2066c5ef872f00b1066e17c822682ff013c078800b002202d40bf819b03560b0c066819c8357047c39e897b12f21c6c5268b0f183215c20cdc17f0016004405a811f009e03c437386ed021206740cd8e0f0f6606ac2b841c98c06311a0d5c16d1d0a358a0cec4290706302c52a84da8337252c38d86ed023e2d8a0bfc00b002202d402780f118c20e0c0bf894b128a1c6c52c882d0a5a1cf439d803501a61ba4683417f802203c4338860300ab1fc402a800a818b1d743f1404f8016004405a80c501e205c402789d70abe31846bf83950951013e06280f10016004405a86410c8a013c63087f1072a12a45df84df1b7a289a062c00b002202d407882c3019a034406d80c502fe25840b8819b14ce275c39e86450c9225ec4b9871b110e2bcc577881f0b2a381c295814d1ad1031600582c3019a004405a80f1012a05c462381fd14aa066c0628115023e30941bc8cf88337157c6df417f80160b0c0668429002202d40f0875b03be05f42cc81ab03fa05c630189cb14cd03c6008800b016a03c40b7cb49171103c6078800b0b0e004405a8d4706e61ae417c816f046a25e20b7c73b0dfa0cd402c8bde81e3002c2c38011016a2fac24d842502de2d2462e837301e105be0088b89001503c63ff817b0b0e2f641028dfb033a08b206ac4a91a8d03160308938809f157c39e89d714ce25ec32486130e3616545a6898d00e201940de8c9d103d008659580c506cd0046005801108520b0c066820b0042161c3fa8c5901c618bc71e402180160044161820b019a10a41bc89bf004219ec361402180160044161820b019a354c04a8021094207f431780e31109008665980118af2002c0088587004237440274021801600442c3807f0ae603540108c5d01c63662010c00b0022161c2b980d501e20454010807f184e39946cc837312f603344528d930cf605bc1fc84d50d720b3414c8ab482df008400580110b0e351c5f5849b02f608a40f08521040903c62b9800b161e00442c388e101ab1bb437887fb18b9008600580110b0e00843fd8bcf18ba0e042b9820b00fe03063788d988043002c105801100fe03040ac8d9918e6211c42486e70db61c0c43c8771132e1fa434280f1168205c406a8221043a046c08b81e7103e00840b782cb059e0f4457d41718c421e84589877481e3117423787a315f6100c69740d580fe082c6cc86db0dce31cc38187e902b2211c51e88791682088410e81e703ca03c406a84950f8503c632787c11a71035603f820b1b321b9c36d8c730e062324444868502b221144da8abf0abe093c06a817102de066a06ac07f182a012440f40c18016206c0084097806215ca02ac7b71afe1eec75083c914a9013e1c08bce802301fc0058573002212944d689790afe00c43fa865713a219fc301804f14aa0ea424f86b908ee01fc0058011094a21243b88845157e211c5058879023e15cc4f486310b7e310c105805503ce07940f48d3c80ab091c10c818d0985013e4e8807f0016004425289ad12f221243b88847141621e43fa85730cae19fc301857f0062318431883950416137c59e83f90d720b34167842d0f2e1bbc39b86dd13e2306c1d9822080631bb439e40118fea15cc03f8c5d01c605644d6897913be15fa005c0110d7203c400584ab0fea137a005c0f10182004435c800b00c20352005c055009e00c40788097001615cc07087070dda2d0a027c0f10182004435c84a701aa01840278d4681ab077c72881a51d1e0e9a027c0970016037c018855f01aa25ec38d81530062157c02780d58e7a0152027c4a702fe045413481e30022013c35c80c104ce06941d380f1012e002c06f803108e2157c4b88879115628f4192826f0391013e2538055006203c404b80d50016004435c807f009e0e9c6a3855f08e2037c39e897112f621e44558a3d0e360c940a9826f022a05fc13481e3039307243d7821f0e8e2ab20bfc0f10cb1013e06a80c1012e004435c81a5009e14840ef404f80221ae4060817f0016128c0d285bb001e013c5ea417f83be391409540f18016025c018861b01aa030400886b90ce2252c38d80f102b2018403f817e81e300c402a809701aa002c30d8671128a296457180cf01b203c40e6898b13fe019408e8a7a839b025c00580df01e2073425580110d72351a0e6c05500221ae438381af894e351a078c00b0062389402a40d5812e06bc511806100aa002c018803301e2033406a81cd0307302c2dc40f180aa060c06a8383139e1c1c0d78061012e002c01885790e7625c44b78973141626d457981c90ae62cfc0e686ed0aae156423b80f0839b035400886b91d6903c62738707162a17d407885288393188c2b941af92ce035606080110d7203540ef81e1034e06944af83a681ab025c511800b00aa00c40308c4b01be11c42af81830e7a25c44bd89731156)) (q (ReplayFast.packedGroup 6 0x185c15b803f0ce2002c13c83f912961c6c53684cd08ee11e423f848711862bec20a83870576055c0aa806101ba034c07089ff00720ba413f80f3001d00fe00584c508ae185c13c83ff11862bec5d188a70e3600fc15dc1191b1603746b2857a856f185c13c8485023e0ffc15b845711862bec4538671129600fe38d882b02ae055406e80d313fe00fc1af42b7953a2daa15ac371183e342a151c12d1c9d0a7e383837b096909e620582788533188c11042938116068c0ef428f828604f468e428b82921c8469542798822002a13bc1490cb232da13ac4cd09a211f4139c40b158102ee17780ba84cf2bcc3b88cc1059509961fd84ce84c700ec4598a6d064a0c8426884cd075a005c0588c4084c304540aa813a80ef01dc18b41ef8b221d444be88c9101623ac3c4853903de180212fc5770cde250c4cb8945120a252c38d807d0a5229e45778c6d02b2029c00f8ca6843f066c550821e83db03740f6425d88120ff4560425b84b231ac560425987fa3402126c8bd11ae1262125c4af055108d63738a5a8463115c2318ac08027004c00e82c6844f115c222422591821a3210fc19b099a346c268420386e22f820fec37113c208ca0f5c8eb1551076e1d082bd1181049e09180dd01a6049a0eac0cd066a0ce41818c3a83a708cc58e41cd859a1aac39d41ab8e0a1cea0cec6e90e79066e1fe8d288317238c4738a0b14ea15642aa81550c0a02cc4fc4161816617d44fc415f8e0e24da02cc2f9104a2ba402c8299022a2f7c0ab832f056e2122060c0e3018104ce09180d101b6049e6c58a9100c6055a091c15902aa01bc6c5401180aa0b3c00882cc8243019c6c74101881603fe6b28afa81e7198c09f40e786aa10dc1a8408795a202d202ac40d0bc1004613a8c1a8017002c0088161010e01542af80110aee160405fc61714cd021e0088577010e00441c489cf017e0152043c01100aa15dc376873d12f22934008857700aa002c5b9858080ab03fc0058011010e0e4407980550e0e0e2424b857702be1bc432587391372048c4b8897b12de25e43b0875f115620ac4da8a4d0fa6049c3c18b4d01ce048440840e78de2040454886cd01ce2ce2080c6f102020bb421a8321069e0c740738d3e824f0044043838901e601541c887070016057c2bb86f10e7225e4526864b0c0a199a080c791134a204c38b88bf0e9e13d434e408781e6021c02a800b09c6374425f87fa81ff03fc008838d010e1fec27140ff80aa002c07984bf01690326064818b0b6a1ee207bc3ed05cd03ce00880f30f7a0dfc0438b7d001503ce008857d010e00441bf84db09422fac23b800b1c46374402a87fb0c9603cc07f866f1282252c49f89431416221c4da8997024e04cc0b180cd020218643ca8b3d01ee1c0c48b40f78fd2281c42f884101ed049e33280ef179103fe043801106fe19a41f740f79cbe303c01c80f7031a0f8450e85bf199a077a07bc24b049e079409340f38022388c3fd800b010e0dfc26d8beb1ba22eec02a864b01ee002c7048918810f004435c8429083e03cc0488665010e03fc1bf849b025a0c14749836481ff00440798665014a10a403086b9085a0fe402a819b0e0e1cec4bd88a50f7e0b3c1378e2881e70044005816102be002c008805501fe03cc35c842d07f2192c2bb86190afa19b44a08943097e21e450589971cbe350c3bf80cd0ebe1d8c3ca8b3d0fd22bec1db88ba8337002c008816081ff03cc008800b01fe058605a858a81ff0154005801101fe057e008858081ff192c07bc19b0aed03ce02a800b01e618c405a864b1c1200441c480fd02c603fc07b812e81ff00441c4800b0a5e0cd2079c00b01fe3744079852f0022015435c844709b212d422783f90e7625cc4cb8d310f7103fe35c80f3089e1eda079c6b901e6135422487b681e7004411780ed01fe08b40be8e13107203cc0b0815f1645058635c844d0f0210a4212828f00aa002c0088dd10ff613643d886f10c9612d439e896f136a1f4c24b80590afa08cc28586a281e7004435c822f01fe0334709842d08520fe402a800b0f6e11446e882eb0de21cf44b889731156265c18f832104e211cc4688c2d073d01560088c61072206741c487f100aa2e5c4e5873d12e6265c079817b14aa137c1fc86b90f2e33ec32e8a3481e700446308391071a06741c4805513961cf44bd88a501e60dfc0b08b75156e018433283f90d72029421687be82c3067402a8b970fe2176c2ef8161138a28d20b0c19d002201545cb81a901da318452a81611c7d015602a819d802231842c08011072238bc1c4419b8c321bc451d40f3802231841c8838901e638bc4e840f381e628c402a40f3802231841c8800b07121fc407987970d72274471784df14aa05ec75081cd172d03ce0088c6107220e24079819b13a103ce079819d002231842698a550fe205ec0d5863102be29820d5c1ab039b17540b08a1c83572ef42d685ec833b0044630839107121fc42f585e503362e5c3db419b802238ba079c7f1146a289c2e986b50ee6107c26f40f185e21c041a940d59c1e2d32027c15502b201c40de401180160044027820b0586066c0ac807f04c6002c027820b002202d4161819b02aa0564038817f00fe03c406a8671128a296439e873b0d8203cc62e87f1161a281c374857081e7002c00880b5009e082c161819b02b2) (ReplayFast.packedGroup 6 0x6e668f8cea802715dc120800b083202042ba801314d60e6c20088451092298c521877115e6071c1678c6d004a0ee45fe85a509f223bc479880b11d6262c50a40138ae609042ba800b0832004c040825f0e5e12a43f8834906a21df43ae8b090c82330c56889d70d521b7c37581b886a3267c4a4899c8693004c00582410832097c3f88081006a35640ac860310920c7664987ba848315dc12085728537321c3a84241802615d4046800b1b66180c0b686fd0e0e198c25587f109be2c241f58ade82db0204568873b02da31cc4b98979023a04645798a4d0a5614a4338801f0b82207c70341b9940e1c5c4b4870f0c9629e444c805981b605fa009c5770aea09040058059073626b44bc801280b3002c20c8575048202040dc801300b225ec4b988a515e6265c5f98c79029e31b42948a130efa35c427c85c711de23b428e41b9801610642ba82410102003418e8ba902da1cec49188691336033c00e811d12e6071c0e2877f103e2bcc0dc88f51989016602c800b083215d412080810c5e04240098a6112f625cc0b2886d114a2bcc4cb81c300ba053c167852919da284c2e481a1004a3722120c0590b12002c20c85750482016404083490536157c39e8e3712f625cc06d871b10da22944cb898d038e01546b8885502ed0d262ba841904162e0471b8ba91bde212436d86e70d56290c5798997140e3234636877f11e6331214dc00b08320204317810914c205940e3886914ea24140ac8b0f15de0a6c636424180b2162400584190aea0204120855f0e7a25ec4b988a515e6265c1668c790a5614a4509877d1ae2216c27c804d07be23bc44882a68483002c20c8575094e01640408241063a21a40e2818d0ac90c7620c808114ea2964450890517022c3c577873b15c60b3c01280cf02b5090600584a70c5e04246a38a61078210ac1f4856480b3002c02c8577083215d4040803301f20c74338866f048225ec4cf873d0f421dfa120c71b10da090218ec94b128a1c6c482815702b22bbc295829b822e345a12fc64b04be1d845c7405d853625da02cc577001610642ba8081006603e40848059002636cc4bd860310da2c0202cc5750016020407c8033063a0d2425584190dfa0dcc02c83730956002c3318149137a2e9c62a805d06c20fd43cd43498aea1ffc3838577094e301407cc55f01f2181c533431d8aea002c040873b15a225ec4b9897910da2bcc4cb8a4d0a5614a44f686710b8217bc20c8ced063a071a19fcdff12f61cf2110c20b08d2105c26888e311ce21e453a878b04410cf65a5826b03c604545fb821c8667105c5414221843a08845a08c84865b3484586835885e71cec5d0897b12e6034438d8af315de390211cc6ff0e061fa20d4c1a90116017a10dc6e914cd07de2fc836881530f3c30d846910f202a421c821a8153186c2348879147a088410d80a903ed08d6057815483ef08e40fb836911ae17e42ff866d0f5a08d44a589450db61fa45368a590e762c342668705093107de43981f715f508e643788bd03ef07dc1d885ff0f55057e0ad873a81cf002c073867114f625044a5894510f21c6c4368905038e06fc1e9815f011a082c11b821882bf010c08f8d8b02b2217c07081a10b920cb2073c00b0c1218541998a7902ae211c422884910f2298c52181c7037e0fe41e985c517ae2084560823905e62c6c024815f01cd0bce005818f169e090c1798a15069a1c1400682a484730234105864b0472085c3f8845918b50cce30a860900160ccc046820b022e2d3c0ac8503037d0cce30c86150c12002c6c58b4d066606fc4348a43120a250c33785c106590cce30c85c50b9219bc4a28905065b14a42b843298dd21bc413d431d97da16945464313890a2a7a0a7c29d00d20b320a2c41313ed00360a28573001a05142c0820b00161c040a781450af1053e03d811f029e21245798a43083220646f78b2914d625320a2c1450aee18643388945120a29644a588a510da05142bb800b001a1c0420c819d14d63a242be4145801600341cd8a75128a01ec4248997023e082c382870714f232543228649106e24bc4c4898b1b321a444ed400d828a002c38384ab0019051600587070fea1fc430d8db31d22299a006c7070cc61bf43778b09012e0fd400681451b0209a204bcb4b089e3aaa009cae30e76262c383800b00f6025c18984ab0cc60c7408a834905fe09ac0c68329038a21a453a88a100260b1a194c41900150c764c58313001624b4383807b02ae29e453d88490c2e17bc57985710ca20c5e2e085288627002c03d811f094a29dc188c7b314f2328453d430388ba079c10e42ff931605fc08c811d02b50bd657182df83561a1416cc7010e750b1e0aa81590232047461142c5928a24144a58a6d114a21b420989f70102071c55182cd076a10bc1a389c68587104c4fb80810bc614a45518909085e21b445281c7038a0b341da8a2481f3157c6cc873d14ce275c068897b12e6184c38d8af315de14a472080f8858315d42bd8671129629b4071815902aa046409083ff1bce32a201fc03f14ba185c01f867112961c6c16082c302b20e2c1fc80cd09b616e420c8c0a8587185c13c83fd0ce2252c38d8a6d057a230c57d812301ba07b46c5806314f50b0601f841701690afe6228d6e857b115c69642bb9b4a07b415bc15502b20464090403f8016))) (q (q (ReplayFast.packedGroup 6 0x2d4c13487ff0cc504ce2af87070e720b5c4bd89790c86191c38d8a4d026638cc3384025804a15ca021c1c90842396a012c04300fa009423084550aea0a5c18c819504922b0457d88fd003a0f140db8671042a319a18cc04300fa009423282970aea004c5e5837104ca0334633891d0dfa11dc65d4043804a118422a8575052e010c0ca824915822bec47e83c5036e1cec568897312f2265c526877d0ce2170c5eb419582da345423f88e515322a7c4cb86090c2a1df40a2c5c3126d010e232801302922f2c1d683710556109c0dc84b3156900962ba8145078e01f414b8043032a0094229812911ce21a44a28d15038a19c43378ac10b8a17bc49e8650804b06540128145078e01f414b831907360f8621781ea878f0ed41db84fc873701f42678a99153e239447385ef148629d40e285a11b4a256218cc399073a345423f83c708ea239454f88d3148617bc2d0892b0c490656021814500fa15d414b80130762117c229812911ce21a426781c507b20932094ca7514b2056418c873c808700940a282970026010c1b583b108be114c1cd4025828a01f42ba82970026119c22b846302520f540ca8231004a230a1eac72f09720dc465d82028253118c22b8043046204a457d43d1876e1dfa0a2c297028907261178a6103f6328a0dcc421084e0e9a0a2c013037207241468145084e344a0e4c1b90c7215d4009816d076233441ab845f08a62e741168817073602540fd81a3079a334a0dcc57508ce04241ab816d037207ec0e4823106de0e5439d897312f2265c5268dba83930f3423f83a703922a7a1abc14919a22984301863506ae2a7a1e5c01b01d50f26259814316b90f1e54c866f07b2295a0dcc10903710ec6084826486d7010c03e8487099e2a6454f88e511ce190c3238a4314ea07142d08da5163509960a481fd04c9010e03e84830336247454c8a9f11ca239c3218647148629d40e281c70b42055c021801b1c19065623f84cf15322a7c47286070c26290c0ca8936852f0ffc20b857507560fe41b58297028a115412483ad15822bec47e83c5036e1cec4bd89790e3629343388215076106de38281b707290f1639e8a6712f6085438d83b19aca04640aa41b78d261a440db86710cde2f5c2e185c10eea2bac29141b7928a250c48289970a463a1c4ec41458cc6004c0a2828d036e04c468942978aea0a5c22a8ac1075a1c1c39d8ad112f2191c5268d34875b11940098bcb074b0dc460f42978aea201c0098639028a0e6c21684530f7604242d683c70f6e0a5c19b439b8aea2b0447588ff1266233c23a832d12e625e45798997149a19c433785ef0c4a191c2ce859f13b21d7c3ba436b87fe105c2ba84c50756119c23484570462042457d88c3004a01cc090812906d6362c1b783950e7625ec38d882b02aa02ac1a943958e021c14342436f8dce1d244eb873d14ce25cc66789970b861dd21b5c1490972334467485f2825333244a28a590e761cf43738238814f1cec5d08ad112f625cc4bc86470e362bcc5268aef02ae14ac33880a71c0e210c094426586e22c9c69541458c720a4c69140fb8db6332437f8ad6804b0074338866f0f4e333c2e080fb0e7900764a589450e3624140ab815915de14ac053801f13fd004e2bb80250aee051400e8013082a15d403f826512f61cec39e86c10596056448e8849090211ec3b882cf039a0ecc34a8b02828b05142bb42c3863a25ca120cdf90efd051600984150aea09040a282c2868f1c1c243836b0e750b0e03f834709a105162ba801304820b0c0a28572858715cc120807f002610542ba82c3068f2394473877114ea29641668ec9161d0b0e120807f003a004c20a857516ca345423b8487051a3b141248215058e2e8442483471a9d0a363318639020a09ac6b781a3102e2982120c241004b01fc00984150ae6209c26888e511ce23a43b88af314ea293416782cd0a52009458742418ae6004c146857504be19c403f8415058609041098a448587004c2ba828d04be19bc33885ef082a01fc4fb836d085e0074161849911ae236c486892d0c4a163c328428d851a15ca1acc7ef17c90a3603f8013082a0a3447288e711d21dc45798a75149a0b3c1668529161e0564012c66f004a1704053809e851b01fc009857516ca09041ac80cd102e2e8444c81a30f9626f2120c41500fe2d941b6842f08c222f446b8499048225ec4b98979114a265c526828d059d0db61eb83db059a374c3be42418e762d9403f87cb1c8609021b5cd4d12f50d7e30d8db8803b15dc009857506be01fc20a8827165a2394473877114ea296416782cd161e1cf457181cd003a0114053895a86bf004c2ba835f0ae50d9e5308c4902fa05ec0a18bf1196d0d7e1af873d14ce25cc3d2899718c50d7e3d187a718c62e3433843598292334453086030c6a279c1abc47719d10d564a886fa84cb1c6c536815904ca00d422f8453131a2bea132c48104c90b2e18c803484cf225403f873b18e625ec4b9871b114a2c3c08d81bd003a007c1658267054d0d262678a9b11ce1e9c569431586da25ea0b6c7071c9505160408413028a05b41a5834710510b0e00985750102104c12f89f70cde191c3e582c30e7631cc491897b1b8a007418a80a7008e03aa162ce670e75097e4a282c5158d090657d8c71047102e605880a7064102b605680b90641) (ReplayFast.packedGroup 6 0x2a2206cc57301b203d4397801306e215d400d80fb099a11dc528850d01cd03ee47288e711d2265c52c8a4d0e761cf433887b30cde1b9c36d86130f42085207ac01b14de15ca06cc4690212004c06c80e78e5e0dc45e58339028e09f412540d98aea006c2b984890c960d2456889d707fe1c0c373823101f5016626680d911ce1bac36f8a5900b2037e5868a0681b3122454084cc80b303646fb805914fd0366039812102fe034454240cf84b611ec26640c3860a0c1c143868c8037006c2bb40a987b62bec45e87e911ae1d7c24c409b8e9a102c3bf40838076006404140338e761cf438387f50abe315a015c71b14da0094654401b803615ca012cda500560ada00fc23915f5006e00d8575004a002c03e809b003e037c5c08c29109229d44d686090c2a2bcc4a289790a5219bc2e08e1e803f15d400d80250136007c005807d00660eb200fc00b00fa00cc3838b7718ce1cec00f821112f6039c4368c8281370094005807d003615d4019808c804b006c01285750136084c05480c3023a046406780d9003e0d2c5a240cf93fe207c65488ff11ca239c4748af314b22934294873b0cde1aa42e0851c8187055c53d8a791092182430a893715e60c5a054c0a9019e0464542815508fe11e453a89ad11ce25e465484d10e761cf447e840b158206da054c06700e6048440f8ca911fe239c52c873b036e1cf204dc01b004a026c03e8417020a134453882111539026e2ba801b004a03d406f80a9013630a40ac86090c2a212453a8af3128a14a4053c0c30cdd026e0398575004a006c05480df0136029c39d8ad112e225ec4b98979115629b44cb8a4d09a219c420586090c2a24dc2e185c10eea060473640a780e6019c2ba8025003602a406f809b0026029c338866f0c12185449b85c30b8204cc4b8897b12e622ac5368af3132e13442918775081606065008c888267006c2ba8013004a019c03980a70ce2185406f809b1be2057c38d815502b602c4057813282bf24244cf85230efa1dd427c840b053504ce43f88b3042e0c6c1dc8856814f037c4a0894b128a21e4455871b14da29640aa84d11be2102c0ad80a7016202bc30a831b10ae085a094c1490e5e198c25c8b2b15d20ab455e83a70f2e112c13687ea815332e405440f58aea026c00d801306e203d425c812902be2e8437e8cbb0a1a04ca0afc09b003603d40098371019a04ce593872f0292092a094c4b900260dc403081290a1a0aac0a18ab503720b9a094c371164e300442583a681eb004c1b88575004a201c0a480a90dfa34ac1d1827d118203d45e58ac5012a0aac5c140a98e762b444bd89790c8e29b452684cd09a2390c338847d081633ca053c6711282252c43c871b046a087204dc5750036009430d89ed0e62299c019894112962514373806700e621e438d8a6d14b228a4268873b081602a404d8155043a01e6057815a80bf1c6c1318154803715cc00d800b00fa004c2ba805f011a029c3f88e3b18ae27d403c81fb13822e82053c5750036017c046800b00fa1c1c14b8ad10e760bcc56a405f8036002c03e80130aea017c25580f90212065202fc57500be006c005801302661ffc62b405f80360602016c65b0842069425b89d1005a396a00dc573004a017c053807d149e105c08284d114e2006c47288e714862bcc4cb8a59038a1dfc2e289a2814f017c2ba80a70c7200940098d230116068c5b382131a260a3202fc575014e18e4012801300be04a403e8333082e1bac2688a7111ca239c06d80d115e629d452c8aef02be055a094c0130761017e69182ab0286022c0d1805f16ce0f2465b81fb0bae06e409b85990b5e2872053c573014e15d401281290abe2fd416280f9024232a2094c0a70abe15d40128013066603e44eb817100c21904691814303462d9c65b40fb81f61a12053c02500260424053862f14c20594021807d020b105c52284d0808708bc0fc80950085029e0848575004a029c0948213058a134415e8d1508162b041b783950e7625e452686710c06298433181051add0b1647288e711d2265c52c8a4d0e761cf45da86710cde1b9c3d086070c2608565e087748427121c3838b6e825315d4012807d0252084c23f8479042a11e423f807d0aea047408c834b058a0c6453883cb038d0c6603e8409118627fc00fc73b174225cc00f8af8842b01f40ab8a7914f6212453a86070c26290c57988e7126e13442e285c1081206fc29288eb10a22fb2109ca7f023a04642668b4511ca23a40758a43149a006c338866f037e071c303861307a62562094c07d10060dac24383fd099a29fc5a288e511d2047404d8a43149a06fc3378cc90b8a218c0d040a7821215d40098371025201f419c814907aa029c13e86fd1a5504a6084801306ae33441fc822914c207e431a8095034e2872012c5770ae60094005831900fa15d41cd808d042a0eb4235845901be04a471b8c67185221a43758213072a071c2028ac0875b1fc40098c56842b2ddc383821517410e6e2ba802500160c6403e8032863315cc2ba80250302002c03e8013052e03e40948869128a19c4337864105e612ac3f884df07f235f44fa42f38bde01f4383864705e61cec5a689730b3a2bcc636429780260e0c0848cdb032b0e0c00584db19aa27d452181fb128632b411741818aea004c4df818113ea07ec253808d0292)) (q (ReplayFast.packedGroup 6 0xa1c60f813d04ca017c25c42918026099437880e313be25c445582911aba11945048ae8852318c4624405f80261bc407189df1b5a25ec0608e5100be27a42328c48850f004c13281b9095a277c4bd8a6d05e611940fd8290818704f42ad828304ca0a1c39080c2828f117c0a340c3983e12cc187814915d22cac55e80c3074d0a1e390801304ca04f4141828703720fe42ad84b301c61d143f6814915d22cac17583070aba0ab4346868f05c61194148c29104510b8e00984d111c6239447488ab132e293419086710dca18143088c34850f004c1fc855b0966038c3fb82e30e3e274c4f9828708ca13444738a7502aa045417a86030ce6107419e42f58f761edc3a9869f17e209a2171c7f70e890a0e0098265063226b44bc89df027a099418c8a75128a239c3908282850f1fdc3188dab0f6d0a16318822e8507004c3a287f70fda19c4337821f0c22377a09ec28300260994233855f01c604f437e873912e225ec455871b14da0c9413782f305c60ba209ec01304ca0c24233855f01c60a1c17a813d05d209bc1428324827b018404a813d06090c262af88e106310bd6009826508ce038c17a84ad15d2277c08a8b70850f004c13284670abe038c1758321050b22ac4b889de8507004c13284670abe038c142830904de0c9445588e30e420a1c1418c5306222ba2184c721002609940718467050a0a1c1d182f505d201840a4830596b22ba217ac3f91aa206e2143c4b302922ba2142c01304ca119c2af80e305d60c8445888ab135a238c17a8abd05560ab418c828703720e9c18282e9050a0a0c3468309001d0c161718012850f0c1c182868d05e60a1a18cc01300fa287a188c47709990bd600982650abe038c23382eb064222c44d688ab11c60bcc17182e685e70fe426842e380c2287a165c27d050209fc62982331a550b161b88b2705150ade00984e914262bac295429b8ffa26fa14bc7790ec23aa2146cbdb0f921df213ac41702d909b63af8b54813320944fa837105ce0b8c04c827d080d096e40c8ac312c508fe3f48b13169a064c327881910da231a11acb411366183a118c117191d085e00a8176842b290c0b281c08423252c337420b9c8609d207fc19701fd079e1db81ea837710545b284d107b610bc24c8769125223620c0c85f15f60ed4754415f9ade29820a3c40b09a103fe40c876881f31a9c4db40d99ce20b32062c06f19bd004e0098570806b2b043b48411038e006e1de877a802715cc2ba80c5006a002c00d80d9002615dc03e811f127225fc4f784a50dd61b7c38286450c9221244c587e915e6265c47e8e80818b006c2ba84bf002715dc07c80c5006a004c07540c58aea00d400580d900fa03e400d801302de1fc439782db07f227d41a880c50ef903e607c857681f7047c49c40f98aea00d406c8573001601f407c40d98aee00d40098383003615d406c819f18be15d400d80d9033e00d4009838318ea15d400d8035001601f425289ad12f229d44a2811f0622305a075c7fb137d0366009803517960e0c57281471af6036206dc6ff041601f40a88847108a212443c8abf1486265c5a08c83109a034424781e7048e06ec10b40d98f3a2f0a068c20b00fa05440688849092a1f1c4cb8afb0eea1d2411c40d18dfe082c03e8151108a212455f8af3132e1dbc636884d080a2bec11c874909da2f32055ca51040500d601a857680b30e145938c01074e2af41fc84170f7a0b9a01ac01b00b200d40558a6d03a62daa055c5750036067c484894b12f6267c6f889a10e76262c2b9870511fa383c33787e90c8a3a0201ac01b00b212142ba80ab138613340688034815715d400d8059033e02ac01a882d109229d44d68af3132e25144bc873b0e7a1c0438283550d261a442b98e0f13b232044fd40ab80360164242811f0aea004c234845708c603644bd871b105629b46d2882d0a5a340c0758afb015622541a9834d0e0a0a9206cc57500b20bd41188d1501a30b142b940598302006c07f805912f61c6c5368dff19fe036c06880fa80b315d439e873b0d8206046f8801b01fe016406c89b70d521a9c10888e511ce23a45368af3132e29d4526821502b201cc2918bb702bd08560c080d901b615cc0af86710b3e1dd2108c5750e7606046f8873d0d82006c07f8059136e1a9c35480d91a0633fc26684d108f6102c56088c3130a08546ff894b133e08442b94215803603440908c0d13190166244805881ff060406c85750036117c0e98909129625ec4cf8df10e761cf436080ff0429088657d88e71a05085600d89b70d521a9c2b98e0f0cde148c1088645176e2842108c67113d61dd20e9c45308be1c6c5368d0315f6230c4c68c9f024103fe0c0845308be03642ba801b05961bac36f81d312f61c6c53681551a06045c07f41d38912114c22f832d01be2b0468183ff11ce247453a8073036f05fc0aa418181b215d400d80350302065603e841718ce05640738a71123a2124484899f078e290c294877d10321aa463f4181802604245e54133884e3442084c2ab06e2051c1d281b905f22f740e940d98aea006c06c84670abe0cfc39e80db01a225ec38d8a6d19fe03ee5488067131903d603e841701ce24244bd899f18da14a439d873d0efe1df450985c70d521b6c3d1809b0f421fa4082822109c9039e20b871b10da29b40ab81c5047e) (ReplayFast.packedGroup 6 0xf5659a801287a7153400940e181c2004a071c0e300250f362a480128797153c00943c58a96004a1d8c61f00250eb630e8012874b139c00943a38c22004a1d0c60d00250e6e3058012871f181400940d781ae004a069c0d300250dbe274801286d714dc00940dd81ba004a1abc4eb002503a6074801286ab185c00943498c32004a19ec6e900250c9e3708012864b1b7400943178de2004a188c55100250c3e2a980128613155400943078ab2004a17ac62300250ac62ab8012855f2864009429b93be004a12bc6ed002508be0d8820784fa109c17441ad870e34ac574842705f60ad2020c63117e227440be8041022638020a2c9d11039017e01980cd090e0a440818bdf034619640b88c45196a06e201fcb8b1c7500ce009802b001601f402f8033007e07cc43489450ce219bc3028611117205940d681bf07a6171458d804b181a369201fc0130056002c03e8033007e038430c8de0807f004c4fe8c1912961c6c4368a1f028a002a019c0130056002c03e805f040e038401f8b81135a25e400980c100661fec62b403f805600fa103c01300be00ac01f81f310d2002c03e80c1028b060c66a403f871e1ff4406402b8026017c015803f03e62514435805f005600fc0f9899b128a05120d6c07d038d051600986710cde180c3028611035a1df40b68144835b0fe420b8c49039208bc53081ad05260abc66685d10ba606a412b83f683cf0b443bf847903cd07ce0098a7514b22b4c15d86e91c2100fe009802b007e186402f81f30ce2252c38d8a6d1a2a395a0f9c013005600fc30c805f027b0c145d14043838e07140218bed0342012c2924043838e07145f685c90a4900fe00980430056017c01f848708fe11e4262813d08be379c461884914ea265c4a286710cde1814308815f9cf224ba09ec013070e00b4338894b0e360aec46184630fda0a3a01fc02b0086017c09e8291007e117c229815f00ce01cc0ea83cd1a2a072465788e883ab004c229845f1bce22f457d8d57108a224c6c58a631405057e009802b0522247461483f907fe180c302861111863124530892f052616fc666403f8026017c015813d0522010c1c3802d185219c4030806700e6252c38d8a6d057605542678d1511a604541fc803f081616dc4f0847515560cd42168e0b074e04dc50e82b1199a17446f481a9189104f6009802b0086017c06e80e3005a19c46ea894b0e3620ac53682bb1b4a133c68a889711a60fe401f840b0b6e11d4555842d0862382c1d3813d029a280a09ec01301c62aac1c3833513c20ac4015805f005a19c44a5871b02ae0454103801301c60e1c17380951b463a640ea856307e1010e015805f008602ee009847908fe0c14484894b0ce219bc3028611005a038c09e815f0dca1bdc2a3829b108e29d44738ca910ea04840f9811901750a6e009894b0ce21844302866f090e0aec0aa8a07126e0d141a585110eca1aca0afc01300e6019c0718305133e2fd4090881f1952230c2ca88e30816170c455877907760c9209ec01301c629c420588c3020b0c5c49740438026010c015805f060a04044a580730ce219bc30186050c22190401680e3150a04546c58b4d0c8e057a021c02b0086017a080c013168a133407188e9070e293458340439baa0a6c016c387019500ae009857f00be010c23f8479005a00ac23082f48057004c070802b12f61cf439d86e9072a2b041d4840b036229c2016c01300be010c23c847f0afe00b4318813d00fa0304530816509fa079c082402d8026017c021847908fe15fc376873d12f61c6c01684630576230a016c57f00be010c2438477066604040dc802c860b004c536871b057632a2021c0130afe017c02182e308c2115416883ff05eb395c56089ad12f21cf439d86e907290b4600984cf145e239c53a8a5905760b42171c01301c200ac5a28a8512f601cc39e873b0dd20bfa021c57f05c618c402182f3802601f420b829115122aec472816516490b8e00986590dda1cf44bd8a6d1512010c05081711b4619e40dc80951b1232d2089c1fb037100b601680a10226010c6898cd702f628ca14dc319082e131a148c07d16750a3e38889e1066a0ce434686d700ad0a1e00984e909ce2ac20b8c6591b46025472d411382020e9c05089d1152904060fd80a100822d2a02fc26500be030e00980470de2002c0718e36808f0de466580130abe002c03e80e30536185c60c894112962514505871b120a2cbc0a884eb0186011c29440c38026155c0598ae6817f2ba459583070225017e02f837d0186099405f80130de2038c4ef80b912f605c44eb871b0c82055408a8cb70742072205fc0bf00be0df40618265027a02e600984650de2038c4ef897112f622ac38d8a6d02aa13342688321017210dc1e78100827b18c402140bf8026017c1be82650de202fc009813d097211dc132846700be0df406186f113be25c44bd8879115628f4536828f0992010c1ff860316da335a09ec01304ca017c1be80c3050e277c4b88879115628f409e828f8026119c37880e30c460c9c14c8c8b018200ec05c801514a62a4a09ec13d00850a0e6d68e5a827b18ac5f88bb313a20a3a061c01304ca017c1be8319135a25e44ef405f8506030c143805f0026307c132875502e2312202fc28301860a1c60f813d05c60a44143826500be1cba171c2830186)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0058123019a038c1c1818309b627d421181fb045214fc2da8bc50311048e383800b00c60e3c1d1816f02462d343238ad082df1c1c53a89ad128a25e433782d9161a1ce46ef833d140d015e0cf87f102de0334071805682eb0e8c5a6416f833e1fc408f815500c629d44d6838f074625144bc8e0f1c3e316203cc079004215e406c815b816a1fe411840d9801601ec20c808d06a21dfc3be87470eba03643f884a90e5e2c2432e8b970f750366005841900f60d443be8b890c960b743af87630f8e252c4eb86ff1762229419e80d8822301ec20c82b9175230a46cc83af031e064c38186ff071e0e8c19e851b047d01e60758079015f02d44fe4079804201c406680e300f102663f8818a80f30de40fe8099015501c6716800b01d602341bc816f1712252c38d815904c235ec10182ab1be50086010857906920b2c0388111174501c601080790af20b2c20a80710fda1c7c1a48dd71d4501c6165802100e204444bd819d0e7606ac0574111882a038438d8a6d02220c02057c41501c21c044c587e9058e292418040718af20d2456480e1004201e42bc834905960d7420a81bb0d061a04038873b145e25ec4b98a6d132e13440ff845501520cea038c0e1004201e42bc834905960d7420a83af00e201941e1815503761a044aa86ab0d4e056c16480af01660cec4ca899f10f2282c536821905620c3c0ff83290b4a05d219dc021059610543be41bb882a06ec3be899b14b2067419d873a837706ec10d833a83771cec4ab897b0b8629b40dd433b936e0c94363833b0e790f0e1a48ae0875f05646cc8ba1109226b419e83250ee225e40e689b686bb10541a480e115aa067439e873b064a26dc355835d00e219c44a588a514da0b242688d0314410d760ac8d0d03990036005807b083203840068159109226b4521877112f21cdc19e8317064a0c8e4f881c680f300842bc80790af50b961a48b1e859700842bc834901c225540054079869203844aa800b082a06dc165815901ca055403282e509a2238c473887914b208740ce80790e750b96070834912aa002c165815900ca0554072841508c21154172824915f627fc059832304720cf40ce833b92360ac2191c73b12ae28bc4b889730f92377c5058997176e0c3a172c48313cd0b2e53a89ad11ce25144bc8b650cda1f2c39d42318702325a0dbc415091222a45b2891d145e0cf419288e700e21c0c53a81b7140d0086010857a83ef0c5c62c40218af20d240108231153a0b9419e82cb01c20d240318d1503fe133423c8ac1072a1cec4ab897112f621e438d821d02aa02bc0fb42e581c20d240318ae102b2055408c811d150232a426689ff0696006421a423181c20d2403182e5067a0c8c23f8230864703841a4806308aa1184560839512e90b96070834900c62b840ac8155023204741728d1508fe238c6ea8a0b105e006418342e5849227fc00c83af060d0b2e07083491b4d08c61ff8a9e80c7002c614867100de018c4a589450e3629640aa8119103e112a0edc1db03d30b2c172402180420d742bc834901c207a42328317021608c447188e910f222ac5058a4d043a0c84158866d0bf210f4465423188ca07fc26684d107fe093421c843710f608720f4c0e10af20d24493837103d2376c11941e986e200840a4835d0af20f0c1188d2b144610ea085c465062e042c43c88ab1416087419082b1087a17f4465410b91c625c4105832c80430d742bc802306e207a439782311446008421d84ae80430dc4528810b0042003c13f833a84630dc41a480e11baa19c423b894b14a21c6c0858261165507a61a480e10c9626bc2448a9b064625044a58dd507fe21e4505888714da2ec411884cd105e092400a801912260864183830f03d20c9429d435d8af202341bc8c5f02de0de404c84db13ea0be45ee823306f2136c52889f502162092180cd1503fe133c23c8afa83ff102c23084d083b70dc455e82ab055a0d741ad868d06621b4c0ed827f074e003c0ff830087870dc465d810b05960cea085c371017a042c13e8adb0a85042e1568371017a042c0ed827d164e0f0c19882fb15e10d6e1b8835a889b2b04225c73b0e7a0cf41ca444786e211dc2578ba5151210ee13e822502650d6e1ae8bdc844b0dc41ad833082170dc415680bd139a089205ecabd06e20e9c6008371074e0aa417c80bd066209fc08542f78d9e0bda19dc02117cd02665f5827d06f20cc41ad833b01310b6e1bc84dd13ea0be4198827f05a62f44085418b91be0de425482db13ea0be43cb8bdd0e562ffc6d8405787062c9c19c833514aa015c2268be88027062c00944358fae004a10dc21b00250c8e191801285330a64009419d833a004a093c12700250ca6194801283db07b400942bb8576004a214c783002501de03b8012818303040094107820e004a212c755002510865948012883f2cf40094027804e004a088c1110025059e0b380128397072c00940098012004a087c10f002500c601880128047008c009441d96c2004a20dce5300251046534801283330664009440f916a004a206cdfd002510265658012880f22e400940e581ca004a201cc190025100655d801287fb1f8400943fb9cae004a1fbcde700250fd650f801287e32ccc00943ef959e004a085c10b00250fae3cf8012821b043400943e5966e004a1f1c9030025) (ReplayFast.packedGroup 6 0x24ba01cc0ab0072004c2bc80630042023c02740f987a211d2047c97b12e625e45368997149a06aa027c0ab009e15e4031808f00f6067439e873b02b20c941e580f91721023e01080130072023a09bc1eb085a258409b41bb829232da055c1d70042018c2bc8013007206ec0558b6519a223a45268cad02632e7453081dd17be25846b340ab944602ac25984270261075e010801300c615e401c81bb100e11dc0eb88e511ce265c52c80ab082a0524674873b172e1f1c5c287ba83b30dc40ed8d2a83af018c241847d08ee00840098579007206ec055841509a205246688ce903d62e5c1d48b9d045a32dc0ee82551ae906ee20b814d1c862a24268847d02e9053647388e914b229340a6417583d60ed41db817502de25cc4bc8997149a1de43e4866e82eb218407b894b128621b44cb8296809f008401c80130af2018c4248a75132e239c4a28175009e06ae20b8a890cde1344338838f074606ac73c8594835710bc46a88dd08ea0e6424c4175935a25e453a89450af2053607b816e8223074450e40ab86e202ac0fe82331aaa2f7a07bc66f0ce20e8c6ef4039807203564738a59053500e618b80e30026018c0108039151222a426784cd07fe102c2298afb158220c407b897b0e3605540ac803b01aa021207bc32d009f12e4062403981c6004c031802108ee00e4088815502b20454030804f01ee17a431b81d902fa2dd465b8255045903de6bb8bb2809f00ec18b8e4308fa013c4b8897b1156282c131845f15f6230c41888f101aa02144ff80b10166107420740d5800607a2062c66302922ecc0ec8cb6809f390c23e832d0416117c560403981c6004c2bc80630042105c268845f08a600e40aa80c5009e09341ed83d901aa02cc35b40d5882e0c5c07283a3053625c44b98a0b132e0c243bc869709ee23c406a40e58ce2283415840d5930221541d189eb02ee01963bc8ac30381013e06280e31826055420b84d108a6117c18b8e430d6e2b0447580b101660cb444489711156282c18f8e210d360c2201cc317109229d44d68a43132e25144bc866f0ce237c439c87cb074609341ed83d90ef207040e28751002a075c4c140138af2013c06e8039037a004c4748a4d1c1e05d2009c039022a0194010804f01c603340098063099e2d9410883f9144607f421680f68073019402780e301ba034c009857900c600840728157029a23a4526803901aa22a20a6c0650042013c07180dd01a6004c0318b65007320bc01c820281cb0194010804f01c60334009857900c629d4473894516ca288c1b889e117121cac0dd84af05960d8c099406580ca23a452688e714b215e4027873d01ab0f2c338406580c611ec240848908ee013c07180dd0042019408d81bd02fe06ec6188cff112e105411f83b707660392032c02100c6013c07180d508f61204244847702ae06ec20a83fd00ca134461881ed076e0ecc44b823101cb25ec4b988a5132e1abc16440d588f612042448477109229d44d6899711ce25e40a6404f802615e40318021035605540ac811500c20354072804f099e2d9410883f9085a0b1c07bc0f705950b1e1b8823306b60b9a07bc371015603dc25e404f80c615e400981ab02aa056406a80e500c2045401088e9149a383c1638c250596013c0bac671071e05d2165c371037610ec12542c791d2293470788e714b2192c4d7816f042b10a41c7892e8423340c26784cd081607aa072c11702360c5c454882f0032005c072845319321332072c317042a039447188ab14160c7c1848307071e232a072cd031b8233fa06ac0630af206ac0aa8159004211dc244848108f6309410880ab082a013c0728c3102fe035439e873b00f21aac353823f11ca1dc44cb82c907761dda11fccff076608c206ac97915aa29341c783a301a908c620a814d0e7a1cec4cf8079114a1aac1644211848a11ec10a821111d22934707866d08520e3c5a64215822e06f40f4c019002e07a2108cc3108be33fa0f4c317114e0a6c4b888ab14160c7c17b8308835715e4031802114ea26b4473894512f206ac5b2829b1712111c0ddc72f015506ae0318a7511ce340c4d689791092265c0108477091211ec088814d8e5e02ac20a819d09a21cec39e81eb076e0c9407c8776822326b44bc829a802715e40318021082e004c06980dd02222a7c5448603071e0e8c4728401169e0852088c0e3019a04440a6824501ce0842088c477082e18ec0d5837113c21cac055c3710155004e0db84170c7604443978e3104c2004c12583a918622a7c54c838f07462662009c1b702aa045c0ac806f0f16207c7188417062e06ec54f8a9915120e8c3248e07002506ee240847b048a2bec22f8a4e836f105c4248a751486239c4a28a8904b213443378e0f0ce211ec3228243074624bc0e083b5118506ae20a807b02ae24e4539884914ea26b419e83250ee2239c4bc81cd1b9a2d9412c87e9076633f20c5c415091206dc5b288a9145e0374473833d064a1c0c53a8a0703da05fc60e416f961a05ba0c1cb0d00f21ce2047c37104060aac04781e882df1cf403cc33d064a281a031c57b00f2018c005807b083215e46d980af019a0f2c39e8315080d02be03d80c108322ea40ac8d990e02212419e8a430ee20c8a031c0790af202bc02b816f0fe238ec62c89f501c61e5c6c3806282df008403c8579015e)) (q (ReplayFast.packedGroup 6 0x25cc4da8af3092231b41b783a5055e193458a411b802601f45218af3132e071c03b8d7102ed034612b801301a2002c39e897b12e61c6c4528af3023a01fc20a82cd04e6034400580f30236060c02f8cd113a22c5c55b81a719ad0476068800b0236060c079805f02e2069c66b89d1162d046e00982570e7a25ec536871b0912090c68184cd04f2115c57d88c301b6034c06e8121037a24e206dc01302aa045c6b240d184ae004c05880d104a902c620c80b081a3004c07a819f137d02ce009807d04ae038417a83f106ae034406d873312e225ec43c8a0b0e360c0c1588a3702a22f6c05989fe81b7034420282790026095c03e80e105ea0fc41ab83d50dfe1c0c11c8a0715f605fc22e80da81a3004c12b807d01c20bd41f8835707aa096c08e87330dfe1c0c503828702fe08d422e80d080bf095c00983f90236076c02f88010ffe1354005807d016227d401981fb019a39944bd871b02a604545a9405f83b6046c1fc82570026098c005873d12f625cc38d88a515e6265c4b180f300be01fc166826704e70d1c621829d08ae118c461840d03da04640a942678016095c009873d12f6229403f83f9059e0b344b98af314da1c6c4b88a0b04ee0ea44e88b1719ae052467484770992115c233826701a6037404f82a10a4e22241b7827a84cf180c009815313c60c1c02280b306ae2b9a02fc11b0026098c21383f904ae002c39e897b14da076c13b84870992119c02f426382360fe412b80130162095601980cd1c6d02c6009807d056e095c39e897b12de25cc38d886d114a2bcc4cb82cd059e01dc29489631ae233b421f804d10b60444462815301620bfc37f8e708163004c03e852900ee095c16682cf009a04440a9894d013e02c4059892483b7046c12b801301c2060c71b800a8307038412b81db0e79046e1fc82570306090c005811b0ffe098c39e801300fa25ec4b9825510da2bcc4cb8cd70cea143a131c25707f2090c08d87ff0016060c33d873d04ab004c03e897b12e61c6c4368af3132e071c03b8d710efe05943a68a6102ee033442a81bd02a1046e009825707f2090c005807d056e060c0cf82550dfe1c0c503801300fa095c71b8939023607b212ac013001601f412b873312f625cc4368af3132e07140e380771ae21dfc0c8874d137e05dc133885484871224284418387f2095c08e803081a3034423780da823b0bd4070801312e225ec4b9887914161c6c4cb830305620c1c51b89631ae21dfc3be835707ca1d343b1821902ce34ea03dc70701ba01ec121871b02ae04746c581ed030625e452686710cde0e8c1c78d608487252c4bd82430ce219bc586819d0dfe0e8c73b4243929625ec33883cb0e7108fe209807b12aa056448e83a3071e212453a8a43128a071433785c5048624da10fc0f7043d076625981d88467104c31d423186e22f6415a41e982fe09220eec45708c62bea0ebc355185102de234825705ea25c44bd8879141628f45368299043a0ac43d68a2909a2294c05b84410bfe075a0edc46904ae0bd44b8897b10f2282c51e8a6d05320874158860f0f5a254c5148a53016e11040ebc3cf06d105060a08e9e824f296409b411181a6037407180e104f62224446880b02e601240bb81c2802715ec009857901e7095c1aa8a66811f11a41af408594ea2514201406f8c8e190c07184871bbe2d3455088c3152e040454282ed11c6362c45580170635018e1d18670807b3114135813f19cd00ee23b8489197500863f6801b8e3e3a8a00cc9630b29004e2bd8063004215e4009808f003625c44bd88ab14161c6c4438a6d1a2a00ec54484cf16ca13341fc840b144600640f584330222047c123882d094a14b401e80d3105d00ee03185790026006c4bd8a6d1a2a25e4526886d0e3625c450588ab011e008423b8485007603cc23c84851a2a105c093866f09a2060457d85c5076a070201dc0e3062e05541a0832108be006200dc08f002615e40318021026e006c03781d711c6239c47488ab14ea29340d5866300ca00ec07981d11b4625846da403b826e20cc071831707ea055439c88a9007602141a18017063d075e01080630af2004c09b801b00de023c68a84cf16ca13341fc840b144602ac0f5843303ae0446032811101e5075e08f81ab12961c6c443882d094a091c01e81ec8357383c027c66f0ce2191402740ab862e114c6f880aa80df05cc20b8a891baa2a64472838f0746290c4cb892f0b8a170c0e081c50ef201bc098c3bd02ed006e04780130af2018c0108477090a006c07980e3062e04c439c88e70696251a098c47908fe0c5c6f880c50e721344139839481e703cc0ee806502622e5c4b081a716e901963318179057d006e23c847f090a04dc496841700ca293c26888e511ce23a4521899714ea2934093867115f60e3c32885c50b86006c0e04065882e11e423f8485026e03140f583b5076e019209bc73d067a3842032c861125a01944a5894310da265c0e08ea90b961de2032c66f0ce20e3c32885c50b860192062c47908fe0c5c6f8845f0157398c39c408f8af2053401080130b0e018c2bc8487007234542678b65099a0fe42058a230fba25c44bd88ab14161c6c09b801981c60c5c22983f502aa230c57d81191226362c00c8017060e0c2418f838f0f3100e60a68a888027008400980ab097200e4062404f8746) (ReplayFast.packedGroup 6 0xb34167868507ae0ecc5604001800e00040128013000600cc01f8ba101821c1c5ef81030cc6025c04581a30081025e003801303e6239c68a899b004a017c20b81e71aa100fe003801300020094001803300c201f401f89ad12f20a6c39d8bdf02061c1c0d1866300832d9c689803c807f000c0038001004a004c03e806103e6239c68a899b128a00cc02f8155057604546548aa117be068c5b381b10cde079c32083f91979009600981f311ce07fc68a800d135a25e42258ac108f21154171400d9a2a004c01283fb1951000e00080070026270c416811f090a07cc42289ad05a2220c531897907fe102c39d844b0e0a208456084330862091c1a680490549000600680030026000401980071742030437e837117be32ec23b8291021100360018013000200cc02f806100fa003414d873b06e22f7c37e82ab028604cc695400d802601f4030803312f625e438d8a4d02aa0454006866f0ce219043018cb702f6109c5b38b9f0346069c0078599005e061a006c041028a32da001c001000e017c00181591b322e844248a75135a0cf419286fd132e239c4bc81ff001a00d425c80710cb61fbc2f387e71612025c2ef8598806b07fc7218b0d04721a1457d84550415003600984171aa20a443be84550151000e009800701720dc4000806100fa000c1a486711296251438d8a5902aa1cec08a86fd040e34aa001c0130002001c05c801300fa01841b8822e800300340018001006a0c5c050403594ce275c39e83a3071e19244bd8b4d0e36036a000c0350001000e006809b01820284000cd99064a0cf45d08001136e004c0ac884915e62e8435485288003004c0ac89ad12f22124579803f02de0004001840c8137003401a809b02aa26b44bc829b01430424101409b80be00d4318800d01361fbc32b8b108137004c039817f006a0034003848902de25ec5368dff099e074c1fc8230806b004c0398007013625ec01f873b133e242401a8325067a0034050884714ea21e447381ff1a0626dc009806700e62d4435486a70a462edc3be83cd129e086422a8d3a81431bf401a8325067a004c00380b900be036c1308981136e092c35486a70752148c5db80c68137004c38d8a6d1bfe055468181e8807f001c2448035064a0cf4586816f0fd205fc0aa8a8514ea118422a8220806b001c009833f0e7a118422a897b0e3629b406d8d04801b001c0ca8012800f017c0058007011a02bc003805f011a004c005807d001a048c06087f118b1003602f800d000e002c3fd863118ae00d401f8e3b056630fc4fa4035862e017c003808d0026002c03e87070e7a25c44bd896f12e622ac505871b136a2bcc0a981cf18da01dc294811906de0e944ff881f023a223471082f10682245c503400d80be001c0468013001601f40068033021e0e0c01a8071869230a201ac7fb1019001e0058007015e017c00385870fe2004c005807d02b221245798c6d06de14a403b89ad12f2265c52188471156316418b87370e0a1c044c583950fd2223c4c78e2105de0bb4206818f0a2607142028034800f017c0038013001601f40ac884915e61dc4521807101b210646f78631038e0714167885b02ca0ee46f5822d173e10b410240078026002c03e815910922bcc636836f0a5201dc4d689791486026c0068def032e216c0268e71054e0c944498737000e1b2436388348137002c02f809b0b0e1fc40fb801300fa03ea04dc013001601f40ac884915e631b41b78077135a25e44228abf108e282c02f83791b32030419283cd0132037c614817f0ff6026c23b819881370b6c26e81fd13ea108c05e882480bf004c12b805f018602c439e897b12e62294579899701660334015807f082a0b3404d8bf318860a740f689911935026e07980b3019a0384061809b0142017c4de409b8026095c058873d12e6265c06180b3019a00ac20a8d7112f6229403f82cf059a21b415b809b022102ce009825701621cf44bd8a6d0e3602cc18282bb057a345422240b38162004c12b873d12f61c6c0aa81151b3201fc05980c3016e017c079865b196e109c14140b18186095c009800b00fa02c4066803308321cf415b897b12e621b44528997059a0b3c6768d71022102c600980b10015030e12b80c300161cf44bd8a6d1a06034406980dd02c224e40bf81bd01e90586681801300ce048454880f5844e33fa068c0c30016004c12b873d12f629b4681871b067e036c0ee40c380be095c009807d01ea02cc07180f312721fd408f8c088167004c058c2571c6d017e12b801300be034440087ff001601f405880b30066033406187071cca25c44bd896f12e6282c38d89b515e6265c0e7815318da01dc294811906de0e946c589ff103e04746488b1517b6124c3bf874d15f504762e081611c0e0ac2061c013018606ba059c01301a22004005807d0182017c0688801001602c40cf83791a8e2fac13e83e3075211dc08e80d11002002c059801300fa095c42489ad14862bcc4bc8c6d00ee14a4399836f074a1bfc3818239119a215447c8177037e063c0c9851c823b004c0688801001601f412b8a3702a2045c08e86ff0e0605c41b7874907aa14ac1cd83ad12022414505899b06121dd43b0889e82e3045c009807d04ae1c5c503890f02fe10341ab890107e2282c1cd853b0611047606888010016095c009873312de))) (q (q (ReplayFast.packedGroup 6 0xdb43be87c90499012e02580470036038c003801300060004019837d021e156c03d805b02b229d44738945043e017c337405b802601f402d407b8002011c1be804b0ab6000c094405b8002011c1be804b0ab6006c00180130066043c003805f0cde016c4a5405f8c8206ea02dc0030036004c019810f0002011c1be804b0ab612cc071871b02aa04543908cd119d22ba405f8b970aba08b2025c0470036038c003801300060d54201855f08ce30a44a0808501ca019c03988ab02aa02b4573401b800e011c009800300020ddc00d80cd058a01fc20a83e304de0b3c4518907149a37941e28670803b1054009807f000e0d5420189e7129600741b68a6d044e2cb200dc007008e004c00d807f104e10540ac8c29123a21241aa8349085e0db4024c77103d60ecc167401b80020ddc02380030036156c145401b8006004c019800706aa006c5ef8c290002000c155801300660ddc030807d02660cac2598bd28037001c201894b0e36250443c8355008e000c0008469043a078c00d8151022a012402587270e3e12e40d6404b80020ddc663404988d2001c201894b10da0d54001841713aa071423b8cd88037004c001800100fa006c25c804880370004023800706ee006a024c721029206b2023c01300060004005807d0096038c0238c131092102415c8def15e61724024885b07ba30ca025c00b00020e04001804b019a03842458339035e0efc21583e718dd012e00080070096056a02bc64303dd012e0058013000e01f40eb40418c620902004c19b0ec635cc47240038002004c001800900fe129453a88e7197e001a004c0030002004c0048007016a04f44e180e300590026001811f0b0e000400480cd01a603740718007016a00b43388a7b129629b40b0803f8fda0e1c14740098006047c0008007016a055453a88e7128a34540d58671154200b2001c003001600fc20a801300fe000400480e306ee15fc1f1826f059e228c3b889ad149a23940ab866f048a2d9201fc0010012000c01f80e306ee038407183e304060a043b5403f8006002c000800901c603340708041000e29bc001800b1712252c536871b0002115c231803f1c0a390c461403f8006002c231845700262e2449f89b5128a24144a588870c96122400480e101ba034c107824f151e21c40fa87850fa21d8c4618d190242012c29440098006002c009800900fe10540ac884914ea1dc4579899711ce25141668ded000e06ac707877d10b6340c5b44009800200fc4e480030016002453780068013000c005803f0012000400980071712252c02b81150e42074c1be800b18ca0104101809505560cac58e405795ee001a01fc0070806252c38d8a6d0006002c0aa8159022e004c03981608013004c00383491ab2004c003800300160d24338894b1bfe001c0008721007e0d24338894b0e3609840008003001611941be855b0552002455e82fd163a0bec49d40098002000c005846506fa156c1d382f918021124198863f0012032416a82d3036900fe00980070006002c1a4867112961c6c51b8a6d128228f4505887908d22d04181821d03ca072c193803f00ae132c13c83ff129e2bec1ab89110a760c3a02bc1e508d2004c51b848104760544039812116a226a4557403f8006002c003800106fa006e3938cc68007000401f80cd01c6038400380b50006010410482330035000e00080b5082e0384001404186ee156c02d403f800200fc00380b5046608fa01fc00100260df400380b5007e01042ad80570e3e12bc5288203036e0c6202bc007000202d420b863a808300fc00080b5082e000e201894b128629b40158002807f000405a8417002601f41a486711282252c43c871b10da05440e28c8d046e05fc0c88249043900ae23d84570995001e000857e8007004c03e8a43132e07143bf81910e9a23ac428811a8003017c00080cd01c60384003802b000601043188285007e29841b381f903f605e40bd8397066a0c3434482950671010601580010026010439e8a6712e60f145798de4807f001c009802b082a01fc00080e101c6017c31882f308020db40b28e69078e0f82001c0070056000402f8003031600fc009802b00fe001c02088a9127209144eb4041802600ac00083cb07a619c457a8de4807f0384318840102fa194c020402b800e000407080e3019a017c009802b000600fc2c3811f090a07cc16888e7110625141ff84cd042210cc57682470c82171402080630ce2191458c83cb00ce03ea020c0e10c621fbc588403f802600040668007005600fc001c0070002004c03e80e7121225ec0018c6c807f038c07080a0800f00040668013001601f4003803f083201046d981f31736101a020c00101c2017c02087f100ae38ec255803f001618c432d840106b20f042d7842b0b320fa42b6818480af002c01f8419000e004c03e800101c2037406984a514d621245488a430ee22bcc42a81c7059e14ac1dc8bec8083002c01f8419000e0004070805f0fba01ec4b987fb0c620c7201fc0070002017c07180cd002600cc1c1858700ae31d2003c00101c2017c07180cd06e6001c06c80258ff618c42718c3d1645001e02f808d0026002c03e800101c603ac04c8b89128a2964482852b00070f4c39e4001800e000420a801300fe209c6cc8159123a0cf41928849135a10bc3b88979039a) (ReplayFast.packedGroup 6 0x8c00f8477091a136c1fc89630efa1d7c136807902d2025a011c023006500063b1801f0e0e0c5c39c897315e625bc4da897b1056230c07d883311fa03c473a89d9000214a2011c01f0046003418b87070c960b5a011c02300b202bc00f8707092e02f405f8071022a1cec4bd882b06a60bac01640238046192c00640238046007c383849700be01bc2bc821302da1154230873b07fe25c44b78973141626d4579849114be1f4c07d8083864a1e2407e406f8692255a02cc023082e007c0b6802380be02e402c80230afd01ae482886880b3007c006864b01050016002806a8077071410b81c0804702d4665401f806600ec02f8023011a007c006805900cf0a6c4bd897914da293410f4059829202b4057809101c602dc0238b6702260f2200ccac10031008e006803b062e192c4eb401f801a0d2401d80e900be007c085808c803f00341a4803b01d20c5c01189af0016012c4a08945128621e45058a59132e138420f80590e66006c00f405981d217c201dc03b017e099401d80ad017e2f8c4f0868d055a016405f80af01ce09fc06e405980de122401c800c8077019c006806f0822003403783490ce2251452c80590e761f1c01d8b91015d025e4308ea880b3019c006834900de12244d789d5129629b402c40678132025c033403b8dfa02b401d80e501210266037846108aa00341a489af127e26d44a2890514b201bc244800d0c9602b4049804b01d61bf437f8101021203944f08be30d1a0ab458e82fb05f2003c0dc827f013104064a18997128a241420b801b1722258c07d40eb89221f543b18733064a03ea037c101015a03ac0498beb1af6108c037822501120b82075c0ad0dfa03ac0a08a5101260d8404480e51af627846fa868c8203003402f82dd0119025e13e80ad012e2c9a02cc4cb07f2016403f82b481fb230c1cf892f134a0e941d88201062103ee3af88c304da23f41b789d880cf0524259806703b103d61b789ea810f035c1778320810b204c41f8084808f011c05b40838e0e021a000c001010503be0008ab280b3000402c40ed80023932075c001053d039e00082a281cb0004607409d80020272071c0011d4d03860008e5e81bf000420d40dd800239ba06dc0010e3903660008e1281a7000470a40d180023862066c0011c35032e0008e16819300046cd40c7800204ba061c001027103060008664817f000407e40bd80020e1205dc00106e902e6000838c816f000407640b380020572058c00113b902be00087bc8113000404440ad80020dea054c00107110286000812c813700041c840998002285a04bc00112610256000837e8127000409d409180022a1a045c00114550216000812480ff0004077407d8002202203dc001012101ce000809280e300040b1406f80022012033c00101120bec1ba836505aa2012032c3a50a55017e00080490b05016e1f58a60809700042be404981e60032019c0010b0500be00080fd067100b600086f2804f0cbc2978228803b000407e838909c62c8c2dc83bf0671006e2028c2c802725c44bd8879141621b4158819702cd00360008580800f28f46084003864a0cf41914001805a012420a8003005a016c024841707f2001c009801d01c6003400d8c29071e180c0ac8a75128a018c33788e7028e34542018001006601bc0258101154224bc03285bf173e08b47008027021a07ec2f68a1d005e061c095404b809200b402d801b000e000c0008013098a02ea024c00700260074071800d003600b4614838f02b229d44a280630cde239c68a884915e629c40828aa0805b004c006801b003a038c0ac88490ee2000c005802d08322fcc15c805d0812053c2e481a10296217a016c007001a0074071815914ea25142018003000227f200ec00d0036004c025802d082a007402483c51bca242438d88a514da055c166834516c90126025802d082a006c003800d0ce229ec4f3894b068a290200ec04b005a007420a801300b6006c0068159123a209c424847908fe0122016c01b000e00340018001002600cc01680cd1851016e003800d01c201c2025c01b000e0004005838b0196012c20c800d000e19c4614894b07c622945a3404b8006004c01980cd0002006c003838b019630a4006c01b000e000c000801300fa01fc0058033001a043c0258a7511ce016c05d84cc80b7004c03e800b00b60ffc006807300ce01fc00d84c503a9012e00d801300fa002c02d83ff00e60034033840b1aae012c001807f0066043c066800700020b0415d815507ee0e8c1c789a9118604646c580bb060a32a44398b4d1296238c0f8866f1156110c323878f0641016e006801b002601f4005800700b6212453a899711ce251468a84d10ce219bc0318aa1071e057a02dc003002601f403f8033001a043c066801b0016001c039800102aa362c02f80bb060a04f454c899f0746016a02fc01300e6006c001807f00660334003807d001605546c5800d07ee345423f88e511d22a644cb8a4d0ce2018c02dc38f1cf22d32025c00d000e004c03e800b00360d54233813c801b000c009807f0066033400d807d0016001c0308001005a19c44a5871b14da0554006811517be068c02383f90372133c0fd8b5e808f068c1498a1d044616bc6bc401b8026001c00180470036038c025807f104e056420a889908a6117c424891d132e)) (q (ReplayFast.packedGroup 6 0x296452681370ce2018c0b9892d071e19442e285c3038a07043bc80150261007e022800c80370004004801f00421194331801a804f07e40444021801a00245908a4f0692190400d401f800202b40048149097200b43978cbb1656039415689e10d19006e00080ad029212e413481f903f6006a004c033001a000400f8317004200240258a670e7a275c1aa83a3071e25ec4b98649001e21b44528997125e10643be899118f5002600680010042007c18b8a6706aa1fc40044021801a007c18b829b14ce275c4bd897907460e3c3248a6d149a013c2ca82591542033a00fc033005600e4010801f0095008600087f1015202fc2718b2314aa0efc1e08026803f00340108081083200ac1a480350ce2252c4a2894310da24144cb8b0b0a5210843be877f0d5a007c01f40398072012a024c00d090a0c4c4548a99145e0e8c1c7833d0c92398201cc0490042106401589f70102291c23d8481007101260068021069219c4017c25f009500ae010802b005d00fe000841901fd00be00680b504ae0d54338894514b21ccc4a1899708321df402580010d4e252c4368419005e251448280811032065c6e38528805f01a473f402b801a008420980490806252c536802b005e15ec00684031286265c4a28905129621b40408197038e35c403b8ced151500be047800c8043017c007800d00be00842428417005e02fc01f8dd515122a641d1838f11ce19244978126807f000401f402f804200cc006848506921044338831308aa251410d825d14b20b7a010c0bd004a00bc006805f082e0d2403e894b128a29b452c80211722299c020821b0e760c9435387e880430004010404d80021cba022c41705c9010e03a8c78802f0b34164801704f501060ff8c31099d000e040852912122bcc43688a512e6000c39e403983d60ed41db8b7a806b05ac0358064805b0004392823c804b000413f828104fa0284395824a804701fc068401f8e1a1d4200dc001029212e404480ef016e02fc1558cbb06ca1c94185400f800202e462f4009800212a404a8b22800b21840b98042800300cc0028001082a05b401980010096003400d8149000a1054004801f01be1cf44bd897312f229b45798997149a1df44b187630ebe008c01284c9154223f40078ddf074a2762012c00d0036012c004801f0046000400284150292037c39e8973132e1df43b1896312f229344bd88a508fa1f240078897118609c46c682c900da3642011c0bf004603046688712803f0014006834914ce19c410d8325129625145368a59006a1cea004c01f0011008e05f80cc8013003400080050036105402f814d00720024551847d00ce05d200fc005001a0d240a680391722299c0ff847d067a0c94136401b801a0014244846d000100665ba8b9d0181004e1d28c630b3e0c1a008c31706650016019800b000a007c000841900be0c5c39e897112f625cc4528af3132e258c3bf801b0efa1d7c02580810a5201dc2108055059a14ac026802c800b15fc02f87fb003e00040058419062e001404687070e6a25cc4cb80410002002c20c801f062e017c002808d0e0e1cd44b9899712c625ec452814f15e625c450588ab01d22ee429a8579010201dc3df801100ba355c0418044800b007c18b800100be1fec0058419000a18c4161873c800b007c18b800100161064074857901021cf4106825b12e225ec00c887910da13840b5800500250066000800b12e6265c00d84190efe258c00f831701d225c4455853500be0e841d88cab003211645f7401f80be02a400f87f9004602d42718b23094e15142dc40238afe007e000800b0832017c00f8023004a0234383873b12e225ec4b988a515e6265c0a789630efe006c3be875f0096020403b8421124614ac1dd802d874a32ac1c78056804b002c02f801f004602fc00084190c9619bc5c78941129625144a187630ebe1d844368905132e1dfc025808100ee10840e281c7031e05941de85a714c232ac30181ee804702fc0548024803f017c00683490ce2251452c801f0fba023200fc0010016106400683490ce2250c4cb877d0ebe006c3bf8963128a24144a5886d1282017c325804b010232342108b0b038a05ac655818f03dd003e10a8666800300cc01180c3003e1c1c02f802d001602bc2438059062e003439c897b14da2194071804b0002077c50e817d02f233346728bb30ba232d46d184bb001e0fb40d44001804600b4005801f090e1c1c02c83170e7225ec536804b12e6265c1fc81b90992258c3be842d08be1d7c0004059818602f4076800d017e1cec1a48ad4805b007c13a802c808b0dac368402d803e1c1c016804b00be008c05c880d0ff6041c18b873912e6265c00d8af300ee25e4526897b105621b44b888ab15a203dc03186470c86225c446859510c6216402c806f17b60bb440a834f008a021415280d70d023882037c77f02623aa202cc48d051900b600f8275017a008c061805f005a02fc038808900e607e406c82290c6e2c9c0c4402d8096008c00680bd003e1c1c1a4867115b225044a58945127e250c43c886d120a26d44cb801b005a0164323864300de0fe426d85b904fa2c9c05982e880df0c9419e877d186a1d7c1d2807911fa276202cc325067a1f543e9875f0ec201e43f488fd13b20f4c14385ff0f1a087413683ab030100b600d8325067a) (q (ReplayFast.packedGroup 6 0xea4019829b12f625cc4528a6d132e00bc010877d00aa000c65580a71b5d000e003800f00be000c00b80af00f600a403e80c304d611dc004805b0022002c045808d00660a6c4bd8a6d005e01544b989970efa008457983a90ece171c5608523130a03d200bc00f000e00cc00e801b003202fc00b80c6803b00540098033000200340548595003a035404e80c501922b04022802a803b003c05f80e0803300cc00c801b8092252c4a28a6d14b2011a00cc00f006602fc03880bd0072001200bc04314c1005602c80028027015c001400f806a000a003c6030007005c061807d0006013403c807b0026003c01980ad015e1cf400e806512e2001c037400f802e000c00980c300fa01e413481e3007603a410e88791282003a009c079009a01f405d8015028201b2001c04b002e00940148033004e0a6c00f897b12e62294579800300c20174036852b0a5200e405283570b82027c16640038066005c0128029053625cc4cb89711416009c00f83170186000c01c806b0efa0fbc2e18013056217d40514003802e0094014807d0186006400e801b0122000c0fd80c0803302bc03f8018803700cc00b802500520a6c4b9899712e228f4013801f062e002403e80650f5a02cc3c0801b0b7e170c3be83f900b6019c041809704a608aa014c009017e012c014802d00e601dc04680b9045202c40fc808100d20efc04b85d1066e01f4061830d00c61b642b7402d805202fc004807d018609a404d803d04d607ec01f83a701720a242d88036805302fc03e806d03f202d46d14027928a296414d894514b20b644a18997129629b4004807d018602fc018873d0e76112c057833d0e0a235402d826b14c21fa43be8477172e263c01785bf01f20e7401640258066003c4a5894514da2964055808f089a0144029802a802f009c019800f0003251452c829b128a29644a58093004a067439e873b064a000435580ad007229b445280ab0082222c00b402581760134049805d004a02dc03a82e8804f009c007894b128a29b452c808500ba011c05e8033011e00ac01483f904f2113402980bf0132031c0384047818a021c047804700650126006813712f629b4044808f01910016024800480830104002401380260012055c1ff0009011e05580048007000c02340c995420012062c147000900f6001803c801b06ac0064001800226da060c003037102e600181c8816f000412540b580062c12059c135001902c600181d0815f000c07140ad8006037a054ce0f0019029e00089928147000449b40a19152001204ecd030009026e0018bb28133000c06d40979bba003204ac00301a5024600180c8811f3454002408d8002344a045c00312c102266548004810f2dac002408598fa0012041c00300021f92040c003143901fe0018b6680fb0004331407b800226f203cc001097101de00084b080eb000c2134073800212da037c001144d01b600180c080d70e4c002406980062dd2033c00303c1019600287310019018e000872280bb000c057405b8116001202cc3a30019015e1c7800c80ab114c002405388aa0012028c4790009013e2408004808b11ec0024043800605e201fc003034900ee232800480731054002403586920032017c4c9000900b60008768805713340024029899e0012013c4850009008e001807a8043318c002401f8cda003200ec4670009006e0008317126e19441d2893511ee0a6c4b888ab141628f4043831104a21eb200cc001000602bc00880e31a262e5c04e8113109d005600080030972052406680bb0196008c1354011800600245ce80c101c6287438c81b88013000c0be8008801f19c4006400b8006038c005800916e9002e001817d0b2e038c5cb80188013000c00081791aee0afa002c00b0007000400180050fe6026c5cc4005801a000400784190012198c00184ab018609ac0c68005062e109439e804b12f625cc040886d114a2bcc4cb81c30086015416680650a521df40bb83df0d62171c42889870ed10016000800d0012198c00184ab018609ac007804b0152020400280bf003a01c43f884db00a2028c1f4802900b606ca002c001001a003c20c80090cc6000c25580c304d606341a48aa4800700142bd800d000200541c783a3001e000c2098009062e0a6c4eb8e7b12e50016019800f0102000c209829b002227dc4bd897308a6117c1b68004802b003400780031baa3684217845f003e012a001c04b001a0004004803300360e3c1d1800f002a104c001825f014d00164368af30009006e00d804a802b000400a80bf0012030c33184b90e5e02ec07089bd005a0504595805307e606cc2ee80b0803f00340078081082619c44a5894510da29b448281c5000a0f64267401b801a003c12f8670800b003c04080150826002400288c2802b00cc00683490ce200bc007c0010012005405c801b001a0054079800e80371fcc40640158002002420b801b002a198c061801f006600844a5894514da29642678477018a04fc05e80bf011201c2010c001001a006c0048015003e00cc061866f0ce2018c301838f126e1714010802701aa3452013c45f082e2a84055817312f621b401d4021817a02fc06c802700e1007e006834908aa1184338894b128a29b452c80331a2a113200ac001001a006c20b8009003e00cc52784d111ca239c4748a43132e) (ReplayFast.packedGroup 2 0x3800f000601b4000807d03f20252000c00f0006017401c8023018e01840198005015a0004050873d001a013c022897b12e6230c45289970efe0eec167400380be004c00a800f000e005c061807d001202bc008805b04d601ec23b808d0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700462 : (runProg 6 (evenMask 217) (s700462,get4 s700462 0) p700462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h39 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3312 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z666 u73 73) u109 109),Z1402,Z2300⟩,⟨⟨Z161,Z3460,Z161,Z161⟩,Z922,Z1559,(R u49 Z2490 49)⟩,⟨⟨Z289,Z3653,Z289,Z289⟩,Z1077,Z1753,Z2791⟩,⟨⟨Z500,Z3847,Z500,Z500⟩,Z1236,(R u104 (R u103 Z2065 103) 104),Z3105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z697 u16 16),Z1428,Z2348⟩,⟨⟨Z190,Z3512,Z190,Z190⟩,Z944,Z1584,(R u113 Z2558 113)⟩,⟨⟨Z314,Z3701,Z314,Z314⟩,(R Z1119 u24 24),Z1818,(R u103 Z2823 103)⟩,⟨⟨(R Z538 u9 9),Z3866,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1272 89),(R u41 Z2124 41),Z3175⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3388,(R u1 Z92 1),(R u1 Z92 1)⟩,Z742,(R u25 Z1466 25),Z2382⟩,⟨⟨(R u65 Z226 65),Z3559,(R u65 Z226 65),(R u65 Z226 65)⟩,Z989,Z1605,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z342 103),Z3759,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1162,(R (R Z1922 u97 97) u109 109),(R u104 Z2876 104)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3897,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u89 Z1317 89),(R u41 Z2181 41),Z3225⟩⟩,⟨⟨⟨Z141,Z3428,Z141,Z141⟩,Z769,Z1512,Z2427⟩,⟨⟨Z262,Z3614,Z262,Z262⟩,Z1036,(R (R Z1656 u80 80) u94 94),Z2742⟩,⟨⟨(R u104 Z398 104),Z3801,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1190,(R u104 (R u103 Z2007 103) 104),(R u60 Z3005 60)⟩,⟨(R Z617 u80 80),(R u25 Z1357 25),Z2221,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3316 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z676,Z1406,Z2333⟩,⟨⟨Z173,Z3488,Z173,Z173⟩,Z926,Z1563,(R u113 Z2507 113)⟩,⟨⟨Z293,Z3660,Z293,Z293⟩,Z1084,Z1758,Z2802⟩,⟨⟨(R Z509 u73 73),Z3852,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1241,(R u104 Z2071 104),Z3119⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z718 u80 80) u94 94),Z1437,Z2367⟩,⟨⟨(R u1 Z199 1),Z3524,(R u1 Z199 1),(R u1 Z199 1)⟩,Z967,Z1588,(R u49 Z2587 49)⟩,⟨⟨(R Z326 u39 39),Z3722,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1124,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u103 Z2830 103)⟩,⟨⟨Z547,Z3871,Z547,Z547⟩,Z1288,(R u105 Z2144 105),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3394,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z746 u16 16),(R u89 Z1486 89),Z2389⟩,⟨⟨(R u65 Z238 65),Z3577,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1011 u24 24) u52 52),(R (R Z1628 u24 24) u64 64),(R u49 Z2694 49)⟩,⟨⟨(R u103 Z346 103),Z3763,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1167,Z1941,(R u60 Z2957 60)⟩,⟨⟨Z593,Z3903,Z593,Z593⟩,(R u89 Z1324 89),(R u41 Z2185 41),Z3230⟩⟩,⟨⟨⟨Z149,Z3436,Z149,Z149⟩,(R Z774 u80 80),Z1516,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,(R Z1041 u116 116),Z1724,Z2746⟩,⟨⟨Z471,Z3821,Z471,Z471⟩,Z1197,(R u104 (R u103 Z2011 103) 104),(R Z3025 u57 57)⟩,⟨Z622,(R u89 Z1370 89),Z2264,Z3262⟩⟩⟩,⟨⟨⟨⟨Z35,Z3320,Z35,Z35⟩,Z689,(R u60 Z1410 60),Z2340⟩,⟨⟨Z178,Z3498,Z178,Z178⟩,(R Z931 u81 81),Z1570,(R u49 Z2527 49)⟩,⟨⟨Z298,Z3666,Z298,Z298⟩,Z1101,Z1773,Z2815⟩,⟨⟨Z518,Z3856,Z518,Z518⟩,Z1247,(R u41 Z2086 41),(R Z3130 u57 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z722 u94 94),(R u25 Z1452 25),Z2371⟩,⟨⟨(R u1 Z206 1),Z3533,(R u1 Z206 1),(R u1 Z206 1)⟩,Z971,Z1595,(R u49 Z2591 49)⟩,⟨⟨Z331,Z3747,Z331,Z331⟩,(R (R Z1143 u94 94) u118 118),(R Z1868 u116 116),Z2840⟩,⟨⟨(R Z560 u73 73),Z3877,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u25 Z1292 25),(R u105 Z2148 105),Z3185⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,Z761,(R Z1497 u94 94),(R Z2408 u39 39)⟩,⟨⟨Z250,Z3601,Z250,Z250⟩,Z1016,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2705⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3769,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R Z1171 u24 24),(R Z1945 u40 40),(R Z2971 u57 57)⟩,⟨⟨Z600,Z3910,Z600,Z600⟩,(R u25 Z1343 25),(R u105 Z2198 105),(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z153,Z3445,Z153,Z153⟩,Z894,Z1520,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,Z1046,Z1728,Z2750⟩,⟨⟨Z477,Z3827,Z477,Z477⟩,Z1228,(R u104 (R u103 Z2057 103) 104),(R (R Z3048 u121 121) u124 124)⟩,⟨(R Z640 u9 9),(R u89 Z1380 89),(R u41 Z2281 41),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3324,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z693 u16 16),(R u60 Z1414 60),Z2344⟩,⟨⟨Z183,Z3506,Z183,Z183⟩,Z936,Z1579,(R u49 Z2531 49)⟩,⟨⟨Z303,Z3675,Z303,Z303⟩,Z1115,(R (R Z1787 u33 33) u39 39),(R u103 Z2819 103)⟩,⟨⟨Z530,Z3861,Z530,Z530⟩,(R u25 Z1256 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3140⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,Z737,(R u25 Z1459 25),Z2375⟩,⟨⟨(R u1 Z213 1),Z3543,(R u1 Z213 1),(R u1 Z213 1)⟩,Z981,Z1599,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z335 103),Z3755,(R u103 Z335 103),(R u103 Z335 103)⟩,(R (R Z1147 u94 94) u118 118),Z1891,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,(R u25 Z1296 25),(R u105 Z2152 105),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R u65 Z126 65),(R u65 Z126 65)⟩,Z765,Z1508,(R u103 Z2417 103)⟩,⟨⟨Z258,Z3609,Z258,Z258⟩,Z1021,Z1650,(R u113 Z2726 113)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3778,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1182,(R Z1950 u40 40),(R (R Z2993 u121 121) u124 124)⟩,⟨(R Z613 u80 80),(R u25 Z1353 25),(R u105 Z2208 105),Z3239⟩⟩,⟨⟨⟨Z157,Z3452,Z157,Z157⟩,(R Z907 u17 17),Z1555,(R u104 Z2472 104)⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,Z1070,(R Z1737 u33 33),Z2754⟩,⟨⟨Z496,Z3831,Z496,Z496⟩,Z1232,(R u104 (R u103 Z2061 103) 104),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨Z646,Z1394,(R u41 Z2289 41),Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3313 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z669 u73 73) u109 109),(R u60 Z1403 60),Z2329⟩,⟨⟨Z162,Z3464,Z162,Z162⟩,Z923,Z1560,(R u49 Z2495 49)⟩,⟨⟨Z290,Z3654,Z290,Z290⟩,Z1078,Z1754,Z2792⟩,⟨⟨Z501,Z3848,Z501,Z501⟩,Z1238,(R u104 (R u103 Z2066 103) 104),Z3107⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,(R u1 Z44 1),(R u1 Z44 1)⟩,Z702,Z1431,Z2349⟩,⟨⟨Z191,Z3514,Z191,Z191⟩,Z953,Z1585,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z317,Z3703,Z317,Z317⟩,Z1120,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u103 Z2827 103)⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,(R u89 Z1273 89),(R u41 Z2125 41),Z3176⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,(R u1 Z99 1),(R u1 Z99 1)⟩,Z743,Z1471,Z2385⟩,⟨⟨(R u65 Z231 65),Z3560,(R u65 Z231 65),(R u65 Z231 65)⟩,Z997,Z1606,(R u49 Z2686 49)⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,Z1164,Z1924,(R u104 Z2886 104)⟩,⟨⟨(R Z589 u44 44),Z3898,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u89 Z1318 89),(R u41 Z2182 41),Z3226⟩⟩,⟨⟨⟨Z146,Z3430,Z146,Z146⟩,(R Z771 u80 80),Z1513,(R u103 Z2428 103)⟩,⟨⟨Z263,Z3615,Z263,Z263⟩,(R Z1037 u116 116),(R (R Z1658 u80 80) u94 94),Z2743⟩,⟨⟨(R Z400 u80 80),Z3803,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1191,(R u104 (R u103 Z2008 103) 104),(R u60 Z3006 60)⟩,⟨Z618,Z1366,Z2256,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R u65 Z20 65),(R u65 Z20 65)⟩,Z679,(R u60 Z1407 60),Z2337⟩,⟨⟨Z175,Z3493,Z175,Z175⟩,Z927,Z1567,(R u113 Z2511 113)⟩,⟨⟨Z295,Z3661,Z295,Z295⟩,(R Z1093 u81 81),(R Z1760 u97 97),Z2805⟩,⟨⟨(R Z510 u73 73),Z3853,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1242,(R u104 Z2076 104),Z3120⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z719 u80 80),(R Z1444 u124 124),Z2368⟩,⟨⟨(R u1 Z200 1),Z3528,(R u1 Z200 1),(R u1 Z200 1)⟩,Z968,Z1589,(R u49 Z2588 49)⟩,⟨⟨Z328,Z3724,Z328,Z328⟩,Z1127,(R (R (R Z1844 u40 40) u44 44) u52 52),Z2831⟩,⟨⟨Z548,Z3872,Z548,Z548⟩,(R u25 Z1289 25),(R u105 Z2145 105),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z747 u16 16),(R u89 Z1490 89),Z2392⟩,⟨⟨(R u65 Z239 65),Z3582,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1012 u24 24) u52 52),(R (R Z1629 u16 16) u64 64),(R u49 Z2698 49)⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,Z1168,Z1942,(R u60 Z2958 60)⟩,⟨⟨Z594,Z3904,Z594,Z594⟩,(R Z1340 u94 94),(R u41 Z2186 41),Z3231⟩⟩,⟨⟨⟨Z150,Z3437,Z150,Z150⟩,(R Z775 u80 80),Z1517,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z272,Z3619,Z272,Z272⟩,Z1042,Z1725,Z2747⟩,⟨⟨Z472,Z3822,Z472,Z472⟩,Z1198,(R u104 (R u103 Z2012 103) 104),Z3043⟩,⟨Z632,(R u89 Z1371 89),Z2267,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3321,(R u1 Z36 1),(R u1 Z36 1)⟩,Z690,Z1411,Z2341⟩,⟨⟨Z179,Z3500,Z179,Z179⟩,(R Z932 u81 81),Z1571,(R u49 Z2528 49)⟩,⟨⟨Z299,Z3668,Z299,Z299⟩,Z1102,Z1774,(R u103 Z2816 103)⟩,⟨⟨Z519,Z3857,Z519,Z519⟩,Z1249,(R u41 Z2090 41),(R Z3131 u57 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z723 u80 80) u94 94),(R u25 Z1453 25),Z2372⟩,⟨⟨(R u1 Z207 1),Z3534,(R u1 Z207 1),(R u1 Z207 1)⟩,Z972,Z1596,(R Z2600 u52 52)⟩,⟨⟨Z332,Z3749,Z332,Z332⟩,(R Z1144 u118 118),Z1871,(R (R (R Z2861 u40 40) u52 52) u64 64)⟩,⟨⟨(R Z562 u73 73),Z3878,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1293 25),(R u105 Z2149 105),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R u65 Z117 65),(R u65 Z117 65)⟩,Z762,Z1502,Z2414⟩,⟨⟨Z251,Z3603,Z251,Z251⟩,Z1017,Z1637,(R u113 Z2718 113)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3771,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1172 u24 24),(R Z1946 u40 40),Z2989⟩,⟨⟨Z601,Z3911,Z601,Z601⟩,(R u25 Z1344 25),(R u105 Z2199 105),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z154,Z3446,Z154,Z154⟩,Z895,Z1523,(R u104 Z2463 104)⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,Z1056,Z1731,Z2751⟩,⟨⟨(R Z480 u9 9),Z3828,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1229,(R u104 (R u103 Z2058 103) 104),(R (R Z3049 u121 121) u124 124)⟩,⟨(R Z641 u9 9),(R u89 Z1381 89),(R u41 Z2282 41),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3325,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z694 u16 16),Z1415,Z2345⟩,⟨⟨Z184,Z3508,Z184,Z184⟩,Z941,Z1581,(R u49 Z2532 49)⟩,⟨⟨Z305,Z3677,Z305,Z305⟩,(R Z1116 u24 24),(R Z1789 u33 33),Z2820⟩,⟨⟨Z531,Z3862,Z531,Z531⟩,(R u25 Z1257 25),Z2117,(R (R Z3156 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,Z738,(R u25 Z1460 25),(R Z2376 u109 109)⟩,⟨⟨Z218,Z3553,Z218,Z218⟩,(R Z985 u81 81),Z1601,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z336 103),Z3756,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1148,(R (R Z1897 u33 33) u39 39),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,(R u25 Z1297 25),(R u105 Z2153 105),(R (R Z3210 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R u65 Z127 65),(R u65 Z127 65)⟩,Z766,Z1509,Z2418⟩,⟨⟨Z259,Z3611,Z259,Z259⟩,Z1023,(R (R Z1653 u80 80) u94 94),Z2736⟩,⟨⟨(R u104 Z389 104),Z3784,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1185,(R u104 Z1965 104),(R (R Z2996 u121 121) u124 124)⟩,⟨(R Z614 u80 80),(R u25 Z1354 25),(R u105 Z2209 105),Z3240⟩⟩,⟨⟨⟨Z158,Z3455,Z158,Z158⟩,(R Z908 u17 17),Z1556,Z2473⟩,⟨⟨Z286,Z3647,Z286,Z286⟩,Z1071,Z1749,Z2759⟩,⟨⟨Z497,Z3832,Z497,Z497⟩,Z1233,(R u104 (R u103 Z2062 103) 104),(R u60 (R (R Z3076 u44 44) u52 52) 60)⟩,⟨Z647,Z1399,(R u41 Z2293 41),Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3314,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z670 u73 73) u109 109),(R u60 Z1404 60),Z2331⟩,⟨⟨Z165,Z3465,Z165,Z165⟩,Z924,Z1561,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z291,Z3656,Z291,Z291⟩,Z1082,Z1756,Z2794⟩,⟨⟨Z503,Z3849,Z503,Z503⟩,Z1239,(R u104 Z2067 104),Z3108⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R u1 Z45 1),(R u1 Z45 1)⟩,Z704,Z1432,Z2354⟩,⟨⟨Z194,Z3515,Z194,Z194⟩,(R Z960 u17 17),Z1586,Z2575⟩,⟨⟨(R Z322 u39 39),Z3704,(R Z322 u39 39),(R Z322 u39 39)⟩,(R Z1121 u24 24),(R (R Z1840 u40 40) u44 44),Z2828⟩,⟨⟨Z544,Z3869,Z544,Z544⟩,(R u89 Z1277 89),(R u41 Z2126 41),Z3177⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R u1 Z100 1),(R u1 Z100 1)⟩,Z744,(R u89 Z1484 89),Z2386⟩,⟨⟨(R u65 Z232 65),Z3561,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1003,Z1607,(R u49 Z2687 49)⟩,⟨⟨(R u103 Z344 103),Z3761,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1165,Z1931,(R (R Z2888 u116 116) u118 118)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3901,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u89 Z1322 89),(R u41 Z2183 41),Z3228⟩⟩,⟨⟨⟨Z147,Z3433,Z147,Z147⟩,(R Z772 u80 80),Z1514,Z2435⟩,⟨⟨Z264,Z3616,Z264,Z264⟩,(R Z1038 u116 116),Z1712,Z2744⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,Z1195,(R u104 (R u103 Z2009 103) 104),(R u60 Z3007 60)⟩,⟨Z620,(R u89 Z1368 89),Z2258,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,Z680,Z1408,Z2338⟩,⟨⟨Z176,Z3495,Z176,Z176⟩,Z928,Z1568,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z296,Z3663,Z296,Z296⟩,(R Z1094 u81 81),(R Z1762 u97 97),(R Z2808 u39 39)⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,Z1244,(R u104 Z2082 104),Z3121⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z720 u80 80) u94 94),Z1447,Z2369⟩,⟨⟨(R u1 Z201 1),Z3530,(R u1 Z201 1),(R u1 Z201 1)⟩,Z969,Z1593,(R u49 Z2589 49)⟩,⟨⟨Z329,Z3735,Z329,Z329⟩,Z1133,(R u104 Z1855 104),(R u103 Z2832 103)⟩,⟨⟨Z555,Z3874,Z555,Z555⟩,(R u25 Z1290 25),(R u105 Z2146 105),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z748 u16 16),(R u89 Z1491 89),Z2398⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,(R (R Z1014 u24 24) u52 52),(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2699 49)⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,(R Z1169 u24 24),Z1943,(R u60 Z2959 60)⟩,⟨⟨Z595,Z3907,Z595,Z595⟩,Z1341,(R Z2195 u44 44),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z151,Z3439,Z151,Z151⟩,Z776,Z1518,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z275,Z3620,Z275,Z275⟩,Z1044,Z1726,Z2748⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,Z1199,(R u104 (R u103 Z2013 103) 104),Z3044⟩,⟨Z634,(R u89 Z1378 89),(R Z2270 u124 124),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,Z691,(R u60 Z1412 60),Z2342⟩,⟨⟨Z181,Z3503,Z181,Z181⟩,(R Z933 u81 81),Z1572,(R u49 Z2529 49)⟩,⟨⟨Z300,Z3670,Z300,Z300⟩,Z1112,Z1775,Z2817⟩,⟨⟨Z522,Z3859,Z522,Z522⟩,Z1250,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3133⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3361,(R u65 Z71 65),(R u65 Z71 65)⟩,Z724,(R u25 Z1454 25),Z2373⟩,⟨⟨(R u1 Z211 1),Z3536,(R u1 Z211 1),(R u1 Z211 1)⟩,Z979,Z1597,(R u113 Z2612 113)⟩,⟨⟨(R u103 Z333 103),Z3752,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R Z1145 u94 94) u118 118),Z1880,(R (R (R Z2862 u24 24) u52 52) u64 64)⟩,⟨⟨(R Z564 u73 73),Z3880,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1294 25),(R u105 Z2150 105),(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R u65 Z118 65),(R u65 Z118 65)⟩,Z763,Z1503,Z2415⟩,⟨⟨Z255,Z3604,Z255,Z255⟩,Z1018,Z1639,(R u113 Z2720 113)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3773,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z1173 u24 24),(R Z1947 u40 40),Z2990⟩,⟨⟨Z606,Z3915,Z606,Z606⟩,(R u25 Z1345 25),(R u105 Z2200 105),(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z155,Z3447,Z155,Z155⟩,Z896,Z1525,Z2464⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,(R Z1067 u17 17),Z1732,Z2752⟩,⟨⟨(R Z483 u9 9),Z3829,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1230,(R u104 (R u103 Z2059 103) 104),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩,⟨(R Z643 u9 9),(R u89 Z1383 89),(R u41 Z2287 41),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3326,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z695 u16 16),Z1425,Z2346⟩,⟨⟨Z185,Z3509,Z185,Z185⟩,Z942,Z1582,(R Z2548 u52 52)⟩,⟨⟨Z306,Z3697,Z306,Z306⟩,(R Z1117 u24 24),(R (R Z1791 u33 33) u39 39),(R u103 Z2821 103)⟩,⟨⟨(R Z533 u9 9),Z3863,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1261 25),(R u41 Z2122 41),(R (R Z3157 u109 109) u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R u1 Z90 1),(R u1 Z90 1)⟩,Z739,(R u25 Z1464 25),(R Z2377 u109 109)⟩,⟨⟨(R u65 Z221 65),Z3555,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z986 u81 81),Z1602,(R Z2626 u116 116)⟩,⟨⟨Z340,Z3757,Z340,Z340⟩,Z1159,(R u103 Z1900 103),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64)⟩,⟨⟨Z579,Z3893,Z579,Z579⟩,(R u25 Z1298 25),Z2169,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3424,(R u65 Z128 65),(R u65 Z128 65)⟩,Z767,Z1510,(R u103 Z2425 103)⟩,⟨⟨Z260,Z3612,Z260,Z260⟩,Z1026,(R Z1654 u94 94),Z2737⟩,⟨⟨(R u104 Z392 104),Z3787,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1187,Z1968,Z2999⟩,⟨Z615,(R u25 Z1355 25),(R u105 Z2211 105),Z3241⟩⟩,⟨⟨⟨Z159,Z3456,Z159,Z159⟩,Z920,Z1557,(R u104 Z2475 104)⟩,⟨⟨Z287,Z3649,Z287,Z287⟩,Z1072,Z1750,Z2787⟩,⟨⟨Z498,Z3842,Z498,Z498⟩,Z1234,(R u104 (R u103 Z2063 103) 104),(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u64 64)⟩,⟨Z652,Z1400,(R u41 Z2294 41),Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z3315 u124 124),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,Z671,Z1405,Z2332⟩,⟨⟨Z172,Z3467,Z172,Z172⟩,Z925,Z1562,(R u113 Z2506 113)⟩,⟨⟨Z292,Z3658,Z292,Z292⟩,Z1083,Z1757,Z2796⟩,⟨⟨Z505,Z3850,Z505,Z505⟩,Z1240,(R u104 Z2068 104),Z3109⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,(R u65 Z62 65),(R u65 Z62 65)⟩,Z706,Z1434,Z2366⟩,⟨⟨(R u1 Z195 1),Z3522,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z962 u17 17),Z1587,(R u49 Z2586 49)⟩,⟨⟨(R Z323 u39 39),Z3706,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1122,(R (R Z1841 u40 40) u52 52),(R u103 Z2829 103)⟩,⟨⟨Z545,Z3870,Z545,Z545⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u41 Z2127 41),Z3178⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z745 u16 16),(R u89 Z1485 89),Z2388⟩,⟨⟨(R u65 Z237 65),Z3575,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1010 u24 24),(R (R Z1627 u16 16) u24 24),(R u49 Z2693 49)⟩,⟨⟨(R u103 Z345 103),Z3762,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1166,Z1932,Z2946⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3902,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u89 Z1323 89),(R u41 Z2184 41),Z3229⟩⟩,⟨⟨⟨Z148,Z3434,Z148,Z148⟩,(R Z773 u80 80),Z1515,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z266,Z3617,Z266,Z266⟩,(R Z1040 u116 116),Z1723,Z2745⟩,⟨⟨Z470,Z3813,Z470,Z470⟩,Z1196,(R u104 (R u103 Z2010 103) 104),(R u60 Z3009 60)⟩,⟨Z621,(R u89 Z1369 89),Z2262,Z3261⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3319,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z688,(R u60 Z1409 60),Z2339⟩,⟨⟨Z177,Z3496,Z177,Z177⟩,(R Z930 u81 81),Z1569,Z2522⟩,⟨⟨Z297,Z3665,Z297,Z297⟩,Z1095,Z1765,(R Z2813 u39 39)⟩,⟨⟨Z517,Z3855,Z517,Z517⟩,Z1245,(R u41 Z2085 41),(R Z3126 u57 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z721 u80 80) u94 94),(R u25 Z1448 25),Z2370⟩,⟨⟨(R u1 Z205 1),Z3531,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,Z1594,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z330 103),Z3743,(R u103 Z330 103),(R u103 Z330 103)⟩,(R Z1142 u94 94),(R u104 Z1857 104),(R u103 Z2833 103)⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,(R u25 Z1291 25),(R u105 Z2147 105),(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z749 u16 16),(R u89 Z1492 89),Z2401⟩,⟨⟨Z249,Z3598,Z249,Z249⟩,(R (R Z1015 u24 24) u52 52),(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2700 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3767,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R Z1170 u24 24),Z1944,(R u60 Z2960 60)⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,(R u25 Z1342 25),(R u105 Z2197 105),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z152,Z3443,Z152,Z152⟩,Z883,Z1519,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z276,Z3632,Z276,Z276⟩,Z1045,Z1727,Z2749⟩,⟨⟨Z476,Z3826,Z476,Z476⟩,Z1200,(R u103 Z2029 103),(R (R Z3046 u121 121) u124 124)⟩,⟨Z638,(R u89 Z1379 89),(R u41 Z2277 41),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z692 u16 16),(R u60 Z1413 60),Z2343⟩,⟨⟨Z182,Z3505,Z182,Z182⟩,(R Z934 u81 81),Z1573,(R u49 Z2530 49)⟩,⟨⟨Z302,Z3672,Z302,Z302⟩,Z1113,Z1785,Z2818⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,Z1252,(R u105 Z2101 105),Z3135⟩⟩,⟨⟨⟨Z87,Z3363,Z87,Z87⟩,Z735,(R u25 Z1458 25),Z2374⟩,⟨⟨(R u1 Z212 1),Z3542,(R u1 Z212 1),(R u1 Z212 1)⟩,Z980,Z1598,(R u113 Z2614 113)⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,(R (R Z1146 u94 94) u118 118),Z1881,(R (R (R Z2863 u24 24) u40 40) u52 52)⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,(R u25 Z1295 25),(R u105 Z2151 105),(R (R Z3208 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,(R u65 Z125 65),(R u65 Z125 65)⟩,Z764,Z1504,(R u103 Z2416 103)⟩,⟨⟨Z257,Z3608,Z257,Z257⟩,Z1020,Z1641,(R u113 Z2725 113)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3774,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1177,(R Z1948 u40 40),Z2991⟩,⟨⟨(R Z612 u80 80),Z3916,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1352 25),(R u105 Z2207 105),Z3238⟩⟩,⟨⟨⟨Z156,Z3449,Z156,Z156⟩,Z901,Z1553,(R u104 Z2469 104)⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,(R Z1068 u17 17),(R Z1736 u33 33),Z2753⟩,⟨⟨(R Z484 u9 9),Z3830,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1231,(R u104 (R u103 Z2060 103) 104),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨(R Z644 u9 9),Z1392,(R u41 Z2288 41),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3327,(R u1 Z42 1),(R u1 Z42 1)⟩,Z696,Z1426,Z2347⟩,⟨⟨Z187,Z3510,Z187,Z187⟩,Z943,Z1583,(R u113 Z2557 113)⟩,⟨⟨Z308,Z3699,Z308,Z308⟩,(R Z1118 u24 24),(R u103 Z1810 103),Z2822⟩,⟨⟨(R Z536 u9 9),Z3864,(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2123 41),Z3158⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R u1 Z91 1),(R u1 Z91 1)⟩,Z741,(R u25 Z1465 25),(R Z2379 u109 109)⟩,⟨⟨(R u65 Z225 65),Z3557,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z988 u81 81),Z1603,Z2681⟩,⟨⟨(R u103 Z341 103),Z3758,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1160,(R u103 Z1901 103),(R u104 Z2874 104)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3896,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u89 Z1316 89),Z2170,Z3223⟩⟩,⟨⟨⟨Z139,Z3427,Z139,Z139⟩,Z768,Z1511,(R u103 Z2426 103)⟩,⟨⟨Z261,Z3613,Z261,Z261⟩,Z1027,(R (R Z1655 u80 80) u94 94),Z2738⟩,⟨⟨(R u104 Z395 104),Z3792,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1189,(R Z1975 u118 118),(R u60 Z3004 60)⟩,⟨(R Z616 u80 80),(R u25 Z1356 25),(R u105 Z2212 105),Z3245⟩⟩,⟨⟨⟨Z160,Z3458,Z160,Z160⟩,Z921,Z1558,(R Z2484 u80 80)⟩,⟨⟨Z288,Z3651,Z288,Z288⟩,Z1076,Z1751,Z2789⟩,⟨⟨Z499,Z3843,Z499,Z499⟩,Z1235,(R u104 (R u103 Z2064 103) 104),(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u64 64)⟩,⟨Z658,(R u60 Z1401 60),(R u41 Z2295 41),(R Z3311 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700462 ok700462)

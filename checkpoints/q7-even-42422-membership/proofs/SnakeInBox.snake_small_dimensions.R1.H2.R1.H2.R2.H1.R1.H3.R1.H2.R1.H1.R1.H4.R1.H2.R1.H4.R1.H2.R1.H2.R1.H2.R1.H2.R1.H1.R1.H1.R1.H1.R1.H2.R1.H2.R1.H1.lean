import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s700048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 193520556818520) (lf 57349) (lf 57349)) (node (lf 118209782161559) (lf 13946297033705294348346) (lf 118209782161559) (lf 118209782161559)) (node (lf 96218744414351) (lf 3277145) (lf 96218744414351) (lf 96218744414351)) (lf 1053962173263995018)) (node (node (lf 40134925950981) (lf 66527500754985) (lf 40134925950981) (lf 40134925950981)) (node (lf 156132597514252) (lf 9408965512754617893054) (lf 156132597514252) (lf 156132597514252)) (node (lf 12416639127) (lf 3187075) (lf 12416639127) (lf 12416639127)) (lf 123709085573321)) (node (node (lf 42334217707533) (lf 62129856700463) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599370608644) (lf 3162391) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1135011022027194524) (lf 14967038151)) (node (node (lf 6420178585566483398790) (lf 139104664330421) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 58826892337163) (lf 3391797) (lf 58826892337163) (lf 58826892337163)) (lf 118211393167559) (lf 123709890977997))) (node (node (node (lf 2483200005) (lf 15101272273) (lf 2483200005) (lf 2483200005)) (node (lf 48929945329673) (lf 208915598884980) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030849681) (lf 3514795) (lf 132503030849681) (lf 132503030849681)) (lf 121509793849485)) (node (node (lf 92919001325701) (lf 8255299691) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696838159) (lf 3162371) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825639465) (lf 3408255) (lf 3825639465) (lf 3825639465)) (lf 8855446076609906966728)) (node (node (lf 112709673787525) (lf 140203907735759) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239724199943) (lf 3375389) (lf 30239724199943) (lf 30239724199943)) (lf 96114251522628260181950494) (lf 53332287332377)) (node (node (lf 114908697059465) (lf 140204444672215) (lf 114908697059465) (lf 114908697059465)) (node (lf 1053937981860438154) (lf 3375425) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 57730333745223) (lf 9298167940976811344076))) (node (node (node (lf 1543577607) (lf 7852564517) (lf 1543577607) (lf 1543577607)) (node (lf 14564139161) (lf 17249050813) (lf 14564139161) (lf 14564139161)) (node (lf 12483739828) (lf 3342697) (lf 12483739828) (lf 12483739828)) (lf 61028197556239)) (node (node (lf 2885787659) (lf 15772246187) (lf 2885787659) (lf 2885787659)) (node (lf 14966579343) (lf 3514795) (lf 14966579343) (lf 14966579343)) (node (lf 136901614182553) (lf 2031736) (lf 136901614182553) (lf 136901614182553)) (lf 5973385237)) (node (node (lf 43431850270731) (lf 202317723713640) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384489) (lf 3162407) (lf 1384489) (lf 1384489)) (lf 21475344440) (lf 136904298930389)) (node (node (lf 46732801187861) (lf 66528306077785) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3408201) (lf 12684992683) (lf 12684992683)) (lf 114912455614601) (lf 69825364451407))) (node (node (node (lf 11208417415) (lf 7449927719) (lf 11208417415) (lf 11208417415)) (node (lf 102814874558603) (lf 141304358953199) (lf 102814874558603) (lf 102814874558603)) (node (lf 16443154597) (lf 3277173) (lf 16443154597) (lf 16443154597)) (lf 113813078204559)) (node (node (lf 11476885643) (lf 16980222125) (lf 11476885643) (lf 11476885643)) (node (lf 1008893188419813520) (lf 3326221) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 12819325083) (lf 1761367)) (node (node (lf 87420906365067) (lf 68727597867093) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716705222823) (lf 3391789) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289221) (lf 6376087579)) (node (node (lf 1237015) (lf 1153058410315284664) (lf 1237015) (lf 1237015)) (node (lf 61027123585063) (lf 3457359) (lf 61027123585063) (lf 61027123585063)) (lf 58829040082955) (lf 140202833862863)))) (node (node (node (node (lf 1106053) (lf 193520556818520) (lf 1106053) (lf 1106053)) (node (lf 963857191877664902) (lf 140204713140411) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 131403384938639) (lf 3391835) (lf 131403384938639) (lf 131403384938639)) (lf 182524098199620)) (node (node (lf 40134926082057) (lf 62129454227497) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684861595) (lf 141304358969585) (lf 12684861595) (lf 12684861595)) (node (lf 16577454263) (lf 3277179) (lf 16577454263) (lf 16577454263)) (lf 123709085573265)) (node (node (lf 42334217805837) (lf 69826438291535) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517145063557) (lf 3326231) (lf 99517145063557) (lf 99517145063557)) (lf 8523341883) (lf 14430036119)) (node (node (lf 7600842271574514024582) (lf 69827109511271) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10994736881380184383498) (lf 3424567) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 118210990497927) (lf 121510733389981))) (node (node (node (lf 9463472261) (lf 876645) (lf 9463472261) (lf 9463472261)) (node (lf 10330573011789929414664) (lf 208915598884980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132503030800529) (lf 3228003) (lf 132503030800529) (lf 132503030800529)) (lf 14832771277)) (node (node (lf 110511187435657) (lf 8255266859) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551816850382935736334) (lf 3227907) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 66524279119913) (lf 1179664) (lf 66524279119913) (lf 66524279119913)) (lf 8855446076609772716176)) (node (node (lf 95118293049477) (lf 140203773485231) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192706764806) (lf 3522845) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 105015642808479) (lf 66526963769417)) (node (node (lf 97316510998665) (lf 136905775308983) (lf 97316510998665) (lf 97316510998665)) (node (lf 24741897609229) (lf 3506497) (lf 24741897609229) (lf 24741897609229)) (lf 48933166948361) (lf 9298154428528259072156))) (node (node (node (lf 2617368583) (lf 1876165) (lf 2617368583) (lf 2617368583)) (node (lf 32437673631771) (lf 2089087) (lf 32437673631771) (lf 32437673631771)) (node (lf 7852204085) (lf 3244399) (lf 7852204085) (lf 7852204085)) (lf 12322920488879339946054)) (node (node (lf 5033287691) (lf 16980467917) (lf 5033287691) (lf 5033287691)) (node (lf 8191210140077751713934) (lf 3457287) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228341803) (lf 12544308436063486509076)) (node (node (lf 25840603766799) (lf 24696987752) (lf 25840603766799) (lf 25840603766799)) (node (lf 31338833158153) (lf 3309863) (lf 31338833158153) (lf 31338833158153)) (lf 55530505183301) (lf 136903762026649)) (node (node (lf 10182981059645553156100) (lf 13872496543863466164312) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11879686285) (lf 3162443) (lf 11879686285) (lf 11879686285)) (lf 119311039013001) (lf 52232641437727))) (node (node (node (lf 1122313) (lf 108203214782563847118569510) (lf 1122313) (lf 1122313)) (node (lf 120407194820747) (lf 141304358756543) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228325431) (lf 3228023) (lf 4228325431) (lf 4228325431)) (lf 122609439662223)) (node (node (lf 1155085) (lf 1135039063197843628) (lf 1155085) (lf 1155085)) (node (lf 123155772539024) (lf 3375377) (lf 123155772539024) (lf 123155772539024)) (lf 16845856923) (lf 52232775720983)) (node (node (lf 96216999387271) (lf 68727329300565) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716168319113) (lf 3522861) (lf 101716168319113) (lf 101716168319113)) (lf 1026937276964839556) (lf 12765696389844702937114)) (node (node (lf 30238247673863) (lf 1153058410180837560) (lf 30238247673863) (lf 30238247673863)) (node (lf 11142328850567594852390) (lf 3195219) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12175328519691929477130) (lf 122610245034143)))) (node (node (node (node (lf 1089541) (lf 141302345490649) (lf 1089541) (lf 1089541)) (node (lf 1253401) (lf 140204578791643) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651726) (lf 3277151) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1495237412451287052)) (node (node (lf 92918464454791) (lf 66528037642313) (lf 92918464454791) (lf 92918464454791)) (node (lf 8117414155484147122316) (lf 141304224751841) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651826838) (lf 3391869) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 114912724066449)) (node (node (lf 86321394720907) (lf 110621361578709332567834670) (lf 86321394720907) (lf 86321394720907)) (node (lf 1026915284316102788) (lf 3490073) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228243487) (lf 53332287348809)) (node (node (lf 1224988445433233416) (lf 66528440279095) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129204361732267) (lf 3309881) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173319) (lf 123709890928797))) (node (node (node (lf 11074117765) (lf 1925349) (lf 11074117765) (lf 11074117765)) (node (lf 10268893321) (lf 16980599029) (lf 10268893321) (lf 10268893321)) (node (lf 1080961228892078224) (lf 3391845) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 121509793800333)) (node (node (lf 7379382255801213173892) (lf 2056427) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960982613777367054) (lf 3293443) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279021593) (lf 1376296) (lf 66524279021593) (lf 66524279021593)) (lf 185823505596500)) (node (node (lf 6346382602072256233604) (lf 131407143362735) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005338443943) (lf 3473695) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 103972048137830297584173128)) (node (node (lf 14026940553) (lf 1144050661371592886) (lf 14026940553) (lf 14026940553)) (node (lf 164929764409356) (lf 3227973) (lf 164929764409356) (lf 164929764409356)) (lf 12101460469257547055112) (lf 69825498701915))) (node (node (node (lf 79187223900077411688054791) (lf 15369543845) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50031738740763) (lf 69827243663423) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363716797751741415444) (lf 3408241) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 12322920488879339913230)) (node (node (lf 80396297311661228071944203) (lf 16175112397) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10671562897) (lf 3211529) (lf 10671562897) (lf 10671562897)) (lf 8254873643) (lf 14564368533)) (node (node (lf 43432789794827) (lf 141303419363537) (lf 43432789794827) (lf 43432789794827)) (node (lf 10920724715757726105608) (lf 3457321) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11953940565911115702276) (lf 136903761928345)) (node (node (lf 117110136316053) (lf 13872496542763149099064) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936768500368374268044) (lf 3342667) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 972888033719779464) (lf 105785658228184424664186910))) (node (node (node (lf 22541666164743) (lf 16577781959) (lf 22541666164743) (lf 22541666164743)) (node (lf 981886983952629915) (lf 140204578824415) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309031) (lf 3342711) (lf 4228309031) (lf 4228309031)) (lf 8781587041621250719886)) (node (node (lf 24740957888523) (lf 69826572574827) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528357437477) (lf 3490065) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 7986667591)) (node (node (lf 113811198713999) (lf 13724918087123332661300) (lf 113811198713999) (lf 113811198713999)) (node (lf 792726454291169416) (lf 3506479) (lf 792726454291169416) (lf 792726454291169416)) (lf 43435608825863) (lf 14832853147)) (node (node (lf 47830836371463) (lf 69827377979451) (lf 47830836371463) (lf 47830836371463)) (node (lf 91277957943849737030778894) (lf 3342675) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 113813212455051) (lf 140202699579551)))) (node (node (node (node (lf 4630585349) (lf 141302345474265) (lf 4630585349) (lf 4630585349)) (node (lf 31337759301641) (lf 1144052860663447738) (lf 31337759301641) (lf 31337759301641)) (node (lf 97318524526737) (lf 3408225) (lf 97318524526737) (lf 97318524526737)) (lf 121509793849541)) (node (node (lf 110512261111943) (lf 108807751488355205487820840) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882915351) (lf 1157564759124410592) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639543) (lf 3506557) (lf 8120639543) (lf 8120639543)) (lf 132506252353737)) (node (node (lf 112710479093899) (lf 132507192090799) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239724216359) (lf 3244315) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 48934106505241)) (node (node (lf 149534722326536) (lf 13798732086666477748278) (lf 149534722326536) (lf 149534722326536)) (node (lf 102816082649227) (lf 3244351) (lf 102816082649227) (lf 102816082649227)) (lf 1035945575865442438) (lf 139103053717709))) (node (node (node (lf 13221798021) (lf 7852597349) (lf 13221798021) (lf 13221798021)) (node (lf 14563877013) (lf 16980598973) (lf 14563877013) (lf 14563877013)) (node (lf 168229171806260) (lf 3506535) (lf 168229171806260) (lf 168229171806260)) (lf 1695823)) (node (node (lf 7379454317793767399556) (lf 16040943819) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 1671244) (lf 136901614297241) (lf 136901614297241)) (lf 14631485652)) (node (node (lf 7527046286980976582788) (lf 8855513644349823500462) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005875364007) (lf 3227941) (lf 127005875364007) (lf 127005875364007)) (lf 21475344440) (lf 136903762043081)) (node (node (lf 29139004497941) (lf 66528440393833) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 3211591) (lf 11879686315) (lf 11879686315)) (lf 12101532535098123517960) (lf 53332690001951))) (node (node (node (lf 13355786375) (lf 7047274567) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426501148682) (lf 14093884496544902529086) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16443187381) (lf 3506545) (lf 16443187381) (lf 16443187381)) (lf 114912858267791)) (node (node (lf 13624254603) (lf 16174915757) (lf 13624254603) (lf 13624254603)) (node (lf 15100780697) (lf 3490059) (lf 15100780697) (lf 15100780697)) (lf 12685107371) (lf 16443416773)) (node (node (lf 43433863536647) (lf 16174948529) (lf 43433863536647) (lf 43433863536647)) (node (lf 10920940896786378424328) (lf 3260715) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 125908377215173) (lf 9150593986187843141784)) (node (node (lf 810733705035423876) (lf 136905775325369) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 34637770743823) (lf 3490125) (lf 34637770743823) (lf 34637770743823)) (lf 50033081294923) (lf 123710025195679))) (node (node (node (lf 22541129293829) (lf 66528037642343) (lf 22541129293829) (lf 22541129293829)) (node (lf 15944730714125) (lf 9445881521099734106302) (lf 15944730714125) (lf 15944730714125)) (node (lf 7986405399) (lf 3473785) (lf 7986405399) (lf 7986405399)) (lf 114912858317001)) (node (node (lf 24740152582149) (lf 62129856897103) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894341157) (lf 3227925) (lf 55528894341157) (lf 55528894341157)) (lf 139100905906333) (lf 14967054551)) (node (node (lf 96217938911367) (lf 139104933028021) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400875) (lf 3227955) (lf 1400875) (lf 1400875)) (lf 56630151012359) (lf 16846119115)) (node (node (lf 10256777044239291965446) (lf 69827243630683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97318524477583) (lf 3424599) (lf 97318524477583) (lf 97318524477583)) (lf 120410416439435) (lf 9371954918371161129118))))) (node (node (node (node (node (lf 90117) (lf 193520556818520) (lf 90117) (lf 90117)) (node (lf 100615985488007) (lf 13946306040904549089338) (lf 100615985488007) (lf 100615985488007)) (node (lf 131403384971431) (lf 3293529) (lf 131403384971431) (lf 131403384971431)) (lf 1053962173398212746)) (node (node (lf 22541666230281) (lf 57731273269289) (lf 22541666230281) (lf 22541666230281)) (node (lf 156132597465100) (lf 141304359002361) (lf 156132597465100) (lf 156132597465100)) (node (lf 16577405111) (lf 3195259) (lf 16577405111) (lf 16577405111)) (lf 132505178595529)) (node (node (lf 24740957888517) (lf 69826438324303) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517413531813) (lf 3211543) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 16577716439)) (node (node (lf 7600770206283894702214) (lf 1135043461982748852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 58827831894059) (lf 3424565) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 139103322218715))) (node (node (node (lf 4630683653) (lf 17248821465) (lf 4630683653) (lf 4630683653)) (node (lf 48932092846101) (lf 208915598884980) (lf 48932092846101) (lf 48932092846101)) (node (lf 97318390276241) (lf 3539297) (lf 97318390276241) (lf 97318390276241)) (lf 13758980237)) (node (node (lf 110511187370117) (lf 7449960523) (lf 110511187370117) (lf 110511187370117)) (node (lf 52228882882575) (lf 3187075) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825639449) (lf 3473791) (lf 3825639449) (lf 3825639449)) (lf 8265082710607389065360)) (node (node (lf 95118293082253) (lf 140203907735727) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 3391773) (lf 56628540203047) (lf 56628540203047)) (lf 105015911243935) (lf 66526426865737)) (node (node (lf 11879456911) (lf 140204444672183) (lf 11879456911) (lf 11879456911)) (node (lf 1053944578930204810) (lf 3408193) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 48933166964745) (lf 8265136760400524181660))) (node (node (node (lf 2617319431) (lf 6778560549) (lf 2617319431) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 16980549853) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 3391851) (lf 1482805) (lf 1482805)) (lf 61029271330887)) (node (node (lf 5033271307) (lf 16980517099) (lf 5033271307) (lf 5033271307)) (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 833265998702641304) (lf 2064508) (lf 833265998702641304) (lf 833265998702641304)) (lf 7852433477)) (node (node (lf 17043571204103) (lf 202317723713640) (lf 17043571204103) (lf 17043571204103)) (node (lf 22542605918217) (lf 3211559) (lf 22542605918217) (lf 22542605918217)) (lf 2621496) (lf 123709622493337)) (node (node (lf 10182836931263069331460) (lf 66528306077753) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11611234445) (lf 3424585) (lf 11611234445) (lf 11611234445)) (lf 119310502125705) (lf 52232909873183))) (node (node (node (lf 13355901063) (lf 7986798663) (lf 13355901063) (lf 13355901063)) (node (lf 120407060603019) (lf 141304358953183) (lf 120407060603019) (lf 120407060603019)) (node (lf 16443154581) (lf 3309941) (lf 16443154581) (lf 16443154581)) (lf 122609439694991)) (node (node (lf 13624369291) (lf 1135039063198040268) (lf 13624369291) (lf 13624369291)) (node (lf 123155906789528) (lf 3211535) (lf 123155906789528) (lf 123155906789528)) (lf 16845889723) (lf 6376071255)) (node (node (lf 96216999387275) (lf 68727597867061) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318121824393) (lf 3440941) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311429) (lf 8255135819)) (node (node (lf 17044108140551) (lf 9445854497302812229816) (lf 17044108140551) (lf 17044108140551)) (node (lf 61026049777679) (lf 3490127) (lf 61026049777679) (lf 61026049777679)) (lf 12175328519692063703115) (lf 123710025097375)))) (node (node (node (node (lf 1138821) (lf 23623114840) (lf 1138821) (lf 1138821)) (node (lf 963870386419859607) (lf 139105067163867) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7010555477762724118670) (lf 3490139) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1495237412451287052)) (node (node (lf 79791760605864921497911300) (lf 66527500738633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103914386186389) (lf 141304358969569) (lf 103914386186389) (lf 103914386186389)) (node (lf 12282290327) (lf 3309947) (lf 12282290327) (lf 12282290327)) (lf 132505178595473)) (node (node (lf 80999653353768227677749252) (lf 69826438291503) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229469349) (lf 3408153) (lf 125906229469349) (lf 125906229469349)) (lf 4228309039) (lf 16577650839)) (node (node (lf 1187857) (lf 69827109511255) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318601226) (lf 3178809) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 127007083520135) (lf 139103053766813))) (node (node (node (lf 10000343173) (lf 876647) (lf 10000343173) (lf 10000343173)) (node (lf 10330573028832560988180) (lf 25502392436) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 797232803100295312) (lf 3260771) (lf 797232803100295312) (lf 797232803100295312)) (lf 121510062301325)) (node (node (lf 110512261177481) (lf 7181262891) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960965571011592206) (lf 3252619) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825541145) (lf 1245208) (lf 3825541145) (lf 3825541145)) (lf 712789)) (node (node (lf 112710479093893) (lf 131407411798191) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 3359007) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551833775) (lf 53332287234073)) (node (node (lf 11879456909) (lf 140204310323415) (lf 11879456909) (lf 11879456909)) (node (lf 1351104630041640972) (lf 3522881) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 57729259970569) (lf 9298167940976408625308))) (node (node (node (lf 4764852231) (lf 1876133) (lf 4764852231) (lf 4764852231)) (node (lf 50029859676187) (lf 69827243728991) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557072917) (lf 3285391) (lf 3557072917) (lf 3557072917)) (lf 12322848423038629232654)) (node (node (lf 2885902347) (lf 16980467885) (lf 2885902347) (lf 2885902347)) (node (lf 10671595673) (lf 3490055) (lf 10671595673) (lf 10671595673)) (lf 4228341787) (lf 14832836821)) (node (node (lf 43432789811215) (lf 17248952559) (lf 43432789811215) (lf 43432789811215)) (node (lf 57728185999397) (lf 3326247) (lf 57728185999397) (lf 57728185999397)) (lf 42336097181701) (lf 136904298930377)) (node (node (lf 86321931657349) (lf 13872496543863466164280) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915460010125) (lf 3244363) (lf 103915460010125) (lf 103915460010125)) (lf 972891882211819716) (lf 69825364418591))) (node (node (node (lf 13745036271623) (lf 16577847527) (lf 13745036271623) (lf 13745036271623)) (node (lf 120409073901723) (lf 140204578889967) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655847) (lf 3252619) (lf 3825655847) (lf 3825655847)) (lf 131405532684431)) (node (node (lf 15944059559947) (lf 1135035764260307116) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351717) (lf 3408145) (lf 1351717) (lf 1351717)) (lf 9224227824150619963546) (lf 6376054855)) (node (node (lf 113809185431687) (lf 68727329300533) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716705222793) (lf 3359023) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 14967087323)) (node (node (lf 47830433718279) (lf 2056315) (lf 47830433718279) (lf 47830433718279)) (node (lf 11142328842320922066958) (lf 3227987) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12175328519692063694858) (lf 140202699612319)))) (node (node (node (node (lf 872488965) (lf 15101321433) (lf 872488965) (lf 872488965)) (node (lf 13745439023113) (lf 140204578791611) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715618958) (lf 3293535) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 182524098150412)) (node (node (lf 110510650499207) (lf 66528037642281) (lf 110510650499207) (lf 110510650499207)) (node (lf 1302559) (lf 141304224686305) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 3416479) (lf 1515577) (lf 1515577)) (lf 132506252353741)) (node (node (lf 95117487743115) (lf 110621361574202983892762670) (lf 95117487743115) (lf 95117487743115)) (node (lf 1026919682362613892) (lf 3522841) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8523341871) (lf 66526963769431)) (node (node (lf 1224988445433233416) (lf 66528440148023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102815948431499) (lf 3359035) (lf 102815948431499) (lf 102815948431499)) (lf 963883583378350214) (lf 139103322218701))) (node (node (node (lf 13221601413) (lf 1925351) (lf 13221601413) (lf 13221601413)) (node (lf 12416393367) (lf 139105067245789) (lf 12416393367) (lf 12416393367)) (node (lf 450613) (lf 3424613) (lf 450613) (lf 450613)) (lf 13758931085)) (node (node (lf 7379454313395251101828) (lf 1925323) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 94300641405253634983526424) (lf 1409068) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1761493)) (node (node (lf 7526974222789667537028) (lf 140203773255855) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100616656707719) (lf 3490079) (lf 100616656707719) (lf 100616656707719)) (lf 1144019321196298398) (lf 103972048106303450790821912)) (node (node (lf 7674638247921714299016) (lf 1117028512710705334) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1351104630041640972) (lf 3260741) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12101532526851584983048) (lf 53332690034719))) (node (node (node (lf 9597689991) (lf 1892455) (lf 9597689991) (lf 9597689991)) (node (lf 10404224882845128286218) (lf 69827243532351) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685090997) (lf 3441009) (lf 12685090997) (lf 12685090997)) (lf 100949364644899552838074382)) (node (node (lf 9597722763) (lf 16175112365) (lf 9597722763) (lf 9597722763)) (node (lf 15100797081) (lf 3326217) (lf 15100797081) (lf 15100797081)) (lf 8254873627) (lf 14832804037)) (node (node (lf 43433863536651) (lf 141303419363505) (lf 43433863536651) (lf 43433863536651)) (node (lf 10920940896786378440740) (lf 3506473) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 117111747322053) (lf 8265118743802991411352)) (node (node (lf 99516339626117) (lf 136905775554777) (lf 99516339626117) (lf 99516339626117)) (node (lf 1433647) (lf 3391821) (lf 1433647) (lf 1433647)) (lf 972891882211819656) (lf 105785658223678075989245982))) (node (node (node (lf 40133852209159) (lf 16577781927) (lf 40133852209159) (lf 40133852209159)) (node (lf 981886983818403978) (lf 140204310388927) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309015) (lf 3408249) (lf 4228309015) (lf 4228309015)) (lf 8781650092566125297806)) (node (node (lf 42333143932939) (lf 62129856929871) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528894308389) (lf 3522833) (lf 55528894308389) (lf 55528894308389)) (lf 103915996946589) (lf 5839052823)) (node (node (lf 96217938911371) (lf 13724936101521842143284) (lf 96217938911371) (lf 96217938911371)) (node (lf 828755251310133384) (lf 3522863) (lf 828755251310133384) (lf 828755251310133384)) (lf 47833655336967) (lf 14967070923)) (node (node (lf 47832447049751) (lf 68727732002907) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524510375) (lf 3391829) (lf 97318524510375) (lf 97318524510375)) (lf 120410282221707) (lf 140202699514015)))) (node (node (node (node (lf 1409392645) (lf 15101305049) (lf 1409392645) (lf 1409392645)) (node (lf 48929945346057) (lf 1135045110511911098) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849709) (lf 3440993) (lf 132503030849709) (lf 132503030849709)) (lf 13758980293)) (node (node (lf 84122371432581) (lf 108807456308923179341512744) (lf 84122371432581) (lf 84122371432581)) (node (lf 34636696870927) (lf 1157564759124345056) (lf 34636696870927) (lf 34636696870927)) (node (lf 31339772715033) (lf 3539325) (lf 31339772715033) (lf 31339772715033)) (lf 123709085524113)) (node (node (lf 112711552835723) (lf 140203907735783) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841275035655) (lf 3277083) (lf 25841275035655) (lf 25841275035655)) (lf 34638307647519) (lf 66526426882073)) (node (node (lf 9731956877) (lf 13798705064517816729654) (lf 9731956877) (lf 9731956877)) (node (lf 129205167055019) (lf 3277119) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 121510330736797))) (node (node (node (lf 7231862348606289805445) (lf 7047258181) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119309428007061) (lf 139105067049149) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499317) (lf 3178857) (lf 1499317) (lf 1499317)) (lf 61028197556295)) (node (node (lf 1138699) (lf 16040943787) (lf 1138699) (lf 1138699)) (node (lf 10671546511) (lf 3424517) (lf 10671546511) (lf 10671546511)) (node (lf 101716973658265) (lf 1687630) (lf 101716973658265) (lf 101716973658265)) (lf 1744981)) (node (node (lf 1171471) (lf 9372022478413690945710) (lf 1171471) (lf 1171471)) (node (lf 127005338427527) (lf 3260709) (lf 127005338427527) (lf 127005338427527)) (lf 21475344440) (lf 119311441666201)) (node (node (lf 46731190542357) (lf 66528440393817) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460059301) (lf 3260743) (lf 103915460059301) (lf 103915460059301)) (lf 114912455614661) (lf 69825498701903))) (node (node (node (lf 10134610055) (lf 7047274535) (lf 10134610055) (lf 10134610055)) (node (lf 87421711769739) (lf 14093884496544902398014) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058213) (lf 3539313) (lf 12685058213) (lf 12685058213)) (lf 122609573945487)) (node (node (lf 10403045515) (lf 16980418765) (lf 10403045515) (lf 10403045515)) (node (lf 15100780689) (lf 3178765) (lf 15100780689) (lf 15100780689)) (lf 12685107355) (lf 14295802005)) (node (node (lf 43433863667727) (lf 1153054011731607728) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318121824421) (lf 3309867) (lf 97318121824421) (lf 97318121824421)) (lf 117111478853765) (lf 1794139)) (node (node (lf 954862087519273109) (lf 136905641107641) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 61027123585067) (lf 3539277) (lf 61027123585067) (lf 61027123585067)) (lf 58829174317131) (lf 123710025162959))) (node (node (node (lf 40133315338245) (lf 62129454243913) (lf 40133315338245) (lf 40133315338245)) (node (lf 1279038238836817932) (lf 9445881521099733975230) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 93696104730989123407757334) (lf 3506553) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709085573325)) (node (node (lf 42332338626565) (lf 62129856897071) (lf 42332338626565) (lf 42332338626565)) (node (lf 55528357404677) (lf 3277077) (lf 55528357404677) (lf 55528357404677)) (lf 851282596235411612) (lf 14564384967)) (node (node (lf 113810124955783) (lf 136905641205973) (lf 113810124955783) (lf 113810124955783)) (node (lf 32438747504683) (lf 3277107) (lf 32438747504683) (lf 32438747504683)) (lf 12027736550504854519879) (lf 14698504347)) (node (node (lf 87421443301511) (lf 69827243630651) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015240155279) (lf 3490135) (lf 105015240155279) (lf 105015240155279)) (lf 129206509461643) (lf 9371954918370892693662))))) (node (node (node (node (node (lf 90119) (lf 193520556818520) (lf 90119) (lf 90119)) (node (lf 118208171532423) (lf 140204713140459) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015105872015) (lf 3342681) (lf 105015105872015) (lf 105015105872015)) (lf 1679437)) (node (node (lf 40133852274697) (lf 66528037642341) (lf 40133852274697) (lf 40133852274697)) (node (lf 10537361557) (lf 141304359002353) (lf 10537361557) (lf 10537361557)) (node (lf 12819292327) (lf 3219847) (lf 12819292327) (lf 12819292327)) (lf 114912858284177)) (node (node (lf 42333143932933) (lf 69826438324271) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119098552453) (lf 3227927) (lf 95119098552453) (lf 95119098552453)) (lf 4228341807) (lf 14967038103)) (node (node (lf 7600842271574581174410) (lf 1135041811574325428) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10994520702001000833034) (lf 3522869) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 113812943986823) (lf 123709890977949))) (node (node (node (lf 4630814725) (lf 9445746397716005191888) (lf 4630814725) (lf 4630814725)) (node (lf 48932092846089) (lf 208915598884980) (lf 48932092846089) (lf 48932092846089)) (node (lf 132503030833321) (lf 3162467) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133)) (node (node (lf 110512261111941) (lf 7449960491) (lf 110512261111941) (lf 110512261111941)) (node (lf 52231030431767) (lf 3195139) (lf 52231030431767) (lf 52231030431767)) (node (lf 8120639541) (lf 3506559) (lf 8120639541) (lf 8120639541)) (lf 8855378520966094717072)) (node (node (lf 112710479126669) (lf 132507191861423) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628003266567) (lf 3473693) (lf 56628003266567) (lf 56628003266567)) (lf 140200551866543) (lf 48933972287513)) (node (node (lf 14026940559) (lf 136905775440087) (lf 14026940559) (lf 14026940559)) (node (lf 1053944579064422538) (lf 3440961) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 57729259986953) (lf 9298167940976811344028))) (node (node (node (lf 4764803079) (lf 13134604255219358924836) (lf 4764803079) (lf 4764803079)) (node (lf 1269787) (lf 16980549821) (lf 1269787) (lf 1269787)) (node (lf 3825639461) (lf 3457387) (lf 3825639461) (lf 3825639461)) (lf 61028197523471)) (node (node (lf 1812062219) (lf 16175161549) (lf 1812062219) (lf 1812062219)) (node (lf 105014032031887) (lf 3358983) (lf 105014032031887) (lf 105014032031887)) (node (lf 1116994424628740248) (lf 2080894) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5704818709)) (node (node (lf 25839664226311) (lf 24696987758) (lf 25839664226311) (lf 25839664226311)) (node (lf 57727112241189) (lf 3227943) (lf 57727112241189) (lf 57727112241189)) (lf 1613893) (lf 136903762026697)) (node (node (lf 10182981046451145187332) (lf 66528305946681) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11879686309) (lf 3457353) (lf 11879686309) (lf 11879686309)) (lf 114912455598217) (lf 69825364451359))) (node (node (node (lf 13356032135) (lf 7986798631) (lf 13356032135) (lf 13356032135)) (node (lf 120409073885339) (lf 141304358953151) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002857885867424645268) (lf 3342709) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 131405532717199)) (node (node (lf 13624500363) (lf 1135039063198040236) (lf 13624500363) (lf 13624500363)) (node (lf 123155906789520) (lf 3244303) (lf 123155906789520) (lf 123155906789520)) (lf 12550758555) (lf 7986683991)) (node (node (lf 113809185431691) (lf 66528306044981) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716168335497) (lf 3457325) (lf 101716168335497) (lf 101716168335497)) (lf 1026932878649892996) (lf 6107521051)) (node (node (lf 30238650343447) (lf 1121531563521802424) (lf 30238650343447) (lf 30238650343447)) (node (lf 61027123585039) (lf 3539279) (lf 61027123585039) (lf 61027123585039)) (lf 12175256455500821782538) (lf 140202833862815)))) (node (node (node (node (lf 1138823) (lf 141302345490653) (lf 1138823) (lf 1138823)) (node (lf 963870386017198214) (lf 139105067163835) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8781505959783715651750) (lf 3211615) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1495237412451287052)) (node (node (lf 79791760605869319544422404) (lf 66527500738601) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10537312397) (lf 141304358904033) (lf 10537312397) (lf 10537312397)) (node (lf 16577388711) (lf 3342715) (lf 16577388711) (lf 16577388711)) (lf 123709085556937)) (node (node (lf 81000834017446539126980612) (lf 61029808201775) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905424130181) (lf 3424537) (lf 125905424130181) (lf 125905424130181)) (lf 4228309023) (lf 9076798002144061472918)) (node (node (lf 9346855575561) (lf 69827109511223) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816082665643) (lf 3211577) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 123709890928845))) (node (node (node (lf 11074084997) (lf 194620672491620) (lf 11074084997) (lf 11074084997)) (node (lf 10330573028832560988168) (lf 141304224768245) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1080961229026328744) (lf 3309923) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14027432077)) (node (node (lf 110512261243017) (lf 13355992209000575352874) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960982613777399830) (lf 3260675) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120639529) (lf 1277980) (lf 8120639529) (lf 8120639529)) (lf 745557)) (node (node (lf 112711552835717) (lf 140203773452495) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617059377319) (lf 3408159) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 66526963769369)) (node (node (lf 14026940557) (lf 140204310323383) (lf 14026940557) (lf 14026940557)) (node (lf 164929764409380) (lf 3547567) (lf 164929764409380) (lf 164929764409380)) (lf 57730333745161) (lf 1826911))) (node (node (node (lf 2617434119) (lf 16443547845) (lf 2617434119) (lf 2617434119)) (node (lf 50029725442059) (lf 69827243728959) (lf 50029725442059) (lf 50029725442059)) (node (lf 7852171301) (lf 3309935) (lf 7852171301) (lf 7852171301)) (lf 12322920480632667160590)) (node (node (lf 5033385995) (lf 15772262573) (lf 5033385995) (lf 5033385995)) (node (lf 10671595665) (lf 3522823) (lf 10671595665) (lf 10671595665)) (lf 8254906427) (lf 14564368581)) (node (node (lf 43433863553039) (lf 16175194321) (lf 43433863553039) (lf 43433863553039)) (node (lf 57727112224777) (lf 3408169) (lf 57727112224777) (lf 57727112224777)) (lf 55530236715013) (lf 123709622395033)) (node (node (lf 99516339658901) (lf 13872496543863466033208) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 3260747) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 69825364353055))) (node (node (node (lf 22541129293831) (lf 16040911047) (lf 22541129293831) (lf 22541129293831)) (node (lf 837756402579759242) (lf 140204578889951) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 3825655831) (lf 3277175) (lf 3825655831) (lf 3825655831)) (lf 8781650092566125297862)) (node (node (lf 24740152582155) (lf 1135039062795190444) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140078370853) (lf 3440913) (lf 29140078370853) (lf 29140078370853)) (lf 103916399599773) (lf 7986733143)) (node (node (lf 96217938927759) (lf 68727329169461) (lf 96217938927759) (lf 96217938927759)) (node (lf 6789194545579406164104) (lf 3408175) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 14832853195)) (node (node (lf 47832447000599) (lf 69827377979499) (lf 47832447000599) (lf 47832447000599)) (node (lf 11142328850567594852366) (lf 3277139) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 120410416455883) (lf 140202699579599)))) (node (node (node (node (lf 1409359877) (lf 15101321425) (lf 1409359877) (lf 1409359877)) (node (lf 31337759301653) (lf 140204578660539) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959233624260750) (lf 3318163) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14027432139)) (node (node (lf 92919001325703) (lf 62129453998121) (lf 92919001325703) (lf 92919001325703)) (node (lf 17044242358287) (lf 141303956250849) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825655849) (lf 3441021) (lf 3825655849) (lf 3825655849)) (lf 123709085556881)) (node (node (lf 112709673787531) (lf 140203907735787) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682631049348) (lf 3162395) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8523341855) (lf 53332287348761)) (node (node (lf 149534722342924) (lf 69826975162455) (lf 149534722342924) (lf 149534722342924)) (node (lf 129205167038635) (lf 3391803) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177416278150) (lf 123709890863261))) (node (node (node (lf 11074183301) (lf 15705358564) (lf 11074183301) (lf 11074183301)) (node (lf 10268876937) (lf 139105067245757) (lf 10268876937) (lf 10268876937)) (node (lf 483381) (lf 3457381) (lf 483381) (lf 483381)) (lf 14832738445)) (node (node (lf 7379454317793297612932) (lf 1925291) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10671579279) (lf 3326211) (lf 10671579279) (lf 10671579279)) (node (lf 101717107875993) (lf 1425454) (lf 101717107875993) (lf 101717107875993)) (lf 1794261)) (node (node (lf 7527046286980976582794) (lf 9372026984762366017742) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005875314855) (lf 3522847) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196232862) (lf 123709622509769)) (node (node (lf 1220629) (lf 1144050110474928310) (lf 1220629) (lf 1220629)) (node (lf 164929764360204) (lf 3293509) (lf 164929764360204) (lf 164929764360204)) (lf 99135754527523827993837576) (lf 53332690001999))) (node (node (node (lf 10134560903) (lf 7449944167) (lf 10134560903) (lf 10134560903)) (node (lf 10404368998033204142090) (lf 69826975227967) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12416622757) (lf 3457393) (lf 12416622757) (lf 12416622757)) (lf 114912858300615)) (node (node (lf 10403029131) (lf 16980517069) (lf 10403029131) (lf 10403029131)) (node (lf 15100797073) (lf 3391755) (lf 15100797073) (lf 15100797073)) (lf 11585104751532957843482) (lf 16443482325)) (node (node (lf 25840603750407) (lf 17248952529) (lf 25840603750407) (lf 25840603750407)) (node (lf 10920940888539839889416) (lf 3522857) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907840344261) (lf 9150593986187843240088)) (node (node (lf 117108525670533) (lf 136905775554745) (lf 117108525670533) (lf 117108525670533)) (node (lf 25841409253391) (lf 3440973) (lf 25841409253391) (lf 25841409253391)) (lf 972891882211803272) (lf 123710025195727))) (node (node (node (lf 40134925950983) (lf 15503777959) (lf 40134925950983) (lf 40134925950983)) (node (lf 981886983952621706) (lf 140204310257855) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3691307031) (lf 3424633) (lf 3691307031) (lf 3691307031)) (lf 8781650092566125265038)) (node (node (lf 42334217674763) (lf 62129856929839) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528088969221) (lf 3178773) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971885) (lf 7986667543)) (node (node (lf 113810124955787) (lf 139104933028069) (lf 113810124955787) (lf 113810124955787)) (node (lf 828759099802173576) (lf 3162419) (lf 828759099802173576) (lf 828759099802173576)) (lf 56629748359175) (lf 16846151899)) (node (node (lf 47832446984199) (lf 68727732002875) (lf 47832446984199) (lf 47832446984199)) (node (lf 131403519221931) (lf 3473749) (lf 131403519221931) (lf 131403519221931)) (lf 129206375243915) (lf 8265145767599913156766)))) (node (node (node (node (lf 2483134469) (lf 15101305041) (lf 2483134469) (lf 2483134469)) (node (lf 48932092846103) (lf 1144052309766652090) (lf 48932092846103) (lf 48932092846103)) (node (lf 97318524493969) (lf 3473761) (lf 97318524493969) (lf 97318524493969)) (lf 112713566560397)) (node (node (lf 92918464454789) (lf 108807751456828358694338600) (lf 92918464454789) (lf 92918464454789)) (node (lf 52228882915343) (lf 1157564758855909600) (lf 52228882915343) (lf 52228882915343)) (node (lf 66524279136297) (lf 3359103) (lf 66524279136297) (lf 66524279136297)) (lf 132505178546321)) (node (node (lf 86321394720901) (lf 132507192058063) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628003282983) (lf 3293467) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 53332287332425)) (node (node (lf 9731956873) (lf 13798732086115580952630) (lf 9731956873) (lf 9731956873)) (node (lf 129204361715851) (lf 3309887) (lf 129204361715851) (lf 129204361715851)) (lf 48933166964805) (lf 139103053717661))) (node (node (node (lf 1105927) (lf 7047258149) (lf 1105927) (lf 1105927)) (node (lf 12416393353) (lf 17249050869) (lf 12416393353) (lf 12416393353)) (node (lf 1532085) (lf 3211625) (lf 1532085) (lf 1532085)) (lf 61029271330891)) (node (node (lf 1006739467) (lf 16846250187) (lf 1006739467) (lf 1006739467)) (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 1835104) (lf 136901614280873) (lf 136901614280873)) (lf 5973385285)) (node (node (lf 17043571204107) (lf 1974385) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981128999046) (lf 3309861) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 21475344440) (lf 136903762043033)) (node (node (lf 46730922074117) (lf 66528440295481) (lf 46730922074117) (lf 46730922074117)) (node (lf 95119232770189) (lf 3293511) (lf 95119232770189) (lf 95119232770189)) (lf 119310502125765) (lf 53332689936415))) (node (node (node (lf 11208351879) (lf 7986864231) (lf 11208351879) (lf 11208351879)) (node (lf 102815008792731) (lf 14093884496544365527102) (lf 102815008792731) (lf 102815008792731)) (node (lf 16443220149) (lf 3178869) (lf 16443220149) (lf 16443220149)) (lf 122609439695047)) (node (node (lf 11476787339) (lf 16980418733) (lf 11476787339) (lf 11476787339)) (node (lf 15100747921) (lf 3195149) (lf 15100747921) (lf 15100747921)) (lf 16845873339) (lf 16443416725)) (node (node (lf 81605370723237347941498886) (lf 2007157) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716168335525) (lf 3326251) (lf 101716168335525) (lf 101716168335525)) (lf 125907571875973) (lf 6376087627)) (node (node (lf 954862087250813060) (lf 141303956054201) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 61026049810447) (lf 3359055) (lf 61026049810447) (lf 61026049810447)) (lf 43435877294091) (lf 140202833862871))) (node (node (node (lf 22541666164741) (lf 62129454243881) (lf 22541666164741) (lf 22541666164741)) (node (lf 1279038238836817932) (lf 9445881521099197104318) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819308727) (lf 3539321) (lf 12819308727) (lf 12819308727)) (lf 132505178595533)) (node (node (lf 24740957921293) (lf 69826572574799) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348923201055662084) (lf 3293461) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1135011022429913244) (lf 16577667287)) (node (node (lf 113811198697607) (lf 136905641205941) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841543503883) (lf 3309875) (lf 25841543503883) (lf 25841543503883)) (lf 12027736550504451858438) (lf 16846119067)) (node (node (lf 100615985504407) (lf 69827243499579) (lf 100615985504407) (lf 100615985504407)) (node (lf 131404458762415) (lf 3539287) (lf 131404458762415) (lf 131404458762415)) (lf 129207314768011) (lf 9371950412022486253726))))) (node (node (node (node (node (lf 141837671120900) (lf 23623114846) (lf 141837671120900) (lf 141837671120900)) (node (lf 819742003801809030) (lf 140204713140443) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 131404458746023) (lf 3359067) (lf 131404458746023) (lf 131404458746023)) (lf 42336231399437)) (node (node (lf 40134926016521) (lf 62129454227529) (lf 40134926016521) (lf 40134926016521)) (node (lf 10537361549) (lf 141304359002337) (lf 10537361549) (lf 10537361549)) (node (lf 12819292311) (lf 3244411) (lf 12819292311) (lf 12819292311)) (lf 132506252353743)) (node (node (lf 42334217674757) (lf 61030076637231) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905692598437) (lf 3277079) (lf 125905692598437) (lf 125905692598437)) (lf 4228341791) (lf 16577650887)) (node (node (lf 7600842271574581174406) (lf 2023543) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 10994736874783114616842) (lf 3359031) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 127008023060679) (lf 139103053766861))) (node (node (node (lf 78582687194285503361908741) (lf 843877) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10330428896601853558792) (lf 25502392442) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 3195235) (lf 132503030833297) (lf 132503030833297)) (lf 114912724033677)) (node (node (lf 92919001391241) (lf 8255266891) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431759) (lf 3219847) (lf 52231030431759) (lf 52231030431759)) (node (lf 31339638497305) (lf 3539327) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609906966672)) (node (node (lf 112711552868493) (lf 140203773485263) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109426215) (lf 3490077) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 140200551866527) (lf 66526426865689)) (node (node (lf 9731940489) (lf 136905775440055) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 3473729) (lf 1417261) (lf 1417261)) (lf 57730333745221) (lf 9298167940976811278492))) (node (node (node (lf 1543626759) (lf 2007269) (lf 1543626759) (lf 1543626759)) (node (lf 17044376608779) (lf 9445872513900345000124) (lf 17044376608779) (lf 17044376608779)) (node (lf 3825639445) (lf 3211631) (lf 3825639445) (lf 3825639445)) (lf 61029271330831)) (node (node (lf 2885804043) (lf 16175161517) (lf 2885804043) (lf 2885804043)) (node (lf 122608365592731) (lf 3383707) (lf 122608365592731) (lf 122608365592731)) (lf 1531963) (lf 7852433429)) (node (node (lf 43431850270727) (lf 202317723713640) (lf 43431850270727) (lf 43431850270727)) (node (lf 57727112241161) (lf 3260711) (lf 57727112241161) (lf 57727112241161)) (lf 46734412161093) (lf 119311307448473)) (node (node (lf 10182981059645284720644) (lf 66527500640313) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685025453) (lf 3539273) (lf 12685025453) (lf 12685025453)) (lf 119310502109321) (lf 69825364418639))) (node (node (node (lf 7305658333200028598407) (lf 6912794663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815008776331) (lf 141304358887615) (lf 102815008776331) (lf 102815008776331)) (node (lf 1499191) (lf 3211639) (lf 1499191) (lf 1499191)) (lf 131406606491847)) (node (node (lf 7453250302387237781643) (lf 1080992568731861164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123155906756752) (lf 3293455) (lf 123155906756752) (lf 123155906756752)) (lf 16845856939) (lf 5973401623)) (node (node (lf 87420906365063) (lf 66528305913909) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222821) (lf 3506477) (lf 101716705222821) (lf 101716705222821)) (lf 1026937276696404100) (lf 8255135771)) (node (node (lf 47830836387863) (lf 1153058410315055288) (lf 47830836387863) (lf 47830836387863)) (node (lf 11142112669538808283150) (lf 3162451) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12175328513094859710474) (lf 140202699612367)))) (node (node (node (node (lf 9262121092) (lf 15101321437) (lf 9262121092) (lf 9262121092)) (node (lf 963870386419851398) (lf 139105067032763) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8781442908838841073806) (lf 3244383) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 182524098199564)) (node (node (lf 84122371432583) (lf 57731139051561) (lf 84122371432583) (lf 84122371432583)) (node (lf 14832607389) (lf 141304224751857) (lf 14832607389) (lf 14832607389)) (node (lf 16577388695) (lf 3375485) (lf 16577388695) (lf 16577388695)) (lf 132505178579145)) (node (node (lf 81000834017453136196747268) (lf 69826438094895) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1026919682631073957) (lf 3473689) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8523341879) (lf 1777753)) (node (node (lf 1224988445433233416) (lf 66528440279127) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 96218878664843) (lf 3277113) (lf 96218878664843) (lf 96218878664843)) (lf 118211393151111) (lf 139103322218709))) (node (node (node (lf 13221568645) (lf 1892581) (lf 13221568645) (lf 13221568645)) (node (lf 10330573028832560971784) (lf 17249050875) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1080961229026328720) (lf 3342691) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832738501)) (node (node (lf 6198790635083801870468) (lf 1958123) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551960982613777399822) (lf 3285391) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8120639513) (lf 1294366) (lf 8120639513) (lf 8120639513)) (lf 745559)) (node (node (lf 112711552966797) (lf 140203773452463) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196615) (lf 3440927) (lf 96218610196615) (lf 96218610196615)) (lf 140200551768223) (lf 66526426767385)) (node (node (lf 11879456905) (lf 135805189939383) (lf 11879456905) (lf 11879456905)) (node (lf 1351104630041640972) (lf 3178821) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12101532535098123534404) (lf 53332690034767))) (node (node (node (lf 4764917767) (lf 16443547813) (lf 4764917767) (lf 4764917767)) (node (lf 50029859659787) (lf 69827243663455) (lf 50029859659787) (lf 50029859659787)) (node (lf 7852171285) (lf 3375473) (lf 7852171285) (lf 7852171285)) (lf 12322920488879339945998)) (node (node (lf 5033517067) (lf 16980517093) (lf 5033517067) (lf 5033517067)) (node (lf 15100797085) (lf 3178761) (lf 15100797085) (lf 15100797085)) (lf 3959775259) (lf 16443449557)) (node (node (lf 25840603750411) (lf 16175194289) (lf 25840603750411) (lf 25840603750411)) (node (lf 57728185999369) (lf 3424553) (lf 57728185999369) (lf 57728185999369)) (lf 11953940565910847266820) (lf 136904298930329)) (node (node (lf 117108525703317) (lf 13872496543862660726840) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611185293) (lf 3293515) (lf 11611185293) (lf 11611185293)) (lf 936859236700815496) (lf 105785658228184424664186958))) (node (node (node (lf 40133315338247) (lf 16040911015) (lf 40133315338247) (lf 40133315338247)) (node (lf 981871590655615114) (lf 140204578889919) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 7986421815) (lf 3309943) (lf 7986421815) (lf 7986421815)) (lf 8191291231262545068174)) (node (node (lf 42332338626571) (lf 1957999) (lf 42332338626571) (lf 42332338626571)) (node (lf 24741763391493) (lf 3457297) (lf 24741763391493) (lf 24741763391493)) (lf 139100906021037) (lf 6376054807)) (node (node (lf 113810124972175) (lf 64328208916533) (lf 113810124972175) (lf 113810124972175)) (node (lf 828759099802173604) (lf 3457327) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630151028807) (lf 16846135515)) (node (node (lf 30238650327047) (lf 69827377979483) (lf 30238650327047) (lf 30238650327047)) (node (lf 11142328850567594819598) (lf 3293523) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 129206509478091) (lf 122609976598687)))) (node (node (node (node (lf 2483101701) (lf 17248821471) (lf 2483101701) (lf 2483101701)) (node (lf 48929945346069) (lf 1144052860663447770) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318524526761) (lf 3375457) (lf 97318524526761) (lf 97318524526761)) (lf 114912724082829)) (node (node (lf 110511187370119) (lf 66527500509225) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696870935) (lf 1157564759124410608) (lf 34636696870935) (lf 34636696870935)) (node (lf 3825655833) (lf 3473789) (lf 3825655833) (lf 3825655833)) (lf 132505178579089)) (node (node (lf 95118293049483) (lf 132507192090831) (lf 95118293049483) (lf 95118293049483)) (node (lf 1368103) (lf 3195163) (lf 1368103) (lf 1368103)) (lf 34638576082975) (lf 66526426882121)) (node (node (lf 149534722342920) (lf 65427854778423) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204227498123) (lf 3211583) (lf 129204227498123) (lf 129204227498123)) (lf 1035945575462789254) (lf 139103322218653))) (node (node (node (lf 13221666949) (lf 1876069) (lf 13221666949) (lf 13221666949)) (node (lf 12416393365) (lf 16980599005) (lf 12416393365) (lf 12416393365)) (node (lf 483383) (lf 3539301) (lf 483383) (lf 483383)) (lf 8117504253868195217548)) (node (node (lf 7379454317793767399558) (lf 16846282987) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 1638472) (lf 136901614297257) (lf 136901614297257)) (lf 1794263)) (node (node (lf 7527046286980775231620) (lf 9372026984762366017710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127004935774343) (lf 3178789) (lf 127004935774343) (lf 127004935774343)) (lf 1144019320927797406) (lf 136904298930391)) (node (node (lf 15944596496389) (lf 2039929) (lf 15944596496389) (lf 15944596496389)) (node (lf 103915728511147) (lf 3342661) (lf 103915728511147) (lf 103915728511147)) (lf 12101532535098123534344) (lf 69825498701911))) (node (node (node (lf 11208302727) (lf 7986815079) (lf 11208302727) (lf 11208302727)) (node (lf 10404369013426366930954) (lf 69826438225983) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12416622741) (lf 3482023) (lf 12416622741) (lf 12416622741)) (lf 131405666967751)) (node (node (lf 11476770955) (lf 16980517037) (lf 11476770955) (lf 11476770955)) (node (lf 10537345169) (lf 3457291) (lf 10537345169) (lf 10537345169)) (lf 12819341499) (lf 14832803989)) (node (node (lf 43432789794823) (lf 17248952497) (lf 43432789794823) (lf 43432789794823)) (node (lf 10920940896786378440712) (lf 3244331) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 112713432342661) (lf 9150562459341049888920)) (node (node (lf 117110136348821) (lf 141303956299961) (lf 117110136348821) (lf 117110136348821)) (node (lf 61026049810471) (lf 3457357) (lf 61026049810471) (lf 61026049810471)) (lf 1663051) (lf 140202833862875))) (node (node (node (lf 13745036271621) (lf 1108016365720617126) (lf 13745036271621) (lf 13745036271621)) (node (lf 1286173) (lf 9445881521099734106334) (lf 1286173) (lf 1286173)) (node (lf 7986405415) (lf 3449251) (lf 7986405415) (lf 7986405415)) (lf 8781650092016033906830)) (node (node (lf 15944059559941) (lf 69826572574823) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140078338053) (lf 3195157) (lf 29140078338053) (lf 29140078338053)) (lf 139100905971869) (lf 103367511432038939215052822)) (node (node (lf 113811198697611) (lf 139104933028053) (lf 113811198697611) (lf 113811198697611)) (node (lf 828759099802157192) (lf 3195187) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687948871) (lf 14967070875)) (node (node (lf 10256777044238889312262) (lf 68727731871803) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015240155303) (lf 3359063) (lf 105015240155303) (lf 105015240155303)) (lf 129207314800843) (lf 9371954918371161194654)))) (node (node (node (node (lf 4630618117) (lf 17248821469) (lf 4630618117) (lf 4630618117)) (node (lf 31337759285257) (lf 2072701) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030849705) (lf 3490145) (lf 132503030849705) (lf 132503030849705)) (lf 14832738507)) (node (node (lf 110510650499205) (lf 1925227) (lf 110510650499205) (lf 110510650499205)) (node (lf 52231030431771) (lf 1157563659344281824) (lf 52231030431771) (lf 52231030431771)) (node (lf 66524279136281) (lf 3383707) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353681)) (node (node (lf 95117487743109) (lf 132507192058031) (lf 95117487743109) (lf 95117487743109)) (node (lf 56627600613383) (lf 3326235) (lf 56627600613383) (lf 56627600613383)) (lf 69823216607263) (lf 66526963769429)) (node (node (lf 97316511015049) (lf 140204444672231) (lf 97316511015049) (lf 97316511015049)) (node (lf 1053944579064430763) (lf 3350935) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729259987013) (lf 139103053652125))) (node (node (node (lf 1006706695) (lf 7852564549) (lf 1006706695) (lf 1006706695)) (node (lf 14563877001) (lf 141304224719037) (lf 14563877001) (lf 14563877001)) (node (lf 1532087) (lf 3309929) (lf 1532087) (lf 1532087)) (lf 52232104534031)) (node (node (lf 1812045835) (lf 16846250155) (lf 1812045835) (lf 1812045835)) (node (lf 12819095695) (lf 3482023) (lf 12819095695) (lf 12819095695)) (node (lf 136901614280857) (lf 1966192) (lf 136901614280857) (lf 136901614280857)) (lf 7852466261)) (node (node (lf 25839664226315) (lf 202317723713640) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981531652230) (lf 3326245) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 2621502) (lf 123709622493385)) (node (node (lf 46732801155093) (lf 66528440164409) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3342663) (lf 11611234469) (lf 11611234469)) (lf 110514274869385) (lf 69825498701855))) (node (node (node (lf 13355835527) (lf 7449927751) (lf 13355835527) (lf 13355835527)) (node (lf 120407194837147) (lf 14093884494345342271550) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148056213) (lf 3228021) (lf 12148056213) (lf 12148056213)) (lf 131405532717255)) (node (node (lf 13624270987) (lf 15369609389) (lf 13624270987) (lf 13624270987)) (node (lf 86871888822416) (lf 3244301) (lf 86871888822416) (lf 86871888822416)) (lf 12819325099) (lf 9003002018649834291348)) (node (node (lf 81605370723245044522893318) (lf 68727597867109) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 92919941079177) (lf 3375405) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 8255168603)) (node (node (lf 954862087519248516) (lf 1153058410315284696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34637770711055) (lf 3408207) (lf 34637770711055) (lf 34637770711055)) (lf 58829979623499) (lf 123710025162911))) (node (node (node (lf 40133852209157) (lf 66527500755017) (lf 40133852209157) (lf 40133852209157)) (node (lf 156132597514260) (lf 9445881518900173848766) (lf 156132597514260) (lf 156132597514260)) (node (lf 12416639143) (lf 3162491) (lf 12416639143) (lf 12416639143)) (lf 114912858316945)) (node (node (lf 42333143965709) (lf 69826572574767) (lf 42333143965709) (lf 42333143965709)) (node (lf 10773348927599102173188) (lf 3326229) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1135011022429847708) (lf 14564384919)) (node (node (lf 113811198828687) (lf 136905641074869) (lf 113811198828687) (lf 113811198828687)) (node (lf 58827026571307) (lf 3326259) (lf 58827026571307) (lf 58827026571307)) (lf 12027736550504854511622) (lf 9224371956933029609626)) (node (node (lf 118208171548823) (lf 13946306041455445884986) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015105904807) (lf 3211609) (lf 105015105904807) (lf 105015105904807)) (lf 1053962173398221003) (lf 1843297))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c752cd07145538d61118e891c6a150a751c44f0d8e072457a8aa316ea2f9c21c82510d613a862698a249d3f2bec74ecd11000d2cce5608b329d371fb4490866c92330cb467989e506de12244d38307077620d448c840c83df14340f782b0838b202c40386c10f66071474cc6b115ea32045f34e97923e246474ac8d310693a4e2b886509ca339442a1853f0d5a09442238469038a3a4621c8af51d1f32045ba4e8d879a0dba745c91f123220d2728c5430a7e111c2658e50962b320458a4e2d815a32c2606cc851819094e2a1853f092e128c2658e2d04a53a2638a87210d613a1e6fd853e9d0b150c741cdfd12913a062578e7f8e5a39f64058e7b983e2b0473ccba90a8539de29f8e759bf6065a739cc231ce3396429e4e6f8d6207243b3844f144939b64f086fd13d139ae0e484d30d8e2892734c80b1ccf065c732cc1d1cc7315c5774e61832e397e2a18dfb9bf62bba72ece0f1015396e29f8e5995862eaa72bc071063608b472ac3571ca72c3c5a8cc5716a1394612b8dbd0385393e51587bf1c8d39364f38cc09c97389c4054e4995462f9c3584e479a0e201a699cc1f1a66289a722c9451c8737644034915922a20d2720c9df198138fe4f48cc09c471eb47118cbe9c7b327c5b54e3b813a003a71ccd07101538de21a844704ae14f471ac7b31c672eac4038e319586308a717c2571c5b10e4708cb1918d62de26dfc53d1c222e8c55c8c91144e36fc5154e2b9c32289a3d0c6b30d6e1e82714c8071c4f37644a44e2598ae3152711c7bf0f7a331465d892114f938862698a269c3f32ec4908cbe9c3b111c2278e1b945638666488ab91c2f2e8c2a14e1589e613b42204e13889e28aa708c447089e14f46e5cdcb14552a265448cc09b7f1d9c6df4e0f983e2b045d4853e9c1b14f4705cba91c132b0460f880a9c0f14f4702c8051c072ea4700cc21183d37fe4a4853f1bfb31546fdcc57174d37e61168df7974a37d663b8b0c9be71b1c5158df199222ae46f7cba30a7d37b662d835716ab2b0c5aa4deb944e29746478de9993e32720dfc9f10ece095c58c8aab16f22fac21c81bf0d61379e55f88ef1bcb31544a24de3957e31546dd4de198a2377e6498c909bbb1ab412b4ddb813e32da6eccc5518ae30726ebca7b1989341e6838c909bab1dac3658dd38df21ae26e8c09b001d373e52d8a5d10ba266a6e6cab9192228aa6e5cc9119262e8a6e4cba31b8f2ae46488a269b8b11f42204dc3814e32c26e0c9a113cd36fe3638257039236f658a8c8115e936ee44a89489b73155c2ea4db7940e35ac4f34db5890611f453d4db3887a10fc2614db180160c1418483a3088235ec4d18d7e9b5f1f8449981710d1219d26d6c3d1196535be47788fd1ade10426d5cccf1b5331444a24da792ee25e44ba86b9088235743ee89a10a5629fa6d2ca4712f2362c6bdc5251af5368e3ee8d709b43333430180e50829232653c899f1192367e46d88349b13281c6c44d9d8f1e1e0c35c4d9b8fba36664d08a7a9b1725d46c58d5d134229e26cbc69b0e96174a6cac7e11b2724cc53e4d9191ba32ca6c7cc81166d36362928a0914f5362e4bb89750d7235746c4c7d714f9361e3f086891049361627b84f10881360e6c189751b02277c679881309ba29ea6c1cd5d14fe29e44098a3513bd36064ba89e09aff24a45028a789ad71cdc6b54d7d94ee29fc5048d7b8a5611026bcca4713d228246794d778a0e14e26bac1b70376344a6b9c54b0a8e344e0038d130d6135c64d0870c9adf05c465d4d6d8f2617b441286fb1ad71d0435c4d6982d2058c0074d67827605c415787cd197535966a385cf0d9a15a26b1c069010602146588cb7084a256c46388d311b2351c41a886d10de173c1b886cd007215a2682c4291a09358646788c31069357e4ea83769abb24a449788349ab7005c1da4d5992be27426abc3b11aab2c946a9cc5716c935462ea85d30aaa155c41a858b001d353e3468ceb0baa174c41285530e021ae26a4ca2b13a235246484d4d98b2251a6a5c6b70b321f543c188249a93324c6394d47915e17542e988491a8b21b441a4d43900635063098d3f983234f66498bd29a7705c40d94d3985e20eba69bc9d1139a21e44ce4d35964e34ce6108c989a631a2c4018d2f8f7a32ea696c9f1144d34ae6618d2991aa32e2693ccbf1246256a692c3790761348e616882c9a430dec1f64d1f8fc2209268ec7810d71346e685895a9a3321041da4d17967a34560038ab31561344e5f68d1198962ab2687ca771989343665c88c91985342e457837706ea212c684c86f1069341e6498c189a0b230c46788351a07246c4ad4d01923232d267fcc1919fb324c5914cfb9656327c60b4cf99246331267bc37b075933d64f489e712f2269c2204cf3897a12dc2204cf191222742677c89313a133b62e985d50aa6155435c85870aae162441a800f0bea039a675c7350e7e1ae2674c2d51951339e4688cb899cb142429e4ce382ca05ac0cd800f0aae18da670c879110a20b266fc5070f66094415682af008e07da66ac4af19aa02b46554cdd866a0c0c2204cdb99620cc465a4cd98cf2155c33685f1001d335e3d787b50d61335624984ad19a70dcc6584cd18b02156435c4ccf91e623e44164ccd81be180a665c66d0cea037c3004cc993a22724237899c998f16e42d780450afd) (ReplayFast.packedGroup 6 0x202c60c8ab919223c8e7368f2192ba28aa78fc6c714553c764f4895d1d4d3c6e1548cfb10153c66362880b182e306c5638abd16562f0c154804b0b613c5e3378cba9e2b1efc28a880519f60ab2789c0bd05513c466548dd1995a0b5c655408f811e3742787cca9195a0b346574f0d91fe2512785c167001d38ee0488e3a9e130de40734ef595722d846488a2714561b1c4b888291082280c26883ac9de30fbc4a28b6b193e313a777ccc11dd3124c760c6cb0daa27a26dfc8ff04f3224c4a0425584a609e46568245036a03a412a881f052236fc520ca4119853a8e70a8cb29d2f219c1944e8989ba135c53c4dc19b823312737c99f1c3b23147604d37832e0fb468fce3d15d10956778825304f232b405f8245003606d40748ef5195e095414887850f2e1e4466186b90dc2347c69b850d1d46386a6f8ccb51bbb3a5c4ad4d83918e20d269bcef11dea32bc13c8cad036a03a412282550522094c3cb8cc30f0a1e4435c86e1003602fc7748d1f8dc2125c2518ddd099637c4744428f908e20d212acef5195e3bc4777825304f232b4122828f1a3e331428a8d37198212bc29e8ba117462e945638ab9157a2cac6488b0d1b06095466184f91966040465c8e1d010a084c65b82b10d1a1eb43e68825197633ac2f68a390efd387628a8db684ab3bbc7788ef5195e09e4656828f1a6e33042578d1f198a145429e8ba3157232445d28abd161a09546c1c25304f232b405f801b036a050c14a814b031a001c1168cbb15422ab4387871b0e4e1cbc5518aaf196e2bd45f686811cde1ac44128cc30eb61f6c27c86b91966040465c8553148a1b7a69bcef5195e347c662851504f232b41478ef11dde094c4db8d370a7a2e845d28ac7157a2cac64e8b0d1b063c2466184f91966040465c8f0b010a084c65b82b10e961a3470e4f0b8a2a3b52784ceef1de23bd46578d1f198a14544db8d370a7a2e845638c9d174a2af45868d8304ab3b545d18ab919222e845638b2b04a9360e13c80bf0036050c14a818d053a001c1168aa1154a2aa43608aa3154e2aac57a8c6716320724219843504ae1abc3b38dce9a6f26dc77a8caf1a3e331428a82791de23bbc05f801b092e128c10f853f17422e9c5638abf193a2bbc0cb8ddd09a6050c14e800714b629745508aa510ba2a8c5538af518ce0724355899a9a3f09e4656828f1dea32bc7788eef04a602fc00d8dbf198613e46c28cb308ce040465c8d1f09960a6c6ee84470a862e9c55f8aef032e01a40358085000e32dc5548aab1a9e2c643ad82569a3f3bbc13c8cad1b7e330c27c8cb3020232e46c2846714920a3c77a8caf1de2094c05f801b0a7e2e845d28ac7157a2cac5868c7511aa32fc6c18cc1095e347c6db806b0426088400382b115422a94554876115462a9c5558af518ce2c6412b843503921aac3638d369b6f12bc76a4d83803602fc13c82531dde3bc477a8caf195a0a3c6df8cc31b0a13e46598101197214fc5d28abd161a2e845638b6b165613c44d18d831a3e3b540418085196232dc679874b13cd347e0a5818d197619ec68f4d83995a36144d1846709ee124c25182150956377465884cf1b0632d40a483ed056223bc3d68db714ed360e6bd8d8298f731ec588cc2116213c1e0f3853d17422e945638abd16562c341588f058dc608b268fc2950296347c1164e1d8f5a209212ac279017e006c035818d0426001c1588aa115521d845518aab15ea2c6412a82569a3f32ec3878d1e9b7f3bd46578279017e006c6df84cb0a1a38746ee4f03982a2c726dfc2791de202fc00d8dbe9dff23646594dbf8a7e2e8c55c8c911dfe36fa780c085032d36fe51384d31b7d3bfe24b84a31c42377277ecab718c93bee4f58a269df3052c0cb4ef78926279c4f08741108e261277ac25304f20b3c6564ef38d3232da778c25304f232b416c8caa9ddf094c13c8eed995a0b6c6544eeb8a2a14fa6e2c45309ae3712774c53d17462ae46488e891b7d3b9e5d08ee5993e2caa771c79f197204047584ee198ce266a75dc2571d761ac276fccb1065a32d276ec8c71d293b6e1ab883912e13b166c284f71d893b6618d83e69daf2aa40034ed5832e3b4e6fd85389d972afc57781969d7316e42d888590afd3a2621b8eca9cd7001c12b8e679d722aa248bc917123a20d2728ce6710112c7e55b8b1e9c6b079415884690459095621a8e6a84a738d40c58cbd04f202fc728821105ce0a4c1298ba91582307c403880b0ec2095475d8e889da331ac5f54ecf83d608b2766c4af0a793b2e2698ea314493b264918d7b08193b1e1dd836e9ca309e46568cab059632bc00d80bf197a39445d48ac1183e07160e287b9100d3b164d18d7c9d871cac3968cb719821a740558a8f19e6346a760c8d110693afe3808876922b246c48a4e3584f232b465482cd195e0b5c6558e3519793af674482571d772fac75ccc6b16312486490895a9d6f124c25784ab198232c454780ab0852346a63fcc8118fd3ad63b38a269ce739cc4034e3584f202fc00d8e349d671a7465b4eb191ae32ca757c73913cd3ab65218e6c9c6f2dd421c4e359c6a202c60f8ac11752150c29f84970946132c6eec43916ea2de45518aab15ea2c646ee4e358e42088c71a854317ce2fac5d48aa315562b0457a8b19183e0724403829f1c6d37766ee81c89d571c84754c6c71d4f)) (q (ReplayFast.packedGroup 6 0x2dd421c8cdf0f3a1e7c3c58cb90d7203bc39e800700da0b2c657850702863d3c0cb8d931e473b945744cdf888e125400d81c315ea2a8c5ba8439197a330c66f880b1dd3306460f8ab9158232445d4853f1d5b13345134cdf888e125400d81c315ea2a8c5ba8439198632f45f38b01195a32ac3608ead0f361e2435c86e10d6227dc5138c8f158e2cac66f8adc9d5b1b042238495003632f46568cab04aa32e40778f4d15bb0b2c6574201888e124c00d8ca91dd209dc1008211095e125c2558223198232c456e82e29a5f0c1c1bb4add95ba3ab46974d99998a1fc46cc4ead8f321e1c7564f1d888214a42054d2f84ee32f465c81091966108c4058c1f15822ea476087a30d6e1dac3b787710a7e140c78e875301560dd46978cb50a263d42697c16d065a0cbc6974f1d948627a256ec277197a03a466187a71d821e9435b876b0ede1dc456e8cb30846059c3a98f1c9b5710e455b8b7e95bb32f407480f115ba059c20e8cb51c1614fc28185050a2610e46628b7b14f62abc4d18aad000e068c01e8d2f841a0b220b3c69101560dd40d9816102de059c00785570b9e21d42cc4add997a202c60c8ab919223c8c515895d13d21b2c3a942019dd23cec6548cab1b5632c40538caf09262b7410086b70ed61dbc3c38cb9021232cc2118d2f0a0614547a8ccc51a1629f2697ccb1021232cc2118cab014e34bc65e4d93855a0abc023800715422a945518aa715ea2c0c0e386ab03ed34be6588e5d1956124c0da870f1ea23d8c121470596560aba100cadd195232ac6d58cb1014e32bc2498cbd04aa06d40748d931966108c7b287991ec21ae465f87051a5e33047b485030a2a14446628cb51ece3cd41004f698932111c6f94f678e1e1ca41218cb70e121a442e681b30aae35a27b2ccb1197a32bc6c98cb3084632ac0538277088e124c00d81b519721e8c07986b30d761b2c0e3824315ea2a8c5508007007a083c7b1c48b06e9364e65580a7088e124c12a801b036a04240788cb90f323d8435c8cbf0e0a34bc66084991e9a1b044058c1d183e2afc5608c55175214fc28185150a2233141008cb49a5f1cf47a78dc1048614fc0f08ba916660ab2382c6f90e0a090a100c20104861cec37e8cb714fe224451dc8ef128d0806385820114f629fc6c68a3b14663574220830b08c92b766548cab1b5632c40538caf04ee32f412a80e91986364c65984230f4e34bc3d286b70eb61dac3b78add08ce14342368f511016305c5638b2b055a0aa43de813b197619fc0d94f519956124c0da870f0486083c030837495bb32f4302844700363d4456e84b31eba202c60b8c19158e2ae45958c911e3e095400d81c715ea2be45518aab17ce2b7c358810d0f7202f41574f5d8d821c4c7ac4add84aa006c5c58b8d15462a9c5808add15ee04340e38005017a1aac0fb87aa9a5f18146548cb11966108c65580a7195e111c2498255003606d407486b30d761b2c0e3824315ea2be40f08aa315562dd456f810d017a3d74233850d041e0aa402d8b2b03662b1c33f8c171a5e201a7aec4390a0e1eae7a582a88f4f1eac35a87a69b27330c6578277088e32f412a801b01e23d743d2875b0ed61dbc7b18f4d0d821b1c5158c9119262e8c60c853f100a140c28a85110f7a331465a8d9319753d8e223850d08da14fc5d08ba3158e2ae45958c91055a28ac3dc86c71eb13d8621486971a353d7e28a8cc49ebb32ac0538caf088e124c12a801b036a1acc35d86cb038e090c57a8aa31542001c01e820f08ce3d32777c4c7088136ae24a8caf088e32f412a801b1dde1dac3b78dab0f0e32e40798f4d1be61b0428185150a22202c6628cb5183a29f455f88ef124631544a28cbe9eb71b043888f599d32071a6d5ceef0ede1dac3ad86b5095a125413b8447197a330c3d586051b563d446f9c53f1be6382a7a8c01b0a06141c28a85110872331465a8b7514fa2a8c477893315b62bd465d810d038e1ef406180bd0d82202c3278f47982e3bd664f8bdc9be714fc5d08ac71656095400d86c1038e3d3457a8005017a2a8c58086e89b5737cc28185070a2a144421c8cc5196a2dd45bc8b7b14fa2a8c5558aaf1aba24cc4918c5d190e30ac41b8cbb197e3bd46d54df3803609540788df31e993bbe2568cc1092a32ac13b8447092632f412a801b1dde1ae43d186e10e7a18147a78dc11ea23d1c3608805182e2b1c59582ad055e02f40238f57821a3d560038adb1ea732045504f478036071c57a8aa316022dd45f384391e963d1a7a8c255003603c47a6853f0d8238126e0c5151b813d3e3df8dc09e9b071c57a8aa315422c045ba8be7000e10e42838f411e973b9c29f4f49993e2e82777c4ad1ddd3d062838f411e8f337c3584f458dde07da7a1c8d9197d1ba615482af0dd207da7a0c7b903e20ab279fc8951c953cf60848eb09e7732ac1688ca89e73202c6eccdd912893cde4a38f359bb2202a792c50314f9140655f8c55129113fe280843d09fd3ba67878f11095e33047748cad09263c94799c78b1d5b3ab435c4f31872232d2792c255197a08541118497095e3304223801b19863c943ad880b182e30645638ab91656324451586c703922bd45518b7517ce10e435885070f720ab2797c30312fa0f44796c8b510693cae0e4882d15ea3ca66408c249e4f140c29f4f25998632f477484930d72) (ReplayFast.packedGroup 6 0x278423083148d3b0b442558cb1195210a465e8223042a111c12a801b1016305c5638b2b0d3a32bc78a8cc51ed21a2c65d87bd05560ab40ab8201017a34460038d1116f53da64ad892119f232ec3de82ac9e9b104465a469d997a330c16882231016306c55e8bc318322ae464884ab196232a421484af1982087c24b84470926006c7a6837506ee346c34e868b196e32ec1668cad037603cc08489c9196610e41818307098e110424689e713c21b3c4c24f4d997a088c4058c19157232442558cb1085212bc6608493059a06c4656895b021222bc6598a2b11a6257441a886b13c134a64638331106933864cf89a3067e1104181836e891f123c1064b8b8b7216dc2b8856d144e27dc6b949c996ea2dec5518aaf18ba2ab400385710b6215244d0c97114550b467b48d29195232ac65e89a11962029c223849300360b4465c8f93195e3e3c7a68c1b183a11a410085150a222af455f8b7516ee2dec65a8c7518aa2a8c5538aaf083a2bd45c58c6718560dd40e384b306621aac36086c71392338444f8d9e939327244a34de595462e2c25942d7957e3792168ccab014e111c249801b05a232bc16b8cad021232cc211837706060c141838f9b0a0614542888cc5196a35746b48f8a9393272442e8cc89e9b006c7cd4df39202251a53cca79198926862568cc1195632a42238493003606d47d08df319720b446578f9b0a0614542888cc5196a268446d8d5c93433cf44d0873d0d72281c46449a193ce27a412189a1091e267c4bc897500b6018441a8441073610526f9c4ad1982125465584470926095400d81b505a20b5c6578cad1be603cc10085151e9a2dec66286c1155e2ab4003803d13421d4479f8cb69343279c121848f1342083a616cab1182a30b27d0c495195632a422380690152023c65b80bb112a32ac1688f9d195d3e7e57c8c6b15bd3e7612a801b1f1e3d3460d86c10d8a378e55e8bc30b7137466f18c1c9a5332fc7b48dd11a513e6e7078f8e9d133a246624f999dea2e8279ec74912ee27a26e8ccbf19523cf46e84cf98a2a144467c4f9796622f8662b8be09f2b1b142d84f9385a232aa7c8cf3d19593da67b48cbc99c705940b58ce3001e19842ab85ce9f1f201c7c6c80b0dc61ecc3608f589d4f270c7534f7d9292314462a8ab9157e324460e8f7c9ed3330c7b48ca89eff3d0421c4e6f9cde29fa7b4ccab00363da429f8ea905a232ba754c44704022dd45518af5038e1b047544f7b98ee2f0a7b4c4471efd3d460e38af515463dea799c75f144d080623485070871071610081c51ea23da47994d998a0614442898d99195d3e2e20b841308220cb41c684409e6712bc66084931e6632b27c4c8ef12893d4665e8201038a088c40584970422062c2238cc31eca3d4413b82e89ea3006c3824f4f9ea22b6a799cec11e653b8e79089e89d57006c67dc80b19bf3d94382ceab0391071665e82010316124c0da8cab19be33ec7718cbf0e0a33040e2827701fe32e43cc87870d723d3c65b8add91222b727a7c0ad0e76090c0ff82e495bb1ca472541c5893232ac223849304aa006c0da8cad03861e743cf878b15ea32e435c8aa301de07145508b75182e30740038439158e2afc5958c5515ba370465b80ad0e76090c16581e1195e050c1544dc191222522382cf691956111c2498255003632b40e1879d0f3e1e2c57a8cb90d722a8c077873d059607145508caf182e001c7a78dc102862b1c3824ee39ed23b8a7c3c06f1f03051c0cb4f758a0a142467cccf9196919f633e8cba9dc73b8c6564f6981fa03fc7ba4f5d9342331267dccbd088e095400d8cc319f609dc07e80eb19663e0424c8f5d1016306460f8ab9158232445d4853f1f0e10e45ba8aa315ea3da27c3cead19853d7624c87a7197a32ac2238493036a1c3c36087291eba071c7a68cb70eb62bd465780ad0f4a2a8c12186b30da62dd40fd81fd0baa174421c8679098e16642208875060633527c2c7bb14bd3e0e2dc85b70d8a15c474f4f81997a330c1a084471ef211a429f8f7f97462ea455c8ac11922307c7bec80b100e1b040e38af515461b8c7bdcbe7144e1d7c3584f79888e12cc5c58b8d15462a9c5ba8af70872071c7748f778d82202a747c4691b2712cc21c8e8f171533ee65e8cc3195a33ec3cd87891b261ae256ec50715b9364e223801b03862bd45518b7504aa364c660849908723ba40e2ccad1956071456e4e3180de16dc02581969b27111c0e18af7154e2e3465683411956124c4db873d059612cc4f38caf08da11a44d08cc50f7e0ab459a8e31038933ee223801b03862bd45518b75154232b465e8cab04aa32e4077800719f633041658499195e10e42838e0f038933ee65e844703862bdc5538b8d195a0d0465589b7096611b423482cb195e050c0e28cfb0551337e100801b1962337c13b80fd01fe364c7baccb91ee723846594f719bd22e827b7c1971edb39944034d939962125465e84471986364c4058c19157232447b5cf651ed33c7c0e34f6790fa251a7b2caf51ea32a8c5ba8f509e8732e47a18cb29ec716e42db81970d8a012c74fce9f038d3d867a98af49ea33ba421c4d93997a330c65884ad1982125422384930d82071c57a8aa316ea2f9c21c8ee9100e1b8c358875b1d821e9266fc4ad198212546558cbd088e124c12a801b195a070c57a8aa31542))) (q (q (ReplayFast.packedGroup 6 0x14bc7c58d2f1ab92ec647788fd1f1614bc6624adf92f20c0c27a846495b7043456d8adf15462aac5508bb1000e15c42db85b1110e154266bc9010a7e141421c8b7516fa2a8c5598adb17de043466b80c3017a193a670c67f02de06ca34ec80b183e2b045d48c1d157e315460c8ab916c232e465880e901e214fc281869d196a10740b6837705d62514477841106f20eb234ec53f1982141421c8b7b155e2ab4003803d0d3a3ebc65d469d8a7e144c662867f02de1fcc6708cb70d3a27264e485f10bde1ce46a84ce18b363e247d24cdf8a7e0b3616b8ba6821732f40e28ca905a2059c6848f91197e12ac65884af1982087c111821504220b346578fa31976338466f8ca91966108c2238493036a03a465684f905223c5465a817103661a1465b880b182e2b1c595810b0a2a33141ba837712660cbc6d8410b84aa3c4c12a801b02162b6c56f8aa315562a8457c8f189e2b32a46598423092609542888f15017a03041548b31157e2dbc1f3831706e93c5612a801b02162b6c5518aa11e2933866578fbb19c13c6e0038f6103913386657849304aa338465a81711e353c660e48f19000d3c6e6578f1b12663d7c72e4f1b821232b465781b501d20dd41bb832f065a36141488e5d1b63140c28a8411198a03842728db1001d33862498ce09e2b001c0aa8f1a99c3144429f8ba117462e9c1bb8ac715722afc1758b2b16c231541d682a907ba2512166ccbd197e338465d82cd083a32d445bc9011e710b3665e8cbf19c232ec24982cd195a04244058cb3183a2afc62a837506ee0c1418183071e163ebc65a832f06620cb47da800f106a110445b8403080e13bc13384ea9e1705847854ce1892605bc78a8109101632cc60e8c1f08462afc5608c5517520dd41bb8303060e3e246704fb7925632d2670cfb5196a2514670853f11fe0ccc19b8503198a110441a87f3141a29f27dac32d1f16148c2204ce187a6251429f88ff0a0633143f98a7f14fa28246704f91895632c42498cbd0852346c3458cbb1f2232bc7d1c7bd04460854223825500363edc40480bd18460aac59acac316692ad60038ab71569342665482d1095632c471d80bb013a02ac0b384af1982088c10a81c5088e124c65e8255003603a47d18cbf1a1232e47de8caf1f6e3ed465d4fbd997232a42558cb11c7612bc6608223092603a40b0880b183a307c55f8ac118aa2ea47de8fbf19753f0e2d885b7107615427dfccb9195238ec29f85031f5e32d420e8f891f7d3f0655985711562001a7dfc41308220cc41ce8d9e9f7b38ec04e80ab1f6b19fc2f8863711b6159c36686d913d1342665e81c519520b440b38fa3197e12ac6588e3b0176088c10a8211088e095400d8d09195e3edc65d8cdf19523ed47ddc41d1f733ecc65a4fb78f7a202460b8ac716560ab4155820102ae34427dacca91c7605947da492d925a33127dac2551f6632d47da88ef126625146628c4f0f7e14545638b2b05593ed665681b501d239742818411082603841968d8505213ece2888e5c9f5323bc79c4fa7957e3e4e60e880a9e3b2a9c5dc4d09895632c410f8223092e111c249801b01d20b3465681bb0212202c6598c1d183e2afc5608c551752342465d81b11f51342660e8abf18aa108c71d8161017602ac65b80e91f5e32d41c78fa711de3e4c21c84c71e3a0dbc46588dd1a113c761af83031e393ec629484409f5f24044a24fa9884638ec0b080ab01223e247d44fad887220b45bd8fab989630aa7d4cfa5196a0e3c7d3c411081e148c294835f088213d41e84fa58a7e140c2898cc50fe619d453f870710e2165a7d1c4ab196202742578cc1092610a40d88fa192b6235c4678d6110de21ac1b789e112f20c527c8c8d519720b347c84f9398362af45e18c17158e2f745bd8b7d155e2acc5568bef000e335c2b886490c0e16c277ec16f0fd219ca4e4c5f10bde17b46a888d18e8a1ae234ec6370ce619bc2de8d4682cf234434e8cbf197a0b442558cb10446125c2578211139209dc0dd82e31986202c60f8ac11752307455f8c5518322ae46488cb91952111c24980e91456289c4f58167083a14fc4a28cb50a0629444778901198a29f43f98cba82cf33044ae8e6d02ce32dc29f8949099a221c77e8438939327246614f69995a0b346544f499e922daa77ecb7f1dfa25c2794c5510b711c1656f8aab15f21c125e2cabf1789234665e8cc305a212ac6588223092e12bc654880b18322ae45e98c9111a227246608447092606ec0848a2b144e32cc4ae842313c239b41ba8377091a21cc1818307136a110441a8a49098e227c21c8b7516f22a8c5558c5d190e25c4501883f0ec6182278ac2cd1959234665e8cc305a21a742558cb1095e125c1088ca911a2272466fc27705c52e2e1c784109393006c111880b092e111c66f48d19c7602ec0558cb7012232f41118cbf1016306c55e8bc318322ae46488bd31982087c10884470926006c0b082cd195a06ec5158a2712ba2784736848f139206c446849c9944e28ac4e48439171627d4443887b14e725c44168f2918b9234605d8cc119762344662899f0fe6165c337867501c629cc16448d193e227bc4f6843916ea2de45518aab18ba2f2c4b885eb107e182234ec2d1095632c42578cc11952124c468869d1971234621486971a36256c04e88d911a23874437886b06de) (ReplayFast.packedGroup 6 0xb2c65680fd196603ac65e81671972111c00d8d090a7e140c2348be7196a07f460c8ab9192223847b58cc283fb32ac2238493036a202c403870f0d821eb43718243038e3d640ff81fb03fa2bd43ad87af0f622a8c35c8cbb198a2dd4499843914fe131c5bf844112fe27a2684c44717462ea455c8ac11922307c40588070d821b8c7ac875f144e335a5bfc70f198226cc3948871196e33642e84af9997a042c0b38cb916fe342457c4d8f91b232e269dc2a9055e11b47a24d09995e111c00d80fd03862bd45518b75088e08047cd4b7f99560b2c34e8cac838b021c0cb404b82ce32f40858069038a088c0258705995e1c147344adf96fe23563588ab717e11c16223801b017a050c0038aad155e2dec1008e5c809732f40858167038a12ac6588223092e12bc03484470036235465f870501fa03ac0dd8cb31016306c60e8c1f157a2afc5608bc315de31545d481970a7e04ec2818be7196a105c56f843916ea2dec5518aaf175e2ab4003803d00963f0c65b80a5001e0e3c7c4841095bf105c281880b1982124c0da84c70a1233147748cc315be34242204705997a088c0348cb9088e006c69d8cb311c2330c382810f017a39a269dccbd11aa32fc2578cc1044612ac24b80691972111c00d80ed155639a2667cfa715dd2aae149880b1832307460f8ab9157e2b045b08c9118aa2ea44a4894511de34ec29f8aab0992367c1d68cbb107a333c17f8d8f18492aae42a843916ee2de45bd8aa715562abc5cb8b5718561484478838b105a20f41d64d9f8a0614242668cc5144e1fcc53f8a7d1986267c4588d9e9a770f9429f4d1196f610e2684c9a3065a36046ae841299f7001c0af8aa5190a2b8a15cc55103920ae45d94be7828a141416848d599720dcc34ec0fd1dfd0dce11184971972111c75588d5198507160348cb9088e006c65581c5195e0dcc65f869d1962025405680a1196e003c05d8f9b08d208047ce8b751122379246ec44717ce237234ec069088e095400d84950d3a33ec00280eb017a070c0cb8e5115ea2ba43dc8aa3158e2c045ba8b2b03ee08041544cfb80d232e4223801b17ce32cc7cd8ea919af23846614be7888e006c07e81c315ea2a8c5508b75000e08040a18e7686e732e41b98efe95f33bfc65c48dd8036043c7cf81c28dd331ac57c469d892a111c12a801b0d82071c57a8aa315422c045ba8be7040210e4374800702861a747a046e9800a02f4374869d9e46065a1b9c069088e095400d80fd01da070c57a8aa315422dd400382010286065c5748aef158e2afc5958c1d1f1a0aba15bcf771eb107166558447003607141a080ad196e0b2c65680fd1966236465f88e119863df44488f7908d214fc5d18ba915722b046488c1f144e202c403875f1eb507166558069088e124c00d8cb1095a125466081c519660b2c65680eb11b232fc15b880b1832306c60e8ab9157a2afc6488bc315de0dcc65b875111c23b8c66142b7856e32c21b9c8951ec50ae65578afa856f1b040e38af7154e2ffc4708cc31eca3df440388950dc61cca12fc1470ae2065c2d88f7b15d9071665580fd059632b20b3ccbd0216062c0e284470926095400d81b501d203fc0778101195a32cc0b3869d042212bc24b84ab0446087c6608cb119ae32fc67d8cc309f22b7c14882e711ba0ae415b825d04b6097c6888417196a0dcc4058c1b183a2af455f8bc315de34240a6819686e70404659803d028a003c0cb830515e22b0462c8373091a251447788ff1a5f29fc6624d119a220c14007833306e934461b683d1065a22d41d24cd7884a0dd41bb8303060e335c46e82e699af0cd46c148dd9c2a110412e82908d3b32b42238cab03862bd45518aa116ea001c1658caf0402050c66b82b380821eaa0b3c10b01fe03bc0c581c5197a095400d869d02ce084417380ff195a06d407481011966006c22380ef00d209540b384af092e088c67d8cc309f20a4466088dd092612ac6588adf05660ad415b825d04b6097c220880b183a344455f863915de065c0a68cb5082e0cb47c5840b092235741c8886b126934460348101196603bc07f84930036306c60e8abd157e2f0c57781971a1200f40a2800f196a00b420b832d06dd34262238493000e2a845528aa3154e2bd45dc81c90d561aec36286b91d7226a47578cb699af111c0a1819715de2afc60e8f8e8d3b042c0808cb301fe03bc0c58447092632f412a801b02ce084425784970956088c6608cb105ce235c661842500d2181465e818b1016306455c8c910d3a32d46ee8cd70d4617247714cd7884a24940bf88c711a620d45d8c33106de0efc207469d983a2afc57781971dd20514168cd110871059e0348cad088e32ac0e18af515462a845ba8be7000e059c65880ad196e0b2c657820102863e3c60b8c1b158e2af45958bc3055e0aa43dc87b3009e1ac47ad8f9482cf111c0e18af515462f9c5ba8b01195632b424a82cb195e050c0cb8ae915de2b1c55f8b2b183a3ddc7bf410b9a12059c16884ab1962088c65481c5197a03a47c88cbf021632e434e8caf1f4632ec33f8fb915b7107469d469d997212ac65884af1982087c11184971952111c249801b036a03a47b481bb1016305c60d8c1f158e2af45608bdd17862ea434e8cb30846338465d8cd7196a05b40d98691196e2b6c06180bd15be2ec432787bb198a)) (q (ReplayFast.packedGroup 6 0x20846ee428585b6045c14282d9195602ec006800b15661aec35a8069016202bc1458ceb0d32109409d80df11b232e41678cd505221b7c2ac85bf1232245c4ad88170cd93a5615882af03c639aa733ce67000d26ee6358aa8923313e466184ed1c2a32bc09d8425195232ec0c389191bba330454684af198a14547b1853d1e0e2e845d18ba5174e2b1c55c8abd157e2cac64e8c91161a2bbc15882af0322078c12a80fb000e08bc5568aaf17da1ac44f78f5b1376296a66ac2cf195e1a6435a8ceb0d761b6c2e5856b118e235c4698cc3106a3d844298583152a2a3465d8cc1198a3d8c28a83bb895e14f47838ba117462b1c55c8bdd1922192c6cf839792be28aa145c00d001602c40578ef7072e3a5408b800b001a02c40578ef701ca0e3c65a82850d6a33ac34c828b19522acc03483351efa21b448e886b1236172c65d8d09198a1b6c6608291077633547af4f7d884a32a4034895b077e2a341b78cc5059e205c2498caf0ce62c0465d4ef7884a1a6435a8ceb050a045c0738ef70aa615642df88c70bfe20d448e895b102e332a77bc8d90512172a145c1170d6a385414881d70db6110446c85cb0726039c144c8c711a617fc2c18834850b045c006800b01c2098416d82851c2a110416c80af084a0c0c1e8428581c6236406d82db1952096c657806905120a1434c88c711a620d443889a7135a21ac6608cc50ce232ec16c8cab095e2c02142c11701b60b6c07180e1001a002c55986b5051233ac34c828505b202bc2128eab0dbe172c145858307a20c1c6c14eab8ab216fc48b86708513003400582d901610a160708117001a002c5598eab050a1b7c16d82d9051202c405785590b7e10941e8835f118e252c43b88349d572acc75582850dbd3aae12d800d00161ad43598eab104a0b6c16c87fd016202bc2ac84251a06360a755c00b0d323a36469856497cf2a546b589e295670b645594799955e1e62559cab30dba1b3c36c86b51d562a544bd897712fe2f9c70a84ed1d1a0b6c77b80b90b960f1c7b0c95b118e351277bc42519e6256c7be89e69d1b2a5434c869f0172109467989e7091a3a325f3ccab05220b6c1678be704ea002c00680b10d323bda5f3c2cf195e0b6c6548291048a2a54655806909c213a42728ef70d321a1c05c8cbb084a052c1e8835f129a10345f38cb50a223be4791cf23055d3bde54a88251ef232d47b084ab1dee32c4212895b1efb231c43588349ef3106c6ee4f618f5a0b3c65782db19520a44122851102920abc5958ac717423d3a755ccab19823aac213841b195232d42578f609eef01642e54f6180d23d847b8c51102923b527a7c5410a223d8205cc0b9001202da755cab30dba1ad47a7845d1d553dae0fc8f698d622c0c6428be8985b20b461680069e9f0a447a780e107a211847554f658a7a3dc47a24f638f9a3d861678cae9ebf05342898ed49eb727bc5124f4f85220b3c13a843d1d553ba65468cc5095e144c77f4ee38e5e222c2dc4ab385b200a408b800f00b2048c36786d915663b8a5a5c46106252ace5598029022e003c02b83cf084a0dba559c2d90052045c007805900a6015c09186cf0db201a47748ee295632acc2d88ab10a96001a55bcab716953d2e21c81f916ee32145814f4594ba297c4f689ef1e83262c4c48d3a9e3306445748ac717ba1944327856f1e2b15b46cf4ee9884a3ba40918ca908b203a41678caf1e2a33cc7554f1589263c4c65a85111dfd3c4e1c6840a9dff3b4c0cc4ee988b211f4262897b13aa0b3c463883510ee247c48d85369dc702e434c85ca9d5f14441574eab91ae234c4c14ea9978a31e2753c41b197d3a465d385429bcb00a40074db1812a02840074d9f8bb2176c69dc6b1105a3eac5f64d09952a277a66bc54518573c8436f4c298fca29f25f3c7ad0f9a2dfe53e8cc496033be457ec5151da52be6433885b0b6d25664ac8cbe95ef0c6428e83ee95830dec28c83ec95570df41f64aa795722f4c3074aa38bb217746b9861291c3184c69e8aea91bb367450289ab10691e66615882c8e0b30a4416469d8baa172c4ef805910e216622fac7e319750dce2b6865085670c5c43b4201928a25245158a2710aa228441c8a7283fb1e643c386b883871efc28a82ae8217025c051800e809732f408581c30446087c025870482cf2acc57e404b838612ac658821f0446125c0258167197232f408584470926006c07481fd197e080407e80eb1966202c60e8c1f157e2b045778ba9032e14fc09d8be7196a105c1bb8375060a0c0c1838331065a3ed41978403001e20d422085f504ce039a100c21f044639a405e84af1982088c25584971972111c00d880b040232cc0878f4f19ad080605e8cb9088e006c55541fd82ce32e4085869d0386059c1b98cbc8387059c085818b03fa070c13b82e4838732bc22382550036070c57a8aa316022dd410088e1056600147a58d3a85672384223801b03862bd45518b7504022a8412a88dd0566001a470c0bd031a23720fec10b15f232fc65e8cab0096059c65c844700360b2c65680fd01d632cc5bf88e119863df40fe89c71d4d07f62238aa708d207f47bc8c1d069e3b2a0fec4690a06111c40581fd0d8232d40e385051d212a9e73b853f17522b0460f880b100e1b0437181c715ea2bdc5518aa715422ffc003806f0e652dfe085804b1956) (q (ReplayFast.packedGroup 6 0x53416d4235846a335c65d88d911ad335e3438f7c91af32e466b874319561ad46b58cc1046a01a431c8fcb19521a7c7cf88d711a6330c16a84af1f193f2e35a80b7195a08d47e58cb9196e335c3a18cab1ad6330435d882101fe10940348f9f1efa23bc65d8ddd118e234c65a8835122a05344298cc503223efc5758f1915721f1c5e98d9f0c1d2ace2898a5c8a5304ec0a68cb5066221dc209840f0a523f5c5594cd79f9a1a4c65c80b7195a1a7c65480ff00d2335c7eccab915d606627ebc3bf136212f41b74cd791ae330c5918bd319220a0c30981b519ad3c966608cc5133e21da606cf25198925ee4bd8cc08fa31ac43e88c0d17d13f562b7887f0b6d3f4e2a486129fa312bc77f4fcd816e08d44128d8f1efa32ec7cf8425195a1ad435980691bba234c65a89150ffa0b54654814d1f993f3e00680b09f9b1ad435988d3122a377466287fd196a0b54654851301fe0b6a7e5c42500d233ac34c80ab12b63df46548ddd1976236446388d3196a32e441a814d01fe3ed40c8854511c13f260f3824b048e3f1e3588bed1896078c55680069f8b15bc2b68f151b3e2a9c5ef4fbf8a923b8c3098fa59a7a2f0278ac64f1e2a19427bcca47198524662818540846b02dc6568069123232ec7d28ca905163de434c8693017232e4169823501fe32bc0a5819715d62ae45e98c9111ae330c66b861293cf279c6624fbb80a6060a7bccf791f4a0a2c6548919197632c435a86b300d220947dd80b9047a0b4c65787fd02963efa7e1c4ad0a853efe4ad88c711a6106c41a8cb50a223b5425689e79982267c4f34fbb995202dc65686b50d6601a44ad841b196a3eec66287fd0a260b4c65584ab11b232e47dec0ff1dfd3eee4ad841b196a1eb46548cbb016e1ad403487e5195e052c16f8097014614440cb8187001e2ba45638b2b055e091446c88c707920ee42ff80e69f63234c48a4f799f4a0a2c6548919196202dc65680691f6232bc1698cab017212ac34c88250fca150c5d38abf15de3de42a98cb91f7303fc0cc4f799f6a231c7bc893a9f6b21b42e54fb1995232ec034814b19f239da7d5c0d9001d3e9e2098cb49f4b32c416e8cab09560b540d7869f123201a446c88d711a632e46618f8d12b53e6e55080069f1b32bc65d86bb0d6a1acc4778cf9122a33143fe87cd104a14f46b58ceb174a330465b8abd1eca2f0c76ec5491dc533567a483ec92331a1c48c81af1eed2466343828b104a1f8466287e3195e32a405b8cad00d2236465c80ff0a2a3ddc20d8cb502920b6e29f828d9bf6063a0e7c5831db902ce005800d016502de16d80b7039e0a343438f7d12310a36167828c976332d4559c5231f610a365d88caf051a0b6c6548cbb02963e345d88ab3016e03a435a80690dbe1d0c1458cab19aa06445778abf174e20847cf8cf90a813e360e78bb1025e00a47464285897212fc22041cf816e2ec455986b50d6633ac34c8825059e0a3436f8559039e1ff448a83c912b5073e1e48f76816f0a145d88029001e04bc55980b70e86073c04b8e8d0dbd2f9e5618af2816f2a346628285176200a4007805900ae04bc07480b705b632a435a806919563e3c5f386991f1a32ec7bf87e3195e14542a08ba7157e2bbc0c78149196a106c4928391881e19c41c886009f1b0b6c6548f8f151a3e325f3c0b705b632ac1428bb10052003c02b806901720b6c65480e9152a33047748cb5078610944a5840e97632f9c4aa8bb09c2b14a465a4bb197ce1a4c34c8ab3176232ac3a181cf0dbe00bc7464bb18d6a2acc05b82db17ce1a6410880b919aa109435986870b260a140348bb106ca0da47cd8e1507a2231c469894d071a20d47d2841319e621dc22089b103ae14bc13a82909c2b01a405b8be70d32084416d80b91f363854279847d129a3e2a7cdc68719760b6c6548f5f19693e361678cc5160232ba7afc14d1cc12ec65f386990d6a2acc05b82db042202e46548cd50d0e32ec03482cf195e253421288c711a620d47a78bb119693d3e2888ed31df133567c884af1ad633025f3c2db19520a1455986b500d233547cd8db119563d7c7cf8f4f118e234c249883510d62f9c7c64f4f997610946ee8cb5029a065c6fd8f4e9f3f10944ad4f5f850a33546d88cab1f3a32dc7c78f5e9f3b029404c800e9ebf02dc16d8ca912962a346628a951f3632ec66a828515661acc2cd8f9d1ebe164c7d38057001e00bc0158f9e9f4f10941b788c711a63e9441a89b110ed164e02c85929f4b10ec21f847d1f160e927afc42500d2231c469883507a238547af83351f47103c65a4f9d99aa252c46c8cb9084a02dc5598069005a0d7c54a8cc10e5e166c5468cc50c0a3a347cf81b51f3a08bc65a8b0d08262af42818ba50a793e7e41186de9f3b144c7ad4f9b99aa02dc14286b51efa205c7cac94b1def19cc46c8ef69f23124c2578e3e9f1f2a547c6c4af19813dfe3378675117218027bec4251eef256c46989169eb71cbc1178eab9bee150266ac2db050a0a2c66a81cf03aa1b6c05c8f77001d335616d828b196232a41428ab300d21b7c017800f19aa025c6558eab19760b3c65784ab1cbe3be220ac41519693aae2a98285016e1ad47558ef7918e180266ac2db12330b6405c428b8d6a33ac3a180b8816f0b3c559828500a6003c017802b0dbe1d0c35a8ceb05b6208c05b8181084a) (ReplayFast.packedGroup 6 0xa2c1dd8411013e1b2c36a8cc51c7e0b56359809f1b3a330c658840f195612ac16f8ca9014e32dc35d8069112e1cbc29482d5195d14a628a853d17462e9455c8abd19222c3463a83970722273c4c4828888372fb43584411903e027a207c2df05bb0b7465443bb91a624544ad42df813e1e3465c80a70f2232b407f818b0d961b54034819915de2afc5d383bb151a0b7c16980b907a33ec47cf42df951a32bc16f823d07a232c47e18e3e87a33e7c67c853e877701a404f878d19721e4465680ff03322bbc55f8ba70d961b5466283bb1dd632ba1ddc06903322bbc55f8ba70a86207c1698f9119550a2e03484271952106c65a80a7084a02e41698caf039f14440a48e76814f027c36586d3014e32ec0e785ca816f2ae41228b230501029e04f878d19721e4465680a7195203fc35986d30d961b5431c80b70d3a3304034819915de2afc5d38543095a12bc11a40b7814e32a404f878d19721e4465680b7152a33047c784ad046b38b465540b780d202ca053c09f0156024c0548cb1195602dc65d82351f1e029a11ac0b70d661b2c3698cbb0daa1a7466084b1014d02de213881f1eed029e3598d9d1986109c36986cb0daa1aec31c80b7198a029c6608a950d3902de546895b1f6a16642e540a785aa32bc05387cd0a2a3d944138528814f109c477881f12b5027e35d8069046a2a545498a8d1982330c66280a7196212b404f8cbb016e0b5416e8caf19561f3428a853d17462e9455c8abd19222c341c88397196212b4145439183ce1c6c116428b8a7a2e8c55c8c911eca2424144cf8d144d02de11a8a951982029c65884ad016e32b40348ca90166363a05ac0df001d02ce07f80ad9cbe066204fc235152a33040538cb1095a02dc6568a9319862a346628069015a027c09d8053001e00bc01680290056236465c80b311a6231c41a885305121b7c4c1845d016a0f42144c13b196212b435d80690e860a2c655817102de32d465785131e0e150c5d18ab9192228ac513895f1f1902d666084ad198a10f41d2817f02e232bc65485151f7902ce213841b195232d407f818f0a263b4a04fc8d9016a32d449280b3015a1a1c11a8a951982029c65884ad1526330c35a8391001e00ac04f828b0a862e8c55c8c9105110e4602b805907210a260178c2a816b02b411a8a951982029c65884ad016e32b45468cc50d6a144c29d8ba7157e2bbc46c8cb9013e32a407f868700d2063c0a48caf0fc63e5204fc6870d6a1acc40b8f7f00b2003c04f8597123a3bda059c957046902b611a8a951982029c65884ad016e32b45468cc50d6a01a446c8cb9015a32d4289853b174e2afc57780b3027605941448ca8816708d4053800d00160eec469840f01660b7405a440f8b06360a1ddc6871296205c33a428981fe063a056c00d00161a1c20d892502ee0e3c208840f090a0cf4417883310ea332c33887e301b214cc21e84d706260f42053c0b7195a08d45468cc500d210940568cbb014e32a41448cab1b6223641dd8cb91fb703fc7ebce8703313f3e5f3819885130a246c7433184960a02144c2351f1e02dc65680ad1976029c6548425151a331403480ff066232dc7ce83bb0a7a2e9c55f8aef05123ba609d818e85131814108828917170a4c16f42898d0e1ad465787e312960a22557ce6704b10a2633a82890ce50eee28185150a2632bc65a8175124a2e2a198c0b7195a08d40568cbb014e32a407f8f8f04221a1c5468cc5152a330435a80690b361a647748cb5124a0eec29e8515195e05fc19843bb816e32b411a80ad197601a40538ca901fe2a546608ee9196a2494108859b0d321cbc7c786870d6a2e8c5d28ba715722af455f8b23161a2bbc140822d032204ec14a8caf06631f8c77b40a79526330c5468cc5152a330403480a71c7602ac65580bb196e3e3c39782d5195e145429e8ba3174a2ae455e8c91161a08bc11681b9036e07940f18007155a2abc5bd8d2d087102b611a80ad19563e3c5498cc3151a331454a8cc10d7601a41dd8cb70e5e34a465a88d3066134a648785130a7a2e9455e8bc31faa14a629e8ba3157232445138a2b12be3d943e38f8c866310947458331195238ec0b1838f1a52103a198ce8b046a2a5466080ad19560eec65b872f0d6618e42c98f8f016e32b446c8cb9084a2a34034818b01fe0cc4058805700a614a4209433187763a2c11a8a950d6618e42c98425151a00b44638835066221dc1b78483136114a674585030a7a2e8c5d28ba715722af455f8b23161a2bbc140822d03220a546578425118e14a441a469980163f3a1ddcfd7046a02b46558f8f11b232e431c84251526330c5468cc5152a330435d86b50d6601a46758699015602647ce8ca90b963d7c2b5859910ea32d4429886d071e103c206813b02e6140c65787cd07753f5e11a80ad19563e3c46c84251526330c5468cc5152a330435d86b300d200bc7eb80ab1f3a15642df8ca91ebe32d41c78e8b118e20d41988877081a12244d84fd78a8a32e465b8565106e3f5c5e18abd174a150a7ebc72f1faa16c42b68d9f1f1a18247e6ca271f972f5c62b8c969f1b27b44f78d3a9d1b270c4e285b89c2310e47088258815b01a411a80b7195a2a4c66180a71952236465c80ad01fe02843a18e8d1f1a06445758ab91646324414181b518553e360538ca902960b4c65748d78a26))))) (q (q (q (ReplayFast.packedGroup 6 0x365e6608cb71952365c65e45cb8b9632da6bcccc11962330c6bc8cc492b7256c65f4da59982331465a8cc31b4a32f26c8cd9119851a9631c893d0b3618140c586a48d431ffc31c8605127a166c35046a38ffe062c302859b0c721a8a354c7ff127a166c302818b0d5116fe2df8cb6813332dc04c8cb0815732dc65480ab196106860d08ca886d30da465840a3996e028c655423f847e32aa054ccb7195202a46554ddb9bb632a204dcca9013632aa052ccb7014a32c2050ccb1014232aa0d4c1a9195106760ce8ca8846b08d465b409d9962027465440919952024465841af835e32a2057c3410422062c05740b9868208440c5859b017102c60c582110b3602c2216c34107a60e9c49e842c86270d04189431186820e9c18846198c3232e230ec61d1971185e30b8cb88bf717ec65d46558caa32ea300c6050c0135b665e8cc1197232ec6b68cc29b4318e46d08cb48c0718e430145f38be632e230dc61b197117e62fc8cba8c47188c65c45ff8c7218142ff45f1997217c465d46158c2a32e2104c2110526082209bc3a704ee181409b413184ee0e9c0c58130830718e40c58293030506061e98293031606020c2c3d30526062c31c818485930b2465746738ce632ea2b4c6050ad1077e13b81de83bb08440ee45678b36159a39cccb70e72330239bccbd0e6e3302102c205195d07fe65781ff19553dce65c8f7319850f061e08cb289e732b42798cb289f332b465984f919850ede1db8cb2825332cc0948cac8247048c6564127997232a40938cb2884732cc65884231951105e65a8cb3082e32c2096ccb3025a32e208fcca9023e32ca20cccb31952106465a47fd8c72292414987fc83130f4c31c82930311061e1e982930c72062c0c3442f87a624f40c583a7085d10ae1e9834103160e9c21541b3836632a2314c629197104ae65c812b195919fe65c8ca90cfe32ea33dccb9197a19ec65d46258c4a32e2316c62d1971046e65c811b1965045665c81151951048665c81211951339e6738cbe8d2332dc654869119711a5665c8cbd0d2a32a2695cd2b197d1a3e65f8cb70d1e32e2349ccb9197e1a4c65e4697997e32a434b8cb89ad733046b58cbc8c6b18d465c479f8f3e32b230fc61f197118863108cb88c6318c465c462f8c5e32e23c7ccbd0f1e330a3ceccc30f3a32b23cbccad19861e5c65e4d9d9986367465e478799721e1c661478199721e0465e479b99721e6c656478d99721e3465e480d901a32f2315c62b19711e4e65c8cbd0f26330a3d1c2770c0a1ffc3d147a58ffe287c13b87a48f17330c3c58cac8f1332e43c48cac8f2b32e4656879519791e9e50f82770ffe18143d3481f903e32f23f6ccc50fda32ea3edccbb0fb632f23eeccc50fba32f23f8ccc50fe232ba3ebccc50fae32f240ac8151979203e4078cbc9027204c65e47f58ffe0a4c31c87f48ff318e43ff8a4905261fe23fbc7ff14920a4c3fb47e9995e1fa465d47ef995e1fbc65d47f3997633143f98cae8fd733143f58cae94d329a466242c3858632ba160c2c1195d205e40b8cbc8fcb32f466287e5195d17d665e85f5195d1f7e65787df19791f6665787d9197920964128cbc8f53287c13b86050f512a6e50f87ff127a292454d4a97943e26dc524893d152d2a6650f8a490ffe26dc54c4ff18ce2205433b492b925624c441a4fef915e252c473456590921592091cca9024632ca4f4ca8312f227a27f6c9f1087129f639684af1016273c60d8a7798ee31d2244ca7d091229da3cfccc30f3e32e253dc7bf1011291e53d8a7d148e267c4ba8feb915e20d2468ca05140e23444ba8977106a1ae439c8cf491a339b44688d789fd3021c0418cb70e9b1d346554fe794fa36245048cf31b4e27a27f2c08503313f8e502892714f929fe53f87e70fda1ae253fc6750ce629fc38385ed0d713f8622581c69fbf1d2c3a78cb7010a32aa7eec14b03293ec60a68ac09f2b1dd450e4f7f92c2257c7a04c7b92c206ec393822f18f627425f6c6b11f1a2fb418f8e9c96e70c7418d8c2c8cdf17c43374ac395862dca789c6310242045400780930b121732466c8cd19653bde28a814b0f9a0ac2760c5ef0cdd38b62c0866e9bcb251c6eec1951b1f3164578cc2115e1360e140827f01ee03ac0dc82d09a53289c51589f113de34764b0896315bd30ae0698de496271e3468e4adf95be10e2563c72d10112af63df8e5084a7305c60d8ac7157a2cac58682ab04a608a2196c32d08763e2c2068abf80a603740074ab980d20dd2016c37506de00b418a47fb81061cb472847f98ff21adc3fd441390660ce4206841301ba0e8a4efc3b1076a0dec1bf82ed05e23eb246cc4ad0a811d0e03480a79eda066204fc09f103a029a208c0290265103e7608cc087a3140c7eb42df86061192145cf131969029e14584110776029a16acac31625029e208828b12b6331405384110516027c36586d51eee3774463893b10d6277c16a8cc0814f0b7c2078cab0516029c65b809f0d66367466186cb0daa1aec1e88cc50e86330454a84b71a123e7c43589b485bf0b7c46c83d1951a0f4246cc09f0daa1b2c16f87e319820a2c2078cab014e32dc3598d9d19861aec3a18cc48fc72a544f447438e8632ec3f1881f1f3d1f8e39780691296377465a8f911a511d0e40f8f7c8d3b092412382d08a53079c7e342df8822) (ReplayFast.packedGroup 6 0x172465b45c78b8e32da2e1c5c3196d1d3e6608cbd0e9e32aa3a2ccc10e8a32da3a0ccbd0e8233022dec5bd196d1cfe65e873f196d1d2e65b8cbd0e9633023a9c7ff0422166c3a947598ffe166c4db82110eb11d5610887ff136e1d524eec9dd1981236e65c88db1985237e65988df197123364668cb89a8f351c65b43c7878e32ca521ca43198528de51b8cc2948b29146614a399472330a518ca311985232e65988cb1985342e6858cb0877f0efc65943cd879a32ca1e2c3c51965231665f88c51971230e65f88c31985233e65f88cf1985253e4a78cbe929b253465f48d3997e234c65948c7997e231c659412f995a32e40978cb2824b32b465c812519510f0e1e18cb2877b0ef465943cb879632ca1e7c3cf19650f261e48cb2822f32cc08b8cac822732cc0898ca8823b32b408e8ca8835706ac6544111995a0444654411999720464656478399861e0c65e4eb1997e3ac466146598cb232ea342ccb719521a1465d4681997a32ec3408cb68b83170465b465b8cb632ea33cccb9196e19e465d4d31997e34c4654468d997232f43468cb68d3732f465b869b19513ace65e8ef3197d1a0e65f8cb70d0632ea33eccbf0cfa32e2343ccbf197a1a1c65d469f997e32f434f8ca88d1332f465d8689195124f665f8eb319511a2e65f8ca90d1632ea353c7ff0316181431c893d0d4d0b4e6578cab05a632f2776cf3b195d0b3e6578cad059e32f2165ccad195e0b2c655481b903632f2674ccbd19d232ba410c821197908de11b8caa834f069c654419b833632a2143c287195908f611e8caa85b332b465582d9197935a67768cbc834b069465441ad835a32a240ec81d197906c60d88ca894cb29946624a6394c63312408c811197928be5178cc29297252c65f4a3f947e330a4aac955197d25464a88cbe9033206465e4a6194c23312544ccbf15123312545ccc1197a2a2c6624a919982330c5488cbc947b28f46614a87998a32f45438cc2952b32fc6608a9519792a3e65f8cc1151e330a541ccc519822a0c6614a85997e33145428cc293af275c6604a8d997e33145468cbc952732fc65e8a931985208e4118cbc92af255c65f4983943e26dc4c14757936e166c1088756953f26dc50f893d0ffe2a7a18ac3a7062904e61d382770316181409c413384ee18140c58132936b32d46b48ca888630e9c1a0818b127a10c209ac277074e18140c5813485cb09dc3ff829303160b92173c2110ffe062c14982e685c309dc3ff82110526062c17042e984ee1ffc0c5821105d124d631c893d149224d249cca491369165e2cd85968b3318e42cc45958c72166c2ca43d387a624f431c8938926f0f4c49e8a49126d358665f8d61198535766628d5d196923b61d38a1f127a181447648e3943e24f430288e291d7287c1d3860511d5239650f83a7127a23924c2ca1f13090c3e1a083a7061d19c63388cba9b13330c6628d89197910362068cb49aa332dc6a88cb8999718146658cba91cf0e9c302893d11cd286e50f8a1a942f287c5248a16999b18e4666493b87a618e4524893a9433287c5248a18943b292450e48e9943e18141d3893d11d12a065408cc49b3733046628d9b197936566628cb51976365465e427384ee09ca27eca1f04ee13f2138c277052609c2137c29304ee09ba0ecc27704220762171c7ff04ee084414982e29afb330c6628d7d196935fe65a8cc31afe3312148c29119590e6e1cd8cb487470e9c1d1439f87a60e9c1cf4395872a32ca798cf3119650fd61fa8cb487730ee4659438f99660e3c65a4399873232d21cec39d19690e4e1c98cb287430f4c1d383a0874b0f4c1d248c99972330466288c9198510262048cb4880f101c65a4401880232d2201c40319690ffe1ff8cb486bb0d74658435f86be32c21b2c36519610fce1f98cb4865f32d41978cb0867b0d0419e435b86b632c21fcc3f919690cee19d8cb499bb32c466e8cb2866f0cdc65843f787ee32d219fc3d3067d0ce619c8cb4866b0cd46584333866632c21b1c36319610d861b08cb0936726dc4d9420f8526083a105c2110526082a106c2110419081e1088293040d076e108827703b535ee6628d7b196913fe50f8277074e13fa261c2110682130a262c9b704221312277ccc309de32ca1c6ccb5071a32ca6c6ccc51986363465a4a15942a3312507ca0f198509961328cac84d709ac65742c7858e32ba292ccc50a4a32d2299ca49052614ca202c40519690fee1fd8cb48a6b0f4c1498a490a690afe15f8cae94cf299c66242c5858a32ba29bc3d30526292429b453187a60a4c298452f998a32bc2978cb49c2b38546574527998a149c6574523995e148c65a4b8b84ee08440c58b8a9b4733046628da3197919b63368cba9acb32dc3028d648ceb19d465d46778cee32ea6d7ccbd198a32a465a8daf1975158e2b18cb88aab32e42aa8cb68c6718cc65c4cd9997232ec66c8cb68abf157c65c45bb8b7632da2a9ccb90aa632da2b0c5611971189e3138cb88ab7156c65b45579972155c65b45598ab232da2aec55d196d17162e28cb6953b26dc49e87ff14922a726b3cca91ace32d26b7cca91ade32d21bbc3771961278e4f18cc08487090c65542dd99560b7465e4d1b9962346c65f49e593ca33024f0c9e1198117462e88cb699eb330467a8cc28b9f173c65b45d58baa32da2e9c5d3196d)) (q (ReplayFast.packedGroup 6 0x3fa465e4cad998a32d46588cc3197a3f9c6604ca99976330c7f18cc494ff32e46628a7f19752d2e6608fdf197929265248f948cdf32e43378cba8fff32a465c8f13196d0d061a08b4a813f32fc659809f1979094e3ff8252995732fc7c78cbc922f32fc7458cb4850b32ac1428cc08fc732fc66087e319791a6665b8f9d196118e66568f631979104665d8e2d196d09de65d8917197d062e13b818b0c0a10422c9c6390b36164a108c2110316166c34c4915998a245465f4caf997a32fc6848cc097632ec465742df99620b7c659428b851632ca196ccb1196a0cb46594f61997e3d846594ab9957232c27beccbf196232cc7be8cba9eef32fc6598f771975335e65f8cb3196232ec66b8cbc8777331465f83bb196530a66578cbd18523312209ccb5074e104a7c5ccbf19663e7c658410b996e042c655402d874e00b46584db1995636c46584ec199723b0465d4f759f6a32da589ccb9162632f246eccc3197a2374662429383160a4c31c8fba9e5f33046598f2f19613d766598cb51f1632c267cccf9197d38ee6548e3b1961023e654808f19553cf67ba8cbe80971ffc0254d999b323302670ccbb195e32e46708ca89dfb32a46578efd19753cee6608cc31e7a32aa671ccbb197232a46718cb69393330465c8cb7139232ea247c211091d2b6e65d8cb119522b6c65a41fd997207f46614f0b997e33046618fa119613b266548f0b195d39be6608cc5197239bc65f4e9b997e331474d8cba9c3b32fc70e8cb89d6f32fc6548cc31d6e32da763ccb31d8e32c26dcccb91b7232da762ccad1986331465a8ec51981349e6628d27196937c665f8df119653b0e65f8cb119863b0c6544921997e33144908cba9d473a8c6564e6d9cda33026dacdb5198936ce1a082111b65287e65f8cb51d9233123d0c7ff0c0a287c3d04d63997e358c659492d925a32ea498ccbb126232d2497ccc5125e32d248dccbf1236331248fccbf123e32d2779cfb71975249e65d8927198924a665a8929198934066808cbe9427284c6624a1194223312505ca0b198528365068cc294e329c46624a059986281466241d383a632b20ebc1d7195907560ea8cac94d729ac66249a5934a33024d5c9ab198929b65368cc494df29bc66249ad935a33124d3c9a71981267e662899f19810976656825d195d274e4e98cc09abf33046af8cb093ab2754660497d92fa33024baccc112ea330a51aca35198528ce5198cc2945b28b4661440b881632d24d4c9a91981268e66089a31989080e1018cae89ef32b427b8cc292f333044bc8cc293032604661497f92fe3302136c277052609b213ac29304e9072e65581cb1959073665681cd195507460e88caa846708cc6554231846232aa0fdccab03f632ba25accb1096a32aa335c66b1975199e3338cba8caf195c65d45878b0e32da2c1ccb70b0632ea2c6c58d1975370e7ae8cc09b1733146618cc1197a362c65a4a07998a281c6614933997632d44998cc49b4f33046628cb5197a369c6614a7594ea3312504ccc51412330a296ccc50a5a32ba295ccc50a5632d24edc9db198127664ec8cc0896f330425b8cb08973330425c8caa897b330425e8cb0897732ac25d8cb0897f330425f8caa8983330465884c1195513d666184f5196536166568d85198513b665684ed196513c666184f1195933b665b8ced19711d4665b8cc10ea232aa183ccb3060e32c2186c30d19610c2e1858cb086cf0d9c65845cd8b9a32da6c0ccc31b0233021b7c36f19610dc61b88cb086db0db4658430399620c0c659430599660c14658437586ea32c2184c309196133ce6608cf3196134166558dc31951340e65f8d03198926de65f8cc5195232c46828cc28b13162465b458b8b1632da2c8c5911975024e65b80931951025e65b8097195502566558095196109861308cac84cf099c657426984d232ba12dccad04b632ba330c661197519a63348cba82c732d40b18ca882d332d40b48ca882d732ec0b58ca882cb32ec0b28ca882fb32ec0be8cb482ef32d40bb8cba82c332a40b08cae82e732d40b98cae82f332d40bc8cae82f732ec0bd8cae856b0ad46574175995e05d465d42bb857632ba0b6ccaf196a05b465442bd857a32ba3c8ccbd0f2232b24bbccc112ee330a3a3ccb70e8e32aa3a4ccc10e9232aa4d8c9b7149226c227dc277074e13ea3f0ccbd198a1f8465d45819976160465b45f78bee32ea2f7ccbb0bde32e232fc65f1975197632e8cba8cc7198c65d46658cca32ea668ccbb19a232da2c2ccb70b0a32ea2c7c58f197505c665d8cb502e232a248eccbb123a32fa70fce1f1989249665d8cbf124a32d20bfccbb196a05fc657416f997632a40b78cae9247331465a8923197d0ff61fe8cb486d70dac65841a3834632a20cfc19f1951107665a8cb1083a32a2213ccb31952109c65f4ea799663a9c65a441f996a32fc20f8cb0885332fc65884291951254e4a98cbe884332d465f8421195110966598cbf084a32c23c2ccbd0f0a32b22f6ccb90bda32ea6a5ccbd1a96330a3f3ccc50fce32ea3eaccbb0faa32f2131c263195918de31b8cb89a9f32e465e8d4f196d361e65e8cc51952361c65d4d71998235c4662423b847632aa3a6ccb70e9a32f211cc239195509061208caa8e7732ac39d8cb68e7b32ac39e8cc08e6b32f439a8cb699d732dc6758cbc8b93) (ReplayFast.packedGroup 6 0x53473a88d8947309dc7fa891683a307444a58a391ac128f6095800e947334ac51c8cdb1fc601a451e81d115262a3c758902302022bce11a8a4983321cb46674a39947a07445498d2b150a2a3c2898a391d62408c0808a49157b01a47e88234949304047f188751ffa173c7c9854518ae2bbc5eb81950c1a04ec0a685d70ce128e64aa81d08e872eb457981948b8b164c43b423f9586329a0e8ca3d087610f40e8897919e638fc7f88e6d13c208fc49c883310d621cc438895b203a34ac75881010b8a3de45248a1d0ef21ad441085c900d21c3c35187530cee36c409d8abd02e917162e4840f1b3a1ae43a986a30ed61db46d887430cee1efc0ba423f92f210f46798fef13c107467858fd91ac225340e8901d147240ac439850314f1074651e8eb11a5604047858fd9129a35840e8823f0b8a3f8c034819915de315c60e880b0eb31ca439682348b8b040421d843d19b621cc6878a790a622dd43f9423f947a3ac469581011e163f644a68d6103a228c451b8a070b8a1a8c3ac823f08ae117c7ef837719b601a476e8fd6847f04043ac86a3047e336c5e18edd1fae021425d837720670bac818c53f20432e8c7dfcc9316c20ed276ec5030a221fcc6974bc386be0d94232423f8eb21a8c7f188771786163411f86b88eb326ac43986b91fbe3f8c5e1823f8dbe1d6411f4bc3805e15922e2c683178626ac43986b91fbe3f8c2e485c50dbd2f0e5e18cdb029a06545758aef1926315c5b08ba7161e307476e9021095e2b1c2a087ad1e57140c6974edd80d208d41af8365095e1cb423281b5045d2f0e7f185c110ed2dd6281814d13033a1c0ca41d19e1607447ec843b087a358451c894d204e40744398d0f14f214c43f241d19e163f6434386931d6628f4221898103a235847588085095e1cbc080819915d62bbc5768c9318ae31dc5b08ba7161e2f0c116822f1e5606dc29c83b5076211cc264843916ea320459b8edd05fd3cae04284af0e5e04040cc8aef18ae2c3c1178aeb19262f4c429844319723efc30786130d56176c2a58f2a93033c2c4c08fd99a0635824c0cd9d0fba358451b894d1356343a0e8c4bb147a10ec21e82d905a634ac6b08eb101fe246c6818eb30d0e20547ee8aeb19262d844c083b505d60dbc66d882103a21ae42988d88930310ec21e8d611d6225344d58d2f076a14c41758cb483a312ec4c081d108ca1b7c18485649e1728f47858fd90a263ac4819853f1bf640c2819c1011a5540c60cc8195029a0524807902f810a0b4a816c14d032940ae27a8a3d0876361407e845b08a60ddc814c0691fad409e66d901c9fb33ac47858a3d087a230c6b0891f19b6256c7f18d2b1d6601a4080902709760dbc17583b51fb22d82813c069042212bc1d18eff0a061032785cf0b2046403a812c057067d408e3948a3d1a563ac40808f9318ae2d94577819900d20214810c4bb203f0ddc80ac2eb0769404e3ce878b0d71403e341900d92b63fce48e8d609e171eec7b68a3d1a5635847588101032a06640a6806919b63f8a761c13b1e9928f680680ab1a0a10f47f9809d201e3c2c80a8a3d202626dc6958d611d62214c4ad88ef123a3b0c80d901d0a822e8c5d08c93193e2f4c64e9019202d4076229845b06dd406e22c846106dd40663e68ce8a02f297c52e898b13d63de43cb810919713c2e6798f0a9d8740346b0900f1fe6256c48e891f013a341480a89b7087a3b0c7fa5015892612bc7855013936e144c8059011919e245a807c94b201a341454980ab151e1cbc2578a85147a402c706500d947a3f8a805c5030a2614540b68fa6a00b1eb43dd87bf02de19ca51ecff3147a256c4378d60947b401403480ab1a0a0d7c1b28a3ca01306d42324a3d951e12bc5428d61147a290466d84650a2606d47ad5005950a2a4c5478ff31a56358475888cf074e21d466d8513200e383c80250078f761efc0b7811ca00b3ff440450018d6e1be46654ffd8e1e1ca42e9411d8f5a1eec33a4111822204740074ff78bde19ca7f9c1b11fe63f8a559c90f15653fce7fb81b11fe23ff424c869f1fe624f439486971016308c5d68bab1832324c5e98b230d16110c21d9001001e02ec75881090a7e0a042659003067e14444298e110d5e32e2801ccdb1ac140060d88ffd09260c241bb4fff8a2214fa7fec69f127a06c47f88ffb8e5239f27fccbad1756150a7fbc3371ac13fd63dd85131c0d3fce0d88fe3127a1a7c7f887290d16358466d8f0f0f7a14444048c23175a2eac2a084af1e213fc621e8979151e33cc4f08fe310e635827f7c99f1ac13fa62578e0c9fcf2a3c54984af0e5238327f1c37108aa0dd27efc45708be0dba7ddc7ed0d713ede31e86089f6b1eb46974fa1871e044c6d64f9f871e3e8a7cec69906ed3e562c286749f1f262452f4f5392e6001c7a98c5c9973184c2a38cb89ec715ac2db4f4b8b1e36ba789cb251d17315c5eb4e2d9cca0642684c11f1c763316007832f06e1330e0848f0e9983142428785151e952dde6428b77087132fe7008808997b202c67f828299770c2c1bb4cb98c26183c2a48d9e996f0c0c65accdb06dd32c639c87450d7124ae66781988c0b32f47f88cba8b3732ec4958cb4874f0e9c3028fee8acb18142cd856493d3330466189e9198912262448cc4948f33046628a47198523466608cb71962330c4688cc49967))) (q (q (ReplayFast.packedGroup 6 0x2baa859cc7f15e942c67e78c22a15f05240ca4a3987de0dfc51c50ad8ea242544388e4ca15705d433950a98faa1ae2853c7c903ce0ac2852c7ad0f7e267c68750a38c1e200c2eb87ad0cd942864f08e4d12ee1d4a84ac5cb212a174a84fc915133e282453c509d90760d6284dc7bb21331c3c401509783ce08b284ac02f0ad1424e2c687ef0cd942462c385caa11f1efc28f8149055d423617683b4a117020c0c85089917e139c1cf508789260dd2842cba5169f31dc5a74c1f8ba61754436885110692f760428f5e96df2a244f04aef98ae2dba2d1c14d0a26243c3dd853f17422e9c5d48c9f18ae30845ee8aef183e19440cb85a31011420e09d83e30ce61eb452e508186ea122c121507f80d2021425a8374937f144c4778277029a1eec0ca8aef18ae328c5d38c1d14be15044df8808a0fb2bbc62b8ca2a0f71dcc338507988c2213c18a50778cea19c43b98600a0eb1a641b850739f463e9c26f83a2874b22fc27383a4a0e31df413a506f822e04a40074311983e0c4449f4c2b80a630aa836c02d109e0dba1a0c84f06813da67b481f6957f103455f8fa6a0d7014c007506990d60dd402a8490a0cf052c327506580d2021c041868320c71d442e9505d8a5e105273ec3030976334a5e9c0150d823a7a5e1c08311262aa60cc8d8f128d0c466108c58817303a40d681a719d23bb418884ab01722aa482688950a8639f45d1870f192617545e98bc2a09b12ac7424aa999d23bb41888127022a2aa40074d6f91fe35ba591c5851392174c78b87e919612aa625585431752308460f8ba319262d8459180e905060a040db803d01d20ec426780cb000e2aa46358b1904b21d844034bed8b0a174a05cceed062206ac67481a7035a110c05c904d20ba2fb48304b15962a3172830c4ab1cf9417e41f8a2a97db12ac38787150e561c842ea85d30a8a2fb4089800f0b0a1eec648ce7b100d2fb625580e9026e150c05d8ba317422e946498c9f18ee2c8c5b08bd319222e1c5a7828305020ed41d88611144e06dc10b822105e2133c3b28bed06ae3e3470888570a1e11ea82ec4ab20b22a2473e870f0e56416e6a3895aa0b31cb482bc80b20ab308c5d5cbad17563f0a826c1152099414e544905199ce24544ad504d8956150c5d48c21183e202c387872b118a354205cc0b91a5532fe3d88804817333a4776904d151e1cb418881ad0356412c25580b9197e3ac2827c5850ce132fe09b854301b22ea48028cbea09b06b40d58d2b12b606ac05c504b950a3f625b2c8cf12290c461888c23175a2eac5b2504989260dda820c5cf0ba61b342b44311834e33a477681ab06224102823c72d2085411670f8674a08310f4820904399e60dda820c72d101540fe30e85ce96cb0c440d581a716c940f64f78a26a077387c62ac7f30ce92d961bb84798926150a188ceed19d2069c0d680e908860bac23c8311060631541da8b6116ca324c62b8ba318a22c9464b8543050612bc0dd820098ab06b40d38ce91dda06ac23c83110606118422a80e918aa202c60c901599262d8480a5039895e150a80bc7f30ce53fc6289853e98ab10ec387872d0e56346c7f189e50ba62a2443a8ff0961b0364339431188c21154221843b09562c3473e870f0e5a1cac71f89e506222a24383887112712c3625580e90a862e8c5d38ba91926315c6108b231922315460f8283101606ec396820088f33bb423c8b0d202e40de25588ef206b40744a2502b8e1e202a811c947203b3fe462d43118ba6173c42886cd062215a40935017961a11540d581a71a153fc638389389fa317bc71ac591106931d660c8b6b99262d82586c1a71dda3b240d58b0d08c2115421d8b6b0a8614fc25785031fc631d400680d71e9a0cfc289899f1acb2a0c4f04c759fc60c2c181800f026e0cdc5bacd0d10692dae1818b2b85d603a48104b0d90960c441e74a3986fa2dca23cc1ab03a23ac44678310874f2a3c4ad41898e1e1ca42ea40b9817207446b088cf129a246c4368479095a06247fe8a388313358448d81d108f2247c48e8853129a3ac405c88ef03121c3c6a3872f05b20b740438b6a8313358448d81d108f2247c28988d9123a21b4429894d119e3ac41d380b9161a2cac3a68d650b9e0024005803316ea06cc0c48ce896eb020c5ba4b2b974a31dc63a8ba319262d846b0891b095a247c4298eb1112e273c4c68fd11fe2022416c4b0d974a31dc63a8ba1193e32745d18c9317a62d84256851311de10ec6a3889713a2273c4ae898d1fa2361431c901688f3358448d891f123a21ac42988cf1d620e9c477897913c239042498453097e1c3c51c87370e9636740448f7913d6144c2a08ba317422e946498c9f18ee2d8464e8b0d14b22acc11684790f9a3f4416740b983a2358475888cf074e246c43580b9165625e44f08e4109261c3c51c4b2b895a01a451c8b750e521cb405440b99ac2246c48f8513123a21ac42988cf1d620e9c0348ff112f227847208493097e1c3c3a580b91ad233a43e6815b0a722e8c5d08ba51926327c63b8b6116562c3471a8fd096d712b428980b30a762e8c5d08c93193e2d845b58fd115ee056c6744ff19ac2246c48f8513123a214c4678eb111de14fc5d18ba11926327c5b08b6b16ea33a46b4815b15ee3f4608489de9e171cbc16e4bd78e9e38fa5e1c5450c252dd613b89170a26) (ReplayFast.packedGroup 6 0x2fca5f8cc5717e12b2662b8ac8954b315c5524b8598ee2e1223dcc7708f52b2e63b8aca804f31dc01348ad992622b2422cc9310892e4e6498b928d93324c36444d599261352566cc9315992b166498ac49713327c5c44b83993e2e0a56bcc9f15ad2b5664f8ad4830f327c0c348ad988622b25f9cc45115921a661c8868908b30c44224bf1986a21125f5cc37108920b6617882c97d3309c4164b95984a20b23b4cc0b0ed12e4e60487689713301c3b446f797f61bda5c3cbfd0ded2e165fc86f697072fdc37b46c997e61b225c0cbf50d911ac65f886b096f32fac3584ad997d21ac226acb9509a92b5e5c984d488f72e2423d4ad5970e11ea228cb8508a12b365c0845095972e0c228443996f210e2068cad901a12b2656b80d0958b2b540684051959a014255dcacb00a12a965648050830f2b1402840279576009a003caa5000d06160c3800d03093ca64868f2887bf0f7c84150ad905e42b2468ccf311a132b65418cac9eb712bc7ad5155905e45528a8d1510b0535e65418d7891932a0c4644b2382f62c8a671c1a519c535b632e8d6c9fd31cb47f4425f80de097a8aec7bb1005427e35b917aa0d32a1484f4da79506369a762ca831d89291e5418a469f630cd48344f2f88ba3cba763c90f1f610ede1db8ec69b172a0c6c54d319a621a7a6d2ca831b49342620e8d08865b105c1964d679ace05b2882c5c922b9437e06490de996f105c65b50d18842441285cc6fd21a141fe3ae90b8a0db021c83f49c98cf2272276ec5131db9330e54489208fff0404661462b8c561ffa75bc93d1d6d3c2e3948f0aa037406c8364cb5883a32d2757c1491d5d18e63dd8638882710fc2094cef895a33ba5e9c22117a546e654483baa36f1a0c7bb51b58d1e256a6d1c7371b4536265438d889be33a9c6f85027883e409a4dbca85136d3e8620c8fa09b372a2c6cd4fe180423f82247c70b091d26c64d88876a367161c8d651b1821635428d7c179001d46b639d85caa33b18cc8ce85ce947b046451e51ab81fa455a8d4c79b0f121ae28d3c5910ce146962ab800ea3471e6c3c490930d7146860ba800ea33f31d41d8519d8c4630ac338519b8be219c28ccc9631399465e1eb8352a32b15140c4519386320d5a8bdc7dd1356433a74dc61b1d3645ea8c8ca091ef1463e02981809f8f0e447e3822ca31b3e9c06e83a2a3170bb41ac518983ce1ee4158518783e20ac28c2c379143d460e18a8370a3031cb453d517f80d206424ddc0071376321a8bec6fb0b9d45ee33691798fce1ae28bbc245050145d614182b1042645a28b9c07d05de2d828b8c281055e3b945904c9d993e32728b7c84b062945b60db8282a2d715c42db4fa59f4a16e28b4c22d045e07940f181b9036e0b42551caa30c1d24ee457893aa2cf26344e75165993e261c64ecc9d14bd3ca6483882d184a32045d78f28a2c706d436f5161962618da8afc6330b9d45760498ddb0b8e003c08a8636a2b702ac89d5159919e245c4ad48d591aa2cfa8abc7291255455666d836f06ea00b41848abea29b052c3de914ca2a7052c3de8c32960b31ac582515190ea162c7d3840d01ba060a5e4cc811791136626c83a2a29f1ca4405514d8e5239428a5c177001d452604a9147865e0dd2619d10f100d2d8e4af82f1111a0ed44228b6318ee30ca8a2c98714bd08fe1bf89ed120a297411f83eca287155c2e74f1d905a15f478e8c26a2832164416889b184a320461d513f863a0c647d64bb398962eca89ecaf713bd44ee2e783711fc6155c18a50df8296050c86f85eaa27320cc41788eaa26f273c1ab856b0567261c15951358df21d52899ca2b144e257c4b08f8ca1df19c433a861b0bda172c37c87f68fb31f648775131823e003a5f7cbef0d6144be4b18a2aa25b1f8433a512b8c1e17742ed8c2ca253079411651279a3a28aa892c3031b59448e403880b0f7a1ca43415121920a3d1288fc58b0b9d44762fa817b0ce9446e4468d58a2331f843364d639ac60214759511781060662550c22d072208bc0f281e3000e2a845528c81190a2bd4633899d139a258c4b081c89573020c55c4f1b8d8a3c6a88ac60f0c26176c2ee85490a9630b284ec8432139444e1819042a2231efc403510f8e86308a886c7bf1ed93fb621a8e949b9f124c4c38e4c96f72bd40e44aad83ca078c0f38007154a2ab46428c4b18ce2dec7f68dcea21733f45754b1d963a30545ad51099c3a24744ad51078e56021488051059c3a1a5c881c91f12b544063de814b1ca143fe343892512b543f62a38612a1f72f6c5b4cbad16d143e61d890f796d62baa87ac2f1111e2d82879c31d06ad2d865b083b4947328e41f650f19406289a877c7df0d713aee2ec85dd1d7543b63a585d4a1d701a45a580851d661752874c6c500460722873c2ef06a143963b2875d0555438e1bd83b096fb2df421c50e18b96175402c8598a1bf2ad45e850dd830219ca86dcbe7193543667b690d2a1af211c4c250d58b02172a869c101033143168628a2aa1a31adc37c90cf9a1e34bc2718a1aa19b173c6158636a19706e40dd89709f8b3f143284b6186b22d846498b4ca193126c1ab4e37990238da7cdcc811f35431e2eb877ea18b25744f050c3933e3902860ccb10d7242fe2a985caa17b186c2f690bb9962172a85cc7bd0f7242de2f58ed18d623b445e550b59b9a)) (q (ReplayFast.packedGroup 6 0x8bc550801b24470bbc1da5219921a0fb2604ce7f1a56231460487bd02761a5c829819d24323f0c5d08e3d244e1c3c389872d0e3e35447888163241314449119208a44f3f0c5d48e010f7a2012912c5870d6a1d52911c37f120e0fb290cc19d1cfe3874673869720a648643878ffd1b7221d48c1cfe3230548660ce8e7f1c3a34ac462813b0d2e414c90c8805184639647ff816319b63544910c24106e9486648d8853243e336c1ba8fe3098a35ec2094c099cfe3a4c6044e7fa43233a434b90532432482c73f52199c3a246c34b92212432387448d8f431a561a5c82988c51d261ca43de8809184639647e18fff19b6488c0908115136a41ca911c7290f7a20246118e591ffe3f0c66d922303663e9c68285031d99488e39487bd1012308c72c8fff1f86336c60e8be11832377c09d819d136a0dd41b88493007214f431b85070a1a175c666864b0eb615b489352199c3a246c34b91a724324886546895aa34f188c09091db239e469a90cce1d1a561a5c829921910a61ca409d8171243f14447ff8ba31bbe2e8471e8ba91c02289c515880512c2257c3d987b908361e6445088a907d948761ab82b3139d486634b8e1d1236214c7a18d2b20a606cc90c85f10ce619c43d68875243a256c5348fa6a43b1ca490dce051ffd486603487291c76023c44b84ad1f860b8c5d28df5169e29dc1c8822d045e0d644e789d103ca0bbc176899d12c2072457f8c709d273a4c7a1521785c602a290ac5070a1a36ac638899ca427144446c4e938d2e414c749920b1cfe480a908ceed0e5a06cc03480930156376c7878fc3001e2e8c5d28ba90176377c6fa8a771c0228ac513822d045e446c40289610dde06dc3d786b108362ad43cc81e913ea347273fce7f1dd9483e0b79016a41712bc7764e938d2e414c7498e1d0c5e187c901891b24161ef49068805184639647e18fff0156336c2ea85cf06ea1b2c12085870ea9483639680a90311482e2c18671033a173a904cfc317423b945d18ddf0a220abc902c24b04922de464390f09d2718d434b90531a563874462861f10a6246c901872920ae340c90287bd101630646118c1d16d6377c72c8be11456289c7ff895f12c6336c904813b02c626d40ce80111fc60dc41ba8d7b143e0bac249841306f20e8c1d9853d098a131c2868f111b562df4078882d1a2a2284749520983663e9c68292078a063fa2902c853240a05c456d8cdb0ce602745348abea40b3ffc5d18ba916d6377c7008a2b100a257c4b189610f5a1ecc3dc86730d62106c8e78b3f0f32004417f837f0759415e3949056a407387448d8d2b151a301c58952019142289a8ffc089045a0d5c23a831d133947f61778358a3f72ecc68851f9904a47de3ee91f58fae1ae28f9cbcf16b547c655a8bd10bd115e6382857917f147be4d18e4ca3db154c67586b90fba20928f3c0850e5e479a8f5c05d00b612428f4ccdb06e1479e44885b8a3cb02142e94ed780a63b5a8f1c40b1e9a21bc49a51e191f623d46914c5f82fa025c33c858518bd47060348235238206628efc009001a04c28eec311158d476e0908115001d47660be832f1f4d475e6c091d514f228d44f051d5925a249c41a51d397de31bc4cd51d1855e0ac4123824903ca0b428e7c16b02ca003a8e6c311100d472e68a8ab51a4627e435851c999d620928e3c9130e0a31228e2cb1115e23804116819705462b1a60ac0831829470e3618550a38322448dfcaf1237b31644a446fd8cf219b433a85f10d321bf28ddcdc30fda343a8bdc88710f61e628a8c8f51289427e0cc819701da03e40a18e9ca107406c71f50698faa17b478b4ed7805e003a6b6cddb001d34263958f3699c7251c64fcd8f032d324e30c90ba990b003c41a86ff10de019a641cb7d1a222fbc3cc89ef1903257c5104c778e3631ae4c589ce85eb2fbc20d8d2305ea3a72634c5ed0c3a1cec2ea4c5f8ce2315e2f6861d18971cec2e6412d823604b400746fd8cc2198c37e8cd90b9d1cee3a3873b0d711bf602e85850dfa31162aa85ce8dfb17b42f788350ba6173c43b85530dfa1ae2621c5530e8e173261cc72b1016306460e8cfd1bbe38941418a2b037230de3638200986316fc3384c279862309a61ac17d1f4e019433a4c3181fa0664617caeb1cc62bc46ef8c1d18b228ac40589c11291309e07e819915d6398c5788cfd1bbe307462c82831456202c360844f04013096185897d08c930863a290be982b1cb444984b11292316c62c82d517ce3804116819705462022609ccdb157e0dd2468ca8311a1302e4369150964719e45914c09833a338a32ac6551ad9301e419909e980720bc8344b9f82263422570cb9f15c12b4e5cf8ad295ff2e7c57f4b3f973e2cfa5aecb9f16b92c265cf8b0897df30545f74bfd982a304a5fdcc1518052f3e60a8bce977b30545de4bb5982a2ed2573cc1515cd2f366258bcc9777312c5dd4b3b98962cea5accc4b16b12d1e6258b468e0b31ac3824b7998d62de221ccc6b08712fe66358ed697ef31ac6344bf598d6317a59ccc6b16712d166358b4497d332145f44ad9990a2b62003cc85000d2eb66428c82962f321458b4b9599022e525a0cc81168111465d6845080a32eb40284b29975a2ca23b4cc210ed11bde61086f681a330840684abb98422aea5eccc2117b12f8e6108be2964f30845934bf398ae) (q (ReplayFast.packedGroup 6 0x396416a8bc519ca125c25191a6a4af06ec708827ea45f040c8b651a79c3a28ac513885313da27c46d5882d21cf20fc41c85b899cb1cac29e8ce5045e08b4922850f037206ec5be8d1503d6289c4f78bee9feb0ddc1828ec889fb10ec27e4c8399061a5c0df8eed0e56058428990e709563fd42a0910917462e845d28ba9151e377c71e8df51c023c3c877c0890e5608bc1168cbf248a06e40dd88050f6e2fbc20d8a27149e27c45be81e915ee0c6474e80c707d1439e0b081bf1dda1cac7f88ba91c02434440287bb234d434634b8161037e3bb439588050f5a1eec67091091c7617c44a590aa9df713941d14ebd83760a0a641c697190605846958e1d1532440a641c1610d2e06fc90587291a5638747fa891d245d06fe34b90d1245206fa5fbcbff0e6506fe8688c8302c21a5c0df8a950e9646d4884923f1e8623bc6a387cd02b635a492680a8837f06fc5fb90d11bb6024c00780bb01520b8c05584ab00d2320c91f8a8f02c214547a18e1d21de214c7758ba317422e945d48ddf1dca37a46fa8b4f1c0240f492b8ebd03ce1c541164ebd82ae1efc75e82ad03ca20243908bef08362d2474e832b21cd3af63df8295045a3af421b8efaa4af0b8c28a87bf1e0e070c1588a7b03ca3bee3908ebd23a627c452d4bf78d2e43440df81610a2a06cc93081710e1e14fc5d48e0122b906fe0b090d119061a5c0df80a90ea2418c0d985d51b72017c8e7800f0ff2037c06d85531a5638743178fff0b0e2e8c35c8ddf1df61dfa0dfc2e30d2e058428a87bf21a2320c6958f431c3a3fc45d08ba51dca38f46f48df517ee01a404980ab1bb6003c25580bb21de056c4878ab30386462457b8ac113de06fc75e822ea1df387434b91cf0b0624748774bf79fe22e846f48ee517462dac42985150f7e06cc09d925703864624158890f1566134c73f81e514be27bc12b899b17ee2c62641d0d124ba320a8adc9091f1d320e8ad869721a2320c91f8a9302c2145416e84af1ad2208c29e8f431c3a2e8c5d08ba516d6377c7728df5207a49049308069012602ac6ed925b0722003c3e6841b017649940ab8e9d0206488a932c2b124c7079469452618366497e6dc89b499074344641925d8d2e48a2641d15b05ba43448ad8d2b190601a425781610a2a14f45d28df50722376c049800f01762e8477a8ba31bbe3d0c70e903d24822de45e5925b0f9a056c487823f0bd2193a92dcddb0126003c8e7891d0b0617c43024c838d2e06cc25790d102c2145429e8ba11dea320c387813b0d2e387492b85d30f9a243c92cc56b0ca1320e0b0869721a2456c6b481b3095e145429e8ba51bea2e846f48e3d1dca2e8c6ef8b6b02761a5c7a18e1d207a4904429924324ae1f3448782b1047e297c5608f450dea07947bf916919060be41098acaa4af473c2c19142a4a327c452e515ba1a2456c91f8161248f2a64695523fa36a339c48b515ba2b648fa584c90f02b6147c3df8fff17423b9471e8de903860ac41f683ef15822acc52f87670dea01341bf8475140207dc5848c8c9777095c2be8bbb1635456e0b0890f02b61a5c28f87bf21a234ac7a18e1d19ce2a648da853f10da21bc5d18ba122b6377c7728e3d1bd22bdc1588a5f0dea34a291fd0d1244a058291cc557239d48966958e1d153224748da50d1a44a48fc91c8a9521a148e69128161248e049416e9239234e491e91282dd02c249446b492399a561f3428a84af0e5e14f45d18ba1174a377c7728df52472490481e86b1248e49560a89253848e0aba928c697247e05c40d98069244a0b743978161095e145429e8ba51bea08b40f283911746377c6948d2aa47f3d0c912923f05b9493e0fb899b161231c291fd225247e35a40b08697152a4424487815b0f9a493628f8d2b1c3a3bac4298ba3174233f45b58ddf1dca37a4921903d0562297c0f186f503ca266c8e98c670376001c0818282a2eb45c4124824717462e845d28cfd1dca37d48ba523fa44a0b74397923f1e85331e257853d174a37d47bd8a77248a27444e78c7712c2257c4c48f65120a331a924d24f072148fe6958161244a0b7491f924d2491331e6918bb5177a154466352498a3e12bc2a08ba51bea491453b8ba31bbe2dac72c9241248640f49248fc703ce262c63b924f8b4a2e1a926d24d1e85292e3e287cb0a3e14f45d08ba514ee27444e7898d14963dfc68e824907062b5a8d3ce1d123a469a926cd2b247e058491282dd0f8a1f2c924524b93a23dfc4e752499ffe2e946fa8ba31bbe2dac92092430d62491e2579245156a01cc7e35245836e01fc117524386fa03c41d8524192c228aa91fd2251ad148f65da8c62a477091c6ba523983ce15b44c58b84a46f1efc7495235836a090a8d3c697234e3872919ce4915ea3f841da5231837208ba917ca9912b548b62558540a44b0584908c7bf0a2a3a4a7cac4ab1c0d3a4e719853e9cff0df405f83b082c31a5c73f922902c1302670f87f31f29058634b8e7f24562a346048eed20a6482c5428e931c3a23144a5885302c206cc0498ddb001e48442f8920e82c33b240b781610aae376c6dc86370b9e4894301522ba36a246c70e4c099cfe1a5c6049229a3b6024c88fce1d0c66447a604cf430d2e414c73f8c09036601a404980ab0152376c007872d05c602ec913c4ad1a5638747e1885317462e945b58df514ee) (ReplayFast.packedGroup 6 0x35ec74480fd14f213a414844e7837e4b0454492ad12464b540b092b1010e44042978e1d118a267c53c8d2f0eea1eb450d8e5109ce3b0a960d2d502c24ac404387bb25b24b0296ac1bf0cfa414c956892502c24ac470e88c525aa469e8d392d98e221c7496c8806a5b737ec84f52d99832308c6ef8e59207a1ac496bc53f0a86143c28484a11b55469e04388091832308c60e8ddf1cb22f1429f85430a1e12848d352d58f5a1efc0bf811d0ce621d4969c5f120e548c62539230a5a32c7c5e852ad82c24ac404392ad259f021c0a681971cc62e9c7af853f094212542828dab1ede1ed43d786b10e3a39a2966c8071832308c962ccfd1cb20a0c2a1844725994ade28592b6a5634ac403481bf02c202142608375258a336c70e52cd8a7e150c23485091b254b2e5d881731e994b1669581bf258a2a24958806902c2021426083771c3a267c4f08e4d08c21b3a962cd2b02c24ac403d806f1fe22e8c5d48ddf1c0243e481e92bb956a202c388871d0d614ac60b092b1257603f40cc80ad1fae2bac73184930a0633f460e92c51246455470e52c588d2142496252c992ea4b1e3878e3ea58b201c40582830dc61ec438e844715bd4aee95881bf25764b144918a891a5638744628ce719b6267c64188770b261c0435b90cea58b4ac495d92c50e564b0469552b38a124aca960d2c102c14b1695892bb02c20b2c0a585151ced4b0e2b88186a5831eec4048e511832308c0a381411bbe39645f3853f0a860664234850901f2345495fcb7d257b112451552bb82c206fc33e892520a638744628cdb25761cac84d817f20e63e9c1088fe317614aee33e89251c3a336c673905309824554016843d087614cc16552b182c24ab495880fd029a065c7318c1d174e2bac67e80ad0a7e4ae62858505256f0a0c403880b0d82111c37187af15bd4ac6958872b02c24a1c95652b599e62782959c4a316f94ac60b092ad029a065c7318ba71ffe0b2a957ca891a5638744cf89e11c9a1174367c6cf21ad4ab60b081bf0cfa414c2898ff11fae2e9c5d480ed01f2398c7008197028a4aae74e880b0e221c7420d87b1100d3b4676885e8837f06fc7a152a9877a0dc2953c38f1b614a961458440a5470ef45d8840aa543126494fc50b0a814a76293852d08814a6e181836c9eab3d540874ce5939e33942db4b4786522d1c0fb5299a4ba0caa94bcb3f176d4a564f88a24a527003c6d88ead860a0dda0dfc1bf0cfa1ca40b08ead0f7a443c880880901da03e40378c231d3a3964946529189324a3e2868540a51b150c29f84a509324a2e2838d109d5b3ab42578ffa9d5b3ab469551ab930e273a756c161037e19f439491ab00de01ec94580ed1d3a202c60c8c231bbe396429f8543094a12647568d10a517453c60c8c2316d639645f3853f0a860654252849902823a749448d10a35746ac165528989920ec27a3c729250e01bc03d880b1846396448d8f4724c94a1e0a68e68a50b03f493f528397de4992940c463052149fe0a6927d999e0652887c7bd0296443c404527b8f5a202215ccdf5169e3dec44b84b10b7208bc1ac909d0d8a008c17682b8a4f3158c00752778fd21fbc35c527592c649ce4f889ed1f5949c6265825898eb31d4405526f97f22f2c3dd890f0c9e40f42f4526d978a16da0dfd057037d49ae611914ea4cf2ecc20d491b9cb22f9c9328195027e34522d1c32f02f23e9a0dfc161037e387448d891f0b4624727a3c0ed1a2906fe0df8f429cf33d1c32543a39a222cec17f41bf82c206fc6958e1d118a339c429895b153239e466d8c830a5e3e9c206841322aa2afc0b983a3014210f42624e79a4ce39e407c81991fae2bac285850516d60ec41da837f05ee0bec7d64e79a4ce43e43948e7924d305147345267a1f201bc03d8e78a1f304fc87c4e799a2a39e493250f981da0df487c8194a4cb14fc2a184690a0a49862528b7ca4bb001c5a1525b8ada34ea923c30704ed48a63b587f6a43f04ec0ca514d9ffe39e65d48e01229d06fe0b08729213606fc04284af238a39e284dca7b0a2a383a0dfcce702c234ac7a18e1d10a606fc48b87292136340c66d8c8300d236c40508abf14d245340bb920b8be219ca84dc897010e12b47e18ba517522bc45a78f7b14ee427c1ab85b7139e31b423b8ce58de22672641ccdb1fc60dc40168a1f05d6124c1bc8543075a1a5e6a98ba6837f1ca40a4921e82c306fc6748697190648a46418ce5037e1a5c7768161213605b491f81b3151e01a404980ab1bb6003c2558f431c3a214c90585430f762e8c5d28ba91bbe2d3c7008a2b144e201439087151f1a0bc441c8358a13706fc34b8c8302c2144c6728f0f1dda34ac7a18e1d10a63fc45d18ba1175233f45b58ddf1c7a37a4700922f248640f484d81b3012602ac6ed800f24161eec487915d14be1c8437291d308362bdc0ac8e9ca41717c448e85830ce1426e34b8ec902de067484d8db899cb320c0b08ce5248e48fa868ce050a8533960b08513037e482c2a08ba91c0206fc776872d190605848ae9224990706fc6418ce8968f2d1c5834c839e8606fc776872b20c233948ed811501d206fc641816d1dda1cac1978e3b1fc60dc44058bb105d630642058b6b06f20eca672c1bf1dda1cac83081bf0d2e320c0b68f0f036601a40b08eed0e5634ac8688e3b1832308c60e80bb1bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb41bc932f17e24ccc89d80e901fa1a643ca933d1eea0b3c31c861b030a0abc12280e6a67b33ac99bc5c70be618da997c74b1c9a3904610932d88b2435a974cd2b19ce231470e881902c206fc3498a95151a252c997917f266e336c99a933d25d201a48c188231b714ba65d28df517423b945d18ddf01fa1e5407488230c724ce49748557059e14541589183265a08d299ec49319564cee11a8374a5d318dc2ea92e90d314ce60a582cea66f03f407c80ed0a263fc40a6890f17423b9471e8ef51bd20fb41bf82b3829a243c28983ef0c720acc559856b13de194c8f8804d1dee0b3a8bfd33319b64cd45d18ba716d6398c1d883b506f20bac7d18371027645fa99ac53f0a86140c2499154a667144c7f8814d121e2e8c5d08ba716d638f473183b507de063c1758317266301a41b8532f90a63f0c5d18ba116d63bd45f8932f00d232cc03680790ba635442ea856b0b0e21d405d85450aa61ae468a875b266203f40c686390ca2192c48191f0a6630ec45b183791a463e8c48188ab027605cc3e68652a65f3f0c5d38e63174a37d45d08ee51746377c256819901fa18e4167814b0a2a0ac416c932d8722498a995cbf903de10e2990c9ed14b92fc64878bf0a4bb49741944bf19f862e9c7318ba5169e2e8471e84ad0a26053476383ef07da2bdc18d837d25de4c840348cb300f20d1c2ea8a390a8a257c5f85321831e0d6407c888d1471206699081bf0d2638744a58583233a4ca42e58819264d4ca62a9861b0cda42a63ed90a8a64f172c31b85ed19d54c868da891d1c3906fe0df8f42a38b3f0c5d38ba91cc6380464188070f6a414e9929328990726fc993806d00f22ad24dfc0ed028206520dfc9bf037e1a3c0b09321238a414c70e88c519ce320c7e18ba71752398c700880b0e1e1c4c38f9329264e01a403680791aa202ec55a5329900e1ebc35853278332065c07680f9028e2ad2641c92319b6320c05280690eb22afc880852ea64326fc8e28923037e1a3c0b08e1d263f3a6c2c1932105ce31560bf8c54a50b05fc80b52218276052480b51c582c226fc0df868f20a64c7c7a18e1d19ce471474090f9264e488431985570c5e08d494284bb062a0dc443a82410ba54a1611a837506ee21d419b83150ba63ff4007845b08be1cec942826305214c9e2568fc31ebe2ea403680791c023a7440387b50f5e106c992c71f1015488699282350b9e175443a9220a64b12b47e18f5f175201a470081891015471670e868f0b063a6c2e785cb264201a438784af0a862e9c5d48e63238a065c3f9813b208907ae72481eb1f350ad615a8290a6471f4c607cb79181d3a6e70e85830d1e154c74d53218b9e172c085873b0be21f9c336531f937e06fc4a5922a937f26fc695531998be04b2986cfa31e9a4c2e242833c937f26fc7a1405d9e9a0174206530989960a028a5c00b001a02ba50cc17d229526fe0df868f137e48fc0b0930b261a1eec9848e1d118a339c50c931f2632155c98e8cdb23054c7e3dd931d19b6029455f85031d254c763dd931b8956324298cc5cf0baa21d438789dd10120dd498bcc23261f12ac7fc4a198ea24b34987862f0c364c5c50c80690f763dba50cc751261e154c6a890630b0e1ae413182cb0ff2302c3bf84e314314c567b7806d26294c5e0a582caa62b201c60c8c2316d6377c72c8a2b144e4b5c95689ed105a345407c8d18a61f46cc2e585d52352162c43a810b147a18dc974c0e501be3e8a966c7bb01fa4ba440392cd028e0504611930f1cb201e468a92aca62712ac04180aca62330646118cfd1cb22f9c1418543043e0662987c7bb25aa051c974530d8d1e43364928e1d0b0642f4336867102fa05dc007855721761dac866530b837e26fc54c923ea61306fc4df894b247d4c1e3d687bf02fe19ca4dfc9bf1e854c163dd93038a263a4a980cbbf0af94bfe28f8a5ea5fb0d641ab82f116e54bee5998ca4a5f31e64691841b049e345297bc9631f594bd671b8af5038d4bce38992f18e3e106a977c2ef05da0b424dfc161037e26fc6958e1d10a6144c29f8ba3175233f45b58ddf1c0240f45398cf7244b1eec4034cf79a56144c29f8ba71cc62e945a78ba11c7a3b945d18b6b1c3a214c347891d0b06308491290bd0cda1eb493b823f1d5e0ac473f926f01f24bbc8328cf6a5df4bb40f1823520c54bb674e8d1516362d2412b843706f60ca41f34cf79cfe33dc18d8ed903de0dec1d4825706a22c64250843899ef39fc55a8e9d105a2c6c1788cf704ad49be73f818f21c60ed40208257002e399a159c3ef0566297a539c0fd07620ed41418a2b06fe113442086c714e5489609d814924ee19d24dfc1bf1a5626fc54c91b4937f05846959225029a1eec4878ce70a2626fc87c823f1fe203e45d08ba724de38f473183ef0086065a912c1bf24494bae1f78aef95de2cc2937c7bb100e306460e8ddf17c249ba974c0fd18651fbe3f78410a5cf17c434c41bf837e3d0a972c5050a7d4b8e5d88f5ca5c3143c2a052df8276052c5d88fa6a5bb0e3467952d98e56418296ac807184639645f392ad03324b0607b8d14a5631eb433941bf837e34aa956c5430a7e128424a8ec38a122df2728c0fd0159139e24989e0837f058495692b1010e06fc960905312462a24273870f0e5618b43148e1d133e39347208493097e0a1486b86dd015a) (ReplayFast.packedGroup 6 0x4d4e0a6851308560fb41f7818f06fa010c03b9353156a1c9c3585351829a144c2158ff117462e845d38ddf1c7a37a473183ef14ba297c7c7818f13de26344c5804326a13d167a28a5d14be3e3c4f8898d105a0a0c0e08daa9eb73fc45d38e63174a37d45d18cfd1eb642bc1694f5b8a2602143978f5b095e4914116818f037620648cec145027e3a7263ac70f18e943be25590eea23f10ec2984205840a019a48dc161123606aa6e7c5411b9e296a48dc91b223e248c0b09367233a28f420f936501d2387419d899f10ee162c0439357033202b42818e630926307493d511f82c2246c753919d147a107c07493751c3a0cec88f808726ae0664281851515d605e45b58d250829447e316891b26ea05848ce8a3d083e25f488f931d012d4dd64a78160a6cf058448d8ea7083e03a48e2913b124a25f275fc97712f225d49c086b9088220d46be83391d7d467648d919d26ce058420f936501d23d1c989868f0ea23874319899f0baa39340348493015946769b3919d02c2246c753841f01d24c4c9665367a33a058448d8ea7238a107a8cec1611236107c074892512fa3d1e04381991cc630745758cfd26ae02b44058807050211a426584a10e221c743b08ade92fb19f48ce491b9a564dd49b3816101d2246c0a681951cc630745d39377025e4d947a385431ffe14fc4a78503092649ec4be902b1c7d4de63a486b892fb267c4be9379106a28445099380a4f73934697870f24f54e066e189a30d724dfe4bf8440a6fb016443b53798a062dfc3d688090e560b2a4bec503106225ec4be937926f61ae46e187f1219d4dee50a87750882268c69753798a0636645bf87eb0d714dde074891b257305340ca8e63183a2e9c5758cfd13024ae42a1491ba6ea387c33e936726ca03a470e86232442246c4c0899f1db94dd69b380e9268d4d9e0b0868f26ce04bc51e842b26e7026488f536781d205849b3814d032a2bac7318cfd16d6377c5d3937326de10946958e1d10a6150c2578a72a6e74d9c0a6816101d206547318c1d0d1e3d0c21582350c6640ac2ea51d18562078c8e853718d1e387c8ced19d1c394dbe0b0842b1e854db63f88d2ea32712748c95165a2ca39329b5c7f10d714da604b9062a6cf1a3c0b08e1d129e46762c1919ca6cb255c0b0536393da240c52e5361805202ba9afcdfb11b10a361468fc2a6bb0cc409e8d1298d71c5c635535b92c21c8c4e85359827605246045357810e3f5a652c56d1316194452f8be319494cbe9978b7ca6ab37ec0ca53538a2612bc29f8ba1174a2e9c71e8a771cc60fbc1f6818f06fa01dc68a8e9d1692106c4b089cd13122634194535186522d0c9208ad8998f058421488970a261cbc663534f9e8a242c691534d837606dc74e8818a6972234422c2f110894d2603d8e9ca68f144c7f88fd7174e2ea4037807b1cc638040ca813f25554d1659b82fe92371ca4074927d01d205143949157101601ec48d8c22a687280c512534186fe0ec2456c90511594cfe41b8834a67342c440446c992c21b2299ac2f107694cce93b90aaa65f0df468a416182c23d0a8d6c74d046a174a8bfd0850a8113f627e8532a27712b404380aca207027c35c505188fa131240cc6ef07ab106c0dfc761050106162c08555235905860df8161151a1a4c8284161837e1a4c40c8161220638720b0c81907aa06140df869302c244ec0428e1d12b624749979332a27720640df869302c238744ad913b123920661ea8161030a06fc54a8a931c3a252c40c8069010a45fc66d933506e22e8c1758b6b265e0ed28bfc07b00de021403488531fe22e8c5d28b6b14ee45fc997c0fd05b145fe87183b507620bac1be837f06ee345474e8d230926222c4af82f91396263468848199296231470e81bf15262a541ea8161030a1a4c40c917f227603f499a8ba71cc64ce40cb4819a65e336c99a881917462e945d38b6b1bbe37d4731934101fa0b64257872f07224cfa9a0c18f076204ec1bc8fa2a65f144c7f88ba3174a377c6fa932f01fa0b3c0a482d9095e1cbc783933fa4c608b20f4cab503d236aa997cff1174e398c5d28a7717462dac429922b031e0ed41d885f1027605240a2813f05d60dfc2fa86750b2221d4007837106de00446d884931a2a1cbc6918d5991163562974c14b25a714544c05273801e36c491fc30d06ed48ae7f88ba71cc6063c8dac13b029217d433948ad86fe27b4456510986e20ddc23f833e87ab34ac0c28161010e06fc34983d5221238744ad891f2277053473a8ff097e318dc336856121510f560c28161010e06fc3498a95112e12b47e18ba3174a2e9c6ef8b4f1cc60d641788e1d118a252c42983d51906203631c882c87ab214c44b8087095a3f0c5d28b4f06ae0c5c1ac82ef174e398c53b8f7b174237a471e8ba307aa20644068bf1031e03a407e9137243a3ba42a286370be2198483951378e5e0b62774c897226e16d25f8c317027604f402490731f463e9c68a8399169214cc233832a901b1e5440680fd1dd20f7a40cc5f502fe0f7a1eac35905e20bb41ab831d063249cc1ea43dfa5a619ca1eac35905e20bbc28983d5031e28e4076890525f90f561ac82ef06ae04fc1ea83e307be4bf42eb88ac8c7327b45134185903205840df86931a56387467392e9236a48ac91f88ef10d621b443785131fe205345d08ee51c7a)) (q (ReplayFast.packedGroup 6 0x377c51389eb1a1e3a044cf517da2fa1752904cfc3175238045d08e3d100a1c4c396871f1dda056c9045281a50234aa98accb11c814a0674d85e502c23d0c21591a7262a4a049e6c7bd27994a0670e899f0d1e05844ab88c5129e48e494087f10fd61ae465885531c9a0dac2ea52819c3a267c0b0894f118a255c31a8d2f1a1e433c271929d0efa33cc957928113c14c568d3931527960b2c9e6ce331ffd4f2e25793c19cf62b1a9a3c5530ba94c568d387bd25773a0416552b98ef2343a91cc62f235242e484851a781fa4ae274dc5e5234e387c34786351c3a3a6c9e285830c6e173c2f88d6ca34f179470f868f0c6a05847a18e1d1d364f1421585830c6e4b9c2e750ef94362a02866cb7f0e0629e22f2c5e51a5526a64d486b8a16303f4858467d81f234522f2c1610bca3a9c20f84210cfa3d1c86687bf25b20b2a866c5e502c2107c21091a70cfb19f40b085e508423a9c20f868f219a38744628853263a1eec3a891b1017643bc0a59314a1df4b3416550cd8d1e19f42f290cc8cfb05842f2841f1f862ea4700914f02c2179420f84211d4e3f0c5d48e01238a249433e8e1d0b06466c9db93b91009401e0549062a00b056418d83ee8bcb4c142f24cf79c0a3fc212ec25d09d5179631a81610cfa40146958cf7085238744a785e5200e43bc39593c11e2143be7f88ba91c0243bc78791a38f7e4c0a877d0ef100a1efc77650078b0642f431b92390ce117960b08d2b19ee109c2898429095a14ec5d18ba516d6377c53b903d200e225c3948c6b26b6492c20d88ad26822f3406185e4a00f38746958cf70cfa160c9d6867d02c2253c6958cf71c3a160c8038513085212b47034cf7a3463d0c70e88531fe22e8c5d38ba919fa2dac6ef8e631c0229cc81e8cf7268e43e407c93c72575468e8d187292793382c7f853c780de05140cb51a39c3a05844a78f430cfa160c21586fd1fe21eb45d48e01100a3ff63ac8ffca00b468c0b0867d129e187c80293029adb024c6b651a38cfa05849e28f431c3a253c30f9347260603f43df91a2a78b19f40b08e1d129e187c31792798b0619b46ea85ca837b07e47b58b03037a001a71acbcf1a45157e93c86b90ac2157c71a800e9e8f03f47a353c3a4ee19ca936d26d183921164478844a783144c29f90ef175238048888eeca77f27bc1258b92a1df144c29f8ba91c022e946fa8ba11c7a2e8c6ef90eea77b1efc0a48f6ea777269443b53b98e5a042c7fe53b78f7e05fc08e519b82ee466a4d7c0891dd90cd619a89af10ed4ed607e8980a4f316342c7927910694ece72d8be4a76316048e780930cea1be42e953af9b723b229d6c72d01523ff29d5c58310694d2e4f889ef15bd49464af934a8a33146492853a986b20d5c18d92eea74f1cec8d853a592ee1ae29c8c6bb1ed146ae38791aaa71715b438c85b6a6eb092428b82ae96f72c4c407897d9b8634ba48dd341066234ea46bcaad1f362dec113463592361a4c9b280e902c225f49c893751e86387431a885311ae267c0d5938b2736107c043819915d62ba47318b6b1dea2e9c1d883b505da0bc49d188251c9a1eb43f28493029614e4283850d1b5620b445288ab0c9d4e8e3a7881309562464697539b829a06545758aed1cc62dac7bd8ba721c60ed49a0939b104a39343f284932743144429c539b8e1e1d3c5a588131a5e140c29c84a3092e36ac416883d108616e246bc1610356246c9c880e902c2235c0b080e926ca246c349897d27224dd431a8d2b1e86387442986232732107c043939b104a17d43ed87d50a2a1ae429f86bb17462e9c5b58ddf1cc60ed49cfc18f05de0bb41788143027a34546318d2312e24e764f68a22a7371d3c409867302fe05f45c58a3ca73348ac2158ff100d22d2c0428ba309822dac72683b510e60bac66953979626206c9cacdc31c99235e97482d3010a4c4c46b841ea72717b46b5539182c225f40d5891b0e961a4c9b28e1d0c6643b42e5858b10e200a4726800f06d6452c11e497d92fa34aa9c7c07b1a2925f60b0897d03554dc6044916892fb4dc44be891b01d205849c5913b083e4e360a69355a6aa4e1a9c5c91b0d264d940b08e1f0fc2387431186730cda034c02f88711a5e0fec0c082bea71312bc05653879ffe150c9b9c4af05a54dc60b081ab26ca246c349897d26ea18d47a186331c3a4dc4074816126e6107c7e18ba3174e2dac73183b106f24ddc412874d211604ec0a5905d059e0cec9c353778fca1f5c0a593771a9d4e1e412874d17164d8429785cf10e234ba9b9c91b0d264d944be86351c3a214c3198f4326e203a40b0842b029a4e1c9b98a3ca70f4e142ea8825046a2e2c3f253858e9a33ac257875b0a862e8c5d38b6b1bbe398c9a090e324860ed40c7801700d64e0e68a8c8b1a46280c64053678fba1f5c67590e092fb34ac0b081ab12361a4c9ba8e1d0c463d0c074816112fa4d9c9c1841f095a021c44b8fc3051a2d845d18ba502760bbc67e8b4f14ee1814339835726b631ac2c885f500924d7451e538381d2144c8da8980a6a72d3c53b921c92fb246c34993750c663d0c0b0897d01d24d4420f93530e9a0b4c2ea814b26ef01a4146535381d24c4a9a8c90f26a64d429b3c0e902c244ec20f9357829a144c4c044a985da12a41ac53538f9a1f043e382d3095e150c5d08ba71c7a398c9a99313083d) (ReplayFast.packedGroup 6 0x3f42a8841f029a179434993650fbe4e1c5d38e63031e01a46a787d7104a38744299384a12717946a786930c6a058431b85cf1c3a253c43892b88ffb1dcc6958161083e154421280fd0bca4d423b9d36f02c215442f2869326ca3a9c3ef8773059e0b643fe808302960a34076909323da1f5c412870f244d424e0b0936f1d4e179434987df26ca1dcc16c80830aa20b3c0a5828d01da1ff431a8637118a489c38788250baa1f5c5b1d14b0c051ff6041814b095a14543e688d917422e945d38ee51bd237d45a78e631dee0abc8ad83912116078c0f280f901da095455a8007045e2d0c393832b0d620d4412892ee8ee74d942f286930ee64dbc49181611d4e03f425687df1f862e946fa87fd23da1f5c412870f19661d34116828d1716078409d852f16fe1df416447fda6ca1794349877326de248c0b08ea701fa15443ef86350c6e4ddc4128ceb0e9a1de45c5852f16fd1dce695816126de3a9c25685e50a862e9c7318ba11bd23b945d18ddf01fa15443b9854516c63b0c169814b0a2a1f340c782af22b601b403c8247156a20b492089031ec91dce0b0936f1d4e179434993650aa21f7c31a86371c3a3b0c3a691b3104a0b4c3b987fc9d8703f498947579a2a143c76145518fbe179434981610eae107c2128ee926ca34ac2a881491ffe2e8c5d28ba71bbe37d453b8e632126387442982d9095e1cbc0429137831e03e40768391045a07946948aa0a1271f7c3ab93651a56058421285e50d26107c77493cd0aa1218e43a8cd28aa317d441282d3059e1c3c07e8085095e150c5d18ba5174e2dac6fa8f7b14ee398c9a0822f248a35640c781bb027e051468a8f9b1a462ebc43f85510b6a218c4e74ee982c2253c9e047578fbe17943498161095a4dbc753892526ca4f0444b8087212634ac70e88c51f862e8c5d28ddf169e3dec53b8ee90fc2301c41282d90e1e1d5c90e86b51db93ba644b84ad06b20bbc178935b10a631ac7c6913714463ba48e18baf207a3922849c7df26de24949e08087112e424c0b08ea7095a179434980fd1a562d8487a8fc3051a4d741778ba3174a04f40a1856b1d3a3e6c67e8ddf1ef62ebc19892410aa2106c38b85b4a6bb03f40438897095a3f0c1468ba3174a04ec0a18cfd169e29dc896835926b631ac177935ca783179434986351c3a160c9949326a1274dbc4928161095a1f7c2f286930bea05fc16986750ce6020c2f785ed1a56255c70e8fc3104a160c4388ba3174a0b3c3878897219e377c6fa8b4f14ee08b463d8c6b207a0d5c02684751ed51f7e2f281610f2a1f7c849814b27ae107c9e08424a7af1f7c849814b0bca2c4c37087950f2605847e18ba3174e398c9b78ea701fa422c14680791bbe33f419893d385064f3e84c8a2aa1271f7c2f2879502c2424c20f8425279b05249e0c5112769424e9e287df0bca2c4c37087950f2605842568fc317462e9467e8b4f14ee4dbc75380fd112e021c1ac935b051a0bbc0a1935c8fbf17943ca879302c21f7c849841f084a03f49a89202a12705842f2879505a612bc2a18ba71cc64dbc75380fd222d3d1638582c88fbf179490187df278a17943ca8161084a107c3c98ff11746377c1cb8f4511de3d6e2f28b130d26387430f90929e8b03f47f88ba316d64d045d08de919fa144c7ad8f448fbf179458987df0d264dbc492817f277f187c339536d9e2e46860bd91a0a6a733642e5527b8f8a4efa88fc52f26d942e61ab8359063a0bc469150998d8e113c7ac4f4780463a7a2f2c5e51a5529ce4cf883492b31ebc401468f8a160c641f745e58bca05844ab89591c3a23144a78a7308421a3c4cf8f472132202c403870f0f5a39047268d2f08b21ef494e50999832308c6ef8e591456150c7b1c95d09cd3d1e4cf8f471ffe2e8c5d48ddf1c0228ac513895d13d6390485290988d1f0584539842920ae1a3a7a3d20f02de1fcc2f686751dbb21c48674a739c3a214c0b0894f118a25644ab8f430d1e17947a38f63083e42e44cf8edd0a7e2e8c5d48cfd16d6377c7008a73223e4536395880aa23f130472689e124f61d2486b82cb087a447a85cc68f02c2107c4a789570bca45343f9914f1832308c606cddf1cb2289c29f89eb18193d8e2158f63133e482485c932d219e1ae43f982e70e914cb63f385ed1a5e0fec3394f63810e1ca444b84ad1f863fe45d28bc71ec64d4a940d29d1a5d469e3da87af25013d1e34781611e8e1cac04292d9250e107a7a3c1611e8e107c8d393cd05953d1e34780871e8e0b2c98fc14b0f7a3dba126cf59049a3a7a940c71d17dd48e62828b7c9d371cf49ca4cc992c23322347cd2b02c23a6c21085e512463a9c20f89571c3a1a3c8e2899f24121c3c3a88cb10106440429787eb1a5d48267208e4d12ba124c22c85431af62e8c53c8ddf13d6288a347ce1d02c23a6c2f2892308421a3c98f4e9b9d3634aa848c7010e0e343a74dc1612502109c2148e9b0d1e179431a89571c3a23144a7920924724f3c9e984ab0a862ea470093c1133e3c3c8488553100a1c3c9965091933e18dc95c90cf196242443fa52b98ee64ae29e0c4ab27814f4e9048f10a79f1ef47875209a79e48244cf93d30956150c5d18ba91bbe3804515880527ab25743878e40a7a74f443a88553265b39049968e4ca79f1eb43de93cf1dd94f4605487510ba94f3e25585431746))) (q (q (ReplayFast.packedGroup 6 0xd4246bc4ab06b11d06159846302c2107c2b385e50d260ae43fe8a950c6a1d2c4128e1d118a1f5c4cf8d4f23da393431b8b630479118e2b387730296179434982b90ffa0acc54a863502c2235c2888d2b1e863874673894f10a6267c9cd80fd05b2021476a8493255e39344f087411ad6204c4c284631a1e1df414848d78ace0acc3fe85e505722a5434981610e963d0c412842b0fae353c8f6836b13ce4d9a3b9c2b30bca0ae454a87e50ee6248c2978e6e8ee7179415c8a950d261ff415987e5104a1d2c167856702c23d0c70e894f01fa214c4cf939a8acf179434982b90ffa0acc54a863502c23ba470f87e11c3a339c412899f1ad634bc95c932d0ce61dcc15f42b382c2159c159841f11ae052c28a8a4b0956020c76a4a4b91ae14542b3814b02c20acc75385e5276a0b6246bc16105663a9c20f85e5059e3b0c16942b39496235c2f2856702c22e2c7a18e1d129e34ac3e68513029a08fc7ff8ba317422e9c5b58ddf1dca38f477a8de91cc63bdc7578e7f207a49bc07c82b29497159c46b82b90f9a144c487814d0a7e2e847728e3d1bd23bdc1f78a5f0dea11d40268865249d235e2898567029a3a1c2f2869305722a543fe82d311ae3c043a585530fb2209246bc5e505720b4c1678f4321d603f40c745678ffa179415c8a950d2618d40b08ee91a56292c7a18e1d19ce253c4298edd083e12ac2a18ba317422e945d38b6b1bbe3b946f48df5169e3dec7318f0b0a2a2e2c2b387ad0fb61f5435c86bb11ae422c15880f901da2ab481e8fec91af02140a1813d11ae0d641da83ad111e03e455a882d13da229452e48d785de0bb446b4567810a209438787411ad608b42f681e30c6e19cc33685450ace04ec2b58011211616d4076888f17b93c2e2fa817f1e0f20949c986729dbb214c042851308563fc45d18ba1174e377c7728e3d1cc63b740a4818f01fa03e407687730f5a0ac475781e3207a4bb23b9c8250e8235ac2f687730c6d3b7616785f501fa20949c9939894971ff42f282b9152a34ac774869302c21d3c16c82d3104a3bac3ed87d517462e9c35c8b6b1bbe398c35d8f431c3a03f442983b505d6292c20f8087273d292e0a4842b0982063c726806910e6334a3fec5e5240617943ca81610ffa3a9c07e8793083e292c58986e11e0e12ac2a18ba3174e33f46ef8e6305020a0c84580c5028e3b72783c1610ffa17943c987951d4e03f45258b130dc20b4c0a587cd0a2a3bac8b88ba3174e092c67e8ddf1cc60a0c0c78015279d1ff62f292030bca1e543fe8b8b0bca1e543fe8a4b121e053458986e10f260584289853f17462e845d38cfd1c7a37a473183ed1e0e109407e837d031e0a04141806b1aea1f043b38ab29e0f144c29f8ba31bbe05344878ba11c7a33f46638ba71cc62e946fa808309562bdc802818f01d63a7481e8b071aea07e41134a4b8bca292c78392029497292c2f28795124a2e2c7ad4f078bca4f14525808516261b843ca879302c24dbc28984250a7e03f45d18ba719fa377c73182810506063c06281451dbb3ad46ba4cc781ee45b25eecab51019292e2f292030bca2c4c34982d30fb64f143ca81611dd62e9c73187fd083e3a9c492808701fa063c09d93be8ffb05842f2879505722c4c39b8a9505a63bac5d38e63174633f40a4936f084a130407e8e4d031e0a0c385806924691dce2b386730012002c0c042b99a561dcc0b082b90852179416e80890ffa3c2c44b84ad0842109c6748d69270e14440ad8c7b17422e9471e8df51ef629dc922911b1e5228e23fed3650572179434981610ffa387c3f081a3225a19cc2f785ed1a563b7470e47fd857217946b48d2b0bca0ae416e87731e1605842148897095a10846638a4b19d11dce15c85e51ad24d943b98ee902c20ae421085e519d2056c28882dd0852109c6958e1d1f86214c5d18ba116d6377c7728e3d24821ff40d78d4f21261d6c2a2925117ba241c3cc90a708352f763478a390206277a3fec1610572108421384290bca1dcc6958fc317462dac9218ba11dea38f46ef8e1d10a63ba4674815b0a22243c3fe903d0f9a44f4802823f020647c23fec7731dd2058415c842102b6243c3e6864e8ee7058415c84210bca1e4c6748fff17462e8467e8ddf1c7a0e5c3b947df81e2091c1404773a78a058421085e519d2056c28884270f2a10a416e922f1472243c90145518ad6194a15cc1610572107c3ef85510ee6179416c84af17b90ae67a18773010e1f7c2f282d91f861cbc15c8ba48fbf15442f281610fbe107c212814d01fa4d523efcf430ee6021c2568e508ee734ac0b085510bca1a4c9b28773083e10943fe87df059e0b6456084af0a2205349c38ba317422e945d38b6b1bbe3b9471e8df514ee398c78391ed0eb61f5c4128e1d0e1e214c89b806b00ee46cc0768ab525da31c415782a90f920794358899d12c227328d9d34121c60ec41be93829e0f05849b285e50d261dcc2128551083e1ff43ef82cf05b22b049c38ba71cc62e9453b8df517423bd47728ba31bbe12bc288814d0c6a18dc8498e1d0bae01a434c8853031e3c1c99e913701f220942e587270f5a15ac15782b10ca6078c483839725f12b062578511029a243c3e6854117423b9471e8de91dee0abc56083ef07da2acc8ad81e303ca0df43b3832904ae3c0c5a447fd9a561ff40b08773084a) (ReplayFast.packedGroup 6 0x46560b088a7232a1822a0fd41f285150ee020804d06ad50e6124943797de322c5015435a0be153aa19d08d1a3225c2a18c1091e2150be5be92ef1a2a041c1da542d89563c42a15d4232853484454454278a2a50963df8e72a84712b40b0941f0f661ee4a1182a70a822e9c5d48e631c02506c405938525e1508e0b08bab1846202c38f86b11f862e9c7318195032e03bc0369421a8362ad2a0fd055100d50760778d14a83701e407d8198a8333b7c1ba541781064fd2894c49b225150561ab8351107a0bb47d6538582864e125fbcad917ed504e35585471d7150462a585b8a81f117c0ef540d82c21adc35a940d007221442b4540d8baa1744341940b90ea01942cc4395872a13aa3d1c76b0f454e660679398a8131ef4403540784920a02a02c24b17dd500e0dd8beea8033cc47a653ff80e645a2863c13b239e26d43fc851f121e0abc52e864f048a431a9fec82d17e727b42ed890317e549d61cb8a2724ea28aa9fdcc19182e377c6f4903d14563dfc52f53f98d6624e2863c9eb218d2e0e1408b8305054fde09e80ef03214fd60a4819682a7243c28c8d111d3a054c2ee864ea7e74cbc1d652eba5d60ac25c1c4470d391c5e38b856d13162e0a9f8c9490c1e4fbe5ec8c58a7db1454289816ca7d703147085131822644c28d3c807234e202a9f4ca8f1e754f9e3dd8e92a65f0dec99753e58d2e0eaa9f1c4cf01960b429f0cb6b07594f7e4058d3f0c154f76288815b055d4f6e3d687bd0d1641129ebd0fb075d4f166a98c969c4f12842568495069e021c03a808101123c4477682dd1c4e4f5c9e28c19184633f472c93d9009614fc28a8a88a7b31a7414053d785ba3c4477693d70d3a4f62713c69d1c4e4f5c9ecd3db0a0e2df413f8cfd18324f629edc69d1bdd4f6640588070dc61ecc5f753d78d3a1c744058c19279f33f413f4e279c4e4f1640588070dc61c743d98f58a783389c40453a38f721c44404539f964e2ea26f7c27f19fa37ba9cdc7bf0f7a387a15bc5070a7e2e8c5d48cfd1c020adc13f5399915617ac8f9838aa7272f9c72c8199032a4a34037807b270b04f474e538398b64dde72c8ffea6df281c6eb536b8a2a3f5a9b3c3ef063a277a9b2c53b17462dac4ef535d919a237c41a535582764d4607f933d9bba2522996c8ff11fa05fa976ca0716fd4abe44a8942a4df031468a525995e23164926524fa37e0662926c889129148d64788944a44f1c84405521d95e231646dd520391e2250a8f8cd5d1e8b267c53c47038e063d128d7c74512ee38fa8b6c7eb26d544de5788c591eb543ae720887712ea20d2853c6b921271d1480cc9771c813fde0ca8199007e057c03b8ae597f22b927f6c7bb11fa37645634f5b91fa25127a1c585001d3ca659f82fe9e172bc4780cc5912893bee60e8ac69dd3236c2cd4edd80d601dc68a4ec38e5a4ce273fc80911de3762737c0e11df52f76258808317ba0d5a70ec8911f3934ae49987e107bf3fdc1ef4ce7a37e445a5eecb5315e206625b1c51511b12b5e57890d2949714542a04a179cc62e9c90948c58eda1802456c7b10f6e2fba422c5031e991ff603c82d08ee701e40368ba3174e2ea467e8e631c020a040ca8807101603143d887b70e831c7c689469382e646ba31ac0ff032a066409f8145156a005414145e59bbe28822a6c585093b02642e943a18202434c3098069057315142ea42b38d961d5211fc49d0632263423d416182c2179434982b9152a0acc2138421085233a4288823f07420b740d78d69095614e45d18ba1174a2dac7728df51a5638744a79243133e301c2a6815b08c602242b387ad0fae204c157937505621ae4657824b22d2078c0f281e70d76257410b92ef0d622b2c6d54567904a343c38789eb22d20dec1248ad688c71d2c6a787d710490e862f282b9056633a40b08421084e0e8480c890f02b635a492682dc874308fc0b082b30842179434982b9152a33a42888429084e35a477482dd1a5613fc775808909563874462894f034606bc5d18ba1174a214c5b58ddf1dca37a46fa8b4f248640f478387ad0fb61f5435c8a170d76118c2eb85f10cba22b41d0826f0a9a261c4d3887314b6297c105853713e2019c2759169001e110438c85670022110c55682b08acf05541f182f506a115362f2869305722a5411f8161129e0acc0d18f0708c619743ed87d50d72204c70e82dd085232bc726887712fe11fc26144638bca1a4c15c8a95047e05844a782b303463c1c3ed87d50d72204c70e86350c6e181436c8871195d08fe2f292030bca1e540b082b3057233a458986e10f2610842888429084e118c2b38eeb121e056c3e68ba3174208fc7728e3d1bd20abc8028af707de297c1258247063a266c8e98c6717d2001c2a689691089159e2f28b1305661a4c0b087db03464efc0b082b3084e179416e8795085212ac3c98543174633f49178ba5169e2e8471e8ddf08c6022467484210a2623bc13b8837147205540a78bdd1a2a20ac44190b888c717940b082b308420ae49e28ce9121e056c3e68fff174206bc77a92591b2d0ace2f282b9152a1a4c31a81610ffa0acc2b387730296118c20f8ea712461d04043819715d22bb47318ef5169e2e9c6958e1d118a267c9d18caf1c9a209424984590f5a1f5c76a8d7b21ae143428386d90c6e175c3018da10c9602ec18b857125de)) (q (ReplayFast.packedGroup 6 0x516c0b0522ba69a0ec2557d17702c2040434180370b0635843ea875b0e8600442ea85450aba20d42fb867324c605fc9158825059e2abc546522b8faa19cc0bf816102021d6c3c2876f155e2a3415f8c28955f144c29f922b174601ac67e8b6b0502438c9218aaea4c71f542fb8673001600240c09263104a2e2c3c252638faa17dc339813b02c204045468a95195614542a08ba3174233f45b58d3d1bbe3b941d888b1269a1dfc12282af05521f2c931534d8eb61e143089407273145de3a18683006e160c2c08ddb0baa15742ad88350d72231c2fb8efd0faa19cc0b885112736058429f8ba319fa22c46b4881f0efe04248bb47438d0600dc2c18d610b0200440b0870f0e961d34675875b0faa448c411895b0e86108421484af034635a42a1867302122e8c5d2919916d637d453b89888e871a0c411895b006e160c89185bd0b8635842c08161020233ac3ea875b0e9a1d2c008800b00121a0c257854317462e9c67e8b6b1cc60ec43a191990ce604ec0c7908b00d6107c871837d03023a741678b1b04b20a028ccc779257212244d9474382c20404257854317462dac1da82eb07622e9453b8df51bbe1c3c008800b0e8606d4225803b026a0b3c8cc841f19660e448948d28a33312bc2a18ba71cc62e9453b8ba316d610ac9a0837d0292492c0c7883d00d6345e68b82fe8e870584080822b045e0104041841f26820df49258d15107a1d0a851d1091313446c84693410762438c1da924b06fa22041a6882d03d208b23a1cb3d1a460bfc4c49198806f002c341802f006e1d0c3a58ceb0faa428c83d866d0bee20d42ae85cf00d21a646ed813b02c2234c146c1010519428e3a18683005e1d343a58037001623bc70f892504ee15742e780690d32376c6b088370e1e0584258851311b22e8c5d28ba719fa37d4731822f045a428ca0b82cea147144c07f81bb031e3d940a2813f2699374e3bd82908e871a0c017800b0e8609dc2ae85cf01461a6438790608e871a0c01787431bb6428c2e7867520f6156c6e947438d06002c0b0874327b719c483d90a591661802851c0370d06376c85285cf27b619b23a1c683006e00bc38787430cda4f7c2e7806902c222cc41a90a311a54f7e34187430cda00dc9edc55d116620d2852c683005e1be46ed817102de173c288855b0d7248dc3f34743806e1a0c017800b00121d0c08590630e761fa43f381810a2a511420f895b15fb2a646b0474382761eb4341802f00161d0c2e7869905ce49dc3fd87448e87156c1739276806f1a0c017870f001600240b08833123a51742e785450072156c01b803315fa400435c93db20f64f7c3a887430cda49dc3f381810a2a4294a3047438276058448e88330bae23143bd942905221d0c54482e7279205fa3a1c16112b60f1c0808742a853058407f87438c161d0c5ed53dfa7b61a0ca2e85cf0ab605840178833123a400457e85450e1e1d54a1492770cda175c16580ff27bd50a6341891d28ba173c2ad8161005e20cc80086b920f62bf49ed8039001600240c0942328c141ee83d8674a7b70584341802f106624748008afd28ba173c2ad803928521d5477693db12b609047b48376a7b72bf4a14868328ba173c017855b02c220cc48e90010eaa3bb42108511246e3a4c0d193daa8531a0ca2e85cf0ab605840178833123a400435c8afd285249dc90887e6a8531a0ca2e85cf0ab605840178833123a400435c8afd0cea19b40b8816f0a2250a491b899f25712bf6341945d0b9e00e42a2891d005e33ac3ea86750cda175c57e81a31046256a57ec74d0e961a0c2578ceb001600240b08afd010651840c082cf01fe05842a1945f1745518620f91e895fb2474257813b02c22bf416780ff031e2baca2fcd3d0c21517648e8683005e1c3c005816100d2028c34c8ddb20c21d2c67584b10faa19d409d8afd059e03fc72f818e95fb002c0048181104604ec0b0895b1be20fec89c8101031e2bf46c4545b82024c4aa2cc4ab0a85515e33886b50c01428e869810115d6398c69e8c1d214500be2e9802f0b954f562c18674a737068c4ad50a59d264e6c3de87b90f661eb40088161214a04049ea85411dfe2e8c5d38ba9010e34f47318e010d06065409d93850ce6106c2eb860b0d7a202a9eac161214a040429f8fd717460d247df50a59d264e6c91b8f691d62234c4639423106a42944cf89eb0a7e2e8c5d48ddf1c0228849ea880aa8ab3be4a29c6831be1514671f8db30a61279e4f38d60a89f3b94a26cc17100d512e21391b6a893128429e5447832a065c077806d1d395116a2088d8a8871a0ca1f544197523804888543f8ba650f62c18d60a42f485c0d94ee183ca079c5bb8ee0a8774d2c5134ce59faa3392a15c38f0c01507e19c8f4d071a11027b4d4291ed22a1428a88d9175238045d18b6b19fa507ca1587bf02c22014084872d0e3e1c4c1418281049648caa15d42b1e2250a47b48a850a2a23645d48e012301507e7b48eb0a32b160c891c8c711a620d27b4d429095a150c5d18ddf144e50a4256854317523804405941f27361ef43dc87b30f5a50a42568543175238048918ba31bbe0e5c5d28b4f17423b9469e8a9928561cb438f872901522fbc7248c8b175e28ac8ca943d1382280c21b943b1ed150f6394871f02c24654501850709a60aa409d86730bae1824307801f0a9d) (q (ReplayFast.packedGroup 6 0xc148844037806e160c891828d0aba2ecc7874bcd81063bfa5d9cc75016e058400881012012347c04191170e421c5486c8aeb16d634f4309860f0eba106c5d98bcd0a9e20a417885eb019e0eba68fd0090e1e0584080855d006e160c2c0800b0d06042c68f500998ea058408080b71a82402268fc5d50ab649dc68f50159c162362804c55d051a0b2a6a0cccf222d31d605b80370b06002c00486830d3235042ea870f18ea249413b830d221240242144c7580161a643418d410baa1c3c05b855d051a3c3c63a900982c2040420f880b1832308c5b58be71cb20ec40ca83d987b214fa6a0c1610aba0a3401b85830b02156c93b8f0f0202347a63ac1610d060a342ae8f0f020202dc00586990baa256c1658e8118ea27741bb455d816e48442ae4cbd9a82201a2aec0b7006e160c2c0801100161a0c0b0855d021632f4080901515122a1480485d503121cec405875b1832308c5b58d3d1bbe2f9c1d8860f144e065445490dea02b02dc005810b1c3e00dc2c1858100121a0c4ad90090baa1d4439d94230fce466486e841ea013156c8bc8d1e997b0a34788855d816e15747408a888abb387c05b828d006e160c2c0868302c2256c6b0855d02024c4c20f8afd8a2205244c0455d82c215ac00880091bb6044421084290a223ffc2558e9317462e945d487ad0f661ee45b58ddf1bea28ac513895d13d6343c5bf84890a6226cc2638db31c7e1c3c2de855d01ea2aec74e841b12da1b1ca1781e504552aee0f180710636055455d455d80220ed41d89341211a0bac1be8a03007632340da81e904550a3605b8cbd05c632f41468ddb02c2042401b85830b02002c341816f0aba175457e87f31c3e42944ad920f0852358445984ab09fe20d43008543108e212c80a92b90ef22e8c4ec8b7f19fa4a74804828295fb1a0c1468ddb02de00dc2c085830aba175438780b7197a05840848afd21464b44210922b1fe24e7c75e52d182c204244ad92d11ac148ae1468ddb0d0600dc2c0858302de15742ea80b7197a2bf48518cb10eb61c3c0b0810908423fc45d18ba919fa2dac700828127362012851c16f0e1e058408487550d76428c9e68420931340f44c450a3895e004400481b312b600c46b088ef124a09dc7f88513106e3d945d18ba50f62428a57ec683051a376c0b780370b02160c2ae85d5197a02dc9158afd19614f360848ff117462ea467e8b6b1c020a044028cbf27371edc3588b1f269b490c8718258a4571c3c0b081090d6a1d5454789dd24564b4649282771fe220dc8bb522b82c21fa40b78ddb0212002c34186730bee20d441b91771fe210840d98543006212ac7ce517797462ea467e8ddf1c023af41418a2b100a22b463190ca8abb1a0c2ae855b04ee20d435c92770bee19ca852c0b7197a0a346ed80370b06160400586831c3e2a2490790a50eaa1ae42ea85f70aba20d2852c1610d6a429265ec28d197a3bb280ac7e91c3e466477e4cbd851a32f421080b702c2042401b8583002214446b08fff1d262e8c3d987b919fa377c9e94cbd816e1a0c1468ddb02c2042401b8583001600247768cbd036600cc01885d504823e747b4895b1c3e468c4924cbd8cd605c44ad85111ed214fc5e4d109202a2e8a146c0b702c2002c146810b026a042401b85830b021a0c65e855b1a3e0b9493b428d806e160c6b080b702c204240088683051a45dc3d692770fe6201c35d8c1919fa34f46ef82810c26183c513903d20be0334453854f0bd62f245d75177806e16042c18161016e042468f800b026a1a0c65e93130d3132f663a8cbc9a3f1a0c0b085450aba156c3098277106a1ae45ed85f717ce487c3394cbd8baa00ec38781b5197931d61758039076a31d42ea428d82c204247409313279a107c9088cc2816f02dc492828d24560524341800b04ee15748bb8e1f0a3e20dc01b88ef0b0600440b092d10d32448c0808a391a3e422a968c0b7124a0a3491581490d06002c13b855d22ee387c28f80370b0643b42578541174238f489188ef07de0c5c41b801114720c344a78370a1472dac6fa8a77214548ae6b480b704ee15743418ddb0baa33ac3ad870f21da002c8bb8037124a387c2c181611046512c2578ff102122e8c5d28b6b1bea29dc6b0801100122624214830d21450a366748683001602dc13b855d22ee0a34167517782161d342ea428d806e160c89180370b02160c05b8e1f04ee0a3454a874b108e1d0e7208e3f0e7f120c49c428d806e160405b8e1f124a1cfc0b0874301061ae43ad801101fe3fc41468ba3028a04fc67e8b6b1d3a0a048718b1b04b11d0e05b82770aba00dc2c1800b02c21a641869123026a00ec4a781db08ae0dda39fc16101fe02dc13b855d106e00dc33389251c3e23bc2c0801100161a0c35d873f0baa1a6404f84ab0a2614e45d18ba116d634f46ef8e3d1472051409f8f9b17f22ebc5e5854f0e862a4c557cd9d10491d0e9a08611207a17aa05bc0370b02002c341874322ee02dc35c855b0baa028c34c86830baa498c04f40b7a2ee1d0c34180370b06002c0048aaf021617542a2855d106a02dc16943fba5a217aa05bc7d50bee19cc0b0818105b203fc89180b70faa17dc33983fb02c2255c458882516fe3bac5d18cfd16d634f491540b792b62a3440f88b11dd61dfc05b8ba2955f00dc2c1912322ee002c557869924c7) (ReplayFast.packedGroup 6 0x348c2f7858d267d324e2c08c92a8f323f47858ef8a8ef0e346d6547591be166aa39c31f0f3151c66278944a8b70f9c1f788a5071148ae07e80ff1ee648ac07f945b02c2201c60e8e251832377c4a4946f907228aaa36c55523a951ae42c80451859516ea2d80ff02c248ac722546991be3572a2dc0fd01fe48aca2d5467882e3e9ca32ccdb26b9517e15784730555516e4038c231cb230646ef853f0a861434283945f28b5518e125827ea8bf201c60c8ddf24021e64429935ca8bb17b42f885ef274d516e95e8d10a8af32dc9ae544591262522a14c9a314f1508e2508542a7bf050c0368f6ea7b713bc22050a79506281c85353d38296052449953cd92ea3902915c0ff01fa1ef43df922b273724b49ae5359a37e065a99dd1e1128911c623883288c2b19dc30a8674a5ab306c405522b81fe03f460a80f701d61ee43d9922b10161c7420d8bef270a3a7403781971cee2bac731850d0a0e0a7c67e8ba716fa09fc92dc4470a8548ae60c8c2319fa2f9c72c853f0a86143428382a7053e065c13f806f088e0b4260ac7bd0f5a19e48b185ed0be217bc60a93a699b319e433a85cd02fa336260ac7bd0f5a458c2f885ed0cf2058491586fd0cea30544e48ed7217548ae3de9102a2c719e433691038b064d72625c679119a237c41a85830cda17b430d8c4aa1bb23f43e68650a14724041f78947062e224499d50778d8a008c7ac506b8ade496a188c31110113d0e376885d1a752c563df87bd1265262633986750bf63d0a4abd2770ce619d42fb86cd8b021ae21d0c3a112ae249401b8f6923421a0c58a86cd1f463d3424290650b0a2622832c675205318d493b46cd962a249434181610d9a00dc7b491a1116a40ac007838f01ca1ffc33886730b061fa441a88490baa1c3c6a0873a962b249434180371ed246840b08b15116a40a4815c00d0b0a41da814c1610d0600dc7b489250d9a2c5403491a1001e0e3c0729017260e436258ad1a11f463d3402b848516291b3649280371ed24684341816108423bb43668d6d01263c3c2559029259610ec58a502986f20e3c0848fbd87621a5c2a14b159f463d3419e82c327a926262c1833c8d9b06cc78780b917623d341e180d71ada06cc09b8f0e8c6b174c36685ce87433da401b868302c2252c1d0800f0b0a05ec9ed43a18c6a252c7b480b50d0605d47de87ad24ee1aec81486710b0635841d08f0f1dda05847b48109131212ac2a18ba319fa2dac6ef8281207a28ac9a68b1528652626084872d0962201460c8c23183633f45b58ddf05aa29dc917898887433da43418fbd0fd21eb405a816121b2201c0418c1918461cec69e8be7074140a67b48fbd0fd21eb431a80b50d0605842eb865d0a2640ac39d8eed0ba60404814502b895615045d38e6320563c3c0809116a0572ea47008ba31a7a042430888050a8a1c3c2e54fbd9ed205d431a894b016a1a0c0b090ab0cea17ec2fc85810b0620d435c8d611092211c54c8ff119622e8c5d385d519fa398c7de914b1e1e04243d3916305053ef603490d31dd918d64a58f69016a00dc341816115121fcc604800f1f8642ac5d18ba70bf234f47318e810e760e8477640b5806e1a0c1348f770c6a387c8818f6922461fcc6048583208a02d433646358c6a1a0c1348f7712962eca63ac00f02162fb25d9c6831eee3ac454c8c748c6b465434182691eee2a542898635095615045d48e0120561a0c1348f77152a144c31a84ab0a822ea4700816111a609dc84a86b5118e332c3d688068c6b1a0c1348f77152a3da47769195129648aa134c0370d0605842138bb30c6a1d4485185131f7a23bc13b891d12a620dc13482d3029241942c2906b001e352c05d82d901fe14fc5d18ba1174e377c71e8e6307de063c31c807916e541963a8868320c6172c426823d17ad09a67de8953123a09dc31a8bb30ea2428c28984270d06058413489751c8238fc24984b90a8224e45d385811cc64372134c63517661d44851842702c23ef44a9891d04ee144c01b923704d24194968cfdb059509a641b87510b0a160432f8667001e09a44bd874284d31ae405d851304d20b2c07f87a70a7e3f6c3bf8ba3175201e403689eb19fa377c7008e9d144a0a0c4058c610d7e113c4b8522b806e1a0c9b49065001e02ec0ba811d1ede051496a82ca9f7b18d45d987512146144c213868302c2448c4ab88d318ea160c83285cb212a4ef436c8e3f0596124c7de50a38d060584544912311a6160c4cf85cb212a1b6472046358c6a109c0b084ad1766428c07f8e5f1c3e00dc3418195033204ec0a49359244201a43f9800f0bf617e4822873b0b02160c2ea86b90ab220d2881ce1f18e9428e21382d928460b2a604c17b181118d65d9842702c2144c85194450596144c46c8ba91c022e9c7318ba319fa201c80a87b10f6e1c7c31a86b0a1bb174c0348eff27ea429607f82caa147253c63a5009a0120582835c6830b02440c8354bb3929e2eca835cceb19a217525d9cbb318eb00dc34181612246234c2c18c7519d640262e9809f212931d635a87d520f615a433680df20d6173a5d9cbb318e9347e4cf912298eb109c341816120c2448c3878833105e160c2e985cb212a452c76b94569767109c0b084ab0106387c28985411dfe2e9c5d480fb01de398c7008197028a3a7483088070e421c543d8841a8abb))))) (q (q (q (ReplayFast.packedGroup 6 0x147ca738a95016e23645d38e6302c2052405a810121160b6205bca0f29ce147c0a480b710463acc0b085d300d20b6c4699008816f147c50794e7152a0b647668ba71cc62e8471e80b7152605840a485850b02003c05d924700d2063c16d80e9084a027c5d986b911de19ac32f82631e120fb2923c51f1d9a2e847728ba31bbe2dac50781610292491c08082db21c601dc0358bf916324dec0f281e71a51491e2c28583084a2ecc9239108a9cf283c75981610a3e052416c94e51efa04044c054e5a82e538e2558ed2a9c30404758543f9d6650fa16dc10105b5537e66b8269236d53764c587cb14bd26364c6846b139d536e68694d991b620d29bdc2a926f60ac2847cba71c4a3c32507c51f141e3c3462d8be71cb2423c9fa94d7843214e2847c8ff0292147c7868c5b15860fb459a8be7141e423c15482b1099e032c3e28149032a4fd40c6806b1cd5535642d81e303ca345492e94d39112348aa68c54f0c15533e0dd81b915bd532e47f89428e7f20943ed87d52152154c85d91af2126160c39f54bd97d230f444e549d8aa6155c2aa861b293a42a447285d31a8e22c42c285810ce6003c35c80db0efd52762a985550c3616fc85488e5115e19b2507c14911fe283c0c693bc941f283c16c53bd9e1606529d5c94527de184a9bdc7c504ad4bee68688db27554b7611a85d4a533092c3e282aea457262c97d51ef91560e248f985eaa11f23fc7858f238292065400993f499eb03040658f230329283e3df88ff0a3e052488893bd239a308c60b8be7166a2b0c6f48195211e0ac41f78a5f002602fc020834710b611dc92e49a993523932272ca9126f6369a070c4e501c209d2506cac317c9282e3bd82749353283c41a8a0d141626a42204a0f934a283c67a4a7194e21c3273ac5710ade4a626a6ca07141235ac6798b4ba3de11020c6ce7501fe058491580fd031a2d2ca518f73297a052c0b0949f119a4b740e294cb15e223cc6a652dda8d2105c0a58a8b25ba4d744cf8cdb180e21dc2c98370a5bb515c6bd8417060e527441a808525b953361c6840ca8af12f4a2b54cb829607147318af1174e31644a388f926f952f60b0949f119a19ec54587e112662e2c3a788250f262c4c3c08dc3219d4df629f924d0a86141c2868799094234425a5ce75245603fc0c6816101fa2d2c9be93290a2252f4a64c8ff298f14fca62cba71c4a2502a5ec74b0d1a2a2c5c587e1104a2c4c9cb8581047a174a9bec161237e3be20c6ce7501fe058491580fd031a4df43a594bd26523be47318af1174e31647b9935d128a3bac4cf88ef15164822a56c8fd2959530e2a18a8b09264e5a994c74b0d1a237c9ae859b0b064ca42e554bd8a2205240c68e76a6fb03fc07e937d26b952962518542a6fb529407f8161112a39d407e94bd0276052c0a48931082e336c7d1838d19e632dc1ba836f08820c144d3937d016152f607f8161112a063473a80fd1cee140c28a8511125e105c96eccdb297a4b7420654bd882e336c1b783051cee140c28a892f1825529607f8161112a063473a80fd098252949538e770a22105c9538cdb06de39dc28a949ca54f04ec0a581491262105c66d8fa3254e0dd2a52c0ff01fa4d720c6ce7501fe058407b80fd01d601a40c68b4b112a221c042806f1a2a1304a524a0f941e1ae2a52c16126ba0f1418b8cdb0a224784a43c3ef1e933d2429f43c586ea0f146694b4ba45639d45a5818d00d203fc0b080fd0d1a174c2ea856b2206521c545862f08c5521e28a93b321b939d607f8161245603dc07e80eb294a1a3473a874d297a2e9ca438e2500d24d7488c89451292240447e8893082e336c2e98c0b1cfa35ea71ace350bd153066bd8d2ea97f3e6c567808ca97335ec206548781fe03ac07e80f7245639d4a5e8ba71cc65294a5c8c5b1df244663a6868d02c223349ae858324f652fc00785f1290a08d44499487128223fc4779118a97f1d34346800d236152f6a5285430d1a12b429f85030a22105c9ae8c0b235952ee1838834a9731d343468be71cb23be42a184ad046a52ce88185d29ceb12bc80e8e74a963078c1134e7581fe48ac07580fd01ee52940b08e7500d201ac55a94b1296623cc47c94b7905a52d64428948a96725140b054b182c2440c7c4868d2652173a73ac0ff01d603f407b922b1ce952be4428940a923141c2868d109ceb52940b094ab112621e44428e7529222512a56c7cd20cd52460b088ef11e223cca4854ab9292058273acd230f32345494681431ce952a662d8948a94b058444894a500de3a74741928ca94b058444894a5174e529e946938526b152960b088910a01528e7418eeaa93b0c14181830723d6527400754a1841e090a8f5cd7b1aba3d7420b805d1e620e3441a8441135a12d48f5549f8a2237faa4ec303060e35ec20b8d5d071e5194206549b912224faa4ccb2719322892a4bc1e305610e1e4168b5d070d470e4b09267238552565ae86b0a927095415454918fc2440c37e52fb8f96079c52f92fb0561523e16b8c9685134904144548d83c64972a45c1b9044d52262ab86368bcf2fe455a8bcb0bce1ac2a43c177290e042ca3a947ca90f19ec881948520d233aaa42c68d0ba5520e47b8940a903328452e527b8aae028c2e645e78bce49eaa3fc301167e20b2a3ec67b2206466aa3dc16111de23dc47886730cea) (ReplayFast.packedGroup 6 0xed45b58c51128a2524451883b10aa20b2701cba3174a2e9c67e8b6b169e3894a0383b50762252460188ab068a0d3443e834b2829350e08484330a1a14fc5d18ba1174e33f45b58d3d1dca389414083b50c26183c4a2824700421b1431e864123a207bc74f4c038046112c42183a2941b39645ed46e79246107c0e88d7b1ac2300c679915483e71444701810924661ef40ad9171048e09240f9831b25de1b9a0f9d23302121ef40ad91710496092450681f31a860a0c5908b251c7a354c1f7890d13bd350e3de81090d821b146a1523382121ef40ad91710496092418c929f141a2e8c5d08ba919fa3b9470082830562200c36081f29c07056c3de944f056107ce0ad87bd02120a5c91983ef121a07cc17886e7a56e0ed20f9c799105a106c0f986e71b56200c7019448a46704245b68b7119fa2dac700828310061b9c10b9232aae317643074a0d86fe55bc50683e6aadf176c483864ea10b0bb42a1908506a14a7e24a929eaadb0c6c5525569850655a4140556b90ce3c72ab4c2591c222c640e08b78a58f2e8c60c85431016124c96352b796ce2dac5938e01174614fc95b8542a56b267c41a8dc313464ad46ce90131ac2364446481090a0620dc72e853f17462e9c5d48cfd16d634f47128e0105060a041d886130c1e25244a288070d8a1d8445588550dc634ea24dc07109361a72ab3c8ab20fd4ad6281883711922a0c7bc88cf1b22135c6e28d85088238fc08484430e1e39743a58d6b0eb64ad2ab2d17b1a21558e2cb805900ca334aaafcdaf0d1214c40b78674aaa3125c68852b58a7e2e8c5d28ba716d634f47bd8e25076a0ec44a489451b7621ec452882d1a462cfc5e782ff0006005c2a5860d0b6218ec2f548c99a1a23244cf94d8919323242818161150655445038a092ab632c427392b52aa7555c2a05551950639044648a8313c237147bc81fd0f261cf4aa8873891932a0c46495531c8146368c6840ca4631cac9e048c9aaa61c3c0b08a83119248c45038a092ac52326387816115062324504955f1d112326541870f02c2232450395639ad632c427395610a862e9c5d48e251c02251c40488ef1f69558644a92b491932a0c38781611192557e6eb88ef0f5a3764aaec7d71ad5394e1768e529cab0c6424d8e55225148c67bc955d1bad2b261be80f1048e2b24592827c9ca7129c9188e5306b10f8e1f183d707c20eb48e88b3316cd557637c81fcaab72a0c7205553933e536aaa8cdc315063904395955102c2554caacc5432aaf225474155538df255546799552aaab370c5418a091b1a36647065553950639b2aa8ca83092639b23a9c6b70d6a1d4a6eccdd91011553e10e82b0a80b06e410b8b7d280a0aaa940c7e5250113ee22d84faaa9b118422d8f78aa9714ec24c9274aa9353ec5d15547915e24daaa2c67b0c6d550e19f8cd2aa8321bc669553f861a334aa9ec86d0b2d54ee4a38dfd9bfa1502a9ccf4d06c21052a9bc849007554d624c92e0aa674d2407c8e9ca69306540cc803f269154c647b9504aa5f2cd45f38143032e0104158552d80f23452a95c6fd0ce6161451e9520a77b052c47e93bca5ef273c4e6888525ed54a63b2827caa4f22bc4715525828601ac0c85523832a066403b9384aa4319e40bb86612a3f5224007551d91220214927551b850254666aa83b4aa1b3644465950caa2f0e2ca8acb5d1059544e00c86129e5b281c5bf8a790ed61ddc4cf89a31ef211044ba8f2d09d554460188636aa1f3fac53c413380120034099550d996e20d261bcc3714554e0671f93811c994de639e9378aa173a6c35c43d3906220bc1e9550997de540aa83c7992a0b21e44a35503928a252444291e0aa031c4c3dc8808a9ff1ecc40354fd91de1032a7dccfd05054ce60348759267153e611a8376a9ef04ec0a58f16a9eb23c469154f38ec62882a78c0fb00f2064aa77c68129db16042e947918f0a1e4435c54eb88221ae2a74c949246a493443e8d22a9cf224c74188d8a9c327b452c52f98ae24be2013c2ef0a96009aa09c10125d14ece98982d8a6f71b0c2a751878d0e3fcc1d350fd886e0c64a2d4ab1a532461c87e87cb055e0ac412386e70de62ac28c3d29921fa1f2c8c342f3894e0bcc1ac501b831a03ec74a40b78a3e48dc05b4d379ac221cc80d40b79a6e02dc784808505b134de0a4818d1a6e06528b2cbbd22c947be06791eea1fb43f45f752d38a921832923c2eb06dd468e2518538a2cb2fbc3929412849f093c3b28d15228b152c3054f098292065c69bce63174e147c29f4cf58ece2972655cbe9187a2262651cd1516b52eee54a94de976735d4580c015297d02de0a480b7031a4b4a05bd1a3016d0b6ea708160816f283c75980b705b62a543a5890f0f9a147c0a48b0100d2174c2b593b30ca12c0648787cd0a3e05240cb8b0115d2124c8b24ac1a28a393216dca0f1d660b6c05b890f0f9a058428f81491766419c32885dd0bb215ac8d68ecd15822e845d38ee51bd2398c5dd8d63032d2eee48787cd141e147c0a48a9319562c0403b85191d292ece48787cd141e058428f814917ca2f845f38b35158639646518197032a0ac41f7929122b603ec077804124b90b6e05b890f0f9a283c0b0851f05b6020c16c42db82924fd469b8ae919ea3b9471e8ef5055e0ac480283ef20ce1944267831d0bb21bcc5dd40b7941e)) (q (ReplayFast.packedGroup 6 0x2b222bdc5d51ada02ec0348b330af6486c38a8b1116db4ddc64d4b11966628ac5138b1116da25c462e8f9b1c92078c0aa824b154a2cc41554b6d894e0bb40dc8351169a33f45b5827f075a0dfc2f14b1186362dcc55a89f30d6115ee9068893096220143c38c1d1a2a389424dd1e112810c8e187867f0cea19cc2c085ed0bde17c435c8d6d0d963542187d04f073e19fc0b0813b02de473c0b8816b1bb604842ab8db90b9e45f4387856b0b0619a433091630c6e46a40fe86cb05661ae43ad8511064615ec24d803b05d6212c187449b8aae45f46dc86cb0d7214443ad91a903fa05842e7856b0e1e00440da81db22e6110c41b921b09361efc64d8a2b144e2c443ef827f0492280c643870508722fe443e80711ca92c465908b251dca38f46a98a39248647845b98f671a2a0a6403881868af70044414889f11ea0dfc41a8a3910962db45b88e3d007633f45b58e01189e06d413f83ad100a25041a58b1086471444008857b03b60c8c01d889f1577212c41a457b88760c2425e95428647486c3dc87bf1ffe2e8c5d08cfd1bbe3b9471e8a2b064637bc3ef81b91ecd0c8e5138a2b064625b42f14323849228ac51385e3140606ec4b48c870e0a10e447d8323092e3322187c1610aae0044187844324361ee43df85111576465c62d8c9b145615ec513519796d2126c12a83b49577546c07891971456326c64c849b157635d28cbd51b01e2465c1548f6703ca078c5b68b6b27e5465e5968b3119fa09fc3638d750a5201c4ab651738aae173c2c18835113e45f46dc86cb0d721d6c8d481fd05661c3c00881b5006a076c21d844308ae0cfc669921b0f721efc24d8c5b193628ac513857b04fe33f45d18ffe9ecf0aa40f281e30a524cbc68a896923c20fb22bdc1610492178c5018969190e15ec7b3870489372ca416a827f053208ac24d8228a2c34ddc611504f8cfe413c8cb9173239e04842ab917d22c145ce33f904f232e19c42c2858123b62c4c8b951978bda186c67585d4a2e719cc31b85532151413e33f8ddb012635b48e791db0be219c42c085bf22c1395e33f812123b618848e7904e977b091c13d478783c6395a187c30f03b600ea28dcba3174a2e9c5b58b4f1c4a0eb48cb894087c7040c8b9435596660eb41aa827f16422c947728e2512820f74a7543558372146c62c8b5312820f8c1a9821f06a9146e0dc8e01157620149f9851b0f0d2b265b38b6b164e3804628827f100a250438a878707ca2b22599c2ef020654649174ac9964e2ccc700827f28be501440245e3849650e22bdc16111f623fc2ab801123c21e645e78bbd191231842bd94ed2196280c2f184d304fe2b245928d1516e6078c0388aa4a9db1d6c3568cb112e217342218581061e1ae436b803aa9d70f6c1574b11853a0a7c14c8b111471401e6d58c6499930a7414f829907de2c461158b1116e12c566d58c8c8f0f088c10b8221036e0ab497e8b5116611dd65bc89950e090e7e33f8cc9073e1e1c2f694eb0c6e155c2aa8775153b41ec33985850b061ddc0078835116a039a3bac7870bda0e7c33f94eb0c6e15542ab8cc9015206cc58a82dd02c222bc2cd91d51a8e401c4728835085a2a742de82411e2e55043ba954d062953ae054867f23b616148af4787815219fc39d87870aa653b435c4787815219fc2ea439f873e1cec054867f0c5e175230cc5530c321ae42c0867087eb154c30c94ea873f3324054867f0bda1dac3b887870ce63c5c2c2858323b606cc58a81610c5e22bc472884b0baa090411c803b001e039c1fa842d073e334c21f833e999302a433f91cf0aae173c8e780a90cfe332439d8db8999316048e781210aae19fc3308637162605840fe816f235205c433480a90cd6312c008813b0eb633229fdd0991bde09245018c8716f225a43824cc9a7a23ffc5d18ddf144e332447f88a111f6567a664cfff1746377c5158ba71c4a2e8471e851112820fb443c89c106fe4fecacf4c6d9a461e645f78c6d1991567e67e8ddf14564904513839712c6348c3cc81671912071c501959d89a609fa9fdc51f0f7e23fc9fd88049f7751743384b1582c219fc0548eed08321444211935d119a14fc2c19007174e310c4498e25128223bc47f861520f63eea04dc7bd01363414054808f239e36ec62d8e590a7e140c2888419071e2c547a6559b8f5a1ef48ea8d0eab3328241425597850a278aacacd5d14f1564e43d8d22a6d336ec2c29368ab2323f466f558f86ee0dd41838cdb2b1b232c41a558b912a37faac4c8fd2b05561e47f9582ab0b108c0d955838a2a337a803d00727a2160c2aa8834ab030c7418c899aaaff2574720557d913e20d2abdc4951b5555e672c92d6aaef1ac438e8800aaeb23fc6ec557393c64ad653792b4a89f22ac1be85e8a82b27ac3bf50fb876a43ec30952b78fe248ce35c8fad9506424a701c4af13c92d2e4f48b4a87470d2c22283a29a8704246a18283164a33f47458d531c4a2e8c309860f076a0ec44a289490a7e150c42188ab088a132442a850d1f59350e0848e03086e14346a1853f17462e9c67e8b6b1a7a389414083b50762184c30789450496091c4528843273217ac5e791e09c0704247018bdb1a7a2ca45b48c51280e0ed41d889451292112c452883d10aa3eb2701c1090c26183c36280231c0614fc2a18507088e36ac97a84ab1806) (ReplayFast.packedGroup 6 0x1e9620d917b12911dae7768d0502c2077433f81271622108c72b8511239e0c141bb8493098215044488e828dab412470342c3a20a1b5c0ee867f02c20b0c36a86730cea17c471d8e570ed62b6c20e83df00ca476a3b5c8ff0ed61ec43db8ff1174e2ea47128e01246a251c91391348dab07740b781710f7e1daa161c1dd0e5605843d682c32aea05c2161c7ad03ba1cac36b867f0daa1dac56d841d23b60cbc7d3812505c60b0a3b5c72b19ed1b560ee81610f5a202460e8bc50dae19fc03481a71c7602442f886710ad61c042d885b70b2e151444888710c6e1dac6ea91a903fa1e9454d86d51c8144d68bd841aa20b484477650f3892639ca85cc8ad1011413e23089849ecf12dc679853709d5395e09395849c0b18dc01c83709bdb2a5c7b94c0f82c253147f846d7981e37b40ee86d71dd937b66078ce8994f1efc1884c8588460dda607c16111de0b347ff853f0a2a24ca5b8c6c705052c460b8841903652b263f081dd0cfe05844a08161112235ac5458825162628ac6e1957e93fb0cac4fccab7105927761ab8359063a112c010947e8f9f303c3e748bb84962b7a3c3d30f18b51d0ea6292128daf1cac7d481608d9725d48ea466798b612bc7fc445fa98a5162029c05300b23c5a1fac97511910e7e20e8370841308245894323a7062512138c637115e212441a42099e7205820eec67f02c20e7c104827103ba16142c085830cd6199c8ed845f0dae2c4c8d483f50baa22bc19182b3196220d456d82e30ee21dbc4258937085a334c67989d913ba149c6eb442d867e121424582c887eb0fd43b8878686471d0c365816103ba160433f820904e216148ed845f0dae2c4c8d4866b0366160c477839f115e4d746a388350e1e0acc65888370eb612ac868842d28b224cc5d191770f6e377c0788323144d1d0e0ee85810cfe0824138858523b6117c36b8b13235219ac0d986670b060e7c35d86b90ee212ac3a147878aae155400788351176039a3a1c1bb0e4205849ae82e3085a51641fe8ba5059237d40f0822a8daf18dc2de8d468d974bec0ee457b895651646fb822e88bf0e7c0558161206e08221e3c2cd28b10ee644984b11bda2502191cbef18c6106c5ac89f113da3e3443e838b128231445b58ddf075a28ac2268970861f22a450141dd84e219fc18791cf03ba18d485f86cb22090c3e6ed914283bb09c4104839f0cfe058478b90a924ee15ec35c876b0eee1f9c18780ab0b9e174c2ab85550eaa166c1718125036622bc211893711ca0c8c6c2829103ba117c25e9540864710ec25b83152a810c3e33f830f23b6024c8af430f86460584138867f1e2e42a42bd86b90fce1ddc3b5839f24ee082431b85570aaa22bc2cd893710de0c3c88281b3077212ac1e343b983c2019c00780e7085a0ee21e3c1610a3e3aac11581b505c610b41e38290861f09c433f8f170af61ae43f392770ed60c8c1cf85d300d20c3c0f3820904e219fc31b85550b36147c1cf84ab073e3aac116430f8cfe174c6b680bb00d208241388f170af61ae43b586370aaa166c0b087e7115e24dc42992770a3e0c3c854432384e219fc78b857b0d721f9c3bb927721521eb41cf870f275a1c8438a85cb0ba6155403480931ada476c07388b5064515ee10488af0af5199643e90f28c3325040b0457b841219fc1388f170df2172c2aa859b02c21fb449b885324ee147c2e98d6d017602ac03490a90dc20c3e1cf87ad11de0c3c19184ab0a821c8470243238412166c05d839f064612ac104859b0a3e23bc52e8e71194d0c8e0b0893710a6147c47784ab22fe147c0b0857b03ca0c641a8835711123e347b982ef06460554975457b82c215ec30c8f8d11120bca30cc57b086a05847b993a9111219944fc882d17d2319c4cd86188ccb474c3588619a5fe55e4653457b82c24d2c7b9857b13f627f420d8bef0f32222485c457ba7522df4688888917de27e43cc432382c2472c68a8ab51052222435890b913de3dca187c51f275a224c25889410f0e316c6278c5305aa2d546f48a77045e0d6452e89d100421b1c42091ca84e3082433f85ed0bde19942f8865f1ada173c6a886350aae155464286b884130e7c33f904f061e08242f785f104e20c8c6b686751aa218d489a420984120c3c33f86710b0a16048ed86370aae15541aac553153a1ae2191c58523b6160c2c0867f0bda17bc2f886b9106a157c6b6800f10961754368803a84e317c46b689c884130c3c827839f0cfe058419187ad0ed618642bd85d50b9602ac2c085830cba07f435c86d50412483c1388a9b0e8509c61cf867f1621082633f830f06461dac30c839f209e15ec2ea80ab0b96160c72b865d26ba160435c86d50dae1aec0fe91a91ada02ec04987ad041248a41aa827107320e7441a883710962b24588d20d09624342564c37916662b24588844116e2332627f846496e3110c24990d10a861c545d18ba11bbe3b945158a2712e231747cd8e4903c6092c4fb82ad0a1a38da588c467134614ac248849321a2150c38a8ba316d6377c1d68a2b144e0bb44b88c5d1c9227dc71b4ac987e6485a138c0e704e2138421f833d082915ee3b586f9056632c21aac161209e0e7c33f830f06461dac30c87ad1cae15ac2c085830cba07f491486b90d761b2c2ea8d6d017615ec414883711120bc441a88b501ce09141388355098e))) (q (q (ReplayFast.packedGroup 6 0x2c4c3c9881b101e1c3431c89a511221816397924a86c30584aa285ed0cc6250444888771ad6275c412420b83b2124c1618ce903b6145436b81dd0cfe082c30286750bde17c43d690a9102e204c71d854117422e9c6f48e251582058420e836111fe4bfc4c3894110ee224441a897b1c81082e0ec8493058633a40ed851502c2082c20e83a5a11e1502105c20b058619fc1d285910b1a476c58981b314fe55121d2c20b0cfe1b5c16181dd074a20d432a86d50ce62b0631181b28cab1f6c2cb805900ca212c1b843a58dae077433f88310bde19cc3ed880f0b2e5514004805900ca460c093420b83b2076c16186d703ba19fc0b086551c76082c72b8831106617bc1d286730ce223fc85487db083a15842cb8065230519562a281d909260b0c67481db0a2a058416e86d703ba19fc00685f1022a1c0433890a90fb6205c409856b0db2165c4388e4111221cbc56081b300d21952560c1611122107447f8c0e841719fc36b896505ba33a471d855f0c0a19d430e90a90fb606cc2b08361001e019c240820a92cb17b43ea8672874b076424982c319d2076c28a81611ad21b5c0ee867f106220cc2f786730ce242a43ea87db0ac2165c006805900ca09bc72b9183083a15045d38d0d116222d47128367928213fc4488f6683b305840ed82c319d2145433f836712ca14fc5d38e25074a07647868ada83b335a416e86d70cfe04848ed81ab06ea0ddc032884f10a20c2c302867503b2188485488130dbd25961b382c319d2076c28a816105ba1b5c0ee867f00d2069c71d80910daa17c485487db101e205c40986712a8a15ac2cb85450db221c471f8e0311221cbc32ac5b51ce22f1a1d2c367058633a40ed851502c2077433f853f174237a41d28ac90caa2b6c47f896511222b02564c6d70cfe1c0433986751fa2003a560c7ad102e204c56046558cfe395c16e8ce90dae476c0d5865506ea20d403285ef0c0925960b081db058633a428a94c68cab16441bb83370cea019c18a87db0876082a1d2c67f02420e9456d44e3910e564a1d2c1db02c223fc161958319d10d9e1618ce903b614540b0813b02e206740d188ff1ffe2e8471e83ef062e0dd20edc2c305ba33a436b81dd0cfe1f8436a83a506ce473c0b881a312ca076c33685ef09c648fc36b88350caa2c4c3c9891b903e301a32ac1611236361a271c5ed02c21f8438788231ad622442579387174a29dc4e789871a5e343c2718531090a0dd20edc96506ce066c0b58171239e0b0c3f086d51ad20b740ee86610caa158c18681db007519564b283670346066c0b891cf05861f8436a8ce90dae19fc5648b6d0ca92b2633f863700720dda4b2c2c319d20d9c0b885110346066c0b591cf0fc21b541d286d703ba19fc249853917462e946ef8a770ace19544b286610c6e00e4564858d22112b262cb896790ea0dc24b2c4930fc21b5c0ee867f02c219b42f685ef11ca2a1c6c3870f1ad622444e789871a5e343c23e8a092abd1dae24082068cab1f845898793103e301c513883513d617bc848866c8acf20bc186910886cf0b0c3f086d70cfe19cc31182c30fc21c0433f86d70ce617bc89685ed0abe35a436a83a502c20b7467481dd15b614443b5800f00220d9c4b382eb061a0c2441a885310e2163458988e5150e1954687872f095e4e1c5048ba317422e942208b6b1bea29dc2339243075a159c678837f00e62ad49f989651059259e6b482dd0076218c41a81db905e165c66986b3067e10ec0ed43678fc21c04007867f03661b5c33985ef225a17b42af81dd02c20d9c01d845703b61acc3c686d10b2e361c417891b91ca2a1a3b5c67f05861f8436a8adb0dae19cc2f7912d0bda35a41d2816105ba33a40ee803d0b22163c41a86b9106e1aec7ff88db10962e8c5d28ba72ac633f45b58ddf1bea38942499243159223ec8f08d150206491438c891a8e031b5c33f816524151b5636b867f033a482c71d43a58846049c1618d6905ba33a436b81dd0cfe058456d8e570a2204ec8e78011060a0ddc24986d50e5e3b341d28ba1174a3b9453b91d1055e0ac467889671f911b563f08a8b1ee633cc9ae88cd133e433c50a8d0e874b124c0b088910e5e3b345d18ba5174e377c53b8e25139e1bb44a088f511f63dcc6ac8f3318d90b0e36b81dd0cfe0584161876b0e561c04093842318720b8c6708adb1cae14448e78165060a1b543d68377092615045d38e251b8212dc6798ea31b5a4d741d284df133e2a02670c1dd0dae19fc034819d1c7617c433986710f5a1fb42b588092352307431b8bc50a8a16c261cc6d70cfe483c6708a7f8be238ea380c1dd0ed61cac16181610dae19fc380904905c605bc89a8891110e29fc61c880b020630646118c1d1c1e2dac72c8e250a0a142c2a1894507460f6c1d651359c96058253fc8c9150625e44bb929d14fd4126380876b03ba3c3c288872b1cb933de7129150866b2a0c8dd8a05141220d4220858d066930d64bb88c88e0305843b582c30dae077433f8171186a0b8c0928adb1c7602442f8919b0ce61c043d687e723521ae42cb92310c6e20cc41788910db223944644c35883a1b5c33f920f0fe614bc2f88c351c76476c56d476b82c21b5c0ee867f1a0a3bb43b58cf715b605c420e91db022a0cbc83988b51f4533de7ff8ba71752389470093a322a2202c403871d0f66) (ReplayFast.packedGroup 6 0x23ec17f894318a2316c5b593f302aa01cc0f18575064a0142382c1091c96202c72e92c7110e308c67e8b6b1a7a39641418281076a184c2a18023099611a41d143679a864a720ebcac91506075c4bc897512ee47541328d2f1a1e35f494e8a05140e282429888350d720d9c382426592ee25d44bc8dc3133e268c35c9013106a22cc518844104ca1dfa243d1d51a5e343c6be8a05140e282429888350d72121c4be41d79506075c3ce8bf109e255844a48c5b1cb211e46b24bf19592075c3ce8c0f150628245f84c399f4a1822607ca831a1e3de4477901313c23904249870f0e7a5554ab08d088f3b2a0c6e189a30d72404c6c28a071ef1075e541879d1582303c4cf89a31b0a11047bc81d7140a20d4424884b0dbe27642324c0f95061e745608bf1aac239043878e4a96db2a0c6eb8f791b8a2782564ca8302ca1eb43f987ed0fce1ae44bb8d43202629b4aad870f19624f04ab08ac189e24642536ca8314da268c4d7cd851ef11b5e038815503c60c6c0c3467f83720a0a30cc7ed22f1163e3d68674856f555ca2c41f1984607762498ff882cb07740b081f102ca1b5c33f82b702de26bc776872b112a163c98b88088b1f1eb433a856b0b6e4c3c5e342b7958207c40b2858f0022077425084ab092a2db430c8ac929fe4e8c38e8bef16fa092415b4b6da85a0592564c1f10c32202a560c1dd02c255640b2497d8b1a1c32382c58d10ed1c064bc88c88c0b1fb44be458fa39e1b5c33f86050e022b243398675106e17b42c786b90d76186446d816103e205940ee8895229e202c96c87111dda53fc5f78c631292314462d8ddf1cb228ac2a184a112e11c060f887ad0c32201a331c7ed0fce4e94464461982ca05846e881dc8c0b05840f8816503ba225400787010bcf1eb471481608b6b49b440441f183e235a21f1c02b001d07c616e867f0dae07c41f1878d21524efa1f1c1dd02ca12ac044816107c651645d28df514fe22545a7835706b22e9c7128ba11dca2e8c67e861919d216d428a92030c0a0cc494c801d017a01242f3460587c605840b29459174e38940ee88950b6a480c67484ab01122e946fa8a7f14ee2d3c5d08de91746377c30c867f0dae07c44b286630c0a35ac3824a7f8e4a06ec117470582c207740b288952406145404484ab06ae0c5c1ac86d717de1c143d68a7f14be11dc43291d294ff12ac1ab831706b223fc47b8d2305e60bc4420841914463e9c7d1934b071a119c299470583ba05840b288952406022436b867f0e0219cc33a85ef0abe250447f88f728f6348c35c883705e60bc44208ac908322c44511802b1f464d2c36f838d08ce4dfa2dacce902ca077404484ab02c222541f19459174a2d3c1ab8359174e389453b8f7b1bea2e8c6ef8cfd0c3219fc36b81f1225a15ac4a087050f561cbc88d89d10b6a49148e147ab8fc22a2c783470590c2092c5138a2b240209fc4fb844f10821c1489f8c4912251866674816503ba0b742b9c4ab0112516438c81e71bf1121638c909683e30f8c0b081dd02ca225409d816f239e05c40d18fff00222e8c5d08ba71bbe3b9471286d50c3223fc53f86af03e212141248247156a32348784485890a1eaa0f8c075063607c42b98aa494ff05840b8816503ba22541f1816f239e068c7ff8ba3174e389430c88fb11fe1b545d28df51bbe004453f8247049609245158a270bc64fec39284ab26e129fe0b8816102ca077444a83e3027605bc0d18fff17462e845d38e250c3223fc7728ddf055e37bc5158a270d8e1d7c3e746d591ea25021f1c16503ba0b7404484ab07c6058444a8f7301e2040c7fc854318fa2e946fa8b4f06b20d5c17682f10daa1cbc117822d19de06ec0268f528dab3dcc0b281dd05ba02240b0889509561e4c33f86d70daa150c5d28b4f06b20bc4176835717423b941f18ff918b6250468688db106a214c08180f112ca2a446b58ce91e0e361c3d688ff0a2a23c48e88d2300922b9c0ae46d582ca077416e808909560f8c0b088950276473c0b881a300223dcc078853917422e9471e8b4f06b24bf417888f514710f8e7b9816502c2077444a83e30276473c0b881a300220b7425580890a722e8c5d08ba516d638f45a790f507620d5c1eb8a3887c70b7433f86d712ca05940b081dd07c61b5467443e382ca077404484ab02c21e4c44a867f1ad62a446748d87104a343446d85150f5a0f8c87a8b61106a5164176885317462e845d28ba716d63b945a78e25076247441ab8941114a031c0248c2c8dab022425588950e5e5164729857b17462e940db8cfd1bea08b489481e327b1198e0b086d702ca077444a80e9024e04848e782dd035602242b346559a1a41ca2b3c4ab28b22e8c5d28ba716d62d3c71283b106ae25041bc831707ae3e8a242c6ef055d0d9e242848d1a5d0d867418ecc85870bfc1d6420ba65e076e92e83e683b3078c11641a382de14440b8416b9e4227920b2c6d703ba19fc0b082c319d20b746b481db0a2a0764249820b0276473c0b2817102d6066c0ce81a30ace23fc3b5854117462e845d28ba71bbe3b9471e8a771c4a4a641f783ed062e0de41b0866106ce16341b88b13007218da1b3c8350b2e1adc1378e0502c214542498541174e389447f879311620d9c466436186c220d42f78bf1101e19b21b0c31702c223fc249865517e2186c1b0465582c2)) (q (ReplayFast.packedGroup 6 0x34f46ef82d51cb22f14117822d17e2384c78f8853134231746318c65172a059c2ed860f0c12006c87480f30a7a289c26681e897e3152444785b88e1737f4027870a92fb23bc4808777871e3d323a4c8ff12f9026e545874f123d013e3bb80a9009e22546fe808f05ba3bb40ce8bf1035e394c1c78749181e2fec62c8e010136201a3a4ca830e9225d44bc8d5d1af63d325c0cc0f1701394e77687770152013c44a949e9c1f176c3064e05912a1b5492692af11f61e626fec23d0eed37e63d68e728eef1ddc7764dd18a2639ca3fcc40d00ba267c19e47778ff21ddc16e8dd10f7a37e428a90f29bf31fe4142877705ba013c7b48dd10f7a124c75888071832377c6fc90f30a06448c4cf8a7913d6285451093792afd37e667c8e729ba3013c36e8eed1acb3da454a47778eee0b72189cdad10960c4a670c4e10819321647e953a98fb37f44a447778ff231f4642811302460a142498eed17e228246708a09150613bc28185111aaa0e34275877704dd321663e87f9190a3bb26aac73d1bad0e9628983a499df0b342a04c85850a124c9088a09190a33862a08ba91c0236445418705133e566c4034c8594122a0c27785030a2210641c68dad109647c43824c7d8ff2013c14284c70926150c5d18ba71752377c7128e0118db201c5b7ca75249a25244a28a2710fa293c3af8ac994061e646444a75a40225123fcc04f1dda0b7438592110ff22a0c5648b6f17f6316c62c8e591c0214fc2a194ff1016201c283850d09421afc53a4bfb96de2524926889510fa4df46918ba917f6380440588070d7e1ee43994ac99dda1c2c16e804f24221fe45418c0f112a2b244a288f311ea1a149b4913116212b266288c5b18b2377c72c8e011456289c29f854329fe2b244054c0f9c9625246288c5b18b2377c72c8e011456289c29f854329fe2b2640386bf13ea14342508a758f722b7a3fcc2dd0e163bb402792110ff229d46078e4d1c7e267c5644c0f98fa2dba5c0c7bd100e47346118c1d11f23964712937c92a321f44a84b6f9456326c64b8e591c4a4df443e89489593227c1474a758e1e3cfc3a8495191f2251a3fcceed0e160b7402792110e9225dc4ba89791d361ae450387f9123f1cf472647f98e1e1d444e988952b360c444778d0f14f21f9c4808d7a8f4f23bc687474993c21cf64cf87048e170b74776804f1ed21b743de82dd1dda013c7b488071846396460c8ddf1d62448c515895d13c23bac4cf46dd884e1a2c7bb45fd9246247c49c43c387863e8a1e5c51102b60ac2107ca831ef106b69828a88834b0a0c13f80bf04b105ae7778daa809f3c442118d05098205ac030804f1dd9018654a869f1a35013e68284c1084605ac1ba804f0d661d2403085fd13ca1b7484094a080c313041e58374809f3414260842302d60dd41bb83050606013c0d283330f7a0c1c0ef8061048606b438793791006308c60e8c17166a2f846f4820f07970cdc891420f8f7a0c0c183830502c2003c10785fd0e162a3c3d383ca8e170c0c18389e1130a3ac22fec87322450f2e3de895115121fe41e58edf1eba0e3c5c0844087974f7455982452829083e2eb85fd106a21cc66d815b1d62193c4c2890f16dd0186030848b041e1c2c39e89e51c9a2614547404f9a0a13040b583330f7a05842118377060a46e468d8515151e201c3d38c191846307460b8ddf166a39645f08de90a7a289c4f783cf036604ec4da90c70562243c9bc81e108da3e1432882430dea013c9c8940e8667108c1bb8305239e1a2c1e781b282d7130468284231592303c0b5811302463bb416e8bf1033606b41ba800f18da130418b833300c2019419b8c4904860ddc18383030796503c41a91d508821ad436e8675142609bc4f28a75072931b6288870f1cb905ae6078ac909823414211837506ee0c5c183816b106a227c16e8eed18da06cc62486851ffe2ea4700880b100e4e8c38e87b317de138ca4f4c7d92ba38fa624c51102b63122636c5110276473c624c901290d05ae2118d0509820dd41bb8cdd10de2fc44cf8ac9189206cc16e8eed02d62a0c5048e4d1a1e3dcc9bc87510d421f9a0b5cfff17462ea46ef8e0110161c3c0b54c49981e108c68284c106ea0c5c564813b1d92473c288890107de38f45d08ffe981f130468284231d592fc688282dc9593130468284231d5a108c68284c105ba44148a389b5001e0e3c5648d7b1a163d32564c30315912e0627080e6959313046828c8494df151c39281bb170125f647788fd14323e8a382cd912b190d9e7bc88b111cd075e0eb8ac9150605941b38a6f12fa4f34382873911de429c4a28dd718b6140c72d497d83ae29bc418816515920d9c3428a831b86268c4be8a6b140e28246658cb10d7211049c08cd1146f115c51b86de92fb059456481d706ce29bc41892b51346370c5418b7f135e23bc4998109128a4b1c4be8c5b16d634f45f882831cb20ed4871861328b2150c29f8469180529be0b28ac903ae0d9c3428a8323aa29cc3828dc3134629bc95a89af1a8622cc90749afa02626ba382ca831a1e281c98a4367950625e44ba897723aa29cc94e8d4304ca121c6878a071961075e564816503ae1c144bc897506ce29ce8ea8a831a5e32a4539470583ae2a0c0b28bf10e561c125f8cd431dd925f667e92c68aeb438c6aa940680a336ac71b882d166e) (q (ReplayFast.packedGroup 6 0x46fa9fbc143027a34529f9cc1d27b33894a2253c590fa520a9dfc6790cdd4ee62f886369f7719e48cd800f02fa3eea9dbc0970b0a19e42e953b1a36a4d7206ecfa701ba10329d6c5530c6d4ea685f90a8a72f23f47858dfca7230404927521d810e48740cc5387800e2ad468a8ae3105a478447c815ea6ff03f4927537d82e60e3c20552c181d64b029bbc0c707614d3e01280f907693d1e67e8d3d1bbe0a0c30992411456113c7a35121a2424d3a9b8c195283646729b4cdab2aed2aae0648aaaa663316c4a25327a216066298bc9a30fd6375a98ac0ff21af23fc4a28c5118b6316469e8be71c02184c0cc81951016201c00c86bd0f6e435a983c7bb029a3dba844c5f901ce42243bf52eb8c1e177474e912f1a214b7e7cd8acea5b30dfc50152d18f7623f472247478aa61d1c2ea52afa78a28aa942caeb1cc62bc469e8c1d18b2183c403880b2a061d74936c7130e3e2fba914c58310ed48862ec85dd1a25485e2ea86590ba1485647788ff16fd48364a28fcf18b537866f08a2a9947328c1c543fb87f64d32905c5eb24070bfc59c8bcaa3fb224c8fe4f799ef222c450e51f191fe39128f6d40705020a0c12594cea3cb0c5ca7e51e3a3c622bc7a651d7a152470e3408824a36b24b405b8930a333343c10791978fce4e928c8c22b045e01040fc43a98752184a8bfc37b0a0a0fb28bcc9751c7d45de18e888106ad45ce2ed860ea2bf15c403a81869e2b3c543e487c317dd450e2509142a28f10844ad89230f7624928a1c54305da4082882d011074d43760b081b9027204242518f61aa92150a09cd0dd220a33a486e91051ec204e436e84270d3e46e43678d690946147c3e6815b121e10cc29e8ba1174a3b9477a8de91bea0f2c157929914be078c0f3824722853d8634f84270e96234c7b09008a28719442b7899b23a6319c3929245000d44163678139220a450c86e8139220a144436784a3084e24f4a1291b8a2871444251872b1c19441636790dd0dba04e478784a302c2109c882893d237244fe289911b8f7639ca882c72b094610d421981b9101630646118cfd05aa0a0c13f822f045649140798073000e2fe45818b1903f21abc12c50dda1ba1b3c882816101fe358c25180aca20b441436790dd1ac604e42518f4f20e2335a882d0dd059d43d65d48e01174e398c0b087210e2a1cac600814d205a065c07d80ef00d63a7420d90f38f5e201a86ec6cf094604e40b08543174e2ea47318e011016201c39087150e5630047af902d0f5e01dc03580ef1a2530068db826984d21092367cc010d9e0b625ddcdc325011b3e60081390d9e1284385816101fe150c5d38e63205a2eec169808727e9300636794230e161b3c600813902c23ac45d38e632836021c0cb919d175238045d18ddf1016201c388871d1e66106a600c1610e1604e436780b5029a300475850d7a33a106a600c4a10a862e8c5d38ba91bbe398c7009097100e202c60087b50e66409635f8a2a9f3b02dc16746cf8e1604e42218161084a130436780b70a26448c7ce8e4d10e60dd403492d0a0370dbc1bb848d20493e7622181390d9e144c3878e5d0e9d1b3e26081e9a2463ac44cf8e4d0d9e278209cc4431d4e04e40f48cd71be23acc34f90dd1f3a448c7588cdb1e8a406c3a784c11c7e0dd404f90d6a0370214251814b086a110c0b0840d143e140c3e6853d17462e845d38ddf1dca398c9fb8191207a406a86ec1e908863e744d050c79dbe11024d0cbb11d4e4b8c2d1912302e6336c007840d060a0e344d04f9d929a37c20f4c1e9027237c475980871d4e43fc0b084a101660b3c77c8dfb2845388ea0f8fa68273431c7ce813902c2021c75884a111da150c05692d917462ea407f8ddf1c02289c40389eb1c460b2a863cf9d1d4e46dc46989171d621284476854317462ea46ef8e01144e201c4f587ad0f762dfa7cecdf1129a3e72805c4c129f13e7675391231d62336c476840d1e8b0e341df89a199e60dba476c4430a0635ec5d887bf100e30646118ddf1cb24af429e48e99d4e0e341c783bf19e63e7209ccea708861b7438581e91342128c6f8893d0e56202460c8c231bbe39644a68eb1224614f45138cdb0a0627ac8058f44826b04d400581388a6f23b441888e88a6b14d421f8536a17b52740b050a78cf254aa272c97909c93afe5418ebe994b1f1c65243c39d4e0f0a842c4a12109425ea78944688c71a342314d2b8cf634aa840c67b264d41ce54191d6835b06b454a408180be5482013c081004d3cb65418f2ca0e31444a724c938d6e46623b6c76d192535365488d4ca0d300249d8504995164e5a5bdca8b16f5400633c90bc98d31a348f646178c2e31a2468ca0911a13fe648092ae80c310a40304fdd912255825a5ca831695380e2498e029fa3052c86e46fb8df6400238bc101286109a61348ea68a3b1f1c38b423f8a3a08fa7e4c7bb276d3e9604193309eef1ca49dc4f678e524eb270ec8931c393d4e3dd93069e7f05349104f21829a46d278fc14d25bd3c1e03491e49ca7145490a4dfd831a3f721d1c83d0745259633d896498ab24cc9424c2592663152607c4bd184930263418c0897e319ec83440b981723c3a505c0e3141500d601a940e89d313a483849a18f7a1eec0b6892325c507a636e81610e1637c449e869f01121cac75891230956202c60c8c23183a) (ReplayFast.packedGroup 6 0x1a1405583a515b6128ca748c5118b631646ef8e591c0256fc7f881d6ab7f3fc45138fff100e1d7c99154e9928a23bc47f81d70402326c64b8e591d163ffc30485d7241d2a9e11187210e5a12acad6866b03ae254c4568c9092a74074a74466ba1a60404ad442c7997a088c395870f0d060b1c2e985cb0a8a254c33584ab2b7e2f6c55381010e561c3c34185d30b9606bcad855bf806e1a0c5f38e5921a615048e795b120761082553c72b0d061c3c2e585450c26088a335c6830ba6172c2a2866a92a70e84335c0ab21a6040447042c78e561cb401b8683197a088c39087150e1e16142c08583001e56e45448a8f07420b1c55395bb12a6249433593031fe21ec45d3841b1cc6552405581b2954f175c2fc8cd10baa02ac8698101154e2baaaddc72b006e1a0c39087152b7e56ec51384a3092e4d2a163c68304ee20d42fd82c726061eb43df90aa858f17ec13b80370d06107c0bb839d13122a740738f4d0fee0b1aadfcc9b193239647008ff11ea6201aadcc72b006e161400785830d06088c387943d2b7209dc41a895b0bf656ec2558f91085256f64ae90b521a556ee64885430f5a2e9c3398e630276065c8e755b98e1e1cb44238e3f1c82124c41b870f0e5a1caca1e85830b021a0c39089d5090624e470f884912b617541b58c91258e130c6ef84431456289c4b8875f2b6f4b6463155b192b6212413b503b8a22144c81d5223820e488a65ec22500d2088c395870f197a1614ad881010ba21514adac5432b67283430955b18e5632f42c280690e1e1a142e94cbd844a01a439587210e2a1c3ca7d8685197a00dc2e985d5239e003c2c181b3017610a4038807d156a1ac43ad8cd104ee20d44c487ad192132f6395822500d2088c39087150e5a1c3c1d2807100fa56b40eb901d249a53a45da94f9115a153c65e55ad8e421cb4648945917462e9c6ef8e2504022dbe21a8b6e874b1a1456d85d50a8a0e940eb854317462e9c69e8ddf1c4a18245158a271292251441c885528fd53ee11282230e421c54035807729f556a67318c1d100e2bc462c8aeb1a7a2524309860f128a20ec3ae88a329fb2154a7e54fb8202150c5d18ba7175234f47318e01032a201c307919b81923d863ae8d1284471cac396870f02ca56a48cd957f29f6098c07e8223044208947b054fb8e56466c2c295a902ca19e438780e9147a088c03495ac844739440cc822329f62baaad6c6330ba9098e2c185810b0a19e48d482710c6e15542a98557106a1ae400788b104c62a74334877eaaff05944e485ed0be217bc034869909563944abf519b8e5619e438795ad0b96186c33c85cb0aaa466cad7c16502c24754507859aa33719e42e9806902ca19c409d8ed72336144473b55ad8e561cb4387802e9843144ca9d402f8cf2172c0178c21234249dc30d8f16ab531cac33c81650e1e56a42a9855726ba186c2c18f070c3256ae8d08f09a4ee3c5a30cc6790b06174c0b291b50cda19c476b81771e121862ad4c72b0cf21c3c88185caa56f187485d46278c4e17423f5c7eb256d53c65da8bef29e2153aad3cd911ab956965bf8f2d219a1fd2ad1cdc31bad568650490132b261fc46eb559f8cf228f42c2817d0ce218742e5559393aa564aacdc975279a564e6e189aeab1b23f43dd91ccab0b030c2f440a781fe029aabfc1650b02160c2c285bf23521ae441a80af108e55e601586de8f3719e493b85530f36308432e8636aaef4934abac9452adb23e44798d22a9a721f4a69533ba5b24ceaab0c0f70331557e34889b5033a36e2aadc7bf100e4f7c7228f6f1846307447b88f12ab53b5e1498ed70cf2172aaadc13d17ce3894a0d924d1859502e1ba940b0ba152ce33c94b2aab30cfc4f25557949e2882aa6c1192a99555607481012a9b17c48d48636aa9354ac07680f92a874674aa0ce9d00d6065aa95c199032a01dc8ce54cda05a2bc462c8faea71f2ec4a668440a57f051c0c9528180de4e3a8a6c4a526923442601c05702c204040a6898102c2015c080814d032a2bac69e860f0bb2184c2a3854b1fa62bb46fa8e63174e2dac1da90e3076230747bd8ae91dea377c289850b07b6300c7e2914d234e4afc2a1514d85a61f44042938b0e320e8c11741ad8506300c3094057829a0584212914d035a03fc0ca8e63174e3fc41dd86a300ae12f468f894d2501015e0b0842507761a8c0f4836f06ee015c19f952990423932a90c1b5044d4536165814d010a065c7318c1d229a0b3a0f4c30303d153f696c8d22a9f3041c07a8d1485db10d417652d98e421c545f742ed85da289c96c83aca9e306dca94433f891a21cc19f54eda212160c2e754eb916a36b2a72c0ab299f0c1c1bb54a1a19609faa4fc87d111220b28eec3ef09920faa8c5c901078d3c2e785941697c72f8c62c4d219126477228bc5171a41129e253918aa93b17643e1864ea90f377c69e8b6b02120ec43079173144e033c26885d9140650e6a1c838aa907280c2f58bcf19150dce3e48372a8ff229c3b18d3aa8f7264c4e7545f819e0e22928c54924a1057615682b1048e0572a23c38928732d746465431a86225229dbd3b7025950c662d8c5917ce50b67009425a7f64bc2a0fcc2b0b99505645e866ca81f0dfc47a83eca80b2dac67e8283076a06d41758464a7f706540cc807927094bc6a80880710161ecc97851bf9126))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac2df870f1a8e1cac2df85830b0209a419d80b90e5a1c3c4248705106a22c445a849d22120ddc25e84b70cd22a6c49c8e410db22612334c4bd1af654e43348a8113ae2dfa24ec72b0b06212441a88b3116a22c444f80b90e0a16fc2a285810676088c396870f06060c141e683cf001e15a436986d90db6127421f8df912723f3471f849306ba2b8a7e6ca6514c613ac06d89889bf30cec05c8305001e09a4396870f13ca3904249835d15362b8e57181771f452b8e19d800f044606a41348ae32342036c28893a1052239cc5d380ff21ba398ca924ae3a02e19cc2888df8893b33cc2208375091a279213bd1950ba509a639580b9232a0cec395872d006e003c05d822301723004341826923721c3c39087150b96151424e827715c6201c3d687bf2342252c33a4ae398321fde69e860884ef00dc34185d7216e1d6c46982770ad219c433686b30fee468224ec72b0d061cb438785cb0a8a088c05c8c01151e09a48dc803713da127430485d715c624763d687bf26d912764f68fcc867702e4395870f0b0a0cec341831509390cee3958585007a06a405c870f0e5a088c3908715067602642e8854519a224748a8926798a2316469e8e011dfb3bf44034cd1882e05f4197837506e233cc183838d0b363e8a48eccd10e1e1cac396833b0b0a02642e88545035200f405c82230e421c5486e891ca1df33cc5a5491d8a8a00f40048efd17b634f472c8c511e1a247286ec1a90e5a1cac11187210e2a3bf469e8e8b192e31447b0ca2b1e4b25144a488fb107252f277ec6130c1203ec0778f6099a31c3c395872d0676161404c85d10a8a06a401e80090172088c3908715100e30646118c1d1a7a377c72c8e2519a23c3448e89451292184c30488fb01f603bc68a8ab51a461ac441c94f2923b17842778479169517862f086d31239334620b817d065e0dd42498cf31ce6140c145491d9b2215a22f0cd791b2225dc2b4445581f62ad219dc72d0e5600f43c38585017211542f0891d113e251447788f111420cec41a8d9115c734cc403433b86763c9248ec1a90446020c3c384ab123a308c403491da49a2f9c5aa8199283615740778c2c8bc3088c0d48787249a020c8a88351105a201c7b78c23027e2f9ca10445584461cac0d4803d0f0e493404184ab0e421c54a2c8ba3174a2e9c69e8b4f1cc611542ae819728363a740038ab508362b8c41687b322a2057a22ad24d000603bc0cc8aed169e157422a85e10c1d157643e835710c2251a22ac799172a106c5d7875d29a10d4643e88fb128d0b1e8a8882c83531c3c3958685058e02e4395870f0aba06a418ac3a1180106a639580b922620c540d48c5a862b1c3c39580b90aba44c4342831516220d440b784ab1f12493499d875b128a23bc33a85d50b02160c66886b9106a156c4c44351895614449d08e73174e1ecc712891c862b0c5439580b90e1e1cb42ae84ab0d0a01a46ed8d6d239e02ec22a8f891dfa19d433989890b02160c07185f90d7220d44bd8837206e0d4428893a11ce62e9c3d98e2526750d4611184ab1f1202e416485031e1e15047398105174a2e9c5a78e250cca4cec8a887b1105a2dcc94e8b3f06a2110c1805037891e083424089e49f5712ac6774f898f5a39cc6e885110fe53bf639580b90e1e40dc2ae4cbd9b8e314222ac72b1bb6473c6b680b90e1e15743428419071e51645d38ba91c4a380440387ad1f120d067a68fa30cea21d49854313871e10648e791311f420c4c1a0884b087611542cd8fa3067a21cc4f24953a5b212ac48e8c5b16aa39641e3854107c247841ab883d06a124764a48889267523864bc8975253a29ca18ac72b017244c418a8807184606a672c81a8862b1cac05c870f0aba1a1411187ad062a184c30785450bae23846ed91cf206e19ca470c6850ba90c565ed8e59062915768988685084602ac56d85d30366160c2ae91ce862b02e489883148c23275c6d990ee862b1cac05c81a883af364453941a98d0a516429f84230156068c0d940b98e1e1cac11187210e2a075c07480b903521a1418a81111a8605bc1d28ba318323144a2c8807128a4b843d688ef00663eac33943a599fa2dac69e8281245e0ed4309860f1086153c3b29266862b1cac0d486850e1e0b1e0498bec835353ec11180b903ae03a4ad490d281731c3c395822303ae0e9405c81a929f656e20d4c0b90e561c3c396822303ae0e942c282c70d0603a408883150baa4b840d4945912b62e8c13b8e1f19fa377c41b903d050628acadb90ca862b1cb405c870f0e56088c0eb8721074a161408890dd058e1a0c07485452b6210a4a2c8ba319fa2dac69e8ddf05020ed43088a2b05e21d94adb897081731c3c395822303ae00dc1d28585001e035c06c85830d060e8448e85d50a8a2384214811105c602e44a98efd2596334418a910892a709dc49288512211238611181d701d253ec4708198923b1cac39683a115121c3c11181d7006e0e942c2800f01b20b1c074806901563f5cadd851312490e9616386830ba6172c6159139109220d413b88b30ce10b1e01b8683287a174c61586831ac2230c48e902b1f5619c20ebccbd04461cac390872d0e1e0b1c1d285450cd61a1497084ab2b5a075c4a988ad26354b8605585d4954f125c97043a584460b1c65e866b197a0b1c55382230e561c8438a872d0e1e) (ReplayFast.packedGroup 6 0x25146288c591a7a3804403875d0ebe18463078609107e30f22efc7210e2a2fbc3ad8bb504ba088c01980d104d20cec0d480b90e1e1cb439588ef0bbe201ca7f87ad0eba1d7c24586110fee14bc0bf84171e9a19dc798942a8fef088c01982690e5a1cac3fb883f18a22524571cf2510762b8a41fcd3d1bbe182441f8a208fef088c13481a90e5a1cac39087151ba6380c628806b00ee34f46fc46118cd200ca245c8ef113e23d4297817f0cee1804071838f059241747a6848f0916105c8678a81041a0cf43088a1b0d6620bc4f2843d1309177e60c8c23183a34f46ef8be71cb238944a489a50fee177c3078609187b03ec2a749a5907620e4a7986088fef21545f48c3d188e227448980830a7e0f940cb425d806609a4390871504ba1fdc47b89a51a462fbc45688071832377c81e49a58fee00cc13487210e2a26944a98bef115a27bc4038a2d983230746ef8e25144220e44a449a597462e9c5d48ddf1c4a38044a488071072555a3fbc269066b1c847228945115a255c62d425d91e225146288ddf0c7100ce387872d0e5609a412e92d9066a02e419d87f712ae316c786841701a2269451684ef071a3bf40078699060a17440198dac9dfb105c0058b6f8e9228fe66d8704945b105c679950d08823b7c1ba8a1d8d3202941c78748934b09a412e92d9066a4cc44abce5912a72a9c29f92b30a851fde19a82690fee23c41e347f7866a1c54390825d083609a43c393c5067349343cc433581721c3c39680d10e0a2a0c419882f125a267c7268e4121d611fc4bc84c308820cd42778a091486466212ec72d0e1e09744a983391506430a19cc953035209a43d88657100e308c72c87f71ede04eca2c8931067602e4395841719b63e9c7d18503071e39cc19c800e8fef24c40d480b900d208940418e73082e140c28a85e502fe388a32ccd910b35195e3d891f0890f268c25b90728673124c25584170d323ab212ec0b90e0a1d6c39689770d7225e44ba822301a206a413480b90e1e269424381d50f62201c60e8e250cae393451f8f0d0b3621dc66d83390956020c2208e73014e0e34281851504b9195e2498e730a06144c28a859b02fe21dc7ae83390985121e396875b12ee1ae44d2883312f225d405c870f145a26a432b87ed090e238232bc4930eb61ec450e8e731b66144c28a859b02fe4b8a0ead1d5150646ea068c0b90e56160c382866904d2075432b872b0b82196405c870f0e5a1c8438a80d1082e17949718f5d0a0623b46bd8a9b0f7e44447398c23182e125c72c8de92696373a2f2c43d0606411a068c2690e5a1cac06883c997462e9c6ef8e2522a23d82068c5430a7e1c3c396872b044606a413487150e4202e42c0822516de380c77e8945092e128c2828b7d1b5634440688bee865b54ac07d80ef2a85034611182690e5616040d480b90e1e1cb4390871511ea23ec1f283db105a0cb43af875d0ec203440cb8efd15d63c942f240d1844606a4134832d00d601dc74e90dd01de034441d91bc865b201c7b78c2300d601dc5f38e9d01de06520eac1a904d202e4387872b04461c8438a832d0fee105c0ea8069044a01ac2ea854512ae0f2447a90dd1921255e05c872b0cc3160c38243c9a4ce25120eac3c901720cb43fb84170e561cb42c18581035209a438782230e421c545b78e03105220dc41a8efd1292251441d88ef11fe255c5758ae91cc634f47728ba7183a3e240ea86610f5a1fcc9d085112a9d198619d81a904461c8438a86730cc21ae43ad8fcd03024c8c4034fcd8eb602ec85b86088cc31cac0d4870f0cc2175434c82e702e919860d4872b0ab60b9c8d041d58b02198432e85f70bf626240ea86b89f1323bc4598f3e92af065c9fa813b1e7e255c3f985fb1312075634c83050ab6075401d4efd98a2316c62c8d3d1bbe2f9c700819703324fd409f814501f62ad435888071dfa1eb43af87b1107e288447084f9202635e2701cdd318a2316c62c8d3d17ce38040cb8199027e051407d8ab5176e37e62a78efc9ba745444a4894511f652f25b7c1a904d21cac11187210e2a03fc0cc924f15d62bc467e8d3d18b22dba1e4c0b907920cb25b7c6130c1e251441d94f123c11fde39580b90b061fda571c6091f9628824ebc04906ad0cb6196870f0e56160c134872d12a623bc4a28c5118b631646ef8e591c0228ac513853f0a86201c4ae8a53092638fc53089e492a702e4382432d8e56160c05c832d0e09127683780d92562029a196c72b0b061c3c24e85d512a6275c34c8069035209a405c832d0f5a201c7b78c23183a396471289450a7e140c1f28776865b088c134872b0b061c3c24e85d512a6275c052869900d216040d480b90e5a1c84339898901b217e407288350d720c1c4bd8dad15c6150c0568ba3174e03fc6ef8e251d4628ac53a82011e4a23b41964ae38e5a1c3c2498e031c7e406c54d8a651e99275e395869900d206a413480b90e5a04ec0bb819715d62bc46ef8c5922a23d84382495381721fde33487048db718044628dd28cd309a4396872128b22e8c5d38ba91bbe3894700820116de201a24ec49d0e56160c4248835113e16040d4833b04461c8438a88b5115e22cc33486db001e05dc98646db8a8a156c35c875b262651640778ba3216e1fda334c1a9010612ac134872b20e2254c7c4875b0ce61ae42ad91a0893b)) (q (ReplayFast.packedGroup 6 0x25e49e685d3015636cc2618a6b08fa543a538c93d120233ba535c72b0b0e1cb40d48223150617843878e4112f239349e690ef088211fc43b8ebb122928de39681a904462a0c395870f140e28245028b4b146e3eb49e68e410d7220d44bc8587088211fc2408a7110ed28de387872d0352088c504872b140a43bc50385e10066267c6e188350d72156475d893d21c1178639681a904462a0c395870f0bc2281c5048a05169629ac75f8e41133e370c4d188350d7211042ac8a3694d72a0c6ae8a6b2799178639681a904462a0c38785e11aba25d49e68dc3134617922f0c70f0e5a06a411185e10e5608948f48a831af614ac29789790e0227a46a195931c8147a639681a904462a0c53c90cd134617944bc89770d7233b65228f2c8bcb178439681a904462a0c39587210e2a23244d78109074b0e9496345e18e5a06a4111870f0bc210642f28a8319da46f45038a050e7a4f347208d5d1d7d46f65418d911aba46f46bd9429088146f65418979228f1cf472050dd94f20174206899f13460cf2676ca83087e36cc1c6852522f239346ae87f88bcb178420c872d0352088c54180330e561c3c05585e521de35ec2778a09071a36446ae8f4d2b4a05b22f0c72d0e5606a4758822315061c3c6768ebb0156108c87784ef1412451c2f085d121ba0dd47268065067d462e39e8faca28f108c004811f060a0dc48848dad067e21bc26f8a78a1bb124c11181a90e1e1cb47588ebb21de28245418705133e21b46878a790f5a140c73950c380120c144b39108a16b4a745418a07148e4c5c9ed4ebba31600ca676c1a91ee517ce07280e30be633b275bc691015610749708db9036615548ed832f23050bb62208cf32831088e01987bb0446201a112ca8f127a10848ac4223806606a43958c231cb2150c60e8e251eb63ada0d4c0330e561cb40d482ed044a109475d893d04464c148dc4ebb806606a40b08ebb244a308c5f38e5904ba254c334907381f6507275dc2ed03520894212872d0e561c3c54488e91d76124c72681e9133e406a75dc70f0e5a1cac0d482ed044a10944748a8921ea150a112c2ed03520584019872b0e421c54396870f1d76040483987bb151208942a180ad174601dc0358d3d2442183a112c1610e1e0894ade8f90a0e71c3c39687150e421cac01981a905da3aec0b08c91044a436275dc161015624f421485d50a8a3b6c3dd93031d753b6e544905a85db06a40b080330e5a1cac3908715095641cc64885430f761ebc5d18ba5174e2a2496c86b116d6377c5a78e631916318c9118a2b190650cc49e80f5228e2ad4176807106363b6a839c1a90e561cb483990b5127a109c8dc50b58e1e1cb40d4907308b212ac01980831ebd11665448923118e234c891899f1c8239346d984591af6261453c86b5143541ce98e8032a08f0e3c4a58f4c9d77489460c8c231a7a377c59a86130c12289c074810913e206cc75d93ed1acd4076197809906e93f3665b912291d32a2489188e9133e336c72684bd143d3ede8918f89897a32da111c72b127a088a7c0c8f312893d8625184971b553bf6a2b92e29c3324041f64e03989a52946d54df99dbe3a8a0d4c0330e421cb40d487bd100e30646118c1d1bbe3964712854309460802626c497251d06a60d48033189a24044a280330e421c5462d8c591cb238042a1853f21e6128c24b84cd15bd32f66ef8e25040131360d480330e421c543968c3d17462e9c5d48ddf1c4a38041008a2b14ea25244a290f312d653f261fc30523d130f62a1853f0946125c266934b175f2ddc5cb852095c7549c685830728ee33ca489c0e7001d227613f821705551fde6bd8f5c8c2344c45cf832f077a102a111c72b0156179411181b3024644c45cf82e3065e4a8a111c72b015605b44da811f060a0e7c82382e3080213b46d641a980661cac3908715044606a451690f3100e1ac43de86110fee289c64d8c9716d2396471285430a7e25242518497107a36ac26483ac8fef1c3c3fb889d044a065c5138647291d227665e89491072386451047f78fee12ac80e924c8fef1a4405593af1cad19a612e8199032a01dc2efc1411a29122e41688f912890cee0088013032e1a440558ec91cad09a61838d5c821b2b84086825d156906a601987210e2a34cc87981a90835088e01987210e2a34cc879841b0352088c513425d80d63e02111cc9719323a2c7128e01128a2524403883b1f6d06a65138c971c4a03464a280b991f223cc3cc40338e421c5411181a904d200cc12e85df0172106c19d80d1091618466e38aea89171cb43958223035209a4019833b128a252442a825d0bbe02e438a87210836313461f832d122620a4334889c86771c5439080b90836097411181a918b631645f38e01100e4c8ca9180fb01de4e14aa040d1989a25244a288551142244c691832d107242d205cc5df187e088c01982690e5a1cac05c875f0ec627cc4038c19183a34f471286091292251441d885529a6227205cc0331a661d6c2ef825d044600cc13480d1067602e4387872d0e56201ca7f87ad0eba18445d78cbd189a25244a288550916244ca698ae31729184611180330e1e1cb439581a9100e1eb42ef8c4d04ba09a4068833b01721c843088c511292251442a848b1226534c3fb46119a7a18422efc223006609a40d4872b0e421c545da8bef0bbe) (ReplayFast.packedGroup 6 0x5ae40588070dc61eb42498a89095a12648a7871f0eb22714212837506ee0c141818307253a2454752853f1746377c51289eb0ebe2a04358848d02d53a962828dab20a61a0c8d091952075393e6838c2317ce396429f85050a16144c6888a89095a383e70790a50329383e21284930276053409f919d0fe6387c00880fb269208d4341906513120ddc2c194ba9bcf02dc5448dcb9ffe2e8c5d48ddf1c02202c4e28a2a9a0f112464f8d071b963ffa683c449088a383c69b84a50946393c68389550d9d341e72784930946128422484451a0e383c69b8ebf1bce1a9c0bb4e4f8926128c2508449088a341c7078d37193e12947528de71c9d3afe20b914925253ab6756800e9bcf11242228d071c1e34dc2508443257a23b464b8de71eb9393e20b8e4f23713a9620b91491d7e3a946d84ebf882e0ddc182800f1d4b05dc3de8ea5100d383e64f8d070942129425184450e164af464d8c9719322da472c8e251c023ffc20e8e0f100e3aee3de87bf0d16330a707cfff128a201c47683ad0a7e23bc3de837903463d32683c4a31a0e0b726b7c8ff083a35ba683c4a305b2111c6834d9985b203fc1418d7fa21637f2030cd0500c1327e25182d30942128c2248c9f1456326c64b8c9917ce3a2c7128e011dda252440590a5032a0664309860f019216b401f8d7d803252fa64fc4a31dda12942518445089234dc3678a89193e144c29f8d7d1745327e25284a30892111469b86cf151212842218d45193e48926becddf25793556182800e9a8b05fc49292e29a6f040495783b49a0f03fc1418b2719324af264fcd0725792b1608087d1876a43dc0ca4325aa6a14fc2a18509094a36aa0c3c161020206645768f7b1bea2ba477a8e3d15d634f40a6917f1e32327c2a58d37030e17643b0864d0ae215bc4168ab506fa2b120c3cef51c7a0584835864d0bba0c949c587190dde08b425784a30956125c6888cab1d3a216c0c343258fa2367c9108513064a0fba69bc10103322bac69e9172993f34dc7078c9e9a6f17643054c9fa0d616c432685b30e32367c42d87d10a260fba538c5710b651d5e4cf87570fba1f5caae90190d711d5e4cf8d0f140e28c46b58e408e5b504c0b04027820e009a395ccfd1a7a0a04305876504b119ae52e885d14b5178624a8540874b1a0c01b8c74866b04040ca803f05b62f6c61186130c1e201c40586bd00321b8c8cd42db807e2da472c83b50762150c29f8445002e031c3ab4223827606540b841a980fe5042019c03305b60cd40d442219dea51c20d4c5e1044606a4019872b0e5a1c3c11083a50cd51c860a68c9f1be519ae54193cd1c8225e43358e608e2b25e45418d7f1aba29e47968a091d7d19ae541814b029a1fac6ae8d7c874b1c3c39681a90e5608843908715074a1ac42f082230066020c03b806b21de2ad43358e5f137d19ae0a08a090cd615045d38e63032a03bc7b9466b95064f342818d5514f21fac2888d5c84431cb44cf87210e2a0e9435881a90bc2088c0198a710f5a1ef4110866b1ca21c12335c72d006606a411182db074a1c8438a86b114e21eb43de8221133e0994382866b119108864d18dc3163e2a0c3878221010601dc03590ef156a28240a08d3704ca26ba69bc4c701d606545758cfd034929c6396899f0e421c541d286b1044606a4019880718462f9c12e8a7100ee2ad44df870494e3201c6118be7133e3dbc0cc8141156a03e438243a5844606a4019872d0eb61ebc1d2808314e2267c6e186b9186a43643824a718eb61cb40d4872b24661c3c39681a915064f3411183a5010600cc3d78f6f029605346ae911e874b00cc3d7872d03522a0c2f0870f21de28241d28dc3279a39cc51bcdc30a063664aca43a583521c3c396872b21de282421f875b1506088c39087150d7230d44bb918b135e04041d245e183521cac39087150e5a1c3c24985e115062d2c8d78e4d098e370c7b086b90eb61ac22f0c03305b60cd647e83348afb144c7c242db844606a4019872d0e1e2a3c2be87bb146e38fc72689870bc212ac535890f0a26053416d8a5f20fa0652535c41f1a6e3ac22f0c57d03521cb45478161044600cc2f085130bca150408090f48bc31cb40d48a8f0e1e28dc7268eb11ac21784439841f210528de2be8161044606a4019872d09263ac46b088cf020217842f284bd122e107c66d8f1f032a2bac7318d3d174e55c496c89528bcb144c769902c8bc3498c111457d83521cb4547872b0e1e15f49e68fad1c9a390448a89790bc2281c5048a050d72110441a858708fe43aa2f0c1a90e5a2a3c387857d1c8225e49e68915044629e4173929c8afb06a43968fee844706a439682230afa267c6b082230e5a15f44d18dc3146e17840d480330e421c5448085e512f225dc22086b9098e1d6c3588f61206915f6387872d0352088c541872b279a28dc2f080330e421c547d68e4d1c82124c4bc8a6b0d721d6c56c8bb91fd624046a291e91bae1fac75d8511274229c4a9d8ba10ba6216471e80ab200a15f28f4c4930bc200cc395870f0a0611f453884c30156174a7f5c93d122a26dc53c847d098535162b5849315063aec68788af1a893aee48087ad0fd6056c9d08f990ca129ae0d4872d04462a0c387872b279a28dc53590910b0e3faa535c72b0e1e00cc2f0872d0352088c5418e4d092628dc6cc8a711c82))) (q (q (ReplayFast.packedGroup 6 0x1abc13f8e2103490a56993828284fb063414a827c8a37198c1fa8a72893743a43628e988687144470640518a222db468a8b3d00a2092c15782a90f861d7429c8ba3174e33f469e8e6304fe0a0456581b9042605941ac81090602427430440518a222db402882a903ce35d429c93cf174501462888b6d1a2a14e45d38e250936144429c8ba71cc62b2c5d08e3d04922db468a8b5b12de304418c83430d3a06e428d805098230d4c178945a96db0c6c03883569597020c0c6818e92df0d5c17983191a21014625585110a722e94124824700e2345455a8b5b21fa516c34e8343159625bc358852900a20ac25afca87140a1bb4687848913661d2a426c4ab2aa51ff68f088f527ee04fc0a29386858f49341a882c68e6f1aac62d94cb0e6d1aae72c94230d551cde6118c5b1936202c4038a751be60d4492686e30f32348c60886cb15d6398c67e8ba705023ffc3b087d28d9706540cc813f028a54b2355cbe71cb206540cc929f25ca04fc0a287fc8bef12b424986ab095a2a0c24991bb0d96267c4d1873712ea25dc4bc88350d7211043f385f716fe1384521877e8e6f12b42498a831c7d1bb66ce91c28d972a0c8dd89e3232e343a355ca83140e28249c044fb974a2e9c5d48f7b1c4a38042db89470c862022162ccfd16d609ec1da81b705fd09b639b8d9d0fc235ac50386ab0d96267c4e98d611346083c5418705119226bc084874f0e96475453988e70a06135c2fb84fb0efe09141368fe515d62ba47318cfd1dca2e9c13d8539042a12acab1867702760aa4162426d8fc21a2490786730a62058c13646cb950627843658d0e8d5727644ed8b6c80a30c5c35586e30dde0a7c6e482490f920a743dc87cb0f5a1abc37082451b5632343768d9d00a23aac6e740519a22059424984ab095e2a2c6c38d6b140e1dfc2fc85d71c76334c1ba82eb084604241da8b5f16ce38f45ec940f25a618348bd854b00a11bb629f8dbd174e33dc50146ab8dc61bbc14f8dc90492091c3e487b90d120a743e586ed0f5a1b8435583170a7e2e946fa83211b9e124c25584af01561d2c54592e1104a38fc2078cd3109a413c6ce4dcf845a08ac00a80430d390c8618c8497064208b4115801525be022a355cdc91b9e1aac7a483e69b9f125c56a8ba10a7137260dc84a31d5608aa355c1650d5e1aac3708d111b562d646468c65061e36f46ce8dc9150e1d2c6c34dc9895e3b345d18ba1174a2dac71e8a7728b627340848d1912e536f66e4853e99bb042467e8b6b1bbe0a0c14083b5144e28ac3b386c7269a36f47f04697a1c61a5c97243e9899e032c70843d9879e05840808199205a01a41ec8087095612b43a8944287b333741ec81610202065409f8199007e42bc81683cf09260fa404295331636202c60c8c2319fa39647078ff11b9d383e0808199032a04fc94092649b9f1fcc9f488e11d36278435c879d0eb60a04938853e9b9750f482243e987b205840808195027e066401f880b1832308c69e8e5907d2125c251952b25ca34421f4c3e902c133761ec83cf27922a121f4d513297d0f661e783e9184639641ec8ff115090f661e781610202066481683e9182e37a46118e59183234f4387806909260f64a2180330e1e05840808195027e066401f90af205a16a4388871d0e5254cc305841b27d238fc3b1927711c2144c6e743e9806605840808195027e066401f83cf100e0f645478a85095a1264252914f0e3e52fc456801716fa0dec9f28ff087b31c3c0b08101033201a40ca813f205a0f3c24994430dc600cc0b081010332065401f871d0e5254cc20d93e90eb61ec4a8543cf82c2040468382c107b243e41f48195033200fc1e7880b19ba34dc51580170692325ca5f8e8b0b52184a66ec70f092625744e28e3e87d32bac7318b6b1bbe2e9c60e90e31456289c29f880b100e1afc3af84690dc62b7a1ecc3d915d6398c6ef8ba7183a28ac7f8880b138a2a221ecc16b21f20b0408090d3032a0cd40a28a89095a0f3c405914f138a52fc00b8d36879f30646118b6b1cb20f641d8416b82d60b060198d07092e202c6118be71cb24b945be8d112a5603ec839919d049b01ac734416b849a372c12684ad09320fa40b58d070582202c6118be71cb24b947078d10858312b421284930e1e1ca43ac91b706ee0dd41828303060e503494e89152246231c1df83cf066e337443985ff001e34bc13382c101cd09361f4816b1a0e124c7528c231016201c38786e31e32125412685050a2236ac7278aeb19fa0b2c07f828305021b047f5c7610d610936249816b07d23a94611880b0e1e3c6440386e31a0e3fac9728ba3174e33f4731941b049a0b2c3de93f5010e3002126c0ff05063f6c14089810d8200fc1264feb892605ac1f48ea51846202c3878f19092a341c7438e4e9e3310940f48de71c9a0dbc04a833e9d4b341c5f38e5925ca393c285853e9c9f34446c9941b233a425a6f3c42503d20dda5c6d3c720e6293e0ca8199027e4a021f4c51302d6341c9f3853f17462e845d48d3d1bbe38f4700880b100e1b8c3d883e9144e4d2c38e8c0082d7341c6f38e4f1016201c371816b0a264f9c54c87b10a7e2e8c5d08d3d1bbe38f41f48b8d062a1c74a1d43e98dc610dc2358a2713da293c1f783e9027e05148f7838916ae2de45fc86bd01f6182a5c6c4b3171a2b645bb86bf2529) (ReplayFast.packedGroup 6 0x314462d80f719fa377c72c8a27145640f4a2c92ad13e24264710cf030349263667487811c5633ac71081610c5e18a4589881f05ba26344778d5d108e172c6a3870701563904733c89308bd393e7e193d9174d26363c08ceb16261e4c3178629103e0b744c685030a7e2e8c6ef8a2713d642442e54e2b9c4205847158ba71c4a252444887a69c57388416e8543095e1e9a710c1651c1f56240b04d21a1524e5c3ee455d974e38945d28b4f1746377c53a924d0aba20b2686c1610f262c4c370879501fa0b4c9898d0d0a8614fc24b84a30a060fa45758c510cd225144a988ef13190fa667e8b6b1bbe0a041d88a270ece0fa2686c0fd17462e9c67e8ddf1cc60a041418a27137e09740cc8fe50ece2eca653cd6d0aae26d40d947a7901e207c0b087931626370ca618ba3174e377c7128a27128a27ac3d34c9d895e22447424a299dd614543e688fd193a2e824c6c81f0f262c4c8668b7b13d612bc71548af8762289c51588a90d8e52541c543b9a19628a20dec28105060cc491d4049915e23bc33c81651a1a09c42f6865f0be2186c85d85cf21024e9c34c8f770962224c0348bc31a42250465383b90f621edc62d8c5317ce0b5453b8197045e08b44c680bd009206f2138c67902ca18dc13885530aae21b48da95aa9a1b22bc477867902ca18bc49b894518b631645f38e0110161c3c0198d471eea172c8d88069106a4d742c0819911b6309caaa49378cf22c4c39a90d486ab0d543a8867902ca187c3178d0d0baa172c46d88df00d2160449b82629a1b18bc30f867902ca49e42ea85cb106a4d74034858104c6343449bcc2716250d563a88c7506aa56bc2cd88af126e21b40174c758ea219e44188555277246c21aac7510cf205941aa810b1c0a17c450786370b7e00ba1aac7510cf205944e483550baa36e45078553266631d2702c6790146042c7dd85f10b7e18da1aac6791392174c2ea8db90b0202041aa4dcfa46a54c4a5b4dcd8066360e79a923482bf00cc0cc8197045203b4023815e9a6723c447b879899ff20d466d93bb106933de33c92b70ce1312e3f68d7094c7267c6e1859692ff12fc21e87ed0fce1ae49bc897f2702298c4f24c058e1624cc20b8c4b00d202546d88235071e3d34281852f180a33dc16c4c059266105c1c78f4d0a5e140c7d18cdb00d21fdc181843b180a20d446f88d30d5212746d68fdb1d4530161818417180a33de0c68fd6989724cc3fb8303087a105c8214c05a0de2ff627994ea972f0d7c7d14b27910e392a530cfef14f1294e70f8b7f0fa728243afc2851695198e2a18283088e2f4a15ecb77172e2c9c64c8b7d19fa306440588070cc6148401986e317fa36ac5928e25057a1f4c163875f1b2627145124663915a294c35f8a24857b2ddc5cb8dab19fa30645928e250f76414c29082c71b2507fe141827f017e132c3b08e1083f711a467e81fb099609fa0fdccfd1bbe0a0c13f80bf0cc5077e7ff854305a607ec22484471b9a058460c8c511016201c38e871103fe2fbc0ef894883ff1d7c3b08a251a6a09fa0fdc1610a864b947f88fff0a7e142c1698b7d1a22364c5fe8e0518a2316c62c8be71c02202c40391a70e2205943e9896f0e661b2a0efc1610a864b9429f850b16fa11240ef888723c237844a241df8e1e150c972853f0a162df425084470946110c2498fff1fe2499411a82d3180a418c6dc85d51dda154c2aa8c1112de077c4c28aeb048638fc4f2819503f607fc15e8a61133e03f42cc8c4a980b05846028faf0cf125be67e8ddf12dd30460a6867913921754a368f3e980b316c6f08e590a7e150c972850b08922df213ec27d1cd11cce67b8733172300cc5fc473399ee1ab435780ff02c203dc60884470096071c54f8aff02ce30145c88a271936325c64c8e591c4a380429f880b08d21ccc6dd84b298230634581829f182239ca67bc75f100e308c72c925b0ebe201c6118e5913ee1ab407b8cf7006627dc12a8c231cb2306467e86ad0d5e063429f8543187a11a410f92691b0533de97a853f08d2150a608c75f1b792fe6699880a853f150c5d48e011016201c3718033174e38947318ba31bbe33f414f827f05021b0407b80ff02c229d47998b791eb242646438435144a294c501429f8dc60a7c3b084cb182209540758bf9034a38445298b19144a25b45bc4c11832a0314ab44bf981fe09540b081a514ea2c6458f8b79191a1afc9a14b03886e10cc2a18ba91c02202c40386e300662e8c6ef8cfd160609fc14086c101ee3d42581cba71cc62c0c0758b17818a0652581cba91c02201c3b0880b0dc62e8c6ef8b0304b125be13f896f086e11a429f8ba91c02202c40386e30ec20694581cb19204a2de24b7c28304fe03ac95e86c59c42198e75a8e1084fb0a5413e880b1832308c60e8cfd1bbe3964712828304fe03dc0c680ff01d6058429f8a750a86132c23486c5172e198c8ce896f0a421294a9883251c2220b43b38a2c8cc72c6c3318d1092df09fc141818d01d6132c23486c5172e03fc0b08a750a4225bc6c98dab249a4f14416496f850603ac07e80ff031a03dc09d84430942112497188df144a166c4f781471cce0692362cb1716ee198e12c84490ece289214acdf525a909f61148295054609f467f8802852b08a4023822f08da0a5407b80eb17f2001c58c880b160630640fc8cfd1bbe)) (q (ReplayFast.packedGroup 6 0x141465e4de582be411407e90b904fa05840e28e210a360534480902d1bca398c2d68f92a317144c29f8e771fae2ea40a2813f01ee38049555045838a130485c827d223e30d4541870122da411288fcae502c142e685c8add02c143f6499817f0fed42e613e815f13ae43f485c80fd223d42e601980851fca02b47eb8aeb1cc6125c251850919fa30745be8ebd2171447e13e8f72a1fb09f44eb816102be07147b990f781fa388472881991fae11a45758509197b33f465e4e2181fa388487b90fd09c641f491a50fd81fa2c5c94050f781fa252483ed06b18b52c5e4058c19184633f45f38b17050138862d6894901fa31449628c5a997b364c223828284fb05840af8add04fa32f429f92e50a86077c28584a3010a00cc15e8d111cd2331c8ce4cbd97462e9c5d48ddf1cc638947008a75278e202c83e8197033204fc07b8d1509c6252213ece2102be05840e2866321ea0214019880b04fa306460e81bb037232f287ac8df1aba43d214accdb052943d6260945725c605cc75f4663984e03f403786630b5a202c60c8c1d21d733f46ef8e2521770a0c7098c368cc703f46138e4b1292314462d8cfd17ce39641408195018a198a710c15f02c22a6c7108add2176077c8648ba31752377c70086391016201c271871d115943560e28e149c430214019880b04fa308c5f38e591c423f9285dc16125a207140af81612176309c70a50bb82c2057c0e28e1501fa41ac6118c5b101641f62d68948a0d72f9c81dc2db032938560bf88df0b363bf26e6cf81105913ee3ae958482bf0b3c16590bb02be0b3a14ac41706dd064e20b837482bf0584165808502be064c44884af09f5064e0af82cb006602140b082951b9a392c44381929b9b07140b08ea309e63d2476f8e15096e268ca34849105761fda0afc2cb02c232741658295038a40ec0af8dcca07713cc8354295859e0a543cf816120fa0b2c86a8ae5207543560b08891095e150c5d390919c4a52aa847c14d1202379283ec161052a0b2c64e8dcd93ae295e01981611c1600cc29f8543154e14242518d1114ae3cdc6e6917a94af23c452b917b24610a5616790d505292b968478ff0852b0584848907d02c20b2c04280331c96221c0af81939016308c60e8be71c4a3e1c0cb819903263e044a280f9270d057e0198085052a057c40581611832308c60e8ddf1cb238942a184a3186d057e019880b006608a460c8c2316d62f9c0cb819902be011c05e80f915c90a5601982949b07360c416507d859e41f486ad0bb0595432628994c8a1770214019909d1cd205841f28de380663ce200fc9471552314c00f8de2a14b3d84416509d8066397283ec16120fa424664e82caa0fb071420b812f02c20b2ca2b8bb120d63d24a3487f70b4605cc007935d060a336c7a28daca0d705fca3a92e2a03345b480c506591fe3ce2827cbb10515413625a84bb0881411674d81fd216a1ae281dcc3511921c048b6929d203328c45234f778066142c7064f59882e45227a8c8f511f620b27a4c0331e6723f43dd8dd89d6b327416e4eab91b6357227dc72909f6150a723ce4f02c138ae28889012a75291639487bd27810ade0a588f311f2065c92c882c838b07140b282b702c22254522904d05b9369e28a88fd298d291644a87bd12924f0462d8c590e22396470085430a7e1784a7f84a10a0e4da24c6cd7b1aba2632272c979141235ec27245e18a1a17820e2c2b7010e058444a81c5031a493a0e2c161112a413416c82b7148a316c62c8be71cb238040e28c218a7e0a9c4034a459b7605822aec8ff18410ade2ae82b702c115762ae8eec93af30d4464852f22da290c5188a45148d146e380929d0a3515762ae808702c222549bf82ca8abb3dcc2ae8eec818f34549778103076902f606380bd07611cce06180cf07611576169855d010e058444a873309f60b2c13e880b284639a44eb8c1d02822f9c5e295611f051cce2ae808702c21c4438e82cb13ae2f9c72c81971f0e14fc2a18be7033203dc24a84a10e66031426582d093af308c62d91a72aed15760b088951c96021c0b088950596369c2a180ad16062e942ae80eb01ee0a7c5a78ab513ae39da6d3c2cb0e3a1c446d38087092a12847158c231936201c79993229c572f9c5948e590e66065c0cc853f018a095436281ff1c8d1cce5f38b29033209fc07b87331eb1369e0b08a9b010e369c165827d1016308c5f38e590332388602585429b4f1c440b08e2b05952bbe9ba8aef0a2d348650495a4931b36246c58a091b4d246e51895a4915f03e49fb419381da05040c9484f93e2344218cc31921911186230884f130918a658986e10f1a1e4c3ca81610c52187c4c6891b031a348440f8eeb17462e9c71088ae903f058458987950f261e34690818d0c5e187c314881f1716206c457854309264e547e191c10baa3a964489393295122be0c686e117462e9c67e8b6b1bbe398ca03833105020a0c5158247213222bc00a935d031e3be42c694f69c4333f47318c3daa4a06f248dc98d0f26187c3148b13187a3154686935d125e246a61ec161162618a430f878d0fb21e543c986e105a63a644a28c5118b633f46ef8e59144e28ac81e8c3d12a627c43638e209d3323bc47e932d0ce53a16257854317462e9c6ef8e25145640f4920895f08360a2469995049c5722540438949249e) (q (ReplayFast.packedGroup 6 0x2022130c0852711077e25d929a812b058404a801f03be2244042872f295212bc5f382d51cb2065c11682a11d99077e0b08095003e077c16c818d1d49077e0b08add012902fe4488a44812b007c04a85110292058405f853f1cee2e845d382951c7a38944a4940f09c502fe7b9801f012a14440a480bf010a39da05fc01f012a14440a48161038a077c57e853f1cee0b645d0806f00f63b9471e8f55018202fc1f683e71d5e0aa447d87b908ea2d1a04ac09504c2163661a83f511921c045418d7b1aba33b435c8dc3219a28d438a456380d251e226cd3f7032d098613081610896007a22dc033221d09867b9809582c2007c26c808507ee1364042809502c2007c130844b151619ec3f0893308b6206c6b587ab0bda04ec0be866d1cee298c79544d9812a058400f82610e9e116c26c8aeb1cc62bc45b58ba718b214fc2a18e83031a0b6226cc01f092337f416c445b812a058400f826108962a2c33d87e10f4e2092225c5150a7e2e9c71292351292138c14a936b115e39da14ac07b25024fdc076898084c3058400f8261010a0a541fbc14b032e398c5788ba718b23e044a4888710f60fce416835b9c060c36283853e852b02540e282950fc22a2c499935d28ae267ca60429584c202140e28417003e14549ae893119b63d147d1813b1ced09860e284170982237c75f800b28ae3d241308d5d1af6304c9ae4261803e07140b08bbf28f102560b0801f038a0a543d28095010a00cc8808e4b110e072c1ad88a507e603e4130843509460c342a1822f1746112c9f0426184c214342838e371a222cdc84f82ff27c22baa1adcdd9128a316c5f38e59032e0a9c29f430d961637d45b58ba5075a31341d18542861738e453a42c3897a3f8c1bb8cdb04630c2c41a41cb90f6221c8e38f38812b058400f82950f4a07142228949128a221c04a956d263e16b494080ed221d02560b08295038a007c3d28445129221ec4438945098224cc8e3889f114a0fcc07c81cb00d202546d881770be20b0c1b182310886098428685071b26344496d8542846335ec20a83990882268c1188490858705dc49984c1039a10f4221897f0cee298c130850322aa2a042cb86b71435098629f8e7717464fdc5b58b3d058507366bd8f4d1f4e0e6486341cb852a058400f81c50f4a11144a48945110e21ec8e388a507e603a444f84c10cc639941ad83f7039605dc1fc800f19a60c3447241cb838a399449984c104c225fc0e6845b0cee17c40e5445b887a298c5408a1b0efa1adc3b785970522116c43143f78a060fdc29f8cd317460bac9f042619cca24cc2608d7b04c2072e0e5800e86b72514452832f19a60bac1d68d53192e29d20e5c4c103960d6c20a8cd31cde13641868291106a46a42c68cfe86b7336c1ad856284c3002c2f8826121910fce1d88b6716d62bc47008ba30332065429f85ad054e2022130cedf07e6110413080e69ccb24cc260914906ea0ddc66d8835061649cc0bb84c106ea336c8a48d7b05da3d341cc839b24e620d2222cc5118b631645b58ddf1cb238042a1853f29fe14342838d93088a11241d683b514460c3c0768a57915250e23d2c515213614fc388871d17462e9c6ef8e25207a48d43d24295803e3e4c0198295031a202c7328fe4852b007c7c98085006644040e28417025e295c49990190afe515c6bd91d901624d741828294a03324cc20b84bd19e61fdc276838d02fa05dc6aa8dac9f27007c80c8f49838a237c20b801f2b5e3d247c942438e1e090a80cc14b0f7a3e4c0348f6e9f27071442f4f499b6205dc1c7935d1e6f336c7d14f35898230140bb8ebe9b9b4904358401f803e33a40b08dcd193a37347c9801f02ca05847a489d71e6e00cc70580330a7e529428585051a2245ec79a91508f3f1c0494e8c3522da2a0c464879f04ca375c51a90189e6f24040198f36a19345bc66950b980860fba822c07322d533c64b184a519e13e4e00f8ce902c237340198f93101630646118c1d1bbe39647128a2714ea150c29f917b092e128c2668d109f2700cc89a4dcd803e3bb20afcee90ce5007e0b0815f193a007a2b1c03b0ac620d200fc01f05a5057e6e6815f02c2007c0ef82d3010a3e4c82280fd1ca206647eb846909462bc42828d1118b241f68a8917aa08b057c6e681df1ee53e4e0b090c90e42146a0efc1611f262e9c972853f0a86077c28584a31ec22df45278af118b225244438f5112893e4e7318e25149e37964a4915109c5293e9e392c1149d37360af81611bca373407e8e5103323e1e7eb8aeb15e22dac62c8e8388d225144a483b1076a229426484452ac9373686a8de502be058400f8e831b9a1f9454594690a5e34bc4cf935c9b9b23f46e680eb01ee3e1c9984dcd91fa3f940568fd715522bc424b84a30a12221c43d8c591b5637327c3cbe71cb23e1c68a89529d07071426084171d7e3886a2b8173071e2ec4a32840a9bcb007c8174cbda0fa25125dfc06910bf13042bfd465032509f609f8ab4803f057c0b090b904fa22443948cbd0e4239a40a2813f0afe03dc00f83e51fad15fe39488911a2a2ad49328bbf174a2e9c5d48f7b1c4a38042db89471012217c375857e997b224465e80eb027e4cf265ec89125023a0c932427da17209f40af8cbd010a00cc8c592870a3532f685c815f038a411407e8de51ca206647eb846915d6) (ReplayFast.packedGroup 6 0x4932512c5e10a7e508c9454a1b803e217e11a885e93af006c1728263803e19e43a8816104c624cc77991b102320122131c01f04c625fe62f8a3c84c7007c3a884cd0b02098c8d48e051391133600f867924f63eea014c01f0cf208d44e4826320c5006e00d8ce90052007c00d874b0d1a058426682cf01fa343449b897b8fca2a2c412493791fa22be65e920c899b058401484cd115e24dc1aad459174e398c1aa493792f624dc00f801b0d1a43b42aa852f151635745bd846292f7105c00f8e210d3124de014816111fa15fc2499034915f006c16744cd80360b4a1aace25099907ee9be8698803707ec4778161003e006c34883551aba15544a293d118b2206e0198e08803722bc40d801b059522be0fd835528d10fa66118c1d17ce3894641848a83f707ec1f480331036382c0b6801f0d22516429f80ab083a140c2d191db0365206e019816100520ff44eb8ccf0f4b00cc4df825d0cfa345434ace4b1016306460e8ddf1c4a28ac4a288392ad919f603b80f903310ff6019915d18462f9c72c89bf04ba254c33e866887d307ec1658eed00371a541fe89d701fa006c8a18ba307d21254581469587fa275c00f875100521a540b0801f01fa309c32f867b0f372bac7318af119fa377c5d38c590506150c2238c368cf726fc0ca8147297d197e00a80172a320a0a1fec0290cf63bb40b083fd01fa197c7318af1174e316491a85608cf7007c3a8867b0d2b05b475b467b80521eec7b680fd02c200a432fc8fd197a0662245d24d1f02122a1d6cc19184630745b58e591c4a0eb42a1834b129113360418f8112a2493412e81992582348a0fdc355099a04ec0bc817302da003c0fd865f0cef020c0cb8dfb28b1197e00f841726ba1a6461f41fb83f60b2a266c3550cbe07ec019880b18463964a2c8efc83f7275c0b0802921ea006c5d18ba7175233f46ef8e251c0229d44a8924d091643cc40588070f322c7c3da841b0d821afc13f8ea10349006e0b089d7005214fc2a1942308d22ebc26584cd0cee306460e8a2d19fa377c0fd8e25050229d4512801b09161b1c57f81c68cef202c00f90f3100e1ed45fb86c10d7e52640ff465f82c200a41658f0f1dfa185e01984ab010651645d28ba71bea398c712822f04ba065c0cc924d1f02122c00d81411569157e47e8dd887fb56340b0435582c24b44014c01f02ca19e40bf83550e9617d430b855f0b36155449b802f21da0b4c2c085850cbe236c167954500524d844258847026240dc06a82c91762101c1fe84bd1fbe33222afc01f0e9619e44b286730cea17bc4e485f10b02160c2c2855f16261ae441a800f12f655e230bc355003e4ca21aac3550c2e378c0b046178c2e0d54019881b02ca05fc3d286770f5a2024858801f02fe206c1aa86170cee1fa465888ef2b3e1e6a33bc8ef003e19e40b08e990f4e19d230bc3550066418470a4355903605840b2867706aa1a549064561a5ae527a26ac01f0cf208d430b867b0ba90d5600f881b0ea219dc26a816102ca05fc47783550ac201a411a810b1fae10c406b88448ac3007c33c856102c1218e2a992769037007c33c8c2518aa160c2f689c90be232c4085957f26b91e9e2f68cb12afd1e9600f867902c201a44e48e990fd249dc65893468d2b19dc26a8165197a058233dc553278519de26a81650b2f03f4165456193923a649a3927689ab51d400f816126320d520e2cd152ad903c6327837328fd02fe7708a5e812b04ec9ac401f82c203c404a8165003e02fc75a40f1812a05940b0867701e213542c640f1838a025420e81610b2e03c407491db0336069c1978327210e150a193cba3174e2dac71283b1128a0de44778fa281e319ec04a81610b2e135434a82dd003e35a40b281c50f4a143428387a717462e9c67e8e251f0225144a484e311de23e42b088871a2220b422181b9156e0c9c40d813b136a00444318d1501e22ef2431c1e300e615c4552481b883a06cc0e68e3a8f4f007c0b081c5012a05942cb84d50cf61a546b482dd0f4a141c286841d0a860d6c2518bd11a222df459d8561128a31446278cfd16d6377c77a881b0f4e06cc09d89b50022218c3ef8fc090c7007c328864d0f861ccc2f447a79c7602ec3d3481b905248bc51382ff11520eb23d3cb3b16b20e2c1d883ad020628ac42082fe8ac305840e2801f012a05942cb84d50cf61a546b482dd0f4a140c3d38a8b11de23cc47c8799106e206c4da88e5116622c431b8a3716fe15848fa481b883a05847a688b511c91e9629f8ba317422e9c6ef8ee51c4a3e044a2894922f6138c47788f9110e32244168b3f0f4a1f0c3e4841b0376289c6f787ab8492280a3d2c7a5027626d415782b10022091c0f18d148f4b377c20e81b31c7602ec0e684430f4a092c12490f08f4b0b1415781030efb055c68a467b82c202540b2801f0f7a19ec918803307ce1c56443887b1bb2308c4798e5907e519ee04a8165003e1ef40e28449900e30646118ddf1cb228ac29f8543089214342838d9289ab02540b28e0f003d0e1e443917b070e344412489f109aa52022cbc09502ca05842cb867792020c8c00f45ad806637622cbc01f012a0714211859718b6396429f85430a06145424994690afe38ec0ce87768b2f02540e2859728d2515c3fb89b5013a0c14a32839e8b2f058404a8f5b02c90f9e3de82958066))))) (q (q (q (ReplayFast.packedGroup 6 0x308c10c8b35079508ce3c991f8805f006c014814d046600bc135803305d24ed407e8505205a2bac7318cfd174e307475e8543101225647b082bc85d3122c174879e84d7122c1748701253a30d48b683f5150608cc017801b0052007c3a8834d01fa40b47318ba70a86124c5a58e4d1d3626a44cf81fd0d722dfc41a826b11721dfa1a6c48b0f3d0ba6119802f02c2006c0148901128a316c5f3902d0f4a165a119c0290916006c00f81610d1a1d2c545897b059e0b4c589878d0f26370c1aa90491c8212f44c283d3177500be01782e9005e00cc00d8029046649fa15ec7b50d6108ce0b0801b00520af40358077029a240400f82330182030c1638505069a316c6278ac31cb23bd41f585430c9a193c7b086eb10ce4c021a6c01b1f5e0582163ccd50a7d0af60199286849b37cc5f1864c846700cc1268f54805f122c11982cb005e2a0c61a88c90e0207f48b68a33253a568a119c01f0ea2122c165802f150630d4380916d253a42d435c8dc30fa6375a017c02f02c2006c014814d120239143da87af057a40b44c086ab15d6142c14f8233193633f425080030d8a0a0215ec029003605844808e450f5e1ed400f80f7046614fc72e8ba317ee377c81242338a16141414f84a1057a36ac0ff82c721323782017c161003600a40a68901005e142c282829f1b26111c4b78da8805f39dc4c0801301d6007c29f8e77174252fc71e90b88053006c0178233005207e60198fb2805308cc0fc8161003600bc0a485111ffe2bf473b90f9174e03a407c8e2500520b1c0368ab4846700bc00f867909161d2c54587e1104a2c4c3ca85811ae22e2c1198e9a8577063457e4029805e0b9401441f9803e19e4245844926ba1f9c3f68583218100be00f867909161fcc017874b12f62c4c6e1876d0b021c3415d87ee805f007c0fc858d005e0d348d487890ea10d36245851b0b1a07e41f481610036007c01791a901fa309c39b8069069a30443e8458d87d216342bfc03320c107e61f4801b0e7215fc01984ab010651647bb8ba5174e2ea46fa8e631c0208b4aa481971012011c3778b0703f115fe245851b0e720fa40b0801b0afe03a435586971846316c64d8c6c8aff007c33c857f09161fcc28d816118ea475447285ef2156547a39cc48b0fe61126245801f26ba160c496900122c50fa600f8679003605841f4802f0e7246a439f842f08921e2607e8a448e7f122c3f9862b26b91ce624587f30c56007c1f481610cf2006c9ae842f089200cc7d4801f0cf20fa424587f30c564d74224801b0dfa1ce480b90ab2342155c34c951129d91ce600f87a68c57007c2c1892d0df9180e0558d968b1b007c3a8858c805f007c39c8581005d17ce2c18b748b1b007c9ae8583005d15fe00f817b012e16144e48c431e11122e0b08ae50035112600f801b0ea208d4260900b1b720dd483c955887d3007c04c8b2284c71534096404f80663e5200dc01f009e1d2c131858d00360fa4224862b16251126131858d009e006c00f83e9034e2a2c23143e982c20fa4131858d003605940278a8b003e1d2c3468629104a1f743eb8c690c6e22cc472882f21c10fa6131858d009e007c545874b26ba24bc19cc99f2411006e0b0804f003e1a34131874b00360ce41f48449103e06348a18a8b104a1f840a58dfd276a2bc4286850718b236ac245444987d2013c00f868d04c62a2c3a5801b0f2a0b64412808328b21f845d3814b1d950fa619c804f003e098c545801b07d22e2c11a84c12092118a1f4c01f009e1a34545874b00361e541f4882508c6052c3d687d700d21a646348197023218dc2e58ae90bae15ac77a864a867305840278263003611242bf85f31bfa398c5788ba718b228947c08951067117ce545801f0e961a343ca812f05b220943eb8c690c6e233430180df229617ca2bfc01f04c6006c2bf8b8b10bd15fe00f804f15161d2c3468795025e515c412846328d21fdc3eb869901be31a431b426384c605840b288fd2b06006a131c16100361454ac8801f009e1d2c34682630f262a4439f456396ae0e2a1f4c01f0d1a1d2c2a68795147a007c3a5868d217a43b4973954484c7058400d851507d214fc5d38e251cc625144a4923511de23dc13185150a7e2e8c5b5818d276a4dac1da813d0286005c41e8c2c84c7013c00f879504c6158c0748a3d044616144b28cf68ac7007c3a5868d217a4204abf954487d3058422488fd0036007c027868d07d251e4034808304423f442b590628893007c027932887d3013c00d801f02c24ca42b1804f003e4ca40b0801b0a2a1d2c346857f0ba6124c2b585411f323f42027c01b0f120b8c0b0804f07d2059400d801f0ea248445a38b7b15060fd4464870108912dee3de88071c8a30744798e2517f52d1e00f80a90ea21a4492f8eb6809f1e241f4801b02c20b8c027478980360fa40b287bd1e220f9c6118c1d1cb22f84a2c8788954b03446884789824a007c3488165015610740d9813b02c6557c6538cb10b9e1e242b586370bae192a522c0332622202a1f4c3e905ce006a1aec35d081928d6019909a943714543df8e0693af3db46fe43e98036275c70783e90b1911266ae87d31af62dfc8668ced0fe90fa650d801b13ae1ef40b0844907d2201a224c01b13ae1ef42244a1b8036275c50d87bd02c239143de8e3302c21ef451280b91c86) (ReplayFast.packedGroup 6 0x19443ae80c3297e010c1f591dd1156517c8f99584811b004c02294bf011a030456783eb16823a5a04ac01f046a105c9ae8cdb06ea39f425a938e805f016c0b0801b003e15ac04a85d7005e163c34882210f7a117c5638c1d17c21924325890111fa04ec20c81b31ada024c072897d1f4614ac43a833c88bf016c3de801b02c2224c2568e2b003e02a434885d700b610640d9813b0b0d08862c7801b02c200bc449805b1dda0884480845e844300bc00d80950b1e3bb4258801f0d220584449805b083205b40d98d6d044203947a6458f803605840178893012a175c2b5805b049a16ec7b988cd26ba21c443a858e8b770584017801b112602542eb856b00b6007c60a814b0c963bd46278948849b24040a6824c8443140c642852e80bf03940b98fa2805f025400f802f0d2202ac2118e5700be037c007830512ce4d72017c02f012a175c2b5805b02c217049ae887110ea08844668f7300b6163e2eb801b02c22a7c2c785ba8b8302542eb856b00b6007c60a814b1cf20f9a017c0950bae15ac02d801f046a00bc3488e571dda04ec3de85878b0e192a017c0950bae15ac02d801b02c2146c0178f73119a4d7454f858f10e221d42ddc52f257236822c7c1610f7623f432485879dea5132017c0950bae15ac02d801b003e30540a5864b17ca3bd45f38c171bfa065c0ca95010026414c5698ae1011a0014017451b82c2016c110c901029a08843264311894a150a135c787288908ee0b08e4f0035025600d8e47012908de00d93f302c1025600d801f046e23349ae858710ea162c04a8699001e35441e28557060a00ec31b82b3047502569ae8875012a016c0b0826b0066202c60e8e251f5e006c20b920701b909ae00f805b02c208d473e83c509260c448264237812a016c0b0801b003e1a442e085bb046e00cc7b9935d10e221d42c583c50a36003c182803b06e2115c20b84c5120209ac54f852d1f6a376228dc03300b6058445b8393882e0e3c7f1811c846f007c2dd85c1012a016c0b0935d10ea162c73e83c509264134188800f060a08dc01d43118726047410dc9012069047620b94b8823724040a68650812f51947f1409582c24b4402dc1610036007c0b286790436224c02d80e9025a046c2c2851b012e163c04a88ef0ba6251c3878c5b06222f9c3d6819502763c5a04ac01f0b0a025408e458f803e19e462b451b80b603a400d81610436224c6738164823b059400f8679003619b433887ad0fce1fb409d8c2b0d721fec6214095803e161407481650cf2118c338811d0c3a173c00d801f00d23b0c085405b80b611249cd405b8036058410d889302ca007c2f3851b0bda0fd402d873b0106163c3f980950c29163e10d801b003e016c0b2870f02c2224c60a93c080b7146c1fa85f10bda17bc2f3801b02c2086c4498165003e19e402d85cd00d2042c0199359278204ec2c7405b803e19e42a985570aaa1ae400788350fda26ac33a805b0e19179e00d81610436224c0b2801f0cf2146c2f685f107ea186c2f385cd0e1e1cec9e08083012a04722f3c1610036252462c8e01003e01a40859359158e04ec08e458d803e19e42a9855724ee468433a451b8036058410d8893003e179c8b143f5803e440a10dc01f0cf20fd410d80e9025a02642c2848b07a60fa662291d487a7007c2c2809902ca19e400d86fd0ce21eb43f987e70fda05f485786b91cc63bec621421b87ea4e6c1fa801f07d2086c2f883d30051086e00f867922c61f9c3f68dd504350fa600f805107d2458a1fac01f0cf205941fa812d01321614231848b0ce23c5c28d93b124ed146e00f86348917007c33c903e88c705f405b817a87eb11241fa43378dfe003c41a833700cd11260b0801f00910fd600f935d0b061bf41f48dd507ea484493b43f5803e19e42a9863525ce18da1f4c01f26ba160c33c8051021e42fc034861924ed0f4e34c9103068f007c33c801b0dfa18d43f6875484671f9c3f691a904374eb435c410f803e52ca028c01f0cf217bc2f886991aa100be009810e8053007c33c945c8037122c00f80290d2200bc3a58a8b003630d4119401b805200bc6b48051003633a4288816502b605844808fff298e0b1c5d18ba106fe0df41bd8b6b1c7a086c3479005018e534a10dc01b02c200a40178ce90a22014400f81651202531c0ad8fff174238f41f7885b1746377c163837f28de52f2028c01b005200bc674851102ca056c16e8d6902c224047ff8ba317422e941638cfd1dca38f46fa8b4f07de0f4c255900507d249549ba821b22d201f41a38e9d00a10fa60b287c30f9206f40608f571aea004c6f78299044d086e2458029005e35a4674801b1ffe2e84772801f05ba05949ee83cb0496079c10d83e90fba1f5c35c86bb15b22ffc39843e9805e00a4245801f0d220b745458ce9003605846b48fff17423b940b283cb03ce07840ad93750a2249544808e3d07a640145d28b4f1dea2e8c67e82c70e96209458981bd1ae23d5c2b5801d0ca6235c455945f16ba527a1e9c029005e122c545801f0d221d2c05592e10c5e118a017c02f0066058400d8029116e05921a6ca831962274c9b742e98066007c348880b18463964a2c85430156108c2498ff51cad00be0b0801b0052059448083231dda00a60b0801b005200bc15ec5111202337a135c5110f7a00cc1f391011c0e)) (q (ReplayFast.packedGroup 6 0x46600f80990cf216140bd85ba80c7007c0938a3d01320464046801b02c20cbc0bc85c10b2e3fb43d6852f040a0a1c03182030b8e179c3aa862d0c69179e00f86271aa1171e2978833125226cc82e88bf15010a1e14382c8840b02642c482048b8305e400f80990cf216142ddc48b20523c5a2d6c161005e006c20d95091b1e55222cbc161005e00cc00d8ac7278237646118879110a23cc5f38d230cfa26fc12e8d1488e322cc31b43eb88e20faa093c597024d081619781790409165e0468161005e00cc00d8e4b101622146118c1d17ce389433e89bf04ba163e0e28944849b05340b08901005e006c126864d10f222145f28ef517ce313c33e89bf04ba45446164337940e1dfa174c32f19b6166212dca81145e34ba093c01f0cf2049c12d80a50d32171c8d085f10fde553212dc08d0312082600f867922fa46a40c24189803e19e4046801b0aa6155c2aa85bd24ee1d548d08ec10cde0cda0c2c01f0cf218dc2f785f10309049e093801f0cf200bc0288189014a1a648d087ef235255341388c308313007c33c854d1b7217542e9800f2342154c2c0825b24ee46a484486b8824f023400f81270bde17c402881890d3206120c4c01f0aa615542de92770b361bf20c2c01f0cf2006c8be85cf0eaa160c2c286d1106a003c425803a824f05fc00f867918aa1fbc22491a905d2218c31b408d9dda02340c280e9031200a40178185024e0b2c8ef8161011a10bc00f823504121c3c7d487f30c56007c33c90172342161e01891088413049c3f9862b003e19e40b0808d005e10bc11a8209124e146a104c029003e19e40938235202e36e48d04185811a00bc0c282cb01fa062693f816100360624816908f1cc6271c748418982c2240400d8189138e40d20c4c02f01da03e400d871f0e2605340b08901003e1c846f994bf18b6313c0228e591dea499432887af17dd0616093808d005e007c11a801b0cf200a43f9818501fa12c426a88ef23aa15548be81890411146e60f854d2211135601780fd003e19e40b0801b0dfa3cfc2c08195185e07f2258c7f3003e19e4138863707a642ac8d241858fe600a400f867905d209c48ea818523510ba600f86790dfa19cc2c091a12352522211cc01f0cf218dc2aa85f30b19049e0b08ae5011b3bb409382cb101600bc77680fd05d2023400d801f1832308c67e8be71cb2066433d85430a7e005424c84a504722eba174c08d02c2049c79942378a1236aa093c01b024e0234017801f138e0b2c07e8e510a862e8c5d38b6b1cc608da11cc4cb04f5049e0b0802f024e251c62d8be718a22dac046801f059603f411b8198824f02340178239024e191c16580fd24f908e60468161005e006c389871f024e1ebc323841b017252d462d8be70b2e0652093c01b011a0584479802f003e0b2c07e8127296a314462d924f16d62f9c11bcd5b0cf502360b0801f046a006c33c802902fe31540468239046e166c2aa81891e7108de014801f0cf208dc33942398052007c33c816111de3a6411bc4d50fd21cea093c161100e30646118cfd17ce0a0c140819503320054062803f270d023600f867918aa05fc22486730e8e49da02dce63095a3a42017c01b011a12b40b088932046006c0468161005e049c44980e900b608dc323933c846f023411b8806811b00bc093812f00b6023410dc7bd13ad02360b0802f024e03a402d94cd025a007c04c832f082e05e47f1841717624aa4205402f82c2006c01788ef012a0234017805b0036086c11c87bd0a220ba4204c033095e381a174c23902c200bc046821b003e1a4421180ab00b6312418b837504d309046a34239811a0ba4776421b803e1a440558e57081226d4182839e811b00bc47781610036023404ac893095a408a046c161005e23bc02d808d0f7a12c4998408d805e016c0b0809511de086c0464095805e016c46f8d5d0f76025401981611cfe00ba04ac161005e23bc00d801f046a3dcc11c809510f2221420b81610036201c60c8c23183a377c72c8e2514ea150c4168493064a09a41bb423980b600bc3dd9468812b47340b0402f80b6146c3de8095005e058400d8239006612bc70385110b0e224c9e045878832007c34880ab1cae058c65385ce847308e400d81611126146c02d8b811ee508e604a801f0152146c02d87bd0d2200bc0b0801b0846395c09d82390a22161c4048e07184630742498ac31c4a428a2c3c01f0d223d9c00d4239803e1a4405484231cae058c4da8ca724f60c1411c803a8a3702541748eed012b058400d801f012a305428d8893096252a228dc01f012a305428d80330b0d146e04a801f182a146c2c3c8090962308a28dc01f046a00bc00d870f1ffa18942e844b182c2016c00d8e5908be201c60e8e2521223e0443c88851059117e9488311061b0c346d542219756316a04ac23b012a086c110433b920216b210dc01b095e016c10d816084430254019805b02c23ccc20b801f0a5e4d7466d840d01ba0efc83a409580b6058404a8901011b088404693308443058402d89010a364cc400d81610442221443c805b029a240400f8be7158640b40cb833b018652fc02183eb23ba22aca8a945e811b0584480801b003e3964950814d17ce2b0c816808d032d088602d814d02c2240400d801f0e4237cc62d8c4f17ce2b0c72c8ef5205a4a84009808d0a36) (ReplayFast.packedGroup 6 0x117a00ec01302ca00a416c8083059e058400d8893095a00bc9098149174a2e9c5a78e631c4a0d640c786d5003a030407692fc818300a43ca801f0d1a02640b2802f059e05240b0801305b2020c00d9213174e398c0c78893095a2e945a78359003a2db45d08e3d0a22043c7aa914b01820fb447783f5231e19d204cc01f00521a3467585ed04e218dc2de866c805f006c00984ad02c2059444980290f2a007c346802f08620264499812f19d60b640418fc3174a2d3c1ab83171a5605f40409352813305840098165005e10c40fe801b095a224c0148795003e1a3428a808d11b217bc2f685f1174a33ac5a7882505b22a5c04188db06ae166c41a831707be160c0be8cd9001e2904015829101c2338413a402f83fa00a43ca801f0d1a00bc499947d025e33ac412810f150e030c04c412f803e00a434685ed12ca0204336409981321ae2061c10f003e00a4a3e87950036154caa283f511be18540be800f00561b7c4c1843d09e6282c14840998052007c346893302ca160476b8674805f00a43ca801f0d1a006c0b0808d0bda33ac6f688248027030c00f802f002604940978a3d01320a1c00f80290d1a1f54854858519d6154c2e64013805e030c0fe801b02c2004c2888ecd174e38947d780df8052059405b87e0802700bc06180290f2a35a404b828700521e5401780971ad2007c346841700261f743eb8ceb0d720acc2a986990c6e0e3c06f935d125e3cda04bc029003e1f543f08ceb00a20232017c1fd018600a400f868d005e03a40928a3d013206242c280970dfa02dc1f44189803612bc07cc14b1cbe065204bc01f013200a4346858502fa122c78b402f818607f400d8161012e14447668ba71c4a3ebc0fe8029003e059405b862b26ba08240fe8165016e00a43ca801f04e200bc07c4097818600a46b4809703120a1e0b0801b095e150c5d38e631c4a19f412e89bf296a163a0c4c029003e0624104c5ed19d601420c4c0290f2a007c1388188812f00a46b48795003e08241438ceb00260b84193809711be0d1e6bd8d5d1a5e2dfc5088a15106a26b42204097882e025a193c02910450b8600f802919d61a3499b8698802707f40a581610186006c00f87cd0a2a23f40098ecd245621e44428ba1174e3bd46f48e631fa252b452e825d114e3c72143c0291ad21e5410481fd0296030c00d84af003e1a344128287056601a473042b3803e00a434688cd26ba24bc66d83931aa10a1e0b08ded0035082600f935d0b0624c437e41fd80520b3a0bdc58502f63c5a061c02905b1004e0b0894719c6316c6278be71dea065432786510026030c0228f54830b0b4c014c01b1c8e00a2068c01f01561a4431b917d03f9018e3de93ca805300a403180d102c906067cb864e805f007c33c80b702c2061437e86730b0216148d481810c6e036c2a985550d722394458877e8053018c0148fb300c600bc01440f9830a236c3158b74805f006c38f871302c23ffc5d38ba91c4a3804a7f95088053018c014802f0f7a165a017c063005248441708933003e00bc2f880510d320d1c2de82090b0a28f2017c933003e06240c280e907a628f2014c02f00c6006c014814b01f206346fe93b5221e2bac731850d0a0e1c4c38f8cfd174e0cc42a18bef24c103e603180290f7a201c031814b0f7a0584017801b003e308c60e8be7166a2f8471289bf032a065ca5a80f9297e0114020952f0ca2192c15585072ada4394781825681a31ef40b0801b050e5404404905321e61c7c22f841b174e3894068428782c2006c13ecc23183a39647128233a51a0346a5a80d08053018c1728028824f48d4a5a95311a4500a6014801f024e24cc0c4897f0309062685386fd0b0246a20c2c01f0cf208ca093d21100c5023600f8679089218dc2a985570aaa28643388a9d0d99018e04681610036018c0b28127095e4f2c2a187b50f5e2e9c5d48e251c02489ca844127803e018c0558691011a00bc0b0801b083a05b40d984af01d2476c2a1832f064d018e046802f00c603f40c28189011a018c0c2827d024e00cc3f9862b0c4600bc07e816100360a1c09d8195185e536a143c01f0cf205847d4901684fb00bc07e816100360a1c6118c1d17ce389433e81950332373c01f827c850f00cc00d8ac7244e32fc3db85ac849b007c33c81610ce63c5c2c19546830b00bc03180fd011a006c1268127003e19e43118c55005e018c07e808d0066006c0c287ad158e30646118b6b17ce3fdc9bb8194830b007c33c81611d323ce2093c02f00c603f40468127030a06262cb902d0f6a1ebc73185ad183a489a0c2c127005e018c07e808d0036007c33c8189050e1fcc25884d5149247540348555030a1752143c12702c20234139c03320c9062600f8188824f00bc03180fd011a006c093824d8b2e1ed43d784af1ca2150c03b806b17462e9c67e8e631d7a26fc68942058d6e09cc3814127805e018c07e801b003e049c3d692772672154c0c2801f0cf21752093c01f024e06262f880510d320612093c17f003e19e40938c54830b007c33c808d003606240c2917d056505e600f8679024f11243394119803e19e42f78ef30ce5018e0b0802f011a006c00f812701d228f401e80630232165c480814d205a423c3da87af15d22bc443c88851c7a31648a88d231e3a2fa45e7824d168617a4a2783eb1555))) (q (q (ReplayFast.packedGroup 6 0x614009801d02c223f400d84af0a862e9c7318e2504ba3e04a9894af0103348c960866880b3004c0c692e9003901565b583ae80a721e461640519446258c17f40498492091c651402f866234d481e401d82ca004c017805100a6477c02a9361005e006c256816102ca224c009801d005201243f0851511b22e945a7805500d20d5c18b805308622e9c7128ba316d6007c0c680a31a4a1d244a040558052012400f90a90aa61f54675868d0ba9014e02880490052007c85487d519d61a340968585217d014600f8029009242a43ed8b130faa33ac00e80df0fc21a34061808c8093006c01784ad003a05940098029003e0124387874d19d632cc3ad94590af62e945d381bb036e37d47318fc7027a2b2a024c02f0026059400e818d0036007c0148049162616047e18b8b290a2e9c034810b1cc6063c09d93be8093006c0b0802f112600740b2801317163f0c5d38e250092014c4a088ef0c460142029c01f276d012600e801302ca0124014801f0d1a2094543818d02c2006c0178fc3174633f41988ba71c4a398c6ef8b6b1716224c029843107620ed44a0837905de23bc02a814911f6063c03691b280ab007c014868d099a1614040834080a7006c00f8029223101260b2801d005202dc314801d02ca02dc009801f00521a3400d8161104a2e2c54b8f730092188c774805182ca004c00f80290d1a19cc61580d31b7204c2024c01f011a236c2f7859b106a160c266402f8052007c0178165002600745c5874c805f00740b28013171600bc014801f0d1a42a42a992dc806304f4929402f805e014400f80290d1a00c458986310b02507c2084031805e0594009803123be00740c68161003e00a43468825171608d4024862b00a63ffc2178bc880a7007c11a805100521a3449986730c66485a024c01d02ca006c00f8161016e2a5c77492fb0df900c600f80290d1a098a017c01d02c20594009801f00521a34018802f00a62c4c3148581141e10bc5c586fd009218ac11a851a80a70074018802f00a2059400f80290d1a058413886370dfa19cc2aa85810b06020441a90bd141e2d7a018c0290fb6037c5898096805f00740b28013003e00a4346802f162616045c591ac805f014400f80290d1a09c431b810f0b7e1bf200ec16102ca004c00d8029003e17d400e870f0e9a33ac257875b0f0202640748543174a2e9c6fa8b4f14ee398c0178893196615ec0c789cf045a0d5c0dd8477008e1bd47b5402f803a00a42fa801f19d61e0404c85ed01da04b40b2868d02c200bc3158c55085e00c48d08c2b0b0d00c6014801f19d617b434686731e2e47542de85c3109653b2017c16102ca006c00f8029003a1d3425785f519d61e0404c85ed01da04b42a18ba71cc62e8471e80e90eb61c3c3468e9900a600bc1268513085e04ec8d083ef031e00c418b8fa480a7058400d8013095e150c5d38e25295e398c5d28a771bea2e8c6ef8b6b07620ed4920894110f201544b18053045e08b40c781b7008e02f468b405380ee01ac17f8053166d01564e68a2313da3d02029cf9b07022e5200ec01f00521a3400e8053162618842c087ef18565212029c01b02c2014c449801d01d200a40b282d301063f0c5d38e631c4a063c09d8055086228ec2b3405580a6059401482d30106007407481610026007c34685f5104a038400d8fc3174e398c0c7813b1c4a2e945a78ba319fa12b4449810f025a016402a911d184a475453386d5106e0b244ee824504f50386029816500520b4c041801f0d1a17d4412801b095a058400e80e900262a5c7b991df0a864d845d394851cc6063c09d80e10c460932070c01f0b060464a6c4053803a007c014868d00a2014c58986310b02507c3f74053803a0144076812d01d200a42fa816102ca006c00f868d05a6209425780e118aa150c5d18b6b085e0ed4175805300a2007c014868d18aa17d431580ed202e1fbc4938a670a361a6406a82c9085a0834240836e81db00a42fa801f0d1a05ea070c01f00521a342fa882500a2007400d8161152e00bc1268053a34230ac6dc402f805217d400f868d02fe057a00ec0290bea05840b280130036007c00e8893095a00bc5898581290a3f0c0348ba3174a2dac5a786290cca464c02980fd13bd014e014801f16261604346861f0c5e4d747ba866c8093007c014868d0bde249c336402f8036058400e88930052059400982d3010651645d38e631c4a00bc07e8431031e250409d88ef0acd00be014801f0d1a00bc1fa935d125a16342e5402f803a059401482d30106007c34685f5104a0584009801b152e236c7b980fd28b22e9c731818f027605e42f788350b06012433a401d8052007c3468051005e2c4c00e87ee805f00a42fa802f0c56014400f868d04e218dc11c90bd26b900be02880290bea007c3468179003b05d48d086991b71004e01482cf0036004c256801d024a00bc07480f8805f007c00e8a3d0b0a04ac09280e9002600a400d802f0e9a33ac5f8813b234205f450b908a805f007400f8a3d0b0a00a434693a90052007c00e8a3d0b0a5214346862300a500760148d6903fa00bc00e80290f2a007c34685f50fc21f5485480df011a33ac061c5530cba172a060c1610036224c28a88fd298a236200ec01d005235a40fe802f8296004c0b0801b112600a416c808319c6065c15b8e63174e) (ReplayFast.packedGroup 6 0x13464d857105aa39641168cc10a790136009927500b2020464b804d0a7a222c04593fc8053004c8918cdb129a105c014808d8d4605fc6a28fa71f4632dc2818f451fd212ea014c0132246336c429894d12aa00a403484170d0e027c3ec808d196e124c25e84bb0e5e0b3c07f8097032204ec0a38fa7222a140c7388bda812f004c5758aed1a7a37d465c8ecf22290236009912319b6214c03484171762388c4d0938f1e3e2afc2068467060a00ac1e0836f056a120c07f8d2f0322436c93a4059802601640c88aeb1a7a32e202cc08d0b6201645e0408d8026181c3268d291bbe2f7a045c50914aa29446d58963139a29dc64a8a2281032e8c02ccddf24e901362db8bc7178a396463c853d14aa273a014c417003a2ec4891894d003f518466d83bf08190076181801ba8c2448a009c08102c2006c0098893003a240401480590e8633a2009c0590102058400d801d1202004c00f8029011633a416e815b0a223b345d18ba1174a2e9c67e8ee51c7a37d471280df07de386404b8517281e0df404c870f22d2010c02687c9176608ac14c827b020653544a0404d8102058400e801f00b200a40268793018233a40ad89010a220b7400d80131d9a2e8471e83ef012e145c70c837d01162e946fa80990e1e45a40218ceb140e204c5d38e25295e503c77a8ee5011a0abc0f382450efe175cab58652813302040b0801f00b200a4026879301822a1c6748511003a056c16e801b0d1a3b345d08e3d1c32025c1be940f1dca037c77a80ab120220943d687dd0fae023435c8c6903ce1aec2e68ed10aa1025e7b9804d813205840408fff17423b9406f8ba71c4a3bd471e8ba31bbe0074480815b00361444163801f00b202ac014868d009a531ca07837d295e490443c8799012e174c2b58e3508361f2432940df8026020400e824b0f864f7204bc01f00b202040b080130132144400e8901009a531c04b8fff174e389400d94af10f22e8471e815b281e20b455b87991746377c92082c706fa145c04583ef174a37d4014870f19d645a43ad804308360ca40f38320812f016404b404d811602040b0801d0132056c48085111ffe2e8471e83ef062e2e9c7128ba31bbe006c163801f00b202ac060802908460b7402687ad0f861f24a558879110a0dd47f184c508ce03844118db52482037a070c01f00b202ac211808102c2007404c815b120214447ff8ba11c7a0fbc18b8ba300360b1c5d38e2500520b74045804d0f861f24a5583751fc61314241847d08ce221443c87ad0d1a377c0608d4724822a0406fc41b13d61e6451183831a390136014805905ba108c0408161003a02640ad89010a22004c7ff8ba11c7a0fbc18b8ba71c4a3b945d1801b003e02ac15793750562495412581e708ea013468e8d75295621e41b8832905d62d0c5668b7681a3511c50040c1a23e020204cc02900b233a2046c081003a0f2c7738ffe81170164014801b095e0b7202cc05900260074040814d02c2006c48085431ebe2e845d38ef51cc638948168df3295e3e0407b80eb10f251ac691811b0c9a2f3c27d40598052016404693730035020604580c11d56006c0b080d11126007c045802901822a1c0408099034e1e4c16e84af0a862e9453b80e11a9d034604580c1010202640cd81ab23b604547b9832f1d56195204cc01b00520304040808b05ba12bc0b08543174e38945d28a7711b63574068889301c2037c0d78941033a0262070c029150e1e4c00f868d00361f5c50388252356343a06fc029150e1e4c00f868d19d631a42ea40998036058406080d11126022c014879311b6357400f8081150e0b74257868d1ee6150c5d28b4f17423b94674801d036601a46ed8d6d06ae0d6418b82f11f462afcab688b501ca39bc2818637013231a43d6833681a3022c014879311b635745438081003a007c34680ab083a06cc4da855701a211c466692b9106a21c42e740c381725242060c23b00360204045801d003e00a434680ab083a0304061892f1aba15542ea917d0b9e1d342cc8065095e05a41b88543165606ca061c0c10102107400d8029018603a48ed8169065e0b747d184af06f23ef2061c1610182020420e801f0156006c045801d00521a340d98629136a155c238863711ca3334417955f0fae208c64940c18102107400f80ab011600a4159935d11be33ac409882319b63f8c1a340818116023404040a39126339a046c013031a007400f80290d1a006c6fe8aeb1cc62bc467e8ddf174e31640468793150e2e2c2a1874d095a209411a87d71a9d023600d8161003a004c198845f0a7e3e049468c8d0a0e280c64080b92a0a20b2040c01d030a0a1c00d8185095e0584009801d0a862e9c7318e2504ba3e0404694af128e21e4040408d82c20074009818506aa022c29788ef11f2519c0b0801d0036004c0c284af0a862e9c7128f811cc604ec3498195002203ac08694b68117023400e80c10115026600d81611126004c00e9255095247f43be91d08117030c02c80290146007c34680ab083a022c0d991db02420cbc46d91828117004c00e808d0f9a026428a801b0a7e2e847729255174a37d42578059003e04ec4da8d6725320ac400882490a52078c003872715a2022c8b440c39ee6028e0468099003a058400d8a2913163a1204cc059012f00a416e408d80b200a4674405980b2)) (q (ReplayFast.packedGroup 6 0x15242a38d3a82070c0c5fe408b82061cbc257808500aa066477f8aed0a263dec5468cd7029a3f540454103802603fc16740998a5e1f946ae80f6811b3d347d3839b218d019e00984af0202037a02ac055083e019c081808d021a026408782cb21ee14bc5418f3b1d3645b435c8a0716fe23bc6ae92c91e71043e00981011b82314462d8b6b17ce39640ca853f0a860ec405e84c908d24532086c055083e019c046809915ba198c165409985a6019e046805501c2107a02ac09900aa02340868add00ce14bc87b82ca80cf004c046809900aa040c080806711de25146288c5b16d62f9c8698069203d019e046806701320154081810d15ba0b2c87b8a831d363cec8b692ed0d71043604c82d282173b7c9234103898237040ee8c5a80ab019c0e8808d00aa40445d880c080ab026426082d30e52015449189250f7603f60f8880880ab004c0468067013207445d881011ac2336c2068fa701ba0de409d8db1032a518457582eb00a903e617587d081ef36246b58cac81d7004c3f2852f097a33cc6a68d8d1b3636544ec8d9d0d4a25ea04cc08d012e2bc462c80991cc62e9c5758b6b010a03aa076c013148e096c5048a051462268c3ce90ef11ce11043688c0e81d7004c0808fd71d06150a04cc09900ce07445d8808d202203068aa8d608133019c80880130926019c0e88bb1011a02147288d6119b6104c7d384c502fe0e9c35182ce80cf02340338099018245240758917124a34046858837109649cc034836f017605cc76f8403080e03dc220844301f103ae009810101d6140c819836f06ee0ffc07e40eb802603ac175884b11d622d40858f4c81d7004c080837700d203f41bc83b115ae2d9a060c013011a0404826852308f22e8c5d38b6b1cc60ec41bc80c11e9a248c48b8925106e03aa060c013011a040490f409980260234080809715d62dac1da82eb01320dbc1bb832f0026040404b8aeb16d60ec469e808501be3f5c64f8469099210e40768b5710524b4c399838a8133004c04681010926037a033c013011a040403388ef128a314462d8b6b17ce39641da82eb08f2040a033c013011a03840808099018203f41bb82eb076a2dac5d1806700260bac085c13b158903f60348db102e60f447a640e18026040404280971f0e037a060c013011a040424980e101be148c2608f4d1b8204ec6ee409980260234080837907622d9c5b58af11746314404b8dc10982452408580fd1dbe336c1af809908820c2406082c281fb004c07e83748217004c260810386ee03f603490d281f3004c48b8837124a040405690d31fae11a45758f3d1a222dac69e8b5916760ec41da838b05fe176c8a240f78026131c0768db104ce039c2ff8779059613fc27540ed802601a408080b1012e037c7eb801115d6327c2348b6b1c6e4d141da40eb811a004c080849301be130407084c70a8602b45d18ba700f62dac6ef8e6307620ed44df9281167a2d6c17f838b12c64e72070c493209a037e04280ac81830e74007409987360e6441a847924e5025e009808521a50236014808d0e0a336c02684170132025a026c41706060c140268bb10d264a9204bcdad06de13bc04b8cf2813302343828cdb0052105c1c683bf1e8a0dbc04bcc9d2099013676f8bb1082e0c1c182869325c6102c6ae859b071e3cc40268934811b004c0148417011a23bca938945060e316c6298be705aa39647bd8a77012e36b41c6840306de0dc47a28493209a01a4448951d0e5e479c07780fb01fe33c404c40978026105c23c8d0b06de01a476f8fb91d4502360098029082e023404b80c125c60c0c25e8dad29d60ddc1b7838f11c60cbc1f18c0e8183105c34983051b5a10047a24097802600a404684171122025c1818dad29d60e3c471884701820ddc1b78465065e0f8a060c013088622444a48c531ef6316c16a8be7092612ec042951d0e5e479c07780fb01fe02661178e311e35025e014841725c604ec34983051b5a0e34200844120da4d62046c013082e0f341e0808d012e110c25e84f306ee03fc034819915d62bc467e8ddf18b230dc14140978026105c5d892e3081a04ec76f8ea301fe1e6c0ca408d882e224464e894918b6396423c8ebf02e6019e7938f4c809b003c43682031f620da403340299d6200a420b804d1be2448c4a58cdb1e8a10347c48bb0809b004c0268029082e1ca48a78c191846306c6ef82d514ee234c891891710a6336c7c58a990a5e168c06e840d1f4e003c1e083bf027605fc008946106de01a40158db10926022c040822d045e03bc07f82551c260ad43d0859310ee261c4e6896103922bd45ca81eb0bb61ebc4f98b92809b00a40268059952a37c2026c0130052105c46988c72246245c66d804d0bea05fc6a286731f4e409c65b8fdf0bae017c36d8503092603fc29e8a0d0c1d013601488d3122e3e2c546912319b6214c20b804d0876110c181801d204e32dc0348dad092612ec1bc8081011a1b8402c408d8b2626c2026d12319b6214c4698917082e2ec478f938f01ba1034233906d06f20efca30836f1b62124c241872f10ee15ac2c986e1009900a600984172246253466d808d103a00a202cc059027605040a38fa70a063b340098ba3174e34f49fe84551971022e04b81908103004c39785491ab23aa4771405980b2143c29e8ba31bbe44ca02cc72f24ea) (q (ReplayFast.packedGroup 6 0x2bc45d38c590465077e51f81de844717cc32c82228c1f13d49ed4223882e03fc1118a870bd2140c6bd860d957a182e1818a3f06e1088e07f8515157a145430580ff0446064e51f81928447145420b849308fa15042998ba7071a398c1118a3f1f45182e20b80ff23b2182c51f80dd1aaa0db2305c417092615045d38e630c13088c51f8fa68bff34cc4a245f381fe17cc2ff8607950e1f8434085e90a064ed409d912d0ce618062c08583192633ac37645e98fc21a046548d890bd117fe07f851526d641ac9da853f18b6050c09e8ba31b9e2dac6ad8ab48be723bc4998cbd26d517c6249854317462e9c5b58e630762088c1bc95388bdf22ac1c545ed81ba41d22f4cceb0412179e2c086ec8bbb077454a8055059e04d466b8c031be20b4c0c5894d078710944d088c70585062e108818a8253107c094906f0d260cbc1e18917060e0dbc25e904f19e5004e69b80128bb72b1400945d999ba004a2e6c9a50025171ead980128b874eac00945c19a0e004a2dfcc9f0025029e053801285830b04009416b82d6004a196c32d00250cd619a80128b7b20fc00945bba0e6004a2d6d4f9002506b60d68012893b127400945a995c6004a2cbc72b0025164e6cc8012804f009c009458fab6a004a2c6d2510025161ea4380128af7527400941a98352004a2b4d3910025159e91180128acb556c0094557a50a004a2aacc3900250ea61d480128aa74dc40094551a442004a2a5cf15002515267a380128a8f435c0094537a2e6004a099c1330025148e3d180128a374bac009436786ce004a09ac1350025145e9a8801289f74c5400944d58a6e004a266cd430025093e1278012896355c4009448ba2ca004a240d2d3002511deab7801288e3410400944659562004a22fd0fb002507ce0f9801288ab504c0094449a056004a217c6fb002510b65f98012882350bc0094407a7fa004a1fdd41b00250fd638b801287d73f4c00943e9a12e004a1f1cfdb0025054e0a9801287bf4fc400943d9918a004a1e9d35500250f46869801287832a8c00943a3a272004a1ced12b00250e6e84a8012873342b400943939f8a004a1c1d11500250e0686c801286d3180400943558ffe004a09bc1370025062e0c58012868f159400943378d52004a193c6a100250c863518012861317fc00942e18d4e004a15bc7a900250ad665c80128567238c009429991ce004a143c8eb002509d66cf8012816702cc00942718c0e004a07fc0ff00250406080801284db151c00942678bb2004a07ac0f5002503ce079801284c7177400940ef81de004a12fc5490025096e2ed8012820f041c0094105820a004a07dc0fb002509362a5801282130424009423b8c12004a11cc60d0025082666580128407183c00941fd9ae6004a0f8c569002507ae3e08cf483bb0154074826105a506ae249812d825a066e66d9122831b10949718f4d09760e3c75f412d884a0dd208dc1b9269a019e17f8b3916310156009805500ce04b40878b25174e307408d80ff229e202c01981898a7e150c141850b0a0a111c6c94187810a00cc1174185901605e601982ca82370154096810f174e150c29f850502360b2a096c01300ce04b407f805502f205940bd83d915d6398c67e8ba7183a0a0c140853f1016111c26580331d1d05ee00980ff0a8639445d18ba7175201bc03d8d3d1cc6057e700815f032905e6033812d00aa05d6758801301fe05ac5818543053e02b45d18ba9130201bc03d8d3d1c02057a0b4c613002504c6117822d21d21bcc2d8412f974e2ea47318e01278e202c0198130825b0154097851300ce0594282850b02d205d41658085012e037c5758aed09462dac7bd812c82eb004c54481391d622df40b58e5f171905a60098a8901de03ec08081391d622df4688816b250246747304165811649aa0b0c44d0769057e009880b100e1c4438e85a92336182a098c013098203bc07d81011d3a202c403870f0e221c7420d87b115123c62097c2cb213a019a096c497006604960098d1116760ed41d8837f024a16e40d4854905fd0496009883d074632ac2a588590b61019e02a8067059e0494095c2d30026141407f80df0237128c08d412580ce046402a41219b2209b208dc11b2aa1043e08780128237004c1968af118b241f44a44119802614fc5d3810f9cc638945c68de48117004c72c8be7171a4992033c0550116019c08785f505a604642818513119e29ca08cca9319ae025c7318ba715d634f45b591a30a72124c24b81191ad61d6c00981011ac2214c87c83b121c60dfc6d58d110f322f442f592d282331a1c54987e314862092087c06701160154167810f0a06144c08d84930232130208dc1151526279a08ac1151ad5046600980ff01bd043e02a82cf00ce022c08782d3002603fc8168e63174e14e42498aed1ef62ba471e8a93010a468c24b812112ba25d44bc897714de1f6408c8915253a3fbc6974119802640b47318ba7234602145768f7b15d238f45758d3d121e3b1c08c818702362df2090ca930fc6278438781191fdd046e38c92d30bb22fba08cc013029a243c76383ed07de2ddc688837f16862be43cc83290a92097a08acb651b11043e758808b802601540338c03152a335c167810121f240bc8698aeb19fa2dac69e82812682183c3b283fa80cf022c03382d28117022c169410d8026) (ReplayFast.packedGroup 6 0x224c07f805b00f201b4110956d128e314469e839c84432ed468a814104c606545758e631a7a307411c880b0e3e153a02dc0ff00b6066204ac0311126028c256822301fe493c03c806d237e065404a882704422d345a98b4f16a234f47008c53174a31e44058807128e0c44389871f10ba466c4e5823912e648f42a74221806212b4449902301fe00c411180a3057e12b4449924f00f201b48df8195012a20ac413886110ba4e1c1a980c9044212a4639422181fe00c411180a3057e12b4449924f00f2025441389cf13961c7c226897318c631845da8b3b0a9e0c042e3832c812b224c04a83e104424932254cd3d04050f868e388a307bd0afe44980ff28610816341943d0411028e07f80310446028c10283e1057e40b45758b6b1cc62e9c1698083095a2bb45a791771d6203fc94f89de857f1f945438e1f0bd20afc30343e1895a224c169808317ba2f0c1f08efe840b00c405180ff0409002600481f0840b14449af90ae8147088c01880ff095a028c1028eb10c120b4c6fe8aeb1cc633f45b58d3d174e14e42868507095201e403682810fbe14dc9778049075512a66fe8aed169e2bac69e8b6b19fa03fc3ef85370c1a12a41ab83591a220bc4a3992ee8c1b220444695170761182611180a3006212b449180ff010606647318ba70a72140c5c5860c840b248c7598a870fc2187410285030a722e9c73186090e9a209437687830b02230c1044609959604ec30340a38062182405188931bfa398c5788ba718b223641889291249a251c28380b91a21182601884ad04462a1c07f87e1040a140c77f8069196653bc37645e58a8a05a2102c9330409088e01880ff0446179425685131ba2236480a87b10f6e2e9c38f841b1cc6154a2f2c031044602dc07f84ad0bca144c46c8ba71c4a36fc73182d30106063c09d85f51fe6181a111c031044612b407f85430ee602b2111c031044612b430482d30106187e7288eb08c3b24940bf85f50c0d1826018851511b22e9c7318dfd044600c4549851511b22e9c7318ba11bd22e8c5b580ff124a514c75980371ac2214c417858308e20ed41d8856700d20bc40c7813b27ee181c69187ad114a22a452e4223806203e4051c2d301fe028a07cc51529cd00c607f803101f2182411186150c3740b47318ba7183a186640588070e261c7c3d792828c2b1a0c01b8d61119e184e2c184708c1b1f945498eb31ac230a46c48d2f105e23748e44609806203e407f8609271a3acc70f87e1006e358446188cf0b0611c433682090bf21a62304c03115263acc07c80ff016e0b4c25785e5006e17d48d0900d129e181e75993d51ac103e601880ff01f22a1427d86070be503e6018841f03a203fc0298609124635ec6b08eb119b63c7c07c85ec8c1300c42f9841f00a6181e3dd80ff1d6218064038c2320d60e022f9c41f1d66155e549915889f7107c4928683006e014c5498d61119e3ac466d858323063f2499c43e5907225ca029c9250d06256a018c053006203fc2ab8199032a04fc0a283e517462e9c67e8d3d1c4a0a0c0b49503004634521f2d2650a7e34541f280190b85105647f84fb128a1ec472141fb90f22214691403180a603fc018822303f61054026c417147e01341b8441581fe24dc1968ba3174e34f47318e2504060654320894483f700c402980ff03f6086c1968ba3175233f45b58d3d1c020a041d88203100e1d842679398865b0c4429f854309322ebc26584c91aae0a020fdc65903f5088e0348af283f7105c018817f00a607ec971823503bd086e10d8cfd16d634f414083b10406133c3b2939884372e8c62883251b9d00c6029821b00a6133420b8031126607ec11a822305b7077c6bd4223882e476451f820d81ba003c18285ec83f7105c07f80331fd2202c2818c2317ce1822018c0ff0f7e444428a80a71832308c7f48d3d166a54bc01894bf003205a2029c0ff044607ec20a82db11de08348ea82d3106e12bc19685d1174e398c7128199032a45444a3807700d604fc02945d1a5420c442a085051a210cb61968af118b24544a83441581fe533216dc6810bea0834543820505a6140c7668ba71cc6065409d8f210c0219d2166cc9319d5083647f8513059a3b341694205950e17a20fdc22301fe081420b820d147e01340fd8370841b105c281860d1761081610680ff040a23bc4a28c5118b62dac5f38e59076a06640ca89bf0a86005c0a384af297d081607f83f90446083449b852f150e1f946978d89185233ac5048a0505b6081420a43f980d24e2411a42db940a33ac16283f9105e26cc38382da87f3281414c42c5890626b455d8cd2840b03fc1fc8edf19b611044d9883508860b4c3818205106e12bc12280bb1ca2150c03580771746345459e82c4882b463476f8cdb136620d438382d3095e394403482db90921742106c2230d0217d4106865902fe198433a420d841a24cc303420d81fe083447788ae841b088c2fa817f0d0203fc33985d7041a140c5d893b50a7e3f5c22182db17462f6c62d8b6b047252d46e783b5269e3ca2106c6810bea05fc33a85850b06160433985f10be6083420a80e511821a64007953f106908362eb85f502fe1a041b18edf041a0b4c2ea84af0a8a150c5068238841b1d34675820d0ef60b222f9cf4d01ca230434c800f247e20d2111c0ff15fa088c6fe82339cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c7a6837907622d9c5ec8e01040618fc403460995d6398c6ef8ba7183a28ac2a189c51015083608083cf0a862e8c5d38d3d1cc6080c81681950bae1a0c70f8f3e806300c44918ea7041a514c1d08f690b4700dc89182cd19b6160c55f8a6510ed0e863419195184908360188019041a052c3de88071846306c5f382d51cb229dc7e1912310a60b3403482350d321d640c884af017603ec55042cda246336c75389231fc651841df811c841b00c475389230a5e0b342d1912319b608320c6c18d046a1a4c182801a859b41641654031803205ac01881490a224e847398ba717521ef47318e010d06202c97883e9232a3ff2018c0310d06387c3f98037234208169ea91228063182400c816b0a1614142a18ba31752377c700880b21e61c4c8934019874208140808afd02020b34102801900620b3c30d86830fe600dc8d08dca859b0b341d0c0191d610b360188019040a02dc16784fb059a10ac1d0900e89f704049ab42cd840a144c0808019157a1852102c0191d62081400c8031020213ec166852f0c4a150477f8ba71cc6065409d862301060b2a311c923083e18868018fa6859b006427d8a8502020814166860d083e07442e38d7b0296189476981948c1b23645d38ba91cc650b22e3c683083e403227dc2cd0c1a1eec27d82050062171c5d48e01158e0b2a306c62109f7040416680190c0e4ba427d4607895a509a102c019040a3ac2195cb49065508163068503059a0064018820517462e9c5d48b6b1cc638041e880690c46248c30a8607173a18b429084670c5518b608092888c470b341028ba71cc60f440808195007e2ea47008ba31a7a2dac00c85090a1e188c27d89bf0f762b1c6ad94be8c470f440808195007e0fec8468d1109b23a72102c503059a006410286230c4a150a315c2cb0202006488b841f03a218a626280c08c4f00cc11646259246124c25680c1883e0302311c311020214242878b7d0c0e308c5f3903b07a10f9663286b11316273c1f289cc840b18342818019124a188c54287f319522dfc50382048c471834310c101003200c427d82cb02024c4a306c2cd00323ac4283850d003204043108ba71cc61832310c10100320c445be861f18462f9c306c3d1032a01a40a58614859b00642f9803115260b6404182cf095a0b347668eff174e04047319454859b00642f980310f2e2a4c16c8083059e12b428a82cd1cc1006600c8c5b1cb2188215fc149055242bc9fa8f23008203bca5f401980320afc01895030c1a3fa43108ba91c02187c16546218c1a14fa30fd50110161c7ca7f8bee8c1b006415f80310a224aea304cfe90595181e879926d10150066018801925760afa2f7c54310362ea22e8c0331015171e76682ca89b3032410142db901634fc1014019857e006407d82db270a13645d485539c024bc226cc5530a7d0b6e2a980190202136415f85d1032e17bca2094e700d2105c16d85c68bdf01a42a980190202150446c8493032517467438553803203ec15f85d1175238042a9938525e1154e2e88ba71c4a0afc26c80190202154c28a8503032e01a4a2285c68ba3006407d85d10bd34e1494645d1857e136400c81010aa61454281819700d23f0c2e3c4170c0e077c2f445538a2a140c7318af1183a31642e843af92922514442956c8033006429f82bf09b2154c0ca819900320ebc034813b17523804a2093d3284a105c0ef87f6875f04f40a194e7297e005c8184019857e154c0ca819909b2140c28a93d30032171c449943080330a9c28380191c664a3200cc13d270a006400b8b590c1231445b58d3d075e17bc11c4609a96a25244a288790f32228c45293d70471154e7318ba70aa614fa303c9330b8d154e15f8e63183a2bc462c84d90a0614542a985d1a81217422f4cd91082e35748f58f5d03061c1466d80dc8ba324cca2285c7846a105c3828cdb078a10341c6904c8aa7398c5d38af118b22bac5b594b51292251443c85530f324a322a9c8a50761136617382be87c30f540ca8033095e383415393ca857f00c416782bf00620b64162c5111d9a2e9c7318e25215e4fd40778edd2a050afe0188797057e0b1454382cf059a0b64449808326b10b1601882bf01f20b3a15fc03105b20afc01882cf07c2040420b8d911aba1e5c54382cd07aa065c034844d0e0a232c66d8c0b10ee2ae47f182c50989113620b8d7b060628fc7d243e1857e2a1c0188797059a06541ea82d8859b04ec0a593d30fc21a048968673104a160c16643d5895e397a15fc031057e0b3c01880fb01de0b64093c5151d9a2e9c7318e25024e0d4676e84d8857f00c4167803105b2088e28a84af1d9a3bfc5d380771cc638940ca953127ee25244a2888529e9028e1be83b0812b03fc5d18ba719fa398c2a983d4806300c42568e5f0062088c05184ad012a187c0368079044203fc0ca81411d3a150c5d18ba919fa3804140880b100e1d84979422181fe150c5d18ba7175233f47318e010502065440588070ec21c4c38f829d264502560188893012a0afc62d924d128e0d4411042bf895a03fc5f38e590aa61742110c4ad01fe23d48f087990d9637ec2e840958062224c05180ff012a0afc110895111f2316c62c91cd15522f9c70087b50f5e01e40368195101605043a042bf912649349278e4b18a201e403687130e3e34f42a882028443) (ReplayFast.packedGroup 6 0x7400c81cd1292314462d8ddf1cb228ac4e28542839b271c4e08e1a823723cc12d864c81c73f2c515405f9c9e0072028c06d257d00c64f689ef0bd5007e053821f05050076018801901c63acc00e8101039a007c01b811b083e249402f85150a7e2e8c67e8b6b1a7a0ed41d882eb031e01443a6823505b21754a03802f0a8a4e6411c4051895e01420c7c6991989014608085150a7e2e8c5b583b106f20ed41758ba71cc62e946fa8ba11bd2377c05d81771e9a3e8c76f8533087a131c262837700d2063c1c8805105ee008417d822f044e1c9c15181e51eca4d2c68888a50cd61e62028d3f7167a2d6c1c5882913da014202fc019020217d40bf86730cea26242c28287001e2124423805f0bf203946758f4d25960b3c2ea850309fe14fc1b294051745046e00f801d01c600c405b93730a2602dc00c81010a762e8c67e8b6b1bbe0ed47ce85d9245e0a0c140903d072e046a102c5d70a8a08e20e6c01d0202038c7598031003e13ec20f92e926e604042a18ba316d634f41da82eb039a1cd41fc837105d217942e741cd9a7a04041fc8145857205a200fc01d01c60404989874d1d66007a057cb6b1a7a42341d8823908721ccc12d8562803f12b40808543015a2e8c0348b6b1a7a17541da83b10a8a0ea200ec0e31d6600c400e801f015e02dc49285a2815f007401b80e31d6617d48d080af124a0812057c01d003e038c05784af19ae00640e68eb30062144c7f88ba317422e945d38cfd1bbe37a46fa8e63072e208c07f8019050606ec6638281006e153400780bb04ee01a40c78145233a3454890876110323c146ba40af9d6646548d6401f803a038c0188335016e02ba00ec1cd01fe038c75980310a5a109400e85150f9a052c00f84af0a7a2e8c5d3917519fa398c38d8c3c803f145407f93570e9a08d48d685d5003e14f42498ebf06ea0ddc00582e9060e010635981f0803f03fc3e6814b0a2a45c41238ba317422e9c67e8ee51cc60a0c77b819100822c0200ec031039a03fc00c935701c614b416984af0be214f45d18ba719fa34f46ef8e630506331c1cb81bb003a01a434c81910176051c55a8bb70a9e05a200ec01f003a2ec22f8ceb31be21094281801f014a1a643499046803f3acc00f8df08a5b006407f84ad26263f0c0598ba3174e01b4731819502821522057c52d124a514c7599123006e123c2f88583102202bc0be86748b47448c24785f10b0633ac34c817720f507362d18031039a02dca2980e30c13208c24745f1a24600dc4178612866b02d419a45a381c600c40e6851505b212bc29e8ba31742377c7728ef703ce079469480188a5b1d34247ceb3224620bc2c19008866b17d4759892502fe0812118c14b0f9a14547728ef51dee0abc32581e504ce098c71742218b762df200fc4252246252c00f41cd859e038e018801901c618240c6c33507a1038e0c6803100322a6407194530f76489460b8de90a2a456c6118e591832377caa5418d8062006454c80e328a607346f89225183629dc60e8be11832377c0c68033095e2a646f894530f763a9c1cb8fe90a06143c1188221027625343124231921249d2110c64f0ca2099c12d91412495063611a801d129a2ec40c641cda0aa4892071c03100322a640b585130a8239cc5d38ba90f621edc3dd8e631c021a0c7be932507f6106c8ce83e8806300c407f8019039a2a34759822101c608c4491832d17463f0c2f8432d99fa2dac6ef83310fbe501c1d88a2714ae0c3a118c0ff1ffe15d45d18ba719fa2dac6ef8e6305060cc41d883b5144e4904118830f21663f82071c01904420734546803101fe038c491852f065a30a45d189eb1b8d038e0e687e504422a3475980310032168c2f48e1f18120a3416991a1001e0e8c8968673131217e40718581219e123c4d9852d059117a607f8697205a053457585db130233f469e850b0359168e07f8fc317462e9c67e8b6b1bbe176473182810ace289c845919d0ece2c6c9a64221839a00c4153822107433acc5468df0854f3acc54684250775088607f8fc3174e398c81680b4839b00c400c80ff039a083430481950332197c11085e90659088601f8ba3175233f45b58ddf1c020a0c05e880b1c262f4a0e6c03101fe073457e89231d4e088415385a328a50a9e07f8afd02961ef43118806844303fc2569153044107360188019039a248c753852f07420a9c306813b0c4b066c7d3460d803200c40e683a1054e03fc30680331016188e6118be70322186e03482cc8c1b006401881cd0a5e248c1d0818d054f03fc2568fc3160602b45d4829f00da01e470089811ce64c9487981410f6a344a0e6c0ff02d62c0c2a1829f17462ea44c08e7319fa38040a6828110164c943b08713264500c600c8031151a3acc16782d9095e07342a18ba3174e398c1188923054e17c620f895a854f040488b82d8846304045b583b50762377c0a4837d031e422c76e8077167a0e5c89782fe839b3acc5468df1151a358c2578f4f29bd00c600c803102020834491860907a20654034813b0c36052c34182a7083e00dc02983a3039a140c6bd8a691fd212ec65d8989050d07368ec85f11e9a003c1bb88b504620732153c1010c120654256860d054e324230dc03102020064304819502760834491852f0c361a0c3f986730bae05e416d461b820218240ca813b238a)) (q (ReplayFast.packedGroup 6 0x350219ac01f00260b6434080190e9612ac04181991dfe2bc42818c59128a23bc03c8515059d01e654587e10c0a1e44412401f8026007c0c6803300f20b2c0198019215e05245758c331a7a1ee43d9829f82d2038e35e8bf680f3007c0c68033046a1c3c03c801900260b2c0718545242e3014222849081c705a42e18d3d18a2038a0c6c0191016392c16d8c19183a34f47128169128a20ec45180e590aa52f203cc013003201b416587bf2222391460c8c1d11ee23c469e8e2502d20a1c4a4406d8066202c16d8c2317ce39640ca819912a6032476e401f8032004c3a58681003e3e7454587e1059e2094857879115d6160469e85e50b95007e00980190e961a0400f893315161f8441287910f0a16048dd866d117a082200fc013059e145400c853f174e38942484013803e0cd4072931300260aec8168aeb1cc617645d3854302d60b4a009c019066a01b4544801f26261d44072807902e6161c5758ba3258e06642a1895d0692004a0b9c92315120ce4891407980da006400f9313066a0dac1fc82d280db007c98980e525d20b4c97493e7244a1eec284850f053e306461180a70b7e33f45f3807900da2df4140926f0329039600f83352626039415d80b505a617641068aeb0319039600c801f066a4c4c3a883a5001a1a0c492817702e6103c54492090746268c19e83f918aa039482e43f9865a2bac5d183f8881f006419a801f26261d440b989250d06103c1698601031a3d4c57585d70951103e00c93130ea24dac2318069028b2f6c0a24173862a123a046c41f00a501de3418276803f007c11a801909821d4419a8077011a2a246f38e9b1c7e17a420f900b281600e483c408d80320cd400f8077046a13049749357083e402c1ba82eb19b60234966845f1d661514876408d883e3afc183830302e6023203bc2350ea21a0c13b85d50a8a05a422f8bdb05d62ca472c900b0312107a00fc33500ee007c207814d0bd22604153850b05820a7a207c019066a01dc00f8a89083e248c4ad8eb308b600cc297880b17f230644f585871a3e29e200fc019066a4d5c20f801f1d661d2c54a895b1a8e245c03488471f2202b200fd3e7244a1eec2878c19053e33f400f436b9d66016203bc019066a1a0c01b84fb234201dc5448e1f198630243f98c01202e0e8c20f800f131208342fc88350e9625ec15b8849081e0dac8764077866a00642b08ff10a262e8c7eb898119fa34f46ef8077233a0a0c0b4905f1456318486545618d06006420f892500a60f4c54a860100663d4c2eb82da89f713ec15d852d952a13fe20f90fe811b245c41a8bb1011913ee019880b1832308c67e8be71cb2331c14182812a4a06e4626869c87a7006401b89252246049c66d8f451f450cd600c833507a613ec1f0894512924934119887d29a61e6464484ff238e14b40ca83fb00a205049c3452d95d6398c67e8ddf174e0a0ca118c3689ff1b2c3558e6317b6326c5d38203144e4b943b18a0289f70f4c00c83e109232514071c0e312910f866288c5b19fa34f46ef8e5905060a041018a270a7e150c70980cd09a61d9c1f043d3866a0aec1e9846318b6326c4a28949249a29d442a8799238e28946fd8dfc88c72f9c72c83f9a7f628921e9c01907a6052c6fe851715e2038c78043d397160aec19a801908c6038c4a483d307f23142071c23310aa038a119c8a304664802231c2350ea2170c4a2854518a2485c1fcc32d18090cd600c833507f225144a488f711e2038c2b08ba319fa377c85d40e3850e52f40b4883901c50fe66288c5b19fa34f46ef8e5905060a04101903d144e150c29f8e13019a134c1f0c4691c210cd600c8eeb058b2e8c8758ba6850f20eca5e4233992e3a2c10142238db211820e6c1770eed049e0bb8463001d017e5e78d150406078c87285ea803b03941b44019803208cc00e805f044603bc07d812680bf073407f801d046600640e68e81058a017c080841701d20a1c1ea81d3027605dc0be8197001e0c147d282d7882e3b7c20082b99d4636b20e9c7e10d02105c49986730cea1fdc2c08585087a0c0c2798791141636b4148838f03a6003a0e6c2870466007400c82c512660f8434087e1039a04ec33985d7207212a45d141cd8466007400c82c5050e06545788c591292251443c888507f2471a00cc01901fe073416740198032007411982b9095e150c0568ba3174e01dc0358cfd1a7a377c7318e250502080c1cb8195128a29d4066938685730b5c119801d066a21e444282cf00660ae216bc335092200744428879050e08cc25782d71cbe06540cc8edd027e03248e3820327de251216bc23305ae007219ac233003a252462c8e0106691246119801d03f60b5e16780330ba20b6c60e88a305ad0fe60ca8aeb15e234f462c8203114625121efc8fd128a316c1d7cbe71cb20d9612e8952850f08cc257801d050e0ebc72f825c866b174416742878cce08ca12ec25d0b7619a2119c2870032073416c80ff04660bde28a8eeb13022e8c0a1813d0a9108ce1438019003a017c11981cd05b20aec07f86810e9a08d43f0893305ee0f7c1e983258bae19ca17bc879110a17542a285c302d2471c7458c97240108ce143801d04fa08cca0484908573202c6118e59064a360a0a3c1471af90a1e16981cd839a007400c8e4b101630646118ddf1cb228ac4e18542839b) (ReplayFast.packedGroup 6 0x1b63a88a8312660b84809806d05ca3b141878d7b12f212fc8bc836685cb404c54187e70d7225dc5608a6d2b2d025600c801f00a2002419c875100262a0c1728afd0fe623841d2830f14e623bc8bc84931e7239142e185430dc61af404a43a58ea22a0c29382851c7d0b9649982e5099a1fcc297830e85cb01b4499875105ca35ec25f89e885cb1cf4172430f8ea22a0c5398b7f2b3245e2172ca831f5a148c697406d92660b843a8806c85c31d4454187d3237501b603684ef0ebd01b64998a830e0a1f4c4cf9198801301440098019003e2a0c0368751098208d474d91af22f238fc726899f05ca0b8483185d500121662172c6b90fce2384172826480db014400f8013003201b4187845b299a064e541852f074a0e643c590131962370c3f88192874b361427884b7134643bc10287eb06990e66468820f148e25dc8b6430f80da0064009801f1506050457e87f311c2081425b84bd19e64a74ad08ac0840b2a0c8d7879d13c1050654181410f16404c6588dc30fda064e6c690ee828324cc0a08d7b09ee25e4468820e82832a0c3028141090e36120a0c8d1041e465c523406d948a014600c8013003e01b416c8051007e0b4c052cdfd0296398c5788ba718b2178492694231302141c552406da6260146009801f00321d2c8778a09087e10f401f94cd150635ec6c58d9b1c7e26bc2498543174e398c7128dfd128a23bc614403f8e962a0c3f08681104a1bb43c185811b864f348ea81d5140a082200fc03f0026007c036805115d6398c9898d3d183a4894052413f8282098c32540a580321d4454786831802403c1d2943d085605dc2e589250a8a19c42eb823880a300fc0368013003e00640cc806901061d44a2187bb00a238cc956406d807e004c00f8019014a398c5d3806d027e0b4c05b872d06d504fea2c803e80db00645479187180201b421584ab14961872052c0a5032a06640a5808305a5029600c911700d900fe01f8e63183a004c00f8019014a489434185d1046a50f483140c994d63932052c03f15d634f4009801f00322a3c3a585f3016e0b3c0528513029a03169da8eb0807f004c00f8019151e0664034803f0ea2130471f8e4d14d640b430a403f8026007c0cc8069007e065401980c5027e3b747058952818b004c00f819900d200fc0198019151e171c12e87bb1012255c611403f80323acc3a585f30ba640b4a1e401f803e23f410287bb1c89007e0c9820507f2064c00f819503320fec01f8083018a23fc09f8d15061d031601f8cfb059603240628203069f2f6c594828083270d3c89b8205069e064c00f8013205a0664034804d07fa0b2a1a7c193040a007c1068193003e0b2c102834f0cae151a1a7c2050066065400f8ff701920b6a14fccd1082e3ab2145cbb1082e28fc1454193840a4b44102801903262bac7318d3d183a202c40380330f6e1ec414f4193840a004c00c8195033201a41a784c1073210540c94399807e197c83594bf17b613621a7c205003e00cc4058c231cb23fc40198b171fed0d267bc8db3235d0816102801f26260b4a028c19507f601442ef430f928a316c72c92ac840b00643a580131522007c1a48aeb15e234f462c8f5b014b1a042fa830f0dda02942c091a10b96081478b434980321d2c0098a91003e06540cc8069061e053449b804c861f1a042fa85e70ba508f601984ab143506369538704803f145491b8515003e063416c84ab1799063600c93bd00262e2c036c74b0d022a440369063047a46bc8bc839a80db1a043a58a910b02160c2c28d4b0d72424c8d784b91271007e9de801f00261e5c00c85150e962a4434082d923ae1acc84991af092612dc77f89390b063c1a00fc01325d200643a58a910d0215345c584c1235a3cec1cc85811a961ae2009c06d0026007c20782ce811b05a422f858f17b60d247e7401f8032007c036808d22a6118c19c8bdb1846326c3a883a502d2080c4058807144e02ec35e88a720fd02360368013276501b6009808d031a01b48169153041b398c60e818480db01b400c8013003e0634046814722a60b2c019880b05b62fe460c8c2304ce2dac5f383b104ba1344645830e828f107c544892312b623a42e482cc80db0634046922518462f9c60c8d3d02d2080c1318195033201b40a3418d811a006400f80131d662a54167818d15fa107c693418d80264ba4167408d8032007c0098179031a2a24600820d0119063600c801f0d060634009817900da1d4411a82770baa0f3c19ac5450b1d06360c68013003e1584165418d8026007c0bc80b70f7e107c30083d282f30064341874b152a023416780b71ffe1f8470f8ba3104a377c3c88a2713d646ea00fc013003e0cd48a9840f003e0cd48a9801302f2063219ac01f00260cd4167814b08c6065462d8e63128a49345d380b914490cd600982cf00321d2c00f8013029653340ca8aeb1cc62bc45b58ba718b225147c0894911de23f447c94bd151620dc41e83b5082e11e471f8e4d203a268c6e1899f20de3a8c111883502061a64a758d7b06be0372111cd5f0446502a00fc013003e0cd419c834f0595103e19c82ca87f32bac7318af11a7a307462c81690406202c40389451292228c35e88ad29a50d3e00f8335067200642318bdb184605a4405880729fe1af43dc8bf6867b15948889427183a0d3c28043398066))) (q (q (ReplayFast.packedGroup 6 0x1e5c08084f90032007c4688da4803f020c00f800901fe01ac16740838012040420b80190e96003454884c1046a39341ba88730e0901ae47e93310a2a2f9c59a8e591df2535c77b401f8012040420b80190e96003454880ff0cb2007c382805182ee010e1c78f36801b002407f810101f603bc00c80a5001a2a24600813900a20534021816b00d60b2c3de85111ce5010e041804300a1020e0068009020200640528a89180201440a6813901f603bc153816b00d61d442608f1880d700cc4058e69184601ac72c8e9d25ca15042858d1080a30034004810100320294028875102e5014600c80a5001204040068a891246448c4cf814706d63004041803308b244043a2852f22da34ba006c00901fe014411182bf05960144111800d057e00640a4825d1846326ca7f880710161ee48128bf6857f00cc70582be844700340288043801203fc167907105b10036028800901fe03ec077800d044624044a28c5b17ce2b0c72c80430581088e028800d001203fc00c83c904460b0616582bf8582150a111c051001a029405a81490a22002407d80ef00324b949d085c11b2611ac77888f5057e2f9c11194bf032d0afe62d8c9b17b6374c4a48f251076173411d94831441088e0a480ff020203bc59a8ac32a5e0afca2d87b3163a095a05ac03305820d0a006c01900a2029400480ff01f603bc0068901128a316c5f38ac31cb20b3c021c14d0a223be497283ef0a82010c2e0846b05a10036545874b003e1f8434082d9059e003441287910b02370c625876b1c99014600480ff00a202d411183150c2e0b2a18ac14b281209746114223816a014400480ff059e088c16c425d97ce396418a4223829619da05ac051014a002407f80fb01de006449980b506c6006400480a500a224cc07f80b501f6061412e828f062a2bac7318af11a7a307462c8222862b0fa4512428fa70a289213bce3f1c9a267c147425d97462e9c5d48d3d1c4a3804111d24d128a2524a7f880b100e215437191c717ee228c35e823a830b12ac04180331c1a39a440582a106a102d63a58a8b0fc21a0441287910f0a16046e191bb282a433a028c0a5001203fc08080e9003202d40288185059600cc4058c2317ce097434a418580320024074810101fe029402880b5082e052c3de94091ede308c60e80691cb2389423c8945203a0dd41bb88ef1dbe336c1838303060a3a8c41a8d7b0fee0bb40078a1301b60e52028c4171266406480e80511af60c0c27981799b5a0ffc1b740b5801203fc167800901d2040407f80a500321d2c54580b5082e052c0c28ba71cc638940cb894500d223bc0bc81d3882e12dc25e8cf31d4635ec1c6835d1b59061600480e9020203fc05280190e962a2c05a8417030a01a434c8ef9071e2bc462c894511de11e471f8e4d1346267c7518f2f1b5a0d7c08e4185801203a408080ff014a00643a58a8b016a105c23c81799c7e39346e18222816b0b3c00f817703a5029600480ff020202940c280b7059e05ac0bc913f016905e60c280a50012040407f80b7059e05ac289911b030a002407f80a50a260404341817902d615045d48e0110161c3c019823504ed0616052800901fe040400c836b030a0c549128c2317ce39641b282cb244a308c72c87bb27be16ec9564185814a00240808ea700320614260823503360dd20c2c019014a0024080836b1d4e0f4c91283af1845029605288ff128a316470080b7001203fc0c282ce814b029496880a506720cf400480ff01f603bc1b1c2cb0956020c0198e69101633ec023835198460b543134339814a2a6c00481010032105c1a883df06710d463a884c1046a402c71f8e4d06ea1184246887327f10ce60048101082e006405280ff01d200cc4058e4b184630740098e2502fe251447788f111ee4b8ca5e84bd196e040c99f40a5814a0b8600482b381fe0b62052c0a501c7002407f82cf010603ec28a8013245a316c5d389451292398c478819727ee534a052c00901fe0b6400480190e9603fc1ef86810a9a0b3c1ef80090202105c00c80ff01d2004c62d8945129223bc47888f7297a20dc02880950a6610ec76f8a1d05d90256080841701fe03a4276838d09c236b415983051166049c4894051882e073434c800f053e0c1425e85ed05ae3d7200fc6810a9a1a6400785d50ba6156c2c0879123ad004e07d80ef17ce39641a8895280130064009801f1506002404a875106ce1d7c21f80a501c60b848168aeb1cc633f45d38c1d00a2566c48a8d61133e393453c84932742149a028c05121e6201c40587b517ee1b0414142e1980210ac80740e38032004c00f809500121d4454184c113cd029600c8013003e025400487510ebe0d9c54189230a4a298204ad3130032004c00f800900a200cc04a927f1506387c80786151ac20d8c4cf922880a32d9402840958026002400c801f1d624c4c373405195061d5c6b04009812a53341708009059602548a9805080130064009801f05c20d9c04a800900a22a0c052852f074a10c407188ef06710e9629783671506569c39e8a7886cf1d443e9433996fe43743d68379075a201a071cf391c8a170c3da87af01c50c3e3a88a832b4e1d7c21e8a0909de3cb410790cd27490b869898008812b0024028801f0026006419c8751012a01b417082cb215e37ec9d042e19506124c2fb917923a9) (ReplayFast.packedGroup 6 0x25690e800880d7025405280ff05b202dc20b80e901fe13e46c888cb106a336c0038009010a01ac2cd81db024e5434176844106de269c18288770b2202c2093c4171b22166c1c68dad0e0a0c1466d81271f45076e05b84170a2a001c2498cf30a821c141c68ba719b6398c7d1813b032d02960528095016e074c0cc8af118b2001c2608417128a3afc005838f16dd074e05b80a52946059600384c104ba0592062c009110e493a04ac515018a37fc02dc0070026130407780e900b602dc20b91491d7e0e3c0b2947902ee06ac18383030b3607347d18095218d06ae20b836f1bf236b20b2c417001201a4940837706ea138c1838cdb2af9004e07d851500120214a51801318b6251447884e327ee39da062c05b05b20296004808526d5016e28a800901fe14fc6de83e3174627b44f7898100f634f486f82028053138c5e780a30bd5001e0b2805b0052001c004805501d2455a014c007001200a4042805b0e52202c6118be71cb2083c1654029801200a4080913b0052040402d8009000e015409a80a5041a0662052c009010a001c014800900aa04d416540298012001c05280c501d200a40b2c00920ae016a062c0092276016c00480c522ad04fe7e68d44818b029403481ab00123fec02dc00700b60b3a045cea721fd016e0458009010e016a045c00703ba0022003c0070012022c0438a1727e9022e003800902ca001c045810115f9022e00380b7014a2a3466b81d31d6208d407f80fb01de001c28881490012022c29f8be517462e845d38ee51c7a398c9e38ef91d3a2ad458380c504ca3abc1e581f706e604fc48684cf03b509963e187c90d6207f40fb872329261b22062c433086e031211ac0070a22052400480851b6d074e57e8006818b001c28880ff020203ec0778149001201bc0e992811d3a2e845ad8b7d16363b9471e945b08ea0f2c15487c304ad001e00480c501f6001c04384ad04ca150c7308ba9270a154a003c0a5018a040475380ff000e08d41598ea309e612d476f83b7143d0ace49181011d4e03a48918cdb059a02846d88abf071e44946bd408192463a9c8918cdb059a02046d84235801208d4132c0070566031211ac7292135031600482350189098608685b884bb02ec75f413f801201ec03786af0ada04fc73540c5800e0b640628009046b453c9c98c2283af09340b440c5818a44ec00440c5814a107c0eb81d1044603147588dfd15d62dac6b083b119b64612062c0a503ae088c0a585150189088e54984fe83af001c052800903ae088c0a5823509320974037807b1afe2e0a12ec4990b8200240c88aeb15da33f46ef8f7b280e06147468a2a846b08d42c38e16846b052c491841f0c3606447318ba70a7a140c16680a103362afa111ca8d09fd075e00382f6830b0024136824d16fa4bd49fb828322160642028d12300a23afa040c1771f3d001e05281d70202020475884af01fe03ec07780090e5e02142e880071846306c16a8e5914ee35dc550887f0309020605281d702023ac40eb80a502023a9c0048085000e0f545468ef921fd001e28a84af01f603bc004872f010a02041118df51ef6001c117822d02963f543e6825503c60abc2dd8ab51662348c5f084071156240c83342238a2a2e947664007895e03fc07d80ef00121cbc0428df51ef608bc1c8822d04aa078c74e800715f62ee475c827103fa43a43e289ef1c261da464c41d5883e07446b084130c510616004872f010a37d453b822d13a207944b18e3715ea06120c9cd110a6e1e62052c19301fe075405282ce841f0024527926483270024448924f00122b74004808503260b4a0ebc2610011075600488911292316c72c819301de03eca5381d3801201bc74e928c83273a94004417981d205e20c2c0090e5e02146fa8f7b14ee08bc0d4935b039105ce0048195027a4d22052cadd001101b628a8c7c803f34f42cb8263047100661078a4712ee47da006c7f91a5d00260048101001a3ac400480ff0202003427c8019014a007c3a883671b2201b40b982bd059505ce54181d523aa404c172919904ca083a036c019001a029400480ff003e0b64080806d074a1ef47498a8306ce36442818a3720260c3a00fc0a5003e0024080800d003205cc0c281930cee075c0a687f303a5075e25580fb245a33bc5d387fd1c4a49320e9c50303ad064e0198ccf282d06160b980a5003e003400480ff003200fc16789011e1505ce0068019014a007c00480ff020205cc01981850a5e19dc9878c23266220243d6864703ad05ce54184f90e961e5c6d295a701c713948a340a5801203fc05282cb24220b82052c01f0afe038c00f40838d6a25dc1a4401f801a00240808eb10032002407f8101001a13e40418a83014a007c3a884c1123d029654180a5040a46bc4bc916d253a09941a68e4c814b2a0c25b84bd19e64a74ad08398803f0b9c00f408395ca0024080800d1d62007c052803300120404074800d01fe13e46c8801901062a0c6ae81410326074c880950d040a113448d4083803e029401980090202006400680831e66051e32c817f0e0a3e2497140a58012040420b8019001a130411a958e810728d400fc00d0012040475880190012040407f800d09f22a443cb874b003e3e7401f88d11af224043828977128a267c8fb8c5b1c9a375c72c84931231007e006800901fe)) (q (ReplayFast.packedGroup 6 0xa0a005c009001a0384042800f1246040404b8aeb16d60ec41bc83b505d62ba47728007152a107c87f814b0016124c24b84a306de0ddc18b832f01de02c47a680110a0600ac15492c327c500ae00681010012014404b4013a80e06b2005c00d000e00240708085001e0e8c54a841f21fe248c4ad8101012e2bac5b583b106f20ed41758e63174e2bb46fa8d3d19fa14e428185070a1a3d34206805d035a03bc76f81830b2a081c1bb90430016034c06d8da3068e1e4401584dd1d122dfc4ea89d923ee004c36f402b8012003404b808502022bac5768df51a7a02d4009c1b5044e078c0f383c0801f0034080936a801b003c758806b00b6001c007802b1aca002404380130e1e00cc006816b1ee1003600380091d4e46e41908ea72372248c04f84bf050a12e48918d7b071a388c32d800c802701b407d806b00560024043880b002639a2036c007001e00ac6b2806b02720024043819908c6398c6118ba7101653fc9d185e10e3a0c34358406b801e3ac403580ff00da0b62035c02b016e128424a84930116001c040874f0012021c0358ef915d634f467e8af1001e359416c8e4d280e261c1f5819311060c74486856f10d102de045802b0012021c7a7806a8117001c040874f0056016c0078d650116124c04fcd1f1c99022e0158009010e01ac0a58ed5001e00ac02d80071aca140c75391b91246448c4cf88151a5d02060078eb100db00ac838805b001e001c75391b90056208422c406b800e003c0158d650012021c04581490a2201ac07f82d909563b52035c007001e00ac6b28009010e022c9fa8e63174e2bac69e8cfd0a2201ac16c9407253e51240c2816880d7002401580870a22538c9fa405b80560024043851500b63a1c77c405b801e02dc003802b1aca022c02d80fb0f7e002404388071ede004e0098c2280b7001c007802b1aca02dc0458009010e01b2015c00f000e0024212802b00d60c848dc80b71be22a3c9128c191bbe34b4007842500d600ac0048321000e46e405b8df1151e48946118be70296016c260812d00d206440748ebf129603fc1c781ab06be0374476912310a603ec28a87bd166a0abc60e8be1183202ec9958b1916ae095c1c286af0d5a27bc3b2842d0b7a4be4325406b800e016c260802b001e2a543a7806b1e320202035c00f000e2a5402d84c10e9e2f5c05b80c9084a448c4698cdb196e0dd404f898480b700ac0a5800f084a001c004808500b61ef41908033237220240358e2c80b7001c0078a9500560024042805b01021094891899f23723d3c24995288103001c54a80091d62248c89182cd133e301c66d85c480b7001c0078a950056109405b8df100b604e44a6912319b63d142068fa301de51841e283cd010103be00482110525020607f80e900120214003849319e6131c27080811dee2cbc05a8df52a4102d640e8290810307940f1822080b7145401587cd02960024042819115d23b94158805183ce078c5758d3d078100ae0078007001200ac02d84c100a22a247588de7010201a40b585111dfe04bc9d04051800e016c260800f084a02dc492805080b7001c007802b0066016c07480ff00d63ac44058c231cb202d40b593a0816b109454491232032336c0f4836e80d703ec019800f14f63ac46118e5900d64fdc4a9406b8066002453d8c171bd2308c59a82d50f7e145407d80ef010a001c0e1825304aa2ab42e0818680b7001c007812700572a5466b400f80b603ec0078009112a021c0ee935918b6004e72c828e801f00ac00780130f7a052ca04806b1ede30740b285008027441c004400f80b603fc0748013000e02d4007806b80d60022007c4c1082e30140be8177001e36c418282d706d902d6004802b066e016c0098085006602d40bc81491cd105e607f8007150603a400489332032232c6c88277106a10bc4cf90a0816b00ac0198009010a016c07f80e90026001c05a8e4b126640640e58e69113e04ec0bc87f68057016c07f82d9041a00aa107c1e529190836004808507ed00ae02d80ff00560b620e7ca8b1b221c148ea87568057002404281cf0012021402d80fb002624cc0158c5b17ce39640cb813b270a1fdc29f8443292100ae02d80ff002603a400390191266105c3f08a8b001225244a2888710f6471c44f81791af647646ca8d2f039a18144d1829f001e13a43c88ea300560a420bcc41701fe03a4003800909e60c0c65b82c31e5e0b7c0bc821100564764007405b812a016a0fbc74f151635ec25f89792ae507766dd800883b708e40e9c63b0b65016e0e9805b002600248a980f7215e043c5758af1183a34f462c880b02d2169c4a441d380b6049e0048085006624aa04dc35b0d61016e009800700b61304093809a831b1d3c5458bd713d245e44c6412780b60b6402d801300120aec07b814b1bfa164c4c0851715d6141c286888710f634f46ef8e13032503de0038f34814b1f8449980f680d7144408c405b801202140cc8af118b2398c5d38949128a031443d83f3001202140cc8aeb1a7a228c101401380121454ac580b7000e105c09380130982016c6c888cb106a063475f8cdb032e002c1c78be70e924cc202dc0a500d61efc02d8e288027004c052412780d61efc05b8009010a059471440a580d60024036808703a501b6886819880d701ac04a80ff05b2002444a84ab00d9) (q (ReplayFast.packedGroup 6 0x15042858b7c811700340048087260d01ee042800d00120204190802d010e001c07f806f00f63a9c8dc408180da002c04082ca810b002c03682ca810300b403cc009010e003400580ff014e06645758e6319fa307440587110e3a01bc0df932280df0034004808701fe06647318c1d10161c745d380a7115a4ab2016c06d00160b2c016800d001600240ba802d0012002c02a80e9000e01b40878b25174e0622016c02d082e001c006800900f20c848dc800b00aa03a4037807b801a00240cc80c51cc62bc460e8c59234e55d2037c00d005a105c003800900f20c848dc800b00aa03a403681651292002403d806f001a314462d8c591a7a2f9c0af407980da03da016c00700da1304004800b00aa003401680791d7e1eec08b812d00d2029a016c06d00160b2c0068009066e0214005817f00aa03a40368133005a02040348db10142029c7eb80d501b212743d6891d0a060b24384953c810b001c03684c10012002c02a80851eb241ba042c00d0f7601b405381652b190206005817f082e01b432c81df25c501e6005806d000e130409f406d80da15fc006406d801a00cc0048085199e002c004805501d20662035c43d22250036005800d05a501762e08a5d14be27c42378d92801b002c167800d0012025c7318ba7001604d4a2c8054801b002c00682d280a3007c126826d25e90036006805080af220c447880c801b00342558009010e02ca028c00b059d0036005800d05a500b6004800b00aa03a400383e1128a08cc4a488ef22f605949718b8f07c602b422184690965003600580070012003454a8cd7005a015c028402d800e003454a8cd70012002c02a818b00ae001c00580090786245c2ee8d90801b002c167800900160154074800d010a06645788c5915d6377c67e818b00ba00b40958118801b0024042819915e231647318ba71fae037c06285090946003202ec00721750146004800b00aa001c094402d800e2a4420b800b0012026407594ce801b2a9c2ff8d10801700340808afd0015003e6c089e11c9a428448a86f91462343a005c00b001d004e7f7892314f2282450393790ebd002e00681010012021c0cc8aeb1a7a2dac005808d07620e04101826d0e66559a007c00b001a0404007915300262dac69e8ddf0762080c513876309a24e62009c00b001a04045758ba3183230840ca400f800e004c260800f083e0034015c1d11ac2233c66d802c8027003400580090066333c04b400f801a00240078087112a15a2007c013001a133400384c100d6003c5418e9b1e7600ac35c852b1346281c6c095948057001c5418e9b1e761ae450389af12ea25e46ae8d7b19d9003e009806b0016003408080070012454c2228949128a221c43d8233238d002e006810115fa00ac16c8007001601740078051001a00ac0368493031901b600480871ca1014622a800c801f0144003802b0e9e002c5488687124a01b43f08a53104a003c0fb406d801a01740808009010e06645758cfd280e00340808009010e06647318ba70a2a14e424a944915da3dec5748ee515d634f45b58b7d08ca050c09e80c680a30034028805d800e00ac3a7800b098201740c6806b801a112c004405d952203243f1402b800e002c548800d0012021404b8aeb15da398c5788b6b169e2e9c62c802b095614e4281851500ba33e408a8fef14f21394657405d8202002444a843107620d5c4a1837923c9014608080948057002400680971cc62e9c5748ee515d62dac0058101000e00ac00986e7083e074411185150f9a052c29c82af0926014426384cf0882042c1d540518a2a0024006809715d23b940a587cd055e3bdc10e81e703c607947318ba723462bb47bd8aeb1a7a021408080071ec208c421c8b7d188215bc58c824f04ae1ac4131826d090222642dc402b8012003404b8ae91dca2bac67e800b0202001c00986e704463bdc0f281e723d9004e00480e10019003e50291bb1b39002e006810115fa003c00681010012021c0cc8e63174e00ac29c800b15d633f469e8b6b076a0ec4846849505b200340809407002500ae007800b05b21434283800d02020024043819915d62dac84683b1076a34f4009c1850751003e003800b09821d3c00681010012003c2e0802b152a107c87f908302960c5c2ed819505d62bac574837719fa2dac69e806907620b640098283050214dc236802125860122015c00b001a0404004844b05b20cb45758ba302e6524429f400f800e002c0068101001e2a5420f90ff0296176c0ca8aeb1cc633f469e8ba70a72141c28681ad05b1003e005800d02020024225854317460cb416c400b801a04040038009010a038404b8aeb15d22bb47318b6b1dca3dec5d3800b029214448718ed523463d8424b84ab024a0874392871905623fac154400b801600340808009012e2bac5b583b51cc62e9c5768df515d23bd404284ab211a159c17885390a0e1434a488e3708724e1457a8c5d190e0144057826d001e43a4113822f03c6079c152859d0aa2192a007c009010a003c006809715d6377c69e8cfd02020cc4015805b8a6e280a028c00d0202002404b8aeb16d642347318ba7095614e428685071c6e317457a8b7d0a060ed417880e1010a003c4918aed1ef637d46ef8cfd000e2a543438d9513d600ac03c870f1ad608b4098875b03c6122a015c0070772) (ReplayFast.packedGroup 6 0x1ec4043804502922e44006417b817e01140bb851302920034019880b1846396429e84930286037405d80ab00d2128c24b8c171bd230745e28c191bbe33f40ba809d144e146452f89ef1c2209fc0dd934b132a1bc402a825f0b6105de03e817682f315bc2da417781f602d40508925027e448c02180dc82eb01140a48a35001905c66d58e1118ca528205fc045029200340198bf910163074712894514a23972006c06d001a05c40228a95010a04e42898149017e12ac29e8ba11dca38f46f48127121e144c3e6815b07964dd40b9ca5f07de219477040bf824e05c40808045152a3e2c891886b10a605240068085121e04e428987cd0a6a37ac4f589f102e601a406e80bb017e28ac4ae8caf09ce1c3c29e8df722d102fe3e6890f0a26326c6478b351bd202fc1e541739f1602d4891886f010a346c1b8849319e60f341df853d09d62e841228ee527b905c6572800c82df1b5c1238d1482db049405580070a9a0166861814b025e0232006c045001a040402c400d801a049a003c0070c0505ae00392e082cb001c1124163800e53920afc0070c2105760038d6e829b001c75d4061800e01820a5c00722610526003870a8287001c199413f800e2c4209ec007034504d6003839e8267001c6b64131800e41a2097c007239d04b600382dc8257001c0b74129800e3b22093c00719d1023e003808e8247001c0914125800e108a08fc0070831024600380908153001c05440ab800e02aa08cc0070339045e00381ae822b001c0cf4111800e0442089c0070d11043e003869a8217001c3424101800e1a7a07fc007127903ee003868a81ef001c0d040ef800e06c2075c0071b5d03860038ada81bf001c68240dd800e38ea06dc00708390356003842881a7001c4da40c9800e361a063c0071e2103160038420816f001c69840b5800e109a059c007136d02c60038f4a815f001c7d040ad800e32d2053c007173d02860038170813f001c0b6409d800e3c3a04cc00702c5025e003811e811b001c0d9408793e2495c9a54081800e38ec1c7841923c50036003800d1ad101564f689f12149003600380450e16145402a884d001a23f404084970946025c043808d017638ea04bc8fd0f9a24fc6288c5b18a6377c59a8f7b144e49544f88b7d01264e2c9a5809584da1c942dc409380fe01cc68a408d800e124c022870b0a2a213420c808706ea0ddc05d832f1aa9020600388fd0f9a011438585150a7a2e8c5d08ba5174e33f46ef8ee51bea389431c8a2b24aa24fc8bd887b110e318441690cb0506041455a8073296100360038055001a01143858515109a10643448b1100d238ec04e80bb071e02040468c5101261d246b78edf06be14cc26b8fa08127021c49f408d800e011438584a31a7a377c81e8639144e28ac4f88f6117a231942f5823b04be022e1368970810f001c022870b0946125c0438ca11bbe18e4513917b109d021e003888710f6011438584a3092e145404387c50f96022c7b089f10492296451391d3193606ec594827e811731c4416899b29c1021e43d851526420e1a040c007008a1c2c28a853d17462e945d38d3d1bbe37d4712903d0c72289c53f89f122d21c6485b841b047645ec12f8d33127d003600380450e1614544268419022644c471d832f00fa23f400690870a79003600387cd0a2a01143858ba3174233f469e8de9005a00344ca8a5e80fb001c89881131c76334203cc0070e961a6c89881a717d9015600380450e961a6c02a9589000e10645889583012602ac6ed8d6d11de0c4c0e684d709f9015600380452262069cac480070e961a6c5f64045800e01e4022807d000e011402a8eec80f7001c776405580f22a6403d80850a1e0114040914f1832377c1cb8c1b14ee305c257805518ee34a202ac87f00a9021600386dc8103001c49e8eed1fd2144c6f8407b800e01e4022807b00fb3fa4776407b800e011403c8eed0a12143c257803310162fe460d89ed13de293453b924b10f24bda03cc00719d2011690880071ad2001c16e8515095e14f45d18ba51cb2377c6fa8a77008a002e005887f0e5e0e5c5159275051226e40f287cb2491002e3978ddf18ee002c6944045800e01140378609289501de00380ab00ed01be28a84af0a7a2e8c6ef8397174a29dc5d08de90f9a456c0378c77051101be28a84af0a7a2e846f487cd22b63b9492a8ba31bbe0e5c5d28df51cb2289c4f689ef172a30ec44d8397145649d41448f7f138207948948b8700fa51aa022c04500db001c6b44045800e0b7428a84af0a7a2e8c5d08ba51cb2377c7728de91bea0e5c0368879008a0a2447f94dc80db1454257853d174a29dc63b8e84808b001c31c903d072e49047a08a2b10f207ec4e0828915ce1f2ca6e81e7170e0e4447e804502b90156144927503da1472016c00701d244c401e81bc801b001c0749131007a0e0a005c49f22cd002600380ab06e20c1c238400780da002c165806f005a001c080800d0016002409a817b00aa1284043808b092a0f447eb8aeb175e33f4984406f810a001c0058009026a01bc02a402d80da002c16580070012002c09a807900a9001e0168009010e01ec040814d032e2bc462c8ff9000e3ac2045c00d259e0022003c081005a002403d800d010e05340cb8af118b23fe4003806d01162a243678e63183a2e9c972816b234e))))) (q (q (q (ReplayFast.packedGroup 6 0xc45b58ddf0ace028c5138a2b13da27c40a98ba1174a38f45a7900508222ad497785c112d6015c5b983528117032c02ec02f0016144c00680311bbe01740a98ba1174e37a4712808b1e1a058202ec00d0062377c51389ef145634f45b5803908660174006800b014600bc289890f076a0fac0b4824d04da0bfc59b8b3b1c923e6c6308159194a25c20b0c0d502022a540ba41539fe2002a045cd2924ea1f1c8ad4039801a00e40188b6b1a7a377c5138a2b13e2054c02e8567211a47ec04541538072032e005802f121e4a7c5d08e3d15ee056c093408b82d234649bd4039801a00c45b58d3d1bbe28ac02e8161007100c6018800a80bb04240364039876a05a442086c3004a054a005c00b02f6022c03d80cb02f2022c017800b0f7600e400688071832308c60b8d3d1bbe2cd472c8de9144e14f44f885c100ba364c484846d0562055c1fa838282f300bc00587bb0072003439488011832305c69e8ddf1bd2289c515839726c6456c4b092751a463e3428e81f50b5a0e0a065c08b0a2a01ea045c02f00161eec01c800d0066201c5fc8c191846307460d89ed13de27c469e8ddf1cb22f1453b8a2b019605fc29e85c11ec2125c5be8c6502f203d42d680930ae241142d8883b011505fe0bf800d007200bc005803317f227bc3dd8807183230745f08d3d19fa27c42878a51013a042475e828305020fac1c981b927d505fe0068039005e002c0198bf913da27bc3dd88071832377c60d8a77019628ac6118e59166a34f467e89f10a2a14f42e08f61092e31945be817d02f203d408385ad02ae3a520bcc16907d6022a065c0331fd212bc287924b10fe49d2005c12d0016032c036406f8a1e08da005c12d00de040403680db00162a544ad8917106e211c425817f024e003401785150f9a14f45d18cfd1bbe1f7c0bc417f81b6124c2738e6d06de3b7c2fe4179945604245d18ba119fa3b94141922f02f2384c8e88c5d02ae3e6a005c0390016049a037c1272b1200ba01cc06f007205ee2bf8045a42201ea01cc02f00de1eec06d80ab02f603fc4038c191bbe28ac4ae8039008a1d44260906313ca0dd438382e8808b00e403780db02f603fc0558a9912b609a468d4039801a01bc01787bb01b605ec07f88071832377c51389f11846396469e8cfd015601147f4853d09263d841bb8375203a31940be8111011a034c01c917d05d2173a0beca2b021205e482f8168808b003401787bb100e30646ef8a2713e214542878355008a02720bdc02f25a201be037806d025a032e0068109005e516459991431746396467e8b6b1bbe0a0414183b5076240f451584cf01961b1c178863907162d5c5fa857908722de43ba94330f8e07b438d8b8680df043c01780db015601040bd812700da04b40378a950e96416a020c0ab01b6043c249812d095e001c876837506ee21441748039008105ee01788fd2069028e07a80a282f30424865828282eb256c1d1893a82a70bfc94b854e8253054432740498fbe0a0c14092f51d3e01240aa81ee80930de406280a1124a0124a8b8f4d1f4600f4429930a80ab079456a403197463fc2017c031005e0154094857f00f504a611e80c6819f055476c40cd8b0a11244188470817f0ec410180cf2a2d021e1268d1480ab01b4017c00d017e00bc0438031005e01545d1945900f502fe093802f801a04240188eeb0a2a2e8c5d09143005e33f45b58d3d1bbe01546f487df0506159c9a08169040628ac82f86c70bd642dc5e58bcf0f961ba45fa91212196071a02ac00d02122dac69e8ddf0762080c81e8a2713e24e62029c7bf243500c6018809d2422014a018c053001a00c402a80879fe22e8c5d4881b0bb101560188053001a042403d803310160b6c5fc8c1913de27c467e8b6b1a7a377c9cc8283050248bc0b4905f0766384c066806704b100c6029800d02121efc0179303100e306467e8b6b1a7a377c14187df280e05a41018a271c26008c82f93990062480c1d94053824e01b40068109005e014c7f88ba319fa2dac69e8ddf05061f7c1da9341040628ac70988410042482a029c515001a0154029852d025a002e28a84af0a7a2e8c5d28e591bbe37d453b800a80a7249405080db022602ac029803701c204dc40b8b0c80ab0034084853f04360b12022cddf19fa3af414181b7037236ac5be8bb71e0650d400f400d808a052402a84ab0bde003202ac175017e01140a4800d0066021c3dd92251846307460b8e59178a37a40bb8513121e2acc2be853d0a323d84638812900d202ac02a885702f1015624b80551336097c37885b0825305ec0228149001a021c9128c231cb202fc0ba81770a2614f424b84a30f76305c6f4890f0a322df47818493156627bc60e8be1183233f405a837506ee0c5c1828129011a027407f81a5036e085410f815302b24b0a0bdc0450292003404392251846396405f817502ee144c29e84a3092e305c6f48c1d17c2306467e87bb01d2048c0a58283007a06dc0a9417782ee3edc5d84177813e02d40af817701ba0e3c0cd840a82ef027c05a806b011a25349714087808a02fc0bb851302920034019880b1832308c60e8ddf1cb22f1429e8493028601a4055808712162fe451590e700a9021e05f804502ee144c0a4800d0066202c6118e590a7a124c0a180dd0176128c24b8c1919fa05d404e817b0f6e) (ReplayFast.packedGroup 6 0xc44b810924262e8c2568ba514ee33f463580d123d9030628a80030196225c00580c1095a03e40848b6317462e845d28d3d1bd229dc63581430f9a456c15a416d85e2346412f8bea828f1c8c5b889d08287031454990fe81f303040a140cb824e002c060810115260334001851516c62e8c5d08b6b1dca38f46f480cb021203e448787cd02b63e3c89e40f98182002c549900f022e002c30a40d183ca08fa066c0c522b1032e00580b51802456448787cd02b6495452e83ed25324dd445480d08183049c07c8002812f0424a0387df2a2d014e050813f0296025c066401f81962df2001c00b028e014c54780c1003e049c3dd93030005014e00f807b00a6000c2898fe8828f007c03d801f024e09cc0014053824e007e001800b02da05d40298a8f018205e4001800b02da014c54780c102b61f3448781750a3e007c0368033143620242518c23182e2cd45618de9079645fc0b9401f8006002c0b68053151e03040ad87cd121e05d428f8fff15de0b1c5d0837f1dca38f46f4805d07964a641f78ab325fe07945008865003d030606a817a80a7000c0ba80c102f2051c0b680d50006002c07d900d15261ca402941478182000c0ba814702f3002c584812c828f05b400581468183000c0b6851f00163b345d48e0101821cbc0bc8a7b00d905e6397851f1d9a2e946fa84af01aa49147f3817902f703ec80641798a3e3b345d08de91c7a3b9448787cd02b60f2c8ad805d029e0fbc0f2925c8183000c28f8ecd17523804060918100d90306001851f1d9a2ea4700816d0016030454987bf052903060ba810902da000c28f8ecd174237a471e8ee517462dac06a800b201e243c3e6815b07962acc8ad805d029e0fbc0f283b501820bec107417582da050e0058eb080ef02ac0a1824100ed05b6ac3800282c3221c43d84e3105a2fbc7b081bb049237ba0aec1130e9605b20a7c14f24a50026055812506e20c14097800902a70234094c585029503061f783ed065222a44fc406f978a2c3a02ec155292d00be00293fe803f0ca45a28c868007017403d805d013a000c00580db005e04a43dd80331012305c6f48c231cb2074402e8eb11762007c29e8fe909262a3c0a980c0803f1eec0198809183234f4084853719fa0a040268c1d17c2002c287850900de2df4781801f02ba059412f882d121215bc324826304ce38420aec7bb0066202460c8cfd009a01bc69e81091d7a306c53b800b095e12c41f2415391de245c52f89871b0104a601780db00160284492812903a22ec4310414781561852094c003005e036c00580fb124a0e9c3df85150812037c4038c231cb214f424980db20060dd2017c02f00ba0272040c1e3045501769088002805f000c017805d010200cc03d40818212202c72e8c190a1e142467e8b6b1a7a06b41da405d899a00ba026c1090cfd00be005802f010213e40ba805d009a000c0178149001600cc3df808109f2157c02e408b81b60dc4045808c810f08ac12a82ac80bb036c6c888cb106a336c0ba80a10cb201747d1838d05d9020600581290102000c0178086825300bc00581470006021e171814880bb03741c780a101b619645cb80ae805f000c005802f01021eec4038c171bd230747128c231cb223f428a8f850a7a26f449f402f800600bc3948e5d000600bc8a78c1d1c4a2244043805d2935021e050800301b6002c28a91111846396429e84930cb21c1466d80ad077e3e8a040c1750099017652a8a7d00f500be085802e8007036c00580030202155a006c10923d9000e0018f5b18b63964006853e8073098c09440038072003406d80a100da042429f8ba3174e33f45b58e25076a0ec491a8949128a20f41bc88ef11ee05747d18edf024e20b459f806d02120ec41da8533098e545c001824705fe09ec0dc812c8073002c758812702c2002c01c88fd00ba2a440a4800d0f9a14fc6d38ba11bd205d452f8a5d00da261c0408493092e128c726870f010d01760058039024e1f340ba805c810f21ec44380871336319c5bb89fb17d1021e43d888711fa1f340a980db0ada079c0bc84c7049227ec17682ad09c601a45988be1178a0dcc2d88157010d05e60f3856d02a634445be87990126096c3248bdf17ca33f416a8b3504520ac415681b704aa055c5c140f18ada1c640f38b8481031f3447e853d17422e945d38ef51bd237d47128a5f14ba1f3447e8153127e1f3447e888710f6020453f80f102ae05e4922822d03ce472a0bcc6e50b4251fc324405d801600e4548800d01b6043c0558041000e43b429e856b05da2e8421f8ef51b22194402e813b011900e6089807d00710586005816102eb13d418180af01ba036c305416182c200340ba812d112223f4257953a82eb058447e800d021e0104096853d00ae53120b0c113025a3274017c0ab027e052c04b802e82b3316c72c8ecd0259054e131925502a20602065c09322d22c3c5e2904503523452040c5a50126192412d84e2809b027c5d880810099022e18280d280bb052c04b85890b1607c449c909280af02ac06d804301a602641828e1d026a11fc26240438156036c046814b02be414480e402f865e036c01740398142036c32c813f1b22232c06e8043106900be2c28008801b1454093400b805e002c28993e7001900c643f8798801b00340058513005e243c01c805d0116)) (q (ReplayFast.packedGroup 6 0xa0c7898382810728ac7099007219501ae04984e2805f29fc0359169045a00bc07981e7037901ae38c85a728fe08ea016c001060a0c1c18180d31aba1fda00fc0011af60c0c06d836d065e1014066400b8002036c0508933039a01f406e808c800f000406d8a8b0e96043c00380ab02d6002c0358d7a8017000402a806d0156043c06d800b0fba47dc174855b0ab20dc41ba808b01a635741de953880170004055810f01b6209436982b70d6e1dbc1748b7f06e224a460f4003824e007c0168897095a002c0bd80b5018a04b4397806d01121444001402d805a049a00fc1270002002c00f8a87022e01b409684af005a020c06580b50a22042429c8ba317422dac71e861502b61a3c9b34083805a399c096402d8016035419180da802f45a400b8d1505fe078c6e4401f80da007c0058fc3174e389413c80b5018a053c0934021802e0084117401f8016035426a81248017049c036800101062a34543800b017a3ffc5d38e2504f20564042400b8002020c5438a8d0016224449f8c5118b6314c69e8e591ef63f0c00f87e10226028407589330ce604b42b585d70e5e16dc101806901d20382005c00101062a1c546800b005a04b406084af1c2d002e000808301a22a1a001c109000614e45d18ba1174a39645b58e3d1bea002c0b6822d054628e2041c001010605fc0808fd882ff04b47338001010605ec08080b282b314444488159128d05ee09684af206904a664980d906d1020e0938001010604a4256817f020205ec28881870a762e8c5d08b6b0b1a38f42b38a3902b624820c3c00102fe04041dd417b800205ea0c2c72f18f614f40bc8ba3174a04140798ddf1bea289c8b489f71f8d04a6094817f0202050c0c0806c830728ac5138961286d06060008fff02122e8c2ba8cfd16d6377c141833126820ed451383971c26008417f8a0318fe2cda0bfc32302530004094817b8202349a0bcc4af0e5e14f45d18ba519fa34f46fa8a77280e00bc0bc89ce8183000406041298106224449f8c5314ee3dec62d8e5905aa31446ef8d3d025105d6448893f18b639646bb8c5314ee4d6c7bd8c4f1dea0b54397904519e206a40ba853c810f07944c98991010e08ac13a87c3093608ea0bcc383131e0f020bac50d29222df474e816700720724152822a803f224449f8c531ef6316c72c82d518a2377c69e801f025905ce000833100b5007e5158963112212bc397853d1aee00bc0d4850d003d04a6000889100da04b4257872f144e14f46bb802f19e206a44f585030a1a365400fc01f01e6146a041c10f01060344094814300da053e00084ad0a2214ec5d18b6b0146159c5d08e3d1bbe33f40848a27072e15d419893411472280c0aa89ba828700041dd4129a70609e2068c00100da3f0c5d18ba71c4a09e41d080c182120cb2041c001021e02ac04183231a06256c48a884b109244241b880650b9d02f600085111ffe04246de94c7174615d4442887919fa2dac1989341159102160008323054d020e000810f00da009c09684af005a04242a1832d174500b609684af021e01b4055805500ae24fc6288c5b189e316467e8d3d1bbe396477a8a2b072e289c29e8d7712c6143401687c90f863472016c0011b563234016808d027615ec327825b140500b6074802d0326263c38d81e70aee1bda02bc0ab00ae0c0c7f180a706ee023422984011b59015600080ab021e03ac09480e0804f000469340038956042429c8ba317422e945b58ee5169e002c9a08089029e017400192fc801706dc0134003911e220c61640018002002c03d4001800201543dd931b00050156093800ba42204b400580c100021f3428a800300aa0404041815b245a2e847728e3d1bd24f7448783cb07da0fbc52f8a5d03d6134c0f388a92b0228045d68c668107031488240558006000428a88fd1f550116084828305023f841d5837b06fa0962006c0fb018a24941d340018002011406880018182000c00581270a2a0034000812d095648b40448ba317422e945d38cfd16d63b946f48df5169e38946dd806d00aa29fc084857301060c648f6408382124d04001888f1106020c69187c517dd020e0018883111e053c02e808314ba241469185671a29020e441888f02120cc48e58d75004d015606291868003003400580c1024e14545488003010a052444a84ab245a0224a9d855d174a2e9c47788f111ee0284036811f1bea2d3c712835906ae493418b882d1f4e3e8c59f84df0a66119c4fe800103c6522c180400d801a002c060806d010604240938a9100061454096922d174237a471e8ba319fa1d2c0a1898700aa297c3e5828123da0a743474055822623bc47f943f022e256a006c00b018201b40418109024e000c28a812d245a2e9c7128ba316d633f40b29335076200344a088f111ee025a006c00b0182049c0018515025a48b45d18b6b00da020c0848165076a2e846f48ee519fa12ac43e83450286261c05e87cb00aa003205ec1090762000c8468567266a297c8e88a5b11e202f426895168107002c0608a91025a000c0a181732152203c8d78083090613d4261417395221d2c3768581022620943c78d910735050e3a5811315224f3484990a90bce0e6a07ccb930a5103360a5808c8183033403d80c101a315fc00140cd8182181c00140cb81fe0332060c06d024e032c06080f9025a) (q (ReplayFast.packedGroup 6 0x44c3f08a8b000623bc4658121023e03246ce817f0c0a02c41ff8340800b000c480801d0212006425588f9029e00145b5933501e10016001801909560074014814f0212007c002810f0e962d345d185390a1a01840348071028a01ae5948b690fbe0134208406189562d8425382f1018500a60a7810911f22404444854301e22e8a00fc24b069e12c200ec00312020064003801d00021d2c545800311de05b46d980e32379007600c8007003a000a002c4ab112a022403588f911e624040028d3d095602240358029003e2e945e3853905aa2d54283850d00c212145f740619a460bcc5be402981122d3c7bd83592716007c0798028800b02242558b4d17462f041ab83590a724e2c014850d17de0014195401d9202047c0448895095623e4479890111de007467e8d3d00c2141c2868073017a01ba039c00119fa1f0c125826704fe2e4c0dc8b1513fd01be035806f178e0b54066916903721c6456f406fa71604340e9823a80d729fc037809480c323cc47c8089112a12ac29c8ba1174a3b946fa8b4f1ef629fc1ac938b056a041407980290f86092c133827f055a085c0b04029821a29c417a401d811212ac5858b4d17462f045ef8a7f06ae14e49c583170a06141c2868fa70276034c008801d056a2f6c594867f11760a0200ec0f31cea16cc138810d0f86192a00cc001000e000c00c803f02b2018447a88fb0a22042400e853f19fa2dac69e8ba70502080c712824b00522522030c001000e00640ac81130fc2000c47780a1014a19cc28185d7005d010606e8376805f04241018e5b17b5007e9c5810d03b500765d18c5106b62524443882c8033001c00189010032042447c88f3003a1d2c0878041066a05aa00ec01d174631442a18117129100760848cfd16d634f4a0383eb017d001e0008a8b000623bc00f87e1000e51640bd8ba31b76377c3a58a2b144e25744f58b7f09125144000800311de2a2c3f0817b1b76044c05080eb018201e42c2811f027e0d041c78132800f0004545800311de007c3f0800711f623d42888fff02f636f45d189eb19fa2dac6ef9215091228ac29884c7003a057408483311a322b2200ec0011292221c8bd8c8918c2280c8659462800f0004545800311de044c3f080a101b619cc00380c1174614fc2818d951e9a22f43bc801c800f00043f08113000623bc050867301d62a2c003807d027e024406e8a630bf217ec867401f8006007c00088f328b22e8c5d38cfd1bbe38945158a27249a02e46448c61219609fc12587aa803f000c480801f01822e8c62885431292045c020401f8002000c47c88f312022a2c003801f030e1eb48fb86bb005e01cc2a18ba1174e3b94712806100d62522039c07300fe128c24b821f0d3a02146f78e9d292101861238151010a084c155402f91f201842a18ba3174a2e9c67e8d3d1bbe37d47128a2b144e2524100896b086a00ba030c00111f223cc48088ef0926128c24b80a7129231446298ddf1ef6289c9c5806113ee178c1338cfd1a7a377c13f823b04be020a0c3c001003e000c480800711f223cc54588ef000205ec4a48887105a0d6c5d18ddf1456289c4ae89eb1c7e2dfc2928cf282f700046288c0d18b5029e000802d015a036c8bd9209014e38fc68889a31e5e3bba0b0c555208a097c0e2406180024e2c04a8061021a16cc31d86430c8a08ec5ed8e8b16522cd464b9205113903be0778376803f00046b5875b2aba1c3c0018901005a001c06d88f911e62a2c4778821003e01a406e8119015e1fdc4be845d1b8a110c28189e1130e14fc5d18ba5174e377c6fa8f7b01163894100806102c229fa00fc001005a036c00f8a152085007e0008b7f1a1e276400f4061a7160982001c127025a000c0bd8189031604040c3806d00c2042425585110a722e8c5b59341174238f467e8ba506620ed484690e30ace490c14182f116e606ec51c852902aa06f468a84111a46265c23d418b80022a2c06290fe831304b4000800302f6040403680611516061c255810916660624288815b0a722e8c5d08cfd1c7a013414090050d1e1a720c4c001018a349a0c3c001016a46e20bdc17b025905fe000811f014224cc7d18673071e0f62090c001024105ee1e3806180c2049a068c00112525002030c00100062a2c068810101aa340c8dc8cc312b6248c48a8cf9106e211c425806102f601b2030c4c100c105ee084815b02f614e45d18ba119fa2dac772867f05060cc491783b50376474417f87c911a905ee249901b09cd05b6000810f0e962a2c8d78e4d23ee370c55741598002073a068c32300da034481a414f8212141ca03939f0a7103c65b58d3d0a6e02fa068c00100060344249818d092e03c208bc4970946042443d8887022e2cfc7b08249280e546c59282ff1d16075a08bc001021231c441689990a6e2f6c5ea8b29011647b2078c00301a20064084894518a2316c67e8b6b1a7a39641da83b10a7e13240d6401980022a2c01680f1096e33cc3078525071a28242758019015e366c6c5877104de26ba078c02d015a1c12068c06d01a203046d440d180da0004001800702922a2c4a28c5118b6313c67e8d3d1bbe396477a8a270a8614fc1ad89eb0b82140c2838c8d292236540b9810501e63a740ab8571023615ec50140cd84fe0a5c11340bd800a03cc1c1408b8f9203c2042c00501e6) (ReplayFast.packedGroup 6 0x27cc324823b01ea15b40fe40398006000400280250066202460c8ddf145630745e28be11846396459a8d3d18362fe441c80431956215442b88590072022c328864902ae099c1e081fd020e16b42d885511d3a322c4b69491140614f426982190559010e12d92010c92167c11d403f939e31bc8ff403d83761ac2017cc7f18b9009601284af1cf6000c01780251126224400284cd07ce187c0fd889f007a4e0ca81403d8002042c05580a1126603842248110804b0094014c57f000500960008003005e00142668033005200f401f814122c2009201fc00300022a0c3de8dd911de24044798855297a20dc01f84b719e612f46c285251a4100fe001800101b62a0c0558375040a3b7c66d89791b0a20d46bd8a052b4900f6001880b183230746ef8e25145629d44a2883901c900be00180331c9500a60128c231cb23ffc0008003000a009460e8e25128a308c72c8c4d05aa306469e8c1710f6221c0178029150613348e3889f1142228c01e9013047600fc370826d0f66026a01ec001150600f43f687e70d7225dc5608a6d1fb900fe0018d3d000a00cc11d82db04da09342d580f5007e3834116829701f100fe001800501ea00cc251804b0452078c29485ad171209445be403d80022a0c4998ec501da0a642928975256a3f72017c00300661ef41f38715278100a600180331016392c5938c23183a21ec72c8e2506b60c2c41640258ba2000a00cc003006601c40ec400981fe050a002c0030afe000c0fc8004800f202c0014005800e00b400284f911963644057883501ba00a2003c009000e000c2888fe88013002400c401d824a037407b877680330004491812522460b3466d80dd02323e7a004c00100060014091802d000e04940198a9f0012006400e810b014222443fb8a7d09e6261c0578dad005e03741ff8134803b000c00280070012006400e8123005a049419380ab06e20ddc76f8cdb1d46131441a80af08ae54dc0c740198002000c091802d024a24cc19380ab06e23b7c20182b88013000c0028007004a00f40049207003100f6091802d024a02ac04682d706e1002600184af0066202c6118e591aee306c53b8c1d178a2cd416a8c191a7a22446788175035200248228d5914fa4d6c05c88f9073a021c68840258006000400380331016307471284af000a04944778933127e05d402b4007800600040928033000e144401291b9151202dc60c8c231bbe3964891899f14563d8c29e402f8002000c53c89eb17f1009600180010066202c60e8e251846396460c8ddf1a7a14444a28e0d1c9631348a892e511f6128c6888dab0f3232342e68a031459001e092802d000a048c00381ab06ee0e3c06e401d8002048c01681251e6253ac0818df90239001e091802d024a12dc6798ea328ed00161718003824e04b40368001003a00942888003021200142ba8b33005e12ac29c8ba317422e9467e8b6b1dca0cc402682830fbe4d041d883b5037614a41eb83dd05e20ac47a187cf0dd611ec0038b7c805f2ccc084815b121a241c28884ab0a722e8c5d08cfd16d63b94198804d05061f7c1d883b513be47440dd852907ae0bc47a18ad4800b00040028101151a000c47780d512b50096000800502022a3400188ef004303144ad401d800200140808a8d016a050a002c12d024e0014036401780420bfa008c167020e16b40e480808013356467880c2800f0a0c14081b702dd0016002826b0002001c08987e1000a000c257802f11ea14447668ba317422e945b58d3d1dca29dc004810901460ec41da83dd0022005c68c884305f20bec4e891d10e361c9c3e7875d0471005e002802f001214447668ba316d604241da90e301462e946fa8cfd095e000c7a891e1167e005c38d872706622fba008c8ef03f6017c0088025025e0c9411c4009800e00bc00e8005007e00040558125007a04bc08987e1000623bc00490c3140a281c104403f800e00bc00e80050a2236f44f58008807b0004089800311de054c89640098002049405581130fc2000c4778009007a208c2a680590ba500f60008d0f091221cc19f8131136500760028511003900be0008005095e001c08987e1000623bc05080eb0ce600bc2a18c9d174602ac2c08583018203845af8a87025100be64e80548033036c8ec81cd029603740704007800a000c003810911f223cc48084af0a862e8c5d38cfd16d638941d894b5012d001e0018901005a001c00c80ab0e0a00a666d8134803b22441b04019993a0012003c001000a12bc001890101b623e4003810f00ae00644af83971a92326c64a871b0e4e2ca472c8a770a7a272c2868e53133a06e4633827f04962b6200cc007015612bc48080db11f223ccab680b9172a2ed46448b370032524429e8ba3174233f469e8ddf1dca4904513801d280e05ca00ec0e9020a02342a7813b047618f48e84019895e110c4b181b9008628ac0698c9b00220bf42284007895e22443978d4912be258cab680b9292206140bc80f30125001603680010006001c00c8005007e12ac44a8089003a23ec28880290e1e048472a810926c900a60008a8b000623bc0648d9d1b8618148dd8a09146614c423e89e2803b00040038005007e044c3f080191516000c47780a101d619cc2eb801d0002042425588ef029e00bc10185030a1a2f6c697806b007a298a00ec0010142)))) (q (q (ReplayFast.packedGroup 6 0x42425084951c4e00c460c8c1d19fa2dac69e8bc505061f7ca0385371a222df45ac816707160eac177834b1fc21c747c1403180060014000800f005e00443738495094205943de93a310061c3c38e8031098e1d7a018c01102122df400f8bee805f000c00080110212502400f8c1919fa34f46ef8283280e05a429b8a271456384c363905f140600bc4b84011800a01ec00880168053000c0008729183629dc60e8bc519c9004600780111d61009644580308023001400187bd029200446118b35004a144492a8c1d17c2056c23b93751cb22b0c60c8ddf072e14f425284991a222d643cc8389121a0fc44338650804b00446118e59001e00140a48fc301be006e016801a803b00140a480df011e12b404c838f108a14f2007c00500f6003c13e8010802f00140634011a812000a007c005018e00140a484cd00f5002e03d8005800615fc0018e81001e0064008800b000a005c04e4019800203540254017800604240198f391cba202c1ed919e8023000c005800f024a0094002812b0066397440585050a16308c60e8e591c4a150c8a88493094634444a4917b0156042c1bb808d060a00640a5400f800a0274001800b001e00443da87af00060424019880b1832308c67e8e59009a3af42a1853f17de125c91c4011800a027400180330016003c0848803183234f42588003021200cc4018c1919fa0a04917804d1a7a2dac0028109076a05a49a6884300cd003e001803300221ebc3da801d101630646118cfd1bbe39640008a89001604e4002800f013a002c002849319e614f4263850b1b56005a00ec003001600cc45b4019815604940b1837500ca11c200bc03d03fd00460018033100630646ef80110016003c001803301f9003e0008a89024a050c07f81e91bce0dbc048833f218a003a008c0030676002e0008003000a00cc297809f01b60274008893300163d340848379233e202a008c00300020014008809d00661ebc3da80170212202c60c8cfd1a7a377c75e8bef18c605f437380030066042479c863d05b5005e002809d0002000c00b80050a5e027c06d80d102be05dc01680110f6a1ebc019880b1832308c60e8ddf05aa39645f08bc50a7a0074055837706e20b0c6798cdb25c60a2c1c68835145616a442484db00310076001800500660c9c0468069045a29fc2398f6b083615c40239045023645ea00bc0010006036c002852f013e03440bb802d00221ed43d780330926128c24b8017015a0dbc1bb88351dbe037405588371d46183c05d897d10162fe46848c1919fa377c515817113ea134c271940304fd0046000800301b6001404f852f006600444998f4d06f2002c1aa801c804b0004025401d8006467c404400b800224cc06d809f0a5e002c06890fd003a0b0a008c003002200cc86840198006036c055837119b620d441b837719e6131c002809f00660064239822b036a06ec865803b18ba063c72480e70eb60c2200cc00300020014019852101062e645829190802f036c01680af0081004600184970946124c00280330022202460c8c1d1a7a389400c8949002e376442a88f306aa0a1c0b440198002036c002809f0a5e2a2449191551e9a256c45a8835109603ba00bc0030066202460e8e251846396460c8b6b000a14fc1aa8e828023000400180db000a027c297803302ee00b406880ad101220d41b783771832307441b81631dbe037467e8d3d1bbe2f8404e897d015e183c5138a2b1a1221ec0218b9522f6317468890cb2b3900160018005004a00a425780111ed2005c01b921317462e945b58ddf1bea006401c87b30f7200fc0278dcd00ab159c0518ab4809f00043d68e1f01f6403c30a8d61022a4f5201fc003000200e43dc8029002200dc9098ba91c022e9453b8b4f1bea12bc01988970c3e00fa01cc0030022013c01bc0030002009400b8e1f01f600447b48020802f000c031802880230004001802501aa00e407d8e1f00221eb400b80ab006e04bc4c4808d08920b8c08840178002000c00887b90f66009401c80fb016600a48a78fe91832141c2868ddf224d00460008003000a009401c80fb0166387c06a8029095e00cc40284091832308c28185070a1a144409e8b6b1bbe0b547a6839714560de44b1896129222df459d8011002e0eca01cc003005212bc1f38c231cb201549d0803880ab000c000802907ce308c72c82d51832377c69e84af00662fe45158d771fd2258c4b0850d08722df464380110962016a008c003005212bc00280330212004201cc001004a248c06a8029000a07446bd81d4805300a401c404f8a22013a01cc001004a035401c804b81f6330a01cc0390002000c01280d5029a2a2407f80ab1db6346c64889d913b6139a01cc0030072009406a814d0095003e00180011512003a025c00302b600142888033100630646118d3d166a2b0c72c82b100ba46248d181e5078203d4083820b265e486201cc0290002000c01280c51512248c0028033029a1b9c4ad880917f203ec07f8c19183a306c4f58d3d1bbe2f14515895d0072411402583c10dc2022c4c38e411a1e1d4c3fa404b800600140198bf91012306469e8ddf183a2f845e29045009606a45158c231cb20b542d68c6300aa09c4136825f1a4625c42b785c1089e192c29e82a1045501562d7823b0ada15bc2a889691a45012e12d85372402) (ReplayFast.packedGroup 5 0x16002800f00ed011e002800f0091011600786148007187c0014043801e0a32000c0010fed01060028148807f001483b403d9ed2000a01dd14f000500e6000904a806f00040078932806b001425d4033800a02a2018c00f021500be00780fa805700045344029801e0382012c00501bd008e00080b2803f003c05040198f72000a00ac00f0ce5001e0018005001e052400a8fff1746377c00380190152007c3d987b917ee1afc0108a2b0c2900862668016803f201c0014019800a000c00a81491ffe00640038ba5169e2e8471e8ba316d61c4438e88070f661ac420d801f00aa14440aa807506363b64842835706f655ea00fc511111e220c3cc837f0146159c0678ab4802b001403d8005029200540078001126603ec54480208033003c00281490032005626680c6802700040c140118006000435787291456289c4b18a03190e322421c8025093251ea007c005018e000c00280110026003c00a8cfd16d6007c0f98fc317523804992880b21e61c4c3588aff163e011200ac003001e004c5d18c190c31003e000801500260044007801f1f862e8c2c38a850195007e00180050002003c00a80ff0026004408480b3001650243de801f1832308c67e8d3d1bbe2cd414187df280e14dc0b48a271c2615240118a0302ae4cac64340158006001400980110212453c60c8c2319fa39641418fc3002a3ffc950831124ca14fc781850500a1005600180110212004c8a78c1919fa0a046118e591bbe005426584d30a7a289c01540158006000400881090026453c60c8d3d0a6e33f41418281183629dc60e8be118463964394800f002a10cc25281c1089e14f44e8888b10fe00945f48d231736311c29089110536152a00ac003000a004c8a78c19005e01ec00180050026453c6118e59002214f40848c191a7a14dc67e8283183629dc286949116ee009463381470052005497a402f800200440848d3d0a6e377c00984991b5632340158a270962280a015c493001e031401580108027002c00180050022042400780130a2207cc06f84c101aa0ddc175802f204214e2017c003000a0044084801303e6130400780d501be0ddc01793e9006a00c414182eb0a221ef40ad91710492111c6c9846d07963efc59640318006001400881f301be1ef45908cfd1dca30641e5880303c2090a009c001005e0044084800f02ca1b9c018814f0026110c0198c191846305c67e8b6b1a7a396414087df0a6e14e4286829b052e52445ac838b1a720eac3cc92ef063e457a019c001000600140178013097e1ef4401870f13d1004e0028001001e2a246bd80128063000400280030022003c01786e702ca)) (q (ReplayFast.packedGroup 3 0x33f40028003018a00bc01b801f000e0424a038fc306620a0c01280290072289c7098009001b010c013813701b2035c00a802b1e99002660d8a771832377c69e8169040600fc4538010800b000c062802f006e001c002803b1846396400e801b007a050a001d161000e00ec0068003000b02d4002803d00110036003803b0062000c00b800d0302008a006c01702123ffc5d18b6b268233f45d08ee51bbe001c001803b006601140848331280e001c1cb9241211a159c1d880130032011a001c0032a06316c72c9264800f001c60c8c231cb2002c7ff801700821334060800c800f001c005400d801e0032024c00f00a5) (q (ReplayFast.packedGroup 1 0x8460e8e25288a047c01b801f004a00b4000803506ed00160018007000a005c004803b005e007c0628033011a005c01b800c8013308c72c8c191bbe) (ReplayFast.packedGroup 0 0x16001c0018037000a000401d80310066005c26680488003))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h16 h24 h30 h32 h40 h46 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2456 u40 40) u46 46) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z548,(R Z3130 u57 57),Z548,Z548⟩,⟨Z1186,Z3729,Z1186,Z1186⟩,(R Z1922 u97 97)⟩,⟨⟨Z157,Z2637,Z157,Z157⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z3263,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u89 Z1370 89),Z3866,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2061⟩,⟨⟨Z263,Z2797,Z263,Z263⟩,⟨(R Z908 u17 17),Z3422,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1552 u96 96),(R u105 Z2207 105)⟩,⟨⟨Z347,Z2991,Z347,Z347⟩,⟨Z1052,Z3564,Z1052,Z1052⟩,Z1796,Z2357⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u80 Z2479 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z580,(R (R (R Z3179 u46 46) u54 54) u64 64),Z580,Z580⟩,⟨Z1237,Z3763,Z1237,Z1237⟩,Z1959⟩,⟨⟨Z181,(R u49 Z2692 49),Z181,Z181⟩,⟨Z741,Z3317,Z741,Z741⟩,⟨(R u32 Z1405 32),Z3882,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2077⟩,⟨⟨Z286,Z2821,Z286,Z286⟩,⟨Z953,Z3451,Z953,Z953⟩,Z1579,Z2236⟩,⟨⟨Z386,Z3031,Z386,Z386⟩,⟨(R Z1091 u81 81),Z3614,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1826,Z2376⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2531 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u80 Z610 80),(R u118 Z3199 118),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3800,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1993⟩,⟨⟨(R u1 Z200 1),(R u113 Z2726 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z759 80),Z3337,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1440,Z3914,Z1440,Z1440⟩,(R u41 Z2121 41)⟩,⟨⟨Z304,(R (R (R Z2862 u24 24) u54 54) u64 64),Z304,Z304⟩,⟨Z989,Z3498,Z989,Z989⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2261⟩,⟨⟨Z478,Z3066,Z478,Z478⟩,⟨(R u118 Z1130 118),Z3653,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1851,Z2396⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2588 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z652,Z3242,Z652,Z652⟩,⟨(R u89 Z1323 89),Z3847,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z2016⟩,⟨⟨(R u65 Z237 65),(R u118 Z2780 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u80 Z825 80),Z3380,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u89 Z1485 89),Z2170⟩,⟨⟨Z328,Z2958,Z328,Z328⟩,⟨Z1020,Z3528,Z1020,Z1020⟩,Z1756,(R u41 Z2289 41)⟩,⟨⟨Z512,(R Z3100 u116 116),Z512,Z512⟩,⟨Z1166,Z3684,Z1166,Z1166⟩,Z1881,Z2416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z560 u73 73),Z3135,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1193,Z3735,Z1193,Z1193⟩,(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨⟨Z161,Z2641,Z161,Z161⟩,⟨(R u80 Z700 80),Z3295,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u89 Z1380 89),Z3870,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2065⟩,⟨⟨Z267,Z2804,Z267,Z267⟩,⟨Z923,Z3430,Z923,Z923⟩,(R u32 Z1557 32),(R u105 Z2211 105)⟩,⟨⟨Z352,Z3004,Z352,Z352⟩,⟨(R Z1067 u17 17),Z3575,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1800,Z2364⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2491 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z587 u16 16),(R (R (R Z3183 u30 30) u46 46) u54 54),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1246,Z3769,Z1246,Z1246⟩,(R u118 Z1964 118)⟩,⟨⟨Z185,(R u49 Z2699 49),Z185,Z185⟩,⟨(R Z745 u16 16),Z3321,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1409,Z3893,Z1409,Z1409⟩,Z2082⟩,⟨⟨Z290,Z2828,Z290,Z290⟩,⟨(R Z960 u17 17),Z3458,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1596,Z2240⟩,⟨⟨Z391,Z3035,Z391,Z391⟩,⟨Z1101,Z3618,Z1101,Z1101⟩,Z1833,Z2380⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 (R u113 Z2554 113) 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z621,Z3211,Z621,Z621⟩,⟨(R u25 Z1292 25),Z3821,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z207 1),(R u118 Z2768 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z776,Z3345,Z776,Z776⟩,(R u25 Z1458 25),(R Z2143 u46 46)⟩,⟨⟨Z308,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z308,Z308⟩,⟨Z1003,Z3505,Z1003,Z1003⟩,Z1724,Z2265⟩,⟨⟨(R Z484 u9 9),(R Z3073 u64 64),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u118 Z1137 118),Z3661,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1862,Z2400⟩⟩,⟨⟨⟨Z141,Z2600,Z141,Z141⟩,⟨Z659,Z3247,Z659,Z659⟩,⟨(R u25 Z1342 25),Z3853,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z2021⟩,⟨⟨Z247,(R u118 Z2784 118),Z247,Z247⟩,⟨(R (R u80 Z829 80) u96 96),Z3392,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,(R u89 Z1492 89),Z2177⟩,⟨⟨Z332,Z2963,Z332,Z332⟩,⟨Z1029,Z3534,Z1029,Z1029⟩,(R Z1763 u97 97),(R Z2300 u46 46)⟩,⟨⟨Z520,(R Z3104 u116 116),Z520,Z520⟩,⟨(R Z1170 u24 24),Z3699,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1896 u33 33),Z2423⟩⟩⟩,⟨⟨⟨⟨Z35,Z2467,Z35,Z35⟩,⟨Z565,Z3145,Z565,Z565⟩,⟨Z1198,Z3754,Z1198,Z1198⟩,(R (R Z1949 u46 46) u54 54)⟩,⟨⟨Z173,Z2645,Z173,Z173⟩,⟨Z722,Z3302,Z722,Z722⟩,⟨Z1392,Z3874,Z1392,Z1392⟩,Z2069⟩,⟨⟨Z275,Z2809,Z275,Z275⟩,⟨(R Z932 u81 81),Z3437,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u32 Z1561 32),Z2228⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3008,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1072,Z3586,Z1072,Z1072⟩,Z1810,Z2368⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2507 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u80 Z596 80),(R u118 Z3189 118),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1253 u96 96),Z3776,(R Z1253 u96 96),(R Z1253 u96 96)⟩,Z1968⟩,⟨⟨Z189,(R u118 (R u113 Z2712 113) 118),Z189,Z189⟩,⟨(R Z749 u16 16),Z3325,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1414,Z3901,Z1414,Z1414⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z294,Z2832,Z294,Z294⟩,⟨Z969,Z3464,Z969,Z969⟩,(R Z1600 u96 96),Z2244⟩,⟨⟨(R u80 Z397 80),(R Z3048 u121 121),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R (R Z1119 u24 24) u30 30) u54 54),Z3635,(R (R (R Z1119 u24 24) u30 30) u54 54),(R (R (R Z1119 u24 24) u30 30) u54 54)⟩,(R Z1840 u40 40),Z2385⟩⟩,⟨⟨⟨Z113,(R u113 Z2558 113),Z113,Z113⟩,⟨Z634,Z3226,Z634,Z634⟩,⟨(R Z1314 u30 30),Z3827,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z2002 u40 40)⟩,⟨⟨Z218,(R u118 Z2772 118),Z218,Z218⟩,⟨(R u80 Z808 80),Z3352,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u25 Z1465 25),(R u105 Z2147 105)⟩,⟨⟨Z315,Z2874,Z315,Z315⟩,⟨(R Z1010 u24 24),Z3512,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z1737 u33 33),Z2269⟩,⟨⟨Z501,(R Z3078 u64 64),Z501,Z501⟩,⟨Z1142,Z3670,Z1142,Z1142⟩,(R Z1868 u116 116),Z2405⟩⟩,⟨⟨⟨Z149,(R u113 Z2615 113),Z149,Z149⟩,⟨(R Z667 u73 73),Z3251,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u25 Z1352 25),Z3857,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z2026⟩,⟨⟨Z255,Z2789,Z255,Z255⟩,⟨Z896,Z3397,Z896,Z896⟩,Z1536,(R u41 Z2184 41)⟩,⟨⟨Z336,(R Z2970 u57 57),Z336,Z336⟩,⟨(R Z1038 u116 116),Z3542,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1772,(R u105 Z2309 105)⟩,⟨⟨Z530,Z3109,Z530,Z530⟩,⟨Z1174,Z3706,Z1174,Z1174⟩,Z1901,Z2427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2473,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z573,(R Z3153 u121 121),Z573,Z573⟩,⟨Z1230,Z3759,Z1230,Z1230⟩,Z1955⟩,⟨⟨Z177,Z2650,Z177,Z177⟩,⟨Z737,(R Z3313 u96 96),Z737,Z737⟩,⟨(R u32 Z1401 32),Z3878,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2073⟩,⟨⟨Z282,Z2817,Z282,Z282⟩,⟨Z941,Z3445,Z941,Z941⟩,Z1568,Z2232⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3021 u57 57),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1082,Z3609,Z1082,Z1082⟩,(R Z1817 u97 97),Z2372⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2524 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 Z604 80),(R u118 Z3193 118),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3791,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1977⟩,⟨⟨Z193,(R u113 Z2719 113),Z193,Z193⟩,⟨(R u80 Z754 80),Z3331,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1430,Z3908,Z1430,Z1430⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z299,Z2836,Z299,Z299⟩,⟨Z980,Z3491,Z980,Z980⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2257⟩,⟨⟨Z471,Z3054,Z471,Z471⟩,⟨(R u118 Z1125 118),Z3644,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1844 u40 40),Z2389⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2578 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z644 u9 9),(R Z3233 u64 64),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1318 89),Z3831,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z2010⟩,⟨⟨(R u65 Z227 65),(R u118 Z2776 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u80 Z816 80),Z3368,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u89 Z1478 89),(R u105 Z2151 105)⟩,⟨⟨Z319,(R u118 Z2882 118),Z319,Z319⟩,⟨(R Z1015 u24 24),Z3522,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1752,Z2274⟩,⟨⟨(R Z506 u73 73),Z3088,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1162,Z3677,Z1162,Z1162⟩,Z1873,Z2412⟩⟩,⟨⟨⟨Z153,Z2633,Z153,Z153⟩,⟨Z676,Z3259,Z676,Z676⟩,⟨(R u25 Z1357 25),Z3862,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2057⟩,⟨⟨Z259,Z2793,Z259,Z259⟩,⟨Z901,Z3415,Z901,Z901⟩,Z1546,(R u105 Z2197 105)⟩,⟨⟨Z343,Z2985,Z343,Z343⟩,⟨Z1042,Z3557,Z1042,Z1042⟩,Z1784,(R u105 Z2319 105)⟩,⟨⟨(R Z538 u9 9),Z3119,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1180,Z3719,Z1180,Z1180⟩,Z1912,Z2432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z2457 u16 16) u40 40) u46 46),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z555,(R Z3131 u57 57),Z555,Z555⟩,⟨Z1187,Z3730,Z1187,Z1187⟩,(R Z1923 u97 97)⟩,⟨⟨Z158,Z2638,Z158,Z158⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z3291,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u89 Z1371 89),Z3867,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2062⟩,⟨⟨Z264,Z2801,Z264,Z264⟩,⟨Z920,Z3424,Z920,Z920⟩,Z1553,(R u105 Z2208 105)⟩,⟨⟨Z348,(R Z2994 u121 121),Z348,Z348⟩,⟨Z1057,Z3566,Z1057,Z1057⟩,Z1797,Z2358⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u80 Z2480 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z581,(R (R (R Z3180 u30 30) u54 54) u64 64),Z581,Z581⟩,⟨Z1239,Z3764,Z1239,Z1239⟩,(R u118 Z1960 118)⟩,⟨⟨Z182,(R u49 Z2693 49),Z182,Z182⟩,⟨Z742,Z3318,Z742,Z742⟩,⟨(R u32 Z1406 32),Z3884,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2078⟩,⟨⟨Z287,Z2822,Z287,Z287⟩,⟨Z954,Z3452,Z954,Z954⟩,Z1593,Z2237⟩,⟨⟨(R u80 Z387 80),Z3032,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1093 u81 81),Z3615,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1827,Z2377⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2532 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z615,(R u118 Z3201 118),Z615,Z615⟩,⟨Z1288,Z3803,Z1288,Z1288⟩,Z1994⟩,⟨⟨(R u1 Z201 1),(R u118 Z2762 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z760 80),Z3339,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1441 u96 96),Z3915,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u41 Z2125 41)⟩,⟨⟨Z305,(R (R (R Z2863 u24 24) u40 40) u54 54),Z305,Z305⟩,⟨Z992,Z3500,Z992,Z992⟩,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),Z2262⟩,⟨⟨(R Z480 u9 9),Z3067,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u118 Z1131 118),Z3654,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1853,Z2397⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2589 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z653,Z3243,Z653,Z653⟩,⟨(R u89 Z1324 89),Z3848,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z2018⟩,⟨⟨(R u65 Z238 65),(R u118 Z2781 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u80 Z826 80) u96 96),Z3384,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,(R u89 Z1486 89),(R u41 Z2171 41)⟩,⟨⟨Z329,Z2959,Z329,Z329⟩,⟨Z1021,Z3530,Z1021,Z1021⟩,Z1757,(R u41 Z2293 41)⟩,⟨⟨Z517,Z3101,Z517,Z517⟩,⟨Z1167,Z3686,Z1167,Z1167⟩,(R Z1892 u33 33),Z2417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z561 u73 73),Z3139,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1195,Z3739,Z1195,Z1195⟩,(R (R Z1946 u40 40) u46 46)⟩,⟨⟨Z164,Z2642,Z164,Z164⟩,⟨Z703,Z3296,Z703,Z703⟩,⟨(R u89 Z1381 89),Z3871,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2066⟩,⟨⟨Z268,Z2805,Z268,Z268⟩,⟨Z924,Z3433,Z924,Z924⟩,(R u32 Z1558 32),(R u105 Z2212 105)⟩,⟨⟨Z353,Z3005,Z353,Z353⟩,⟨(R Z1068 u17 17),Z3581,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1801,Z2365⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2495 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z588 u16 16),(R (R (R (R Z3184 u30 30) u46 46) u54 54) u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1248 u96 96),Z3771,(R Z1248 u96 96),(R Z1248 u96 96)⟩,Z1965⟩,⟨⟨Z186,(R u49 Z2700 49),Z186,Z186⟩,⟨(R Z746 u16 16),Z3322,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 Z1411 32),Z3896,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u41 Z2085 41)⟩,⟨⟨Z291,Z2829,Z291,Z291⟩,⟨(R Z962 u17 17),Z3460,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1597,Z2241⟩,⟨⟨(R u80 Z393 80),Z3042,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R (R Z1116 u24 24) u30 30),Z3619,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1834,Z2381⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 (R u113 Z2555 113) 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z622,Z3223,Z622,Z622⟩,⟨(R u25 Z1296 25),Z3823,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z211 1),(R u118 Z2769 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z804 80),Z3347,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u25 Z1459 25),(R u105 Z2144 105)⟩,⟨⟨Z309,(R u118 Z2868 118),Z309,Z309⟩,⟨Z1004,Z3506,Z1004,Z1004⟩,Z1725,Z2266⟩,⟨⟨Z496,(R Z3074 u64 64),Z496,Z496⟩,⟨Z1138,Z3665,Z1138,Z1138⟩,(R Z1865 u116 116),Z2401⟩⟩,⟨⟨⟨Z146,(R u113 Z2612 113),Z146,Z146⟩,⟨Z660,Z3248,Z660,Z660⟩,⟨(R u25 Z1343 25),Z3854,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z2022⟩,⟨⟨Z249,(R u118 Z2785 118),Z249,Z249⟩,⟨Z883,Z3393,Z883,Z883⟩,Z1497,(R u41 Z2181 41)⟩,⟨⟨Z333,Z2964,Z333,Z333⟩,⟨Z1032,Z3536,Z1032,Z1032⟩,Z1765,(R u105 Z2303 105)⟩,⟨⟨Z521,Z3105,Z521,Z521⟩,⟨(R Z1171 u24 24),Z3701,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1897 u33 33),Z2424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u80 Z2468 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z567,Z3146,Z567,Z567⟩,⟨Z1199,Z3755,Z1199,Z1199⟩,(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨⟨Z174,Z2646,Z174,Z174⟩,⟨Z724,Z3304,Z724,Z724⟩,⟨Z1394,Z3875,Z1394,Z1394⟩,Z2070⟩,⟨⟨Z276,Z2813,Z276,Z276⟩,⟨(R Z933 u81 81),Z3439,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u32 Z1562 32),Z2229⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3009,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1076,Z3589,Z1076,Z1076⟩,(R Z1813 u97 97),Z2369⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2511 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u80 Z597 80),Z3190,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u25 Z1256 25),Z3778,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u118 Z1969 118)⟩,⟨⟨Z190,(R u118 (R u113 Z2713 113) 118),Z190,Z190⟩,⟨(R u80 Z751 80),Z3326,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1418,Z3902,Z1418,Z1418⟩,(R u105 Z2101 105)⟩,⟨⟨Z295,Z2833,Z295,Z295⟩,⟨Z970,Z3465,Z970,Z970⟩,(R Z1602 u96 96),Z2247⟩,⟨⟨Z402,(R Z3049 u121 121),Z402,Z402⟩,⟨(R (R Z1120 u30 30) u54 54),Z3637,(R (R Z1120 u30 30) u54 54),(R (R Z1120 u30 30) u54 54)⟩,(R Z1841 u40 40),Z2386⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z639 u9 9),Z3227,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1315 89),Z3828,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z2003⟩,⟨⟨(R u65 Z221 65),(R u118 Z2773 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z810 80),Z3359,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u25 Z1466 25),(R u105 Z2148 105)⟩,⟨⟨Z316,Z2875,Z316,Z316⟩,⟨(R Z1011 u24 24),Z3514,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1749,Z2271⟩,⟨⟨Z502,Z3081,Z502,Z502⟩,⟨Z1148,Z3672,Z1148,Z1148⟩,(R Z1869 u116 116),Z2408⟩⟩,⟨⟨⟨Z150,(R u113 Z2616 113),Z150,Z150⟩,⟨(R Z669 u73 73),Z3255,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u25 Z1353 25),Z3859,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2027⟩,⟨⟨Z256,Z2790,Z256,Z256⟩,⟨Z898,Z3399,Z898,Z898⟩,Z1543,(R u41 Z2185 41)⟩,⟨⟨Z340,(R Z2971 u57 57),Z340,Z340⟩,⟨(R Z1039 u116 116),Z3543,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1774,(R u105 Z2313 105)⟩,⟨⟨Z531,Z3113,Z531,Z531⟩,⟨Z1175,Z3708,Z1175,Z1175⟩,Z1906,Z2428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u80 Z2474 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z574,(R Z3156 u121 121),Z574,Z574⟩,⟨Z1231,Z3760,Z1231,Z1231⟩,(R u118 Z1956 118)⟩,⟨⟨Z178,Z2651,Z178,Z178⟩,⟨Z738,(R Z3314 u96 96),Z738,Z738⟩,⟨Z1402,Z3879,Z1402,Z1402⟩,Z2074⟩,⟨⟨Z283,Z2818,Z283,Z283⟩,⟨Z942,Z3446,Z942,Z942⟩,Z1570,Z2233⟩,⟨⟨(R u80 Z381 80),(R Z3023 u57 57),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1083,Z3610,Z1083,Z1083⟩,Z1818,Z2373⟩⟩,⟨⟨⟨Z87,(R u49 Z2525 49),Z87,Z87⟩,⟨Z607,Z3194,Z607,Z607⟩,⟨(R u89 Z1272 89),Z3793,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1989⟩,⟨⟨Z194,(R u113 Z2720 113),Z194,Z194⟩,⟨(R u80 Z755 80),Z3332,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1434,Z3909,Z1434,Z1434⟩,Z2117⟩,⟨⟨Z300,Z2839,Z300,Z300⟩,⟨Z981,Z3493,Z981,Z981⟩,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z2258⟩,⟨⟨Z472,Z3055,Z472,Z472⟩,⟨Z1126,Z3647,Z1126,Z1126⟩,Z1845,Z2390⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2579 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z646,(R Z3234 u64 64),Z646,Z646⟩,⟨(R u89 Z1319 89),Z3832,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z2012⟩,⟨⟨(R u65 Z231 65),(R u118 Z2777 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u80 Z818 80),Z3372,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u89 Z1479 89),(R u105 Z2152 105)⟩,⟨⟨Z320,(R Z2891 u116 116),Z320,Z320⟩,⟨Z1016,Z3524,Z1016,Z1016⟩,Z1753,Z2276⟩,⟨⟨(R Z508 u73 73),Z3094,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1163,Z3679,Z1163,Z1163⟩,Z1874,Z2413⟩⟩,⟨⟨⟨Z154,Z2634,Z154,Z154⟩,⟨(R (R Z692 u16 16) u30 30),Z3260,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1366,Z3863,Z1366,Z1366⟩,Z2058⟩,⟨⟨Z260,Z2794,Z260,Z260⟩,⟨Z902,Z3417,Z902,Z902⟩,(R Z1547 u96 96),(R u105 Z2198 105)⟩,⟨⟨Z344,Z2986,Z344,Z344⟩,⟨Z1044,Z3559,Z1044,Z1044⟩,(R Z1786 u33 33),(R u105 Z2320 105)⟩,⟨⟨Z543,Z3120,Z543,Z543⟩,⟨Z1182,Z3722,Z1182,Z1182⟩,Z1913,Z2433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z2458 u16 16) u46 46) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z556,Z3133,Z556,Z556⟩,⟨Z1191,Z3732,Z1191,Z1191⟩,Z1924⟩,⟨⟨Z159,Z2639,Z159,Z159⟩,⟨(R u80 Z698 80),Z3292,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u89 Z1378 89),Z3868,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2063⟩,⟨⟨Z265,Z2802,Z265,Z265⟩,⟨Z921,Z3425,Z921,Z921⟩,(R u32 Z1555 32),(R u105 Z2209 105)⟩,⟨⟨Z350,(R Z2997 u121 121),Z350,Z350⟩,⟨(R Z1063 u17 17),Z3570,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1798,Z2359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2482,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z585,(R (R (R Z3181 u30 30) u46 46) u64 64),Z585,Z585⟩,⟨Z1240,Z3765,Z1240,Z1240⟩,(R u118 Z1962 118)⟩,⟨⟨Z183,(R u49 Z2694 49),Z183,Z183⟩,⟨Z743,Z3319,Z743,Z743⟩,⟨(R u32 Z1407 32),Z3885,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2079⟩,⟨⟨Z288,Z2823,Z288,Z288⟩,⟨Z955,Z3455,Z955,Z955⟩,Z1594,Z2238⟩,⟨⟨(R u80 Z388 80),Z3033,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1094 u81 81),Z3616,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1828,Z2378⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2548 u54 54),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z618,(R u118 Z3202 118),Z618,Z618⟩,⟨(R u25 Z1290 25),Z3806,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1996⟩,⟨⟨(R u1 Z205 1),(R u118 Z2763 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z764,Z3340,Z764,Z764⟩,⟨(R Z1443 u96 96),Z3916,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u41 Z2126 41)⟩,⟨⟨Z306,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z306,Z306⟩,⟨Z993,Z3501,Z993,Z993⟩,Z1712,Z2263⟩,⟨⟨(R Z481 u9 9),Z3068,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u118 Z1134 118),Z3656,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1857,Z2398⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2590 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z654,Z3244,Z654,Z654⟩,⟨Z1340,Z3849,Z1340,Z1340⟩,Z2019⟩,⟨⟨(R u65 Z239 65),(R u118 Z2782 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u80 Z827 80) u96 96),Z3385,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,(R u89 Z1490 89),(R u41 Z2173 41)⟩,⟨⟨Z330,Z2961,Z330,Z330⟩,⟨Z1023,Z3531,Z1023,Z1023⟩,(R Z1761 u97 97),(R u41 Z2294 41)⟩,⟨⟨Z518,(R Z3102 u116 116),Z518,Z518⟩,⟨Z1168,Z3688,Z1168,Z1168⟩,(R Z1893 u33 33),Z2418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z562 u73 73),Z3140,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1196,Z3752,Z1196,Z1196⟩,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z165,Z2643,Z165,Z165⟩,⟨(R u80 Z708 80),Z3298,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u89 Z1382 89),Z3872,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2067⟩,⟨⟨Z270,Z2806,Z270,Z270⟩,⟨Z925,Z3434,Z925,Z925⟩,(R u32 Z1559 32),Z2221⟩,⟨⟨Z354,Z3006,Z354,Z354⟩,⟨Z1070,Z3582,Z1070,Z1070⟩,Z1808,Z2366⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z590 u16 16),Z3185,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1249 u96 96),Z3773,(R Z1249 u96 96),(R Z1249 u96 96)⟩,(R u118 Z1966 118)⟩,⟨⟨Z187,(R Z2705 u54 54),Z187,Z187⟩,⟨(R Z747 u16 16),Z3323,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1412 32),Z3897,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u41 Z2086 41)⟩,⟨⟨Z292,Z2830,Z292,Z292⟩,⟨Z967,Z3462,Z967,Z967⟩,Z1598,Z2242⟩,⟨⟨(R u80 Z394 80),Z3043,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R (R Z1117 u24 24) u30 30) u54 54),Z3620,(R (R (R Z1117 u24 24) u30 30) u54 54),(R (R (R Z1117 u24 24) u30 30) u54 54)⟩,Z1838,Z2382⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2556 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z627,Z3224,Z627,Z627⟩,⟨(R u25 Z1297 25),Z3824,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z212 1),(R u118 Z2770 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z805 80),Z3349,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u25 Z1460 25),(R u105 Z2145 105)⟩,⟨⟨Z310,(R u118 Z2869 118),Z310,Z310⟩,⟨Z1005,Z3509,Z1005,Z1005⟩,Z1728,Z2267⟩,⟨⟨Z497,(R Z3075 u64 64),Z497,Z497⟩,⟨(R u118 Z1139 118),Z3666,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1866,Z2402⟩⟩,⟨⟨⟨Z147,(R u113 Z2613 113),Z147,Z147⟩,⟨(R Z665 u73 73),Z3249,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u25 Z1344 25),Z3855,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z2024⟩,⟨⟨Z250,(R u118 Z2786 118),Z250,Z250⟩,⟨Z894,Z3394,Z894,Z894⟩,Z1534,(R u41 Z2182 41)⟩,⟨⟨Z334,Z2965,Z334,Z334⟩,⟨Z1036,Z3538,Z1036,Z1036⟩,Z1770,(R u105 Z2307 105)⟩,⟨⟨Z522,Z3107,Z522,Z522⟩,⟨(R Z1172 u24 24),Z3703,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1899,Z2425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u80 Z2470 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z568,Z3147,Z568,Z568⟩,⟨Z1200,Z3756,Z1200,Z1200⟩,(R u118 Z1953 118)⟩,⟨⟨Z175,Z2647,Z175,Z175⟩,⟨Z735,Z3307,Z735,Z735⟩,⟨(R u32 Z1399 32),Z3876,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2071⟩,⟨⟨Z277,Z2815,Z277,Z277⟩,⟨(R Z934 u81 81),Z3441,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u32 Z1563 32),Z2230⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3016,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1077,Z3591,Z1077,Z1077⟩,(R Z1814 u97 97),Z2370⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u80 Z602 80),Z3191,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u25 Z1257 25),Z3780,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u118 Z1970 118)⟩,⟨⟨Z191,(R u118 (R u113 Z2714 113) 118),Z191,Z191⟩,⟨(R u80 Z752 80),Z3327,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1428,Z3903,Z1428,Z1428⟩,(R u105 Z2102 105)⟩,⟨⟨Z297,Z2834,Z297,Z297⟩,⟨Z971,Z3467,Z971,Z971⟩,(R Z1603 u96 96),Z2254⟩,⟨⟨Z459,(R Z3051 u121 121),Z459,Z459⟩,⟨(R (R (R Z1121 u24 24) u30 30) u54 54),Z3639,(R (R (R Z1121 u24 24) u30 30) u54 54),(R (R (R Z1121 u24 24) u30 30) u54 54)⟩,Z1842,Z2387⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2576 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z640 u9 9),Z3229,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1316 89),Z3829,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z2004⟩,⟨⟨(R u65 Z225 65),(R u118 Z2774 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u80 Z812 80),Z3363,(R u80 Z812 80),(R u80 Z812 80)⟩,(R Z1471 u30 30),(R u105 Z2149 105)⟩,⟨⟨Z317,(R u118 Z2880 118),Z317,Z317⟩,⟨(R Z1012 u24 24),Z3515,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1750,Z2272⟩,⟨⟨Z503,Z3082,Z503,Z503⟩,⟨Z1160,Z3674,Z1160,Z1160⟩,(R Z1870 u116 116),Z2410⟩⟩,⟨⟨⟨Z151,(R u113 Z2617 113),Z151,Z151⟩,⟨(R Z670 u73 73),Z3256,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1355 25),Z3860,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2028⟩,⟨⟨Z257,Z2791,Z257,Z257⟩,⟨Z899,Z3412,Z899,Z899⟩,Z1544,(R u41 Z2186 41)⟩,⟨⟨Z341,Z2983,Z341,Z341⟩,⟨(R Z1040 u116 116),Z3553,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1775,(R u105 Z2314 105)⟩,⟨⟨Z532,Z3114,Z532,Z532⟩,⟨Z1178,Z3712,Z1178,Z1178⟩,Z1907,Z2430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u80 Z2476 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z575,(R Z3157 u121 121),Z575,Z575⟩,⟨Z1233,Z3761,Z1233,Z1233⟩,Z1957⟩,⟨⟨Z179,Z2652,Z179,Z179⟩,⟨Z739,(R Z3315 u96 96),Z739,Z739⟩,⟨Z1403,Z3880,Z1403,Z1403⟩,Z2075⟩,⟨⟨Z284,Z2819,Z284,Z284⟩,⟨Z943,Z3447,Z943,Z943⟩,Z1571,Z2234⟩,⟨⟨(R u80 Z384 80),(R Z3025 u57 57),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1084,Z3611,Z1084,Z1084⟩,Z1820,Z2374⟩⟩,⟨⟨⟨Z88,(R u49 Z2526 49),Z88,Z88⟩,⟨(R u80 Z608 80),(R u118 Z3195 118),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u89 Z1273 89),Z3794,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1991⟩,⟨⟨(R u1 Z195 1),(R u113 Z2724 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z757 80),Z3333,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1435,Z3910,Z1435,Z1435⟩,(R u41 Z2119 41)⟩,⟨⟨Z302,Z2840,Z302,Z302⟩,⟨(R Z986 u81 81),Z3495,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z2259⟩,⟨⟨Z474,Z3061,Z474,Z474⟩,⟨Z1127,Z3649,Z1127,Z1127⟩,Z1846,Z2391⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2586 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z647,(R Z3235 u64 64),Z647,Z647⟩,⟨(R u89 Z1321 89),Z3842,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z2014⟩,⟨⟨(R u65 Z232 65),(R u118 Z2778 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z821 80),Z3373,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u89 Z1480 89),(R u105 Z2153 105)⟩,⟨⟨Z323,Z2946,Z323,Z323⟩,⟨Z1017,Z3525,Z1017,Z1017⟩,Z1754,(R u41 Z2287 41)⟩,⟨⟨(R Z509 u73 73),Z3097,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1164,Z3680,Z1164,Z1164⟩,Z1875,Z2414⟩⟩,⟨⟨⟨Z155,Z2635,Z155,Z155⟩,⟨(R (R Z693 u16 16) u46 46),Z3261,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u89 Z1368 89),Z3864,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2059⟩,⟨⟨Z261,Z2795,Z261,Z261⟩,⟨(R Z906 u17 17),Z3418,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1549 u96 96),(R u105 Z2199 105)⟩,⟨⟨Z345,Z2987,Z345,Z345⟩,⟨Z1045,Z3560,Z1045,Z1045⟩,(R Z1789 u33 33),(R u105 Z2321 105)⟩,⟨⟨Z544,Z3121,Z544,Z544⟩,⟨Z1183,Z3724,Z1183,Z1183⟩,Z1917,Z2434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z559 u73 73),Z3134,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1192,Z3733,Z1192,Z1192⟩,Z1931⟩,⟨⟨Z160,Z2640,Z160,Z160⟩,⟨(R u80 Z699 80),Z3293,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u89 Z1379 89),Z3869,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2064⟩,⟨⟨Z266,Z2803,Z266,Z266⟩,⟨Z922,Z3427,Z922,Z922⟩,(R u32 Z1556 32),(R u105 Z2210 105)⟩,⟨⟨Z351,Z2999,Z351,Z351⟩,⟨(R Z1065 u17 17),Z3572,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1799,Z2363⟩⟩,⟨⟨⟨Z61,(R u49 Z2490 49),Z61,Z61⟩,⟨(R Z586 u16 16),(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1243,Z3767,Z1243,Z1243⟩,Z1963⟩,⟨⟨Z184,(R u49 Z2698 49),Z184,Z184⟩,⟨Z744,Z3320,Z744,Z744⟩,⟨Z1408,Z3886,Z1408,Z1408⟩,Z2080⟩,⟨⟨Z289,Z2827,Z289,Z289⟩,⟨(R Z958 u17 17),Z3456,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1595,Z2239⟩,⟨⟨(R u80 Z390 80),Z3034,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1095,Z3617,Z1095,Z1095⟩,Z1832,Z2379⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 (R u113 Z2553 113) 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z620,Z3207,Z620,Z620⟩,⟨(R u25 Z1291 25),Z3820,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1997⟩,⟨⟨(R u1 Z206 1),(R u118 Z2764 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z766,Z3341,Z766,Z766⟩,Z1447,(R u41 Z2127 41)⟩,⟨⟨Z307,(R (R (R Z2865 u24 24) u40 40) u64 64),Z307,Z307⟩,⟨Z999,Z3503,Z999,Z999⟩,Z1723,Z2264⟩,⟨⟨(R Z483 u9 9),Z3072,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u118 Z1136 118),Z3660,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1859,Z2399⟩⟩,⟨⟨⟨Z139,(R u49 Z2591 49),Z139,Z139⟩,⟨Z658,Z3246,Z658,Z658⟩,⟨Z1341,Z3852,Z1341,Z1341⟩,Z2020⟩,⟨⟨Z244,(R u118 Z2783 118),Z244,Z244⟩,⟨(R (R u80 Z828 80) u96 96),Z3388,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,(R u89 Z1491 89),(R u41 Z2174 41)⟩,⟨⟨Z331,Z2962,Z331,Z331⟩,⟨Z1026,Z3533,Z1026,Z1026⟩,(R Z1762 u97 97),(R u41 Z2295 41)⟩,⟨⟨Z519,(R Z3103 u116 116),Z519,Z519⟩,⟨(R Z1169 u24 24),Z3697,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1894 u33 33),Z2422⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u80 Z2465 80),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z564 u73 73),Z3141,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1197,Z3753,Z1197,Z1197⟩,(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨⟨Z172,Z2644,Z172,Z172⟩,⟨(R u80 Z713 80),Z3301,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u89 Z1383 89),Z3873,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2068⟩,⟨⟨Z272,Z2807,Z272,Z272⟩,⟨(R Z931 u81 81),Z3436,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u32 Z1560 32),Z2223⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3007,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1071,Z3585,Z1071,Z1071⟩,Z1809,Z2367⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2506 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z591 u16 16),(R u118 Z3186 118),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1251 u96 96),Z3774,(R Z1251 u96 96),(R Z1251 u96 96)⟩,(R u118 Z1967 118)⟩,⟨⟨Z188,(R u118 (R u113 Z2708 113) 118),Z188,Z188⟩,⟨(R Z748 u16 16),Z3324,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u32 Z1413 32),Z3898,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u41 Z2090 41)⟩,⟨⟨Z293,Z2831,Z293,Z293⟩,⟨Z968,Z3463,Z968,Z968⟩,Z1599,Z2243⟩,⟨⟨(R u80 Z396 80),Z3045,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3632,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R Z1839 u40 40),Z2384⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2557 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z633,Z3225,Z633,Z633⟩,⟨(R u25 Z1298 25),Z3826,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u1 Z213 1),(R u118 Z2771 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z807 80),Z3351,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u25 Z1464 25),(R u105 Z2146 105)⟩,⟨⟨Z314,(R u118 Z2870 118),Z314,Z314⟩,⟨Z1009,Z3510,Z1009,Z1009⟩,(R Z1736 u33 33),Z2268⟩,⟨⟨Z498,(R Z3077 u64 64),Z498,Z498⟩,⟨(R u118 Z1140 118),Z3668,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1867 u116 116),Z2403⟩⟩,⟨⟨⟨Z148,(R u113 Z2614 113),Z148,Z148⟩,⟨(R Z666 u73 73),Z3250,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u25 Z1345 25),Z3856,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z2025⟩,⟨⟨Z251,Z2787,Z251,Z251⟩,⟨Z895,Z3395,Z895,Z895⟩,Z1535,(R u41 Z2183 41)⟩,⟨⟨Z335,Z2966,Z335,Z335⟩,⟨(R Z1037 u116 116),Z3540,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1771,(R u105 Z2308 105)⟩,⟨⟨Z529,Z3108,Z529,Z529⟩,⟨(R Z1173 u24 24),Z3704,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1900,Z2426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u80 Z2471 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z569,(R Z3152 u121 121),Z569,Z569⟩,⟨Z1228,Z3758,Z1228,Z1228⟩,Z1954⟩,⟨⟨Z176,Z2648,Z176,Z176⟩,⟨Z736,(R Z3312 u96 96),Z736,Z736⟩,⟨(R u32 Z1400 32),Z3877,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2072⟩,⟨⟨Z281,Z2816,Z281,Z281⟩,⟨Z936,Z3443,Z936,Z936⟩,Z1567,Z2231⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3019,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1078,Z3608,Z1078,Z1078⟩,(R Z1815 u97 97),Z2371⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u80 Z603 80),(R u118 Z3192 118),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u25 Z1261 25),Z3783,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1972⟩,⟨⟨Z192,(R u113 Z2718 113),Z192,Z192⟩,⟨(R u80 Z753 80),Z3328,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1429,Z3907,Z1429,Z1429⟩,(R u105 Z2106 105)⟩,⟨⟨Z298,Z2835,Z298,Z298⟩,⟨Z972,Z3488,Z972,Z972⟩,(R Z1604 u96 96),Z2255⟩,⟨⟨Z470,Z3052,Z470,Z470⟩,⟨Z1123,Z3641,Z1123,Z1123⟩,(R Z1843 u40 40),Z2388⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2577 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z643 u9 9),Z3231,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1317 89),Z3830,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z2009⟩,⟨⟨(R u65 Z226 65),(R u118 Z2775 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z814 80),Z3366,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u89 Z1474 89),(R u105 Z2150 105)⟩,⟨⟨Z318,(R u118 Z2881 118),Z318,Z318⟩,⟨(R Z1014 u24 24),Z3521,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1751,Z2273⟩,⟨⟨Z504,Z3085,Z504,Z504⟩,⟨Z1161,Z3675,Z1161,Z1161⟩,Z1871,Z2411⟩⟩,⟨⟨⟨Z152,(R Z2626 u116 116),Z152,Z152⟩,⟨Z671,Z3258,Z671,Z671⟩,⟨(R u25 Z1356 25),Z3861,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2029⟩,⟨⟨Z258,Z2792,Z258,Z258⟩,⟨Z900,Z3413,Z900,Z900⟩,Z1545,Z2195⟩,⟨⟨Z342,Z2984,Z342,Z342⟩,⟨(R Z1041 u116 116),Z3555,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1782,(R u105 Z2315 105)⟩,⟨⟨(R Z536 u9 9),Z3115,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1179,Z3716,Z1179,Z1179⟩,Z1911,Z2431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u80 Z2477 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z579,Z3158,Z579,Z579⟩,⟨Z1234,Z3762,Z1234,Z1234⟩,(R u118 Z1958 118)⟩,⟨⟨Z180,Z2681,Z180,Z180⟩,⟨Z740,(R Z3316 u96 96),Z740,Z740⟩,⟨Z1404,Z3881,Z1404,Z1404⟩,Z2076⟩,⟨⟨Z285,Z2820,Z285,Z285⟩,⟨Z946,Z3449,Z946,Z946⟩,Z1573,Z2235⟩,⟨⟨Z385,Z3030,Z385,Z385⟩,⟨(R Z1090 u81 81),Z3613,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1821,Z2375⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2530 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u80 Z609 80),Z3197,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u89 Z1277 89),Z3799,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1992⟩,⟨⟨(R u1 Z199 1),(R u113 Z2725 113),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z758 80),Z3335,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1436,Z3911,Z1436,Z1436⟩,(R u41 Z2120 41)⟩,⟨⟨Z303,(R (R (R Z2861 u40 40) u54 54) u64 64),Z303,Z303⟩,⟨(R Z988 u81 81),Z3496,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),Z2260⟩,⟨⟨Z475,Z3062,Z475,Z475⟩,⟨(R u118 Z1128 118),Z3651,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1848,Z2392⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2587 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z648,(R Z3236 u64 64),Z648,Z648⟩,⟨(R u89 Z1322 89),Z3845,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2015⟩,⟨⟨(R u65 Z233 65),(R u118 Z2779 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u80 Z824 80) u96 96),Z3375,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,(R u89 Z1484 89),Z2169⟩,⟨⟨Z326,Z2957,Z326,Z326⟩,⟨Z1018,Z3527,Z1018,Z1018⟩,Z1755,(R u41 Z2288 41)⟩,⟨⟨(R Z510 u73 73),(R Z3099 u116 116),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1165,Z3682,Z1165,Z1165⟩,Z1879,Z2415⟩⟩,⟨⟨⟨Z156,Z2636,Z156,Z156⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3262,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u89 Z1369 89),Z3865,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2060⟩,⟨⟨Z262,Z2796,Z262,Z262⟩,⟨(R Z907 u17 17),Z3420,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1550 u96 96),(R u105 Z2200 105)⟩,⟨⟨Z346,Z2988,Z346,Z346⟩,⟨Z1046,Z3561,Z1046,Z1046⟩,(R Z1791 u33 33),Z2326⟩,⟨⟨Z545,(R Z3127 u57 57),Z545,Z545⟩,⟨Z1185,Z3726,Z1185,Z1185⟩,(R Z1918 u97 97),Z2435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)

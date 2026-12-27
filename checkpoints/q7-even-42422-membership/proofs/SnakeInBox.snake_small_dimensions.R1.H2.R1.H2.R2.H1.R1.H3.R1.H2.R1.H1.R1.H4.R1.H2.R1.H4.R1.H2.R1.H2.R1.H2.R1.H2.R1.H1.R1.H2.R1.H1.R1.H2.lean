import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s700251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815079) (lf 57349) (lf 57349)) (node (lf 101715094446217) (lf 141304359002353) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497320616) (lf 3162491) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1663051)) (node (node (lf 40134926082057) (lf 1135039063198040236) (lf 40134926082057) (lf 40134926082057)) (node (lf 86441664369572614550798350) (lf 3178773) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35737953443865) (lf 6510190665)) (node (node (lf 95117487743115) (lf 139104933028069) (lf 95117487743115) (lf 95117487743115)) (node (lf 56628540203047) (lf 3359023) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 16711753881)) (node (node (lf 97316510998665) (lf 14020102025499227619388) (lf 97316510998665) (lf 97316510998665)) (node (lf 1351104630041640972) (lf 3359063) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 141300197744825) (lf 69825498701915))) (node (node (node (lf 78582687194285503361908741) (lf 62129454243913) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 102815008792731) (lf 141303956250817) (lf 102815008792731) (lf 102815008792731)) (node (lf 7852171285) (lf 3383707) (lf 7852171285) (lf 7852171285)) (lf 1053962173263995018)) (node (node (lf 110511187435657) (lf 61030076637231) (lf 110511187435657) (lf 110511187435657)) (node (lf 18144022470673) (lf 3162395) (lf 18144022470673) (lf 18144022470673)) (lf 106115288604825) (lf 745559)) (node (node (lf 7527046286980775231620) (lf 13798732086115580952630) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727112241189) (lf 3359031) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244511) (lf 16846135515)) (node (node (lf 10182981046451145187332) (lf 2089087) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34637770743823) (lf 3514795) (lf 34637770743823) (lf 34637770743823)) (lf 46734143692805) (lf 105785658223678075989245982))) (node (node (node (lf 1543626759) (lf 1925227) (lf 1543626759) (lf 1543626759)) (node (lf 33537050976269) (lf 3326211) (lf 33537050976269) (lf 33537050976269)) (node (lf 7986421815) (lf 1687630) (lf 7986421815) (lf 7986421815)) (lf 990904631520952460)) (node (node (lf 5033517067) (lf 140203773485263) (lf 5033517067) (lf 5033517067)) (node (lf 53328528744465) (lf 3490079) (lf 53328528744465) (lf 53328528744465)) (lf 94905178124558541550600218) (lf 1745045)) (node (node (lf 43433863667727) (lf 13872528070710259515448) (lf 43433863667727) (lf 43433863667727)) (node (lf 6789194545579406164104) (lf 3522881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 53332555767885)) (node (node (lf 47830433718279) (lf 115457138711701987074490430) (lf 47830433718279) (lf 47830433718279)) (node (lf 131404458746027) (lf 3391851) (lf 131404458746027) (lf 131404458746027)) (lf 1630279) (lf 140202699514015))) (node (node (node (lf 1122313) (lf 16980517099) (lf 1122313) (lf 1122313)) (node (lf 8117414155484147122316) (lf 3326217) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16577388711) (lf 1071978770998051014)) (node (node (lf 42333143932939) (lf 141303419363505) (lf 42333143932939) (lf 42333143932939)) (node (lf 10773348927599370608644) (lf 3375401) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 68723570860077) (lf 16577650839)) (node (node (lf 113810124955783) (lf 69827243630683) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736874783114616842) (lf 3342667) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 9371810785588751548590) (lf 139103053766813)) (node (node (lf 1253401) (lf 70927023808609) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 3277173) (lf 97318524493969) (lf 97318524493969)) (lf 118211393151111) (lf 1925349)))) (node (node (node (node (lf 1106053) (lf 7449927719) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 141304358969569) (lf 1269787) (lf 1269787)) (node (lf 483383) (lf 3244411) (lf 483383) (lf 483383)) (lf 12175328519692063703115)) (node (node (lf 92918464454791) (lf 1135039062795190444) (lf 92918464454791) (lf 92918464454791)) (node (lf 122606218076311) (lf 3293461) (lf 122606218076311) (lf 122606218076311)) (lf 106115288719529) (lf 6510190609)) (node (node (lf 112711552835723) (lf 2023543) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617059377319) (lf 3506479) (lf 100617059377319) (lf 100617059377319)) (lf 106115557073053) (lf 1794139)) (node (node (lf 96766755192968) (lf 139105067245789) (lf 96766755192968) (lf 96766755192968)) (node (lf 11879686315) (lf 3539287) (lf 11879686315) (lf 11879686315)) (lf 141300197728433) (lf 53332690001951))) (node (node (node (lf 13221568645) (lf 57731273269289) (lf 13221568645) (lf 13221568645)) (node (lf 102815008776331) (lf 9482770506747171700928) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622741) (lf 3506559) (lf 12416622741) (lf 12416622741)) (lf 5167996941)) (node (node (lf 7379382255801213173892) (lf 69826438094895) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35736342749209) (lf 3293467) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594008) (lf 1794263)) (node (node (lf 43431850270731) (lf 136905775440055) (lf 43431850270731) (lf 43431850270731)) (node (lf 31338833158153) (lf 3506487) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956087) (lf 14967070875)) (node (node (lf 99516339658901) (lf 69827243728991) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049777679) (lf 3228003) (lf 61026049777679) (lf 61026049777679)) (lf 11953940565910847266820) (lf 123710025162959))) (node (node (node (lf 79187223900077411688054791) (lf 7181262891) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 85837127663781805736280084) (lf 3449251) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3691307031) (lf 2064508) (lf 3691307031) (lf 3691307031)) (lf 7449731087)) (node (node (lf 11476770955) (lf 140203773452463) (lf 11476770955) (lf 11476770955)) (node (lf 1351717) (lf 3178789) (lf 1351717) (lf 1351717)) (lf 16845873339) (lf 1761367)) (node (node (lf 96216999387275) (lf 16712130805) (lf 96216999387275) (lf 96216999387275)) (node (lf 828759099802173576) (lf 3227973) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200686117047) (lf 53332555702301)) (node (node (lf 47832447049751) (lf 9445881521099734106334) (lf 47832447049751) (lf 47832447049751)) (node (lf 131404458745999) (lf 3260783) (lf 131404458745999) (lf 131404458745999)) (lf 56630151012359) (lf 6510338141))) (node (node (node (lf 22541666164743) (lf 16980467885) (lf 22541666164743) (lf 22541666164743)) (node (lf 52229017165851) (lf 3490059) (lf 52229017165851) (lf 52229017165851)) (lf 35737953558569) (lf 1071978770998018190)) (node (node (lf 24740957921293) (lf 68727597867109) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063557) (lf 3506473) (lf 99517145063557) (lf 99517145063557)) (lf 68723839311925) (lf 16711868617)) (node (node (lf 7600770206283894702214) (lf 140204713140459) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218878664843) (lf 3211601) (lf 96218878664843) (lf 96218878664843)) (lf 9371806279240076607646) (lf 139103322218701)) (node (node (lf 31337759285257) (lf 70927023611969) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030849681) (lf 3228023) (lf 132503030849681) (lf 132503030849681)) (lf 1035945575865442438) (lf 7852597349)))) (node (node (node (node (lf 1089541) (lf 16577847527) (lf 1089541) (lf 1089541)) (node (lf 50029725442059) (lf 141304358772929) (lf 50029725442059) (lf 50029725442059)) (node (lf 1532087) (lf 3375485) (lf 1532087) (lf 1532087)) (lf 12175328519692063694858)) (node (node (lf 110512261111943) (lf 62129856929839) (lf 110512261111943) (lf 110512261111943)) (node (lf 122608365592719) (lf 3277079) (lf 122608365592719) (lf 122608365592719)) (lf 136901614297257) (lf 7583899665)) (node (node (lf 95118293082253) (lf 66528440279127) (lf 95118293082253) (lf 95118293082253)) (node (lf 127004935774343) (lf 3227955) (lf 127004935774343) (lf 127004935774343)) (lf 139100905971869) (lf 6241869851)) (node (node (lf 29139004497941) (lf 17249050869) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 3244383) (lf 12685025453) (lf 12685025453)) (lf 1153027620231151800) (lf 69825364451407))) (node (node (node (lf 11074183301) (lf 66527500738633) (lf 11074183301) (lf 11074183301)) (node (lf 981886983818403978) (lf 3195139) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16443220149) (lf 1277980) (lf 16443220149) (lf 16443220149)) (lf 13758980293)) (node (node (lf 7379454317793767399556) (lf 132507192090831) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 53330676293663) (lf 3440925) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 6241820693)) (node (node (lf 25840603766799) (lf 1117028512710705334) (lf 25840603766799) (lf 25840603766799)) (node (lf 10920940896786378440740) (lf 3440955) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 34638576082975) (lf 9224371956933029609626)) (node (node (lf 954862087519273109) (lf 69826975227999) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11142328842320922066958) (lf 3391845) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 112713432342661) (lf 123710025097375))) (node (node (node (lf 13355786375) (lf 1925323) (lf 13355786375) (lf 13355786375)) (node (lf 103914386186381) (lf 3358983) (lf 103914386186381) (lf 103914386186381)) (lf 12819308727) (lf 113813078204559)) (node (node (lf 13624270987) (lf 9372026984762365821102) (lf 13624270987) (lf 13624270987)) (node (lf 55528894308389) (lf 3309861) (lf 55528894308389) (lf 55528894308389)) (lf 12550758555) (lf 7986667543)) (node (node (lf 113809185431687) (lf 1153058410315284664) (lf 113809185431687) (lf 113809185431687)) (node (lf 25841543503883) (lf 3227975) (lf 25841543503883) (lf 25841543503883)) (lf 105015911243935) (lf 68725718556701)) (node (node (lf 100615985504407) (lf 9445881518900173848766) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651726) (lf 3408241) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12027736550504451858438) (lf 17248821471))) (node (node (node (lf 22541129293829) (lf 16175112365) (lf 22541129293829) (lf 22541129293829)) (node (lf 34636696870927) (lf 3244303) (lf 34636696870927) (lf 34636696870927)) (lf 66524279136297) (lf 7583948877)) (node (node (lf 42333143932933) (lf 66528306044981) (lf 42333143932933) (lf 42333143932933)) (node (lf 1026919682362613892) (lf 3309867) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 33538661785629) (lf 16711950549)) (node (node (lf 1187857) (lf 140204578660539) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204810) (lf 3162451) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 96718788228421268288241696) (lf 121510330736797)) (node (node (lf 10330428896601853558792) (lf 70926889525345) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766673) (lf 3342711) (lf 106114751766673) (lf 106114751766673)) (lf 4899512329) (lf 7852564517)))) (node (node (node (node (lf 1409392645) (lf 16577781927) (lf 1409392645) (lf 1409392645)) (node (lf 10404368998033204142090) (lf 141304224686305) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 3825639461) (lf 3473789) (lf 3825639461) (lf 3825639461)) (lf 120410282221707)) (node (node (lf 92919001325701) (lf 69826572574799) (lf 92919001325701) (lf 92919001325701)) (node (lf 999903581552459918) (lf 3424537) (lf 999903581552459918) (lf 999903581552459918)) (lf 136902151184565) (lf 12396716473472877395984)) (node (node (lf 112711552835717) (lf 69826975162423) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981128999046) (lf 3375413) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9298010295745849426076) (lf 8255135771)) (node (node (lf 46732801155093) (lf 16980549821) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936768500368374268044) (lf 3408225) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1613893) (lf 52232641437727))) (node (node (node (lf 1105927) (lf 66528037642281) (lf 1105927) (lf 1105927)) (node (lf 33537051025429) (lf 3260675) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002857885867424645268) (lf 1425454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 13758980237)) (node (node (lf 2885787659) (lf 132507192058031) (lf 2885787659) (lf 2885787659)) (node (lf 35736342732817) (lf 3359007) (lf 35736342732817) (lf 35736342732817)) (lf 8254906427) (lf 12544308438262509764628)) (node (node (lf 43432789794827) (lf 66528440393785) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318121824421) (lf 3408193) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 17044108140551) (lf 115457138711704186634747998) (lf 17044108140551) (lf 17044108140551)) (node (lf 131404458762415) (lf 3359079) (lf 131404458762415) (lf 131404458762415)) (lf 117111747289221) (lf 140202699612319))) (node (node (node (lf 11208417415) (lf 16040943787) (lf 11208417415) (lf 11208417415)) (node (lf 846763051944411276) (lf 3490055) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819292327) (lf 131406606491847)) (node (node (lf 1155085) (lf 7584211049) (lf 1155085) (lf 1155085)) (node (lf 55528357404677) (lf 3227943) (lf 55528357404677) (lf 55528357404677)) (lf 35738222026797) (lf 2023639)) (node (node (lf 96217938911371) (lf 69827377979451) (lf 96217938911371) (lf 96217938911371)) (node (lf 58826892337163) (lf 3162443) (lf 58826892337163) (lf 58826892337163)) (lf 140200551833775) (lf 139103322218715)) (node (node (lf 118209782210711) (lf 70927023841393) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 3506545) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986823) (lf 876645))) (node (node (node (lf 40134925950981) (lf 16980418765) (lf 40134925950981) (lf 40134925950981)) (node (lf 52228882882575) (lf 3440913) (lf 52228882882575) (lf 52228882882575)) (lf 66524816023605) (lf 5302198289)) (node (node (lf 81000833945388945089052676) (lf 68727329169461) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841275035655) (lf 3440941) (lf 25841275035655) (lf 25841275035655)) (lf 106115557187757) (lf 16711852185)) (node (node (lf 10035172900632860393480) (lf 68727732084829) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538124898317) (lf 3293523) (lf 33538124898317) (lf 33538124898317)) (lf 106115691421881) (lf 9298167940976811344028)) (node (node (lf 10268893333) (lf 70926621089857) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607913) (lf 3449251) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 1876165))))) (node (node (node (node (node (lf 90117) (lf 7047274567) (lf 90117) (lf 90117)) (node (lf 12416393365) (lf 141304359002337) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320592) (lf 3187075) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829174317131)) (node (node (lf 79791760605864921497911300) (lf 1080992568731861164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 86441664369572614550765582) (lf 3195157) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 66524816023593) (lf 7583932489)) (node (node (lf 112709673787531) (lf 139104664461493) (lf 112709673787531) (lf 112709673787531)) (node (lf 56628540137479) (lf 3408175) (lf 56628540137479) (lf 56628540137479)) (lf 106115557138605) (lf 1008923978503880856)) (node (node (lf 79724123619464) (lf 114852675792889672658288700) (lf 79724123619464) (lf 79724123619464)) (node (lf 1351112876580225036) (lf 3424599) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 141300197744817) (lf 53332690034719))) (node (node (node (lf 9463472261) (lf 62129454243881) (lf 9463472261) (lf 9463472261)) (node (lf 120407194837147) (lf 141303956119745) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568025198314593222676) (lf 3408255) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1053962173398212746)) (node (node (lf 110512261177481) (lf 69826438291535) (lf 110512261177481) (lf 110512261177481)) (node (lf 35736342749213) (lf 3195163) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184553) (lf 185823505596500)) (node (node (lf 1171471) (lf 140204444672231) (lf 1171471) (lf 1171471)) (node (lf 31338833174537) (lf 3408183) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956091) (lf 14832853147)) (node (node (lf 10182981059645284720644) (lf 70927023726687) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 61026049810447) (lf 3539297) (lf 61026049810447) (lf 61026049810447)) (lf 55530505150469) (lf 123710025195727))) (node (node (node (lf 2617368583) (lf 8255299691) (lf 2617368583) (lf 2617368583)) (node (lf 51129237020685) (lf 3350935) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309031) (lf 1835104) (lf 4228309031) (lf 4228309031)) (lf 1695823)) (node (node (lf 80396297311661228071944203) (lf 140203773485231) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53330676293657) (lf 3522847) (lf 53330676293657) (lf 53330676293657)) (lf 12819341499) (lf 14832803989)) (node (node (lf 81605370651179753903570950) (lf 13872496543863466164280) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 828759099802173604) (lf 3547567) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117051) (lf 68725987057749)) (node (node (lf 47832447000599) (lf 141304358953183) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015105872015) (lf 3457387) (lf 105015105872015) (lf 105015105872015)) (lf 47834058006599) (lf 9371954918371161194654))) (node (node (node (lf 13745036271623) (lf 16175161549) (lf 13745036271623) (lf 13745036271623)) (node (lf 990895282651824268) (lf 3358987) (lf 990895282651824268) (lf 990895282651824268)) (lf 16577388695) (lf 999912930287337614)) (node (node (lf 42334217674763) (lf 17248952497) (lf 42334217674763) (lf 42334217674763)) (node (lf 99517413531813) (lf 3408169) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 15101255881)) (node (node (lf 113811198697607) (lf 69827243499579) (lf 113811198697607) (lf 113811198697607)) (node (lf 10994736881380184383498) (lf 3391821) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 9371810785588751548574) (lf 123709890928845)) (node (node (lf 13745439023113) (lf 70927023808577) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 3309941) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173319) (lf 1925351)))) (node (node (node (node (lf 1138821) (lf 7986798631) (lf 1138821) (lf 1138821)) (node (lf 17044376608779) (lf 141304358969537) (lf 17044376608779) (lf 17044376608779)) (node (lf 168229171806260) (lf 3277179) (lf 168229171806260) (lf 168229171806260)) (lf 12175256455500821782538)) (node (node (lf 110510650499207) (lf 1957999) (lf 110510650499207) (lf 110510650499207)) (node (lf 105014032031887) (lf 3326229) (lf 105014032031887) (lf 105014032031887)) (lf 106115288719513) (lf 7583932433)) (node (node (lf 86321394720901) (lf 69827109511271) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218610196615) (lf 3522863) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472877) (lf 6376104027)) (node (node (lf 96766755176584) (lf 16980599005) (lf 96766755176584) (lf 96766755176584)) (node (lf 95119232770189) (lf 3359067) (lf 95119232770189) (lf 95119232770189)) (lf 141300197695665) (lf 69825498701903))) (node (node (node (lf 10000375941) (lf 66528037642341) (lf 10000375941) (lf 10000375941)) (node (lf 120409073901723) (lf 9482770506747171569856) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443187381) (lf 3539327) (lf 16443187381) (lf 16443187381)) (lf 6241755205)) (node (node (lf 7379454313395251101828) (lf 110621361578709332567834702) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 53328528793625) (lf 3326235) (lf 53328528793625) (lf 53328528793625)) (lf 9150418326558640242840) (lf 14631485652)) (node (node (lf 17043571204103) (lf 136905775308983) (lf 17043571204103) (lf 17043571204103)) (node (lf 57728185999397) (lf 3522871) (lf 57728185999397) (lf 57728185999397)) (lf 35738356146207) (lf 16846119115)) (node (node (lf 117108525703317) (lf 69827243663455) (lf 117108525703317) (lf 117108525703317)) (node (lf 61027123585039) (lf 3260771) (lf 61027123585039) (lf 61027123585039)) (lf 11953940565911115702276) (lf 140202833862871))) (node (node (node (lf 9597689991) (lf 13355992209000575352874) (lf 9597689991) (lf 9597689991)) (node (lf 85837127663781805736280076) (lf 3482023) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7986405415) (lf 2080894) (lf 7986405415) (lf 7986405415)) (lf 100949364644899552838074382)) (node (node (lf 13624254603) (lf 131407143362735) (lf 13624254603) (lf 13624254603)) (node (lf 29140078370853) (lf 3195173) (lf 29140078370853) (lf 29140078370853)) (lf 12819325099) (lf 6376054855)) (node (node (lf 113809185431691) (lf 16712130745) (lf 113809185431691) (lf 113809185431691)) (node (lf 828759099802157192) (lf 3260741) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691307167) (lf 68725987057693)) (node (node (lf 10256777044238889312262) (lf 9445881521099734106302) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010555477762724118670) (lf 3285391) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 56630687883271) (lf 12987084341976450695200))) (node (node (node (lf 40133852209159) (lf 15772262573) (lf 40133852209159) (lf 40133852209159)) (node (lf 17044242358287) (lf 3178765) (lf 17044242358287) (lf 17044242358287)) (lf 35737953558553) (lf 8781650092016033906830)) (node (node (lf 42333143965709) (lf 68727597867093) (lf 42333143965709) (lf 42333143965709)) (node (lf 125905424130181) (lf 3522857) (lf 125905424130181) (lf 125905424130181)) (lf 35738221912093) (lf 14430052505)) (node (node (lf 7600842263877932630150) (lf 140204713140443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129204361732267) (lf 3244369) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 123709890863261)) (node (node (lf 84626873552489231146975240) (lf 70926889590897) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 3252619) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 7047258181)))) (node (node (node (node (lf 872488965) (lf 16040911047) (lf 872488965) (lf 872488965)) (node (lf 50031738724379) (lf 141304224751857) (lf 50031738724379) (lf 50031738724379)) (node (lf 12483739828) (lf 3391869) (lf 12483739828) (lf 12483739828)) (lf 120410416455883)) (node (node (lf 84122371432581) (lf 69826572574823) (lf 84122371432581) (lf 84122371432581)) (node (lf 855771350710796430) (lf 3293463) (lf 855771350710796430) (lf 855771350710796430)) (lf 136901614297241) (lf 7584096273)) (node (node (lf 112710479126669) (lf 66528440279095) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 3277107) (lf 127005875364007) (lf 127005875364007)) (lf 139100905906333) (lf 8255168603)) (node (node (lf 46731190542357) (lf 17249050845) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 3293535) (lf 12684992677) (lf 12684992677)) (lf 1153027620231151792) (lf 52232909873183))) (node (node (node (lf 13221666949) (lf 66527500738601) (lf 13221666949) (lf 13221666949)) (node (lf 981886983952621706) (lf 3219847) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12148056213) (lf 1294366) (lf 12148056213) (lf 12148056213)) (lf 112713566560397)) (node (node (lf 1138699) (lf 132507192090799) (lf 1138699) (lf 1138699)) (node (lf 18143888220177) (lf 3473693) (lf 18143888220177) (lf 18143888220177)) (lf 4094124075) (lf 7852433477)) (node (node (lf 43432789811215) (lf 1144050110474928310) (lf 43432789811215) (lf 43432789811215)) (node (lf 10920940888539839889416) (lf 3506491) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823216705583) (lf 1810525)) (node (node (lf 954862087250813060) (lf 69826975227967) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11142328850567594852366) (lf 3424613) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 117111478853765) (lf 140202833862815))) (node (node (node (lf 10134610055) (lf 1925291) (lf 10134610055) (lf 10134610055)) (node (lf 121506572230797) (lf 3383707) (lf 121506572230797) (lf 121506572230797)) (lf 12416639143) (lf 131406606491851)) (node (node (lf 11476885643) (lf 9372026984762097385646) (lf 11476885643) (lf 11476885643)) (node (lf 55528088969221) (lf 3326245) (lf 55528088969221) (lf 55528088969221)) (lf 16845856923) (lf 12618104422856248573974)) (node (node (lf 96217938927759) (lf 2056315) (lf 96217938927759) (lf 96217938927759)) (node (lf 58827026571307) (lf 3260743) (lf 58827026571307) (lf 58827026571307)) (lf 140200551866543) (lf 68725718491165)) (node (node (lf 118208171548823) (lf 9408965512754617893054) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715618958) (lf 3441009) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12027736550504854511622) (lf 17248821469))) (node (node (node (lf 40133315338245) (lf 16980517069) (lf 40133315338245) (lf 40133315338245)) (node (lf 52228882915343) (lf 3293455) (lf 52228882915343) (lf 52228882915343)) (lf 66524279136281) (lf 5302231057)) (node (node (lf 42334217674757) (lf 66528305913909) (lf 42334217674757) (lf 42334217674757)) (node (lf 1026919682631049348) (lf 3326251) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 68723570810925) (lf 15101239449)) (node (node (lf 9346855575561) (lf 1135045110511911098) (lf 9346855575561) (lf 9346855575561)) (node (lf 1053944579064422538) (lf 3195219) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 11806492703664705601568) (lf 139103053717661)) (node (node (lf 10330428900450345598984) (lf 70926889525313) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 3375481) (lf 132504104607917) (lf 132504104607917)) (lf 7047028745) (lf 6778560549)))) (node (node (node (node (lf 2483134469) (lf 15503777959) (lf 2483134469) (lf 2483134469)) (node (lf 10404369013426366930954) (lf 141304224686273) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 3825639445) (lf 3506557) (lf 3825639445) (lf 3825639445)) (lf 129207314800843)) (node (node (lf 110511187370117) (lf 69826572574767) (lf 110511187370117) (lf 110511187370117)) (node (lf 999903581552427150) (lf 3473689) (lf 999903581552427150) (lf 999903581552427150)) (lf 101716973658265) (lf 12396716473472743178256)) (node (node (lf 112711552966797) (lf 69826975031351) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035927981531652230) (lf 3391797) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9298023808193998979228) (lf 104576584825608357357895706)) (node (node (lf 46732801187861) (lf 139104664395965) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 3440993) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 69825364418591))) (node (node (node (lf 1543577607) (lf 62129453998121) (lf 1543577607) (lf 1543577607)) (node (lf 51129237069845) (lf 3285391) (lf 51129237069845) (lf 51129237069845)) (node (lf 1499191) (lf 1572928) (lf 1499191) (lf 1499191)) (lf 14832738501)) (node (node (lf 5033271307) (lf 140203907735759) (lf 5033271307) (lf 5033271307)) (node (lf 53328528777233) (lf 3408159) (lf 53328528777233) (lf 53328528777233)) (lf 3959775259) (lf 1810645)) (node (node (lf 25840603750407) (lf 66528440295481) (lf 25840603750407) (lf 25840603750407)) (node (lf 92919941079177) (lf 3440961) (lf 92919941079177) (lf 92919941079177)) (lf 69823216672799) (lf 68725718605901)) (node (node (lf 30238650343447) (lf 115457138711704186634747966) (lf 30238650343447) (lf 30238650343447)) (node (lf 96218744414351) (lf 3178857) (lf 96218744414351) (lf 96218744414351)) (lf 125907840311429) (lf 140202699579599))) (node (node (node (lf 13355901063) (lf 16846250187) (lf 13355901063) (lf 13355901063)) (node (lf 990878240020267148) (lf 3178761) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292311) (lf 122609439662223)) (node (node (lf 15944059559947) (lf 1657395039200723048) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528894275589) (lf 3260711) (lf 55528894275589) (lf 55528894275589)) (lf 35738222026781) (lf 1761431)) (node (node (lf 113810124955787) (lf 68727732002907) (lf 113810124955787) (lf 113810124955787)) (node (lf 32438747488267) (lf 3244363) (lf 32438747488267) (lf 32438747488267)) (lf 140200551833759) (lf 123709890977949)) (node (node (lf 963870386419859607) (lf 70927023841377) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524526737) (lf 3539313) (lf 97318524526737) (lf 97318524526737)) (lf 127008023060679) (lf 876647))) (node (node (node (lf 22541666230281) (lf 16980418733) (lf 22541666230281) (lf 22541666230281)) (node (lf 86440483642843358226989070) (lf 3457297) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 31339638497305) (lf 7584096335)) (node (node (lf 81000834017446539126980612) (lf 64328208916533) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628003282983) (lf 3457325) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 16711950537)) (node (node (lf 79724190736521) (lf 68727732084797) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538124849165) (lf 3342675) (lf 33538124849165) (lf 33538124849165)) (lf 106115691421873) (lf 9298154428528259072156)) (node (node (lf 101715094462601) (lf 70926620958785) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030800529) (lf 3473785) (lf 132503030800529) (lf 132503030800529)) (lf 13490512009) (lf 1876133))))) (node (node (node (node (node (lf 90119) (lf 7047274535) (lf 90119) (lf 90119)) (node (lf 12416393353) (lf 141304359002305) (lf 12416393353) (lf 12416393353)) (node (lf 450613) (lf 3195259) (lf 450613) (lf 450613)) (lf 58829979623499)) (node (node (lf 79791760605869319544422404) (lf 1135039063197843628) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 87421577519247) (lf 3227925) (lf 87421577519247) (lf 87421577519247)) (lf 66524816023577) (lf 5167980561)) (node (node (lf 95118293049483) (lf 1117027413064843444) (lf 95118293049483) (lf 95118293049483)) (node (lf 10847144912192706764806) (lf 3440943) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115557138589) (lf 1117015867253227672)) (node (node (lf 792713258540826760) (lf 14020102025499227422780) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11068316684945203691532) (lf 3473751) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106115557171377) (lf 53332690001999))) (node (node (node (lf 10000343173) (lf 66527500755017) (lf 10000343173) (lf 10000343173)) (node (lf 120407060603019) (lf 141303419248833) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685090997) (lf 3441023) (lf 12685090997) (lf 12685090997)) (lf 1679437)) (node (node (lf 110512261243017) (lf 69826438291503) (lf 110512261243017) (lf 110512261243017)) (node (lf 53328528793629) (lf 3244315) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184537) (lf 1761493)) (node (node (lf 17043571204107) (lf 140204444672215) (lf 17043571204107) (lf 17043571204107)) (node (lf 57728185999399) (lf 3424567) (lf 57728185999399) (lf 57728185999399)) (lf 35738356211759) (lf 14967070923)) (node (node (lf 10182981059645553156100) (lf 70927023595583) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34637770711055) (lf 3162467) (lf 34637770711055) (lf 34637770711055)) (lf 55531042021381) (lf 140202833862875))) (node (node (node (lf 2617434119) (lf 7449960491) (lf 2617434119) (lf 2617434119)) (node (lf 85835946946058649289785356) (lf 3416479) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309015) (lf 1966192) (lf 4228309015) (lf 4228309015)) (lf 7449862223)) (node (node (lf 9597722763) (lf 131407411798191) (lf 9597722763) (lf 9597722763)) (node (lf 53330676293649) (lf 3178785) (lf 53330676293649) (lf 53330676293649)) (lf 12685107371) (lf 14295802005)) (node (node (lf 81605370723237347941498886) (lf 13872528070710259417144) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 792726454291169416) (lf 3178821) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691372719) (lf 53332555767837)) (node (node (lf 30238650327047) (lf 141304358887615) (lf 30238650327047) (lf 30238650327047)) (node (lf 131404458746023) (lf 3539307) (lf 131404458746023) (lf 131404458746023)) (lf 47833655336967) (lf 9371950412022486253726))) (node (node (node (lf 22541129293831) (lf 16175161517) (lf 22541129293831) (lf 22541129293831)) (node (lf 1302559) (lf 3391755) (lf 1302559) (lf 1302559)) (lf 9076653869361651826838) (lf 1071970524325265550)) (node (node (lf 15944059559941) (lf 140753663541424) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119098552453) (lf 3424553) (lf 95119098552453) (lf 95119098552453)) (lf 35738221977645) (lf 16711950551)) (node (node (lf 113811198828687) (lf 13946297033705294348346) (lf 113811198828687) (lf 113811198828687)) (node (lf 10994736881380318601226) (lf 3359055) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 9371810785588751483038) (lf 139103322218709)) (node (node (lf 31337759301653) (lf 70927023743073) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783057) (lf 3342709) (lf 106114751783057) (lf 106114751783057)) (lf 963883583378350214) (lf 15705358564)))) (node (node (node (node (lf 1138823) (lf 6912794663) (lf 1138823) (lf 1138823)) (node (lf 32437673631771) (lf 141304358904033) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499317) (lf 3309947) (lf 1499317) (lf 1499317)) (lf 12175328513094859710474)) (node (node (lf 92919001325703) (lf 69826572574827) (lf 92919001325703) (lf 92919001325703)) (node (lf 122606218076303) (lf 3162391) (lf 122606218076303) (lf 122606218076303)) (lf 136902151184567) (lf 7584096329)) (node (node (lf 95117487743109) (lf 69827109511255) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005338443943) (lf 3162419) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472861) (lf 6241869899)) (node (node (lf 1220629) (lf 16980598973) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 3391835) (lf 11611234469) (lf 11611234469)) (lf 869299194305118384) (lf 53332689936415))) (node (node (node (lf 11074117765) (lf 62129454227529) (lf 11074117765) (lf 11074117765)) (node (lf 837756402579759242) (lf 3162371) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058213) (lf 1179664) (lf 12685058213) (lf 12685058213)) (lf 6241755149)) (node (node (lf 7379454317793297612932) (lf 110621361574202983892762670) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35736342749201) (lf 3375389) (lf 35736342749201) (lf 35736342749201)) (lf 9150449853405433495704) (lf 1744981)) (node (node (lf 25839664226311) (lf 140204310323415) (lf 25839664226311) (lf 25839664226311)) (node (lf 57727112224777) (lf 3359035) (lf 57727112224777) (lf 57727112224777)) (lf 69823350956079) (lf 14698504347)) (node (node (lf 99516071190661) (lf 69827243663423) (lf 99516071190661) (lf 99516071190661)) (node (lf 11142112669538808283150) (lf 3309923) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 117111747322053) (lf 123710025162911))) (node (node (node (lf 10134560903) (lf 1958123) (lf 10134560903) (lf 10134560903)) (node (lf 85837127663781805736230924) (lf 3514795) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7986405399) (lf 122609439695047)) (node (node (lf 10403045515) (lf 140203773255855) (lf 10403045515) (lf 10403045515)) (node (lf 24741763391493) (lf 3227941) (lf 24741763391493) (lf 24741763391493)) (lf 12819325083) (lf 7986733143)) (node (node (lf 87420906365063) (lf 16712114361) (lf 87420906365063) (lf 87420906365063)) (node (lf 1400875) (lf 3293509) (lf 1400875) (lf 1400875)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 10256777044239291965446) (lf 9445881521099733975230) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8781505959783715651750) (lf 3309935) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027736550504854519879) (lf 15101321437))) (node (node (node (lf 40134925950983) (lf 16980517093) (lf 40134925950983) (lf 40134925950983)) (node (lf 34636696870935) (lf 3244301) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023607) (lf 5302231113)) (node (node (lf 42334217707533) (lf 68727597867061) (lf 42334217707533) (lf 42334217707533)) (node (lf 125906229436549) (lf 3244331) (lf 125906229436549) (lf 125906229436549)) (lf 68723839311917) (lf 16711868569)) (node (node (lf 7600842271574581174410) (lf 140204713140411) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102816082649227) (lf 3260753) (lf 102816082649227) (lf 102816082649227)) (lf 11806208975238779568160) (lf 139103322218653)) (node (node (lf 10330320810210796666888) (lf 70926889590881) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97318390276241) (lf 3277175) (lf 97318390276241) (lf 97318390276241)) (lf 7047028807) (lf 7047258149)))) (node (node (node (node (lf 1409359877) (lf 16040911015) (lf 1409359877) (lf 1409359877)) (node (lf 50031738740763) (lf 141304224751841) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 3416479) (lf 1482805) (lf 1482805)) (lf 129206509478091)) (node (node (lf 92918464454789) (lf 62129856897103) (lf 92918464454789) (lf 92918464454789)) (node (lf 999886538786652302) (lf 3375385) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288703145) (lf 12396716463577138528272)) (node (node (lf 112711552868493) (lf 66528440148023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531660455) (lf 3309875) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808194401697964) (lf 6376087579)) (node (node (lf 29138736029701) (lf 17249050813) (lf 29138736029701) (lf 29138736029701)) (node (lf 11611185293) (lf 3318163) (lf 11611185293) (lf 11611185293)) (lf 1153027620231119024) (lf 69825364451359))) (node (node (node (lf 13221798021) (lf 57731139051561) (lf 13221798021) (lf 13221798021)) (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (node (lf 16443154597) (lf 1376296) (lf 16443154597) (lf 16443154597)) (lf 14832738507)) (node (node (lf 1006739467) (lf 140203907735783) (lf 1006739467) (lf 1006739467)) (node (lf 35736342732825) (lf 3490077) (lf 35736342732825) (lf 35736342732825)) (lf 4094124059) (lf 5704818709)) (node (node (lf 43433863553039) (lf 2039929) (lf 43433863553039) (lf 43433863553039)) (node (lf 10920940896786378440712) (lf 3350935) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69823216705567) (lf 53332555817037)) (node (node (lf 954862087519248516) (lf 69826975096895) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11142328850567594819598) (lf 3457381) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 125907571875973) (lf 140202699612367))) (node (node (node (lf 11208351879) (lf 16846282987) (lf 11208351879) (lf 11208351879)) (node (lf 103914386137229) (lf 3424519) (lf 103914386137229) (lf 103914386137229)) (lf 12416639127) (lf 122609439694991)) (node (node (lf 13624369291) (lf 9372022478413690945710) (lf 13624369291) (lf 13624369291)) (node (lf 29140078338053) (lf 3162407) (lf 29140078338053) (lf 29140078338053)) (lf 9224227824150619963546) (lf 1827031)) (node (node (lf 113810124972175) (lf 69827377979499) (lf 113810124972175) (lf 113810124972175)) (node (lf 32438613270539) (lf 3293511) (lf 32438613270539) (lf 32438613270539)) (lf 140200551866527) (lf 105180088500219139439820828)) (node (node (lf 100615582834823) (lf 2105473) (lf 100615582834823) (lf 100615582834823)) (node (lf 8781505959233624260750) (lf 3457393) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 118211393167559) (lf 140752589668572))) (node (node (node (lf 22541666164741) (lf 16980517037) (lf 22541666164741) (lf 22541666164741)) (node (lf 52231030431771) (lf 3375377) (lf 52231030431771) (lf 52231030431771)) (lf 35737953542185) (lf 6510207049)) (node (node (lf 42334217805837) (lf 68727329300565) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 3375405) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 16711852233)) (node (node (lf 1140973581) (lf 1144052309766652090) (lf 1140973581) (lf 1140973581)) (node (lf 1417261) (lf 3227987) (lf 1417261) (lf 1417261)) (lf 11806492703664705568800) (lf 139103053652125)) (node (node (lf 10330428900450345582600) (lf 70926889394241) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833297) (lf 3408249) (lf 132503030833297) (lf 132503030833297)) (lf 12101532526851584983048) (lf 13134604255219358924836)))) (node (node (node (node (lf 2483200005) (lf 1108016365720617126) (lf 2483200005) (lf 2483200005)) (node (lf 10404369013426501148682) (lf 141304224555201) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 3557072917) (lf 3539325) (lf 3557072917) (lf 3557072917)) (lf 120410416439435)) (node (node (lf 110512261111941) (lf 62129856700463) (lf 110512261111941) (lf 110512261111941)) (node (lf 8191210140077751713934) (lf 3490073) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614280873) (lf 712789)) (node (node (lf 6346382602072256233604) (lf 65427854778423) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1384489) (lf 3424565) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 14967087323)) (node (node (lf 46732801122309) (lf 16980353213) (lf 46732801122309) (lf 46732801122309)) (node (lf 25841409253391) (lf 3473761) (lf 25841409253391) (lf 25841409253391)) (lf 42336097181701) (lf 69825364353055))) (node (node (node (lf 2617319431) (lf 66527500509225) (lf 2617319431) (lf 2617319431)) (node (lf 33537051025421) (lf 3293443) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228325431) (lf 1638472) (lf 4228325431) (lf 4228325431)) (lf 13758931085)) (node (node (lf 2885804043) (lf 140203907735727) (lf 2885804043) (lf 2885804043)) (node (lf 53330676293661) (lf 3440927) (lf 53330676293661) (lf 53330676293661)) (lf 8254873643) (lf 1745093)) (node (node (lf 43432789794823) (lf 13872528070710259515496) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716168335497) (lf 3473729) (lf 101716168335497) (lf 101716168335497)) (lf 69823216607263) (lf 51133398229021)) (node (node (lf 47830836387863) (lf 115457138711704186634616894) (lf 47830836387863) (lf 47830836387863)) (node (lf 131403384971431) (lf 3211625) (lf 131403384971431) (lf 131403384971431)) (lf 1026937276696404100) (lf 122609976598687))) (node (node (node (lf 13356032135) (lf 16846250155) (lf 13356032135) (lf 13356032135)) (node (lf 990895282651873428) (lf 3211529) (lf 990895282651873428) (lf 990895282651873428)) (lf 16577454263) (lf 131405532684431)) (node (node (lf 24740152582155) (lf 17248952559) (lf 24740152582155) (lf 24740152582155)) (node (lf 10773348923201055662084) (lf 3309863) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723839311931) (lf 14967038103)) (node (node (lf 113811198697611) (lf 68727732002875) (lf 113811198697611) (lf 113811198697611)) (node (lf 58827831894059) (lf 3260747) (lf 58827831894059) (lf 58827831894059)) (lf 140200551768223) (lf 139103053766861)) (node (node (lf 963870386017198214) (lf 70927023841345) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 132503030849709) (lf 3178869) (lf 132503030849709) (lf 132503030849709)) (lf 127007083520135) (lf 194620672491620))) (node (node (node (lf 40133852274697) (lf 15369609389) (lf 40133852274697) (lf 40133852274697)) (node (lf 86441664234464075638292494) (lf 3490065) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524279119913) (lf 6510206993)) (node (node (lf 81000834017453136196747268) (lf 13724918087123332661300) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 30239321546759) (lf 3506477) (lf 30239321546759) (lf 30239321546759)) (lf 139101174472891) (lf 15101141145)) (node (node (lf 97316511015053) (lf 68727731888189) (lf 97316511015053) (lf 97316511015053)) (node (lf 11068316684945203691532) (lf 3391829) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 141300197744829) (lf 1826911)) (node (node (lf 10268893321) (lf 70926084087873) (lf 10268893321) (lf 10268893321)) (node (lf 132504104607889) (lf 3506553) (lf 132504104607889) (lf 132504104607889)) (lf 13490495625) (lf 15369543845))))) (node (node (node (node (node (lf 141837671120900) (lf 7986864231) (lf 141837671120900) (lf 141837671120900)) (node (lf 828746454143238280) (lf 141304358969585) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483381) (lf 3219847) (lf 483381) (lf 483381)) (lf 50032947060747)) (node (node (lf 84122371432583) (lf 1135035764260307116) (lf 84122371432583) (lf 84122371432583)) (node (lf 105014032031895) (lf 3277077) (lf 105014032031895) (lf 105014032031895)) (lf 66524279021593) (lf 7584096333)) (node (node (lf 112710479093899) (lf 1135041811574325428) (lf 112710479093899) (lf 112710479093899)) (node (lf 10847144912193109417990) (lf 3457327) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 139101174472885) (lf 1117010369560772760)) (node (node (lf 96766755192972) (lf 14020102025498824769596) (lf 96766755192972) (lf 96766755192972)) (node (lf 1351112876580175884) (lf 3490135) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 141300197728441) (lf 69825498701911))) (node (node (node (lf 11074084997) (lf 66527500754985) (lf 11074084997) (lf 11074084997)) (node (lf 120409073885339) (lf 9482770506747171700960) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622757) (lf 3473791) (lf 12416622757) (lf 12416622757)) (lf 6241755211)) (node (node (lf 6198790635083801870468) (lf 61029808201775) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 18144022437905) (lf 3277083) (lf 18144022437905) (lf 18144022437905)) (lf 136901614182553) (lf 1794261)) (node (node (lf 25839664226315) (lf 140204444672183) (lf 25839664226315) (lf 25839664226315)) (node (lf 57727112241161) (lf 3473719) (lf 57727112241161) (lf 57727112241161)) (lf 35738356211743) (lf 16846151899)) (node (node (lf 86321931657349) (lf 69827243729007) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123585063) (lf 3195235) (lf 61027123585063) (lf 61027123585063)) (lf 11953940561512800755716) (lf 123710025195679))) (node (node (node (lf 4765048839) (lf 8255266859) (lf 4765048839) (lf 4765048839)) (node (lf 85837127537679366701088780) (lf 3424517) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7986470967) (lf 2031736) (lf 7986470967) (lf 7986470967)) (lf 6375989263)) (node (node (lf 10403029131) (lf 140203773452495) (lf 10403029131) (lf 10403029131)) (node (lf 87046200935750735069642768) (lf 3211553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685107355) (lf 16443416725)) (node (node (lf 87420906365067) (lf 13872528070710125199416) (lf 87420906365067) (lf 87420906365067)) (node (lf 828755251310133384) (lf 3195205) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 47830836371463) (lf 141304358756543) (lf 47830836371463) (lf 47830836371463)) (node (lf 131403384938639) (lf 3244399) (lf 131403384938639) (lf 131403384938639)) (lf 47834057990151) (lf 1843297))) (node (node (node (lf 40133315338247) (lf 16980467917) (lf 40133315338247) (lf 40133315338247)) (node (lf 34636831121435) (lf 3457291) (lf 34636831121435) (lf 34636831121435)) (lf 1515577) (lf 1071978770998050958)) (node (node (lf 24740152582149) (lf 2007157) (lf 24740152582149) (lf 24740152582149)) (node (lf 125905692598437) (lf 3457321) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 15101255833)) (node (node (lf 6420178585566483398790) (lf 13946306040904549089338) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102816082665643) (lf 3178833) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 123709890928797)) (node (node (lf 31337759301641) (lf 70927023743041) (lf 31337759301641) (lf 31337759301641)) (node (lf 132504104607919) (lf 3211639) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575462789254) (lf 1876069)))) (node (node (node (node (lf 9262121092) (lf 108203214782563847118569510) (lf 9262121092) (lf 9262121092)) (node (lf 50029859676187) (lf 141304358904001) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532085) (lf 3342715) (lf 1532085) (lf 1532085)) (lf 12175328519691929477130)) (node (node (lf 110511187370119) (lf 62129856929871) (lf 110511187370119) (lf 110511187370119)) (node (lf 105014031999119) (lf 3211543) (lf 105014031999119) (lf 105014031999119)) (lf 101717107875993) (lf 6510157841)) (node (node (lf 112709673787525) (lf 69827109511223) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875314855) (lf 3195187) (lf 127005875314855) (lf 127005875314855)) (lf 103915996946589) (lf 8255152219)) (node (node (lf 15944596496389) (lf 139105067049149) (lf 15944596496389) (lf 15944596496389)) (node (lf 11611234445) (lf 3277149) (lf 11611234445) (lf 11611234445)) (lf 9445602264933595545776) (lf 69825498701855))) (node (node (node (lf 13221601413) (lf 62129454227497) (lf 13221601413) (lf 13221601413)) (node (lf 981871590655615114) (lf 3187075) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058197) (lf 1245208) (lf 12685058197) (lf 12685058197)) (lf 12249052438445024641036)) (node (node (lf 7379454317793767399558) (lf 140203907735787) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 53328528793617) (lf 3391773) (lf 53328528793617) (lf 53328528793617)) (lf 9150449853405299277976) (lf 7852499029)) (node (node (lf 43431850270727) (lf 140204310192311) (lf 43431850270727) (lf 43431850270727)) (node (lf 10920724715757726105608) (lf 3391803) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956063) (lf 16846119067)) (node (node (lf 117108525670533) (lf 69827243532351) (lf 117108525670533) (lf 117108525670533)) (node (lf 11142328850567594852390) (lf 3342691) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 125907840344261) (lf 140202833862863))) (node (node (node (lf 11208302727) (lf 2056427) (lf 11208302727) (lf 11208302727)) (node (lf 86322065875085) (lf 3547567) (lf 86322065875085) (lf 86322065875085)) (lf 93696104730989123407757334) (lf 131405532717255)) (node (node (lf 11476787339) (lf 9372026984762366017710) (lf 11476787339) (lf 11476787339)) (node (lf 55528357437477) (lf 3260709) (lf 55528357437477) (lf 55528357437477)) (lf 16845889723) (lf 6376054807)) (node (node (lf 96216999387271) (lf 17249018041) (lf 96216999387271) (lf 96216999387271)) (node (lf 32438747504683) (lf 3211591) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117023) (lf 51132995575837)) (node (node (lf 87421443301511) (lf 9445881521099197104318) (lf 87421443301511) (lf 87421443301511)) (node (lf 8781442908838841073806) (lf 3375473) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12027736546106405347334) (lf 141302345490653))) (node (node (node (lf 13745036271621) (lf 16175112397) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915351) (lf 3293453) (lf 52228882915351) (lf 52228882915351)) (lf 31339772715033) (lf 6510207053)) (node (node (lf 24740957888517) (lf 66528306045013) (lf 24740957888517) (lf 24740957888517)) (node (lf 1026919682631073957) (lf 3260715) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723839311901) (lf 15101239497)) (node (node (lf 7600842271574514024582) (lf 139105067032763) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1053937981860438154) (lf 3293521) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 11806492703664705601592) (lf 139103053717709)) (node (node (lf 10330428900450345598996) (lf 70926889590849) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 3309943) (lf 132503030833321) (lf 132503030833321)) (lf 57729259986953) (lf 7852564549)))) (node (node (node (node (lf 2483101701) (lf 16577781959) (lf 2483101701) (lf 2483101701)) (node (lf 10404224882845128286218) (lf 141304224751809) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094107701) (lf 3441021) (lf 4094107701) (lf 4094107701)) (lf 113813212455051)) (node (node (lf 110510650499205) (lf 62129856897071) (lf 110510650499205) (lf 110510650499205)) (node (lf 999903581552459926) (lf 3408153) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115288703129) (lf 12396716473472877428752)) (node (node (lf 112710479093893) (lf 69826975162455) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035923583082487942) (lf 3326259) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298023808194401632412) (lf 6107521051)) (node (node (lf 46730922074117) (lf 141304224522429) (lf 46730922074117) (lf 46730922074117)) (node (lf 12684992653) (lf 3375457) (lf 12684992653) (lf 12684992653)) (lf 1153027620096901296) (lf 69825364418639))) (node (node (node (lf 7231862348606289805445) (lf 66528037642313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15944730714125) (lf 3252619) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443154581) (lf 1409068) (lf 16443154581) (lf 16443154581)) (lf 121509793849485)) (node (node (lf 1812045835) (lf 132507192058063) (lf 1812045835) (lf 1812045835)) (node (lf 53328528777241) (lf 3522845) (lf 53328528777241) (lf 53328528777241)) (lf 4228341787) (lf 7852433429)) (node (node (lf 25840603750411) (lf 66528440393833) (lf 25840603750411) (lf 25840603750411)) (node (lf 10920940896786378424328) (lf 3375425) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 34638307647519) (lf 68725987057755)) (node (node (lf 1237015) (lf 69826438225983) (lf 1237015) (lf 1237015)) (node (lf 105015240155279) (lf 3539301) (lf 105015240155279) (lf 105015240155279)) (lf 125908377247941) (lf 122610245034143))) (node (node (node (lf 13355835527) (lf 16040943819) (lf 13355835527) (lf 13355835527)) (node (lf 121508719730829) (lf 3457287) (lf 121508719730829) (lf 121508719730829)) (lf 16577405111) (lf 131405532717199)) (node (node (lf 7453250302387237781643) (lf 1974385) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528894341157) (lf 3211559) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 1761479)) (node (node (lf 113811198713999) (lf 69827377979483) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827831877675) (lf 3424585) (lf 58827831877675) (lf 58827831877675)) (lf 105015642808479) (lf 123709890977997)) (node (node (lf 118208171532423) (lf 70927023841401) (lf 118208171532423) (lf 118208171532423)) (node (lf 97318524526761) (lf 3482023) (lf 97318524526761) (lf 97318524526761)) (lf 127007486189767) (lf 843877))) (node (node (node (lf 40133852209157) (lf 16174915757) (lf 40133852209157) (lf 40133852209157)) (node (lf 34636696838159) (lf 3408145) (lf 34636696838159) (lf 34636696838159)) (lf 35737953542169) (lf 7583948873)) (node (node (lf 80999653353768227677749252) (lf 68727329300533) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239724216359) (lf 3391789) (lf 30239724216359) (lf 30239724216359)) (lf 68723570745373) (lf 14295834777)) (node (node (lf 1140957193) (lf 2072701) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 3277139) (lf 24741897609229) (lf 24741897609229)) (lf 11806492703664571351072) (lf 9298167940976811344076)) (node (node (lf 101715094462613) (lf 70926621089889) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751733905) (lf 3424633) (lf 106114751733905) (lf 106114751733905)) (lf 13490512069) (lf 2007269)))) (node (node (node (node (lf 4630683653) (lf 66528037642343) (lf 4630683653) (lf 4630683653)) (node (lf 87421711769739) (lf 141303956250849) (lf 87421711769739) (lf 87421711769739)) (node (lf 7852171301) (lf 3359103) (lf 7852171301) (lf 7852171301)) (lf 129206509461643)) (node (node (lf 92919001391241) (lf 69826438324271) (lf 92919001391241) (lf 92919001391241)) (node (lf 18144022470681) (lf 3522841) (lf 18144022470681) (lf 18144022470681)) (lf 136901614280857) (lf 745557)) (node (node (lf 7527046286980976582794) (lf 13798705064517816729654) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 22542605918217) (lf 3522869) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244527) (lf 14832853195)) (node (node (lf 10182836931263069331460) (lf 9445872513900345000124) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 61026049810471) (lf 3490145) (lf 61026049810471) (lf 61026049810471)) (lf 55531042054213) (lf 105785658228184424664186958))) (node (node (node (lf 4764803079) (lf 108807456308923179341512744) (lf 4764803079) (lf 4764803079)) (node (lf 51129237069837) (lf 3318163) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825655847) (lf 1671244) (lf 3825655847) (lf 3825655847)) (lf 14832738445)) (node (node (lf 2885902347) (lf 132507191861423) (lf 2885902347) (lf 2885902347)) (node (lf 35736342700049) (lf 3473695) (lf 35736342700049) (lf 35736342700049)) (lf 8254873627) (lf 2007253)) (node (node (lf 43433863536647) (lf 113643749955258445950943288) (lf 43433863536647) (lf 43433863536647)) (node (lf 101716168319113) (lf 3506497) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405487) (lf 68725718605853)) (node (node (lf 30238247673863) (lf 115457138711704186097745982) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015105904783) (lf 3359083) (lf 105015105904783) (lf 105015105904783)) (lf 1026937276964839556) (lf 140202699579551))) (node (node (node (lf 7305658333200028598407) (lf 15772246187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 990895282651873420) (lf 3260681) (lf 990895282651873420) (lf 990895282651873420)) (lf 12282290327) (lf 131406606491791)) (node (node (lf 24740957888523) (lf 16175194289) (lf 24740957888523) (lf 24740957888523)) (node (lf 10773348927599102173188) (lf 3326247) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 33539064438813) (lf 14430036119)) (node (node (lf 96217938911367) (lf 68727731871803) (lf 96217938911367) (lf 96217938911367)) (node (lf 58827026554891) (lf 3293515) (lf 58827026554891) (lf 58827026554891)) (lf 7084410014100092207262) (lf 121510733389981)) (node (node (lf 963870386419851398) (lf 70927023808625) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106114751783081) (lf 3228021) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 1892581))) (node (node (node (lf 40134926016521) (lf 16980222125) (lf 40134926016521) (lf 40134926016521)) (node (lf 86441664369572614550798358) (lf 3522833) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279119897) (lf 7583948817)) (node (node (lf 86321394720907) (lf 13724936101521842143284) (lf 86321394720907) (lf 86321394720907)) (node (lf 30239724199943) (lf 3522861) (lf 30239724199943) (lf 30239724199943)) (lf 103916399599773) (lf 16711950489)) (node (node (lf 97316511015049) (lf 14020102025499227619420) (lf 97316511015049) (lf 97316511015049)) (node (lf 1351112876580225060) (lf 3490133) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 106115691389105) (lf 53332690034767)) (node (node (lf 12416393367) (lf 141304359002361) (lf 12416393367) (lf 12416393367)) (node (lf 7084346957107568115856) (lf 3539321) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514207752328) (lf 1892455))))))
set_option maxRecDepth 524288 in
private def p700251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec26b8733142228942c48c4b188a061c6938ced1822294c60f89bf113622646608c389a6330c43ad87670d561b242868c490a0a13ec209843b09ae1ccc2a285490af615f461c8c4b0dce30bc65e8c471a4e34ac697c9d7130a26fc6088d2d9842307a695c88b113634a64728c449a4f256438c821b154a28dc5888b75081606643514aa3985a342c11b80d9058e30ec05b801918860aac61781a101f2310c6928aa3031534961fe8d238d0e3112690c0a11879347e60a8c12834329ac5368a2f146e2a84542819f0342101c689c69f0435342e11b8c31031a03641048259058e30ec28284fb0826096c61985471a1630bc68e8c430582344a68ec75b0ece1aac0ec87ad052d344e61682371862063406c820904b20b1c61d850509f6104c6198547188634740ec829705261ef40a3814d1882003c33d8d131a2d34766218c2d031a082406c82371862096c1638c3b04b2141427d84131866151c68f8d1108aa1614149814702aa053468e4d1f985a063410480d9046e30c41638c3b04b230cc2c48187029a0b1c61d818d01b208dc618820904b216246168c33028e055468ec00f1a37345c6204ce799ce085a68cca45182633b268bc6750316025e04b8c3c9a23151c618859507fa311468b871d0d561dc46884d1784120a640aa867b188134564e68c4a9a270ff46224d118d0e30fa687c77d0f160a64686c1551881342e2a381d1052e342638e86bb1a0f1b5435542c7831a036411b8c310412096412d82c718921db43b98ccf0ec2310c35582c305620b146178c33185a081e0e88207029a1b5414a420783a21b5414b829508a2051c1038cef8126003a163c237016e00641638c4305860ac41628d0514da33bc51b8407150a067a682cc2d1866310c4bb856b031a036411b8c310412096412d80b7003203e407b862506ea2b145178a81033e068420a86ad0a2a1ddc2618d038e3a0a6467dc15519eb19bc6204ac58c4a25dc55082190e121aec3bb4aa38142111e3408c3c858f063406c82371862082412c84d704b61ccc05b8cf5188e27bc2238405080e11e44768cfb042e2a845518a2f14662b145f382c7100329146098986858f08dc618818d01b2082412d87670eb61aac61987ad04b2135c59c82c7057e30bc2b781d30a3a0a5a163cbf5167208dc618818d01b2082412d87670eb61aac61987ad0d92096426b8c2d058e14744a389410532200449081531a0314b461c4cfb84ce261c2b78ac79826305459c444799f633d462389ef046e30c40c680d90412096c12c84d70e6602dc00c8ac7034a067c34f86b7090a0afc10c8aa1154a28bc51b8987158a2c446098a4516722fd41638941096e111c2054ac7846e30c40c680d90412096c67a8c4713de096426b8733016e2a045178aa1042e12fc5638cff967233f65228c1313092b1e05b8237150228bc5508217096e2a0c5198ac71862063406c820904b61d9c3ad86ab04b2135c16382bf19f10b1e3e382c7090a15ba67dc2371862063406c820904b61d9c3ad86ab055233e63738c2e99ef2ce42b74cf5846e30c40c680d919e7082412d875b197933c62288412813f027c61a4cef94d629b45178a3715422a1410d82170d3e0aa40d04ced930a261c4ac8957084233ae35b8ce98436339e0d28ce59542300c5404ce38a3a14bc6198153053533864f984ef0ae5337e22b84511399337635587650ece31242778c3099b7164c2cb85410a8e12642094cd999b21f543ac8cbc99b31e9c65e4cd78f5e23340ab866899ab0e6461b45598aa61562433c9cb1246219c43c87e499a325ac66847658eca1d643554cd38f5e23344e7487b90f630da668c7a5139d333e2888501082533361038c2e999724044a84cbd8dca32f22acc559082533260c68709016633146188cc7831e064c6404cc5844a096a640c00719021a8a661c68b0ce230b4660c157188132fe3ea86d50f4a32f637886aa993b1a0c3388c3d18821ebc4668c9c9977139c26d840a9973053c0a4800e996f048c0ab82810f3a310265ac40b161e2c445198a3715ae2bb465a83af07660c1413c880b138132d61b187db108e0c144df8279076932ce1ad8cb1826e0eca639c3fb18e532be43688610fc932b646188c90fc932ae474894699532acc653cbd715f5328e4c389471946304a652c2470e9e1cf43514ca3982a2fd22a6c54d1871328660a8b62993f055c0c24c9d8bb219a264dc01301be001a64ccab5192f2e8460d4c958f96276c3378873989221cc61f4c93988a22f44724c91975a1f72647c34f076532366018bdc99171d5c3554c8998ee2392643c7f1070d32165688c83800e28fc51e4c8196ee31fe5e58a3898fb242463dc9c9189531e661f8867189131de426834b06921fec63ac8150fc912562448495082531ce430886d0fca31c645a88e498df22cc61c4c6d982a2aba635cab918422e5a634c8bd1895319e1a7837e98cb1274248841298c320dc6304c6393f220e44a34c6193f2251a377c6e30dde1aaa62fc86f187d3176403844d0da21a8c5b98b77146628ec5f38bab124222343ee4c5b8df61bfc61e8c2f010207d262cc6af11fd315e23181d31261241636384371209315618782e308250c3661a830d1871314e2d886610c2e003a628c46709060d1e1a38c34989f03443114c4d8cc219a406886208883251c49e84411241) (q (ReplayFast.packedGroup 6 0x1654233848908ae30d403481f3153229245cd87cb0efa1e3c3c68c4b1882337c4e888c112e533d61f283fd07ee30e46228c35090e20e4676c06905f207cc675c33519d32a6c635cbd715cd2a1601c87331256123436d899b0b2a11941f283f7062e1f7c4838950933714742a285491872312c09d878f050631ac3e54219992e30c40c6820904b2143462484d704b61ccc62186ab0e121d7c61f899b0432311c5428b99148a304c4c28987097e23b4675499b831a30c410482590a1a312412d8c970d561d7c61f87210e3a13ec282841309ae1ccc6218cc11336340466f8b991a32312a660cc490e661524163cc4b0f1e0b1c6764c979862063410486bb04b52a163e5878f0d0e312c5078c44933734942ca4997945e2dc4351419f831a036411b8c310412096407b850d185a096c13380b70032161407c86251aa20634618820904b21434312825b09f614142098c330a8e310c0cf8d030eed263e5cc8a451826081e4c28987097e23b4205419f831a30c410482590a1a312412d84fb0a0a104c61984d70e66310c3568207033e162467d81868433288469142078a8e082422a848d052e311c3be8ce90f9612fc5cf8c971309067e6888c4281ef30b40c680d9046e30c4104825909ae096c3998c4304ce02dc61d819f081a104421d80f718921dcc3ba89970ec2263c4cd8c3f0d56081c54282190a3a14bc625892f139a1eec67a4a8593f627a46238c4b1256254436a8cde915f22bc3f24219831a30c4104825b0e66096426b8c3b040e08646a58a851982119c686857099833304686cb3f149a2e7c680c7cb0efa35746914cc18ae21214623892b12a12a1613284111876114422e8951188e121466085710aca2cfc5268b9f0f961df43c686871a0a272210cc219185d111e3be8d5d188908663758446840f082461981d90432081c28e829705261efc0a98d01189508664fd89e9188e312c49587bf0ab62732103c18d041230cc1038c2f0d9210ec10c8aa5146e2c445ba8d0d0816066454286a29a1b08240ec84bf1a1a0a5c149877d0f7a1efc0a987cb1882312c61c8b971152294c60f89be9a1b156c6a68c4b0efa1e2c686829484330864542c7151a9929b66108b0081ef30ec616818d01b208dc618820904b2099c05b801912ee14541ba80f714d629b42c28a2f146e2a845868a851a6a14ac61c83db030e055c68d8cb89a6b0634618820904b61ccc12c84d713ea358410d840b0e32106c2108d350ae135864fa818d1862082412c84d704b61ccc20384bf034a1adc551caa31305357e0a58d59812a003a69acb411a6a260a6aac40b1a9f2a945f58b10958f15c45638b39148a304c4c28d4f130d354635286a90eed067e6218c3b031a036411b8c31041209646678c4913ea135c12d873304ce02dc00c8d55033e1a9435487770c4a03e45358a2f15422c342c28d51096e149c10d840b0e32106c2108d591305354605b8019046e30c40c680d9041209646678c4909ae096c39982671aa116165368a37150a29ac5178aa1042e0864203869f0349067e11b8c31031a036410482591886333c62489f5185a135c12d873304ce02dc00c819f03c216146af84b70a4e09d435d86ab0e12086c5528a371622102c21082c7130d33a63e58b99148a304c4c289870e3223b46744bd597ae2f526afc18d1862082412d873304b2135c6678c491aa2310a6aec78f0f1a312c62088bb139d35464fa8ac713ea3542682cc41117631122c2cc311886333c62489f509ae1ccc1048c331a0a1c7435586ad0b0a12dc10b8aa1145e2a040d2841b0842356e4c38d599826291459c85769a87143c27f84129a0b0a5c14c814d03b9161662189f509ae1ccc5638584833f310c0c680d9046e30c41048259199e31244fa84d704b61ccc13380b70032068468286bb0d561c246a184b704ea086c3e58aa1173228bc5228a811826067c6abc421130d350e6a18ac7883610842b88ac7130d281e5038c469aab006405b823704ce063406c8c310412096c399825909ae30ec6678c49188627d428e84c30826354e20a8d518ae62ce45228c13130a261c25f8d4f8e3233aa6a6c7cb173e293459f8572998312142b88b3b167e29245268a99173e07cc3e580610f1a33040c14d4b84de07946a4c5711a8f1f2c59f8d4597422e7a6a1c19f150228bc550821b097e2a8c4c24d3b97ae2cf2697c1f31a172cec562cbf915312a8e6098a45167215ca2c2cc310d5a1dc40d28c3f150228bc56242c7982629145cc87ca84cf08dc6188209031a036412d8259058e30ec2848c371a16099c15780ed18861dac61f42679a1609a413382371862063406c820904b20b1c61d850509f6104c21d85090a1a312426b825b0e6602dc6168aa30eb61d9c35586c91a621b9c6178d3b091a161c2c2845708a6311c69f8c4b1a4e34bc6a0c88b1a5630e41e983cd0292214c1b84d3f8f5621564e689d110aa25ca69dc0b7046e063406c8c310412096c12c82c71876342c1338269185a2a8c698875b0a1a312469d89d50b2a0ff462289eb1a7b32f46234d3b831a0b1c61d82371862036410482591546096c3ad80b71a16099c1348c2d1a621dac61f80191a6616541fe8c450dde1a0c61e4d3997b60cd469bca4f15d534d65278c1c9a670634618820904b2141427d841304b61d6c3b386ab0dce30bc364850d1892) (ReplayFast.packedGroup 6 0x10ec37386c901da30bc6168d1d1866085420d84b713aa16244c3818b182601845228a971a8234f46994d4180c2215613781f2896f30c40c6820904b61db462487670eb61aac12c8cc10a0a12dc6258cbd188e275c0c68c310412096c3ad876d04b2141466087670d5632f462384b71896347461986e7185e312426b8733130e30446098a53148a307c54b8bd11a62062c03088551a7b09b40f94d3187ca0ff41fb8c39188a30d444d892f9072236a42ac18d1862082412d875b0eda09642828cc10ece1aac62486c90dce30bc21d84b71896349c68e8c3309f614240c3885518821e7469889bf0b2a114c6a0485582ae30e469581f304de26fa25bccfb125e354a20dc2091862063412d82591982347461987670eb61aac3738c2f0876106c42a84b71a7a288c5088589188e312c0c58187090e012c61a8095001e2754699879d0296310269ec467041230c40c6825b04b2330468e8c330ece1d6c35586e7185e32f46238487186a0fdc2ca8d310a92312c3ce8c410316061c0448d5e9a3b151c68e4995932a312269acd43186d132626484c313953466491886f90c621ba459cc391166239267ec8650fc933ce33c8c4099cf2ff454ecba1153930060de8d2f0ae12b1e5ca8aa895471b9c3554217987606841338237186202dc1048019031a036412d82590e661d6c3b6876709ae1aac62486c91802275469a821719ce312c2978ac708d608546938aa2958f08dc61881a1031a0364104825b0ece1d6c35586c90eda312412c84d70e66099c05b8019158d339e0c68c310412096c4ea87670eb61aac364876d1892096426b87331412311c2428ac70a4e08546ad4217846e30c40d0818d01b2082412d876d1892096426b873304ce02dc00c8ce71826291459c821699cf261c4c284210d6e12fc6734c019876300469a4cf1884a130c6784c01834208dc618818d01b2082412d876d18921d6c60089ef1a7930060d082371862063406c820904b61db4624825909ae1ccc13380b7003233cc623848519fa3004625852f0ae2346459c4c01834208dc618818d01b2082412d87670eb61aac364876d1892096426b873304ce02dc00c86d91aa61474563c571167229146098c01158d354e3d589cd099234fa67ec237186206840c680d90412096c3b68c490ece1d6c355825909ae1ccc13380b7003230cc3d686db052e14742b88ac7167212fc67e4cf3986206346794d51966e352e6108ab89a77048c0a0818707d230e269ac237186206840c680d90412096c3b3875b19f21aaa526c21b149a1a8a692cc35061230e2691c2f90759344e51a800699f7150c2a48412980310246004cdf800e086c51bca371469332e45888b70fc9330627d85050825325e10d8aab94862aaa21ec1bb050610f40f94c01897e08544c1486f90de1f92203c21b080e0692542c08103e5262649284671996254436a8989139222be45a88ae949b2dd451bcbeb154922ee45d88e4945f300c600487590ea30da495cb0d081521562058b0d162228bc51b8a81154a344c0d241a19886099c11b8c31016e082400c818d01b2096c12c873309ae03dc67d8c490342142427d8505186e104c076843b187e1dc43af86ab0d9229346198a8510aa1a4c33e8c45188224ac3e58b99148a304c64b82151306254c6938c4b141e24bc3dd89cc842b108435b81a5150228bc5868b71081608543514c97846e30c427d85050826135c13380b700323302495c77d0f1e312c2a48a0f125e22ec4e84855882631244ea89ed13b6311c625892b0a921b5442a4a85950a30ba526c2371862063406c820904b609642848c3701da30fc3b8875f0d5613ec28284130a8e076464b499b950e0b1e63f8006834308dc618818d01b2082412d825901ee33ec62484d7188630ec4fa82c71336337c0d08c3f0ebe1aac399826702ee1a3c61e86e9188e12142bb8b3b167e29245268a99173e07cc13787ca958329345604d1b8f7622ec3304cdf846e337a375c6eb1879344629381c5050534363518a8118062dc2459c8b9116621c43f24d03917222cc3f2458598062a82052c0a518690b1e6218c3b046e30c40c680d90412096c12c80f719f631244fa899b003202dc2c28c3309ae1ccc13382c7034230fc07e875f0d56340c10b8b3f149a2e7c3e5877d0db60a5a10bc5770ae611ac23b84b71aaa085a681cc3b06ea31244fa84d70a3a130c6a985149a0308642b942c7988608dc618818d01b2082412d82c701ed33ee2898775186e03b461f4cf5836e07ca66fc2c71861325e14b87bd0cfa31024cdcc4301ee266c6178237031a0364618820904b6068461f875f0d562a16375868f1879266e0c680d9046e30c410482c704b5263e36c89508343068407b477797ae29ea163c7710d1230fa10ccd3b14f506863448c42833f293c5a040f7831a036411b8c31041209646218c2d01ee143427d85051892104c0cf89d513e227b44ed8c45188e312c1fe848d0a9216520cfc2371862063406c820904b203dc27d8505082610ec2868c49185a135c12d87331886099c05b8019033e325c10c86a90eee189407c8a6b034228bc5168b0d000e00e44cd8589058e311c4c787cb0f1e1e346258c410316061c507814b188a003c3468096858f0634618820904b2143462484d704b61ccc50582c6933706e435484130e662a14623899b19ea))) (q (ReplayFast.packedGroup 6 0x292c53d8877187e0f440c38c2d057203ac0308179026230cc3d88ade87a321dc6f480ab0d4e008c00780510fa2215a1e7c8e31bd102ae6f48a251876287c6238d6d186a120c0548c31143231242778a0d18962754353806110ee30fc1e78c390a5a15bc59e8a4b14f60f4405583f509fd0f46091814b02b630b461982a107a102ae3538de9144a28346b68877079e30e461f8c35015230c403083dd10e233f40558101030d33f62eb8cfc87bb289461d8a1f188e120c4ea8a0d189614b450c8c4909de15bc59e8a4b14f6237433486650f62032c0c38c33185a0a8c09883d181d605e21e7c00d00160f7445f815d06d20f441e7845906321f7c3f1881b189a19943d880cb0ac6103c26182f1073135b66b68d849c0b1cfc107824a9adb35b46cecd9d187937fe09181789adb35b46208dff07de12dc080814b030d35b643b8c3f0ce619b46b68c2c9c0703c407080069c0325544ab8d749a9f102c6a7821c9bff1a14616446393de118a6fec52d137d37ce3518dcd15ad36462448d909bd337f46f98d851bc237a46204df3814637846f94dfd8d4e1bbc61e86f3015e0fd443b8c3f1bbe19b46204dfb8d462ddc5e581b91472001a4cfc99f189137e658a8b9516f137de2778df593de120c2bb4df3985a31043398d849be3032c0074def87a630e26f6ca2d000d37ae3778de98cda30f26a0cd41076536f6005800d0159323610c8178850b13bc4ee85728157002c00680aa81530a141468c2d0152046c61f8d9d1919164e61c85578aa2155a24fc5931875124e249849f0825350e1568dbc94ff293c53f436b879e19941b58620820b0fbc47240a98152350c6798105187933ce04e8091001d0416142828d185a04146794de7879e30e26f2c2bf0a5a3772082cd43050a02a435386c11bc2041456fc8dd0cce21dc56f41058f6204126f1ca25143e30ec2428c4690af198c33488570c4137861f78ddf91ca21c46654ddd93c637060fa8d0b0ae9350e142828d09fd0f561ea8c3895bf219431044ff8d4e1bbc37980ae851b044456f428581521a9c091804b001e008c0128cbd0dde1bcc6238c3d185e13fc12d826305160a1414684d71a86143c2898509189230ec4f784851b8202540a981550faa30d42578c391882283441e8c4b0a5a22a42b78b371676294c5248b0117ee0ed44a28ddb85ea24242324dc1987a30b443b8dc089ff02a4025800f004a1a9c011810584b6098c27f82328153041405486c104b5376614182810372337a51bca37000d375e5f58a349bab06ec0dc8c7e9ba723a44c34d9d8d4e1bba054c105019a2b7c35386ef001a002c37980a895bf0fd40c349cd8f6628344e64a3b94763672058cadf0add02be0588009015d37460e68dcf8d462a3c6e6cc0716e5372e3ee8d639ac6001a6e4c9e30ae22b7e6ae8dc49487290c56f4dc7961e301c5474dc5937e27044aa89571b8724344858d749b831a1461f4dbf86ce0f2a6dec52b050136ee4aa884a9b7330845f94db787ba31126dac40b15ae301c58740998046003a046c08d0132003a6bac6a30fba35d45bb4db38f66273a6d8c9cf189536be4ee8da589de15da231cc3f185a118c6d24dad89e60e1a6d5c2f70a720ed26d4c34f0a660eca6d2cda51865369e1a883b29b4b36943778c8c9b4b1e9c3ea4da38b2616542128cbd1b361b943d38413098e0a5c14c805303b936860df82f908de113a281c4f90a06104a231c6bb0f9a30cc61d8c3f188a36846238da31892275c625854f1b4a1aac3908723139e273414b88b508c624c26d2c54f0d761f3435486db0db21dec6c98d3e9b471d943718c8c9b431bec646c68518792a3647f8c8d1519367e6cf850709fa104c24a8d909b3f165c2c98541092936765d587dc9b37151c24685949b332ea43ee4d978f6231026cac4970825364e2a08221052d36462a385949b1f0bd440e476f830e062c0a384b68ebb1dbc3ae86aa9b1b1e3c6c5c52f05012a2604e8091001e21bc0ad8617116e175c332408f811e026c0074a3f947e2a226c4c5d3000e2d3c6038a309b0f102c51f8b149b0b21dc61f4b17962e360e3518a4316f5360651d8d7f9626102a6bec9d1189531fe63f840a993f0f8464f4d718dd235c2373c1470dcd35ee4628c389af3293c5614a41800e290c52048c7918e312a519ca33169d155e2ab84129aef102c3ee8b131aeb2f2c5d54d7382aa1edc3334d718c261bd43554d419a822c025e4ca3b179134ce47e87dd1a662f726b7c55d0f820a6a6b6c0a3187931fe0038c7f162535ae1e88c389ad3118c0ee4d67843e096a6b2c9cb1895358e51e8b95175913262648c4a98d314bc2958c689ac305540c14d199a3227425abcbf916ad0c261eb83d307a20c241b384129abf001c6aa8b4498d331a461c4925924a312a43fc87f186d35766968b368a3730fc28d8c369337266c0d14d5b8816290c58b4d0d9a1a068a6accc2116c903ee07d8a6b800e29ac6aacc03145935066108b368a3721dc6224237846e021c0c545178a36103c28b4d3d86d630e2699cc03174926264c48c4a9a3b198c6204cef810e33ba62bc2f507691b9e0a6800e896f02246ac441b869a035a133c9cd139e204462b4237830e062c0a38cee842f00640c680d9041202dc11b8c3104ce068410b825b04b21ccc3ad876d0ed61d9c26b850919821aac6248c3f186e) (q (ReplayFast.packedGroup 6 0x30ea4a8c951188d17fe2ff8c3c8df7311c61e86fb188521ee43d8c488b2f165c61d45918b2230ea2c7c58f187502b60f085eb063a02b22fcc5f91879024661e80911869028e61e8c2d014630d20bdc17b18590cfe19f8c34813730f404d8c2e8403080461741fd83fa30ba050cc3d185a02846174097812e30b2049cc2d012630ba04ecc3d013a30d20c0c181185902960528c3c812b30d404a8c2c811330b40448c34814f0c740f08171014d02be18e81e102e217ac0574401863a15ac1cd837511ae1002178c31d05e112b618e856b126a07842564c5b9886316c62346338c6630fa30fc61f1881188631286208c47190c31146198c3230fa318c631187d187630e8c408c7318e461f4617987e185c620412186ea08d43128120823b08d41ba8171023905a6321817104ca05a20b3c39b04ca05c40b3416b8736190c0b8816a82db0e6c13281710c8605b214cc29918650a7614e8c3285370a6c6194183830630b20c4c1891859199e3338c408b7f18942df41b5846a06d20d9c1e1036516f62f585bc8dd330f43748c468dcb310c3728c4683af075c61941d983b230ca0e9cc3303a630ba43fcc3f10fe3122284cc3b186e1424618450f9862143c61b4513986230dc2898c488a17312461d850b186d04460888c30822b30fc6168115186d0fb661b8c3507da30b21ebcc39186e0f5c61a43f3986e30ec1f98c4487e330ec61683f1186d0f6661b8c3b07b230e208ccc37023230fa086cc2d021a30da1edcc37185a0f6c61c47c58c86268413287c482df0e6c321826502dd100e1cd88d70ad605c41ba840287ff0e6c2b5831d02e20dd41ff4187830e30b20c2c1851859062e0c58c2c99b7311c6198cdb1875045e61f81171861042661f8109186d040e61f81031859043e61f810f1859317e62f8c4490e721cc6224cbd988e32f4621463f8c7e30fa3bac775186118d631a8c3e8c6f18dc61f463b8c7630fa3b9cc490ee630c23b6cc3118921db4621476598921d946214757987e1d5c6214771987e1dc46184763987e1d8c62147cf8f9e310a4c9c99318911da661f8c430ed231223bcc7c712ee08d43bc476198921d84618475f987e1d7c618476b987e30c43b58c428f77312c3dd8c408f5331043d48c428f57312c3d58c428f7f312c3df8c328f4b312c3d28c428f9b1f3462147c38f8e268413287c28f6f30cc3db8c408f7b30cc3de8c408f83310462587c118651ee662587b91865271e4e38c4a8f67310c62587b31865365e6218d9718651eb661987ad18851e9e61987a718851dee4bb82350c4a1dea28ac56b12ee0dd428a4a2992ee24d42b589a111ae28a2515c977134215ac3e38935145533666198c471892336462143e7987230ec1f38c4487bf0f7c61d43e5987630b41f28c389417311c6258a0b1875288e61d8c471446310a1fccc3b188a0fe461a43fd988a30b41fe8c3a994b28f45bc8007031e07b40de826b1949231646288cb0fc9220e42688dd110504466168111186d38f64c3898511da256420549d1928a2e6c4e7cbf917ed27264e7845d13911dd66248775187d272e2bd8cc1124e27444e589510daa1c9c35f86aa87bf30d41ef8c3895471bcc5514e3b80fe01ec61e86fd8dfa30ba71cc41d034538de09a8da8891b126424684129b9b243448585d10d4637345a74e3591d623a46e14e3394321d943ea4e29824a38a2718c8eb032638aa717c24903d638b65578c15152d38ae0fa8ce7128d38a606d820b02f2030c53a8c2114c5389e17d82f91b95198e30b86629c4b236c5228bdb1b56293e5278b0a9c47064c126486b90d630da710c52f1c3f04cc3ce82829c3b18543314e1b8baa198a70ccba114f9385e125824901ca036c0c88c7e9c2b383c49e4a4591b62f445228c131c2726144c38e1192b2255c707c8eb11da1b726fccdf908150266062809899171d8c6454e0d8faa1d5c3774e0b8316043c3738188962f092c12384f503261b7658b840a85270a4c14c86dd03b9294e1b3853f079929265cb8b9b14a6292455c8a9904fa06840f64e098096033c0074e0780c20d22525c3490686009c17943d38fc60c4c1e683d3019e0dc24bdc383070e0d3c1a982cb059e35da1d0cb9717322e6c5ce8a53148a29245258c1f15ee2fdc53d8945128205e44198e071b8a26e41d0897a9c0f0eac1d189bd12f725ec1c14deb890615d26cac48b1b29348634486811a4230b26f4c51d0a5636fe1498c328aaf0b8c21c455182b208a42a88298852f12a42ab8455052d12be6df8c38895b12bc20684ac9b0b293c54f4d6d841a082c63f4cfd837a37ea56fcb770d45239643888af11c90e661cc8871084e0bc214ac295186521de14b8c328f63275c6e244ff8a5e0a12054c6bb01510f765228209155e092a052c0a5185d0f460a38186879f06f40f9436b9c02261211bc0d1001d02ae11b8c32815302a46208877187e1a9c6f540a99bd2289461d8a1f188e35b40548c31143231245068c4b13aa02ac43b8c3f0ea621c443287e50ffe30d424184ef0d5a018437984ff185e055c0aa82b5187230cc2968c010aee2ce45228c13130e26144748e00815721dc1e88c39117e0f3c0558d6d0d4e0dac0078023030e13fa1b5c04f00a20daa1e8c3cf015637a45128c3b143e311c6b68c35090602a46188a19189213bc5068c4b13aa1a9c296856f167a) (ReplayFast.packedGroup 6 0x58c61c415d987205746204147985a051c619415998720564619415f9872057c619414d985a0534619416198820584619415b9866056c6204153986630e40a98c2c8df3310c3b38c308def30f437b8c2e8de7311c37c8c2e8c8730bc3798c428bcb190c2f585e48f5f310c62587af1881175662085d51879186e30d8c408c2b310430a8c3e8c9f193c620464d8c9a3102329c6531881195632a8c408caf195c62045d9987a176462045e18bc231020abcc411872055c61648b7988222dc6224cf99a0a312a45fcc41188a22fc61c4165988230e40b28c3282ab31046168155186522f66258c39117a31121dcc3b9187105fe0bf8c2c87c330e461a83e118590fd661b8c2d07ea31121f5cc3718760fac61a4cc5986e36dc61c43e3987231141f18c3487f7311461a83fb185923864708c4487d330e462283e918590fde61d8c2d07ee30d21f7cc37188a0fbc61a458b8b1630ea2c4c58918751d6e621875b1861184e61f861318811ed662587b518811e8e62087a3188508961128c309987331461846418c8230fa65fcc4b188e32fc62147d58faa310a101c203185d1bf661e86fd188507e60fc8c2e840b081461746eb8dd630ba376cc2f0dda311a65cccf918851b8e62186e318791bbe61e86ef188517f62fe8c3c8bf717ec61e46ff988e310c37f8c2e8deb311c37a8c3c8de3310c3788c468bef17dc61e4c779b3a310a381c7c703c217ac381470583c21f1c49a8704929f253c6234879987e21e4624487d986e21f461f486b90d630fa1c8c391186d26764ce8c489317262c6244999933231224c6c98d189121a661b88691891289663b8c34871b0e3461b4393872630da431cc4510c630fa430cc4510c23122436cc4510da312246fc8df188921c66228871186d21966228865186d046e6188c3f023630da089cc31187e044c616425784ae30c21c7c38f186d0e2e1c58c3684ab09546184397872e30da128c25118610e561ca8c36820330dc0808c2c84a7094c618424f849e30c2085cc31021630b20bec17d185903fe61880ff1859041e61f810718611d666248759188521d662288751891270e4e18c4a8fa31f4462148dd91ba31122bec57d18751f4e3e98c428b0f161c61d4a07988a281c6254a09988e310c5048c4a942b311c6248a15188526464c88c489407312c6218a03189128866238c45144230ea50fcc45188e287c6214a13988a311c5098c4893ff312c62389ff1891285e6238c49142e30ea502cc3b189628146244a01988a312c5008c48943731146248a1b1875283e6228c4b141e30ea506cc45189628346214a19988a310c50c8c48943b30ec6248a1d1885284661d8c43144a31124d0cc3b1886284462548e391c63112482c93512091c1e49a85eb03c21c1a179c37505e524ce61c8cb91859047e11a83750c4a05c408f48d7998630e2469c9a11265179e2f585e68bd3190c2f4439b8736190c4d088d711a5233e1cd88d71342233a657cc45195e3122656cc4b195a30e2444c37512ee235c3128888910f25dc1ba8625110d22064bb837511ae2202483c977120d0bbe18e837505dd19963328c4099a331246258cd118850f361e68c3884c7098c6184c4d8c4a3134620497392ee25ca627c643189d23561cd864313422352468c39b0c86268446b88d092eb26844ba488592ee18941ba88d71109274e4e98c4a99a7312c61c8c4119a6310a118c235046108be1328235045d09861308c3084bb0974618425984b230c212dc25b1861097e12f8c3086e30dd41b84d3d9a7a30da1c4c389186d0f061e08c3886d330dc1b48c3886db0db461c436f87360dd41b7437387360dca433cc3f188e312c4338c48878f0f1c61c43c5878a30e21ddc3bb18710ef61de8c3886770cec61a433d867a30d2185cc39061630d218cc31d06310ce619c8c3498ab30d462a8c3686230c4461a431b87360c6a189c31318710c3e1878c34862f0e6c18e83168ad30e6c13289a10ad10c5618e839b062924c649a893083bf09940ef41db83c209940ed41dd83c207720d8c1e1046a06c228cc23512ee0dd428c45599896156461c451792ee15ac11a83750a2d12a649a81e10ad612a2255c935063a078425544f9986e13e461d436798720d9c61b44fd989213f461d497192e2312a4b7c96f1891089e1138c30845708ac619454998761524625457f8afe30ea2bdc57b1875154e62585531871158e2b589a104ca158a2bcc57918750efe1df8c388a8730ec2a18c4a87930f2461c43c3878630e21dbc3b7187114fe61c853f1875151661d8545187115961cd8265134215ac2b249c5938a312a147c28f18650a2e1458c3285230a4461945838b0630ea2c0c5811875159e1cd8265134215ac2b34561873615ac4d085608abf0e6c2b582650abd15766258c330aba30e22aacc4b0aaa30ca2a7cc3b1866153c625454d98761534625454b987630cc2a58c388a8f30ec2a38c328a8330ec2a08c328cc3198462046698cd23102335c66b1881335e6218c4b185a30e466b8c40992b325462245bb8b7630fa2d7cc3f0b5e30f231ec63d187d314e61f8c4118a630f22dbc5b7187d16b661f85ad187916e62dc8c3e8b6716cc61e45b1987e16c461e45b58b6a30f2513c977126a1f1c4d088d7144d32de6168cb718710d2e1a58c34991330d46448c448b1b163461d45958b2a)))) (q (q (ReplayFast.packedGroup 6 0x1a244394e45949e30aa721c8111a5139065d08afc9c7f098c063825c9c7706340fa494391fe250a719cc71195d387619d8e0b0ce621ca70dccaf1c1b22e46944773809e0c6a3b0c7730ec21aaa705cd291c0f22dc6574ddf884a10b41a14435885610d41a1433b8676028c4398caf1bbe37f6694866d116d378e27585769bbf0cec50c80a30d0221ca19dc33b18912d060c4810b0dcd26463be878b0f1e0554333433b86760dd66948815195d0cee1ba8061013e0cec19e89909327063421c49919426121450c82c3140232bc4c88995061a10e4296818d1bb90dd65008a19142627544398caf10ea21b41ba8993132a0c4440d830d0a5a37845a082bd056236cc3b74b419bbe2e8c5a18b410aea15cc24284eb035236cc1314de18f161e3c0aa8dbc9bbf1f2c3a48db30315371e35486d5189936f63be878b0cd136de47384389b6703fc085800e9b4722a46fe4d9f861a32ba6cdc52b0ae5355610f82989977248c6574c4b8d022862624c345084e0d22623c42908660d0a622cc350695310e2ec86689883278c48589c0987f23fc0038d5517b92fde5fb8bf9184930ee5898cba9873003c1858344986f20944a24c33980e2c3c2054c318396371c2054c2f85c62a8e1868342918b1ba437a86aa8d8f10dc36381b29107127c2cb853f0929189662088c518710dd61ba8625110527264e48c4a9397312c6238c3b139630c2524cc2f1546310a49ace3b18851236623848d18751f1e6228c431c663122331cc3f0cc63102054cc45186e02a4621456b8f8e292214bcc451bc6310a0f0cc390ad6078449a82971865340e6228d031871124e6178493188d33ce6238c331b3630ea61ecc33188607846238da3187530d661e8cf31869364e61d8c351892367c6194c2d986230ec6c98c32851b30c461b8c2d051a3112665cc411c3630f2231cc41199631120b8c1710c4a118c62148579882189442b48af989622bc62249cd9896310c62289cd18650a4e0f082931865164e2c98c328aaf30d42ab8c3694a730e461d8a53186d12be2578c368a0730ec2818c369b3b381c61a4d95988a30dc6ef8c409b23311461b8c351bc23102472cc4b188a239461b43d39866310c6d98c4a873330e41ba83d2820b311461b810518690c766228c37063a0e622a8cc390aa230ca1e8cc3307a230b26bdcc3b1866364461a408f987a023c6174a4b86ea292c61a4d73986630fc7058c2c9ae330bc6ca8c3a811b30bc0468c349a4334846174d6f987e38746204c8b987e322c62145eb863a17ac0f08dbc9ad330fc6218e0d18790c2661b8c39061230d2634cc691889359e6208c4b187235bc61944b7985a12dc61a4cef985a33bc6174d619866359c618476f985a30d43b78c3284cf312c49a8c2f04ce30ca6a9cc2d186635cc62040ab985e02ac6164d3f988e30fc61e8d71188134ee0f08d68993f310461a8c2d193e30e2544cc33187a30d461f8c451512310269acc41185a35846194d31987634c4616475d987e1d7462446e7985a1b9c6194d19988e312c61f8d19188926266228c491312311a66eccdd1885346e6228c4b1a363102437cc4510de30fa68bcc451a7630b267dcc3b19f6312a660cc31198230ea4bbcc4b12ee34fc6214d0f92ee310c6a98c4a9927312c6498c38916731144598c369177311462588bb1881341669a8c30931f263c6234ce39a2e30b2667cc3919c630b2637cc2d1a1e30ca0d0c7c7034103de3e380f6918f231c62048cb9882232c61c48c99896232461c48b5988a22d462548b9988a22e461c49699af63102460cc411182312a461cc391186312a4a4cc6f188922c662088b1188924b66248969189506be0d78c30925324b462549279252311a491cc4b1246311a110cc31044230ca111cc31044630ca481c949188d24064818c488a23311c4808c4885130a246194287850e30ca1e5c3cb187114166238927189509966188511189108d661d8505186108b611a8265045908ce1328232834f30bc0d38c30835730bc0d58c30835330c40d48c2e835b06b461741cf985e073c61941d1985e0744619448f986a123c617465d8cba310232cc6591881176e2ed8c3c8baf30f42eb8c408bbf177c6204925924a311a4b5cc4b12d63122466cc4118722334625496d989625b4624455b9896156c619494d929a311a4a5c94b188d122e61d848b185d12866178c3b094230d2248cc47092230d224ecc47093a30d224bcc2f092e30ea24dcc2f093630d2253cc47186a129c61741fb83f630ba24ccc47093230ea0fbc1f7185d07fe0ff8c2e894b311c61784a51875141e6248507187532766188ccf189114366248c310a1a30ea280cc490a0230c227dcc3109f630ea380cc3d188e1c0461742e7986e0b9c61a42eb85d630d21a1c34318690d161a28c3486830d0461a42e3986a0b8c61b42e5986e0b9461a4349869230d2174c2e91869122661d84891869125661a8495187531966238c651869027e617809f1859128e6238c35094630ea638cc4518e2312a639cc45189630b461a8c73189107560ea8c2e8bbb177461e45e38bc631023b3cc431896327461c408b987a022c6164087985e021c6164229845230ca10fcc31043e30ca328c6511881196e32d8c408cbf197c620414998720524616414f9872053c616415198820544616414b9882052c61641639882) (q (ReplayFast.packedGroup 6 0x1d1c51082ab0f1e1f2c3448b9907fa30542cb8c1309ae15ea252c2bb129a28842528ed30b2e165411a8cc108ba1bcc48389509da70a1c754886e9da3088c43b4ecf8e3a1ca412e49078fee241a6d0c28b091a34662cb8595046a33ea64dc6810dd115ee6d089868517103c27d8a7d099a127a143c2bb129a28843f187df110e15ec767828705161ba436a86db1936128c2468c2d0d1e044c1fe8187031634a42f5804b02de22da64dc6a5129a1f7c510898f120e08d464d428b85161a9c3af8b0d1d6a2542586c499091a13ec5ef428b918a1aac35d86bf0d82254424684fb04c61a3c0894287929a3b3c2bd8a2112961b6440c8927102e33042cb859107f20ff458688c50d5602bc35d86c104c609740838117099a08cc007828b050e017a586c6a70ebe346453e840f0ad22c32767c57b0fbe288425287010dda1bcc355875f1d6a25444938cc11937326c2cb4d19899a346275ac907086e103c206823504ba164468cc569044515ee3ef87e31442248c45a8ecf12e21aac2bd875f094a25444838437046a0974397872918f525c635486d51d9915ee76788b512461f7c51086ab1a521d7c2bd8eb518f608d424c87291da115ee3af8a210e4e25c43978d19091a15ec768cea712a13b3e49187df14421aec35f86c112a212642468eb509f6134c12e4ecd98f635f426789729ac717fc04c864099371a3c1fe4bdf8d561d7c1138a7d84be097401581b285772534510874b05760ff46b182b717be1f8c3ef88871ce234a44ed88b70f161f2c1fe8a21129a1f8c3ef88871ce21ffc27b8b99174630545a18aaf15ee304c5758a9f130e2614473895912aa29f423384a31936321c3f887e911ee03bc06f8337066201a417b8c7e99371f745d28bad18062e545ee8a3d1d9609340fa806919353b2e0c8819311f92f7e6b182b705760ff44a684f70e96288443780f51d9634a442687e50fce1fdc3fc88c50dd21c247678ecd173230545578af716c6304c12683830c5e06440c9835306a219bc3088cf916b6276c5f5898717be23f2766c3fd144234a43378cf913b61f2c3c7815519e60624469809701163b344a84ecf918a1c2437483fd144234a476789510cde33e44698411081a11747614ecf87fa28846948ecf0bfe0ff4337865d03113b3e24684b101ea0adc1fe84f70e96288404b808b001e3b340598ecf0cde33e44ed878f0f953b3e5cc8ba3182a2d0c5578af71656092c1268387070606440c7819306a624742d44ecd891a336c6798579098e1b9c1494ec9894628847644ecb8d0221ba764c34306961dcc208840d08b23b0e28c858e9c87008c0904ae3866e2bdc60a8ae29c8311bc19a4ded82a2179a495cc031255358e15d83fd129a288425285970b2a130c28c843114fa3b0c4374aa1980637b253ece4312a10aee15d868f0e010aee344886f057603a44a684f7144229f41a9838315ee305453b8d630cfa04c445b81791a5201ec1fc4a7d8d1221bc3ff82bb01d2253427b874b14422a841258d6302620834347867d0bae22dc69f8d290cc20fe43be807b1baa05e429b8a7d1c8225ea6d0c8e712a1358e3448b0d90de1a3c33e88b70bae34fc33087b711892a863ff82bb01d228845578ab3182a2f5c53b8afb070e0e0c33e8351116e34a41fc807b059e0b340bc87dd025a358a48ecb45169a300c5ca8ba5145a2c345b88aa115a21f74003840b0d46087416f8537123a3682763ca2f15013b16469854e9d871a043804ec1876a394e1a98e529d77056c333494d929a0ff44398ebb1d7f1a1437d49998f461aaa4a6ca21195e25344cc85969d7b06f414145478a82151a4ccc99909fa141c4a8892708253aee5108eb09d7314342cb4eb78efa1e3c4918c7a8a8f151c20947eb8fd60cda75aca21115e248c67d8d64929b28844a68eb190e63aa47584eb385ea0cba758c86d1a52118c33788729d5f177c3de866092df1e3c29e81310501253624684fd1442253465e875912de267a756cea9093d3aae16583869d531a241fe4ea784be097401586c69d4b12344a84ea396763a865fc8ae49d3f1ff42de4e9d97ae2c1a74dc1230752199c3be89be9d33018403e848f06913a5e43a87470a353a361c683671d193a06392866487830c2c1b383c1092a0d0c17182e708263a043f24e938a7e3a4a74ac6690cca1c943104e938a8a104a748cde71bde132c1b84e8f8e5e08ca746c49506853a2e1b3838b092a0d0204cc04b01313a2666686c10369373e6e781ca9d0f26e4742c9791281076e0ed805e9c130f347048dee9d07012c0074e8190220d2402684649cff0c3452984951cfb0d0c73dca5305c60e342098545079939e603f807b0e013756153817914ee29ec60a8bd7155e2afc126824b050606440c7820b1ba937e61408283047608340de81f50d4611ec6fc4e778aba0f5273ac1f3066a06dc17a805e9ce716145ee4e71940e39be62f88af1a5139b63c087ca9cd721b44574e698bfe1af42df4e6799f219a2319c6330bfd39964ab89849cc71f043344e618f82199a72fc52d0ae539762f187e49cb72e6472ccc1515ed395e63c87e49cab0b2406c8b39182a2bdc1c34e5386a2389a728ca131a51393e485882712892d0616282bd05622d040c54e4d8f4e2922725c2c5057a0b0c15880871b6602aa724c2090501387608b800e86770cec70e8a191c8f) (ReplayFast.packedGroup 6 0x6ec7008e3d12fe261458984e304722f2c7078bab0e3618143ee4c5587e6146c7628a111d2e283c3c789d505561f2c5d18b43158615ac587806106960e540c54b0f87e6219443887e511ba39fc05688750a363b145088a0f1d2e03dc4ea82ab0f1e1f2c5d18b43153e2e6460a8c13155e2c3c09d8137194a2e5458a8eea961f283c1f9886510e21f9446e8e7f0a7a275450882ab1d2e1e3c05687cb17462d0c54f8ac316162e6460a8c130ffe21d421e8281050638f4106820b041e06e40de8b0f1622383c6038beb12fe2b5c5768955060a0d8c1d646c38312061c08084b68ad70aac28481110b1a061c28e8123050208240d0c66f120d03de4ea82ab0f1e1f2c5d18b43153e2b0c06c80f708ce061c0c5812300c207d40d082810a7a24cc671815681ef0aac3c787cb173e2e845fe8b971842307c5d18b43153e2b0c5cc8c1518261ffc07b856b090e3b7c36180691c0628e451e8bcb172a2c4c5d68e3d0fba243c29d895513791b0e1e781f5032609041b5456b8f1e0aac3e58ba316862b0c54f80f701b22e6460a8c131cfe14f42b58061030a0d2c1a4812318aa0a0c14084b1037606f4361456b8a7a0aac3c787cb17462d0c54f8b99182a304c2b5813b1c0628e45e58b131dd738f42398ee9837607ca2b5c2ab0f962e8c5a18a9f15862e6460a8c130ad60a0421e81bd041a1b0e107823d1c1e261a07bc0d9055614242c6818703161474091806100960a0410480f704be09640fa80250d86121c00781b3019e0b8c66a4ee78bfe199433486bd0dd61c943554ee589420d22771c5dd0bfd38f671e84e309ea102a770cd9702c219a276fc83319553b1676f851b07e63b12516c1f3079e07d40dd81b9000e28b45188c03180e2a045f38921128223b447581a49b3b01ec6ce4edf8a363b763448a109d93206c6f7416d892a0c3452940ad9d9202b443288710fca146c5108edd094a05b445b431d83163354013831c9dbb02b428d83f314423b6e3378d948fd71fcc3f54ec9815a146c1f98a211d8b19cc6ca4ec38b2e16542a285029d7f104420685451d85076e6368a76815b076c05683e714422c9c75ac66f16192aa610e836515522e545784ead8d1219f46fcc86f19e722dc6944cdb8a8a3302593ce0d10dd2c3645f8d28929b01ec0bc492796862bfa48ec3831cb229da21ac79b0505076e51080ad07ce38344378d29117e05b633686fa815b2c9c056886f0ffe317c143894d14421bec37886ff197a1b943848757197e1f543be87a70f4614f40a088a9161a10d466d891d1d6a041c08b811312a205b400780af1032249c40b81da886b28841fc8d29102220544a884351495336e14f84f70102336c1678ba9070e11bc57a8af715f6308460a8bd715722a5c559828303ca09343a88df899b70a7c66d82cd1d5a3b542378c2115ea25ea66dc081053e0e1c57a8af715f22bec6108c1517f22f5c55c8ed5152e291c559843d031e008412685a11bf12c3623384a3161a020427b829f17523ab40c782cd03ea0e1c61ece59152d2ea6167883515c52c9e056886f18be0a1c51080d9123a03a41fe84a50316061c45b804b146b1bec3788cbd0eae1f543d3872502de190400585bc923b1dac3ea86fb0de232f439286b58e521416320825b006616f2056c6b5015a03b407a85048d6b0a1c37f45cb8d0a04c427b875300f605e453b8a7b14ea30545eb8c21155e2bdc5b18b2714a2092c1268499070e0e0c15d820b041e063c0c982cf06a6247471385a90c5e18445ad8beb175228d45ba87dd000e1a8c0dc85cb009102b614380ad1d7e0ff2056c0ad050e288466d894d1a52213444387df0fee1ad42bc8c3c8d6b33cc2ca8951131e3b12056c6b5050e25345108ebf07fa02b437d8ed91dae129442688870fbe1fec7644ed9831606240628121001205ba76bc5eb1c86061c22ec04b02dd02b64a682870d6a3afc1fe875314421bec76b84a5116e118c3fd8ec90bd6390c0c3815108ba00440564ed7850e253435a8ebf07fa1d4c0c58189018a0484008802d08b92b8e571838688bb048c14386fb07fa253427b8a21094a222c45b8cf908c63b2429e87e70fee0204372845d08ce3ab442a8c2116023b0676083b290ab0a7c5568a9510aa092a756c29f1daa3ab4469cc2115e911762ca895108ba234a76acab916020a041d983b504163b4e1a98e269d5b02041c1835306a2389c1da8b01160e30845eb8ae1152a2afc19a843d105225ea754ccbd0eb636b63d387d49b431eb435546b58d6a14161fe85049b0f32f468cc75b19371e8c3ea46b5850e3afa282c287129a2884694884d110e1f7c3788cbd0eb636843ea88d50f4512961fe8d28803f1ad400f81a48933138421bc34f07050aee1658dac850f0a1c43782bb1442326c25284370932123427d850519f63ab24e5c4f31b0d15fe58a840a8a0b14142bf8541099a1a244e5866f09f6241c0c4818701fe36cc0288d1893971f0c38e89ca9a33347442b871f13971a9c1454907829605440078db30316009412c450589f63ab221bc43705760a1c4378c9b1442241c2828cc11d52165a483ca2111a6117475485948af729fc60e443785760a1c4378c9b0af6288468c894d1442237c4a889cb0fee1afc44386ab120e213c21b8ecf18f515ee143886f057628842bd8ea90b2e33cc660457b929a276c252828710de))) (q (ReplayFast.packedGroup 6 0x81c0bc8a7714f629e460a8bd717f22bdc6138abf173a2b94141831106f21f2a570c4d704bd0de63ee8bab17962ddc29e878f13ae1cdc3a18dc30d4626f40e4897d12f50c46167883307020ccc17a839f103a24244e042079dee275c3c781230a7a391415780e701ba0c443ee8e2717562eb45e58b95162628f40038ae10f962e645d18c151686304c5858ac3075a25bc1418379038a081a570c2af0e661cdc3a18ae09c8b0d4c4aa889f137e39141d94ae181ba039c07480d902461f747138bab175a2f2c5ca8b1316ee28f435180070072071c0b38283019a2ae455f825f18422f5c6608ae1160e10ec1d68377069e0cbc23e840a8623036477b853d02461e3c4eb88e9059e20cc18887cb17322e8c5cf8c1516862e846098b0b17fa25fc4c3893d134e0de41d94311906623a43c789d70e661cdc3a183110fea16643208f058bfe185c04743118a7a2ecc5db8bb517f22d0c5eb8abd15d62fec1418337066624f423882f9121a373a187c4a1014a3bec1a585ff061e0c4437585b103be0bcc2198ccc9def058c0ae800f011e340e2d885fe815f340c77b80af0ce633e2057cd030d0a02ba77fc6d50d5a1c1a057cd030ce602ba519c90b12890a2e3ee85d114662e9a057cef7015e118c45b8b0d0ff21fec145806100f628942ff83450912176418d428b81ee02bc77f8ef7161a14f409884630ff621b43f3888b1a0603b4153817914ee29ec53a8c1517ae30845578af718262a6c580849907660ed41a9828b057636ac17d8d7685170bd405689d7161a03dc1a18467092a0f3c782828b0ea613dc718824b130a261c1078e010602383a145cc770dde1d6c1454f05900a1f7441f8ba518062eea781c2fb05ee35da6d3c53d1152369c7134cdb8b2e336c2ca4f018cca379c6b585d90a8b151418c4eff815e3ab2681c0af10de340c6384ef98a9a0f326f9c76b0faa19e43d74b4b97962d2a681c0af1d5a21bc3ff8c5f10e60a9c07b80ad1dee222c68188b7102a204c098879d1df213dc0748eff0cf237ca77fc94d14ee29d460a8c2115ee2c0477ecdab12f537ce07484f70a7a04c44eb82a71df601840bc8a7714f629d460a8bd718422bdc6138abf160212644e089bf05060ed46ea890d089a1c3c0dc83050ea237ca77dc5ff068a31242d882f29df31e7429e813113ae0a9c3b587d50daa1f1435387250e521c1c62a80d90c7a041c2ff8061186a05e42438a7b14ea2f5c6108c2715362afc58089bf03ea0f3c140843d076602fc6934c5584b619040198c549def02bc6944ef584b6098c32084fb0c2e08ca1ccccc109f615141cc4e038cca37bc6f386171c0502be5088689015d3bce00386070d453bc63f187df110d02be5078a110f1e02b446e8a1b13aa0a9c07b886f0ffe02bc27b80e90e961f2c5cc8ba3172e30545a18c21155e304c5958b81049609344c389850416083c0c7819311d225547008e350fba06f45d58bad0da62f2c5ca8b13147a38f400384730a76011c22740af815e1a3c33e8eec9ddf251419a85c11b1f24246c74eed8bae17fc31885ad1dd71984762c6d50e0902be33e80ae9cff261c4c288e9194b23ac70040af9cfe02bc2eb8e970132012c053800b0b62009476287710c6a1d7c65286aa9d8b358c131825b0c2613ec1194e978cca19a430986d50f8539fe3478da09c0714fc1b84da1813a30d42eb81070c2e199433080cd18aa1dc43af8d0698ab097c320825b046a30962d681b2961f1e9c6d043738faa0dcc3bd40f787e63b1407b84f916c6146c43288710cda1f942318b0e89f3062427c818a96c7022c04b86e7001e04040c34b0f82aa04140c3810d001e178c74a46c38ede1b0c27cc10d0dcd0efe0828cef03122d8c0c5433f821a003a082c1010296061a07bc51b07e6041407b8d95067e19b437e439796f21a8a19fc66f0a35041607b83f3020a23920bdc7af0cd1041676280ad07e621d428d886501ee04140bd83bf116614f4265849f09ae0e5c19f44cb88a212ac2078568877f21d428d88651d8a03dc082817b015a0fcc2cb85951d86135c1cb851d067f062c19f818686e71aa4383433f8096018414f8753090e34a46ca888b0f3a05bc33780b30bd61bbc384831d03e60f3c0fa81b9198d0c764eb8a97153230545fc8c13184a261c6e988eb1b8905ee1f985090222165c24f8187063a132c1df80cf06e5041607b8ec510ca21c43f2851b07e636440828815161e125427c86c3093e132c0bd818b072a0d120bdc33f02f63352587ca250cda028a07bcec50a360fcc50880f71a4231522b5c66f02a103de5078a110f1e3a5c4ea8ec510ca21c43f287ff0a3621d41f980ad05561f2c5cc8ba3173e30545a18ba1171a304c5618a9f17fa03dc23385870ad62c3c76f860500c231560c4818b0cde04045b1c10d02a2003a587c3f31d8a283c508878f0556275474b87cb17462d0c5618a9f01ee161c2b5886510e21f94587806103160e54080810d068a0c44007456b88ce04440c5818700c2048c0fa818d04c609643918209019a0a0425b82330a7a0d9c18e40f7815a0fcc43a851b10ca21c43f28ec51422283c46e8e9701ee2754155878f0f962e7c5d08bfd17462d0c54f8ac3173230546098b8d16c61ffc2b58c55090e3b7c3028061010219bc2eb85ff0b321af431787050c02329636a86608c0b0f3c0fa81f30326) (q (ReplayFast.packedGroup 6 0x92c1e781f3128e083410781bb1c1d3c4e4eb8985130e255c4aa8e35128a2ffc5a18a9f079e07cc0dd8e129e031d4c4eb829f090e20cc4138d2911163c0460e8c111686308455b8a9f183e092c12681f3032609b46e24f018ea6275c14f8985130e255447587dd1c022eac1e78bcb063a2c4c29d8e3c93a322fc780432793ae0a7c243878f064e1f2c485882713a1332605780970116003c05980ad0146121c2168061036a03dc0c381231266052c29e88a90f3a132c26b8f2301ea0a7c7898caf0a0e13f44ce87ff082610ec4bd8af515ee2be457d8c21182a2fe45eb8ab916022d9454b8a4715660a0c1da83b3079e06e41a98ef30c9619bc313824d19921bba791c0ad085a02bc05180971266022c007814b01ee06d4302c6051e273bc473fc6c51a51384e4eb8e129c9f275c60e8c11168630845758c1f066e0b3c6e246c5909a2352265c4cb0b2d181675c850d0997132c24f442d836a02bc05689d51422286c100c2ab0e8e1e3c3e58b99182a2e346098ba316862b0c54f8b971842307c5cf8ba117fa1a0403080a30116025c243800f1dbe07cc0fa83cf037608040c38db31c9e1812100c0b3024605240a5853d11520a046e289bf0326349a0dac86f036a0c3a0f2c597040209620dac0af03ca3c84789886f0ffe317c43980f7015a275c29e8f2314221b140c4818b0246036431f8113021e040c3ea84f7001e1df43218a4902a2014c02a8709115210b441e8e45036a119c6d38c211602307c6d589c112f638d457b8c1517ea251a6d3caf517e625ec57fc90f128906d62cb8ccd085e06d2362cf210a7a275c04f809319de20f40598103030e048c0a580d111521e7472286c509ee3c9c3998c8b1cfe1b2460e8c1918222d0c5eb8c2115fe2c2c5da8c1f1b560ecc6d483b5137e25ec17c895701de0ddc70780071b4e1fd451c859f17962b7a793c6410c8616f2362c76b0d893c8e05781e51e4214f4056887313ae3c4c07b878f1e4606240c580d90226043c08184f7054a1d2c00787cb02a22e645cb88a9182a30845578c13183e092c4c389851382083c4aa8e349e4b307c4e04f2399de040c0c3867502953c8678e810f020624cc78fccef03113c760c58187029233ba789c86f0142062c78e810f0206177400741e590de07941874d81859200da252c6130caa3b3210acc8b0c81079605780ad10e621bc3ff821501ee13dc1938a11053e275c789853d094a222c45b879d02823c7c78b87330c7e322c73f818b030e1b2460e8c1118260184025816f1686308460a80b3156e2b0c54f8c1f17ea10f41408283041a083c0dc8e0f1b0209340c981e51b8a20c44a34d8181de085c00381f5147211fc6c04f1f902635a478e808b012e003c081818701a21f3478c4f1d83163c6e31e85fe9e33022c04b85fd001e040c320490781463bea10acf1318be02bc089818b030e0854508876b0faa1b1437785fb0bfa1c946b14215815e044c0c581870096048c03080ad10e6275c789853d18be21bc155878f042a028c04b8f19090e003c44580b301a2033462a87330ee21d7c3e586ab17462e5c3648b4318422c2c5618a9f183e36ac14081f51a4e26fa10ac78f0556044c0c581870096048c03089d70a7a1b1439987710ebe1f2c3558b9917461b2460a8b4318262b0c54f843d0502082433a814b120e12dc00784d7090e00444c3821503e91b1602586c502de003c012802904b619043968ef48d8b034406686410a0a1b1412d4f198096048c0898097001e052c06880cd1152315439987710ebe1f2c3558ba30bb61b645a1881d1616315a789c86f11723c4c5078d289e2703dc057886f117202b443987ff1e2613dc1938a1109493c5e3ea86d50e0e3c5635387c4864f275c14f878f0e961f2c5cc8ba3172e2e7c60a8b4318422e846098a9f16562e045fe8987130a23a4475895712aa38046e187dd037a2e945d586d318062f2c5dd8b131c7a11cc29d83cf128a113c19385ef107d3c4e08983990316061c0a48933096e009413182590ebe08cc20784110a7e12ac2c64ef3851617445a78b55180e2e545188add000e0c140c785a3059a00826c1cd8315a52c565898b1517962e5451c8b791de53c4657b8a9b1e1f3ba44bd4f0d95320a0a785c30d06860d2452582e91c113bae3b886351dd53c1e39b87431e0d3c260de83cf04fa2a6654c8bf915793c1e3518b7316ee301c5e58b4f1472173400381b9009207cc5288c211529336e66d8d710a7e13ec24f4ead8faa1e945244e7f93ae322c3b586c909ee39fa1e2c343078a1652187ca0f18e102be1878679015d10b62508343149610b42cb40af9e0e02bc75686fc9e0f0c3c33e8a1096b3300c5ac44c5898a0dc277bcd1914910c3e1878685061e21bc45b8d290d1e284276ec15d001d0c3e1878a0f11750c3e057830f08c6317c34486fc95cb34340e3899a861f0c3c76e8d28861f02bc07b80ad10e621bc62f8d2913ae1ffc2eb8a111d2e0abc3c781231dee14f41878e45040e018403880650bfe1bdc37585990c7618f431886ab0cc21ca40bb831106f21f745d68b95147a001c059835102ce0e0c02a8af515ee20746108c1512122c0460f8b9917ea26f41d687cb12f20c8e1918327127d0de647482cf10660e1c3fa8af917f22eca188c4d709ee097a103c9d70f1e175c74b81231dee14f472282af0ffe) (ReplayFast.packedGroup 6 0x122e26f8436878b0b2c19b4373837a1e2414142f385e60d12193c45104be098c2668429082508160038dd71811080636b85fe83cb141c27e8412834302bc10280f7036a08040d08a0f03ca0c9c32f8cc0867b19843da86aa864f165c24f849719f508160da80af0342283c10083c5014107962458372834306d405780f7034207941028caf064e0cf470d44cb9b8625121e3c7d50f4629221e1cd29102617fa193c205195e07940da8201015e37f4050420583ca06d407b81a1040202bc0568ef1040a06240c580c5024200240168327078634a442688870fce19b4445883d024613dc3a989d702ae14f426584671ae212c43408a490e12328c47583c70f36383c4878dab128a36e458043c793ae39141e343c3894215e41e14327815e08140c580f7036a062406281a1024200bc0168009015a3bc41008327099e1bac2b5c5e90bfd133e0c58189018a0484008812309ee1d4c4eb80f502ae1bf429e878f054a1604105820f0f962e645d18c1516862abc57b8c131586093415d8987050623ac572432789423112102c1b5040202bc050866d01ee07941008d29034222fc10284ca83cb06d407b81a101ea080405780ad13aa284450d878f0e8e0a9427b8d210312062c0628121002200bc3e58b99172e30546108aaf18262e04126824b1ba6261c4c2820b041e23b44758955133634346e181c70da617042e285fe834308040da80af015a0c9c2b5886d1d7214346b8849f099a133c0f2818910aa06843b64855933e241412e41e5810e36cc0f2456b84020c9c66d80f7015e06d4778856b0312062c6d98e7f02a115ae0438cef1b6627440c34327840206d40578a11063b34840c4818b0ad636ca100c0af040203dc0da8327063a283c32fcc931db222ea302c24d0506078c519458795f609721e4c7d507771e94377432784020c7450780af0312062c6d9805702a206d469488af0ff219b42ff431d815e08040c4818b036a03dc1dd8587063a32bc193833d9db233ca193c31d195e0804057818903160eec706431d815e08040c580f7036a06240628587024200bc19e83bb015a3bc43a984f70a320c9c694884d0792235432f865d0faa0c742ff4587815a0cf410080af0312062c1dd81b501ee36cc0a7860502a10f1e4eb8dc31b8a2fdc4a2437580ea0b34571433d840202bc0c4818b077603140da80f7067a048401683c706ea0d121e3c0af0402062c07b81b50312031419e8121005a00241dd8ef1078d0f0e2ca83c30681160612582811a962ab22bcc5950682116418d442d98423c921e3cd2919120d14244831b078d0cf610080af0312062c19e80f6877706d405780f7015a27545088a1b05561e3c3a387cb173230545578c13077615ac6d984f7064d0eee77889d5018a036419e84f70242092c4c28009005a08244a983450696114c2c08587092a0c6c1dd84d4867b36cc0858055068a31243fd82f2840308045078e330402283c0da80af01ee02b4649833d085a146428e85791dae22ea2bcc48709ee1d4c07a80610116025c00780b311760504694888b115e1f9c2bc885518422c041da83b305f60bdc1a7897b187a28ca28cc49f0b2a109428c8411095515e627b829f0af207d4519818f0932234c76a4579853e2a5c54a8c1518422abc76a8549831e0932216c1b50402283c05783c501450cf60da8201141e0cf41e2cd290cda33e21b9c5490b290cf60da8201141e02bc04580971b66003c0c3814b019a19bc19e8cc1046a15242ca845706e61be43ad8d0f0d550dce12b825a867b165c24f8259085233ea12bc6c1036508060da8201195e22e42168dfc840322e42168061036a02bc07b80ad040203d427b868104ae17ac7918e431a52061c32f87d5063b1aec1b94257836a03dc778842d015e12dc12b818701920c74694884d0d8a221c3fd8883078a0cf42bc83ca8997165c2ca84c30ad2103428c431d815e12dc05681b500c210b445c80f71de208043a98257030e032c059808909ee2c3429e8d291116118c3fd84cb08ce12542588a33063a1df468e86d70bcd28ce14f81f303ea06ec0dc8191031e31fa265c5970b2a0d0c22c84c30ad1095e4e88148840306d445c842d15720804575866d015a03dc694888b01b220f424389d7161a118c29e84cb0fce135c12b87d50efa1ea438386ad1b8a307c6108bf31466369a575c8b90d0206d2100c8b9157217ac05689d7085a01840da80af01ee061c0258201001e0044012866d030e048c41e848713ae055c29e84cb09ae330427d843b16ca1ccc37c87070d9234ac7098c1d18262d0c60a8aeb16162fd419a83b31dbe394a5b2c25b15f71f543948232957303dc0da8ef1085a02bc25b809501fe061c49989d19cfe052a45cc42d00c206d405780f7015a028c0458097090e003c0598cc901b236cc14f89d1195e1ffc694888b116e22e43ce81410a7a132c26b850709fa104c21d897b15ea2bdc57c8afb184230545fc8bd715722c045b28a97148e2acc1418da9076a0ecc1e781b906a63bcc3258627049a06440c9818f162b2c5420549d1815e025c045800f199203240658db3018a0364051842d00c206d407b80ad1de213dc79189d10a7a34a44458e4f0efa3c062fd8d1c9c9f13dc3a989d7053e121c7808e311c9e3c4a791c75313ae0a7c243879d1e023c4c60e8c131686305455b8a9f17ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc41d580e909ee1d2c1d0854f0f8236c43348953024626142bd894c87431d2c27b80e9090e0b044f683a08757272c34787710ffe3bb44bc83ab0a9e1f046d887eb0cc2184c4b947eb89a613ec12f43ab92f2121c16083ab12f2121c16089ed0fd51dc634785d6840f081c43788b70342129625286350c761a3c2eb86650bfe056c047475f8ee21d7c35544a58d1e175c55784a50cca18f46b14ac38bc6199255cce0f128d2abe2eb84a50cca19040ad816114f716c400749cb8c6a1f363b8875f1d5e1aaa3bcc26304be069c10f800e8627056c007420781ee272c103886f116e218c43981a1015a34a4507868f0bae0c4c31a8eeb0cc21edc35d87788627121c16087ff13da175c18984f70e961f341d0c3a1024605e453b8a7b182a2f5c5578af718262a6c5fd824d12f626140f98edf032628f60e18e00874327b43348dbd0f6e1ef43e586ab17321ab460a83a115ee28e6487897a8f9b152c0b28d6b1b7a0d343e58e5b07050c4e77685d712f2121c16087ff06260eae1d5817914ee29ec60a8bd715ee2a6c3e681f5031a098a4bcc639013219923e6c4d7198210ec4bd43ab93da048c3348dbd0cca1edc3de86010c721aac35686c104c6135c660843b12f62bd457b8c21182a2efc60f8b9917ea1f343e58edf0e6e370c7438941075625e44de431382ca0c4c31c8664939702b443788b703421a3c4e549d18c72199a4e5ceed0bae30d40ad88878c2e1992103c86f116e34a407b886f116e218c43981a1015a283c103868f110d241611186130a090c4e2a581651d920c4a443c48701d2036416087ff13da3bb42eb8eeb06261fae0ba88870fd62f5c54d8b9d183207cc0fa87cb0d9e063413184d7198210ec70947eb890e03a406e80e701b224140b080a70b6200946b182630c02330421d87ea920b036433286690c02184c3de87eb0d5610ec3608cc104c5221e06c80e901ce03747758175090e0b044f687430e6e1f244828161014e16c40128d6304c618044434905890e036433286690c02184c3de86ab0d82098c443c4d7198210ec443890d0fd62f5c6138a9b17f63a1c0f98edf113e07046e547eb95ce2c1c5e187cd0fd61f747138bab065e2f2c1bb82cb16260eb4299840a8fd72ed457388e910660b3c3f587f4910f121c3518b7916ee2dc45ca8bcb18062eb451c8a81000e0be44438bd715362fec0fa8edf034a38044768c191301221e5738b07066a0cbc3f683770fba227c1d847cd86a6227c6dd449791da26021ccc8ed12810c4e2a581650732380c2c68263062610a4255420781d21a3c6d08eec8343125c44381a107fa081c47187cd0ce6234e1e388b98eb229223e6c497110e06841fe80f7040e238c46f8ef10ce60f1c37e8a4919721f3438f86670cc2015c2f3488783420ff434482068cbf0e7c19845cb85ee0cd2103c4970342238c1fe82070b0f15e433c86fc8af30f1c194ccb919150c463d589291d99081e4378873092e06841fe83e707f2237c07b80ad0af2081c33e806500e201fc03089ed055e1ffc09885d7094a17fc33086f70dd6166431d863d0efa1aac38487290f6a14f472283110f962e645d18b9f182a2d0c5d08af715862ff44b78587000e28e451e8bcb172a2c4c5d683291dbe1f722c3c35104160c8e5708382862327b4722874b0e86097c1888cc106f210ec3ee8dc312f62eb457a8af7172a308460a8a3d1602307c5fa8007137a0d444bc8323075915e60d083fd02ee081a194c47d065211c420584e118cd081e24b80f703420ff4056887310de0fe446f867d0d1e175c10384a51a3619843da86f70d5512963188f04867b18c468d833c892f06841fe83e70262238c1fc80f7015a01ec24382a7092e129443980ed129a29dc53d8c1517ae2bdc54d8abf079e15e424581f303ea28cc0dd81b90322064c0c78351162a38a22bcc2a7026214343b687d503ea1df436a818d04ba098c7678209018e1aac14085870d7e14f44b6899e894b125c0d083fd054e0fe41f388e301ee129407685790ce6172a2bcc6850ce6141e68c86ee894b125c0d083fd054e02b41fc848700f60f9c09888e301ee21bc3ff84a5129a29dc53d8c1517ae2bdc54d850709ee3c3a283c2a70262253453d8bd7157e2a6c53b8c1515ee121c03d876b0faa07cc0fa877d037606344bd84d704ba3b3c10486ef050214f46f944a581b203a43b587d5094a19e437787290e4a3152252c6d50ed61e8c35586c10d7a3bd224bc1a107fa391c05681a107fa0a9c1fc848700f60f9c09880f70cfa125c07484f7129a172c53b8a7b10de30545eb87ff1e21125e05681a107f20ff41f3813113da19f4153848700f6238c46f80f70d1221bc4318507092e15e44a68a7714f630545eb8af715362e745fd8499079e07cc3e581bb0efa1e0c3478e0f0bae25043308e67121212922bcc6890cfa039c06e886f0ffe27b4153848700f6125c3478eed0bae15e43e5877d0cc2399c30b804b02cd15e65d18b9f16862e8454f8bfd1459141e3ff82a7090e01ec09887430e6e141c4a68a7714f630545eb8af7153612641e781f30d4606ec5bc89cb12f5141e34480d901ce037433e87330ffe0a9c243807b02621f2434785070d923c241048c5504b6184c36086aa8a0f1cdc3a186a31e0e2ddc17c82c6899f0f3c6fd81f2892f1a3c77685d71d2e012c0b3800b014d) (q (ReplayFast.packedGroup 6 0x259c4c24d0f8c7e1ccc63a8e7110e621bc31a88b50622343c63886750ffe344c0ab8c9f061a199c04a8d17938e3822689c2b109da27bc6cd8b39167e396468f8d45130e1f2c47488ed11d61df43c187890cce1a8c56f896115a628ec00882df06a60dfa687c6751a1d0c4643788b510e628341888c8a9a1f120c41e84ed13de0ac46fa8b39166e2cec59f8d1f14da273c6a28985128a1f2c4a989090efa1e0c3c489d30cce1474091896102ae00445e4c4ed09063b7c4a289471d8223ac4558bc915bd22ae40388ab19c7210c4c24cdb810207cc19a844905f6248266cc18b030e052425b4cd1833e333e15184eb1b353326166833698eb283c7374c7393423ab229fcb5f15e112be29f84ae962b29045b0860e8b932e242e48b8691072c5444184890a05314e75687d50f561af43834c218faa1c9465e4bc380962f0a60ac89711223242603c009001a0472602c009001a04740a880890311300e0878103001d2fe64bd892717b5230646388c10fc92fbe1cb8bef123d2fae1c0837f01be137c63f4be985020a0c105820d037631fa5ebc3b5066a3a845824bb3859e2eca4b0c1510296003a359cc83148232444b086a28b571acc2d54b958cc219a430b8c351729249649287bb18f52f2e416882114752f163d186131a392f0e014800e9783061c0c5815102962ee604b800e976f061c0c5814b096d2ed64f588e91767236c5bd8bd283b703940c7817903b609323fec34b06921ff463a4bb1801e1f9436d881500bd2ebe29a8b1f841a2c7a4bfc57f1afe0e5c51d873f12ae23a44bf4b1f89c6256458f4ba7921a2512169c39715be324416982c682331ea46454109821204640074ba5806a3a7a5cac6510caa2e5462985fe8def1bdc37586aa972b01542ec8b95174316bc2ff4b958c2618543f285ff103a16b436c86aa972712dc007883b012d2e360b18def00ba19a21e0c3d9078126265008988966b121463943118fc60c420b8c9eb02e11d9e343876694c32cd45304a8b966a2a2a569cb3515a52bce59a8af2872f2e541cb4b8b972a2e4a5b7cb9516dd2d7e5ca8b5e96ab2e545aa4b4d972a2d32539cb9514e529be5ca8a6e95272e545494b6d97962db25aecbcb16b92d4e5e58b52959f2f2c5674a5f9796297a577cbcb15dd2b6e5e58ada97132fac6cc4b2597d62c92205cbeb08152e1e5f58d12970b2fac5f44b5197d62d425a4cbeb16912b365f58acc95b32fac56c4b75980e2dd2591cc071645001e603800696e7301c6024b47980e2d1a565cc0715952a0e6038a829687300c5b94ad598062b52227cb43089d108e5a18422956f2d0c55b46d397421b4a594cba11651030e5d080c280932e840244ab597422ad25c1cbd717052dfe5eb8b7e94b32f5c52c4a5197ae29425bdcbf916f52cb65fc8b2c96332fe458c4a6397f2298a523cbf9148d00865fc80209097305442547f5982a1fd238dcc150e351ae660a86b8964330545904a67982a299a52bcc1514ad203e610880e966730845994b2b98422caa58ecc2116392c466108b1094ab308452a4a31984228c2425cbc110952e0e5e1884a97032f14425480f9772203a3facbb10fe92dfe5da87f496fb2edc3fa4b7b97661fd23eecbaf0fb92dd65d387dc96e72e943ee471b971a1c6a599cb8b0e351b4e5c386d296632e143694b2f97121b4a596cb830da52cae5c086d28d732df435c4b2996fe1ae2351cb7b0d452c965ba86a296472dcc35144c196621302590cb2f09812c7e59984c0963b2cb4260444f9656113a58dcb29089d2c66592844e96232c842274a699646113a211cb1f0845299e58d842294cb2c642114a63963a108a205cb110815030e53480c294b3299c0614a5794ca030a52aca630185012652c804894a3295c0244a4794aa0122518ca51009100865238020800f28c40034cbf8156040467784f8996b14f465a40b193ba02c21d2c3a51d3532de1598e16996712146ee4c018552300264ac7df1e150f0642c83c090cf27fc4334989890a2622639c07d1bc90c46354831097bf103c5ef4c6f87123a324bbc6a912ed318e4548e3698ab0f5c73d417193aa05c261eccb702a50dce155837296c72d8c27c416d87ae05b2617c3d7185d307e3438eb492e30fa4593496f8db225c2157c2af12dd304e03f8e98977f281c45d4bad8f1e31ba3b3c8d70ecd2eae1568e20973f04cc68b4b9d8a5a333a5bcc1311a8513fe15184fe96ef0ac46c64b718a6232ca5b2c48318c52d0650e88d291070f7c44146c387da1b0a58ac3d91d852c4e50388e49617285466c4b07822634d2580c1651acd294e1ec8a5295f7282465f4af794063342459ccc511652bae5008c7295cf03fc6b04ae19c962d0254fc01d1c711fae3708d3a861f152c6b5420795c2068410383fd1ae62b943f5886f0ffe21cc07b80ad09ee2a7c1874ae58156040c6774a9f8f161d2c4f682b7192a2e645d18c151686304c54f8985130e255447488eb0fba38045d58bcb162638f423981c303e52b860d0820707fa1fac089818719c61b9a4e5c25b0c82088c62747eb9ae621bc0aa88b7030e043c08189790bc6003a103c67d040d1dc639389728af7063412d44a585960dfa160c15f001d081e431886f10e6068407b80ad116e081c1f383f911c60b0425243ab8c7a25e42ff4107820e38721d0c1ab0d550b063ff89ed0582) (ReplayFast.packedGroup 6 0x241e4838b27087a28ac4394e4f9b86211c1c14e4b8316373e0c38cf3812e24ca4b8c0a10315241e0d08971087a22a40a08ae10a7a27843c7807710e6146c4378c5f145613b43ff8d290ae6204c40a8b39166e2cec4838e591a3e352c5368d2d090636ac5bb8283076636a46d189c112f61c643688e0f042e0ddc7098a630e861b724b8c23b0879170e2d88960847721cc43781b5945633ca03bc1b500ee08ec50f89708477068403b843d0476044c0878115180624cc2758e870b8638dc11d4b1d86ae2c7211dc51b036a01dc78e843d0476373c27585c390e61e7415189e30a5e12142b88b39166e2cec68f8d4b158a170c71c8e8d0d46392c09cc1391bb3082c140423b8a3601dc0ab818500c206d472784851b9e0a8c21e89e30a5e13ac2b88b3b158a391c151848513c614bc275857116762b140fa819303e606ec70e83cf1672347c59b88731d1a384c1cb84cf047615fc4ac83551639373e3b58cd91e42062c0c385eb178624cc0ab8641004a218c3118a358e5a096a03bc1a1036a01dc50f8a350226045437f8dcf087928d60da80771469373e6fc88a91b7705043ce8b7f89d60a8c29e887310de277427f87ff16722cdc6368e591a3e352c6968e3d1d1a0a0c4e081b90da206ec48f8bef17ce064c3a8800701de093251aca1f1bf2062c0c3804b18be28d2302c76b0b7b1f543d18cbc80ef01dc0d045818b0208341058b39166e2cec6368d4b158a18122d0c7d50c6e347203bc1b500ee0a8c15481130ed6062c0c38cef012603443208c5f0d7a16f203bc43d1b7622a40a0879d13c614f403b80d90226045460184eb199e00e459c8b37167a39646a58a6d1a5a0a0414183b31b520ed46d18c4113821c6410586d106a611246ec8dcf03962a3c0038b750b4220c416c8c8716fd37664f18ccf16762b142428e531c8e08144b240779b7606d421e851b115205044f1853d00ee062c030809f107a120c68c8b37167629b47508337059a0b3c7604077915205043ce89e30a7a12142ba8b371676352c5368d2d158a0a0414183b31b520ed46d18c410e3206e40dd835100ee391c5198c8301022b74182407793c612142ba8b371a960a04104876b1bb2096c03b8e7b831a32ca6ddce4f055236ea727ce4f021e300c4b08e869b7736ec28d4697890a278c27785711676273c4a3894511d623a44858dc9113e1a5a6ddce371b75394e4f18ccf167231b42758e051cfd17be2f783ce9b7721cc21e8e4f1b7639ec729469799222dbc34b4e5393c614f4242857516762b1472384eb139e2ce468f8e59033e38e471e8e8d1ca6133c0de890d174e17be2f78b2e9d1b1cfc7324dbb836a393c3b58dbb03162edc0c386550bd62f0c3204e7b8a3638dc73d4e87810e062273fc9e31ca530de1cb8dc3186e324271bc86f116e38da73dc8730efa36ec21e89e31c9e1e543cd8e529cb7251c71a89449ca7333c59d8ac51672347c72c84eb1c7238f472586a29c9f062c0c3809312c1392e2428e47148201ac2674e47831e01dc0fa4e3d86a2037c1c14e3991d61d444c34dbb887a278c0da81130ed6062c5db81870faa346459d8ea1139e21bc46e8dba836b06d40d04e298416331a2e1c1bd0b86243459641b590e606d40898115087a38a433a88bf1c6f2b0c4374e298e9627a4152878f1a8e333a710c919138138364df8e0d12aa28ea70ec47f1c2f06440fa4e0d938226fc3d8890f12b2064c6bf847f03e906d60da81868f87177c2de86a70f85382624085749a1f0024005816e836b10f4439851b036a19d4570852f09da2774091878f029625840ab80111b362ce459b8b3f1cb2352c6a28b77116a343c701ccef0315343e141837303721f2c16387430e6e2b7a45ac351016e0e0a21ec8b51bfa10f2621ccf90f82310a21ec8b51cde283421e80ab1ce2343c4378863030e176e3738155028e16c404b86410bfe176c311443d916a10f46fecc03011621bc31e8ee2887b146c21e81869b33120c439886f09da37d43ff8b391676396456289cf03ea28b400c8c75859a0e1a21ecd990f1a048c63a8ae1116a39c4439886f09da1ffc0c580610146028404b84831bea24cc59c8b37167614ac72c8d4b158a0a0421e81f5042e25ea2edc5db1bf71a9c3824de58a560dcc56f8a3b06a622841d942f398920bca5dec48509da27ec2958d9b16722cdc59d8b3f1a3e352c53689cf1a8a0dcc14082831b8a1c440dd874316462ef45f38921128a25043f4883e9b332f0445acd0f1bca366443788b51bf619d45614dfb9bca061c33a81549bcb21bc45a8dfb0cea21bc45a8ac31bca37ee5068d28958718e40878c0312c22b0a6f2c86f116a146c4398d0f18ea39c46f281869be716e43554de593de13b457081571b362cec4e78ea11b76062a6eec1bb1baf06940f74cdb907a336c4a24dc5930a261c3e588eb11d21e0c3c48adf1476210c42383b29b77052c0308bc3096e190441e84830ca236e619a8d8f128936865458bf09b3328346c6c7b30fa9343e687851a9acf14842938d5b17e2248268cc52b1bd5343e7388d0f10de18ec31a863f062222d40558d430cea061c37380970bfe1aec68c4d4382aa398269dc209052934ae2428483013e35ca3bac4ed09d61dd2687c73318ea39c431f8d0f10e60c444f784ed05622f043c687cb1746067c6fa8d9b19b134662ed87049a27))) (q (ReplayFast.packedGroup 6 0x29a633c1631db908ee7278c6700ee08ec33e8f49917e21bc2eb8d3f0cc219940b1815d001e16c4462871d1ac53d1e099812f02520b1c5538d7f043a243c4ab89b89e8b370c49f4f43852a0a6c7a0c4cd0461319e633851a9e7f14cc772c959164102960528ee49e7b38b40fa4f3b8a7a270279cc337066a0b3c7134f37958230a2799c92b1502068a73cc2cd059631fa633c0771c9e08ec439886f015a276c3ff82c50a5a13b42b98b3918da396468f8b851a6619f437ac0ad10e613b42968573167a1ddc59d8ea1166e29b46a58b391cb221bc3ff88b70bae1bd47998d3f0cc21df476b8e4516f20a0c45a8a3701ce3cdc73c8c669e6f3cd40dc87009e6b0b1c6418aa715ba086c204834f060a0eb2633c8b518ce0be46918d11069e0ddc10d832f154a11d42054c67916a290416387dd154e0b3c633821a946f22d40bc8499070e00ec10d8017146d363e1da8d8f138134ce074874b07060e1c126898706a6107c3f886b71a653cce09181311dae19a211dc0770cfa08ea798c21f04bd08ee4378e4f00ee08ec45b85d7040e02bc0308eed0bfe18f431d8aae9e5f0ed4796ce9d157d332e3a187ca8f7b1ef46654f2b8c2e30d2794c4a30b1d0c262c983089e4f14a42ba45238a4615fa792c46712a13c8e30b8e909c2f11ec70b4f138b2605646b54f1186a20df21c5c38b068929ae1b4808c8aab15542ad841281fb29ac07e4f0f9d3e0c1a785c46d0a4e15d2784c5770ae611e423685211afd3c1e66686db03bd3bfe4768efe9e0b06341304b7b89ee38e45bd4eff88fa251a77ac35314753bce2dd800e9dc7073c0074ed78f6e1ef43554ed59ae21632767c39d07013b264768d7792b225546bb4b7b9906266c64888ed083a2dea46ac7e10fbe2352761c7430e6e1a8a6c9ca1b1b252d2e5a58ade86f734dc0cf833706f615da75cc30b02be37ba75ac29b099a0a5274fc00715ad3a6676f894719222d342d54e6585ce118a727c68f00ed369e30b8666836b329c59e407780ee06d43724ae5937e393c4e04ae19a8e15da372cd730116025c60186e7030d0a1e00a8082836b01dc0da8287143e0a46148843d8dca322a148c7d50f4e32f2143c1b50a3601dc6b98ae5050e284414881530a96061c2ca849f0206300c21284b7009e12ac6f783cb082225241b84291836a0a1c508807715ca146c6b98061087a0a440898103096e121c439863f13ae14643ea851d1dfe044c27b883d01b221bc31f8e3717521ffc3ea88a91b4e1df41e8cd2d0f610a460da8287142201dc572851b1ae6018421e83d1030e21cc3b781230dce05545e1883d090e004401288a915c213dc28c851d05222f5c3ea82f70e66322c36489d71c26328c60e88e91a57293c7604ae18ed6218c4e5428780ee2b9428d8d7300c210f44f18d2b050e054c0c381131806399415a84eb007220f42bb8b3b158a3a844e781f3066a25145d38449121607341838adb15210a1e21e852d00ee34ac4f18ae515c20ad40898873050e13b42b74ae1887a14b403b8d2b13c635cc2ba8b39167639644e7828701b2044c08184eb096e20f44a2890f070b242c4bd42879676273c59b8a6d087a14b403b8d2b13c6061c439876f02461b9c0aa8edf002222a476041b5836a02b428d8ae1087a27a403b828702a62b9475a8113020613ac1c284811d3d0e1675a8c03022613ac08180d915c210f44f48077050e054c439830b096e1d2c62483451d32164c1648b99079639641a683849d6b01dc1438153030d3a7e2bb8b3f1a8a3a643a588729d331f2c33a877d117e19a433386151d22206c437454981de1522143c51b036a0a1c0da807715ca10f44f48ae10a5a3a6424086750aea05546fc8b39166e2cec59f8a131a3e29b45628d4509da3a6c08981869d3702040fa81f30e9625c4723819103261f2c3c3839715be26144d589590afe06fc6d582f7058e02f41d74e99887a2b844f4887309da397c59f8d451d32044c3a587cb0f1638da74cc0770edd39b62688370836b06d403b8d7300c2081a732c077020612dc6b94b9f89520d22572cae51ae525c639c8e6c920f064c3a2824c836b10f4439886f0cea06d203bc0771bfa01dc48381a10df601dc4b88e4a970b1cdc732497f92b226f24b8c07712e22b8421e89e90a5e01dc4bf8bc10316061c5cf8d0f00c2022c051800f090202cc2ba8b371676352c5628b77041a28ca4bfcae1087a27a4297878f00ee241c439851b10de13b472f8b371676352c5368d2d158a25fc030808b0146025c007848101662e140a088a91b462ddc1b98dab1a4f349c0fa4b8590de25842eb88b71d2d25fe4f48ae109da397c59b8d2d1a962ce472c87ff0a5e1e3c0c281231d362ddc1b982831152368c25f88b5037627044ab821b123e2e145524907834201dc6fe89069147228c620490780ee392c03b8dfd00ee25c403b89071d320a8c439897f00c2121421e89e30a5e13bc2b88b3b158a0f3c59c8d1f1d1a38e45918b690d3525fe21e8077120e3a640c2848513c60a8c29784ef0ae22cec5628b371a5a29b46a58b391a3e3964091851b10de3a3471c87ff1c7a3a6c3ce88a9050639144e08da90f621b440dd8e35146625fc16b81e314c53a6e4b085d71a053a663b58bc10316061c04580a1012e05bc06880cd0c82096c12f85ad1cff10bc0d94907920e0682729c959137d) (q (ReplayFast.packedGroup 6 0x1ae647586b8974b22946e54b35859e0e1a482c351190501de03b851a90631ecc19487d48f9f24ac17e8aa0815f1f4405743278d9e2b7c39f8715049508ee003835b186502be333808d8c26292203bc08d015e08ec03b83270cf2125a321c2ad05720afc3b585e39b5a292224bc57905660a9c3b583a99b2e1f52193c077011a02bc11d8a11055a0ae415f886f18be237433c8326874b396458143279b2e241431c81070bc61982046c23b011a2834737408d98c60e9403b8df9015e08ec4ea8a1f143213b44378c5f11ba023403083a9061a32546098345069231241798b390592104c0168e5906fe0e1c1a680e9079a1dac2618326875301cc033807d00c21ffc27689d51cbe2ce459d8e59139e0ea406c80e90cf23d8448243a989320e1c1c182c906a20d4c1a58c83058e3244233883111d20b5c49f890f1afd023646e8c5f10c621bc6fc823b1432287c1d28077015e19e427689d5166a0c3464a8f2316722cec59e852f1cb2347c56287770f9e2de406c80e901ba039c0468485079e32cc0f981bb0372384c16386b1150e2b7c0d28957092d02363e88a490c860ea4309815d0c8202345d2834496f305e41c18123069a379a59ac7ff09da27542968e5f16722cdc59d8d1f1a962b147af80d901d203740738ddf1ec2121459a8c0103e6085c0dd81b916f2384c16387950d622b7a7b0c76b0fa2292432186130cce198428280cd0bc6059a6efc76b09da397c59d89cf158a2cdc536852d1b2e24142428b3503e606340db826304b6088428a840d082a377c2b082f50536048c1da83ad113e0d3c0df8cab0fb906fe52081bf1ab524163b58a490c8624127afc4ed1cbe2cf43bb8b3b139e2ce472c87ff1eba05e41c383830c2e048c098812d024e0b241a98d970cd2178c40d800f068600442338c83192232ae4188caa9ebb397c59e877702f23d6e09181311b2e199a7acc3b505ea0d127abc35312aa212a7aac40d0a293d4e23c846d127635dc4dd4edd852a0a6c2668edc964f0d141a5845306350e9643980af00ee0e945934f51831a00da6ffc6410cc216e44cc43a59bf202bc03b823b143e21bc43188dd0cf21ffc41e807f090613b46fa8b3b1d420cd417a8337059a2cf43bb89cf16ae2cdc6968a6d167227741d28f230f9e37fc0bc80d91b723bbc2cc86410c2e19447484eef907a3bbc2fa4dff85ea048c09280431d22379c6f78c8306da2b742b1843b060d1f3e3b587cf01d237fc1d44f239b2e05941d443a5866e0b3c165833505f60bdc6bb83a487533c8c33343a5866e0b3c16689dd0a5a0e940bc8ec101ba227c79c43a5866e0b3419a8127073a0ea41d28f390c02212a77dc95513093b7614a8663046137e611d8a1118c702bc03b8b279a5221bc33c88b682d31ccc3b584f71c2502be11d8077015e05a415f86fc82d337e403b80af047621cc4378c5f09da05a46948e6f164e204c40a89dd0df6318c7a88efb01b203a461a876b0dde362e2fe86190c8105a6057887309da317c431886f1bf201dc11d89d5143e283446e8edd1ea60364074876b1eaa0c3464a8d8b00c23bec1a282f30bba00c400585b11d2205a44e54d8b81d21dac6c54f5581d21dac4ea84ed1cbe05dc6c5cb3b158a2cdc6a586fd090a362a7a9cf51061a325459c8b3d1cb21ddc1c18387069a0b246f38345024601840bc4c958ae615dc28e846719293d462968e5f026a22a459c8b37167a39645368777070e0ed40bc82c905ea3d3e03083449dbb24d463184ed1bea2cf43bb8b3b158a2cdc6968d4b1672396424189d50ffe3b74074876b1b151c464ab87111309362e06c86ef0dfa07d40c6821704b6088c3ce81331b153bae37786fd03ea1cb42bd4e7183e6088c7384edd82f20e0c1c381230c8e04bc094834d059a0b3c3248a411ad61f7428e8955137d318e4548c629da72b1467a4e9f9d3e0c12738c1b70529318e2768df5167a1ddc59d8ea1166e29b4241852d026a318c1da83b31b560be41a88e79126a05e419b80e710663b026fccdf9047621bc46e85d70756398c3e98e609cc716b4318866113331ea44cc4e618c82393e30986ee815f08ec03b8a11015e2ef268bc2a70df930c629e879d026a05e453a8a791a9629b46968ea11c3e318c1da8dab07662704368804506a239e419b847d090e30c25decd6916031e9c377423b80ee19f411d47c981ba0d641c1423b8a3608ec3e488bd1c9e39bc5008a0f13aa39c403b886f067a175c2ff8a55061a2e5404e8d1694ab3d445808485058a17fc03084ed0aee2cec56281f5031a07cc59f8d45167a1ddc1d58edd14aa3bac320825b04c6184c2638232960305947314a55836e0b14074874b02f21f2c13c8b009387059473047c980ee08ec7278e6f1ce23d3c33e886f0ffe283c500851b09da0b144ea85d707560cf42ff8f5100c212142bb8b39166e2cec59f8e591a3e2b1475089cf1a8a07d40f989c30f922e543be87c102622ef23e4cedf0f91270e025804f0cd2270c40e47c99dba018405387c900221f2c399874b0e861cdc32086011da603740938351116a2952769c1c115020694165832f1da60dfa0e0c99703822a823e4c77d0d9e1f247338985130e059c38988eb0f431e845c8cb2517210cf643785d70b5a0cf27a8c5ff011e1bdc30b87b50cc13d3e11d88dd1cdd3d366b58f4b88b20c6276ec00b001a) (ReplayFast.packedGroup 6 0xfd405d88a90f16170c381c8730d2b20f424184ed0ade2cec4e78edf1cde02c22e1c077055e0fec1fa83fd01760eac43984830a5a27a4454878b09da15bc59b8b3b167e29b469689cf1a8a368c72988a31382255c4aa890f1c6a251c41985c301621f741618d5b01420b2c5318183033a048c76045c3890627a44198ccb1b9110c626c857e855f19f405dcf23075601dc3e68873055e0ff41fa83fb10de317c46f80bb0b8610c415882c3057a2a22218c9db09da397c59f8d4516762b1459b8d4b167239643ff852d146e1a54040848103e607d4218878f037206ec0de8f8512f63b0c10b8019148204dc5bb4431831a06dc24084ed13b62ce468f8b85166e34b472c852d02aa096c1318209044214cc28a840d082a10c4212856112a2263c14d89090e061df44de86ad0f8600640d28a81132e070c49547c381022ea451e897a8d2b1a5454487c30c2e33bc0c1812312c20a045b4c1a70412096a3e1ca890d2a19045b481830cca199c04987c296d319040918961050216e4104850495132c1c6778617043e35844c8c1ab0a091a563c789910d2a2c1a51bc9db0e963a6c3e5878f132234d434ac61719dd170e2eb8d3f0c82170c33240bb80ee21cc15783fd07ea13b429683fb13b6120c2b78b391676396468f89cf170a1a5441e8ba71cde396c56f8c0118262d7405d860a8d2b01dc46f886f0f9a21cc15783fd07561a5415882c3155d1a5603b88df10e60abc43785d71bc20ff41fa84ed13b614b41fd84830ade2cfc6a28b3b139e2cdc69687ff1dbe1f2c34a874316d21ec444f8b748deb276c3a587ca855f0abc4ed851b10de02b427687ff058a397c59c8c6d1cb2347c6998b850d1e1bd2157c68f10de1ffc03b88df0a36276c3e685d7040e14b416283ff09da2e5472f877d16722cdc59e8b3f1cb2347c6a58a6d0eee35145c287cb0e961d0c5448131055e0a0c45a8a3701ce3cd40e380450d460eb455584bb04352a2603b88df10de0eac5448eed155d081e03b88df10de0eac1fc8207034201ec55747cd9cba01dc1fe83f50eea1ccc43788df0c6a26447c282b1057a1f327c2c9e91a8e397a7c1c2cf066d3e0610f82949773022c5dc44cd85360a542668560994b01dc43788df0c6a329272ec07710de237c31a868f194b175c68486608bc3250465289ba8b6f178435585b90b6e3974007471b92ae083c38d4e9b857a14b41428b3f1a8a2cec5628b3714da2ce468f8e9a9eff1ccc3ba8ae09b7b1e3c0b28dbc910f057444343a195ce18641d04ef380c234d22f0c5df0bc23bcc3f24f7d8dce073c14a4ee58bae1f92299c533069e13847724f7b92b2255c36e47f591d21fd2729c5331ca53de619b83351edf0be473c4e37841a14c41404dfd89ee304c7028d748c6f1ebc31b87d49b77242c48783068c7f32f464d8637991618dc3d486d70cc10eae6fe83ab0c7e2bec7918dfd075602b428d80771ede0fa40898e3711520a446dd86fe9edf3c8c6fe83ab1ede18fc3ea8cbd0cf21e8a7bbc43d15f53dc63098cbc9edf0eac6fe86fa87570eac4394e759d5a1f543d5870687570eac6fe8f2301b201dc7b78f7107fa0fd41f4817d07f606040898c0309da120c4188f7316722cec72c8ac51d4218fc73a848b1c7a3ab47bac081146520c615a82a3106139d641e88310f6602043ea8f411ce93dc67b783ab0cf23dc27b9c9ef09da366c2bb848510613dc66fe8f230f5e18fc3ea4f6f875637f47918a389edb27bc27686fd0dde1214384857716722cf472c8d1f0eee304c2458e3d070e05e400b80631ecf320c6068c9112ce3d76474898094730eec6b443ab90e637f479180d900ee146c31f83ab07fa0fa41fd81131c6e1f544548a388757275c7b683ab1e4637f47b3851b09da19e4321886f0ffe18e431f80d900ee1f543be8d970f461ea42978a490d5615cc03e84850d5a2ce459d8f5d1cb23a845ab89cf07c60e0c1c38eef195620f41668e99108a02c27b6c3ab1e4637f431f81a10faa19e46cb4df99d42273c6dc43ab9ece0eac31f851b13ae37f479180d900ee1f543be86fd0dde1e9c0d081331a2e14bc2768573166e2cf46a58777175625340bc803b1bf128e627589d70a5a120c2b78b391cb22cdc696877d1382310451c4df99bf20f8a6efc4f713ae04d429683ff1cbe2ce459b8b3d1a3e29b46968777076a26fc4e08c4102f2255c487890d007a377a7b5c9d70f6226fc4e08c410ea2256448787dd049a066c6ad43278a5a01f465984851c8e07cc0bc8193064e3da60968127058d16863ea85a11e831b5c6454dfd9e8237f433a8e369d37120474d4dfd9e8237f27b3c8df00ed093e1278ccc9ecb1bcc3554f418d1e3d025f4c28303722fa21d5c3ab10dd3d8e03b83ff0a351efe3df8d7c8b9711c42e54f6189a608c27afc0c502cd3d0633e8f409eaf273c4a24f4180ee21bc46f83ab8bae0eaa791c8e300ed32362768c8d1be93c467028125190139be47589469bf304d4454852d057e15cc59b8b3d14da34b43bb83b50766228c4e0817906a2243c0378e9e920b24142bf4ddf860a2b5c71c8b228d2f01dc1fd883d0a5a0ad434b44cb9956132a6d6c7b1114a32421cec193031e0b1c193437d86fa0e7419847f590660b3c3fa4c958cce0a5414d86131e81318e02d829a9507021452e8a83000e2a7c7884c1386a60e0a600c89f1ead)))) (q (q (ReplayFast.packedGroup 6 0x34b459c8c6d064e1eb43998505198a03a41258209049a1b242a4894d0322048c094812f0c92191c66382131e8e22f42ae82c50dc20a72193c01f06221454652801f0ed601dc1f783e31916084415c876913de13bc3998e5f1672347c6e983271116007c645886f0c6a3aba193c4ef01d227bc15c8e5f167239646098b3d0eee2cec5628b371a5a31b42968f6b064e32e228ac01f19161eb428288bf02ca18d433345059ec60842189c1610625132643b83b7052908460d08211003e284433c8bbc8423084400f84a5942206841d444978e7e1e5438d4211803e0c4403b83f3003e0f9c10883f9142219e409a88a90ed2275c64586c90ed603a43998bbd126a345c3ce853d067a30c40bc8e451066209c53a8c911a9629b454982831b5604fc0e54211803e1da44eb8c8b0d9201dc1f9876b01d213dc3ab873307ce0fe450884970af21ea403d8487067a2ef441e86db0dae38c476e812303b6253453b8a7918da396475089cf0496304c79c821109950cf603d89d701d213dc29e813103b6253453b8a7518da396468f8a6d049a374c0c98ec1114a37f2162c55d0f7d081e19a833705f60b3c64841c18d6e1084686401f803e21ca0b7c18f058d02ee29282f70769007e0b780bb075601dc28d88e310de218c62f88df040e0ff41f483fb003e19d449184ed13ea1ffc16282b11b362ce459d8b3f1cb2347c5628d4503821ccc3a587430e6e1324040848103ea07cc0dd81b9037a25ec3518019151629040d28351094907064c289531d6e1f2a00fc16f0cea01dc10383fd07f6120c0b7883d13ea0fa446f8c5f10c621bc471851b01760eac0e082c50562346459d8ac51d422d5c4e78947128a23b4484833d099202040fa83cf1dde336c6d0801e899314143da87bb0d5606ac13184c90a2a25cc206855f1ac914167668c7b0d4e184c3978504867b21bc31a875f0bbe346a162cd4302aa1f0430982c50cd1070603b820707fa0fec241816f107a146c27689f507d2237c431886f11c602ec1d5874b057a328c6fa88eb1676070475089cf1a863bcc3e08db90c260b1640b8ecc840f1a3c0b741c1890627d42768df51676273c4a28b3f1a8a1d2c3e586cd1dbe2cdc5368b391a3e3964636852b0f060e5c56f8bcd115607045e483b501de0bec6fe41c1826e04ec13982c701de092a0d4c8eb088105be439807702de0fa433e886f00ee05bc1f389f5017622f41f48cc507c60eac19e8ca50bae190452a8d3e82df21cc0e080770dea0fd427689f507f6081c05d83ab11c621bc43188df0ffe1dfc16285c302de1204161857716722cdc59d8b3f1cb2352c5628d450352248c2ed81410a560a041418373116a06ec0dc897b042e1f2c0fa8ec300ea29022edc5db0c8216c437385dd9e32060a2edc8c507431c941d041a989da27d424082c30aee2cfc6a28b3b139e2b1459b8a6d1a961ffc2ed8a371dbe1f2c3a187371bc905be276877f058a170c0b785ad0b621e14380852b056202840c181230ffe13b44fa84831a322ce459b8b3b167e396468f8d4b14da273c6a282810506082445a825f04b606a428a84b10992242449486ab0e1237144a0821b0e8623b44b1416f8142060c32086eb0bfe313c30c89cb0bba05ba2e1c9f50efa1e342e18481058615dc59d8ac50bb6248c7668d7d0446155412f842f04b5176e2ed818300c2022c04b81f5131e003a3bfc4ed13ea1d2c15e89910efe1f34380848115c11dfe15e874b09da27d43be878d0efe170e05087850b621bdc32085c30bfd264615e89f50c7626443e6870109023dfa4c8c2bd0e9613b44fa877d13221dfe240857716722cdc59d8c6d1a3e29b44e78549130a254c63d89091246374c3bf4991814217fc37b88170e4231ea4b1caa5164a072420547cd857a13b46fa8b3f1a8a1d2c4fa87ca8f0b1b9c3e4477f8efe1e1424189f50c8a191c760851f0a4a383c4a047c98142060a37ac67d040d170e40b83a18e5631ea162c96f0ebd081e05d820719f20eac437833d194a175c32085ff0c2e2ee2103c0bb038233e41d580770a3621bc19e8ca507fe175c3208f2b0bfd070603b83fd0cfa01dc1fe8ca5040d02ee439807701760fa4347807701760fa433e81c101763d220e0c07701760fa4347807701760f9c1f183e9058a33142768df5167e351459d89cf1d422b1459c8d1f1cb227a433e88bf09060eac4378ca5170a1ffc2eb8dbd0dea1f2c76f8743074201ec0f981f503820cbc1c38045089203740738f0e83830b3416581a515022d0c3e481c08743175c4438aaf1d2e023c0b18a7b0bfd02ee05d8872827f04fc17c83b4855f064466382c712c635fa05dc5c3055e01dc1fe80bb07561f3415882c3057a1c0451e86ed10c6317c4e5818319de0e84573821f1321272e37381a704b6272c1118df2947b01dc15783fd057a0b0c2e186ed0ebd1f3605d8675017601dc15783fd07ea170c1fd83ab0f9a21bc46f87ff13d21e2c2768e5f166e34b46d1895512ae22a429689c1167e351459d8ac51ab229b46a587cb0e961d0c51b8dab076a0ecc6c78bef05f20d442e086d10c960a0c3008b150c8200442fc86e7030528de0918a37012e060a51bc1230282060c030808b0142003c24081f5131f063457347cd81761e2c03b82af07fa27a41fa84ed1cbe1f0e59f8d450e661f2a2e1c077055e0ff429689e907f6) (q (ReplayFast.packedGroup 6 0xc640278188877b0f64285854b077a127c3498a1c877b0f642ed838f030d0c262ed83d90a960c241de8369001e0f0475c43bd87b2152c1e5830f061a0ef2184c3d905ca1794011855706120c3c1dec84d10f61f92184c54b05ca179401185f11a4a155c015850b06ce34f41de84130fca240418445f187b23a2c1e545e587b2142c66a887b10d20d9c3f284951545176e0b2867f02a5155e18683d90689148e41b8c448a2b287424f4309861212542ab444f93c614bc6f5443d8e3e18821d5c7810f0e0e5a160c773068505660ac82c08623056c7c042918b963de209ac2f7089d01de35d870480cf11c417b890f1631007e00f8067026a2bec21e8c5f003e019c50f8515052201dc1f48311028222a409a850507ea0ff41d587d518421bfc3788cbd16fe1ad228dc481066d14561888679087b007c03386fa862304d400f8067143e16f2162cf710ccd05a603d84f701d214f415981791baa38641a78b1e826b007c21e806790e601dc03383fd13de04d403b806707f6007c791816906223ab404082c5107a0ff424183e907561f5462987b30f561e9432082a91a3221bc43188df167637e4311800d0bc90c461628f23026a007c033816900ee0fec1fe83e907ea278c29688a90a0a1c0a162c1691e46007c2e9813500ee019c1fd801f1e4605a41e38081107a0ff424183e907ea278c439852d09da15bc59d8ea1139e25144858337059a0b143ea877d1b2e1a54154851b113e3a62162c1691e4621cc00f8067078e04d403b83fd07d2141434b4169803e0c4400f807700ce0ff43ab8c8b149204d41fd80810d921da44f783f50eea20f424183e90a5a15bc59c8b3b1a3e3a842e58168826b007c1d58f23026a1bf416287d50dde31dc39287290c82097c12d85b11cfd0b16791801f147201dc03383e907ea0ff427583fb003e3c8c09a86fd056a21cc6fa8b391cb238f459b8d2d1ab229b468f886f0ffe27bc1628bbd028214ac45485151d1a1e7477e813f1c8a03bc58a4515826a0b1403b806707d205041fe852b07f6007c4f188a90f3a04fc4e088a30c96243434d85d116a22daa109c0df0416092a108ce311e72037c6fe4135803e03763718c8a80e72c3c6b4406780ce19e4039407f93c6397a039c87300ee0844033801f1e46190c03f83e307de1454109812f0dfa148c242852b026a27bc7b984ed16722cdc59d8b3d1cb2347c6a58a6d158a273c3bb86ef0e1221bc3ff807300c601bc2e180dd14823cd45f8828104f61e640dd86a3124223ac4a045c3982612641c183511ecd148e242852b026a278c454879d0aea2cdc6a58a6d1a5a2eac1408da9076a0ecc6d188a3037206ec1a88719060a086c5638adc8a2b21cc28a807700fe0fbc074806707c604d400f82111e46190c43787ff1ed9145603f887300ee0f8c03388a907de03a400f82111e46190c1098ddf0a0b1df43ea407f90e601dc2828cc50422007c1098f2300fe1bf403d8067025e04cc3218c8d01ba27bc6cc807b0266120c4f1852f0f3a37ac59b8b3b167a352c56287770502253410b81f4825f2c043ea407f9e46007c51c887300ee08442828cc509d6120c00f8f230c86278c2bb8b391cb203a40338387059e01fc37e412984461bba03fc0e909de0ae46fa8b3d0eee01ec4a68129025e192432384ef1bea2cec56284831c2e07d40c9818f0162320c294852280cf084c108801f00ee01fc1f183ef058a3c8c321887313de13b41d481310a56366c59c8b3716762cf468f8d4b158a273c3bb806710de1ffc1e3848500fa01ce0bc80e701ba07d41e781f3042e06e40dd8281058e2e3c5168e130f2a1ac43aa40678422084c03f8f2310e627bc03b83ef09da007c32183e3058a0ea46cd8b3d0eee2cec4e78b371a962ce472c8c6d0a5604c40748179182601f475682ad09da03a4702817900fa01cc03385f31cb611e42368d6d0502092c122827b0d9e1d4468642c580ee237c28a407f8426084400f80770a0a331445f82c5055a3c8c28a807f10e621bc2768df516722cdc59d8d1f1d422d5c4e785c30ba71ebc3ea45c3907a120c19b82cb059a0b3c4f78e6f0ffe13b42978ba71c02260477789451d3216ac4878b45132e24ac3888b1c8a3720f424189ef09da37d459d8ac51d422d5c4e783cf03e607d419b85f51cde06e400e841d034a174c5a98a868a2b007c1d5886f0bae398c73042c580ee084c00f8d9711c61f52109c211003e01dc3b4876b191613bc4f782b904260b14099851507c60fbc6cd80e9167a19e43bb817900c218ec100451584260b14099801f19161b24108876b05721da44f784ef0e6601dc6fa8b39167a1ddc2828cc501d2253464680711a3e31b47028327849a07044c342c58426007c64586c904221dac15c876913de13bc3998077194a0b141f183ef0262366c0748b3916762cf46368e591a3e273c3bb8e05049609346098179041a082c03e807300ce17cc2f881c116f6320c49e8983181a242c4b342c5994a084c00f8c8b0d9208443b582b90ed227bc2778077090637d459c8b3b18da3a844e78505198a03a441e807f066e39bc64682cd02563c42109cf230422007c3b582b90ed227bc2778c8b00ee1eb41938cb9090a15dc59e877704260f8c1f7813501d205e403e8d68842701dc108801f0ed227bc3b584ef0572322c7918cb9090a15dc59e8777166e) (ReplayFast.packedGroup 6 0x1d1c24189d505621f2c5d18d851a6e067c68c8deb117a1474293857f147e25240fa81a50022007475981fa9293007c03081850cde055a494c1a1071e137427484ef10d228ac00f87470906275415889290f962e8c5cd8d85033e273c6f585270afe28fc4a48e0f128e25044138d6692931a741e781bd00ea375a494c86303420e3c00f88738cde21ca1c7c01f0e8e0684434848313aa0ac42bb8b391a3e261400f874703420ac443489d5090615dc59c8d1f1ba62cec4e78ea1158a396451589290efa1e0c3c4878d08aa17cc4c3838f129223ac1cb8c0d0d46258c6488967104e12f44a28383101603cc071833500d229024b1c8eb0d462a2c476884712ba0e0c70780f501e637724a4c01f10ca21c43f285d7189a1aa46fd438f93aa218c0d088690562007c3a3892908aa1e343c487831456348424185771672347c6e98b3b139e3a8459b8a6d1cb2261c47588ed072e303456889631c1e259c2938843108e25244ba82f505ee0c841f4815706fe379c1c7818492eb0ebc1f48157031125264a2844b1291258e56884830a42257425e8c91104e2514403880b12930ebc19a833102ae005c17088ab070524a600f874703420ac443489d509062b82482c20d12030e5c606896690d327540d082b1003e284c50387470f1e351c43448b58576321c47e48ab81b2060a43dc57f1cf2320c079838690e713b4437c3f5077d21a650381a10a5e007c509886313aa0ac427f85750ae6120427683f50639218e344801e90b311bc77447cd817e12ec52643f387e63652375c53b0dd50a260958288877b13c475540c181820ef226fc20d09bd1efe12387b984de07b23d6cd3d1ad51dfe4878e0e8eeb06240c3808b1b651d2e5e08db3011605440c44743913e1ec239bcdd3130a3b244c3472593c22e645cb8d1f1a5a2e144c38e3513811c0e23f847303d21c0a38dc2a50e921f2a388c8a51e751c0e6b6824889bf137c12546f582823b02375c5350afd1b860aa81888d8f176c5f546b582aa25840a881ad1e0d1ac643c88c08d37320c60a4697881a116c74443a5874a0ec234ac52f0a5a054a347c32915f51a06151827b1aa2338233ec7b90aaa0a6219fc101067d19d666686c10dda1aaa2f9c6810be31a3400f45db869e24122c8c4bb017e31fa2a8c1110a26097a29fc52b02820a02280c985194e3062264c2490ae6131655a8b3e88ab1e3c3c68cf8886f31ec42d8d1a8857280c51c8e7515f50ef642486110a7e0d921bec9fb1bd50c264fd8d1883ab1d840fb81d48513049416342559c9a0a520fbc1f7003e1a4434986fc84a31a4c00f41f78d121a1437e41d5993a10ec289850d04aa094428084d701fe042c6d9811319de075466684670926114c22b848f08a207dc144893300be0df4338830886fb24cc0fd83e9129213141e543098bb21a0c45f81fa85130c2401c80d9077a37a402f8dbf0ade2ce459d8e591d420a240a081370bb220f41be84371cf10ef606c81230dce0a24184c9d513f6278c75642898a5615bc59c8b371cb229b41da82fb12f507de26b80d9111607dc1448a01131a3592144c88b03ee07ec4f188a50a5a15bc59c8e5912f507ee49983e91bdd07de44589f903ee07ec49983d50ece36fc1a6852f070606d42b741fb913a25ec4b08e591bd233da0fbc89711261d9a0f2c86b10fa1f920ecc89b113205920ebc1d7132a076433e81d903ae079418486930a96054c0fb845308aa37bc1e58dbf10b2155a0fbc54b07ca16520ecc1d70a1a079427e8a1d03b22c3c3d381f703f61a4463b41fb8a96054c1f28dbf0b2a08c422980d3079507de0ec8d9703ae079450e854b08aa17cc2ca41d983ae079450e81f703b21d943ea41f78a96176c14d41d783f60f94347869703ae07ec1f2854b0be20a6a0ebc1fb07ca07dc347854b143a16441ef867508aa075c004800b0d2e07fc25581dd081e1aa411885f10531075e0fd83e50d1e1a5c347854b143a164422a81f703f60f7c33a81d7001a15441de8d7083af1154007815f039e075c14c84ab0eca103c21582310e5e267a0fbc68f0a9628742c8867503f60f7c3b681f709921a5414487d48d2b1a3c3b6854b03f60f7c1f28675143a16440fb84c9043e1a54007815f05361a5e33f8d968d2b1a3c3b6854b03f60f7c1f28675143a16440fb869504c61a2c08b46958992088c10f82210eda10a425584550d2a06bc58787d48d2b1b1c007899f02be213c14d89750f6513263b68ea704be09744cf84290056213c25581b30822115435389750f6613220fbc54b1ae2088412e81a703ee05646df468f83f619f634983e48cf3059414d467583f60f943498b0a8c87365c14c463b911622640b283d48be719fc1f245f18cfe05920fdc54b0a2a1a4c0fd45e58bb2003a1e0c8790c490db6031806f190507ee2a581530b1a07ec24a836d1b7e08a425b818886db1224250849502a6152c1b684d107960c2c1dec6db03b90db60a98293009a06220fdc54b093e285c2c6815306120ef40fd8def10b2155c6df845506da0dc476a800d05250db622a8153081e0db42558f1e83f70ef42a583090b1a054c22983c106321f8c2ab82931b7e07ec0c4455781a639b21e0c00d00b236fc268885306e10ef62a5858d02a60f2c1878453102a0f02184c54b0a160f642ed8309077a0f2c18788150a2a1a4c2c684530783))) (q (ReplayFast.packedGroup 6 0x3b7c15d8c13070612641c38e5b06a2209c19687dd037e07ca1cccad119220b7c48583988137284415f8297003e13bc3a9878d16722cec59e8c6d158a1ddc12581f302f2082413581b702460a52011c00b013616cc37d86fd0dde1e8c01184550cc2186c38f87e5094a16d42ff8061186a025c15f8caf0246007c438839d81da3232011c5b30dde1e8c37e86fb1322008c04d800b0012007c4458cf9117e118c45887e70b6a17fc0308c35012e121c65789d707e60afc2968deb16722cec59e8c6d158a1ddc0fa81f3073a1d6c775825b1a3a059c11143f38f4600440058009003e28443ea8507087a1c8c15980eb1a3a048c0b3817914ea29e45368ac503e606dc43b851d1d820fca1cec52d01d613bc0c981791b9204b4093839c8b67007c2d984630b6a17fc344809690d3068429583228b67218c04b88690bfe19a422a85b31a0d28de3328455146b21443104991806600942ff48698136025c43485ff0cc216d442887e48047008c01785fe90d31b5404d800b012e055c0aa85ff034214ac01a85b30d561ed419183fb1a5228d42ccca2b195d026e00f89910d12026a22ace810cd1026e04d85ff005e062c4c88869013617fc01785b3003e1f8c45b8dc71a6a06844fd82b10d5600cc2cc800b07ea0fa41fd852b06120c8c2038b390f6a115465086610c0210f4396825b01ea18ba434c09b0bfe16cc00f87e3116e371c3558991006a002c4348ed70f6a068451a852f06460fea434c09b0bfe16cc00f87e3116e371c3558991006a002c334866102ae05540d0852b146a0fec434832312460e8251acd2903f6253c6224991813617fc01780330b3222dc3f1800b003e1bec37e86ef0f4619a43308601087a1cb42528485146a0554154818b003e0fd412d87d501ea264251ac6fd0df6129424286ef0f46007c15f825b01d61f544c8c01f14321e343a98b39194218ba04dc8b70fc6002c00f8061013630d404b80250046218c37d86ef090e1e8c3348661024610f439684a5057e096c07581790eee2cf43ea878d93aa369450c445590c6115238dc5d70cd112d64e78b3a88ab007c3a384550f1a1df43a48733001236cc04b801f195e21842eb85ff189a19840198a34880f068415884071746067c25a85750ae6119c43184d712c613ac2778874896b101c5d1819f03420ac47044407946e07ec0d082b11322120400f81a1056228f459d8ac5166e352c00880090e361f2c34485f30cde36cc39a862d012e272c25a8123030a0fa409d8137058e2a1c5538adf037a09fc20381ee896b2cdc6a58b391cb20ac425a8280946f068415881fb13222cdc6a58009003e1a24690871b0f961f3439981231c9226324c8c01f132215d42408a368647068415889e90646352c59b8e0903420ac40fd89e90f1e0c8c6a58b37172e264400f8a378d12069c0048db30f961ccc13184d70ae5264600f86890cde272c3e1c4eb0ae50c8e3c781a113d207ec158801f0d1219bc4e5832309d615cc59f8d450e350c8e00f81a1056227a43c7832316ee0a0c34481b7041200246d98a3713221f0c4c64a37803e0684158801113d21e3c1918b7705061a240fd866f139612041b981b90aea2ce459f8e591a8a28f451b801f03420ac44f4878f0e6a1f2a51ec7410f9528de3518a41016e12d24e5c3f51b2926460058cef034e096466684d708ce15c24c6c0091b66069c12d494980ca0b1a191c3231291258e0d3800b001233bc6d98f0704c60964208872304652526091878f034227a400482b1003e1a2469087cd0e362e8c0cf837d071d1f366d98182871f17cc38043238f1e06844f482b1003e12042ba8b3f1a8a0c8c3a387ca8647068415889e9090217cc2ba8b3f1a8a0c8c0d084810be60ac44f4857516762b1459f8d450f9a2ce472c81230f1e0044004801f04fe0824344838f012e1c6c3e581f30a2632746d9862d00d210ec0c28383070e0fa416585da8f9b1e3c0d082b109ae0c8c13f8209071f1e3c0d089e900120ac400f86890e361f2c0f78db30e663c12191c1230f1e06844f4801100120ac400f8041037a1a2404b871b0f9636cc3a08735030a1a8c1f48137148107ee43189d503420ac400f8869090607ec500852f0f1e0df459c8b3716762cfc72c8d4b158a35141c783f5131a25d43e587330e821cd42f9862d1322252419144b585620a0c1b981bb09690c8e1fa81a10a5e258c091817d16ee0dcc10487cd0645258e00f81830302258a4c8c5f311c2068400f8d211322060c6d985d91dcd2646091817d12c22da45bb498f92c2060a4bac66f003d0e3e00f866f034221a415881fb140214bc1be8b3f1a8a2cdc6a58b391cb21e3c43189d5003e0e3c4c689750246052c0a88b77050636cc701837303761f2c31687410e6a12d63e68397070612d4272857e931b1e3c38d801e92eb218c00f831d071e068443482b103f62804297837d167e351459d8ac5167239643c7848310c6275400f87cb0be618b43a0873512ea252604b894892eb007c0c2896381fe36cc2ec85ff0d7a1c1435486d510ad2526030808b079e21640fa800f072e02cc26782cd032a0e1c1c084b30afd0e3e43a81fb8342218c1c784ef09da04441fa81fb0f1a17cc5e049298bae21ce43288710fc907ee43181a1071e007c43989290d3e218c0d0838f09da0fd4277811109ba13a44348a2b003e) (q (ReplayFast.packedGroup 6 0x1a245b145b599f212922ccc161188516060ad8d54811f237c04744c5921a1b3c4e0408f811e1296011801f10e621c4218c5d70dde109e35387a308aa16fc33080d11d0617fa047c86307e9008e01185d7011e21ca203c6590cba0c9a1f9c4810aed04b63268651064d023e015808f025a0baa1d0c4e508610d562428574864f0a5422d8298862f0a5414c845b03b90bae00480971b6634d2058c3fb0edd023e08f80230bae007c0d082b1011e27a43c7852f195e1d1c2768d4c811f047c00f8689005602c40d3800b011e008c0048db30f9a380c1fd85f7006e1fec177840d084e1ad2058c11f03420ac401580230bae17540058009003e02c44ea81fb140e280461a874709da1a246d983fb193e0614593852b1b36048c16482eb16722cdc59f87e51cb2347c6a58d4510821c141bf898506e61f2c356834f0e262402058ccf9023e00ac01185d7003e34a465781270d120684276801f0e8e0ac42e080110012025c6d983e907f614ac6cd8481080e2ce459d8b3f0efa1e0c3c48e591a3e2b144c3898512a636c44e4855f096217dc05880e300920b1c56f88f90d6e21ec0ffc1bb03dd01260dc806905f204ec02440b180220e1c1c18c1305760b241a88967006e303c0c681bf03dd00ae08f80230bae007c3a480f5025a025c01582b701620684275835507d20fec2958869090215b459c8caf18da396468f812709be38144838c13130a101c4b38789072e3032058c11f00560adc0968097003e03d43a480230bae175400581550c3613ac05887c119f207fc6948d4307f632bc4288481024e145c3f286210aee1fdc3fd858107421cac59c894b1b6231b42aa8993049902c6096809702aa186c27580230baa175c08f802b056e007c07a89e9064e02c418b83e907e6397c2628906862f27a427582b7003e03d43a48d29062e32ba1f9c12d012e008c2ea85d702aa047c015832701622314384861b13d213ac15b801f01ea1d241f48e5f16722cfc6368e591a8a092c25287ca8163055430d89e909d60adc00f80f50e0a1ab405885b507d10bb65c283f2816312144f4801100120614694802d195e222c45f84631cbe14b43f380b116722cec3c082ec864f04b404b81550c36008c2ea85d70056047c19385991189186e1fe81888b6b13ac15b80f50e92397c59c8b3f18da39646a2824b0f9625c4252c7870d460e16555833d9c7a122c10e432793aa0adc00f80f50e921a9c3828a131442253c27b8327062f22fc2318e5f0fce0c5a193c01f09ee1edc0aa82b7012e03d43a4800b0cce186c3f287e7062e397c1f481851b5e00b42408c44862f0adc59c8b3f18da347c6a28907049a261c3e583ab17c63b2a0ffc11f005604b401185d5001633e45038d430e0a007c3538a34805704b404b801f01ea047c3a480230bae17540088009067a13ac15e84a507d20fec18b832702aa34d4016802b0e02314437b89fb0aee1c243db8b3916762cfc6368e591a3e3514125824d0f96082414a8299036e07fc1c2867d0b02280428b8db7130d0e1628e89cf13f61e1c03381c1070a25022c0c7b719f21a546a94327825a12941fd83e9023e025c19e82bd09d6007c07a87490046175c008852b195e049c6cd840716721e0c3c48c6d1a3e0c9a252c11f025a025c01185d70dc20d560048189031619740ab802d1a5207ec593433d834205a61fe86e0825b218c08f412793da27d4056411f8046175c00f835519f222fc37e811f025a0a9c09881270df631dc2c08caf0ea6129419e879b02d116064948022824f049c1aa42ed9cb22b144e78580825b0d5404b80230cba04b208fc3550046197408f8097025b237c0c4411f86aa1bf408f812791ba141a08fc0230bae21cc37d80230baa175c1aa8cf9117e118c32c8c77195e13dc005801f023e129403d87530d561c2415980eb0b6a19740088487024e28441d485fb0e461e3414c82ed0a8d049e27b875301d601fc1ce8b39025a049c6368e59058e092c24c8aa704391e3601b818d1e7a0932252c35508c616d401185d70016007c61a82eb10e6047c01b88df036210a41a543dd87ba2ce221ec75b0446096a1aac0230bae32bc00f85fb0bee1bec37e86ef10e60d54694843d07fa12144f784ed0f461f5428387330e3e0ad407a86670aee05f459c8c6d1cb209341c3818d1b0110f61aa8d290046175c43986ef0f461bf42fb85fb195e007c076878d094a0fe41f3875b0e3e24d47ad82b309ee05e421e8a768f1b007c07686ef0f461bf437d848513de13b415f8577167210f66368e59070e0b2421e46958e560e844e489308b67321416f4399803e03b40f781f5007601ec1f18c1306a2396c64187ed073110f6076800b0faa141c399811f1ea209321aac0230bae21cc37787090dfa1bec2fb85fb195e007c4ea8a11052e28343e988e3087a0afc3d187090022002407684ed0aee2ce459b8b3b167a396468f8d4b158a273c3bb8383070e0d34164858106aa24d44a68b7902463d321aac4ed01da0afc384801100160d2c1a28d25095210542128429006e047c12e820904461cb42978667024605e4140827b00c61e6c0dd8e130e9a2b7c35182c706aa356a2c0c3f3164d10f60c4874b0316048c34a815702aa0a7c277875301b20434667858116722cec3cd8c6d1cb2347c1258c131c72384c6e9826f1b8637f41808b1887e7) (ReplayFast.packedGroup 6 0x8f421a873f12b6261221ac23d088603ac00f89eb107210d447689811086236c5e989cf1dfd10d6075801f0fb20944023844313d620e407280e9054210d43648c8b0cfe236c5ed8d851a6e0bf4639467f9342007c41c888b111e22443d785790a9a01ec6be83cf12122a745fe8944886b08f422180eb003e27ac71c87d904a2011c4d0883901ca03a406d82a1072e2b7c56882c705c2019419b8ae91d422a745e985e511b615e467181b91349011e075801f088627ac41c823d01ca03a406d82a10cfe2f445ed8bcf1a3e35e469b8d2d008e1f644aa888d1c723a344c088ed0f9e243449c8adf129210d23e7c9b913761e6c4d94435866a0cdc1708ac90f9e2a844cb85350256011421a42fd854201ec24389b5066e2b3c17040478cfe2f6c69b8d8517a203ac00f844313d620e411e825101ca03a406d82a102ee179434881750dfa121c71883cf066a125c02381b905fa07ac1218a44892f2e1c5208b5b092e1a8a4dac4871c622a0233fc0eb003e110c4f5883914f619fc03d89b494f7223446d467f81d6007c22189eb107208f407280db0cfe29044da8a7b0fba2a2644988da95030f3c56f4a7b81d6007c4f588390542121c71880e501b6001c56b82c711d2236c0ba889b14f62af460b8e8d130e260456f823f135606f413e4a7b9d42273c19a8dbb127d26d6075838904a21bf233fc0eb0542036c07480e5003e110c41c89eb0712094433f823d0256011c46d44978c1a125a4d9c3970dd526b617088dd95a61f72023c01f13d620e402388e90dfa121c0dc88dd127e2fd45ff8d1f1b0a261c4d2c24303d523764d989a7136226041418d7918390cce35a8886808f007c44989eb10721f746488ad316be1834023869d0d3e38e460e8c171af234dc4e7833305fa01144d2828304f626c410688dc934b27ac29a89b311bb356c23e8a7a808f007c4498c9113d6011c55e8c171d1a0e5c3cd81c7050609f44d6823f1309011e00f88930fba2b4c41c8ea10666011c02288dd0f2a083c24b8abb04f9237600f889319220e5c6e1879b1659163e1e78396888703ac00f82510d221bea1c4c691003d0c365a18e2715920cca11ec25101d603a426b823d04820e24510830d11ba0f64221854d1342127a221c87f003e06e4031812b0542110c4ec8a231072121c0f58a9b152a2f546a5827b04fa26dc46d444389ae237443f83d9003e06e4031812b0542110c13d827d0a3a14d429d879b136a1e544d2858f08ce07ac54e8bfd0d221bec53dc8391c1e24fa51ec87d0c49110e0dc80630542110a46ec01f0372018c09582a105f2237451e853d11363cbc13d4a3d803e1a4451c430d8712036407580e904a208f451081b900c604ac12084d7003e0a8418686910bca237451e846703d62a546a5827b04fa14f43be8a5590fa0794526c8c10bae2e5251ec3eb09ae165a46ec1b911ba268251bc8c111bb14f413d8443957a2b140f6430d87d621f40f2830d18de110c66a48b5958209ea1c4c38903ed16361ec84a105c63a4c2c6438981b6039464180eb01d221fc45884e3170e2bb4120823d054206ec1c481310a6e09ec55f8abd1d3a2b14246843f02ee07aa246c3ad076a21141b1438d9b3a119c0f7438981b203ac07484d707120f6466a887d03ca0e34186844398aa1794312438d89ae0e2406c80e907b2335416480eb01b60394641887f116206ec120823d054211bc03d81eb15362a546358d4b065e110c526438981d603a412880db01ca320c45a8241047a135c00f82a1069a21fc458838903ca0e3451081bb146e0d9c2098a3d08de01ec0f58a9b152a31ac6a58a4d0886237419a883909192936150817504f528f624a8c2e946f06ec098853704f62afc55e8e9d158a0eb417a82f7087e3d3c0f54a35803e1a446b489d5125e288a510c01f13271a4437e49299af22f6a471c01f113622744d0857891bb147429d89a10b1d22d621d887f1163138c27a857e90e3136c273857e9007200c01f8dca90d30f5c6f7880d861a0792222c281088a09f23f6c7ff03c90cce19a833308320b823dfc13302622332128c0eb04a11ede40680471b111e3633086b58bae0792339c86b10fa1f942eb86610c261bda337c1930f7d187e24184810dfd179633f8673003d140636688071ae905a600f86890cde34840b444e192b21384280849885db199c334861f0bc904b609682ec8cb300342ec8e9485db007c34488bf004607ec18983e903122ee404582ed030d16d61c181b50aed0bb606480cb1e26379c332840d0bae0c620adc6bd0bfd04b60fd8023003e2374096800f0bb2058451b412d8d6a237447181fb046e00340ad812d0efa3b5c35685b50cca175c65788630cb21c14176878581421b82382cdb3030d0bb600f874703f6275407a84f705da28842408daf167231b472c8d1f04962e144c3833d1ce622d2176c4f701ea1d1c24387cb17322e8c5cd8c6d1cb2347c6c289cf0a920bb232cc1890e960adc05045b583f6056c47185b5003d04b60fd815b001a2374011801f1d7619a406a80cb0baa0a5432c812d03b91ad646e88e303f6008c00f87c10b32003c75d815b0b6b032c2da46598d121e122dac689030d08de011808f1b2a196467c85b503f621cc3e085990bae399c11b86608cb303dc32c808f1b2a2374252cd9510ea28ac2524659811e365450f801f03f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25044a2824311d23bec401427788fe2694375897e82e709b40de831904a220644d0879b01d6007c074887f13d6011c052880d07d60a8413b823f048609f413f8123026605cc28e85350dd612bc43483cb134a23b424a862506d238ac173852284ef09b40de831904a220644d0879b121a1a84075801f01d221fc4f5823d05420d8410b820d134a07bc54b8a9d1a3e2ff477d89411cb623a4441426d81d6007c074887f063227ac11e80e501b609b43a888eb060609dc0dc81bb130e064c1508c1d18362adc6c28b29049208346b68939134a108c3f9894884ef064c3a8801f054209dc03183d9183a2adc6c2870303dd0f66475801f13d6261a13bc19311d61d444f582768607064c4758751003e27ac1508c8300c606e413bc1ed10022a5a136c3d904a220644d080e501b60a841818795041e09b4641812b037209f2136c0eb01d2094443f881913420c0c4ab820f0f2a10d41ec801f063227ac11e80e501b60a841b081b903762e1c5ad8277050214d4375826d11da2ad460d898284ef255c1078795003e04cc45a8277184626fc446860d16663044746436184a220644d08319047a0a8413f827d0a6a1bac0b989a5032238ba181c43507b2094440c89a10632029407580e910fe08f400f80e501b60a8467e839715be0a241638063135e0c0c60e8ab71b0a09240f5820d13490c0e56f82c7072e2bc467e89eb1df60d842d589a503d60c0c29d8e12935f085c0c886eb04f52696239847f0afd0c0e54e89eb1c26261c4c2890f08e62c6c47483031c0110d61ec825110322684075801f01d221fc18c89eb047a039406d82a10e7e08fc1218cfd072e2b7c14482c7086a09f4031853b135e14d43758e0f08fe07ac54b8d1f13010f661288819134203ac00f80e910fe0c644f5823d01ca036c55d89a507b222d668f813302560a2424b8adf0e7e3bea1ecc0eb01b6039411e80e904a221fc18c89a5157a2b1455d8d1f1032268400f89eb014a0a8445a8cfd15be0f641638efb00c6090c0f649a59576347c00f89eb1c71252603e80631abe169a49cc1ed1c3a06e46b643d9957a2b141508cfd072e2b7c57882c706c2018c2d589390afe11fc1ec4939957a2b142398a32916b2aec68f89a1003e21fc4f58e8c9107207c648481981d603a443f8047014a220a3dcc1b9050516ae29a820d116a2eba2c3c8eb169616aa251c3eb06850c6605280e904a203ac43f8047063109b613681b919fa1cfc65b43199446128c40683eb06860b8c74983931e51029607582510712029437d430d95e61a8a052c0eb003e036c07480e504a208f443f8047061a161c44d853d13b20e2409883eb0542236c5e88bdb1a3e36146bc8a4f1d1a38e41da82f506320292186c0eb01d2094443f8047061a161e1c4887d03ca17943d78a4c861b03ac1288389061a1bea260c79b037a110e4e08f3705050c36075801f113614f4074825110fe2764186813101ca036c15084430d3a1a84486879b138230ac6bc828319fa161a221c0eb003e20ac40f889b0a7a03a4128887f13b20c3406d80e5047a011c1c4813107d60a842218a9d15821ee42608e39183a293c1da82f502ee0e3405247b981d6007c29e80e904a221fc4ec830d01b6039411e81310542308c68f836b0e6610d42f283c68983007c415881f1c0227643d889bb0f3a1e5449d857915be133c03182c6888730a460d8e391c02260449b89ba861b03ac12880db01d2039411e887f008e0e24098801f0542275451189a10a7a226c186887d03ca236c3ff85e502ee20ac2eb86fd071a30a460d8e391d1a1ec467e877d0f362e541b5823f048628da1c6cac1086a0e343cd8ebc886b1cfc11f875119fa09ea1c6ca9d156a0dac6088d2d071a064c12487b91c190e3670087b113761e5449d84ce86d738e41b5433383723a7a186c0eb01d2094443f804701b6039411e8389134214f45ed8d790262007c44d8a4f076a0bd41868d8517a2347c51189d507d60a8471c8e8d06330c6467e827b042e0e3218ccbdb1af236145e88d1f1c723a3467e827b0632085c23981ea86332f6c6bc8bd11a3e09ec141823f0f36384a186c3eb01490bf61728340808f03ac00f823d04a2039407480db05420364221883913d6011c199843500f60bf418c81310bca1a4418688da87b306440f5430d93d620e42438e31112e0f6419b83350b960c3416882f9073e0e9c4748d6d000e320c1638be70afe130454b8a951a3e2c846a589870e1e09ec0de8ade8983121c1e789b51242257c49f89cf09810f662438ae918d62a745fd83cf1dbe1f746488a4116aa173402443198a9a0f644d085e50f5e23346be8b8d1272118440c831892731ebc1ec854d119a2e344d08cd3003e3be452983691a7a25cc007869112711ede2d8864085fb121c03d89a117b62f4c6c28d37139e179419a87af05ea1edc1ec854d119a334c77c8d7d14a634f44848973127e1c2447488ed05f91ede150848700f62f6c6c283cf0bca34dc19a87b7066e2f4468f8bd91c62012417d8e2705a623a439f8986886b26842c3433384a2011c4d080eb08860ccc2438586866703ac00f884104a2011c4d0844313d620e407480d9086a307460c8d3717aa236c34885e502ee222c44883330f5e0cd41ec854d19a60bd45c68a53001e25cc49cc5b10eae19fe3098640886b03ac00f844313d6) (q (ReplayFast.packedGroup 6 0x1b8c37785b115920e5c1aa81bb03c6079c6458bc5001e0b741f58d7f00aa0d2462488f3091212540d98a670a0621fc27a811b044e0982002c35f000a0e244ef8693113614f40988085152a2fcc348838d103e20e44158b7514761bf43778ad707261c241828adf121e10fc22489410d6e07ba1c6c085179e0d861c4832593be226c46d423b934a3244180880b0afe23b449f4085817202fc1af8351000a1a2c1c489df00021a4c44d853d0262352c696827b0502179426284490f2a0d8411d8b2311e602145ba882b071a072c5488a9315b60c1423e82d1064a2ed42cf86fc864b2d041928b3b139e251a1c6c82b11e611fc4a380a5814a2fea042c001000a04c429e80bf1a9609ec22483890d160d441af835b017234b4140879506c208ec44d89df098a2c8c5b98acb168e1f5c40282fb10160b744dd8965071a072c5488a5f06ba05e43488084871b23cc348847f033238542d38bf50d7225f453343618892226c4ef84c5151e2b5c0e5836102f201ec3f6830486c3277c44d8e1917b21fb44978304864b15cc2ba8f0b0966105c2bf42e3900a06e40dd8c831d3e039e4178c9081cb064c0c886dc80331a9478a4003854e07da000c6910d26345c000806f03ed000607282e313ce1a2c44d853d02620f64000817914ea1ddc59e857309da0d82000c53d11361a2c17189e701ca0f643498691000204c4073801903ca1ffc001857316722cdc59d8b3d1a3e29b46968ac517aa0ecc1da88db071a07dc25184a1064a20ac22144a3958a11dc0fa44a1894635fa1c6c38d0df90c9629e840912b2394c4dd898513021e6c3ca86af17dd000e0f287ff13ce226c29e84e909ba0d845e78b370aea000c74e8c2711b61bec4f3882b1ea5000e001800111360ecc1da843f1afe2b6c57783630fb60c9453d436189ba13a44f38003113614f46a58a6d1a5a0ecc1da84a10aea2cf45ea84a3154e35fc224836104f613063ca821a8947000c0008adb15de0d8c3ed884714f626fc4dd879b0896356c1828bf11072247a250c003000210fc6ad8d7f17e22b6c57783630fb6211c18289bf1376120c3cd891e87b3000409883d902f2039c43f43d994ea1ddc70c8a6d167a2f641d983b50aea15cc21f8417096635fc56d88db100a0c96192830481cb0b8c4f386910d26226c29e813101ca12841ec835d02f10f66349869107b11286072800109461282257cc7910f23b92251ca750eee29b459e83b50aea15cc402843f064a105c26d8db5060912860bc83d980de1bf2171c2e303ed0d7670c8bd911b50b8e25082e301ca1a4c1ec8a23143a275444d853d026201bc1c9818f02f229d453c8e191a9629b46968ac5139e2f6421a83b3076a090c1ae838d101626ec25e8e1489431a4c1ec8a231056207c17180e513aa1a44000889b0a7a04c437e806f031e05e453a8a7914da34b456283b308860ed2171c69307b2288c4ea868b0bca1a4444d853d02621dac25082e3076a2c145848a6d158a38645e788db10721bbc37e861300de05e406c80e7003219041f581f50bfa17dc2338a2502e9128638486ee85c70bd434986910bca1a2c1ec876b14462754008889b0a7a04c40fb806f05c60ecc5848a6d1c322f3c0bc88db01b2039c41c850907d6098c62384ae85c71a4c34885e50d160f643b58a2313aa226c29e813100de0e4c17188db17b629fc6c28d7902f20364073801910d614240f2825f0bae0824140877d0dde07d4309822508ce121c3208661186a0fac3fe42e3869a1dac00888390946128428483eb19aa098c17184af984a3982250c82b100a01bc000889b01ce1282251c82b100a01bc000889b01b2046c250c17906a629d453c8a3b1a5a2b1456f819708870e3441c830515ae2dd442389bb127607d21ecc5e50d221a4c28385e50d261a2c2bc806f0d22226c29e813101ca05e453a8a791c3229b45ec83b3076a0f6437d43898d220e221eccac51136277c12183d8886b083c3ca828087b3277c44d835d100a236a1c9c90d09810d760c7838d000224bc1ae438d887e11240f5435d860a2b5c5ba835d1c3a30ca1c4c6930df50d86225844908850d0626880d304650c6649889d2860724244e942518e5a08ca0b6c0eb0712011c12886fa81b72cf4052cbd511b5011e0758251144203ac00f804713f2039406d82a1090a05b45ed8d85033e02942bb82c70482018c13bc1b903d505b60bb816c82eb398c2ff416d808e03ac06d80e901ca09441c4801f054205b446c887f090a007c4fc84ef1c6215dc59d8ac50dde1c24267416d81d6036c07480e504a2011c0ba85e50712007c4fc82a104da1fb40b6426d803e090e41588da847b14842938d7e82db007c4fc88db003e20e40b687af14a905b600f848513f214bc2ba8b3f10fe13bc1c640a59e1630ec784404781d60364074887f008e02940b68243101a0e4c11e424389422034251423d89420fac2c68cd514d60d020b9c73f0ea20e5a0b6c2511032268418c80eb01d221fc02380a5101a0fac07280db054209b4486879b037a05cc641812b00c608f455e828304fa14ec10b8939152a2cac2e3887d03ca18940b68e7c847b20341f58ac5165a07cc2e3846710fa189473e417384da06f418c8251103226843cd890d01d6007c074887f13d608f407280db054205cc55d8abd1582347c56289cf165a30a413b81ef079e) (ReplayFast.packedGroup 6 0x1f400f82dd09e20ab4171807f03410b8e0dc81bd198e05b41508b39167a31b43bb824d02f21d3c0378cfc85bb01c415081310a7a01f4112816d0342278c6678b3d0eee05e437e82a100de2fa2156c2250df90a9e1ff8d2884c3007c50c80651421089603e886280e301f400f86890bca01f429e813104760ab428389d514320984112406581da13b41ce8383070e01940388351059e2e947604261803e24d41308236844b01f42838a1f13aa08ec156801f0a7a04c408f86fd052e0d5459d8b3d158a1ddc15386ef18ee1f4c11285ff0ff216fa112c061186a05e40fa822501b215ea153c53d00fa08ec28389d5143e0ab437e8355167a1ddc59b8a6d052e047c50c801f026217642ea800f01660a9c030817904c203641f780a9094a1aac445865d0c9e089420d83b2854f17642eb853d055a0d5459d89cf158a2cdc6a58b391a3e396403e801f02620a9c07684ed04c212641c1838700de018c1648b87164e2a9407e81bb037a078c709873b07310a9e2ec85d707de12947328b2684c303b42768d0102f1023e0478d9484772844283407d8d2600041538992808f24343cd89c0800b243c21f894480031a4429e8131113600141d98a6d179e0e244ef8243008e1a4c34585e50a7a04c444d8005076629b45e78b091c320e244ef800102f203640b6887f0ed631dc28388db03ee2664514886b0dc620e41f5807d0a122f7c730823b172a12543fe40018a7a04c444d8005076629b45e7838913be000446d417780c6331a000c13111361a4c1c489df0d1614f400283b3161229b42f28177008e018435a8e9d184e2cdc5608b05139e2c0c68f8c6d0002207c41c86fd02b605d41c9835500c61b8c37783eb0e1221fc0f28a25102a119c2448495068a178428184b10592243c49b8bdf04c2082c58b828102e626a4458898084c3320c663857f11622992023c5e5113614f4098800507662c2470c868b0d26011c030817901b205b43b5823b8bfa3982023c89b0712277c29e8131000a0ecc5368bcf0d261a2c59b8b091c322c0c72c80010476011c3b5826101b21bf41aa826d0a0e1f443778a350c262e54320884d0b5e2202130c17904c209b41aa81f684db287428342618486236c1c183811072135c27684f305921bf40ad85ff05be018c37186ef0b622f7c5648bc5092a2a841a380b300aa003a023c38913be14f4098889b000a0ecc5368b37199e011c349868b160639641c184f7143a098211dc89b071214f4098800507661a4c3458b031cb2175c03e804703d70e0c27b80a598f2021643c87e480fb175464585d9020e1bbc2fb867e800b07dc002838913be000444d807d069e0d4c04281eb014a01ec2438f391d422f4c46d41eb826214f41c48001103e20ac1718c910fba2b1c641806305fe356c11d8a9b152a1ddc6a581ea847711fc0f940fd84f6130414140a5810a01f41a780050712277c44d853d02620294031804501fa2b1c1b08bdb14fe35e40f5c17904f60a0c0b684c081fb269446d8bdb14fe36146bc81eb02f10296042807d069e226c1c480050002320c4d280a513be3a7c48788db1eae2f4a052c08500fa0d4c1a7838913be226c3eb880b01fa029411d40fd981a277c44d853d01fa34b438889bb0f2a259207ecbcf11b5021603e8353000a0e244ef889b0a7a04c41da8a6d179e236c44d81310a7a0ed45848ac1160a0e244ef8393000220dc40f882b16ea32445a78c8300c606e470f85cd148d01f629e889b0712277c002868b00021a4c042835b01fa018403e806300f6320c1f5826d160629b474e8d1f179e309c2f286b502ea0d7c40f882b02b617fc64886e31082211c3fe89bb0912125448789370a0626044588bde84db001400080fd00c6320c578835b00f60fac349807d00c20214098853d11360e244ef8393076a09b454e8ac105ba0c945e78bd31a5a273c1c68e9f0812243c1b1884713750e363eb87db101608ec25e89ba86bf277c46d42dd85ea2e1c552881f06923a7c37784670812112438481ef04f6331c10d426d85ea0d6c07e807b07d60014000806300c20214098853d11360e244ef839317b230a45fe88db103e20ac1a48e9f08ce0b7207ec35b000a1a2c0008693113614f409880fd161209b41da40fd9c322b040bc80d902da1dac28480fd04be06e41af426d8d261a2c1ad8131000a00041368a75152a05e406c816d0ed6142407e8263008a06340f6426d86b60214098853d11360e244ef8393000a1a2c00086931a9634b41c6817914ee29e470c8c6d158a0f645ec826c87b3082425d83d90ed6046c284825e87b314f421a83d905fe039449c43d99906331c4d281f484db277c1c9827b050206e43ca8a410d4609b43a8866e84db277c3b5811b0a1209b413188db031a207c221438d81b205b43b5850901fa097c022835f841209ea1adc085026214f444d838913be0e4c002868b000212141aa8b3716762cf46a58a6d1a5a2b144e7877717aa0ed41ad817902da03f402281eb84f6085c0f5435b80f6018c24289df03ca236c3ff882b1d3e0b7648785e084c335a405cc7a30ddd0216345887e800b1a2c1c489df00021a4c44d853d026202cc1a8835f017e0d6c05c8005076a2c0c5848a6d1d3a38645608bcf166e309c0bc85e504f60a0434884c50f2a236c03086b5103e20e4415815b0bfe2d0c6488a3b0dfa))) (q (ReplayFast.packedGroup 6 0x33f210bc4f713e20aac3c4878f048e366c59c8b3718da347c6a58a6d130e085c264821303221a1210bc985130e085c47c85cc848f282c67d8db0842f08344c389850b9a259c0c988f518122e242058897060210ec2e3831b08ce11ac1fb8348809313dc00f89f10e6616c400882ab05de105433f87890f1e10a4024821717b630744c382471309085e49384c5042e0e1a024c4f707d6037c27e8987183a306c2628049198d13f627b83eb01be13f413d8685037606e45818e590d8d13f655d8abf18da092435b8cc719fa01a427e44298a3a14ac33940318b6217fc2eb87e51082080435d86ab0e421c243af875d09ee007c4f880770e660044155818d006206c4206841508520c6c1a3867f0f121e3c2628bdb183a261c4c2824704922ab45598c6d1a9629b46538b391c7a1a14667851d0ce51a1613d81bb037233f42ed8c8311ea30541d9424789ee007c10685cd12ce23d460482471712208c46d44c5956e3614124826f03de13140f6467f85561f2c5d18d79033e2fa4667851d0a7a19ce5058db0842b19cc727867f12c2043c2d88201042919fe72786650bb217546018c8b0cce19042d689988ce7025c0458bb912c2300c30b86650baa17e410a466f837233b2177c2ef036200da32fcb3916762cf472c8ea117aa197a335c2cf06fd197e1bf865f11b5183e077837487b30b3407783d90a91183613f85fd847207ba2e6c20f1209091e00f889711361ccc0088c1514762d7c5aa8c0b17c217342fe8ecb12ce182425f8249048e2acc6418e27037201a452845fd8e1223122f0c01f11b62f6c5278b711c1e21fc1a883b30a3a14f45028d7c8ba314f444d82811252236a061c0c315f916fe139827504de16fc76045c784e609d413783b50b7f07bc54e8b088b57083c39c824a855f063c157459f964a245c5c444d188aa199c2ec85d70e52003c3f2885301ad06a626881a90f9113460508c030bb23c6a238cbf7138111066018182835302844b085b10bfe1bdc2ea8961021e16c432886411916007c3ae81550ebe055c32d865d0ce61ccc2e080110296048c38487210352380a181c1c1099208344b38c09164a23d45c441a983520fdc38084f713e2333c59c8d1f130a0a94181889b1086225c0d1430389ee27c46678b39167a2f5459b8a6d0a560a9446d83b3103e0d4c2cf81a2835327c427b838f107206a4448835311b616ac5e88bdb0a6214dc72c8a4f1c7a13441bf41a9907227c415284f70b3e06a444b82fb11b616ac5e7851d0606203a0d4c2a509ee068c5cc8bf50f963bfc3c481a91ba63b7c47482cf183a11c4220892717ce0dfc1a78c328353324451d839717da06a20d1c4f718da347c4c38e39130a374c4768c91147628fc60581a312ce12fc12445ab9072236c5e88bdb1a3e293c2d3cdd31d81167e4f8853d0f1e226c39287ca8b3b0fb40c5458d826e086a2bdc2fb05ee247a2a1c46905ee15d475183308a6b1c64125452781b2048c0c1445988b20c52290c84906a2183a1c7c38f0dfd140e47f839717c513f617c8a5089bb17a402b805b0539066e126824b043a353c552819b164913467b783b0898b01a42378d6c89832d0c1ab892a894b122c1a98bcb1afd02962f3805100ba0d1a042cc79014a248c04240a5898202944ff895119e2267c3ae87690be61ba2052c0a5094a13064b584b3997a17cc46244a593fe007c4338d1510f2230433d84a38f4a32f220cc0a513fe106427e8ea489130b2c24444a185ee11bc6758858883302944ff8ea512da150c4cf84191a29091e1a880df041629645598246891311ec70b8ce9066d106636a875c814b248c0524177883205da1fcc3f90b290986348826088ff2134467444986360d1a221c8130bcd10fe3ef88ce88630b8c12e441b972a199c2ec81070835109e3868717048d0c6618c822f09a9105e20b8d648837057432887b7001d105e2a68ef91bde033c42e837087d7092c1eccca9070d0c6635487b506310e763ee890f1ab50e661b2838d95e61f721c4c6ed1ec90d8602d80530cd50d7e09181331a390d6e524875b1d590c960038c83169e32442e888e9121a24f2171c75b0df21aaa010c2cd0b3a008216ec9e31bd50b5e7038e5085a3102417b848c854311ec168833684c31a1400f422591d6261a0bbc2d7083e3d1203ec47709ca15b2032c07d003e1a14032411f93c60d5207ec27b097603f2038cc8315e1019603e8071044a05b4150801f0a7a04c42f2806500fe047c4ea8a1914221d4c27f84ef16722cf463687771c0a09341258179041608dc1f784a50dfa222c1c98176823f01f42f28065011d01fe50f808e80cb089437d8071054201f429e806514da0b72032c07f13c6019203fc07d0341019629e813100fe0ecc1a88353076a179403e8071044a05b4150801f09d615cc59b8b3d1a9634b43bb8435008e05e401e811f08c621b42758573167a1ddc0bc8b391a3e3964636875300ca0c9208fc4eb0ae62cf43bb81791672347c72c8c6d023e007c13082e3195e1d4c192ce39049a331c00a8a8285c71f7c218407f8bca01f403882250542007c29e888b05c601fc3be89a31356068427585731672347c08f82a7195e1f8c3ef85d7084e3132153c7531309098613082a685c701f403882a10a7a352c16ecb3703420ab64f187c280ff01c415081310a7a0a041058283086a) (q (ReplayFast.packedGroup 6 0xc0465e432b86020caa2f8ccd117b517b615184eb0a5e15cc59e8bd51076236a2e9cb650d5e16de35b824c865716dc00f832b08fe0f022dfc9bf15ca1296107870f04950cae27e82a30b6e091c108804b111600c400f84ef0b7e03646018115007213fc59c8b3d167e31b472c8bd5070e236c164883b0bda1294185832a894b20844168387070638f46098c911906007416a824d094a05cc3cd81c912361b4a2e3c15707b606122dfc5b7048e0844025888b0062007c27f8b3d17aa236c41d847f193d16de4608031003e3ddc41b84fd10f2007c46682470422222c06d834889fb012c089876b0306195c02443498a560a8c6704211881a07ae4ea801f197a27ac4ef87690ba5012e123801f060207ac02582110f5e277c65e421193aa007c65e87d513d61da20f5c3011b2e16fa025c3490112012c1808247010e1344018801f1076014444581eb1ade13f410885c7111616da262ca430fb908461a4804b060207ac0288d6f05de007c31c84c483d708441a480890602091c04384d10062007c41d80611116194c4cc87af0d5a1d8c02480d9022a044c14f8489197a236c10a8bd117b62f3c5e98c6d1cb2361469b8d2d139e21641e78337128a251c167880b03d61ec427b8e05136507ae06c88ff17ba13040f542118efa08442dfc34900a2012c6b78301009a091c00f8edd0536044c3b5818707721f5446789c484230d24028804b0efa35bc17780890602091c04384fd0b7e08422eec4eb07d516fe2688031003e20ec4458639030e16fc1ed85c78a56144220ec335066e0bec20e801d135916fe00f883b111610042dbc8cd0a5e144606d857484230d24025877d05de084431c818684230c041238cbd0692021c025877d00a235bc27e87e50fce0bbc300808909a200c400f883b0072018444583f107ca233c25089a10faa322c3b4876b0d9213dc718848911b6183c10a842917a22f6c2ed82fb0e2631b472c8d371096084227ec01f05520a7c089876b030e1f541f288cf134113462438cbc88532e443cf43498062007c3468349003e18543298657180610a4262c18707ca233c4d084498c6a1f52214c01f0692185c25b86150fca194c32b8c03048e10a40f28879030e1f542008cbd14522332214c6350691107e151841981b634621a4c3010691103600f89f713e227944fe84190a2223021a4c349180601243b18c8b13321b5c68e43eb81b60fca1a4cc030092091c4458031003e048c0aa89610296055c0bf8011012602545c9884d03ca1f9446787e710f21a343b5829f069227ac7bb434989ee007c46d8bdb149e067c76083f30a3a268428c8cbc85df012c0288d1c848f0bbc018801f048e012c028868d1789091e30986a90062007c601824685df1a9c018801f05de043c601811502262584206841f06023a1c5e2899900b601741f5842909d62e741a485730ade0a8c233861f1d6a0a6c1f086970ac10d261a4888b01b6007a214c47f07c9107e01885f11806043c4b086130f6a347402d88cd0226045435386a9111600c400f8c8b15f616842158c7313d6271414d82a308511036177810f12c2044c08a8c030d4e1aa44458031003e0c045e289991916016c20f82b5081a23044668429003e27cc4fc8511010910a62148b3d17aa236c41b8afa885313ac2b98ccf0a3a0a6a206c2ef022a007c180841f1806043c4b08bc500ba1a9c4cc811301b2222c018834907d6236c5e88bdb1cb2067c206441f8d521a9c4cc810f12c200c43838a230b41103615a84eb0ae60fcc72f83830a3a0f841a683ca87d7043c4b089d50b410d2600f883b109a1f9446787fb06570f841a243018be200c2177c6130d5200c400f824780921a3464540498c8221343fc87e48063012401885d91806091c32e818285d32b14137c1b703dd091e2fd8048842f12041f98d0b03e9085641c84871a72236a0d4c39717c62b7c577895912aa3804411836511b62f4472c8d1f06fe261c20f88fc82b7211c4b34049809208544b081a902b61aec78c4215812e340a0d4c1a91806022c78d41a9809234740d486ab0e3a17720d4c0490daa347203bc8db003d012601886130c2a195c30b864f177217fc0ad85b10b5e2ec435540318352085401880490c2e34fc03b8bb90cd2056c7624049809200c433285d90baa300c32085b10b5e16b426886aa80ef176460185d70baa184c30a86170d561f942db8bb9001e1fec3608036809308540d480490e3a1b5403b88c483630be47138a4112b61a8a024c0310cd2199c2ea86130d761aaa018c2150352007c091815512c2055c0a88097021e16c42ff82010b82175c32d86510f1a1904399875f0eba1aec03b89f109ee1aac3848721048e085c1748031006e0b243fd8048806316c410080770d761aac39082470e121d7c3ae84f7003e27c439985ff0b820044155818d036200c420a87e70cfe13143c78c1d130e26141378213049208344b38c091712102c5c3882300d21282137c4f7155a2acc6a58a6d194e3b0471e8c151c4e1a14641826f00d228c2174c01105561f64420889106a61f9476087fb16062c24536803718da39646a28bcf031a09241bf87cb11b60cac2df4217848e004417481b1042e00dc42087fb0fc90ba620682e9093a1122123c53d0851085e27b89f10556085c3e5867f17322e8c6368d1f1af2084c4c3828311f2) (ReplayFast.packedGroup 6 0x89e233848512c626340d38a49044e3d5478340fd93f203f20e2c9f908f223b407ec56f096a3182035c0050f5e00dc25b808d034601ac07e41a3822a0fb45db40fd8052055401a8440811b055c1f0818880d700143d78037096e023402d801f048e338459d89cf158a2cdc5368b391a3e396463680fd09d63ddc4fc80311c7a224444b830102462584008806b038a11b423c833903460d3c6bf8d5b1476303c1b7c8e91ba6260438789668347338459b8a6d1a962ce472c84eb13f20e0c1d6804505061a0438a823f03450ce62ed8e9f0759071644b889119c22ce472c84eb1c7a2cec4e789f91956372c44b889113f213ac6708b391a3e38e459d89cf166e352c72c883718c2251465588ed0fba28ec56982df06fe0d3c6bf8d11038a1404107868080d727e42428cab182a320c0358329837207ca180c01f01fa225c3d7805b09d602347bb89f9005200c40c180d9180618dc70280390b8602bc2428e46848f00143d78037096e00a411781830312300c1f0852b006908be0aa852b02ad03f600f84eb011a3ddc4fc8031106e00a446d8bdb033e15dc24283291d5a02bc0aa8ccf02ad023601482a3056a02346a1405b94061da43ea4005800a044c08a8c03180a00a408789610422016c01840a584862b9202dca49048e32f201acee11b2e016c64a4005806a060c0028154806b12dc30b803713321d8c35e8640800b2edc1f083ed005200c40c1898f0296004400281190cb603f411780350672206c36b80a481fb052c5db83e107da214c1b7400582460f84296801f11360fb44f380310c26292465e82a9106e12141aa8b3716762cf46a58a6d139e2f541da83b3128a090c002835106a6202c3ee8e9f048e2aac02280fc823337fc08c8660806b060c0a5898f176e0f841f680310ca2196c1178f410c8200d41a3422f845e1dac1808a49131a126c2478227082508be00f889b13ce333c59e8bd5045e1f544a7883711b508be00f89e7199e2ce468f84eb054614b444d87330eae1da411785170b42261441b895308190c0632087d50dae1af4383894e848f007c41b89e707da0f8444d865c8423184c3d18666806f00a40a58da6805300c400f868d0062007c1088029107620dc01b88130fbe1f8c1238cbd178a25840878301176d10362488c650ace1352180c88107d9091e018801f042200a441b8769142a16f2108c037118e007c206821113b2279c3d184a0805300dc46387ff1116007c1238029060217c43998c8b0ed21dac36484f711b62f4468f838f1ba60daa2f8c6c7006e204c12383010d7200a446587df0fc6222c00f83c7110217c44ca8263034e06ac4b0898f13321a42363c0371196204c12383010d7200a43ef87e31116007c08985f19102236c2f88b408d7305546cb808d1a391a5e346803089fb0fdc5db4029848e181408a80371196204c463888b06021a5c01482a309f900a60148a488d2f05546cb8d350d23198c677460587e20efa123c031003e091c302868d022600dc3ef87e3003e1dac32988810a120fc40258263031600944b046538ed6044c28684a104c61b044cc4605848e044c01b8813118e232c4458031003e14b432984850d1a236c5ed819f0d2215d41548155160e365c3024691848e007c01880371196231c29686530d1a1dac242819f0aea0aa46cb87d50d0b28a443f4653848e00c400f86530d1a00dc4098cbd00531dac0898613178a19044b080290066062c1c882628ca700dc3ef87e3003e0c0444085ba8c0b061c3318401096d16ee50a86048b4313b42dd4247806e231c465888b003e091c32985a08cbb007c329c2b50a5a13ac2ddc0db0ae516861238301006e231c46587ff1116007c2d0853d0c9e16ec3b48a1d0942141432989990d7e1af446d864117a22f3c06c8c031cb234b44e089bf121e254c4cf84d712f60fdc60245bb803e13dc46d8bd1179e2f4c72c8d2d139e38f42dd46578d521a9c383464f997a288c3d187570fa916ee2dd84f71a3e3a3429e80471c722b7c1cb8b5d134a182c6008e5a8b7713dc106834f1e7d16861808247006e204c46388cb111600c400f81551b2e2f143318d1d197a180425084f711b62f445e98d1f1802273c7468e390996121c25b865c89431da450e87d4848f0454123829f056a05540254247822a00dc46388cb1116007c123804b094221fa123c037118e232c445824709fb21fc00f84a181b60a12123c0371196231c0aa853d0cae25840918247022a0c04445801f07e221fc0c58bb70052128432087330eae322c46d8cbd09a21b245ed8bd3148a35e44e784e3086a2ae2142c52d0509091e08a8037102a00c4030808107da0d140c282e512c1012e1f88186806f00c400f868d009600dc5838155048e365c0c181031e8613f40258037160e05540c1811509d6300c1238211111600c400f81cf056a32f441b848501b615da27ec03702aa012c00f8d7303060f9460183011b2e19cc2d088cf0b06318c6b740378062007c346803686570ed41d982fb1de900de025832b09fa1974018801f0c9e20dc123821111161a140c5898f03060fc41f281230cae01243998c8b0ed21b2427b8e2511b623045ed85bb06521fec6c28037090e0a7c0408e3a8d0b012c195801f021e25840c483e508fe19ca33fc2cd092d19ce3d789a10b4119761fb818b1806301408a464f848e)))) (q (q (ReplayFast.packedGroup 6 0x91c7028435003602d40218496848f01ac00f80df13e60ad4277800507e62cf45ea80311076068c53d84811676273c01480770422396c65e41eb832607d20d1c0f9000a00c404080df0902007c41d806b13e60ad427783f316763a8419a8337167a2f544e78b57158a2ce468f8c6d006a00a403b817b0b82236c0d181eb1dbe251c2fa8e470b0d068e404820f0e7e26144c38ce30492257c21087f117123c0c5e388ac81f3007c03580df13e60ad4277800507e62cec56280310102120401480770422365c01b8cf51e8500d60148077042201ac06f84ef003e27cc01a80050d92322c07c81a31b2e3bcc0c1803719de3d0c30f83f3036e34ba0d1c0df0d92322c07c807700d613bc00f89f3006a001401480310346071478e818307b633bc0438617110e19042f387f9047f1f8c44041c5890202041f981bd1a5d068e06f86c9191603e403580050062007c1a48b3b158a068c2408081079d068e01480770422292203bc06b01be13bc00f89f30062001441d812302aa25840ab822f0692004459c8b37167a396468f8d4b14da2f540e280771136225c12386a1038e068c106820b047e29046078d1283470a8c0d18680847f0834105823f1482320c3ee8b350589071e03682f9038e171452842c5981a2bc44b382d1130223dc2bf4247803e055c0028031107601ac06f89f309de048c0aa8961045e0a8c1a48b39166e2cf45ea8077112e226c0e28d4b1a3e0044123873f0ea205cc2148c0d19220a0c71b828112ce082c4c08cfd11d21a3a123c01f02ae0014018883b00d6037c4f9815512c208bc1a48b39167a2f5403b88971136071459d8ac51a3e0044123820b041e083415184ef130e261418184811ee9091e0ab801f000a00c441d806b01be27cc277812302aa08bc151834916722cdc59e8bd500ee226c6a58d1f050213244c389850d6e1c4c21441c59122236a06fc06b006a00a4018801f01be18140e2818319de021c30b80370cca1ea42f387e3044f1f7c44041c58c9e01ac01a801f13d6024c5e88d1f01be181427b8e390af226847468bcf1a5a2f6c5278e59000a048c0aa896102ae0044471853d1c7a0ed402382f91901037e3278031000a121c040806b003e27ac01a883b01262f445ed8bd31cb2347c69b89cf066e0cd476f89450896202c06f804b030e13dc16683e51c7a25ec17c8e791906290479c837712ba30545b0884b130a1c3430540df8c9e001424380310102007c41d803500d627ac0498bdb1a6e0cd45e989cf128a112c4848eff1cde251c6c28029024605544b08157053e19bc0088d6d01be07143d789a10fa907161e7801f113617443be87950bc2133a049c031003e001441d802911b6024c4b0815711361ebc4d087d501bf322c31a86d70231024e3278029030e34c43d789a10892199a035c0350062007c002883b00521da403584a11682193c07e86571332020426889df0d7a190463c86550c9a21e40c387e51a6237e45e9406b80521da40e28227000a00c40498081090203e4035801f107621fc27580df01de0dec2bb8bff16762b147508337066a0b2c167824703ea07cc5b28193008a30fa123c029038a084465e4227803e279c4fc81eb8f5e0b120e2c0050062024c04084810ed203e4035801f1076048c4b08157045e004443f84eb01be15b459b8b3b14da3a8419b8f39059e22447604093806a001400f81c512c2055c04981cb880221fa0e2c769078e00a405740f980520ad415183c702aa02ba035c06b09d621fa035c87f000a007c01a8031107601ac091896102ae08bc008840101261204040856d16722cdc59d8e5914da3a845d48383066a0e7c76040938126062a035c029042229240148211000a007c0188481010232f44fc806b07e6365c59d80371da63252035c081090220ec4fc83f30912085c59c8b3b0326063c6368e59158a3a844e78b35079e07cc42c833516ca25140dc8d6d0a0623fc405824b17ba1c3456a8aa10982295c09b8306806b045403584eb000a007c6018039021e258408180d9006220ec0148035054603e47bb863f13ce14bc50a8ce10b422ce459b8893111a31b472c8d4b166a0e0c1c38c91059a320c1058213017a1a040b981a38d9e0a0207cc06b0052300c0878961020600d4151811509d6001400f803901b200c441d89f9090615dc59c8b37167631b472c8d4b1a5a3a844e785d3166a03e407e852f174e17b444d8893111a32443ee8a93072e290c3ca820f094a09fc4de844d039636ec040833481fb1ebc02d40f9803e00c403580d9000a27e408a84eb0052300c0878961020600d415184830aee2cec4e78b3918da174c59e8bd51cb220ec70288db0706211407c87af13a103e600f89f9099501ae014810f12c208440818c0303d6193c339803500d603f463c80f881fb0f9429e801f1136001408a8c030072036427b8d3117a22f3c72c8d1f1a5a38f460983871c72011c33f40f9805221e456187e480d700a4601810f12c206240288978800b00141fb806b034613f46028c0280d7001408984fc800b007c34b81a30062007c00287af1eee00dc41b89f9096e016c04684ed00d6044c3b58b070306263c295815100220714113856f01fa2ce459d8b3d11d239644e78bd5128a236c403889101f21f741a88ad305be0dfa07cc01f1122225c60a87dd14de2b4c07c82df070d) (q (ReplayFast.packedGroup 6 0x32e41714423930e261447688e9147635fc10684b905010c962cd87f4851727ac41c889b11b62f6c5278bd107660ed46d5854705f23c0c2ed85a30fe9067641c889913d6236c5e88bdb179e2f4c6ac8d2d139e293c3ce853d028204fc79d8e53008e26fc72283b31b56242c4ab8e1106a206743258dcd05160c942d287f4833b0d4473c8521162a2d6c2058b2509e611f40ce84228cdb20e44b28c09170e2e2459288ef0b4a2eca0a2c27f0506082c0a2465d86c6196e5798c0e815702ac07c86370155195607c81a08ca704dc73c8ecf0661194607c83fc8c9f267c3fb88548c9b0cb41c3461b90b619822a3c35311220eca21cce5918da09341c3818d059210e22a0c12b024a320a1bdc5f103c9024e1bd809284ab37bc06783cc83fb26044c286af0ea907de2d686408157068405541ad8e8636b2055c1f7015505a600280f90df902ae0b486370a8235c41fe864d0a8e05a405581fd013206b20fec3fd0156186c78f80c703fa0952326c3fd0a8235c42ca8169142118fe3548f42851f1cbc3938876835b0a3c0d686e68a8305a472685410c7e0a640b4822b149118fe0fb815502d218ee12886fc8c6f001437e46179542296a305cf0306690c3e0b288bf061d181e445889b1b6101c6038836487f328441fc4605907233222fac8770536033411840e589be092c126820f01c917c6463806511950dee12e8e3f06f500ee0f781f50076073228fc34f0a3e0eca2f6c1d303a2073c3b08c9d1b661de2278c2fb104e0cd223ac2c307e506d627884750aee06d41de45e187d234a445e878b117d01fe03f85e10df609444e545e180fe174e4ba89ca88c30fd45b1407f8b561794130807e86870d0c1a584610ee506a64ec81a8814b277c05245c596de1a622decb6d0d3116ee5b386988b732dac34c4251800a09422d5c69310c50e6e1cd87e311a1159e44487e1110915962b284110acd16862778f6a8b0f20e4712431988220c62192c9d70649026e04d8a188af305b4788436b93ae0daa2bac9d70e6d071615481c48a7327cc2d0453793ae396a291c29f17d1076e15981da804301e401041758d6a05d2282c6a90d2913a6625801e83470fec0d141c78276071a152c2a50b550a9e27b82a689ab1b5c6e344d181da22aa265c78f0a090c76344831c8993276477d44c793b229ea033c53900cd10ae3b4842a898301ec7a7449b9072148a184c2b10611125e44d863a891f1e2c2824479857a20c2224c9db1709110615b8906884f13b46fa441393423632206c0091ef90f1e46689c2872b0f8466c417193da05c20b4c0f902d1049e4f8812686f7134c747400584c2001207cc69301f10ce60df87dc860713a46ab430191162274178c3691ad504d617a889b02690b1605080058be61a0c33b800484a319b400f424799aa1fec178423f92ce08ce51d8c0a81f319ec07c422f8f6a31ea113c1fb1db6007a108c52b02820a0a0d7c3f5031506b60d68ccc816f093412480b7043906ae088818a8347287c644416f87da0d2c1728961072a061209ac88b1132319c6f34119942e16f43ac8cbc81271d8404940fd891632a426f40f98d0e006a049cc9d133d01de0dd8a68808701a409d81b905f228c201bc3d9166a16a201ac4f10067064412640318a6e11bc0dd81348053356c6bf86a3084e181c0b7401b803e00c434680058052006c08980330f5e00dc08c800500361dac01987af0faa268430f80fd003e3ddc4f58113006200d40c681a7004a02045838183055208bc6e040358066006c3b587af0faa268401b8113000a007c13180350086024c0ab80f9031601ae20083908087006c01987af022600a40aa843d0cd21b5c35540358036044c3b5826304b6131c00480330f5e00dc07e80290062007c35286a70d7a08cc32081550e0a18543348391044e179a019c01b0ed6044c01980431332365c01a800b035e16e405740358066010c4cc801b0ed6044c0028031131e01ac2f58ef7035600d2035c01b0226263c03089610066194c0218d970a5e26642dd876b005233bc03582a91cf601da021c01b022600a401b804302332584007898f00a219a2021c043006e006c3298113000a007c049815701f2072c0c540f98ed62f0c01280af80ee1902049c03700361dac08980290306199c01280768087006c3b587d5006e16ec0898029006205545838669015e014436b8707001e06bc01ac99504c500ce00d876b022600a400f803302aa365c5838211030e00dc33487d500a232f40078a29004a162413140338036044c014804312c200cc32d8655023100ce02181510296258400d876b022600a4018801f0126198432086d70ff22f0c01985e7031600d4131409380361dac3ea804302ae14f400f889b12c200440a5812313b2044c00286130c2a01dc65e80251452062c1f8809311022f6c3f38d2a8087006c3b581130052060c02180370cce19a403b8051004a003a021c01b0226060c014876b1332010c03586c100ed037e154857480ef098c12d84c704a101ae332864100a216e400740438f52266400d81130306061c3b58005005200c400f800d0bd6185c0d586650c82098c2f387f9006b08fc1c8401b805201dc1088a490062037c15a80050902020400f806b13e613bc1f98b3b158a07ac41d8ea1066a0cdc59e8bd5166e352c59c8c6d006a03e40d1852f14f6) (ReplayFast.packedGroup 6 0x2cda124c383130a261c42386b7061a0d92073c24b049a381471440dd81ba012431880f91cc1012600d8641009216b42d888130be2039a06ec0f901b908e64468893147507fe3da80ab13f60e22042c52b139e0be46418ad1010a083c140827b0f261c2c0dd88710ada2ce459e8c6d0eee092412582d10322078c00d833701ea0b843f88b6508d5021629589cf158a0be4641808504f606f40dd8cfd198e21c42b68b3918da09243a286af16ca316a042c52b05f2320c0ff856d167a2f540428c1511b627e423540858a5607fc2b68b3d0eee0b4459b8a6d1672396410682f919062bc4150823905ee0c7c6b6819104d2298c1c3865f11ce23dc47880f513ce021211cc331059e12320ffcac505f2320c11c81ff10e10be617c806906690b4603d816d02f10a8619a82a105ee35fa134c4810a5615b459d820d041601a46418a4115e20b442468d6d063e298c47d86a319fa09a41414361850209ec0de879e85a7280c4968c7b139224c437d400d81f209d430380ab1116227444d8361001a03e425c807b02da04c40bc8a79139e3a845628a751a9629dc6368897112227ac24388391c620f3c19a8337074e0be4169873f1c0a138c27a8edf1e050b4e2148dd905a5181e445889d11360d8407c87af0c0e001437d86ef0dc625ac3098c7b139219842eb89308c0f0034445889d11360d8407c868b09731ebc00d87d509721d9426a86d9125a31ea25cc6bb003602ac018877b0d521c8438f870718f6199c33089231bd9003605583611136153c0064361913612e2006c89b113a1f0444586071afa0a3c3f5800d06c205843958f6105310a3e43b828f09a617d2271c4e30bfb0834125446b81f209d21d6cc6d1cb209141c3818f05bd09d600286fa84d3001413486cf04ea11dc106820b0f321e24139879b0d9a0eb42fe8b3b158a0bfc23584850df511ae0f981ef002a00f46b642ff85ee11ac17f81f303de005430b8082850f298432d8d5b03e607bc17b82ff050d17f637d89f906a90eb623b801b0d3a17f434a8d7f1ab60eb45778be514da2cdc67086928bfb11ac5888b37152a17f42b6447789ce064423b81ef1a1615b234ac01b0d421a746bf8d5b15de303c5f2815b0d221a4e37d89f9090a0d5459c8b371676396453689cf091a250427580f5190e23fa348c4ef0ea627cc67f8ce08d1f03d43a98c6d1cb2347c126824b070e0a9c4c387190d6e0cf46728a9e8d1b286465c87650bc51a2625d80bf1a9d0b06160834a8347027c0d144a38946248c63d896b1979008607980208d0f26fc40389bc8d07044c0c1468194260fa470d467f87d21dd233dc0f912e9196e23b846b1ab5195644e83b28ca722544478a3a8a531024294896513751946096808e8b9735ac6f3866910363d2a2d1c46b1e4d15160798c74852303e400f40e786263b5c68e40c19046039a045c677025d00de1598e1c806311ec1e281a101560a2c14f801b01ea1d4c27b8031052227ac0458bd118da39646508d1f1c0a137c10983831c720a9c06088470c5e0d9401b8b4d15e10a460d080f90df5022e0ab83e5078a20e44f588db11162f040c48bb90116032c06486651bce35ac2eb8544806311ec1e2828b09ee02ac14f801b0ea606841ec80f501fa00c457c8afd1cb2329c7508ab517a2306410980f90df6121c41c89eb1ba60a4446d80690d3500c60d080f908f60f1414584f71c7a02ac14f801b0ea60f640188c83078a0684055828b053e1bec24388390cdd00c60d0828b078a11ec00d80ab0caa13dc07a8387059e304c648829f0ea603f415d857f181a305401889eb0df500c6411829f01ea1d4c07e84f711b62f445ed8c6d1a3e00c470282a71232259a299c0f301c6320a175c7c10b010a2e3a583fd051603e451185068517006c23d874b07fa0f941e280ab090e20e42d1850704da27544d0889b1a622f445ed8bcf17a6396469b8a4f1a5a273c175853d0a66172c0918da91dfe0a2a2e5c53d0a0e275441c801b030603646d982bb093200e41458945121e194a299c53d113620e40308bb9066e0cd42e5860501660b3c17c8e791d82394c139853285d71d2c2838583003605546cb82eb0c861604111800f0bb2215a2d1c6510e950f161fb80a3078a168c01684fc8b47002405183f7178202340178531964e175c2ff450d92a631ea23dc3f108672f04082810d17720f164b08188848f17640ee41ab904620bc3ee419d8226062a067c655034209440d580cf07e2091c0ce889d00c20504055853117b634dc52783c510721bea067c0cf048f091c0d5419d83560674123c2510145067623d80cf835609445dc80970eea03fc06680cf048e19c43b5846f0df6097c0ce850c848f142412382590866335223dc47b17b60944298c67108de1bec4ef8d3088f706ac1f883f7113a01840a08d37149e09445dc80b30ce21484055846f0a7a36ac2a383b505f61f744178f79090e1bea237c9a114710f1629083c508f611bc6ad45218a62323a23dc337066a0b3c16682f71d8214c46ad43c588f60f1211ac1b304b106ae11a83f1035508d629082510b4619cc32d818b07fa08d450e89a10ce2067211ac0ab0cee1f543778c770e52097c12d8235036519de37182e28ce7042c68781828cb7094437d45a595f61d6c65e45a387ee062c290c1130ce20682279c65b06c912e607c89a088fb))) (q (ReplayFast.packedGroup 6 0x13d476888db126a06dc5ed8d8503e1002606684f3003e016c41c829103a627e400a889d001214ac37e80db0179002600a80cd00b60a443b581d309e6007c04581490dde31dc111843d04be10bc00581b300122654514867d02d601ac372401589e6016c241801f13f2033441c829103a6035c04e86fd0dde31dc1548709023610ac2138b3b167a2b144e78bd516ca251477f8edf11b623ac3298c5d150e07bc0f980150349046e00f84f313f220e4297889901b637aa04ec2910ed6074c04e81530dde1a0c6c58bb881af03342f285cc819b0a443b5804983a60a443778613009219042fb8660813b052415f80d680b70a440e9809d00b611bc08d8113020e01942f281590199046e02d829103a611bc04e811b02be179422e415f80ca033a08dc05b0522074c237809d003601940ac811a80b7016c0ce815f0225067602d877d0292027415484f3003e27e4148876b03a606742958355166e352c0d3853f04121794051867304be096c2178256834f0a4400d80650f5d067602d845d02bf17940acc29103a602e202dc09d03a6016c0898107012217942ec80cd172a019431940cd83a602442ec81630c62347202dc149013a0aa4279801f13f2074c14881590a560d5459c8b37167a347c6a58a6d1a5a2f54066889d02820ecc0af85470486147c1a886ef0e12067402d84ed0a72207c51d8c0b171e056c0fe419d8f3a228c1408c970fb9057e0e985e501460fb40ce40cd813a0a440e9801b00ca17c40f28e4f013a006c03282910ed6074c02480cd0cf1056622e85e502370a440e98e4f05221dac0e980490835002e00581b31985027604e835f0bca069a04ec1d30522022c3e8809d034e0a440e9808b0ed613cc00f86ef0dc6088c2f280a30226060c21e825f0dce10bc2d8865f132a28a444089910aaa1f7c26e40d789e612140e98291011627543b5801f0dde088c06b810702be0a6414a851d0aba164c0db811f1452099459d825d158a06340f740d7844610f412f818d09ae10bc2bb859316760ba4768409d85221dac0e9811b013a1424094825e813b0a440e986c30236069c04581490ed613cc00f86ef044610f404e825f0a1e144c12b8a290012002c0b5867c813b074c148808b02360aac377822303c2027461a815906d2186406b42ab852213cc00f86850f6507861eb811b052205243b581d309e61bbc111843d04be143c68281e104ae349417e41a78522074c6cb86ef0c26069c08381f78bb2058468e41a783a60a443b586ef0c26365c02483ca8293074c14886fc815f074c05081130306052449985b1034e02ba0b3c2ab056202aa066c1d300ca007c0fb8b950cce17542ec875f02ce190406685ad0b5e1aac440884f0e6119e60fb88790be2395a20dc41b172a17543af41f783a607da23fc1d3003e199c68e85d708fd185630a89690ccd197e42886408cb700b459343cb83a62e5433385d506261d7c3db438b8212074c048830b07ae057c62483d70b260e2c1e5463587e213d2319cba1118118c60e986328c2f058c032816083ef1ed43dd875f03ee1aaa303cd410ae517c60e985d7118e2e522efc1b71a75167608a81d3014616722e6c3db022a074c6e7819c8a4f0f940e9877519e60672292ccf3031513d60e986e489e70a440e986fa892f074c00f81d90cd20a6414d86150baa17642ab81dd08be125a246c14f031111760898394888b006c3b5825f0316061c066845c885b1ab456f43a7908e13ca1afc3f706bd0e366098c90844b3b0c11286a28713147c293849886c711b4292856e86bf35cc3b7808918050c7e1e08666861b32e464585e2858b02fc554428f8a96075c0b286430532289c3e042499122225c3ee40df871a0d8a05ec48101bd02d605e80b5070507064e78a78835738dc796852083530a3c68a40e79b2e19e206ec2f71c8102de64586c90ec61da43b58733003e18d406e84ef13e602dc15c81a902da06ac12484ff16722cf407381c08493322c3b587690eae1ccc00f89f30d923ddc1628a48838305b43648b39167a31b472c8d1f0eee138c702824b049a261c10581c1049200540f281790bca177c1af42c582da0ae427784850aee2ce459e80e798da1ddc073812b00c605e20d4c01f191618d40d480b683b3222c44c81d90ccd06a600285e502ca1ef2077c9f309de12146d78b39167a347c5ea89871d1a38e44748adf06d608e40d440b7803e1da406e876b09de322c3b18733003603bc5878153072a060c18680b7056a0b12186c1530aba1b6c14d40ef81de03743b5876919161b2439982a30036007c4f984ef072a3ddc41c8df516722cdc59e8d1f1a962f5446d8e39130a223c44a85cd0c921914222842281df03743b5801b003e1da464586c90e660a8c277839501de0f6c0c3818b000a33ca06ec0dd07ca0a860c3818b02922ee40e9c005003d037631a87631916007c0d580050bca175406e8660835717944cc41a9903e236a09ecc6d1cb2347c1258383130a1c6434440b793e61b2444c80b719c20fcc0e98b9c816f2ce459e8c6d1a3e2f542648985130e3a3446d89590356208c4178aab1c021adc05b40ef913227cc297879d09fe2cdc69689bf12ae256459c8d1f0992352c63682690a72084c4c388390356208c41781a914761adc47c8d7f049a11340778283027a2902134c9f309fe14bc3ce8899085a) (q (ReplayFast.packedGroup 6 0x1f9c2338495015e2e9c4a280d789621dfa061c0090522074c37787a30eae012400580cd09ee184c030801b002a02ac031806f09e6007c4ef83df01b21c24445888d0cce048c062811d005a0d2c233853701ae2fd2005c29103a61bbc3d1875700920364309801b0012005405582b309e6007c5de841313aa28740ec800b09ee030c083847f02460c4c0bc801114ee29e470c8e59158a2f641c38c13006e236c12182df103e2372083c291002a074c5de86ef0f461d5c02484f3003e0a3c0ba80c71869030e0e982910dde1d5c00a84130f46184c030817508fe0c4c2d88d630522074c37787a30eae012400a84130c2601840ba847f062600b42d88123003602ac031806f00122ef450e800b09ee007c0ec89d500b6036427985d70a62160c2c5834705ea0c6c22f88770412041c40f882b01860d4c1d28c1281870a440e986ef0f461d5c02480d90e1200243ee8b8914822d6c1a88e3d0c12030a083c00909ee007c00d829103a61bbc3d1875700920364384801501560acc27988db17a22f4c6368e59139e0914609810682eb0a4400a81d3177a1bbc30987a309e6007c1ef8165051e199c11584951449035e72c838300e2035a0b5c015015600240c784f7003603a415984f30a9209143a8827104e609ac3d88c2b1b0a07b20afc015015600240c784f3003e207c00d82b301d213dc048806502f2076c53b8a750ea231b472c8d1f1a5a09141c18387041a0b541cc89551302045e49b87ce822713cc00f801b02be236c40f800909ee03a4089854115a232444aa811715662ad46538c1b070e05864c088ed05bd045e00d854115a2002400a80ab056603a427b809109e6058416f8387194e306471c811682c3006c004801501560acc27988ed03222604122824d182209c4139875107a1044e004801b002a02ac15980e909ee0244279817914ee29e43bb8d1f1c7233f452382c702262b7a0afc0090036005405582b301d213dc04884f317a22f6c5e78bd518da347c53f8d2d1c7205e408b818f048a09c413987b0822f006c0958009002a02ac15984f30af233f4089c79b121a2cc2083c1e90a6d035e00f88930012006c00a80ab056603a427b809109e60e0c1c38107048a2ac455a89cf183638e40bb811301ad041e00d800901d213dc00f83870706224c00a80ab056613cc0f48191020e044e474809c81af006c00a80ab00c6019400482b309e6035c0388107048a2ac455a89cf183624fc4d38980820f078c4a38bf517fe347c6bc8981135609f2038c20d041601c206bc01b002a02ac0318009056613cc23981e903ce16441228aad1a9609f44db827a8123381464c8e8c802b074c14880b909e602442418015003e006c00482b913f20a440e986fd0dde24d438487570092033427583f3042e2cec59e8193031e2b143bb84cf024a0b42066c6130036074c08485d906f61982048c0150036002414881d3003e1bbc3d187570092024460380d7020e100c7af80cc820f007c00d84f313f2002415c81d305221bf4242809109d615dc59c8e59002a05b437787570f461f5406b8a0307060d341c38d1f1c72145c2f88b3d0eee2cec4e780490c261c244668667024603140bc806f020e254c4c08f5d11da0b7c04e8ac9103e265c4888944820f184c14887570f46002439881070459035e14881d30dde1d5c3d180d70fa9024614881d30dde1e8c3ab804900360054084809106f605d2083c8cd001213cc2a9831881af005400d84f303a6007c0328a29019f0f042578b94802b007c00d8009057213cc4fc829103a6365c37e86ef090a1c243ab86130092016c06c810909d615dc59d8b3d158a3a844e78777002a20e449a821702f225140f983350326112c02086d11ba100561488d9703a61bbc3ab80490c26016c084801b003e00542f883c70806033418980990cb5033614881d30dde184c3338d1d118217dc2fd87fb0a61005600f801b09e627e400482b903a60a4437e84851b2e1bbc3ab80490c26016c08484eb0aee2cf43bb8b3714da036438481d9019a005423f852d0806048c18983b502f200b417a84c0819b007c27989f900120ae424284eb0aee2cf45ea82430eee2cec4e78ac51672347c72c8383070e38e446d881f015e23b404e81f503e605e40c78041016a16ca04ec06f00c60b7c04e8ac8815f25044c089551b8502765508359168501ae44588da80b70a446cb81d303ed00561488d9702ca0c7a005c2911b2e04241c5816108fd002600481130bca002408381130522074c2ec800b08de185c5e286ee8017074c00481070bb2045c08980d900b60a44279801f13f21bf437782bf178a048c1898163129a086468c40098522074c0048015001601ac29380cf0fa2022a00ac05b0522074c0058015013a28e406686fc813b002414881d307760274148806b002a016c279801f145202bc2008995088902be0058015052201ac02d876b015e0336154811a813b0a44035800b00121dac0e984f3003e21fc51487ab0f4a1aac2d6865f0c82188c62780d50eea0e4412f406b8bca002a00ac00b00120a443b581d309e6007c04587b3161e1e9c51485ad0cbe19044ca8f310c45002e0ac80098522074c066800908de002c0af85e50a4d002e0e982910ed6002437780cd003e11bc44c84a113b21f5402d84f30156121c41c8223087a097c0c685890afa) (ReplayFast.packedGroup 6 0xb3c2918653047902be0e987c88107006c1ed8115054101ae28e8559082a148a02dc00900920a8c27784f3003e27e400d800b0002074c14880a307c2016c03588c9195a16bc10085ff0dfa17a402e8485029e0d142bb8e55030901ae02d801f00360f840048049054613bc27989f900d60364601814f06163a1c6f38485069a16d2035c01b0729016e00d81150729012600484ef09e6007c4fc801b09ea0f8441c848302920ad41f98b3916762cf472c8ea117aa01ac279801f003613d41f0883907b6002c2ae815305221ecc14d829903a601240c180d918060e0c02c834d1ced01260a9806117720cd406982f51ced002e0e9801b015e002402d8049053e000408d80b90036002c0e980a307c2020c0c28c03021e0c2c43c82f281070024000805b0f3a012414f852f017213cc1568b371a9604e459d8ac5090a006c0e98123126630f41418011041a06e40038a5d010628ca05cc00b10fd012600d80010092016e0058001003e226427989df0012075c00d84f507c20f6c41c84eb005b052415a83ea8017074c016801b0016016c03b80af87ca0a840818c03013b2ee4246407780120a7c000879d09ee007c44c84f30a5e12141348539121a20ac07787511b91016e005801b0002012600480ab0546046c1f08f208017006c004802d09ee000400f889909e6277c00584f507c20f9441c82b501b637d2016c001003e226427989df0012006c08a83db1e3a13d414f879d005a14bc27784850ae22ce459b8b3b18da352c6968ac5139e26fc4ab895500261684415853680272564004800109ea1e7414f81391466002400084f5053e04e408a80610026061407d81230f7100b61ed811503a61494025401b8bca000200ac90b0739002e14884f3003e02ac514830c800300240e98291003e006c00a80ab056600b40058a1d177a069c00086b100ed002e00f800b002a002400d80ab056600b400684f310720a440e989eb00b601244d08bbd02620d74168405b803e13cc4f5800b002a002400d80ab056600b4006807b107203a427b821511b60bdc17d8bf8809300b400d806500920a440e9802d003601943e98bbc80930a440e980490dde0424309805a80930a446cb8048805b00b41e08291005a074c05c80778522074c3778613095e1982016c015015613cc0058487003e20e400d80090566074c14889eb005a26843d788cd0a9a2ef46be816d121201dc31c8667024625340e0894480ef0a443d78076805b0054055801b001601ec27984870012007c41c82b313d638c401680e909ee0dd457182cf013a02640488adf051208e41ae894c813b0024016801b003e13cc4f580150156002c03d848710720acc148854b01ce06dc04e888b11b62f6c6c281f2813b0a446cb81650c2a007c00a84f303a62ef414785570a9602ac00d800b00f6125c1ea82f5042900b60ac8a3d005902661e78ce7174d01de05b8048805b074c14886b51c9e1982005c00b003e006c004801501560acc01680010522074c23740379cb2347c1c1898111da176a016c0370522074c37787a30eae012400580cd0dc6005400484f307be01dc01689a10be223342a68d7d1262115c75f40778522074c37787a3019d00de14881d30dde1e8c3ab8049186a17ec04c8662805b002414881d30dde1e8c3ab80490016033427b807709e6007c4ef801507be006c06c86130e1202ac159863d013a207c41585ff0b8200b4333888b0c4a28943fd8467092a0d1425882f5015e00dc06181131466057c716816a818704941ac891d02f100de51d8036815f006c004801501560acc27981931c7207d46c28c1c806f370c56f81bd0f360f3c6c28b2e805b13cc00f882b00120a440e986ef0f461d5c024800b019a13dc00d80d90e12005405582b3024603140bc811d14ee29e4008802d18da396468f8ac509360e1c71c803708ce0b7c26783cf15a205cc109409d83a60a44377875700121e8c024800b019a13dc03b84f3003e277c00a83df00361c2405582b3013a222c51288db08ce2f445e98e311a3e273c083409d803e006c14881d30dde1e8c3ab80490016033406c86130e12002400a80ab056613cc3338123018a05e408e8a791c3200b44e78bd90696131c233853680ef0a440e986ef0f46033c0e982910dde184c3ab806100360054055806300de13cc00f89df07be1e8c024800b019a1c2400484f70186207c41580d7013a199c062811d005a01dc24d409d81ae13cc00f80c31056207c004829103a61bbc3d187570092002c06684f700c2006c00a80ab00c601bc4ef83df0e12189451287fb00ef119c24a834509620bd403b8955013a2bd46538d2d183238e44c088ed022d0276004829103a61bbc3d187570092002c06684f700360054055806f01b21c2415984f307060e1c1ac809d11da06444c08c1d156e361412681ef0ea233f203bc0090522074c37787a30eae012400580cd09ee006c06c801501560acc27987dd14762b4c520820b015e0eb46bf853b121e01da057c4f3003e277c14881d30dde1e8c3ab804901b21c2400d8009002a02ac15988ed032209145588ab5139e306c71c80ae81af007c46c80c380120a440e986ef0f461d5c024800b019a13dc03084f3003e277c00a83df01b21c2406188db17a22f4c72c89cf070e0b241a58467092a2e9c4a280d7128d041e1ef8625144a))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c2a5849f133a04ba0f8c5ab03e108060118caf10da07f62eb819c83e302dc0f885e500d733e43d78023195e218443685d7033a1984035861d186907c605b8a1903e201942f280231b2e0c4c70588df03ef1c6c65741f1816e16ac0f6c3e303d3286470d41e78fd223fa0f2c81f105632420f1c5d70a0a1bba0f0caf70ddd076e50e83a903b31d6437740018d1e00020ebc6910001074e29980008043008400041cb864a00020e0ced9000106ce2a28000805300a400041a78ace00020cece69000105f6153800082ef1964000417589aa00020b9c87b000105c6268800082db0c74000416b983e00020afce430001056677880008293188400041219a42000208ec1210001046e3b38000822f1dec000411582e20002089c857000103ae075800081db03b4000410f8c5a0002084c62b0001041e3a7800082071d3400040fb8e82000207ac627000103ce314800081e31cf400040e98e760002073c7350001038e071800081c3038400040d78b360002069c6030001033e0798000819b03c400040c581ea0002061c8d7000102e63388000816f1a2c00040af8e8e000204cc749000101de317800080e71d4c000406b989a000202dc7910e3226fa02bc191067a015616f8acd154900b615f8354803f1db43ea401b8ade12d429b401399222d0c5498bdd039a101422689428017365c0b28298801311f42f14001803e074c279829100120004005889d002602ac00d8769143a2ef40a0829f00aa00b441c848708de132c4ef853d18f221e433786ef0356174446d83930fca1c241058bdb179e1ffc5278d2d0a8e19b44df405590fe006e00980ab0002007c005889d00120a4427981d313d600b441c848708de006c27b88db0c1e012e5e88bdb17a6396468f8d37139e38f471c8e8d05f22e9c640401b80260a440e9801b08de002c00f802d015613cc243883913d6000444e80090c6a04541f8818b02820a7c030879d0a7a02647188bd705ee012c39985d10b0e083c1cb88b0809700b40058013015613cc243801f000222740e98291003604541f8818b00c218d40a0883908de14f45eb82f705ea012c5dc80d100120a7c4f580990f3a0e6c32085f903ca236c2e8881d17a608341078909139e3852016c001005a17942ce402d8026074c00d80a307ee062c0c48c03021e015c02a8ba105e5004e005801f09e6016c41c89f9000222740e982910012004c0168a0308f210645de402d801213bc279801f00b620e400589f900022274016800880b7074c148806b0026016a035c1d30036002c00f800900e60a8c2958001113a01dc29c814906922cf45ea84f313f2090c40f8b3714da05042a387dd148628ec2778b391a3e38e430383510a4201ac1da8b3b158a0a443778a330e1200f456f8305037a0bfa03bc01b0b3901ce0e98013052228e43e9801b0522167427a80130f66002427781d30146002c00f84f313f2000444e806b0dfa1bbc37182b50e1215dc59c8b3b167a31b472c8d1f158a2f5446d881f00e60364601817d0072020c0c785c280e700040e9801f03061b9c0a685b10cbe17fc44087df0bd1004e005801f09e627e4000889d001214b4009807300ee1e7415181411a322cdc6a58a6d1a5a10d409c8e37027e19540238da31882211c33680a58cba259203bc0730026006c005801f039613d2039c4f30026120c00f8839001614b44fc8001113a0024277804581b615ba009c00b0a5a007c27989f900022274004801300d601cc275856f166e2cf46a58a6d1a5a2f5412180450f3a0a8c0a084350a42368c620854704662592022c00b003e13cc4fc852d052201ac004807309d615bc59e8bd516762b1459b8d2d14da2ce472c8c6d0036000444e81d309ea052415a804501b2300c0be803900ee1bbc3848083032602943cb8cc70c8e0d4432a408383de177c1224077808a03640048149056a002c00f84f313f214b4148806b00e613ac2b78b3d17aa2cdc6968b391cb231b4000889d0efa2c3c6d186ad014a1c3c29a40458012006c0098149056a0a4400f80730002002c44e84f313f214b43b4806b09d615bc59e8bd504862cec5628b3714da074c05188790306048c37385471b5219541da80110b620d4432f87e50ffe1f74520804508ee0a1a039c87f0027074c005852d003e13cc4fc8001113a002414884ef145201ac2b78b39166e347c6a58d2d00261ccc3b184c900e61e74151814104d2310448784228027002c00f84f313f214b400484ef03a6006c514806b0ade2cec5628b371a5a29b46a58b3918da000444e8291177a1bf424782a3028201dc1348211086a011c72981391b4631041da83ed121e06e47078cc712aa3a7c0098cb50b420b6c533406b83a60a442798049890a1bf2005c29103a6002c23781d300160a44024805b940628e2024c4f3003e27e400d8001001213bc02482a300b620e46fa8b39166e2cf46368e591a3e352c5ea80831c72236c3248645111e01ac06c8c03166a0e1c1c180390ca60b3405c8071150e2a7c122406b8106007c00d800103a60a4405b806b1266053c2d880970cbe19044408c4f0fbe1aa42b5406b803e016c0048049054613bc2798df5167a2f544fc88390106236c44580010c8a192459d8ea1166e352c59c8e590906006c00580af0c1e01ac05c837f06620d3417a83d481730004004801f0596) (q (ReplayFast.packedGroup 6 0x273c5d380ee807f000c03984c91d1a374c71c8dc3103e07941b58a730f36011c0de8b2f079e226401f814484cb1c1c354811682031cb414a409d800608ec080809d067d0986002822e84bb11cc57f425781c2320a123c00301460d14173819c847b000c0ab81868477000c725422f80062d8a07bc0f7000602e4002847a842b1b7c221420d89da27741f941fd905228ea0fbc1bb066507c63ee88591ab5076e2768ae3175215bc1658b39167639647508c130932182a0bcca0d0f6633e43ea82e30db21b5c21b896e82cb278c2d1890f1eae2cea0b1ca0d1ded0586078839682bb075432740b7921e02dc294400384c2000a029c29900a621da092c96b197603b208accbb18f503b667c822e81d7008c67c83130ccd034673589ff094632ba05bc9bb0e262702053ca1f1d51026e27683868007000c2d586fa80d7287c1f18b0c800701ac00189ef022a27ac0d0406f82ba0bc2020c04103e5019639186ee800702dc00140639b2e1ef4094803680931c7c3918036805b25544ab86108007000c0d0802d0bca02ac2d5823b1422365c1d486ef0dc61c7c391803700560c4a01bc667052a34742038246805b03dc001c03700d616ac01680ed09da1794031802300920f8c45f8065000614bc2b98b391cb20e1c164809b0dfa1214037409b986a30e2037c0ed09da14bc0018573167239641c1834d070e0b2459e877716762b1468f80b302ba35ac6f38d250ac6103c25884a9069601840bc806f00f700740fa406f8a822b4457883650fb225540b040659b2e059433386690bb2003c30e86ee80af10e459c40498bca018c011802d0b5600dc0328313009214b4032806b09da03b42b78b39167631b472c8d1f158a0e1c0378073057200042a4824d04963a346e9805680df01946cb86fd0dde0afc0378223052a0a6422d84c30ac1018e01b806b0b5600b407684ed0bca120c04d8023014e2ce46368d1f16762b1472c838300c614bc1c382cf03660aec59e8777166e34b437e800301da01ec4a682890a8207cc13c81bb1afe25641ab821480c7018c03982b904963a3477d84bb0589029e24184ed084e15bc00182b9057e14746cb81f08137120c2f2806b005a13b42d5803700ca14b40fb856f16762b14031cd9700460c4c37e86ef126a0afc738402d8b5600dc2f2820d005a019445f81fc805b179401185ab1b2e0c4c01688bf024900b62f2820d00460c4c2d58d970dfa36441f7806b005a13bc15c807301d600dc1428b3918da092c10486e3052a0a6404d845b0ac201840ee840f00b22e7a016c5ab006e17940168065116622fc06885e5006e00b403285ab0dfa22fc45988730046076c2eb87d1014e058c334402d8bca16ac01b8d9700c614b4016420d8bca08da0fec87303b6175c3778c3502ba11520edc87300461f7c0fe402d8dfa008c15f8485005a0c4c59d8ac50dde01bc11183271a09063635481dc81a321cc01187df0bae1bbc3e8819d0cc211540688c3480df1bbc3718223052a063421840639b2e22fc0b28124806f00dc2d581a10156104c2a787b30dde1c8c390829910ee2734029c0530fd500de03180eb00d60ae427785ab141a076c1068037117a08cc59c842700dd08ce0398c6d1cb2347c702821309c60e0c0be83a702b500de27782b900e603ac6cd80fd16722cf46368e591a3e1ddc1268e0507060e1c0be8e39006e08660ad8ec7153d08362d587b303b62834031806b0bca33e42cc802b0dfa0c4c007815902f6199c176861d01aa175476687eb1262156c14e41f789de0ae403980eb084e2ce459e8c6d1cb2347c0008777049606cc0be894d1ed21c64553833c83b716ac0ed4133941a22ca098ca0d07de2392031c063141e16ac0d0808a80c701ac2d58a0d0116000c37e848503b613b42bb8b39167a1ddc01b88bd00c601be1f18d2880c703b437e808b000604cc4a6403781da39641c383831a3e000c0988c1309320d440bc894d06da018c0378c0d15a20dbc16f840511da00dc4c3870f02b5076e50685e5011d049638d887280d707dc2f2820d024a02dc0ed8a011c160ffc2d5806a83ef02dc43a41db824a076c05b80650b5607b20f8c3130536160477141ed8eda28640974125816e083409289d513f6278c2f288bd1a5207843d783b703ed079e6cf8dee82572f94351890d128a079c4a041258b5602dc10681db03da1db450c86fd025e0afc03d85e503e200b459d8ac510b2076c3b680b7143204bc2f288b303da1bf403d80ed041a0afc0f8802d167a1ddc0bc8133024a04ac59d8ea1166e34b459c8e59117e086424184e509b235fc73c8adb066e0cbc413830683e3147429781f08267048c09987bf0f5e05ec0f18666831b0634137400b8252002a116c8331f0508ae20e81f4832b148452181f503e606e40dd83051ab60ec40cc819506a233f2106c5ab03b6179413641db8b56076c05b85e50f5e1b8c3e341f1919a07820edc5ab03e2083403281db13c60ae407585e50a5a37ac59e80b70eee1a3403d81790246365c70381f683b7083403285e503b508362d580b7041a179445f81651b2e07da106c5e5016e08344f182b903e228642978deb167a1ddc59b8d2d1672396407588bf116613ac10cc023195e1ffc3ef85d7033a0e1c1c181b300c20b3c0bc81230a8207dc648877d108a211c4df42158d0e3242106ca190342) (ReplayFast.packedGroup 6 0x31427b807f0296226c37d8839090e236c1ba804a872b13b42b78b391cb206cc59d8ea103b6038c79c438b9b2e0554045830711c2008c33485fb06250c3612e8d9702aa02ac14582630cae0e2c18685eb00a2044a1c9c08b14521bea1afc83d139e2e9c737898512aa255c61b431385b6060c14882658bb205dc3f0819c84bb287c6c3404f84de055c45f838b047a03fc148804f00a2379c748885f0cc9085613788bf047a062433380cb02bd052e6cb81550156098c0c3818902be032c2f58f0080ff05542a5818b0c86061c0c480c702bd015602a807f0be603e4140830680ff052c03f8005011b141c035ca2908d50156035815500aa17cc07c80a30502062202ac06b02aa00946cb821500d6097418980050146023437e8025018a01cc270852d056a397c0eb8b3912ae31b472c8d1f049a092c2a48e3d0136261c181821d0fe2015212ec0ab06ae001450880ad07521aec132406b80d617cc07c80a300460a0411ac2db031101ae0398025018a0c4c035853d03020a8c667809116722cdc6368e591a3e34b41268c130136261c18186b7003a1fc416f8ac915a22b3c5a18997147e2f8445280471d962a7a035c313050a055c0c0823506be01ac12e809f031108d6002835e83030d5c00281a0812b060404f8089050e025410f85810622116c2b081dd081e130c3528234872305541c5808906190856140828d0312057c04480a3018e032c75d8295042a34720a5c2810716022414382910296061a1c5c0f7031205441484389850a08f4046837b81120a4212ec2a30a5e12142b88b391676067c68f8ac5139e09721afc0a301190c4e01284ed09ee01fe14e831301fe0a4414381510311009603f867b004a0d7c03f85f30ca1009603f867b06be009403f81af0be6028c4a7816e80ff0dec0128a1f00fd0dfe05180f686f7009413a436d854e041414380f686bf0094235435d8086082c641400380060e221acc003097100c6001803086af000c1e2434b80061a021a3c0030ce50a2e001828a8683000c219433f800619fa0e0c0030381068e00181a2811b000c046433780061712199c003067d0cc600185bc864f000c2dd4325800616e218fc0030bc10c76001846082df000c0b7431b800617b218cc0030b8d0c4e00184fc8163000c058430d80061c12185c0030ee90c1e001874a85ff000c5dc42fd80061f3217dc0030f090bc600186e085db000c2a842e980061032173c00310dd0b6e001896085ab000c1ca42d18006350a082c00302090b160018f1c857f000c27c42b9800632fa159c0030d8505460018150829f000c0a74155800605520a6c00302990ac600186e68557000c5d640878006021a085c003021504460018110854f000c1f642a180060f6a14ec00307ed022600180888143000c05040a38006028a0bfc00302fd060600181808523000c6d9428f8006335a146c0030edd0a260018c9e813f000c04f4287800612da142c00307c10a0600183fa8307000c0c141878006061a13ec00307e109ee00189328297000c0a5426f80060fa2136c00307e9098e00183fc84b3000c575418b80060f920abc00302ad054e00181528287000c0a141478006051a07fc00301fd025e0018096812b000c04a418980060622086c00302190616001818481ef000c0c54045800a027201fc003014234d2012c02501ee28ac01f8044835f000c4e540458006174a01fc0f9004b000c012803f008a1184146825102a9011607b8025007e28a4002808a807f000c01280f7007e0ad40d783f5197d00fe00180f7008a14b4277803f00e6009400283f509f21b0c65f8061090620f42b8816516722cec68f8ea109e215d2022c00301ee00941ed8045056a32fa022c003008a00940a983db00e603dc27781af09f21b0c0c380a90906036419f8b0f0ae201341ee8294835f03dc2778005007d011607b84ef007e0094002800302a60f6c27c818701520cfc587804d173900fe001802501ee118404e86c30a5a226c24188390089009600180f7004a28ac07c85d2804f12146a44025800600fc1fa826f004a09441df4025800609bc136803f022206bc14683f501ee098c2b2825100060aa42428061020a258425b8025004e12b468c883d04b22cec6828ac51d42273c139c1f3066a2514138c1b71bb5098e137826d028b09440a242598006044466a825904c61d6c1a0426f800609b401f8111035e0184146812307ea03dc297874b014202740518bb90f3a121415488a91a3202cc1c98b371676352c5368d2d158a14fc05d8d271b4509b6001803f07ea09b431d83be84db03dc15184ef0a5e12142b88b391676067c68f8ac5139e09b412ec25d104a01cc6e989870aea0dac49b81bb0f3617ba12ecd1f00e62e9c12e8e1284db000c07b803f07ea10cc134c4ef00e614bc15184850ae22ce468f8dd31676273c59b8d2d0f3a228c1348ba706d509a629782a309de12142b88b371a5a1e744518d4b027201cc59c8d1f1ba62cec562819f130a25544ab8b43177620fc0398dd3130e15d41b58e35037621645978075100500fe01f80f7145200140774145800604441ed823c81df02e4283409d80060f6c04e403f800a1bf407b82a300e613bc29784850ae22ce459b8b3b033e347c6a58d2d158a374c077881f007e0dac44d804681df03dc27780730a5e0a8c24285711676))) (q (ReplayFast.packedGroup 6 0xd6062803480970a1400081e9050a030c0028054807327044df8847097a0052016c4db09ce0052012c47112890006000867b004a00b4025852d000222a427680b50072094408780bf16722cdc59d8e5914da34b44e7808d0576126409f817300d61bea05fc12100730004128803880d700b4025852d000222a4236890f1d0a26ea01cc0b500e603a4081802d009614b400088a9004a02e407a828101fe01ac1bf805501122cdc14881230f3a356469680391382373432540b58002094405a406b8502287c03540b5804a00b4025852d000222a427680b90182048459c8b371676396468f8a6d1a5a3a840d9808d130a261c09f895512b204bc06280b5021202fc0b940b581b214b423482f71b560ebc09180b4825f000402588a9005a14b4012813f09da02340d98c830576321c0b98ec11922191c7104121804a00b4025852d09da187c2b740c1800202e4016804b0a5a22a401284ed01460a040358a1f01fe2ce459b8d1f1a5a261c6e988eb02121ec4060879d01b20a32084ce130aea1e5c45140ff804a0004025828100d600b429684ed0ade0a5c37e40c1800202e41408025005a012c29688a909da0d8c4878b39166e39645368d2d070e270416486471eb102fe47b86f5014d02d61bb818300c20cba025c00104a2012a048c28505aa03fc1488287029e0622025c0010cf60244025826f00361bf40398025018a00b42768001056a08341ec81b51672067c6368e591a3e092c126809b07063a344c384bb017e1adc1678efb06ca2bb42e4840b164a167c3cb81c3165d02460168001050a012c038801b0dfa09a437d4071850a054c02a402d800219ec012804b005a00041318070805b00b4012804b0122094400040919422098c05581a1003602b42a58518811b038c1a8838281130c2c0a382b105fe042c07b402d800219ec14e8001004a00b40258071942201ae69481590d8900b6016829d0156054c2a5804b14220fe40c48d7b092a02241438229052501560518188809702e4000402d800202e40d0401b84760c2c085827a8003009402a801b015e17cc07c802d09da012c0aa8001067e14b40358b391cb2347c0d98985130e25544ac8071024205c417e82bb0706321c01c85d9039e0d440b98a4100be10ec3ee87ff062901c6012801b015e00b427680550be603e4025800102aa0cfc296806b1672347c4c389851cb206cc59f8d4516762b1459b8a6d058612043e58787135601047608dab11ee23d47bd4041836602d40388069008101c65c38a71028501ae23a856f09061c02000c04b004a00b42768055003602bc06282bd00d6397c59c8b3f18da347c0008d450882112404687cb154a1e1c592406b8096009401684ed00aa006c07c85f3015e09bc17d8475167e35143e5812d063d012e012802d09da006c05781670f1e14bc6a64037842609341258f33133601ac09d8d10805b006c07c85f3015e015401280ab051600c413180ad090e031427b82b702aa061c0c4806102be02cc06380cb01921ef4187803709c21df43e58b99174631b472c8d1f1b0a34dc12582bb1d1a374c0f984f11a9e070c1b5401b80aa009402584ed005a001403880f500e603a4027825d0c3e14b400d4071805a0014012804b09da0154038804f04ba14b4048407180e2365c0aa802d000a009402584ed00aa085429680c101221bfa060c52d004a03142768481011a02042b78ac703b62ea459c88291cb20e32038c02d000a009402584ed00aa14bc03880f500e603a4027825d0906006e41e856f1672300400d4071809614bc0168005004a13b402a807104ba0246241856f16722cec68f81cb06bd01c6025852f005a001401284ed00aa031427f82a316722cec59e8091036a31b472c8d1f158a084c126824b09c606cc1c18387130e1adc77d82cf00d601c468681c7133501c6240808103e220a40ed406b869a09bc0ab88bf00e20e646b58de700721ffc7a5402d80960154012806b064e161401681551b2e0e2c10a86fd011b14b40398025018a13b424082b50ade2ce46368e591a3e092c746833c805b01ac19b8331004a012c27680550a5e00b40878109020601cc0748adf009e097437e879b06f202f46ae81ac805b012c297806b064a2d241938b59004a13b402a802d009e097437e8487017a2ce459b8d1f130a374c4c3895512ae256447688eb1e06167c196892a805b00942768055018a13fc1518b3918da39646508d1f042609340d9838702fa261c01686b7059e16a403b406b80960234060873300d604ba060c08d02aa0154012804b0182085c44d852d080214e417d82b50615085e060808d00aa012c1c986fd004a031427682b507e606d459c8b3d18da396468f813d17aa092c1c18b350992102446d80bf11260e62060c055107211aa046c055004a012c2978217113610041868539011a0302186c2a3060d030602a804b107203043804217842e023602580730119085e0258055061a085a196c1bb1621085e046804a818320bc411852f004a13b405e8b391cb2347c26480c1065a0094276852f017a2ce468f898516762b141548859042e0c0c6bb432d80d20cb40e9809a861b14bc01284ed018a13fc1518b39167a075c6368e5917aa25544ac8213166a0e0c1cc88231511012e02a8025009600140a5c1a100ff052c186404b81560154012828b0062) (q (ReplayFast.packedGroup 6 0xaa437e4097804e20e401680390906113c59d8b3d158a3a845ea88db11162234449807f00c20bfc302822d01661f745208329014101fe0c1810b062500b6013803909060004016807f107a025c34682b50102013429682dd1966059459d819303222b1475089cf03e60be428d8ba7128e07343f88a8c809b1a340a9826f0312061c07480a90bd60ccc587804d0c7e1f1a04bc02700fe20f401680390906000415180a51a322ce459d819f18da39644e78097018a13ac05f80d7020e0434454879d0201043650c88d2820f009c41e8039018a0a8c68c8b391cb2067c27580d709062cec4e78c6d017e2e9c0008081011e0394244894701e2140a082c83d090612b40408272814b01fc000802d04a20292080c0390546009c2278b371a5a2ce472c8c6d09d6031429785be81af0b3c64380d716f902fe08385b7128d02961378a191619025e01680f680ff000401680c1000200b450c80830072009c29782a3089e2ce459b8e591a9629b4696807f018a13ac04b88a90f3a05046208efc812f00b40008a190089023e0dd8066810709bc70d407f800209b40478e1b11521e740a08139137e0ecc21a8e37108e0292016c0050059014615081531b2e041411e82bf0666014402682ef0202044a016c6fd004e20e401c848300020ad403f8083018a13ac2bb81b516722cec59e8c6d1cb22b144e78bd5166a02e446d823902aa365c4468be116ca3164016408380720ad401388390906027444d852d0a2100b601c82b5004e20e4241800116ca2514485812f005a2d0c34f808317ba064447f407f817201fc0138039056a113c59e8bd51072236c0628b391cb213ac59a823917c20ef42418b3b139e2e9c636800102ca2d9462c80e480ff009c01c82b5089e2cec7508839090601fc445889b054202c403082ff012e0cd41b481348163055c18c8333021a099203fc02700720ad42278b3d17aa24ba01cc03900fe000450d8eb080ff03e401cc0b10072009c00080bf00fe094406040e9830e06242f5815e81831b8c58087c6817f02c40d040b79c2e38b401a40b1800a000450e8095817201163778759193500e6000887501f209f4130827d0002142c50e85970156009c28a84510956103c2b48044805f0a040588189029a0a42013c095004e00042f98168804f025401c8001004e00bc50c8251030100be50c818105020a340518d2900aa1b14158802f0785025605c80390002025407c8b0a812b03e431b80f9009602fc05b80270072365c1c88095000a05540a38182816f009c296889b0072000406284eb056a0ab459c8b37167a31b472c8d2d17aa122c71e83830486236c1a9881f03ca28ec5638c0b016e35fc0c88035048a03c410e40bf800a0d5a025c2a7000a0d0201cc00100720a040608a130096027c2538c888097009c00080390182284c0c080bf02860a0419d804b0cf6284c0c082810eda39443ea86c511aa1bc465e8729102a292c53e84911939012e05f82a9004e000401c80c1142606040a0879d1152050c29e84eb199e06ac3038b3706a6352c5368d2d01ea084421a83b51b463cec0dd89651016012a060c0c104a2030401c8281000213a470540c181d2027c013814300720a0400080c1038205b40a740c18072000406040e9817e009c01c800101d206542f98a190eda3c5c0c041958a7a0aa408f8b3b158a12141408e4709d2382c29e82a9023e2cdc6968a6d1a9622a43ce81410422228c07a8047076a06ec74f41818502382a074c027028600e400080e9029e05a633d80c0829f028c1408a191c1634a41a38caf10da205417940e9817e009c29e82a9023e2cfc6a28039000203a450c878f01321f2a074c143017e13ac0628039004e14f4154811f166e34b45368d4b1672396414080011c1622a43ce81410422368c45180f5008e0ed40dd838701d20b640fb4143807203de0008874807b044407b403981f2001437e80f9000a028c0a180bf055200e4013889b0a7a1bec242811f166e2cec59e80b914da2b145ea88db0486207c0a3818302460b6c3778547076a0ecc008870903ca1f741a88c83007a06520a3c29102161764189819d0fc210fa0a1c0050072048608882a706fd00e60b480f9007209d2023c1371bb100e605f8027000a00e444d853d0546047c59e8bd504862cdc6968047167239646368001018a13ac46d8383103e0d4c6488a3b181602dc07280f1020e0e5a01cc0390f2a1e7401380bf113614f4151811f166e34b40238b3b158a29b42428120825f00b47118dc28243042417a83b5026e04ec13c8cc703dd042605182a7068a0b9416d82470207061407fc5d9066500e601380bf113614f4151811f167a2f5412180050146009c05f853d0546047c59b8d2d11363cec48789bf1a9603d462082a7008e2cec5628a6d167231b4242803901d2048c09b8185055e03640f7826b048903a61da83b3060a211c2624039804e02fc29e82a3023e2cdc696889b1e76243c6a580f516762b14536848509b6139c0748039196232d205fc0bf034103d609d87b881d30a7c30640bf81720602025c30515b23022013c04b0cf602fc142800102ae22fc0138d930676164c0f34027804e0e22060c0a30401009e02580bf034214bc3c78167000221d414288bf1ca202642758027013e17cc10040bf81f2012a05ac1b903dd01ae0008d5b0255) (ReplayFast.packedGroup 6 0x62018c031007700042a787b3134202ac20986bb0072045c35586db0db230b44bb403980021c8c39080531a2900c60d080b90015009e0008d090dc634546d888111261006600089a10791002e00089a10f5e1f54005876d0eb21d9436d802706b2006467c40278002153c0aa8eb50be9006600089a100160014022400b800226843d787d50d7602ac00587070d52045c00281a102f1002e00089a10f5e1f5405580310dde1b8c0aa80488003002c00c82510001001e154848109d603142b68b39166e2cec72c8d4b1d420084609800680031bec00082510031000600089df13c6275c0d080c0803300044ea800b0032010401389e713ba0974086803900762c2c15a84eb018a1204296856d16722cdc59d8e591a962b147508c13008a02040f58021000e1e6c3ca839715be081c41a81fc800f020402380f5000e3ce2010c18f0041010600c800b0002277c4f1814b0002277c4eb88748033000400c802713ce277414082d6804f002c00080ad13b2046200cc00113aa277c4eb8180801700044f4800113c227940564001801619ec0004007906a20a46e540018032001c0008b0a8033001c1c78001000e002c3ce80190a5e009c15480410696050405e8b371a9629b4696853f115208441d983b5138226fc02d84bf037a211c2bd896516e62f9a020c0b9001500660058007017202b2005c00b0be6006201dca13035d006600c800700460b6c000886d08c632bc2eb8455118900ce07c8874803303e4005c00b000e009c0008b0b0a5e006401986ff09020aa405e808116722cdc59d8c6d1cb2352c6968ac51d42001412e803903d613ac06281c5182600ec06e820702c2039201dc0c51826009c41a8829007632443ca83968077009c4148835008e03d401d89bf113e32440d98c82807720a441a80c5094a1acc6638020807309bc16b4033803200040038a15000a06ba016c4e70065006600386fa802b0a8c26d85fc8017001c05680050002001c50b80ad01f20112003c00b0cf6001c2f9800a800f00640168155011e020c0138001000e028401f831b05fa176402f801508b20c546df8453049d00563f188b702ed001e0168019063a055401c80830a5a009c005848305860df459c8b37167639645368ac5139e024c3be878700ce005401d8041128e108400340418f0e209c419804f0332001a01dc027007200b40418155001614b4161837d1676024c3be8067002a1e043c389cf158a2ce472c84830076251c02086b7000d010601c80270106120c000806b0a060d3c335403b804e00e4016808302aa002c29682c306fa2cec049877d00ce00543c389cf158a2cdc5368b391cb2120c4138833009e001c35b8197128226c40208ec0800f00ec0fa8a8f00ea01a40468006809f1e043c383ab15be324444f80410655005600580930f021e1c01c8027010614b4161837d1676273c5628b3714da2ce472c819f005a120c27284d9009e0e84549803b0d6e25044a389b1135220cc00a835317020ebc07983210701019e21d8067036e1332049c0390016009c041852d05860df459f8d45166e34b459c8e591676024c3e5810f012e0e1c0d98383011a25ec16782cb069e0d4c19c8066812f002c07380fb0072009c041852d05860df459d89cf09060004272804f121e059403389411066070c281408f801619ec01c800b004e020c29682bd06fa2ce4636802d0032026459f8d450be6023c18e84eb007e0364125820902aa2cec3e589710efa1e1c1558295036e074403385610962066c059802b0239023e016803900160af404c8027010614b41be8b3f1a8a17cc59d89cf167239646368019090600044b88237018a13ac01a824b08820e140954083801617cc00580190002020c013867b025900b600585f3004e00e4005802d06122cfc6a28b3b139e1e3c0b3848300021f2c07d80e7011e10144878067128a25040e488330a05023e0058167004e00e40168309167e35143c780190a5e0c8c33d808f0f96039c07d82db012e02840b88b371a5a024c59d89cf16723964052408f812e00e4297800b0f1e00b40138309166e34b40498b3f1a8a2cec4e78b391cb2059c04787cb01f6039c08780a5809e25ea04bc01901ed024e4528c40809f009c01c848309ca1364035402d8016009c00c81fb0002020a00cc0f9001700040168019001628640f6801f04a2365a005c00500320004016876d0072009c044800b080204a4176400b805a006405c800a804b1bbc3e882230531002e0a980890dfa002c03183b90dde01fc30e82fe80330004016876d004e00e4241852f009e159404b883d014a28643ea877d0daa024c454814100321f1401287070e521c9c484864f09ae32740ea856f04b62cdc10181f914da315c2324093800200b43b680a514321f5436a80970072013c2b280270a5e3bdc4cc82a9023e1b0435f8b3b158a3a844e78105193a024a052c005012f00e40278565004e14bc000802d0eda025c50c86fd0a0e1f5425682a9023e22a43ce81410dde2cdc39487271a9629b4696864f04220ed479d82711939027605c8306812f1bf4027889b004e20e401c852f0552036c08f404f800200b43b68097013a029450c804f04de1f5436a80190d561c1c394872702ba0b12052c005012d027604b802d0289025e016801b04de02e4016801b04de027401c8157012e)))) (q (q (ReplayFast.packedGroup 6 0xb02022c00111861eb200dc001000628240058011050231c412c8b13177e34a445e88af18d21f9c3fb87fb004e006c2d24027894e068a00dc0c500e60a8c0a084ed003615b459c8b3718da39646a5802d049a38142a483870326148c16f87991b05006e23383431e49004e05c8388802309d4001c00100160044013800314060174241883d00361ecc031826d04de1a343e3801f01020ad436486db0db213ac06280c10a3a15b459c8b3b033e39645628ea1139e035c609809503d60be4278801280370004013805d107a002c241800314060044031826d04de01c400d876d00431f5412887ae80370aa4040852b004100261518de2800700040138011001627bc02287b30006006c241883d00c62834136826f02f21f5400484ed0e660b8c65180810d921b6c36c88e911d602cc28e856f03b60e5459b8b3d01c6033c0698353170629b40d883ae8007000402287b3001627bc013801109de01cc0298483107a018c506826d04de1f5406286bb1946045c47686a90e121c8c3908707015214742b781db16722cdc59d806100da01e472c8d1f14da273c0018e3d0b8625144898172808b000400589ef004e0044022805d0906018c136826f09da14ac2b78b39166e2cec72c81cb14da2b1475089cf03660234760814102c6020415484f11459018e002802680bb00440138053800a0a02022c045050a007415340278002009c026ca03017d005e1548a33002e320c16f81b908ed009e01386fc808b27bc02f8b3d17aa24bc136806b04dd009e0008027008a022c50680110016006c0128401022227bc4978bdb033e120c026856f0a3a02e4027c00102aa0bac17f8182809b00040458a0d001602e400084d701161ecc0aa806303060bfc175821f062218744e2825f19ba1b7c0bd4025800215740a98024808b0004013801b001627bc00882a9008a2ce459b8b3d1cb2347c5368bd5125e2834136826f0a0e02b427681b30a56050439985a6808b27bc68c84270541009e000800b003612b44f7801109de01cc15a8df516722cf46368d1f17aa24bc506826d04de145c062803502fa01ac4c3813d12a6239c21d80ad087215540134025804a022a017c01700f5006e0088281034e0a9a008c001002228340028001003600445018a0d13aa002c04484ef012e24bc5ed819f1bea0ad405c82fa803700040088a0d000a00040088a0d013a00040088a0d14062754005801b00a60d2459e8bd5125e0014027401b8002004450680050002004450680450002004402e8a0280230004005802f00361ecc05f80650f8e007c34682590faa1b6c36c8989009a0ad441e8067018a13ac074812305620044060851d0ada2ce459b819f1cb229b406b8ec0818300040d440bf83b202b204ac483056a2a12010c0c509d6001c2b68b39166e2cec0cf8e5914da2b1401080d703e609e47604071800222e4756401b800200bc7198071005e006c04a876d000a02b600083c8812b002c41c89f9083d006e04a80050035025631b800b054601c441c89f90bba00140008071005e02e408d80c30f5e0a3c46685d70baa172c33382d306d214140a44071800200bc12c8065800a00bc04a40498a0a032c0a4402f8002002c02487b3005e01c43ea809100ca02b41288178816700043d98877044225da056c83d0d76120c4f781170d521c8c390870705720314054851d03b6018412882f081530004133887680cb00043d987d50e6627bc045822f00ca1bf437784ef0a2e031459c84ad056a00e4052cd1f0aaa261c4738438812300043d987d50aba054c45e8299030e06241e98723018e094c0af84d310ca25ca038c00b13de24bc5ed819f000a01960458df7056a1bf202ac0010f6601943ea402f800201243d980a518e21f5414686bb00aa01c4048811706f600ba048c0010d760a3463886a90e461c1c174809f01520622038c0010f6615740a9809105321c8c08b4055851a01540518071029a02a632d82b0814b0124002809780aa02e40aa408f80020f346b28d7d06ce1dc202fc2a31bed0126024805f04a2023a049c987130a23ac480408f800222ea00ec00109da27bc03982a3199e031459c80fd18da396468f824d1c0a304c04d817d1ba60c0c00e82df12ce28bc564408385520d5202fc0050091016e00084ed0546016a024c001001627bc024848300ba14ac02f806709da15bc59c8b371cb2347c53681b3011a01ac28386fd028204fc15486070a423b04163835318160dba035c00109da120c29589ef0ade2ce472c808d03662cdc5368d1f18da01cc15180c502fa374c07e84a518263b044b3813b0409019e00088e480bf002c29589ef125e2f6c0cf80bd0df90176000800b13de006c27782a31bea2ce459e8bd5125e04cc02dc0c50465012600080a30092013c02d8c711a5222bc3fd87f9164e0d1402e85fe80b7002c0778053800213b429589ef00e60a8c66780c503ae14e459c80fd1056207c6368e59094a304c11f404f8002002c29589ef026204841a484ef00e60a8c59c8b37167a075c68f8a6d17aa374c05c88db103e042417a83b5075e04dc42384bd01bd01260228040808f0004051828f01fe0a22022c0c300a901060008c928017002c02080050159010600586fa806300042a787b31342104c00f87650db61b640d44019800215340c5849e8017002c018825103b2) (q (ReplayFast.packedGroup 6 0x314039801101fa0f6400a84810ada2ce459b8b3b18da39646a58e05006a09341098c1307060e1c0c98cfd073e0e8c16782830a0210a43658b19003615fa00bc0050341005603984f7053e0f640628141114e228429584810ada2ce459b8c6d1cb2352c7028035049a084c1c1838712f6148c0c98cfd073e0b3c2808b10802300040028a0d0006222c1408d28801b00040028a0d0006222c005c26f1a51001e0008005141a09b403340058c6e001c0028009807600c2002c001000e000c4458009113a05540bd800d0016001418385d908020a4405181828017000400680031116001c004889d02aa05ec08881830bf60004001888b000e002444e8155001a04440c1800b05660b4432b85eb10a20522006c001000e000c004889d001612144fc888b05a218040aa817b0f660ad400684eb000a15dc59c8c6d1942347c00980730a920042009c0010099004606280731c7201dc6e985a9169a3052006c155000a17542ec833303060bfc06a831680170004001888b05a22bec38f8cbc8013001c0048005004900260008007001212144fc87b302a6157414c8209056a002c06284eb000a15dc02a8b39140631b4039824a8017000400387b30aba054c14d82990006222c02882a1060235ac6f7836708be01640c68230801300043d9855d02a60a64001888b14120f4c3978cbc800f0004001888b000e00244d0800b113a1ebc3ea82e30db21b5c0ba861b18f5002e000854d031600642ca8509198213ec2298457082d002600380090172002c0068401000a0c1a006c001001209d400580030172001c00285071406000415489f91a322cec4e78ea1158a14ac44888971072121476f8eff128e25141248b7511d62b4c5458be7045601d40d282e103de150c0de8920801702e4003800500020a3c0ab8003111617ec03f40098002001c0018009113a1ebc005800d09da280c00f400d8002001c0018009113a002c13a89f90a56020c59c8d1f1cb222440028507140600346068c151ba60dbc0878498801b0004006800300122274003827513f20aa400580050a0e280c29580831676273c5628b391cb212144a388e904922b4c4a388ed11d600441c3802f05bd004651f80cf03a6069405a400d91b2000a005c11106d900260098007800209d4001888b053e001c00489a1001a00642a6818b0b2a1094255841108a6115c77c82551aca21741b8808f0a15002613a8007090e20e414f800313f202e40048897000a346459c8b37167631b475089cf05f200b4008800b018a0052008c00104ea001c41c848713f2000c05c87af0012001414f8d191676273c0168ea105f22b1459c8ca118da2cdc29588971116136c27384ef14060784008857f1866356c5aa801717ce09242e780470d421a7c4908029127e1fbc03b404780022e2c6a58487053e011403a8c8306ba04dc1b04045853e07ac2c74011800214ac21d81bb05ee157c58c896d18f9002e13a80071072121c4fc800301720024002829f1a322cec4e7802d1d420be459c8c6d166e225c0058011002b011c00a402d80021ebc001888b008900562958487053e00b4126824b002a15fc107820b03760bdc66389151631011e00087af090e000c4458b550b9e006c022c07314061bbc4a2896b18f9006e14f824d0496063c1ae401180021f9c00382751072121c004829f13f2346459d8ea105f22cdc6a58b391a3e000c05c87af000a222c08780cd01c2374c1638085024605ec2ea85d705a61f92005c001000e09d441c848700120a7c4fc8d1916763a8417c8ac5166e352c59c8c6d000602e4002852b1122225c60a8b55171600442e7800b00ea320c1ae8137049603c41b0400b890e0be4008829f083a07ac1e7816104990026000800304ea001c05c87af13f2121c445828f00161474022801b001101160ab8667054201bc5c680451bde0ccc0a4881b06321aa42f382fe801709d400380b913f202f459d8ea10016006e0008b390f5e000c44581570cce0a3c4fc805b000a280c0f1400b8006222c0ab848710720a84005833505ea379c1b4800505fe02c2005c0610102002a00bc29f0482004403482768023033412b40078002000c44580b9000e26841ac400784ea000c4fc8485000e14ac0418b39167639644e78011018a13ac46c8017190e251a00bc275000e00444fc852b01062ce472c80c509d60e1c245808d16762b142428003049230545698016802302e4025400b8002000c445810302f5001e0008275090a27e405c87af0006222c0ab828f0cce001c00480051672028c2ea85d700b60a241698a030091001e00280468007000400580031412006c00387b300222c2c053805315f613bc0398cbd0dfe1bec30f805d018a1c2415a83d90072020405b851d0ada2ce459d8c6d1cb22b141258e3d091607cc0f58d4f038606fc351400780061bfc00580030022018c035852b00a6019427582a3003612042b68b3b158a1bec040800703d6000465e81f30e1206f4214406b800228241378b0c80c7000c37f80010006004400580650036282403180d080cb00042d2406380a613b424082a900e603141ec805d0a5605042b68b39166e31b45368035049604fc05d8d6c80bb00041378c9280a700041368b12803700040018a0900361ecc0088b0b050231c40138afb012234a465e88af00721fec2aa855b093a) (ReplayFast.packedGroup 6 0x140048051010e0314018807f0066137c0088dd31c720aec0d98383001e00e4003401380220014031803300120094009828100fa01d459c8b371cb2347c536801d006e26144c3895311d601c4013870900ca00e402c8b25003601340248c09027612c40418d22806f00240288086803b014400a8086801b014c148400b803a002a003c0070016003401b4087801a080201fc007001a00fa000c00102290216006800101d9000e00680010006001c0ff402b801a00aa041c00102b50206006816e80ff0a94001407d83f6000a011c00d004501ee003867480f3001c00682e680ef001c376407580060c240054073999e002a038c0070ded01be00680010b3101b6000800d124901ae6cd800a80d334640054067800e0b12032c001001a1ed2031c00d000233e2030c001001a233202fc0070de50176003849280b7000400687c080b3111c0014057801a054202ac00d02a9014e003808680a3001c050404f801a0004733404d80022722025c00112d501262af800a808f00044e34045800e027a021c00104b100ee006815680731e240014035800225b2019c167000500c6275800a805f02bc001402d89de002a014c5710015009e3e58002804b14ac0054021801627ec001401f824e000a00cc00313fa002a00bc00d0ccd0056276800a802700341834011800e0e3a007c00b000600044fd8092801702ac003c001000e00340028a0f04c622ea003c0030002001c005800d0f8205542f980f90b32399c14885d5009e060c2ad82ff03ba0c42005c003001613bc275803280170004001800f13f6003404c800b09020b0c00380050be60044062857716722cec59f8c6d1cb22b144e78d450882092c3e587150f421b3c36681f30c9a2512008c2370015003e0008003000e00340028cf905a217cc2cc8023001e1874462400b800e0034001800102aa1f042f980f90b32028c0118281030a37c407540078006059c00380050342004c24289fb002a07ec006800b1a322ce459d8e591a3e2b1400880170f061e24004801909da006e001822503660234520401980021df467c8e0b040232bc0bf871a802f000c00a80050342004c24289fb02ce002c68c8b3b158a004459f8d45166e352c29580070f9603ec04c80e7002e136400d83a1072e06f41e7801906e5006e00180050342001c00b84d9002627ec00a81670016346459f8d450f96039c04c848516762b140088b371a9614ac0dd88590506006613f8075026e337a00bc003002a00140d0801313f6002c295800702ce346459f8d450f96039c04c80fb021e121459d8ac500222cdc6a58b391cb2006c0d98383011a2a9c67e834f043609fa005c003000200140068cf9002a07ec0054015800a0a0400680090146008c11a401380060004002800d19f2068400b8481000e0054295816700261df43c187890012008c01082db017a199c3348b370b8217542ec85d70086003c657861d09da1aac00d842c8027000c0068017000a0094057801f0052000c0de802501ce026400281a1002e120400380150a56059c00c81f3002604dc09d8a9b158a31ac59d807d0ada136410d8cdf154a0b3420582f7065d007e0018005001a009405780e701f6005c0d08007164a2b7c1cb8aa5003e13641d08027005301840408200804f000c0dd802501ce026400281a1002e120400a852b004e1634009401f800600140d080170902001c00a852b02ce007a013c003002e00140d080150a56059c0dd8f0d10b10096001800d000a068401285f3004100960018017000a068400a852b02ce351c05e40218006000450389f5024a231200fc56d00362cdc6a580f4803715b459c8e59011a06cc1634019800600140d08017090200542958167037a0dcc54c81f2802f00040028281001a2efa00ac003000200141378a0702d5004e001816703e62a6413f40118006059c0348328800f000c003800504da089a006c67b000500262f98002800f0a9c001867b0be60d02002c0f900070004001888b000a283400987b30faa001c3468cb914921bfc3908c7b139224c4694815904d9001e0008005002628343d987d50006222c00387c70db2262c63d400780020044003800d000a004c50687b30faa00240018015002e05e404582e311421b6c36c80190a3a02ca00bc001000a004c004801513de0044256800709da28343d987d50d761ccc15a80c50a2e045c6fb8039014a2ce200ac001000e0014009800909da00442408a0d0f661f54399800311163aa465e82b5018a145c01c87210a3a155463d856d1296240c02b401380020014506801700263ab40388733001a001c27680150546031407e801b003e27bc02f8b3918da396468f8e05049a026c1c18e390432261200fc0130dfd006e0008013002a001c0068005141a01c400b801d004d00560008005141a0d6a009c001000a283400a80130eda008400d40138002001400a8259001a001c00b801f002603142758481055214ac2b68b391cb2304c59d8ea1158a31b404a883d010206ec0de8207008a03c4072401f8002001406880158002003400380170a560aa40028a0d0006222c276801500ca12144f7856d1672347c00d801f0f5e1f5439982e3130a1b64286401f8006228400c8010803700040028a0d0cee02b200cc9ef090a20f40408394802b0004003801709da003429582a90006))) (q (ReplayFast.packedGroup 3 0x12c000400d8032000c004c009009d002e00c8063003e000c01089d500ba00d400040098032008400f89d500be01dc65786ab102e012c0424007800a001c006800900aa002a006c00700f2016c02a8063002e002401f80cb00460472005c05100de0bf2003c005000e01e4004803b04de01440c2800d00c2002a006c26f007606240068066801700ac020811d0196032400b80471ad5001e00280110066001c5d1819f00d2002c1538045004a21d401e802d0052119c040400b806601a40358015000a010a003c007000a01e2003c011000a004c003800b0085001e00980c5006201cc59c8e59182631b459b8d4b1a3e) (q (ReplayFast.packedGroup 1 0x7c728800302fe0022000c021003e000402584b28003000400680570032018c001802113aa01b402681de8003008400c8063003e002c00189d500f6) (ReplayFast.packedGroup 0 0x1401b802f000e000c006800100a9000e010801900c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700251 : (runProg 6 (evenMask 217) (s700251,get4 s700251 0) p700251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h24 h40 h80 h108 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s700251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2577 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z605,Z3292,Z605,Z605⟩,⟨Z1249,Z3865,Z1249,Z1249⟩,Z1871⟩,⟨⟨Z161,(R u118 Z2782 118),Z161,Z161⟩,⟨Z748,Z3412,Z748,Z748⟩,Z1411,(R u40 Z2041 40)⟩,⟨⟨Z276,Z2983,Z276,Z276⟩,⟨Z954,Z3536,Z954,Z954⟩,Z1536,(R u108 Z2269 108)⟩,⟨⟨Z391,(R Z3180 u54 54),Z391,Z391⟩,⟨(R (R Z1118 u24 24) u54 54),Z3716,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1639,Z2385⟩⟩,⟨⟨⟨Z61,Z2634,Z61,Z61⟩,⟨Z647,Z3308,Z647,Z647⟩,⟨(R u25 Z1298 25),Z3881,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1922 u97 97)⟩,⟨⟨Z185,Z2803,Z185,Z185⟩,⟨Z779,Z3441,Z779,Z779⟩,Z1437,(R u41 Z2090 41)⟩,⟨⟨Z298,(R Z3025 u57 57),Z298,Z298⟩,⟨Z993,Z3572,Z993,Z993⟩,Z1556,(R u105 Z2308 105)⟩,⟨⟨(R Z481 u9 9),Z3211,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1162,Z3763,Z1162,Z1162⟩,Z1727,Z2408⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2681,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z688,Z3327,Z688,Z688⟩,⟨(R u25 Z1345 25),Z3909,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1972 u104 104)⟩,⟨⟨(R u1 Z213 1),Z2827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z795,Z3465,Z795,Z795⟩,Z1471,(R u108 (R u105 Z2147 105) 108)⟩,⟨⟨Z320,(R Z3075 u44 44),Z320,Z320⟩,⟨Z1036,Z3619,Z1036,Z1036⟩,Z1582,Z2340⟩,⟨⟨Z521,Z3236,Z521,Z521⟩,⟨Z1189,Z3803,Z1189,Z1189⟩,Z1765,Z2428⟩⟩,⟨⟨⟨Z141,(R u118 Z2762 118),Z141,Z141⟩,⟨Z722,Z3359,Z722,Z722⟩,(R u89 Z1382 89),(R Z2024 u104 104)⟩,⟨⟨Z256,Z2875,Z256,Z256⟩,⟨(R Z908 u17 17),Z3508,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1509,(R u105 Z2212 105)⟩,⟨⟨Z344,Z3119,Z344,Z344⟩,⟨(R Z1065 u17 17),Z3670,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1601,Z2365⟩,⟨⟨Z565,Z3270,Z565,Z565⟩,⟨Z1233,Z3847,Z1233,Z1233⟩,Z1809,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2588 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,Z3296,Z618,Z618⟩,⟨(R u25 Z1261 25),Z3869,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1892 u33 33)⟩,⟨⟨Z173,(R u118 Z2786 118),Z173,Z173⟩,⟨Z763,Z3418,Z763,Z763⟩,Z1425,(R u40 Z2045 40)⟩,⟨⟨Z283,Z2999,Z283,Z283⟩,⟨Z967,Z3542,Z967,Z967⟩,Z1540,Z2276⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3190,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u118 Z1125 118),Z3724,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1647,Z2389⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2638,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z658,Z3312,Z658,Z658⟩,⟨(R u89 Z1317 89),Z3885,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u40 Z1928 40)⟩,⟨⟨Z189,Z2807,Z189,Z189⟩,⟨Z783,Z3447,Z783,Z783⟩,Z1443,(R u105 Z2106 105)⟩,⟨⟨Z304,Z3034,Z304,Z304⟩,⟨Z1003,Z3578,Z1003,Z1003⟩,Z1560,(R u105 Z2315 105)⟩,⟨⟨Z497,Z3223,Z497,Z497⟩,⟨Z1167,Z3769,Z1167,Z1167⟩,(R Z1736 u33 33),Z2413⟩⟩,⟨⟨⟨Z113,(R u49 Z2700 49),Z113,Z113⟩,⟨Z694,Z3333,Z694,Z694⟩,⟨(R u25 Z1355 25),Z3915,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R u40 Z1987 40)⟩,⟨⟨(R u65 Z226 65),Z2831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z883,Z3488,Z883,Z883⟩,(R u89 Z1480 89),Z2170⟩,⟨⟨Z329,(R u108 Z3081 108),Z329,Z329⟩,⟨(R Z1040 u116 116),Z3635,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1586,Z2344⟩,⟨⟨Z531,Z3258,Z531,Z531⟩,⟨Z1194,Z3822,Z1194,Z1194⟩,Z1784,(R u40 Z2437 40)⟩⟩,⟨⟨⟨Z149,(R u118 Z2769 118),Z149,Z149⟩,⟨Z728,Z3368,Z728,Z728⟩,Z1399,(R Z2028 u104 104)⟩,⟨⟨Z261,Z2957,Z261,Z261⟩,⟨Z923,Z3514,Z923,Z923⟩,Z1513,(R u108 Z2257 108)⟩,⟨⟨Z348,Z3133,Z348,Z348⟩,⟨Z1071,Z3690,Z1071,Z1071⟩,Z1605,Z2369⟩,⟨⟨Z579,Z3274,Z579,Z579⟩,⟨Z1237,Z3853,Z1237,Z1237⟩,(R Z1817 u97 97),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2612 113),Z35,Z35⟩,⟨Z627,Z3300,Z627,Z627⟩,⟨(R u89 Z1277 89),Z3873,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1897 u33 33)⟩,⟨⟨Z177,Z2791,Z177,Z177⟩,⟨Z770,Z3427,Z770,Z770⟩,Z1429,(R u40 Z2049 40)⟩,⟨⟨Z287,Z3007,Z287,Z287⟩,⟨Z972,Z3557,Z972,Z972⟩,Z1545,(R u41 Z2283 41)⟩,⟨⟨Z471,(R u118 Z3195 118),Z471,Z471⟩,⟨(R u118 Z1136 118),Z3753,(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R Z1655 u80 80),Z2396⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z669 u73 73),Z3319,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1321 89),Z3897,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u118 Z1956 118)⟩,⟨⟨Z193,Z2816,Z193,Z193⟩,⟨Z787,Z3454,Z787,Z787⟩,Z1447,(R u41 Z2124 41)⟩,⟨⟨Z308,(R Z3049 u121 121),Z308,Z308⟩,⟨(R Z1011 u24 24),Z3593,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1567,Z2326⟩,⟨⟨(R Z508 u73 73),Z3228,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1171 u24 24),Z3776,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1751,Z2417⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z705,Z3340,Z705,Z705⟩,(R u89 Z1368 89),Z2016⟩,⟨⟨(R u65 Z233 65),Z2837,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z898,Z3495,Z898,Z898⟩,(R u89 Z1490 89),(R u41 Z2186 41)⟩,⟨⟨Z333,(R Z3100 u116 116),Z333,Z333⟩,⟨Z1045,Z3645,Z1045,Z1045⟩,Z1593,Z2348⟩,⟨⟨Z544,Z3262,Z544,Z544⟩,⟨Z1198,Z3827,Z1198,Z1198⟩,(R Z1789 u33 33),(R u108 Z2467 108)⟩⟩,⟨⟨⟨Z153,(R u118 Z2773 118),Z153,Z153⟩,⟨Z738,Z3385,Z738,Z738⟩,Z1403,(R u40 Z2033 40)⟩,⟨⟨Z265,Z2961,Z265,Z265⟩,⟨(R Z933 u81 81),Z3524,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1517,(R u108 Z2261 108)⟩,⟨⟨Z353,Z3147,Z353,Z353⟩,⟨(R Z1093 u81 81),Z3697,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1629,Z2373⟩,⟨⟨(R Z589 u44 44),Z3278,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1241,Z3857,Z1241,Z1241⟩,(R u40 Z1831 40),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2616 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z640 u9 9),Z3304,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1290 25),Z3877,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1906⟩,⟨⟨Z181,Z2795,Z181,Z181⟩,⟨(R Z774 u80 80),Z3434,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1433,(R u40 Z2055 40)⟩,⟨⟨Z292,Z3017,Z292,Z292⟩,⟨(R Z986 u81 81),Z3563,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1551,(R u41 Z2295 41)⟩,⟨⟨Z475,(R u118 Z3202 118),Z475,Z475⟩,⟨Z1142,Z3759,Z1142,Z1142⟩,Z1712,Z2400⟩⟩,⟨⟨⟨Z88,Z2646,Z88,Z88⟩,⟨Z677,Z3323,Z677,Z677⟩,⟨Z1340,Z3903,Z1340,Z1340⟩,(R u118 Z1960 118)⟩,⟨⟨(R u1 Z200 1),Z2820,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z791,Z3460,Z791,Z791⟩,(R u25 Z1460 25),(R Z2143 u44 44)⟩,⟨⟨Z315,Z3056,Z315,Z315⟩,⟨Z1016,Z3615,Z1016,Z1016⟩,Z1571,Z2333⟩,⟨⟨Z517,Z3232,Z517,Z517⟩,⟨Z1183,Z3784,Z1183,Z1183⟩,Z1756,Z2424⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2720 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z718 u80 80),Z3347,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u89 Z1378 89),Z2020⟩,⟨⟨Z247,(R u40 Z2846 40),Z247,Z247⟩,⟨Z902,Z3501,Z902,Z902⟩,Z1502,(R u108 (R u105 Z2199 105) 108)⟩,⟨⟨Z340,Z3109,Z340,Z340⟩,⟨Z1052,Z3661,Z1052,Z1052⟩,Z1597,Z2358⟩,⟨⟨Z557,Z3266,Z557,Z557⟩,⟨Z1229,Z3831,Z1229,Z1229⟩,Z1798,(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z157,(R u118 Z2777 118),Z157,Z157⟩,⟨Z742,Z3394,Z742,Z742⟩,Z1407,(R u40 Z2037 40)⟩,⟨⟨Z269,Z2965,Z269,Z269⟩,⟨Z942,Z3530,Z942,Z942⟩,Z1528,(R u108 Z2265 108)⟩,⟨⟨(R Z374 u24 24),Z3164,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1103,Z3704,Z1103,Z1103⟩,Z1633,Z2378⟩,⟨⟨(R u108 Z595 108),Z3282,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1245,Z3861,Z1245,Z1245⟩,Z1848,(R u118 (R u113 Z2554 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2578 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u108 Z607 108),Z3293,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1251,Z3866,Z1251,Z1251⟩,Z1874⟩,⟨⟨Z164,(R u118 Z2783 118),Z164,Z164⟩,⟨Z749,Z3413,Z749,Z749⟩,Z1412,(R u40 Z2042 40)⟩,⟨⟨Z277,Z2990,Z277,Z277⟩,⟨Z956,Z3538,Z956,Z956⟩,Z1537,(R u108 Z2271 108)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3181,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1119 u24 24) u54 54),Z3719,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1641,Z2386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z648,Z3309,Z648,Z648⟩,⟨Z1314,Z3882,Z1314,Z1314⟩,(R Z1923 u97 97)⟩,⟨⟨Z186,Z2804,Z186,Z186⟩,⟨Z780,Z3443,Z780,Z780⟩,Z1438,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z300,Z3030,Z300,Z300⟩,⟨Z997,Z3574,Z997,Z997⟩,Z1557,(R u105 Z2309 105)⟩,⟨⟨(R Z483 u9 9),Z3219,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1164,Z3764,Z1164,Z1164⟩,Z1731,Z2410⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2692 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z689,Z3328,Z689,Z689⟩,⟨(R u25 Z1352 25),Z3910,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1977⟩,⟨⟨Z218,Z2828,Z218,Z218⟩,⟨Z796,Z3467,Z796,Z796⟩,(R u89 Z1474 89),(R u105 Z2150 105)⟩,⟨⟨Z322,(R Z3076 u44 44),Z322,Z322⟩,⟨(R Z1037 u116 116),Z3620,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1583,Z2341⟩,⟨⟨Z522,Z3243,Z522,Z522⟩,⟨Z1191,Z3806,Z1191,Z1191⟩,Z1770,Z2431⟩⟩,⟨⟨⟨Z146,(R u118 Z2763 118),Z146,Z146⟩,⟨(R Z723 u80 80),Z3361,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u89 Z1383 89),(R Z2025 u104 104)⟩,⟨⟨Z257,(R u118 Z2881 118),Z257,Z257⟩,⟨Z920,Z3509,Z920,Z920⟩,Z1510,(R u108 Z2254 108)⟩,⟨⟨Z345,Z3121,Z345,Z345⟩,⟨(R Z1067 u17 17),Z3672,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1602,Z2366⟩,⟨⟨Z567,Z3271,Z567,Z567⟩,⟨Z1234,Z3848,Z1234,Z1234⟩,Z1810,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2590 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z620,Z3297,Z620,Z620⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3870,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1893 u33 33)⟩,⟨⟨Z174,Z2787,Z174,Z174⟩,⟨Z764,Z3420,Z764,Z764⟩,Z1426,(R u40 Z2046 40)⟩,⟨⟨Z284,Z3004,Z284,Z284⟩,⟨Z968,Z3543,Z968,Z968⟩,Z1541,(R u41 Z2277 41)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u118 Z3192 118),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1127,Z3733,Z1127,Z1127⟩,Z1650,Z2390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z660,Z3313,Z660,Z660⟩,⟨(R u89 Z1318 89),Z3886,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u40 Z1935 40)⟩,⟨⟨Z190,Z2808,Z190,Z190⟩,⟨Z784,Z3449,Z784,Z784⟩,Z1444,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z305,Z3035,Z305,Z305⟩,⟨Z1004,Z3579,Z1004,Z1004⟩,Z1561,(R u105 Z2319 105)⟩,⟨⟨Z498,Z3225,Z498,Z498⟩,⟨Z1168,Z3771,Z1168,Z1168⟩,(R Z1737 u33 33),Z2414⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2705 u54 54),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z695,Z3335,Z695,Z695⟩,⟨(R u25 Z1356 25),Z3916,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2003⟩,⟨⟨(R u65 Z227 65),Z2832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z894,Z3489,Z894,Z894⟩,(R u89 Z1484 89),(R u41 Z2181 41)⟩,⟨⟨Z330,(R u108 Z3088 108),Z330,Z330⟩,⟨(R Z1041 u116 116),Z3637,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1587,Z2345⟩,⟨⟨(R Z536 u9 9),Z3259,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1195,Z3823,Z1195,Z1195⟩,Z1785,(R Z2458 u44 44)⟩⟩,⟨⟨⟨Z150,(R u118 Z2770 118),Z150,Z150⟩,⟨Z735,Z3372,Z735,Z735⟩,Z1400,Z2029⟩,⟨⟨Z262,Z2958,Z262,Z262⟩,⟨Z925,Z3515,Z925,Z925⟩,Z1514,(R u108 Z2258 108)⟩,⟨⟨Z349,Z3134,Z349,Z349⟩,⟨Z1072,Z3691,Z1072,Z1072⟩,Z1606,Z2370⟩,⟨⟨Z586,Z3275,Z586,Z586⟩,⟨Z1238,Z3854,Z1238,Z1238⟩,Z1818,(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2613 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z628,Z3301,Z628,Z628⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3874,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1899⟩,⟨⟨Z178,Z2792,Z178,Z178⟩,⟨(R Z771 u80 80),Z3428,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1430,(R u40 Z2050 40)⟩,⟨⟨Z288,Z3008,Z288,Z288⟩,⟨Z980,Z3559,Z980,Z980⟩,Z1546,(R u41 Z2288 41)⟩,⟨⟨Z472,(R u118 Z3198 118),Z472,Z472⟩,⟨(R u118 Z1139 118),Z3755,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1656 u80 80),Z2397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2643,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z670 u73 73),Z3320,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1322 89),Z3898,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1957⟩,⟨⟨Z194,Z2817,Z194,Z194⟩,⟨Z788,Z3455,Z788,Z788⟩,(R u25 Z1452 25),(R u41 Z2125 41)⟩,⟨⟨Z309,(R Z3051 u121 121),Z309,Z309⟩,⟨(R Z1012 u24 24),Z3595,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1568,Z2329⟩,⟨⟨(R Z509 u73 73),Z3229,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1172 u24 24),Z3778,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1753,Z2418⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u118 (R u113 Z2714 113) 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z706,Z3341,Z706,Z706⟩,(R u89 Z1369 89),Z2017⟩,⟨⟨(R u65 Z237 65),Z2838,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z899,Z3496,Z899,Z899⟩,(R u89 Z1492 89),(R Z2195 u44 44)⟩,⟨⟨Z334,Z3105,Z334,Z334⟩,⟨Z1046,Z3647,Z1046,Z1046⟩,Z1594,Z2349⟩,⟨⟨Z545,Z3263,Z545,Z545⟩,⟨Z1199,Z3828,Z1199,Z1199⟩,(R Z1791 u33 33),(R u108 Z2473 108)⟩⟩,⟨⟨⟨Z154,(R u118 Z2774 118),Z154,Z154⟩,⟨Z739,Z3388,Z739,Z739⟩,Z1404,(R u40 Z2034 40)⟩,⟨⟨Z266,Z2962,Z266,Z266⟩,⟨(R Z934 u81 81),Z3525,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1518,(R u108 Z2262 108)⟩,⟨⟨Z354,(R Z3156 u121 121),Z354,Z354⟩,⟨(R Z1094 u81 81),Z3699,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1630 u24 24),Z2374⟩,⟨⟨(R Z590 u44 44),Z3279,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1242,Z3858,Z1242,Z1242⟩,(R u40 Z1837 40),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2617 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z643 u9 9),Z3305,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1291 25),Z3878,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1911⟩,⟨⟨Z182,Z2796,Z182,Z182⟩,⟨(R Z775 u80 80),Z3436,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1434,(R u40 Z2056 40)⟩,⟨⟨Z293,Z3018,Z293,Z293⟩,⟨(R Z988 u81 81),Z3564,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1552,Z2300⟩,⟨⟨Z478,Z3203,Z478,Z478⟩,⟨Z1148,Z3760,Z1148,Z1148⟩,Z1724,Z2401⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z678,Z3324,Z678,Z678⟩,⟨Z1341,Z3904,Z1341,Z1341⟩,(R u118 Z1967 118)⟩,⟨⟨(R u1 Z201 1),Z2821,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z792,Z3462,Z792,Z792⟩,(R u25 Z1464 25),(R u108 (R u105 Z2144 105) 108)⟩,⟨⟨Z317,Z3061,Z317,Z317⟩,⟨Z1018,Z3616,Z1018,Z1018⟩,Z1572,Z2337⟩,⟨⟨Z518,Z3233,Z518,Z518⟩,⟨Z1186,Z3793,Z1186,Z1186⟩,Z1757,Z2425⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2724 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z719 u80 80),Z3351,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1379 89),Z2021⟩,⟨⟨Z249,(R (R Z2862 u24 24) u54 54),Z249,Z249⟩,⟨Z903,Z3503,Z903,Z903⟩,Z1503,(R u108 (R u105 Z2200 105) 108)⟩,⟨⟨Z341,Z3113,Z341,Z341⟩,⟨Z1056,Z3665,Z1056,Z1056⟩,Z1598,Z2359⟩,⟨⟨(R Z561 u73 73),Z3267,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1230,Z3832,Z1230,Z1230⟩,Z1799,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z158,(R u118 Z2778 118),Z158,Z158⟩,⟨Z745,Z3395,Z745,Z745⟩,Z1408,(R u40 Z2038 40)⟩,⟨⟨Z270,Z2966,Z270,Z270⟩,⟨Z943,Z3531,Z943,Z943⟩,Z1529,(R u108 Z2266 108)⟩,⟨⟨Z380,Z3165,Z380,Z380⟩,⟨Z1112,Z3706,Z1112,Z1112⟩,Z1634,Z2380⟩,⟨⟨Z599,Z3283,Z599,Z599⟩,⟨Z1246,Z3862,Z1246,Z1246⟩,(R u108 Z1853 108),(R u118 (R u113 Z2555 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2579 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u108 Z611 108),Z3294,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u25 Z1256 25),Z3867,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1879⟩,⟨⟨Z165,(R u118 Z2784 118),Z165,Z165⟩,⟨Z761,Z3415,Z761,Z761⟩,Z1413,(R u40 Z2043 40)⟩,⟨⟨Z281,(R Z2996 u121 121),Z281,Z281⟩,⟨(R Z960 u17 17),Z3539,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1538,(R u108 Z2272 108)⟩,⟨⟨(R Z402 u104 104),(R Z3182 u54 54),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1120 u54 54),Z3721,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1643,Z2387⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2636,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z653,Z3310,Z653,Z653⟩,⟨(R u89 Z1315 89),Z3883,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1924⟩,⟨⟨Z187,Z2805,Z187,Z187⟩,⟨Z781,Z3445,Z781,Z781⟩,Z1439,(R u105 Z2101 105)⟩,⟨⟨Z302,Z3031,Z302,Z302⟩,⟨Z998,Z3575,Z998,Z998⟩,Z1558,(R u105 Z2313 105)⟩,⟨⟨(R Z484 u9 9),Z3221,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1165,Z3765,Z1165,Z1165⟩,Z1732,Z2411⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2694 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z692,Z3331,Z692,Z692⟩,⟨(R u25 Z1353 25),Z3911,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R u40 Z1985 40)⟩,⟨⟨(R u65 Z221 65),Z2829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z797,Z3469,Z797,Z797⟩,(R u89 Z1478 89),(R u105 Z2152 105)⟩,⟨⟨Z323,(R Z3077 u44 44),Z323,Z323⟩,⟨(R Z1038 u116 116),Z3632,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1584,Z2342⟩,⟨⟨Z529,Z3246,Z529,Z529⟩,⟨Z1192,Z3809,Z1192,Z1192⟩,Z1774,Z2434⟩⟩,⟨⟨⟨Z147,(R u118 Z2764 118),Z147,Z147⟩,⟨Z724,Z3363,Z724,Z724⟩,Z1392,(R Z2026 u104 104)⟩,⟨⟨Z258,(R (R Z2891 u104 104) u116 116),Z258,Z258⟩,⟨Z921,Z3510,Z921,Z921⟩,Z1511,(R u108 Z2255 108)⟩,⟨⟨Z346,(R Z3130 u57 57),Z346,Z346⟩,⟨(R Z1068 u17 17),Z3680,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1603,Z2367⟩,⟨⟨Z568,Z3272,Z568,Z568⟩,⟨Z1235,Z3849,Z1235,Z1235⟩,(R Z1813 u97 97),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2591 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z621,Z3298,Z621,Z621⟩,⟨(R u89 Z1272 89),Z3871,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R Z1894 u33 33)⟩,⟨⟨Z175,Z2789,Z175,Z175⟩,⟨Z765,Z3422,Z765,Z765⟩,Z1427,(R u40 Z2047 40)⟩,⟨⟨Z285,Z3005,Z285,Z285⟩,⟨Z969,Z3553,Z969,Z969⟩,Z1542,(R u41 Z2281 41)⟩,⟨⟨Z459,(R u118 Z3193 118),Z459,Z459⟩,⟨(R u118 Z1128 118),Z3735,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z1653 u80 80),Z2391⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2640,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z665 u73 73),Z3317,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1319 89),Z3893,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R u40 Z1939 40)⟩,⟨⟨Z191,Z2813,Z191,Z191⟩,⟨Z785,Z3451,Z785,Z785⟩,Z1445,Z2117⟩,⟨⟨Z306,Z3042,Z306,Z306⟩,⟨Z1005,Z3589,Z1005,Z1005⟩,Z1562,(R u105 Z2320 105)⟩,⟨⟨Z499,Z3226,Z499,Z499⟩,⟨(R Z1169 u24 24),Z3773,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1749,Z2415⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z697,Z3337,Z697,Z697⟩,(R u25 Z1357 25),Z2014⟩,⟨⟨(R u65 Z231 65),Z2833,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z895,Z3491,Z895,Z895⟩,(R u89 Z1485 89),(R u41 Z2182 41)⟩,⟨⟨Z331,(R u108 Z3094 108),Z331,Z331⟩,⟨Z1042,Z3639,Z1042,Z1042⟩,Z1588,Z2346⟩,⟨⟨(R Z538 u9 9),Z3260,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1196,Z3824,Z1196,Z1196⟩,(R Z1786 u33 33),(R u108 Z2462 108)⟩⟩,⟨⟨⟨Z151,(R u118 Z2771 118),Z151,Z151⟩,⟨Z736,Z3375,Z736,Z736⟩,Z1401,(R u40 Z2031 40)⟩,⟨⟨Z263,Z2959,Z263,Z263⟩,⟨Z929,Z3521,Z929,Z929⟩,Z1515,(R u108 Z2259 108)⟩,⟨⟨Z350,Z3135,Z350,Z350⟩,⟨Z1082,Z3692,Z1082,Z1082⟩,(R Z1627 u24 24),Z2371⟩,⟨⟨(R Z587 u44 44),Z3276,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1239,Z3855,Z1239,Z1239⟩,(R u40 Z1824 40),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2614 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z634,Z3302,Z634,Z634⟩,⟨Z1288,Z3875,Z1288,Z1288⟩,Z1900⟩,⟨⟨Z179,Z2793,Z179,Z179⟩,⟨(R Z772 u80 80),Z3432,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1431,(R u40 Z2053 40)⟩,⟨⟨Z289,Z3009,Z289,Z289⟩,⟨(R Z984 u81 81),Z3560,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1548,(R u41 Z2289 41)⟩,⟨⟨Z473,(R u118 Z3199 118),Z473,Z473⟩,⟨(R u118 Z1140 118),Z3756,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1657 u80 80),Z2398⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z671,Z3321,Z671,Z671⟩,⟨(R u89 Z1323 89),Z3901,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u118 Z1958 118)⟩,⟨⟨(R u1 Z195 1),Z2818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z789,Z3456,Z789,Z789⟩,(R u25 Z1453 25),(R u41 Z2126 41)⟩,⟨⟨Z310,Z3052,Z310,Z310⟩,⟨(R Z1014 u24 24),Z3613,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1569,Z2331⟩,⟨⟨(R Z510 u73 73),Z3230,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R Z1173 u24 24),Z3780,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1754,Z2422⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2718 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z714,Z3343,Z714,Z714⟩,(R u89 Z1370 89),Z2018⟩,⟨⟨(R u65 Z238 65),Z2839,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z900,Z3498,Z900,Z900⟩,Z1497,(R u108 (R u105 Z2197 105) 108)⟩,⟨⟨Z335,Z3107,Z335,Z335⟩,⟨Z1050,Z3649,Z1050,Z1050⟩,Z1595,Z2351⟩,⟨⟨Z546,Z3264,Z546,Z546⟩,⟨Z1200,Z3829,Z1200,Z1200⟩,Z1796,(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨⟨Z155,(R u118 Z2775 118),Z155,Z155⟩,⟨Z740,Z3392,Z740,Z740⟩,Z1405,(R u40 Z2035 40)⟩,⟨⟨Z267,Z2963,Z267,Z267⟩,⟨Z936,Z3527,Z936,Z936⟩,Z1519,(R u108 Z2263 108)⟩,⟨⟨(R u40 Z357 40),(R Z3157 u121 121),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1095,Z3701,Z1095,Z1095⟩,(R Z1631 u24 24),Z2375⟩,⟨⟨(R Z591 u44 44),Z3280,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1243,Z3859,Z1243,Z1243⟩,(R Z1842 u44 44),(R Z2548 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z2626 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z644 u9 9),Z3306,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1296 25),Z3879,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1912⟩,⟨⟨Z183,Z2797,Z183,Z183⟩,⟨Z776,Z3437,Z776,Z776⟩,Z1435,(R u41 Z2085 41)⟩,⟨⟨Z294,Z3019,Z294,Z294⟩,⟨Z989,Z3566,Z989,Z989⟩,Z1553,(R u105 Z2303 105)⟩,⟨⟨Z479,(R u118 Z3204 118),Z479,Z479⟩,⟨Z1160,Z3761,Z1160,Z1160⟩,Z1725,Z2402⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2648,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z679,Z3325,Z679,Z679⟩,⟨(R u25 Z1342 25),Z3907,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R u118 Z1969 118)⟩,⟨⟨(R u1 Z206 1),Z2822,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z793,Z3463,Z793,Z793⟩,(R u25 Z1465 25),(R u108 (R u105 Z2145 105) 108)⟩,⟨⟨Z318,(R Z3073 u44 44),Z318,Z318⟩,⟨Z1023,Z3617,Z1023,Z1023⟩,Z1573,Z2338⟩,⟨⟨Z519,Z3234,Z519,Z519⟩,⟨Z1187,Z3794,Z1187,Z1187⟩,(R Z1762 u97 97),Z2426⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2725 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z720 u80 80),Z3352,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u89 Z1380 89),Z2022⟩,⟨⟨Z250,(R u118 Z2868 118),Z250,Z250⟩,⟨(R Z906 u17 17),Z3505,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1504,(R u105 Z2209 105)⟩,⟨⟨Z342,Z3114,Z342,Z342⟩,⟨Z1057,Z3666,Z1057,Z1057⟩,Z1599,Z2363⟩,⟨⟨(R Z562 u73 73),Z3268,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1231,Z3842,Z1231,Z1231⟩,Z1801,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z159,(R u118 Z2779 118),Z159,Z159⟩,⟨Z746,Z3397,Z746,Z746⟩,Z1409,(R u40 Z2039 40)⟩,⟨⟨Z272,(R Z2970 u57 57),Z272,Z272⟩,⟨Z944,Z3533,Z944,Z944⟩,Z1530,(R u108 Z2267 108)⟩,⟨⟨Z382,Z3168,Z382,Z382⟩,⟨(R Z1116 u24 24),Z3708,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1636,Z2382⟩,⟨⟨(R u108 Z600 108),Z3284,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1247,Z3863,Z1247,Z1247⟩,(R u108 Z1859 108),(R u113 Z2558 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2586 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z612 u80 80),Z3295,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u25 Z1257 25),Z3868,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1880⟩,⟨⟨Z172,(R u118 Z2785 118),Z172,Z172⟩,⟨Z762,Z3417,Z762,Z762⟩,Z1414,(R u40 Z2044 40)⟩,⟨⟨Z282,(R Z2997 u121 121),Z282,Z282⟩,⟨(R Z962 u17 17),Z3540,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1539,(R u108 Z2273 108)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z3184 u54 54),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3722,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1645,Z2388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z654,Z3311,Z654,Z654⟩,⟨(R u89 Z1316 89),Z3884,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u40 Z1926 40)⟩,⟨⟨Z188,Z2806,Z188,Z188⟩,⟨Z782,Z3446,Z782,Z782⟩,Z1440,(R u105 Z2102 105)⟩,⟨⟨Z303,Z3032,Z303,Z303⟩,⟨Z999,Z3577,Z999,Z999⟩,Z1559,(R u105 Z2314 105)⟩,⟨⟨Z496,Z3222,Z496,Z496⟩,⟨Z1166,Z3767,Z1166,Z1166⟩,(R Z1735 u33 33),Z2412⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2699 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z693,Z3332,Z693,Z693⟩,⟨(R u25 Z1354 25),Z3914,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u40 Z1986 40)⟩,⟨⟨(R u65 Z225 65),Z2830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z799,Z3470,Z799,Z799⟩,(R u89 Z1479 89),(R u105 Z2153 105)⟩,⟨⟨Z328,(R Z3078 u44 44),Z328,Z328⟩,⟨(R Z1039 u116 116),Z3633,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1585,Z2343⟩,⟨⟨Z530,Z3247,Z530,Z530⟩,⟨Z1193,Z3821,Z1193,Z1193⟩,Z1783,Z2435⟩⟩,⟨⟨⟨Z148,(R u118 Z2768 118),Z148,Z148⟩,⟨Z727,Z3366,Z727,Z727⟩,Z1394,(R Z2027 u104 104)⟩,⟨⟨Z259,Z2946,Z259,Z259⟩,⟨Z922,Z3512,Z922,Z922⟩,Z1512,(R u108 Z2256 108)⟩,⟨⟨Z347,(R Z3131 u57 57),Z347,Z347⟩,⟨Z1070,Z3689,Z1070,Z1070⟩,Z1604,Z2368⟩,⟨⟨Z573,Z3273,Z573,Z573⟩,⟨Z1236,Z3852,Z1236,Z1236⟩,(R Z1815 u97 97),Z2522⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2600,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z622,Z3299,Z622,Z622⟩,⟨(R u89 Z1273 89),Z3872,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1896 u33 33)⟩,⟨⟨Z176,Z2790,Z176,Z176⟩,⟨Z767,Z3424,Z767,Z767⟩,Z1428,(R u40 Z2048 40)⟩,⟨⟨Z286,Z3006,Z286,Z286⟩,⟨Z971,Z3555,Z971,Z971⟩,Z1543,(R u41 Z2282 41)⟩,⟨⟨Z470,Z3194,Z470,Z470⟩,⟨(R u118 Z1131 118),Z3746,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1654,Z2392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z666 u73 73),Z3318,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1320 89),Z3896,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R Z1949 u54 54)⟩,⟨⟨Z192,Z2815,Z192,Z192⟩,⟨Z786,Z3452,Z786,Z786⟩,Z1446,(R u41 Z2123 41)⟩,⟨⟨Z307,Z3044,Z307,Z307⟩,⟨(R Z1010 u24 24),Z3591,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1563,(R u105 Z2321 105)⟩,⟨⟨Z503,Z3227,Z503,Z503⟩,⟨(R Z1170 u24 24),Z3774,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1750,Z2416⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z702,Z3339,Z702,Z702⟩,Z1366,Z2015⟩,⟨⟨(R u65 Z232 65),Z2835,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z896,Z3493,Z896,Z896⟩,(R u89 Z1486 89),(R u41 Z2183 41)⟩,⟨⟨Z332,(R u108 Z3097 108),Z332,Z332⟩,⟨Z1044,Z3644,Z1044,Z1044⟩,Z1589,Z2347⟩,⟨⟨Z543,Z3261,Z543,Z543⟩,⟨Z1197,Z3826,Z1197,Z1197⟩,(R Z1788 u33 33),Z2464⟩⟩,⟨⟨⟨Z152,(R u118 Z2772 118),Z152,Z152⟩,⟨Z737,Z3378,Z737,Z737⟩,Z1402,(R u40 Z2032 40)⟩,⟨⟨Z264,Z2960,Z264,Z264⟩,⟨(R Z931 u81 81),Z3522,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1516,(R u108 Z2260 108)⟩,⟨⟨Z352,Z3141,Z352,Z352⟩,⟨(R Z1091 u81 81),Z3694,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1628 u24 24),Z2372⟩,⟨⟨(R Z588 u44 44),Z3277,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1240,Z3856,Z1240,Z1240⟩,Z1828,(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2615 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z639 u9 9),Z3303,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1289 25),Z3876,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1901⟩,⟨⟨Z180,Z2794,Z180,Z180⟩,⟨(R Z773 u80 80),Z3433,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1432,(R u40 Z2054 40)⟩,⟨⟨Z291,Z3016,Z291,Z291⟩,⟨(R Z985 u81 81),Z3561,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1550,(R u41 Z2294 41)⟩,⟨⟨Z474,Z3200,Z474,Z474⟩,⟨(R u118 Z1141 118),Z3758,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z1658 u80 80),Z2399⟩⟩,⟨⟨⟨Z87,Z2645,Z87,Z87⟩,⟨Z676,Z3322,Z676,Z676⟩,⟨(R u89 Z1324 89),Z3902,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1959⟩,⟨⟨(R u1 Z199 1),Z2819,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z790,Z3458,Z790,Z790⟩,(R u25 Z1459 25),(R u41 Z2127 41)⟩,⟨⟨Z314,Z3054,Z314,Z314⟩,⟨(R Z1015 u24 24),Z3614,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1570,Z2332⟩,⟨⟨Z512,Z3231,Z512,Z512⟩,⟨Z1182,Z3783,Z1182,Z1182⟩,Z1755,Z2423⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2719 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z717,Z3345,Z717,Z717⟩,(R u89 Z1371 89),Z2019⟩,⟨⟨Z244,Z2840,Z244,Z244⟩,⟨Z901,Z3500,Z901,Z901⟩,Z1500,(R u108 (R u105 Z2198 105) 108)⟩,⟨⟨Z336,Z3108,Z336,Z336⟩,⟨Z1051,Z3654,Z1051,Z1051⟩,Z1596,Z2357⟩,⟨⟨Z556,Z3265,Z556,Z556⟩,⟨Z1228,Z3830,Z1228,Z1228⟩,Z1797,(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z156,(R u118 Z2776 118),Z156,Z156⟩,⟨Z741,Z3393,Z741,Z741⟩,Z1406,(R u40 Z2036 40)⟩,⟨⟨Z268,Z2964,Z268,Z268⟩,⟨Z941,Z3528,Z941,Z941⟩,Z1520,(R u108 Z2264 108)⟩,⟨⟨(R u40 Z366 40),Z3158,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1101,Z3703,Z1101,Z1101⟩,(R Z1632 u24 24),Z2376⟩,⟨⟨Z594,Z3281,Z594,Z594⟩,⟨Z1244,Z3860,Z1244,Z1244⟩,(R u108 Z1846 108),(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z646,Z3307,Z646,Z646⟩,⟨(R u25 Z1297 25),Z3880,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1913⟩,⟨⟨Z184,Z2802,Z184,Z184⟩,⟨Z778,Z3439,Z778,Z778⟩,Z1436,(R u41 Z2086 41)⟩,⟨⟨Z297,(R Z3023 u57 57),Z297,Z297⟩,⟨Z992,Z3570,Z992,Z992⟩,Z1555,(R u105 Z2307 105)⟩,⟨⟨(R Z480 u9 9),Z3207,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1161,Z3762,Z1161,Z1161⟩,Z1726,Z2403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z680,Z3326,Z680,Z680⟩,⟨(R u25 Z1343 25),Z3908,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u118 Z1970 118)⟩,⟨⟨(R u1 Z211 1),Z2823,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z794,Z3464,Z794,Z794⟩,(R u25 Z1466 25),(R u108 (R u105 Z2146 105) 108)⟩,⟨⟨Z319,Z3074,Z319,Z319⟩,⟨Z1029,Z3618,Z1029,Z1029⟩,Z1581,Z2339⟩,⟨⟨Z520,Z3235,Z520,Z520⟩,⟨Z1188,Z3801,Z1188,Z1188⟩,(R Z1763 u97 97),Z2427⟩⟩,⟨⟨⟨Z139,(R u113 Z2726 113),Z139,Z139⟩,⟨(R Z721 u80 80),Z3355,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u89 Z1381 89),Z2023⟩,⟨⟨Z255,(R u118 Z2870 118),Z255,Z255⟩,⟨(R Z907 u17 17),Z3506,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1508,(R u105 Z2211 105)⟩,⟨⟨Z343,Z3115,Z343,Z343⟩,⟨Z1058,Z3668,Z1058,Z1058⟩,Z1600,Z2364⟩,⟨⟨(R Z564 u73 73),Z3269,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1232,Z3845,Z1232,Z1232⟩,Z1808,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z160,(R u118 Z2780 118),Z160,Z160⟩,⟨Z747,Z3399,Z747,Z747⟩,Z1410,(R u40 Z2040 40)⟩,⟨⟨Z275,(R Z2971 u57 57),Z275,Z275⟩,⟨Z953,Z3534,Z953,Z953⟩,Z1534,(R u108 Z2268 108)⟩,⟨⟨Z385,(R Z3179 u54 54),Z385,Z385⟩,⟨(R (R Z1117 u24 24) u54 54),Z3713,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1637,Z2384⟩,⟨⟨(R u108 Z601 108),Z3291,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1248,Z3864,Z1248,Z1248⟩,(R (R Z1867 u104 104) u116 116),Z2575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700251 ok700251)

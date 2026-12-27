import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15369543845) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 12483739828) (lf 1409068) (lf 12483739828) (lf 12483739828)) (lf 12249124496039062568972)) (node (node (lf 40133852274697) (lf 1957999) (lf 40133852274697) (lf 40133852274697)) (node (lf 120956816408724) (lf 3260709) (lf 120956816408724) (lf 120956816408724)) (lf 864792845495894168) (lf 132506252353681)) (node (node (lf 42334217805837) (lf 8523800679) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692598437) (lf 3211591) (lf 125905692598437) (lf 125905692598437)) (lf 106115691307167) (lf 48933972287513)) (node (node (lf 7600842271574514024582) (lf 69827243729007) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7315234829) (lf 3457383) (lf 7315234829) (lf 7315234829)) (lf 12027736546106405347334) (lf 53332690001951))) (node (node (node (lf 4630683653) (lf 1108016365720617126) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462613) (lf 3424519) (lf 101715094462613) (lf 101715094462613)) (lf 16443154581) (lf 43435743043599)) (node (node (lf 92919001391241) (lf 69826438094895) (lf 92919001391241) (lf 92919001391241)) (node (lf 86441664369572614550765582) (lf 3522863) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845856939) (lf 7852499029)) (node (node (lf 95118293049477) (lf 7852597305) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192706764806) (lf 3440973) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356260921) (lf 6241869899)) (node (node (lf 15944596496389) (lf 141304358756543) (lf 15944596496389) (lf 15944596496389)) (node (lf 34637770711055) (lf 3457393) (lf 34637770711055) (lf 34637770711055)) (lf 57729259986953) (lf 140202833862815))) (node (node (node (lf 4764803079) (lf 7315742795) (lf 4764803079) (lf 4764803079)) (node (lf 32437673615371) (lf 3277077) (lf 32437673615371) (lf 32437673615371)) (lf 16577405111) (lf 131405532717255)) (node (node (lf 5033287691) (lf 140203773452495) (lf 5033287691) (lf 5033287691)) (node (lf 8191210140077751713934) (lf 3359031) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570810925) (lf 1761367)) (node (node (lf 43431850270727) (lf 13946297033705294348346) (lf 43431850270727) (lf 43431850270727)) (node (lf 7046766601) (lf 3391829) (lf 7046766601) (lf 7046766601)) (lf 55530505183301) (lf 68725718605853)) (node (node (lf 117108525703317) (lf 70927023743073) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959233624260750) (lf 3408249) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 972888033719779464) (lf 123710025212113))) (node (node (node (lf 13356032135) (lf 62129722712109) (lf 13356032135) (lf 13356032135)) (node (lf 51131384569883) (lf 3277083) (lf 51131384569883) (lf 51131384569883)) (lf 3825639449) (lf 114912858316945)) (node (node (lf 1155085) (lf 17181843664) (lf 1155085) (lf 1155085)) (node (lf 53330676293661) (lf 3211583) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 16577716439)) (node (node (lf 113809185431691) (lf 68727329366109) (lf 113809185431691) (lf 113809185431691)) (node (lf 10994736881380184383498) (lf 3408225) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 125907571875973) (lf 139103322218653)) (node (node (lf 47830836371463) (lf 141304358904001) (lf 47830836371463) (lf 47830836371463)) (node (lf 7583670289) (lf 3441021) (lf 7583670289) (lf 7583670289)) (lf 113813212455051) (lf 876647)))) (node (node (node (node (lf 1106053) (lf 7986815079) (lf 1106053) (lf 1106053)) (node (lf 31337759301641) (lf 3318163) (lf 31337759301641) (lf 31337759301641)) (node (lf 7852204085) (lf 1671244) (lf 7852204085) (lf 7852204085)) (lf 121509793849541)) (node (node (lf 84122371432583) (lf 69826572574823) (lf 84122371432583) (lf 84122371432583)) (node (lf 17044242358287) (lf 3211559) (lf 17044242358287) (lf 17044242358287)) (lf 4094124075) (lf 8855446076609906933904)) (node (node (lf 86321394720907) (lf 7986798647) (lf 86321394720907) (lf 86321394720907)) (node (lf 125906229502117) (lf 3342663) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 6510288921)) (node (node (lf 1140957193) (lf 69827243532351) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 3391851) (lf 95119232770189) (lf 95119232770189)) (lf 127007486189767) (lf 69825364451407))) (node (node (node (lf 11074084997) (lf 7584161893) (lf 11074084997) (lf 11074084997)) (node (lf 828746454143238280) (lf 3178765) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655847) (lf 61029271330887)) (node (node (lf 6198790635083801870468) (lf 140203907735787) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 122606218076311) (lf 3260721) (lf 122606218076311) (lf 122606218076311)) (lf 35738222026781) (lf 102762974726248130400518164)) (node (node (lf 6346382602072256233604) (lf 13872528069060857757752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005338443943) (lf 3359055) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228129) (lf 8255168603)) (node (node (lf 46730922074117) (lf 9445881521099733975230) (lf 46730922074117) (lf 46730922074117)) (node (lf 96218744414351) (lf 3178869) (lf 96218744414351) (lf 96218744414351)) (lf 12101532535098123534404) (lf 140202699514015))) (node (node (node (lf 4764917767) (lf 8255266891) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426366930954) (lf 3211543) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12282290327) (lf 131405532717199)) (node (node (lf 80396297311661228071944203) (lf 9372026984762366017742) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53328528793629) (lf 3522871) (lf 53328528793629) (lf 53328528793629)) (lf 95509714830349899919687724) (lf 5973401623)) (node (node (lf 25840603750411) (lf 139105067163835) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716168335497) (lf 3359063) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715013) (lf 68725987057741)) (node (node (lf 117108525670533) (lf 8658067521) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583686701) (lf 3506553) (lf 7583686701) (lf 7583686701)) (lf 50033081294923) (lf 141302345490641))) (node (node (node (lf 22541129293831) (lf 68727060930661) (lf 22541129293831) (lf 22541129293831)) (node (lf 85835946946058649289785356) (lf 3391773) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3825541145) (lf 132506252353743)) (node (node (lf 24740957888523) (lf 8389566517) (lf 24740957888523) (lf 24740957888523)) (node (lf 53330676293649) (lf 3408193) (lf 53330676293649) (lf 53330676293649)) (lf 34638307647519) (lf 9076798002144061472918)) (node (node (lf 96217938927759) (lf 114852675792889672658419804) (lf 96217938927759) (lf 96217938927759)) (node (lf 129204361732267) (lf 3514795) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878649892996) (lf 139103053652125)) (node (node (lf 10256777044238889312262) (lf 141304224555201) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7583834129) (lf 3359103) (lf 7583834129) (lf 7583834129)) (lf 128656686538890) (lf 1925351)))) (node (node (node (node (lf 1089541) (lf 7449927719) (lf 1089541) (lf 1089541)) (node (lf 48932092846089) (lf 3424517) (lf 48932092846089) (lf 48932092846089)) (node (lf 3557072917) (lf 2064508) (lf 3557072917) (lf 3557072917)) (lf 990906280989769924)) (node (node (lf 110511187370119) (lf 69826572574767) (lf 110511187370119) (lf 110511187370119)) (node (lf 52231030431771) (lf 3522857) (lf 52231030431771) (lf 52231030431771)) (lf 8254906427) (lf 745559)) (node (node (lf 112710479093899) (lf 140204310323383) (lf 112710479093899) (lf 112710479093899)) (node (lf 1368103) (lf 3457353) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 119311441666201)) (node (node (lf 114908697059465) (lf 69826438225983) (lf 114908697059465) (lf 114908697059465)) (node (lf 11611226252) (lf 3260781) (lf 11611226252) (lf 11611226252)) (lf 1035945575865450695) (lf 52232641437727))) (node (node (node (lf 13221601413) (lf 7584161865) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850667656) (lf 3375377) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228309015) (lf 12322920488879339946054)) (node (node (lf 7379454317793767399558) (lf 132507192058063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 122606218043535) (lf 3195187) (lf 122606218043535) (lf 122606218043535)) (lf 68723570860061) (lf 14564368533)) (node (node (lf 7527046286980775231620) (lf 13872528067960540692536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617059360903) (lf 3490127) (lf 100617059360903) (lf 100617059360903)) (lf 141300197744825) (lf 8255135771)) (node (node (lf 46732801187861) (lf 2105473) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403384971407) (lf 3342709) (lf 131403384971407) (lf 131403384971407)) (lf 12101532535098123517960) (lf 1144036915261587614))) (node (node (node (lf 10134560903) (lf 16040943819) (lf 10134560903) (lf 10134560903)) (node (lf 102815008776331) (lf 3326231) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558569) (lf 8191291231262545068174)) (node (node (lf 13624254603) (lf 7584211049) (lf 13624254603) (lf 13624254603)) (node (lf 35736342749201) (lf 3391803) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244527) (lf 5839052823)) (node (node (lf 43432789794823) (lf 139654822969530) (lf 43432789794823) (lf 43432789794823)) (node (lf 828755251310133384) (lf 3539287) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042021381) (lf 51132995575837)) (node (node (lf 1237015) (lf 8657969249) (lf 1237015) (lf 1237015)) (node (lf 4362461201) (lf 3219847) (lf 4362461201) (lf 4362461201)) (lf 50032947060747) (lf 9445746397716005191888))) (node (node (node (lf 40134925950983) (lf 68727060930605) (lf 40134925950983) (lf 40134925950983)) (node (lf 85837127663780156267462668) (lf 3522845) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 101717107875993) (lf 132505178579145)) (node (node (lf 24740152582149) (lf 13724936101521842143284) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528357404677) (lf 3522881) (lf 55528357404677) (lf 55528357404677)) (lf 96114251527134608856891438) (lf 53332287348761)) (node (node (lf 113810124955787) (lf 114852675792886373586534460) (lf 113810124955787) (lf 113810124955787)) (node (lf 129205167055019) (lf 3228003) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 1135030266232406172)) (node (node (lf 118208171548823) (lf 1157564759124213952) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124835160998084624) (lf 3473791) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 42336231399437) (lf 7852597349)))) (node (node (node (node (lf 4630585349) (lf 16577847527) (lf 4630585349) (lf 4630585349)) (node (lf 84628054252196339615170568) (lf 3514795) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416622741) (lf 990904631520952460)) (node (node (lf 110510650499205) (lf 61030076637231) (lf 110510650499205) (lf 110510650499205)) (node (lf 86440483642843358226989070) (lf 3326251) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819325099) (lf 1744981)) (node (node (lf 112709673787525) (lf 7986913337) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540137479) (lf 3293515) (lf 56628540137479) (lf 56628540137479)) (lf 9371810785588751483038) (lf 123709622395033)) (node (node (lf 114358941237388) (lf 115457138711704186097745982) (lf 114358941237388) (lf 114358941237388)) (node (lf 7449468967) (lf 3309935) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 140202833862871))) (node (node (node (lf 7231862348606289805445) (lf 108807456308923179341512744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32437673631771) (lf 3490065) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407757334) (lf 12322920488879339913230)) (node (node (lf 1812045835) (lf 132507191861423) (lf 1812045835) (lf 1812045835)) (node (lf 999886538786652302) (lf 3326259) (lf 999886538786652302) (lf 999886538786652302)) (lf 35738221912093) (lf 16443416773)) (node (node (lf 25839664226315) (lf 69827377979451) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981531652230) (lf 3227987) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140750441922744) (lf 68725987057755)) (node (node (lf 10182981059645284720644) (lf 70927023841345) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1071961176664260774) (lf 3277175) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 119310502109321) (lf 106390194929471084095537184))) (node (node (node (lf 11208351879) (lf 15772246187) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3473689) (lf 1286173) (lf 1286173)) (lf 3825655833) (lf 8781650092016033906830)) (node (node (lf 11476885643) (lf 17181843694) (lf 11476885643) (lf 11476885643)) (node (lf 35736342732825) (lf 3244349) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 14564384967)) (node (node (lf 81605370723237347941498886) (lf 68727732084797) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32438613270539) (lf 3490139) (lf 32438613270539) (lf 32438613270539)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 30238247673863) (lf 141304359002353) (lf 30238247673863) (lf 30238247673863)) (node (lf 3020234769) (lf 3342715) (lf 3020234769) (lf 3020234769)) (lf 58829979607051) (lf 1153045214564909264))) (node (node (node (lf 22541666164741) (lf 59930162339885) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230797) (lf 3473695) (lf 121506572230797) (lf 121506572230797)) (lf 106115288604825) (lf 132505178579089)) (node (node (lf 42334217707533) (lf 138554908639412) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599102173188) (lf 3227973) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 140200686117051) (lf 53332287332425)) (node (node (lf 113811198697607) (lf 140754468946140) (lf 113811198697607) (lf 113811198697607)) (node (lf 1417261) (lf 3391845) (lf 1417261) (lf 1417261)) (lf 56629748359175) (lf 69825498701915)) (node (node (lf 963870386419859607) (lf 3187075) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 168229171806260) (lf 1245208) (lf 168229171806260) (lf 168229171806260)) (lf 51132458639373) (lf 6778560549))))) (node (node (node (node (node (lf 90117) (lf 134155788124324) (lf 90117) (lf 90117)) (node (lf 31337759301653) (lf 3260675) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 1425454) (lf 1482805) (lf 1482805)) (lf 12249124504285601153036)) (node (node (lf 40134926016521) (lf 69826572574827) (lf 40134926016521) (lf 40134926016521)) (node (lf 120956816408716) (lf 3309861) (lf 120956816408716) (lf 120956816408716)) (lf 864792845361676440) (lf 8855446076609906966728)) (node (node (lf 80999653353768227677749252) (lf 8523800663) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517145063557) (lf 3227975) (lf 99517145063557) (lf 99517145063557)) (lf 140200686117039) (lf 5973385241)) (node (node (lf 1187857) (lf 69827243728991) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 3539303) (lf 33538124849165) (lf 33538124849165)) (lf 12027736550504451858438) (lf 69825498701903))) (node (node (node (lf 78582687194285503361908741) (lf 7584161895) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (lf 1098979476296204436) (lf 61029271330891)) (node (node (lf 110511187435657) (lf 110621361578709332567834670) (lf 110511187435657) (lf 110511187435657)) (node (lf 86441664369572064459407374) (lf 3178801) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16845856923) (lf 7852433477)) (node (node (lf 112710479093893) (lf 7852466233) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912193109417990) (lf 3457357) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 4362592317) (lf 8255152219)) (node (node (lf 29139004497941) (lf 140204578824383) (lf 29139004497941) (lf 29139004497941)) (node (lf 61026049777679) (lf 3482023) (lf 61026049777679) (lf 61026049777679)) (lf 48933166948361) (lf 140202699579599))) (node (node (node (lf 1543626759) (lf 7315742763) (lf 1543626759) (lf 1543626759)) (node (lf 50029859659787) (lf 3293461) (lf 50029859659787) (lf 50029859659787)) (lf 12819292327) (lf 113813078204559)) (node (node (lf 2885902347) (lf 140203773452463) (lf 2885902347) (lf 2885902347)) (node (lf 18144022470681) (lf 3408183) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810909) (lf 6376071255)) (node (node (lf 25840603766799) (lf 13946306040904549089338) (lf 25840603766799) (lf 25840603766799)) (node (lf 89464347826474012186542088) (lf 3424597) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 42336097181701) (lf 53332555767885)) (node (node (lf 99516071190661) (lf 70927023611969) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154485289) (lf 3424633) (lf 3154485289) (lf 3154485289)) (lf 972891882211819656) (lf 141302345490653))) (node (node (node (lf 7305658333200028598407) (lf 68726792478797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33537050976269) (lf 3293467) (lf 33537050976269) (lf 33537050976269)) (lf 35737953443865) (lf 123709085573321)) (node (node (lf 15944059559947) (lf 2007157) (lf 15944059559947) (lf 15944059559947)) (node (lf 35736342700049) (lf 3277119) (lf 35736342700049) (lf 35736342700049)) (lf 34638576082975) (lf 14967038103)) (node (node (lf 87420906365063) (lf 68727329366077) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736881380318601226) (lf 3440993) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 141304358772929) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362412049) (lf 3473789) (lf 4362412049) (lf 4362412049)) (lf 128656686547147) (lf 194620672491620)))) (node (node (node (node (lf 1138821) (lf 7047274567) (lf 1138821) (lf 1138821)) (node (lf 48929945346057) (lf 3326211) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074917) (lf 1687630) (lf 4094074917) (lf 4094074917)) (lf 112713566560397)) (node (node (lf 92918464454791) (lf 62129856897103) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870935) (lf 3260711) (lf 34636696870935) (lf 34636696870935)) (lf 4094124059) (lf 8855446076609772716176)) (node (node (lf 95117487743115) (lf 7986667575) (lf 95117487743115) (lf 95117487743115)) (node (lf 125905692565637) (lf 3375433) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866527) (lf 5973286937)) (node (node (lf 10035172900632860393480) (lf 69826975227999) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 95119165653132) (lf 3457387) (lf 95119165653132) (lf 95119165653132)) (lf 113812943986823) (lf 52232909873183))) (node (node (node (lf 13221568645) (lf 7047258185) (lf 13221568645) (lf 13221568645)) (node (lf 972861642219094152) (lf 3244301) (lf 972861642219094152) (lf 972861642219094152)) (lf 3825655831) (lf 52232104501263)) (node (node (lf 7379382255801213173892) (lf 132507192090831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105014032031887) (lf 3309873) (lf 105014032031887) (lf 105014032031887)) (lf 68723839311931) (lf 14832836821)) (node (node (lf 7526974222789667537028) (lf 13872528069060857626680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100616656707719) (lf 3408207) (lf 100616656707719) (lf 100616656707719)) (lf 4362575929) (lf 6376087579)) (node (node (lf 46732801155093) (lf 9445881521099197104318) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971431) (lf 3195253) (lf 131403384971431) (lf 131403384971431)) (lf 12101460469257547055112) (lf 1144037465621446862))) (node (node (node (lf 4765048839) (lf 7181262891) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426501148682) (lf 3227927) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16577388695) (lf 131406606491847)) (node (node (lf 9597722763) (lf 9372022478413690945710) (lf 9597722763) (lf 9597722763)) (node (lf 18144022437905) (lf 3211577) (lf 18144022437905) (lf 18144022437905)) (lf 95509714830349899919622172) (lf 7986733143)) (node (node (lf 43432789794827) (lf 140204578791611) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716168319113) (lf 3408215) (lf 101716168319113) (lf 101716168319113)) (lf 55531042086981) (lf 53332555702301)) (node (node (lf 117110136348821) (lf 70926889525345) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362461225) (lf 3539321) (lf 4362461225) (lf 4362461225)) (lf 58829174317131) (lf 141302345474265))) (node (node (node (lf 40133315338247) (lf 62129722662989) (lf 40133315338247) (lf 40133315338247)) (node (lf 85837127537679366701088780) (lf 3440925) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 94298575369917379513745432) (lf 123709085573265)) (node (node (lf 42333143932939) (lf 7852564565) (lf 42333143932939) (lf 42333143932939)) (node (lf 1351717) (lf 3440961) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 1777753)) (node (node (lf 113810124972175) (lf 114852675792889672658419772) (lf 113810124972175) (lf 113810124972175)) (node (lf 102815948431499) (lf 3539297) (lf 102815948431499) (lf 102815948431499)) (lf 1026937276696404100) (lf 1135030266232471756)) (node (node (lf 10256777044239291965446) (lf 141303419248833) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11215908652483279650832) (lf 3383707) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 1679437) (lf 15705358564)))) (node (node (node (node (lf 872488965) (lf 7986798663) (lf 872488965) (lf 872488965)) (node (lf 84626873552489231146975240) (lf 3449251) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7852171285) (lf 2080894) (lf 7852171285) (lf 7852171285)) (lf 8117504253868195217548)) (node (node (lf 110512261111943) (lf 62129856700463) (lf 110512261111943) (lf 110512261111943)) (node (lf 34636696838159) (lf 3244331) (lf 34636696838159) (lf 34636696838159)) (lf 3959775259) (lf 185823505596500)) (node (node (lf 112711552835723) (lf 139654554370230) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239724216359) (lf 3539273) (lf 30239724216359) (lf 30239724216359)) (lf 140200551768223) (lf 123709622493385)) (node (node (lf 114908697043081) (lf 115457138711704186634747998) (lf 114908697043081) (lf 114908697043081)) (node (lf 11611177100) (lf 3211631) (lf 11611177100) (lf 11611177100)) (lf 963883583378350214) (lf 69825364418591))) (node (node (node (lf 11074183301) (lf 7584161833) (lf 11074183301) (lf 11074183301)) (node (lf 972878684850651272) (lf 3408145) (lf 972878684850651272) (lf 972878684850651272)) (lf 7986470967) (lf 12322848423038629232654)) (node (node (lf 7379454317793767399556) (lf 132507192058031) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 122608365592727) (lf 3227955) (lf 122608365592727) (lf 122608365592727)) (lf 35738221977645) (lf 14832804037)) (node (node (lf 7527046286980976582788) (lf 2056315) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005875364007) (lf 3539279) (lf 127005875364007) (lf 127005875364007)) (lf 12953567416) (lf 104576584825608357357895706)) (node (node (lf 10182836931263069331460) (lf 8658083965) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 131404458746023) (lf 3162487) (lf 131404458746023) (lf 131404458746023)) (lf 119310502125765) (lf 1843297))) (node (node (node (lf 11208302727) (lf 16040943787) (lf 11208302727) (lf 11208302727)) (node (lf 86871888846986) (lf 3375385) (lf 86871888846986) (lf 86871888846986)) (lf 4362543159) (lf 8781587041621250719886)) (node (node (lf 10403045515) (lf 7584194665) (lf 10403045515) (lf 10403045515)) (node (lf 53328528793617) (lf 3506491) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244511) (lf 7986667543)) (node (node (lf 43433863536647) (lf 2072701) (lf 43433863536647) (lf 43433863536647)) (node (lf 101166412513416) (lf 3359067) (lf 101166412513416) (lf 101166412513416)) (lf 11953940565910847266820) (lf 68725718556701)) (node (node (lf 17044108140551) (lf 8657969217) (lf 17044108140551) (lf 17044108140551)) (node (lf 7583834159) (lf 3244411) (lf 7583834159) (lf 7583834159)) (lf 58829040082955) (lf 1013431976714764496))) (node (node (node (lf 13745036271621) (lf 62129722466349) (lf 13745036271621) (lf 13745036271621)) (node (lf 85837127663781805736230924) (lf 3359007) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703145) (lf 114912724066449)) (node (node (lf 42332338626565) (lf 139104664461525) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773132750418941878276) (lf 3547567) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 96114251522628260181950494) (lf 5973401673)) (node (node (lf 113811198697611) (lf 141304224719069) (lf 113811198697611) (lf 113811198697611)) (node (lf 129204361715851) (lf 3260771) (lf 129204361715851) (lf 129204361715851)) (lf 56630151028807) (lf 1135028616360984732)) (node (node (lf 118209782161559) (lf 1157564758318907584) (lf 118209782161559) (lf 118209782161559)) (node (lf 450613) (lf 3506559) (lf 450613) (lf 450613)) (lf 51132458688525) (lf 7047258181)))) (node (node (node (node (lf 1409392645) (lf 16040911047) (lf 1409392645) (lf 1409392645)) (node (lf 84628054252200188107210760) (lf 3522821) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 990906280989720716)) (node (node (lf 92919001325701) (lf 69826438291535) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664234464075638292494) (lf 3391789) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12819325083) (lf 5973385285)) (node (node (lf 95118293082253) (lf 7986815033) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012546469894) (lf 3342667) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9371810785588483047582) (lf 1008925627905638600)) (node (node (lf 114358941237384) (lf 115457138711701987074490430) (lf 114358941237384) (lf 114358941237384)) (node (lf 4228243471) (lf 3375473) (lf 4228243471) (lf 4228243471)) (lf 57729259987013) (lf 123710025162911))) (node (node (node (lf 1105927) (lf 1925227) (lf 1105927) (lf 1105927)) (node (lf 50029859676187) (lf 3522833) (lf 50029859676187) (lf 50029859676187)) (lf 12819308727) (lf 131405666967751)) (node (node (lf 2885787659) (lf 140203773485263) (lf 2885787659) (lf 2885787659)) (node (lf 999903581552459926) (lf 3391797) (lf 999903581552459926) (lf 999903581552459926)) (lf 68723839311917) (lf 14295802005)) (node (node (lf 43431850270731) (lf 68727731871803) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384489) (lf 3277139) (lf 1384489) (lf 1384489)) (lf 17181450424) (lf 53332555816989)) (node (node (lf 10182981059645553156100) (lf 8658083953) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1071952929991475342) (lf 3309943) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 972891882211819716) (lf 12987084341976450695200))) (node (node (node (lf 13355835527) (lf 1126030764498567338) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3490073) (lf 15944730714125) (lf 15944730714125)) (lf 4362543157) (lf 114912858317001)) (node (node (lf 13624369291) (lf 16175186128) (lf 13624369291) (lf 13624369291)) (node (lf 53328528777241) (lf 3277117) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 16577667287)) (node (node (lf 81605370723245044522893318) (lf 68727732019293) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10994520702001000833034) (lf 3539291) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 112713432342661) (lf 123709890928797)) (node (node (lf 47830433718279) (lf 141304359002337) (lf 47830433718279) (lf 47830433718279)) (node (lf 7583670313) (lf 3375485) (lf 7583670313) (lf 7583670313)) (lf 12175328519691929477130) (lf 1153045214430691536))) (node (node (node (lf 40133852209157) (lf 68726792233005) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572181645) (lf 3490079) (lf 121506572181645) (lf 121506572181645)) (lf 864792845495992488) (lf 132506252353737)) (node (node (lf 24740957888517) (lf 138554908508340) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348927599370608644) (lf 3260741) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 106115691372719) (lf 6510288981)) (node (node (lf 113811198828687) (lf 139105000128732) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124898317) (lf 3424613) (lf 33538124898317) (lf 33538124898317)) (lf 56630687948871) (lf 53332690034719)) (node (node (lf 963870386017198214) (lf 3195139) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499317) (lf 1277980) (lf 1499317) (lf 1499317)) (lf 59928551661581) (lf 107598678076773038304034852))))) (node (node (node (node (node (lf 90119) (lf 1892455) (lf 90119) (lf 90119)) (node (lf 48929945346069) (lf 3285391) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094107701) (lf 1572928) (lf 4094107701) (lf 4094107701)) (lf 100344827939107644646129676)) (node (node (lf 40134926082057) (lf 62129856929871) (lf 40134926082057) (lf 40134926082057)) (node (lf 120956816359564) (lf 3326245) (lf 120956816359564) (lf 120956816359564)) (lf 1531963) (lf 8265082710607389065360)) (node (node (lf 81000834017446539126980612) (lf 8523800631) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229469349) (lf 3260743) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 6510288969)) (node (node (lf 1140973581) (lf 69827243728959) (lf 1140973581) (lf 1140973581)) (node (lf 59926403915789) (lf 3178857) (lf 59926403915789) (lf 59926403915789)) (lf 12027736550504854511622) (lf 53332689936415))) (node (node (node (lf 9463472261) (lf 7047274569) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007063) (lf 3457291) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 52232104534031)) (node (node (lf 110512261177481) (lf 110620845065368920025317422) (lf 110512261177481) (lf 110512261177481)) (node (lf 87421577519247) (lf 3211569) (lf 87421577519247) (lf 87421577519247)) (lf 1126004372998013082) (lf 5704818709)) (node (node (lf 112711552835717) (lf 7047159865) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617059377319) (lf 3490125) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260897) (lf 6241869851)) (node (node (lf 46731190542357) (lf 9445881521099734106334) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943849737030778894) (lf 3506545) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 57729259970569) (lf 122609976598687))) (node (node (node (lf 4764852231) (lf 8255299691) (lf 4764852231) (lf 4764852231)) (node (lf 50031738740763) (lf 3326229) (lf 50031738740763) (lf 50031738740763)) (lf 12819292311) (lf 131406606491851)) (node (node (lf 5033385995) (lf 131407143362735) (lf 5033385995) (lf 5033385995)) (node (lf 18144022470673) (lf 3424567) (lf 18144022470673) (lf 18144022470673)) (lf 68723570745373) (lf 5973401671)) (node (node (lf 43432789811215) (lf 140204713140459) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716168335525) (lf 3473749) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 117108257235077) (lf 8658067569) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362461229) (lf 3449251) (lf 4362461229) (lf 4362461229)) (lf 972891882211803272) (lf 123710025179345))) (node (node (node (lf 1122313) (lf 68726792478765) (lf 1122313) (lf 1122313)) (node (lf 51129237020685) (lf 3326235) (lf 51129237020685) (lf 51129237020685)) (lf 4362543145) (lf 132505178595529)) (node (node (lf 24740152582155) (lf 8389566565) (lf 24740152582155) (lf 24740152582155)) (node (lf 53328528744465) (lf 3350935) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705583) (lf 14430036119)) (node (node (lf 96216999387271) (lf 68727329235005) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816082665643) (lf 3473761) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311429) (lf 121510330736797)) (node (node (lf 47832446984199) (lf 141304224686305) (lf 47832446984199) (lf 47832446984199)) (node (lf 7583834153) (lf 3506557) (lf 7583834153) (lf 7583834153)) (lf 113263389532298) (lf 1892581)))) (node (node (node (node (lf 1138823) (lf 7986864231) (lf 1138823) (lf 1138823)) (node (lf 31337759285257) (lf 3350935) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074901) (lf 1835104) (lf 4094074901) (lf 4094074901)) (lf 121510062301325)) (node (node (lf 110510650499207) (lf 62129856897071) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696870927) (lf 3309863) (lf 34636696870927) (lf 34636696870927)) (lf 8254890043) (lf 712789)) (node (node (lf 112709673787531) (lf 69826975031351) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682362613892) (lf 3408201) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 105015642808479) (lf 123709622509769)) (node (node (lf 79724190736521) (lf 69826975227967) (lf 79724190736521) (lf 79724190736521)) (node (lf 11611226276) (lf 3506539) (lf 11611226276) (lf 11611226276)) (lf 118210990497927) (lf 69825364451359))) (node (node (node (lf 10000375941) (lf 7047258153) (lf 10000375941) (lf 10000375941)) (node (lf 972878684850667668) (lf 3244303) (lf 972878684850667668) (lf 972878684850667668)) (lf 7986421815) (lf 61028197523471)) (node (node (lf 7379454313395251101828) (lf 132507192090799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365592731) (lf 3326257) (lf 122608365592731) (lf 122608365592731)) (lf 33539064438813) (lf 14564368581)) (node (node (lf 7527046280383705464964) (lf 13872483031964266987576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875314855) (lf 3440975) (lf 127005875314855) (lf 127005875314855)) (lf 4362575905) (lf 8255135819)) (node (node (lf 29139004465157) (lf 9445881518900173848766) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015105904783) (lf 3277173) (lf 105015105904783) (lf 105015105904783)) (lf 12101532526851584983048) (lf 1008928926440472734))) (node (node (node (lf 79187223900077411688054791) (lf 109412288176133265261412394) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 87421711769739) (lf 3277079) (lf 87421711769739) (lf 87421711769739)) (lf 9076653869361651826838) (lf 131405532684431)) (node (node (lf 10403029131) (lf 1974385) (lf 10403029131) (lf 10403029131)) (node (lf 35736342749209) (lf 3326265) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 6376054807)) (node (node (lf 43433863536651) (lf 139654890217706) (lf 43433863536651) (lf 43433863536651)) (node (lf 101166412513444) (lf 3424599) (lf 101166412513444) (lf 101166412513444)) (lf 46734412128261) (lf 68725987057693)) (node (node (lf 954862087250813060) (lf 70926889525313) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3154452497) (lf 3187075) (lf 3154452497) (lf 3154452497)) (lf 43435877294091) (lf 141302345474257))) (node (node (node (lf 22541666164743) (lf 62129722662957) (lf 22541666164743) (lf 22541666164743)) (node (lf 85837127663781805736280084) (lf 3473693) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 132505178595473)) (node (node (lf 42334217674763) (lf 7852564533) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528894308389) (lf 3473729) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672799) (lf 53332287348809)) (node (node (lf 113811198713999) (lf 114852675792889672658288700) (lf 113811198713999) (lf 113811198713999)) (node (lf 129205167038635) (lf 3162467) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839556) (lf 1008927826794610844)) (node (node (lf 87421443301511) (lf 1157564759124345056) (lf 87421443301511) (lf 87421443301511)) (node (lf 11216124835161132335144) (lf 3408255) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 51132458688581) (lf 1876069)))) (node (node (node (node (lf 1409359877) (lf 6912794663) (lf 1409359877) (lf 1409359877)) (node (lf 84628054144109948558278664) (lf 3457285) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93091568025198314593222676) (lf 936861435992506508)) (node (node (lf 84122371432581) (lf 69826438324303) (lf 84122371432581) (lf 84122371432581)) (node (lf 52228882882575) (lf 3260715) (lf 52228882882575) (lf 52228882882575)) (lf 8254873627) (lf 1761493)) (node (node (lf 86321394720901) (lf 135805122822326) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628003282983) (lf 3244363) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 123709622493337)) (node (node (lf 79724123619464) (lf 115457138711704186634747966) (lf 79724123619464) (lf 79724123619464)) (node (lf 1433647) (lf 3244399) (lf 1433647) (lf 1433647)) (lf 1035945575462789254) (lf 69825364353055))) (node (node (node (lf 13221666949) (lf 62129453998121) (lf 13221666949) (lf 13221666949)) (node (lf 1269787) (lf 3440913) (lf 1269787) (lf 1269787)) (lf 7986405415) (lf 12322920480632667160590)) (node (node (lf 1138699) (lf 140203907735759) (lf 1138699) (lf 1138699)) (node (lf 122608365592719) (lf 3277107) (lf 122608365592719) (lf 122608365592719)) (lf 35738221977629) (lf 16443482325)) (node (node (lf 1171471) (lf 69827377979499) (lf 1171471) (lf 1171471)) (node (lf 127005338427527) (lf 3162451) (lf 127005338427527) (lf 127005338427527)) (lf 140750441922744) (lf 1810525)) (node (node (lf 10182981046451145187332) (lf 70927023841393) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 131403384938639) (lf 3211639) (lf 131403384938639) (lf 131403384938639)) (lf 119311039013061) (lf 12987084341976450695256))) (node (node (node (lf 13355786375) (lf 16846250187) (lf 13355786375) (lf 13355786375)) (node (lf 102265051635850) (lf 3408153) (lf 102265051635850) (lf 102265051635850)) (lf 31339772715033) (lf 8781650092566125297806)) (node (node (lf 11476787339) (lf 13577380161132323242088) (lf 11476787339) (lf 11476787339)) (node (lf 53330676293663) (lf 3522875) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 103367511432038939215052822)) (node (node (lf 43433863667727) (lf 68727732084845) (lf 43433863667727) (lf 43433863667727)) (node (lf 101166412497032) (lf 3391835) (lf 101166412497032) (lf 101166412497032)) (lf 11953940565911115702276) (lf 68725718491165)) (node (node (lf 30238650343447) (lf 8657838145) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583686673) (lf 3277179) (lf 7583686673) (lf 7583686673)) (lf 50033081278475) (lf 1153045214564942040))) (node (node (node (lf 22541129293829) (lf 68726792429645) (lf 22541129293829) (lf 22541129293829)) (node (lf 86322065875085) (lf 3408159) (lf 86322065875085) (lf 86322065875085)) (lf 106115288703129) (lf 132506252353741)) (node (node (lf 24740957921293) (lf 139104664461493) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927599370633253) (lf 3178821) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 106115691405487) (lf 48934106505241)) (node (node (lf 96217938911367) (lf 140754468946164) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944578930204810) (lf 3309923) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 43435608825863) (lf 1826911)) (node (node (lf 100615985488007) (lf 1157563658807279808) (lf 100615985488007) (lf 100615985488007)) (node (lf 483381) (lf 3539327) (lf 483381) (lf 483381)) (lf 59928551710733) (lf 7852630117)))) (node (node (node (node (lf 4630618117) (lf 16040911015) (lf 4630618117) (lf 4630618117)) (node (lf 84628054252200188107194376) (lf 3547567) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148056213) (lf 1695823)) (node (node (lf 110511187370117) (lf 69826438291503) (lf 110511187370117) (lf 110511187370117)) (node (lf 86441664369572614550798358) (lf 3359023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16845889723) (lf 5973385237)) (node (node (lf 112710479126669) (lf 7986683961) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109426215) (lf 3375437) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 9371806279240076607646) (lf 1008925627905638552)) (node (node (lf 114358941221000) (lf 115457101795695841518534718) (lf 114358941221000) (lf 114358941221000)) (node (lf 7449600047) (lf 3408241) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 140202833862863))) (node (node (node (lf 1543577607) (lf 7449976939) (lf 1543577607) (lf 1543577607)) (node (lf 50029725442059) (lf 3178773) (lf 50029725442059) (lf 50029725442059)) (lf 12416639143) (lf 114912858267791)) (node (node (lf 5033271307) (lf 140203773485231) (lf 5033271307) (lf 5033271307)) (node (lf 999903581552459918) (lf 3424565) (lf 999903581552459918) (lf 999903581552459918)) (lf 68723839311901) (lf 16443416725)) (node (node (lf 17043571204103) (lf 69827243630683) (lf 17043571204103) (lf 17043571204103)) (node (lf 57727112241161) (lf 3293523) (lf 57727112241161) (lf 57727112241161)) (lf 1613893) (lf 68725718605901)) (node (node (lf 86321931657349) (lf 8658083937) (lf 86321931657349) (lf 86321931657349)) (node (lf 1071961176664260750) (lf 3342711) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7969930299079227113608) (lf 12987084341976450662432))) (node (node (node (lf 11208417415) (lf 68727060930667) (lf 11208417415) (lf 11208417415)) (node (lf 33537051025429) (lf 3522841) (lf 33537051025429) (lf 33537051025429)) (lf 31339638497305) (lf 123709085573325)) (node (node (lf 13624500363) (lf 140753663541456) (lf 13624500363) (lf 13624500363)) (node (lf 35736342732817) (lf 3309885) (lf 35736342732817) (lf 35736342732817)) (lf 35738356146207) (lf 14564384919)) (node (node (lf 87420906365067) (lf 68727732019261) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380318609451) (lf 3318163) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 141304359002305) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362444817) (lf 3391869) (lf 4362444817) (lf 4362444817)) (lf 12175328519692063694858) (lf 843877))) (node (node (node (lf 40134925950981) (lf 110016824881924623630630956) (lf 40134925950981) (lf 40134925950981)) (node (lf 86321998758028) (lf 3522847) (lf 86321998758028) (lf 86321998758028)) (lf 864792845495992472) (lf 123709085524113)) (node (node (lf 42333143932933) (lf 134705476960436) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413531813) (lf 3293509) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 53332287332377)) (node (node (lf 7600770206283894702214) (lf 140754468896988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094009357) (lf 3359079) (lf 4094009357) (lf 4094009357)) (lf 47834057990151) (lf 53332690001999)) (node (node (lf 963870386419851398) (lf 3219847) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1532085) (lf 1294366) (lf 1532085) (lf 1532085)) (lf 12249124504285601153092) (lf 16443547845))))) (node (node (node (node (node (lf 141837671120900) (lf 7449944167) (lf 141837671120900) (lf 141837671120900)) (node (lf 31338296188951) (lf 3293443) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825639445) (lf 1638472) (lf 3825639445) (lf 3825639445)) (lf 12249124504285601103884)) (node (node (lf 79791760605869319544422404) (lf 62129856929839) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1302559) (lf 3162407) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 8855446076609906966672)) (node (node (lf 81000834017453136196747268) (lf 7986798679) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 99517413499013) (lf 3293511) (lf 99517413499013) (lf 99517413499013)) (lf 105015911243935) (lf 53332287234073)) (node (node (lf 1140973577) (lf 69827243663423) (lf 1140973577) (lf 1140973577)) (node (lf 90673421238057828838834188) (lf 3359083) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 118211393167559) (lf 69825498701855))) (node (node (node (lf 10000343173) (lf 7047274537) (lf 10000343173) (lf 10000343173)) (node (lf 101715094446217) (lf 3522827) (lf 101715094446217) (lf 101715094446217)) (lf 4228325431) (lf 61028197556239)) (node (node (lf 110512261243017) (lf 110621361574202983892762670) (lf 110512261243017) (lf 110512261243017)) (node (lf 105014032031895) (lf 3244337) (lf 105014032031895) (lf 105014032031895)) (lf 35738222026797) (lf 7852433429)) (node (node (lf 112711552966797) (lf 13872528069060857757784) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196615) (lf 3539277) (lf 96218610196615) (lf 96218610196615)) (lf 4362592313) (lf 6376087627)) (node (node (lf 29138736029701) (lf 9445881521099734106302) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015105904807) (lf 3539313) (lf 105015105904807) (lf 105015105904807)) (lf 57730333745161) (lf 140202699579551))) (node (node (node (lf 2617434119) (lf 7449960523) (lf 2617434119) (lf 2617434119)) (node (lf 50031738707979) (lf 3162391) (lf 50031738707979) (lf 50031738707979)) (lf 16577454263) (lf 122609439694991)) (node (node (lf 5033517067) (lf 140203773255855) (lf 5033517067) (lf 5033517067)) (node (lf 35736342749213) (lf 3506487) (lf 35736342749213) (lf 35736342749213)) (lf 95507501207548606221221916) (lf 7986683991)) (node (node (lf 43433863553039) (lf 140204713140411) (lf 43433863553039) (lf 43433863553039)) (node (lf 92919941079177) (lf 3490133) (lf 92919941079177) (lf 92919941079177)) (lf 46734143692805) (lf 53332555767837)) (node (node (lf 117110136316053) (lf 8658067553) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154485265) (lf 3473785) (lf 3154485265) (lf 3154485265)) (lf 1663051) (lf 141302345490649))) (node (node (node (lf 13745036271623) (lf 59930564993069) (lf 13745036271623) (lf 13745036271623)) (node (lf 51131384569877) (lf 3375389) (lf 51131384569877) (lf 51131384569877)) (lf 4362543129) (lf 114912858284177)) (node (node (lf 42332338626571) (lf 8389566549) (lf 42332338626571) (lf 42332338626571)) (node (lf 53330676293657) (lf 3375425) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 16577650839)) (node (node (lf 113809185431687) (lf 68726792364093) (lf 113809185431687) (lf 113809185431687)) (node (lf 96218878664843) (lf 3490145) (lf 96218878664843) (lf 96218878664843)) (lf 954875284611965060) (lf 139103053717661)) (node (node (lf 10256632915856673923078) (lf 141304224686273) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7583637521) (lf 3539325) (lf 7583637521) (lf 7583637521)) (lf 128656552321162) (lf 1925349)))) (node (node (node (node (lf 9262121092) (lf 7449927751) (lf 9262121092) (lf 9262121092)) (node (lf 48929945329673) (lf 3416479) (lf 48929945329673) (lf 48929945329673)) (node (lf 7852236853) (lf 1966192) (lf 7852236853) (lf 7852236853)) (lf 121509793800333)) (node (node (lf 92919001325703) (lf 69826572574799) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882915343) (lf 3326247) (lf 52228882915343) (lf 52228882915343)) (lf 4228341787) (lf 745557)) (node (node (lf 95118293049483) (lf 13798732086115580952630) (lf 95118293049483) (lf 95118293049483)) (node (lf 1026919682631049348) (lf 3424585) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833775) (lf 123709622509721)) (node (node (lf 114908697059469) (lf 69826975096895) (lf 114908697059469) (lf 114908697059469)) (node (lf 95119165653132) (lf 3244397) (lf 95119165653132) (lf 95119165653132)) (lf 127007083520135) (lf 69825364418639))) (node (node (node (lf 11074117765) (lf 57731139051561) (lf 11074117765) (lf 11074117765)) (node (lf 7969822186296669536392) (lf 3293455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228309031) (lf 61029271330831)) (node (node (lf 7379454317793297612932) (lf 140203907735783) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105014031999119) (lf 3162419) (lf 105014031999119) (lf 105014031999119)) (lf 68723570860077) (lf 16443449557)) (node (node (lf 7527046286980976582794) (lf 13872528069060052320312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127004935774343) (lf 3457359) (lf 127004935774343) (lf 127004935774343)) (lf 96718788228421268288241696) (lf 6107521051)) (node (node (lf 46731190509573) (lf 9408965512754617893054) (lf 46731190509573) (lf 46731190509573)) (node (lf 131404458746027) (lf 3309941) (lf 131404458746027) (lf 131404458746027)) (lf 12101532535098123534344) (lf 1144037465621446814))) (node (node (node (lf 9597689991) (lf 16846282987) (lf 9597689991) (lf 9597689991)) (node (lf 102815008792731) (lf 3293463) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 8781650092566125297862)) (node (node (lf 11476770955) (lf 7584211053) (lf 11476770955) (lf 11476770955)) (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 7986667591)) (node (node (lf 25840603750407) (lf 138555311341754) (lf 25840603750407) (lf 25840603750407)) (node (lf 92919873962120) (lf 3490135) (lf 92919873962120) (lf 92919873962120)) (lf 55530505150469) (lf 68725718556749)) (node (node (lf 954862087519248516) (lf 70926889394241) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7583686697) (lf 3195259) (lf 7583686697) (lf 7583686697)) (lf 58829979623499) (lf 141302345441489))) (node (node (node (lf 40133852209159) (lf 68727060930637) (lf 40133852209159) (lf 40133852209159)) (node (lf 85837127663781805736280076) (lf 3490077) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288719513) (lf 123709085556937)) (node (node (lf 15944059559941) (lf 7852433461) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140078338053) (lf 3506497) (lf 29140078338053) (lf 29140078338053)) (lf 69823216607263) (lf 6510288983)) (node (node (lf 96217938911371) (lf 114852675792889672121417788) (lf 96217938911371) (lf 96217938911371)) (node (lf 102816082649227) (lf 3195235) (lf 102816082649227) (lf 102816082649227)) (lf 1630279) (lf 1135030266232471708)) (node (node (lf 100615985504407) (lf 1157564759124345024) (lf 100615985504407) (lf 100615985504407)) (node (lf 11216124825265393434640) (lf 3441023) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 59928551710789) (lf 7315726437)))) (node (node (node (node (lf 2483101701) (lf 108203214782563847118569510) (lf 2483101701) (lf 2483101701)) (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622757) (lf 990906280989769868)) (node (node (lf 92918464454789) (lf 69826438324271) (lf 92918464454789) (lf 92918464454789)) (node (lf 52231030431767) (lf 3309867) (lf 52231030431767) (lf 52231030431767)) (lf 94905178124558541550600218) (lf 1753300)) (node (node (lf 95117487743109) (lf 7986913385) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628540153895) (lf 3260747) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 119311307448473)) (node (node (lf 936828446616682632) (lf 115457138711704186634616894) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7449468971) (lf 3285391) (lf 7449468971) (lf 7449468971)) (lf 1035945575865442438) (lf 123710025162959))) (node (node (node (lf 13221798021) (lf 7047028777) (lf 13221798021) (lf 13221798021)) (node (lf 17044376608779) (lf 3457297) (lf 17044376608779) (lf 17044376608779)) (lf 7986405399) (lf 12322920488879339945998)) (node (node (lf 1006739467) (lf 140203907735727) (lf 1006739467) (lf 1006739467)) (node (lf 855771350710796430) (lf 3309875) (lf 855771350710796430) (lf 855771350710796430)) (lf 68723839311925) (lf 14832803989)) (node (node (lf 17043571204107) (lf 69827377979483) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035927981128999046) (lf 3195219) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 17181450430) (lf 53332555817037)) (node (node (lf 10182981059645553180693) (lf 70927023841377) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 855780147877691534) (lf 3252619) (lf 855780147877691534) (lf 855780147877691534)) (lf 114912455598217) (lf 12986944728738600517664))) (node (node (node (lf 10134610055) (lf 16846250155) (lf 10134610055) (lf 10134610055)) (node (lf 102265185853578) (lf 3424537) (lf 102265185853578) (lf 102265185853578)) (lf 3825655849) (lf 8781650092566125265038)) (node (node (lf 13624270987) (lf 141303419363537) (lf 13624270987) (lf 13624270987)) (node (lf 18143888220177) (lf 3178813) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 14967054551)) (node (node (lf 81604190059559036492267526) (lf 68727732084829) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 3473755) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 70926084087873) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362444841) (lf 3309947) (lf 4362444841) (lf 4362444841)) (lf 58829174300683) (lf 1153045214564942032))) (node (node (node (lf 40133315338245) (lf 68726792429613) (lf 40133315338245) (lf 40133315338245)) (node (lf 121506572230805) (lf 3440927) (lf 121506572230805) (lf 121506572230805)) (lf 101716973658265) (lf 123709085556881)) (node (node (lf 42333143965709) (lf 139104664330421) (lf 42333143965709) (lf 42333143965709)) (node (lf 10773348923201055662084) (lf 3195205) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 106115691405471) (lf 5973401625)) (node (node (lf 113810124955783) (lf 1153060609606975708) (lf 113810124955783) (lf 113810124955783)) (node (lf 1053944579064422538) (lf 3342691) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 56630687899719) (lf 53332690034767)) (node (node (lf 118208171532423) (lf 3162371) (lf 118208171532423) (lf 118208171532423)) (node (lf 483383) (lf 1179664) (lf 483383) (lf 483383)) (lf 59929625468997) (lf 7852564549)))) (node (node (node (node (lf 2483200005) (lf 15503777959) (lf 2483200005) (lf 2483200005)) (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (lf 16443154597) (lf 61028197556295)) (node (node (lf 110512261111941) (lf 61029808201775) (lf 110512261111941) (lf 110512261111941)) (node (lf 86441664369572614550798350) (lf 3506479) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12550758555) (lf 6241820741)) (node (node (lf 112711552868493) (lf 7852597337) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794660253702) (lf 3391821) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1581121) (lf 977398781112287384)) (node (node (lf 1220629) (lf 141304358887647) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 3441009) (lf 7449468943) (lf 7449468943)) (lf 48933166964745) (lf 123710025097375))) (node (node (node (lf 2617319431) (lf 8255283307) (lf 2617319431) (lf 2617319431)) (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (lf 12416639127) (lf 131406606508239)) (node (node (lf 1812062219) (lf 131407411798191) (lf 1812062219) (lf 1812062219)) (node (lf 999903581552427150) (lf 3522869) (lf 999903581552427150) (lf 999903581552427150)) (lf 33538661785629) (lf 9003002018649834291348)) (node (node (lf 25839664226311) (lf 69827243499579) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825541129) (lf 3342675) (lf 3825541129) (lf 3825541129)) (lf 46734412161093) (lf 51133398229021)) (node (node (lf 99516339658901) (lf 8658083905) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 3375481) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 936859236700815496) (lf 12987084341976316444704))) (node (node (node (lf 13355901063) (lf 62129722712141) (lf 13355901063) (lf 13355901063)) (node (lf 33537051025421) (lf 3244315) (lf 33537051025421) (lf 33537051025421)) (lf 3825639465) (lf 132505178595533)) (node (node (lf 7453250302387237781643) (lf 140753663541456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 53328528777233) (lf 3326269) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956079) (lf 14967038151)) (node (node (lf 96216999387275) (lf 68727731888189) (lf 96216999387275) (lf 96216999387275)) (node (lf 10994736874783114616842) (lf 3375457) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 117111478853765) (lf 123709890863261)) (node (node (lf 30238650327047) (lf 141304358904033) (lf 30238650327047) (lf 30238650327047)) (node (lf 7583834157) (lf 3416479) (lf 7583834157) (lf 7583834157)) (lf 129206509478091) (lf 876645))) (node (node (node (lf 22541666230281) (lf 110016382146554406048989228) (lf 22541666230281) (lf 22541666230281)) (node (lf 990878240020267148) (lf 3178789) (lf 990878240020267148) (lf 990878240020267148)) (lf 833265998702641304) (lf 132505178546321)) (node (node (lf 42334217674757) (lf 2023543) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119098552453) (lf 3342661) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117047) (lf 5973385289)) (node (node (lf 7600842271574581174410) (lf 2089087) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7315365933) (lf 3424615) (lf 7315365933) (lf 7315365933)) (lf 56630151012359) (lf 69825498701911)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 1532087) (lf 1376296) (lf 1532087) (lf 1532087)) (lf 12249052438445024641036) (lf 16443547813))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302261acc351805291e32f8c0a8367006c0708bfb03661d9c3b48a3d181227e407c8aaf18020fe424288d907260e4417e830110a623f43f58975115e254205dcc0d0e6a304405d825901c61dc41f489cf05d2101c00d8c0f14030f440c485271a3a300c338865f180e302c38287bf16be2d8c50f8a1317d22c3c500891b11b2220445b8c13147f1e0c4cd4a018b6216bc352857519b506d645988ad0fd60c046a4834c81773034608873517f6291c3b2869707d217ac203801b036628fc5008a2b147a27e455789cf05d2113c12d8c0f08a60fe425581b516be287c1ee83d10a4e2b3c0838c030176236424b88b71272304a0dacbf9033e1efc0da86eb1a422ff2523ca47184f0fa46074a47880e006c0d98a3d13f227dc60480e7000e00ec6068b35155e291c5fd8c11139e2fe41748735089e096c0cf80e108a60fe46ab87bf16be2d8c50f8a1314e62c3c6ac8185031234746ad8bfd0532351c61380490f0a1a9460585ab0cca301a6adcd5b0d561daa6adc2330136003c126827c9ab3134426a8d0b9806342c6094d578dd61c1460380a70465355622481fc9aa730146a8c46517fd353e64a8ae699b7336c0dc4d4d880214341db4d4b87f2283455c4d4987560e3a6a3c29d053e010c00389f713f627e44fe8a3d149206e434681e89a8b0a7414c8785026a302c33081969a871a743768d4199aa06e269fc6371a7b2d7c69dcbeb165134e605b80431a6f041469ac007145234ce5e689f6984f134c6998c270d2534ce3c081e1053934a63c384e11a521eea692c15d1a4a0d52698c2ff06a934be64687be9a3f347c044819c9a4730142338d229a5b0da46014d2b8ca2302a694cc370539348e5fb8bf9033e30142278465190a2ffc05082330d561b7434b4c878112321a651cd231945349e0b1800e997b022c65e4d2585fe003a691c6ab0d2d34860f8822c9a3f06640ce815d190d30a66148c0a9a3b0fa468dc8e1181d34665e48a5b96d2296a68bc1d70a5e2b9c5758a1f142629cc52b82a10d86086a531cb5d14c5345633d8c069a272fac5394d11848a31b2672c24919ca1a4a687cbff064a300a686c7b716be2d8c50f8a1314e6295c67c48b5910222d431b8c0a93ff27fc0034d0b916e2362684c081180e279c470866518162364440863689ff13e427f84009a0f279c4704d0593ce1994681c8b911b934062d885ab1016161267fc83f1285338e003824919c627fa67ec9ff0076001a67dc8ab11621faa532ca0d14c933e60ea82a1084e086a56bcad7099933de5db8b3899eb076c10d4caf995e1efa679c8b718e20ee2678c48f049106d60da87810f7533be5948beb1615334e66981ba99db31c445b83be99d7021410d4ce9915e22a2673c8b711b9339659c8ce3976e297a64fcc9f0f7d19fe33f8c0699c32abc1fc4cdf88261a9c0dd8a3d13f22abc59a83f9048a1a4a66ec49512d9336e5208a7b9882001a50cca1914f5336610d828b0a5d335e26c81df054106d63df87bb0d3a1dec0da8cd58d2628f45e68b3499a70fe451e8bcd155d334645988ad0fd5333e0538bfe999b074410d4ccb92fe1eaa664cb6b198614ba663cb65198b2e8c51b4c9b993628da661ca1d15e133064fc8b350d25313e5b38c4f12dd22a645487ea997f287c5f48998953b2fac54e4cbd812e003a65dc24919730fe465bca5f196b2edc5594cb38d2a1daa658cba3174132be10d8cad99322d8a655c935114932a660588b5181d329e15d82bd02c607ea652c41312e1328e116823300a207f2650c52f0f72327e5778c9d96d22d9a64dcba315d932665e28a5684b7096c5fd8235033e038413e49a98f3226a44d6884f129d325e50e8a90992b2fac5f44c9392721cc41248a5f14022acc59c83f903561a4a648cbdf17b9323e04c8c06991b2e845d18b64991726a46094c898d561b5c34b4c87812a003a642c44f08ca08a4641c0a117fd32062ba863298ff133c2708bfd02d20afa63ec117023230044398c0898f71e74463816d0cd6195a63cc38b180131ae440888f18d60ef2102c201040a16c2638c50918e10f0660c85e901ba0f023acc7590d2d31de3ce88c7135531d60e8819f040231ce1148bf898e3143c2004c6f834206946214c6d8a8614fc621c00718861a4a635c16d181531a625a84a907f1319e0b2815f001d319609a816d053e1e5460548c3917a230c3f54c6391ca24c22c7c5c50b8615642ad87eb0b1e003a630c66f186217142e187d10aae1b7c34b4c5b92e224c462d8bdc98bf1aa45358bc5168531765348c5b97be2f0262cc81b0fd5140e2818c0298af2d8462acbdf163d314e0b6819698a329bc627cb6917c9313633687b70f0a302a625c8dd181d31265ba87e2988f001c5048a06988b1ef43df87850e96302c3308c0898872cec620cb97140526964d28c12987f11b42398400987b22b46014c3b96c230e65ef8a68986f29cc5f58b5e986b22dc6094c339062274c4984c318e1a1c4c34b4c2f8e9a1efa616c6710cca30242e68c0a8d431a844784c2b82160d9c1c74c298bbe185a613c2d509a61dec122829d184b0a7c02181e898471af421088fc984320c4382892686532ffc1948c02983f196c2ad864f183b1784007435186a22ffa60dcbff18020c041c94c1981ae17a260bc64f0cae035c2f3442d9262249c216890e982b16c42d480410b09) (q (ReplayFast.packedGroup 6 0x37965028d82816701542dd40b181660024058447b88f61af41424de383d637863498a491bbf2f4459b4dab9b3218dc6d588951b2d36c62b98db0986b1f8c61a80069b6324044128db1125537765188b0b17b6062c2d585fb0bf225c26a7c9bf0a5e353c6e94dc38e7a24dc4b64dc18f121e3c3494d958bde3652479c1450f2a373a23dc6af0d720094087811b001e014c23d88f31b860e246e0834d016537164f58dd89b8301546e04dc391e611ec012810f001e0154027805302362fdc35786b91b8a300c6e188f90a7637661e88c049b8f1c2c41585b091f31ffc20f89e511f137161dd88b3115a1fac3ff8dc3869a370a6d9c41f061923ce23d8025021e003c02a804f00a6014401d811b0d5e1ae40328dc30696024c60386bd1b8a371c602841b17f2043c471828111e60e546d9838d0836127c1bb88f910ae27944bc4db38fce0e346a4c49f06ed23ce11a811b17ee0b8c0938c090676113c08780e10d32300c69188b7076e37241b48881116622e460983570802095c3f58c0b084a0a1c15f87ed11e61c2c4df87751822373c09d8dd91a92287c5948b5316fa2e1c5478571120636cc318892b104a172c5e387e3142e2dd45888a090b56281c2a18006951f376c31085c91b321a4c4808825102e2cfc18d8a0d941a2a3a6edcdab1b7230dc3494d49937e1c2c1718a53177e2f6c10d89311256148c4128903130a25ac0f588631a9229426ecc9bf1ba62fa450f8a5315ce2efc10d821d0a5e24ac20684ab1206375e1fc81eb1bab2ac45e88a489ba726644cd8935126e374648189011b2d373e0c58a31143e2ca431c86370ae637362b88d989b9703146494dc986ca0eda6e3c41b087611f26e2c9eb0a6e30fc24d82809b8702cc6e0c67b0b7511ee012810f001e046c5fb86bd0d5e023c6d38bff08f636f64f58dba88f71af4140841b17fe36f420d83ff093614dc23d4dbf8a6e30126dec40108de36ee1f18c049b7318c42b987e3126a218c4264db78b921cf46d585ff16a62fac58e4db58b9231b26d9c5710de624c46d8c5af1b5f11445e34dad96522fac5df4dab926e1cf43994da997ee2fe417182cb180a2ff44f58d850fb619ec05948f391e627944be4da7845a08cc0288da5804a003a6d1c08f0136003a6d0c22d17f1367e3e987b11b3b22e446d4d9b8f3e1f4a6ccc5c90b96365e34987e3186f30dc59d4d958a7a17b435f88e312e126ae3d089aa9b2726ac6094d9181c203e46c7c393180136366008857071936265fb8bfd1b1230126c5cb1f0c0d36266c28bff0a6e14041e68c029b0f2ffc6c2c53b0a6e13dc61f4d8396e61f8a6c0cb710fc535fe3cf8c0a9afb15c431c4d7b88ea10026bcc4f7049e0aea6bbc5c90b9a31b229cc4fd0a7135d611680270382071c056800d009e35ce12a840109fa0ada6b8c255057135be0cc819d02ba32f2613c78709c20a7a521c46718090276048809d001d08a65048a42817730141148c27180a02ec6b782289a07050c0a28d029adf03840cf844f050a2fec07a8c0107a20f8c6018bff1adb06d446c4d039816300c32fc65f1a052ae655c8693141a2cfa6b5ca051ad32ad41fc4d639ac6302a6b3c4271acb0f446014d638cbe3072213c367115a22cc2134c1d8c36185c0158c1c935b26b4609444b88960fe2114cc0508ce08a26b0c0bd016e18da6afc2510949349e0ae8d269abb22fc6014d5b8536355650e8a7c91530c0446c881d1151282e0038a0d141535362d585af0fe615526a4c7e3141a2dda460c8c11825350e4fe8b009a7320743f54d31868e0bf46a64d258a1a1002620c3f90fc62ad461bcb9716e5275e61588ad116606ca361c5550b61114650b8b108897001c6208ab4877b0ef460144278fd60c041c74265889607ea114c0bb180a11445fb8c0d08ca2ffc1148c0913ae2ff45fc80a1080e006c0708d4304ca109c36149d797f234c45ff4229833e113c5fc89d70142038411982290dba06541a980571aa9275e05080e1050a08a45fd81ed0202300469281948d87006c16a89d70d862d7c50f8a7317ee096c07083df07a634e46018c37032d109e5fc819f089e028411982290dba101c2138aaf13f228f40ce81b90ce61a6438d4d43833e34ca698c0e1189a0f4c6014c4d814235624d3c9a7182530d65038b5d16e930a66148c0888a3303c5fb80bb180a1144604867911c111466078bf7089e303412d801b01c234c45fe8d4904ca03ac0808c0108a211945ff835311b20d5440e83010fd61a76429839088a30b545fc8407014602846038bff11b22384228866d18161e1461a8d431a8e001c53989f7143e27e45af8a3d189a1a740dc4c3589c2137461a4d5194f235165d18b2e9a8719b4605878502a215d414f8a7314f2287c50b8b5f165e313431985c91a8534c60cf80e1050a2fec0808c0117f2113c0cf8d45045206540f6815d001e11946988bfe9a8b2fe40508d509a732fdc12d801b01c230246a286611a72302c3c2829e8d871eec3df86c30ef61a746a04c37826a05b460587850f7630dc14f4d5982d2065267fc96d19fe25c26abcb631aa72f145874d49833e0384699c28517f5109e21384d307f102ee60284670175348e1df83bd064a0d942004d218aaa28060038d3315e906ce18087ea817730346028d231aa602ec61382e90e6a101c00d89d508a606cc07b80e31402) (ReplayFast.packedGroup 6 0x370c63642b39b0a30141598bf707a2300c5218e2508ee071c11648f791ee25f2286cd750fb61a045fb8539180a37e42868d649bf335d429c8c0507fe072c3ed868117ee19d46dc8e23069611c421f8def1c3a09541e882b71bf2300a711cd750a7230140e58bfb0fb61a045fb8e210cea302407b8db900ca38946d181ef1c4608b4608819f0eaa12f41398a69141e28cc0c583d1026a300c1928367076d38965fb8e1d07260c0446c8cd11ac9388e0f7822d0d7a25f229cc46d0a71388616282dd1c3f2ff46c28c049c3b009470a812a9c3715cc41285ae9c3321d470bc5410c0d385600680aa9aeb36e46ba80b11c271a044704e118d262cec5cb81d31406001a677c63919de16ba707c5730ae237346cc8b2b18aa180a706c23b046e31b2705c5411b8e181c6fdcc551619373631b8dcd0c7137de08f861a9bb7283c5ee89709aeb072c38a87db0faa1a046ed8d7485630ac415983be9bdb14ec23a84ff0a6d376e5fb8bfb058a0b745fe82b5180935d638a87db0d022fdc0e58bfb0cea302433487d517fe376c5fe82b51b7525de4bb8c109ae700a41c942b5815a1c5429b82b5056613dc6b984751ae9376e5fb80f70d2a302c3ba8c070d3201941438dd9828a1ec46ec88d895832b045fb4dd9910233a43f68dce9b7b2ae46344da9809e05f2364c5710d9216ba692c61b181127f640d85ba8f8b0efc601469d93ee001a23dc5411b8d0ab6005800d015d02b6005800d0159072e34e81cb050b19a447041cb9bee37ac5fb828508f61a746f68025001e014c02882ad039609d435f8dfb0f8a095c24f849b076e14dc6ec8c028f8b37ac5fb824f13fa0afc3e288e093fb361460283d11806143420082fd11b20ebc1c641cb93fa37b41428025001e01446fb82b71bd62fdc6de869d050207040e580b11b0a30141e88a8f9806290e2838d2493fb302c6fb8deb17ee0a146de8c070d3a0094070806517fa0514140819f03821ac45fc8da91486062c51a8a1314ae1c2c10e42ad9b7a0a1409380251bda1aec2b48801055a0a0412b849f07190ab634e8285024e00946de856918161aec35688d90fce1f943ea87a111960e5414082ad1b7e11ec34e897d18221ab43ea87a1182626e43ba8287050a049c0128dbd0ad21a646fb8deb0fda236444088010a7a2fdc6048c071bda003c01d80e100ca08d41c683571c16376c5fc80b11b520cec521870b151e26e41f984db13f9382e5fb80651b9e36a46edcda3158136f634e8db9986219ec3ed4c9b8a5e326c0c5469d9bda37dc34e8da317fe37ac6de8bf69b17287451d469d93d630146f68285004a003c6fb8deb17ee1a740498ac187c62ffa3cfc3bb0ca60da42f3469d9bee37ac5fc8ded050a0094007805500a6014423d8065016237ac5fb80e113d6301417181271812301c6e28c031a920d941b485e706ae0cec3858e0113be304c4f28c111362003c01d86990d2a1a7420089130806072c140823504ae1e7c15f84cf075e236c32c88210f9e302c3f586bf0fda14f46dc852f095627f46e08b3b167a28145048b73156e37a41fc89051582287c5f4899512b224d46d887e2958328c4585818b0c5616aa4fec2e30e1636e429784ab1b6e362c44d8de916de2dcc4fe8a0515122ad459d831f07f21a4c482857103ba16ac21c8b0b17d62b026dccae715d62bb450f8a13142e2ca45a98b87161e28dc2d5818b0ae218ac310862d1bb51e7e14389eb180a0b8c6048c071b8a0d5c19d870b1c02277c60989e5182226c4007803b0d321dd43e387c90f3e1afc46d8c0b0a7a15a44408db70fda373c6c58d4f09b62a3a6c5cdcf0956362c3498b3b167a28145048b73156e0fe426d8dd317d22fb45f88a1f141e285c5858b89165e16ac3108db89b1715c448185ab1616287c5f4852313351a766f58bf701c227ac60282e3024e30246e28c031a920e241b4834d06ae0cec3858e0113be304c4f28c11136200ec34c8695084a1a743ba87c70f92236c6cf843b110222e44598287056e302c3f582350fda200c6e7853d151f2a3c6c5821a9a930eec0d9c8ad116606cc1c6469d87fe0e241b4834d087637f415f88d704ae1f4c3588280850b37dc6f58bf71bda1a746a489eb0f9230141428391050607240e5849f04ae003c200805107a20afc704c50d180535266a48bf903820a126a4cdf71bd61a7433d81ff01623524703c34b0725381658585aa9a931a7433d8df71bd607fc0588ded050623640da839110a63522521c44f0a76290a34ec69d11c1380e04f8093001d164e02a85929bfb0fec1ff843b1a460dda6d5c3bb18051a7646d8dfd1bee37ac5fb847b0d3a380c1424d8b9b56285c5e38bf1030a36dc6f18571120616ac4958993161a255c4aa8a0f1b1536ae5888b2f171616ac2b8862103d636e45248bd116dd2a3e5298a59143e285c5948b5316fa2e1c6d58b11151e15c42d54e0393d6301435d83d1180622cc0da87eb0696200a700c9eb148537fe328865710a2179a6fecdf71bd637b46fd82850382072435d80b10166003a6d5cb2916a618e42b985711b5537ee6188715016137ae08d8dea9bf30e3c1d888d89bef37b4027800f004e00941424ded821e37b41414df585420a7c0e98ce29be723944b84df190a2236a6f7c00d001602ac23880ac9bdb043c06c83909bd71a040cc4de9912a226c3f14de790c6))) (q (ReplayFast.packedGroup 6 0x1aac059809917ee063460588e113d627e46024569941e08d4534826e831b026c35986ab03190efe6678bf8831b187434a8a088133026c3ad8bfb011a0264051800f17f2042c1dd8bfd06d20b0c60583bf13d638040c643bf82160eec1b486950d561acc1df87b10fb10636602875b17f61a543ac8c11097a1d5c60486b30d561a6430e83bf031a304a1dfc9df11ba27f42cb85ba831b272408583bb17fa1cd40c6879509c2353c3ee88750b250eee0ae8198831b042c4508c0302be066204dc18d15821a0404d81988567075c37b821a839721d46f9409b95821a040c688f918160acc4f58c0501362ffc23281cb17f6279460884bd13be304c4d8869900ca009408f810b1812003c643875500a2014c0468bf9180e0b6438588370a1a300c1dd8c0718121d5407084bd18261a6434a853d0d5a236c2b485b11b3e1f4c44087ed161a1dd45078d4f14d2133c1378235056d0eee34c89b113d630144f28c1113be304c5fd84bd05b21d54385850d180600ec07083bb110233443f683bf076e133c6a787750f2a2ff42838d70877f334434a836507120ebc12a8803056e1abc6cf43bb8e162fec16c89b1077e0eec26784990a5e09545748aeb141e284c5348a57161e2f0c139826f043616c4498819f0d9238344718bfd0d7e1f1c15c48ad915a23da560c2b313d6301404d8ac0831b0acc4f58c0501362ffc6ba8675031a0f8c5fb418d809e06346fb86170056035c0074d7591f20acc4f58c0501362ffc23281cb17f6279460889df1362302450883e317ee1a046ba8c07106e362416c82c717f2365668f8bfc9b13302c6ba8c070eaa04d425e8c130d321a540328b2917fa1ec43ca84e10fa614bc375871515ce2bac5fc8a1f1426345c5398a57053e0a8410e825b040935d634a8c3101321f4c69387b0840b074c5758a13161e2ba45078a6904e609bc70682049653019469381691a3e02646018bf9180e1c2c2864a11804a032c0c6812a91f3284447c479f80a601543cf4a11856627ac602809b07962ffa4fcc3d11b3a300a4c7c7410c3708ec137409b83962fec15989eb180a028404d8c0b0c362fdc6e288f9980622e433488da8c3719a465e8369821605840cc40a185b20b745fc80a117ed026e4fc82b301362fe470081cb17f62794608861b18121d5419d89eb180a12f44ef8c1313620de434c80651422301c385850d18060da43f683011006238c6d88d7512e22f6c5ee8a1f141e2ca45748b0d178214bc47c892b1262240c4c7898d0b3636643184d758e161d5425e88630fc62dcc5028ab5167637046ba84d509b60fe40d1821d14aa29645078a1714d22c4413985fb11f135d62978d4f15d22bac5078a1317ba2f0c6b9c96d130224aa286c8a109be14bc5758a13161e386c2c9887510c614346a745938a5e2ba45078bdd12de25c44728d4f0f1e029a1b4ccd106d22fdc34088da86d3334404d8a110d2a18742c981cb0c36060c70e8d730156014c02783bf07760e4c1b2836905fa10043f58447888e20826b9c1cb1422186c04d81831c3a35ca6b3c00b1c2928464fc861d0d2a30c433d8093141316ec2cb881b11b527e6159809b17f2380430d833b03962fec4f28c1113d630144ef8c1313620de4466869900ca00ac4fc867b014a15745fb83d11806334446d49f98a7a30243aa84bd180e15a438587ed11f22c345878b11141e284c50b8a69163e2bac52c852f043a135426d84e109be068c1fc8aaf156a2adc4fc8a0514122a8c5b98b3d07de37a46e080f71b9e17fc137813b0b9230da47cc70b0eaa386c2d585750ae2366405388f910c61f8c5b68b7316ea27e45028a0914fe2cec5038dc10d26359c4b688e905ea35d42ff8db7164208f45098007142206840114d7581fa03ac0034d6797b62f745f18a1f141e285c5a98a5516461ccc10e825b0bfd23e62fe896f03672c8c5d18be2814f24d449b8d968137072c5fd82b30c3630244f58c0500ca029c6d180a101362fdc07b83d118060d9c0d988d711f2062c09a83bb068e0e3247cc36718121c545fd89e518221d544f58c05097a28cc5078a6904e6067c47c838c996f248449185b0986f0fe465b824a91f323e418085690d7d06ce46d8da3056627ac60280a117ee0f4460183670365186e15989eb180a19d430d8bf91b4602840898bf71ace236a30dc6750c36236a47bc3690775186e15981ff0cea18744f58c0511ee186c30b802b0aae21442f48c19001a066405548f78c3a044c08f8bf707a2300c66888ad0ac617a430842b385661ab414288f70cea186c30888df022621442f449b985b20b0c70f48f791ee384c5fb48f7839635d46dc82b30e2a060c70e8e25072630141a5853a8fab27246c4450d8fc630dc6e042b383962fec6ba8db9180e1a6434a80650fb61a04334867517ee302c60480f70faa1dd471082b31bb22ff2159c1cb17f635d43ed868117ee38843ea87750cea302407b8669181636e460380650f42304c2868d85180a0acc7128da3016a37e40c58a31143e2fa44dc8c1111ee25e42008933094226fc1c68391068e032c46c83b71102300c521c4df133126e607b818b1466283c5ee8a691462287c59486990eaa12f44dc8273033e388c29e8d950d7e18cc47185750ae2290a711c18b1466283c58f860710ea373c44088d89bf304d40a38c0306ce0e341a383b69487) (q (ReplayFast.packedGroup 6 0x1daa3b8c95304b21ecc2f587708f47304c3d18c0a8f2f302c3cb8c0c8f33304c3cc8c0c8f4f304c3d38bfc8f5b1ecc143861d0f59332e3d9861d19951ebe3d9897f050e1eba3d2cbfd0f4a302a3d4cc0b18261ea45fe49a19342304a3d0cc0d18261e845fe4d7f981a35fc5fe479b97fa1e6c60647db8fb630323e9c7d318191f463e88c0c8fb31f646064c2b98062fdc6158c0091b7236c60748d991b2303a3b9c95304b217ac3b949ef92a6147c4bf88cd13dd27c64a9897f0a3e1ecc4f848bf917e23143f547ab8f560afa6bdc3e307ae046e5fb811b180135d64b8896f11d224e41fc4d718e12119c17387bf1adb24bc6b2cb631a632f145e14d1f90e221cc3b4cc110ed2302268bc2d30f0e1ef2676c7150e1e1a5a38cc71917f133660a2814717fa300c2808532999f240c4808ca38b061a4c6ef8b00864b07bc192847108992ece23b81bf04652ca647388e51ba12b3e47381a50e062b3a587ca6917be2952567c21d1a3224c2560c4c51b1d287650e8aa0957306941394a7389c228e60a28795054119462c38650845708ac5fc4a37974a287e5b48a38942f2844494892708c21c0c4704a1392de25c449c89371423239c47488e0941f032c6d247578eae1a5a4ebc66f18621f6215bc8dd00ba0ada4dcc19d0232349c0cd48f984de09ac26181a511c32ae41fc48df8e121ef246ec2b7057a1b8c0fd47c18e9226dc3dd46bf88021264299467b86ca13d41dc453796be2d8c50f8a1314e6295c14d825b0429143619283fb1a460ee415ac04f045b0354007420580ca0d4a058c46f1af502b615b8bfc81370e4424f827c8133026c35586b7013219ec34086690f9a2fdc1028bff015a02c415a8029001e0144029804f045a105c47b87e50fce23646dd8ded08de232c20084f51b910e4e012812a856b026433d8681040a02c40568bff01362fdc3e686b70d560ad46d38392856b0f8c602846f08ea100429b84990719081604c86810cf608146d182b51bde0d2c23b840106d60e3215ac09b0d6a02643e682051b461d6c5fd868117ee38843ab8c0901ee1a5433d86691816301c3e0875918221adc3558065045a14ec60284bd1392120c2868301056a1cd434c8bfd028a062c5198a0f17ba072c46c888119d223cc609450d81361ad435b80990f9a081424186950a763014355822d1b461a045fb87c1056a328c224834c856b07bc2008d6502de094428382bc840b0ad404d80990f9a08146c28c050d022fdc3ad875707a2300c33d8e1d1ad9120e17e8422856b026c04c86810eb61d5c33d8e1d1c0d081604d875b013219ec34087571c3a2fe45fd8bf70f9a388460480f70cd2302c60386950eb2304439a806517fa05140c58a33146a28dc5078a13142e29a452b8aed040a301425e8467056a09ba240cc0319da304a1c5cdc918050ad638589c919b1081604d80990f9a14ec1a58c3f0a6e12641c540a18a7630fc27c85368133026c3ad8bfb040a02640508c0513d636144dc848317f10266102809901361d6c5fd86ab0902120c2868bf705ba30144f582b50b251436643810b1a3d120e102809b0eb62fec355869517fa0b141638bf7180a321c4f5810b0fb237b40cc81610f6112065fc809b0eb62fec10282d911ba30121ddc48307f612021b4ca1d14b908161b4820511c10da647c8bf90d7e2fdc04c8c0701361d6c5fd875718121a543ac8c110d561a6465e810b07760da428689df11c1143660987b1197a0da4605810b0e6a01944d9870b13ae237c4f58e01180a066425e815f0a19275e65e80650fb21c2c4d989eb1c0230144eb84bd0a1b14346014a09847208dc2254a0583ae38424fecbcd17650e3e59d8692840b2ffc47c8bf90d7e2fdc04c8c0701361d6c5fd875718121a543ac8c110e6a1a6403289b113d6277c3e18e01180a304c25e88370e160e3c0cc80e1004a042c057805100aa37fc605850d180631fc2978ae915d6283c5098a6914ae2c3c137821b046a1b2410282b8871f2fe4603870b17fe20dc5fd84bd1812019409a804f142202bc0148a0917fa138468b852f15ce2ba45758a1f141e284c5678bdd14ae2f0c0e5821b043a24bc0ea81a3120227f40538863071e1f8c1ab8b73140a2ad41fc8239092d28260b58b29181527f62708d170a5e2ba45078bdd039627e6053896e91f31afc5fb8c870216066406a839091ef105c18646bf8d7e23764f588e08d7f026c3ab8c090132301c3ad8bfb01ee1a543ac8c110e6a019460284bd1a3a1f0c35f8ae915d62bb45078a13142e29a452b8a3704de062c11a813511ba2fe4700870b0436074414482b985722ff235fcc051a3a277c609809b0f8626c43ad8bfb0d2a1d6460884bd0eae302404c80f70306019435f8a17146e062c09a88dd17f2359c700852f099e13845fe82bd057e095402883ff03f523766028d1d07a2300c1f18bff01361f0c6d18d9d06ce302c0a28bfd11ba03341c846bf9a3a277c60983d118060f8c5ff809b0f8626c43ad8bfb0d2a1d6460884bd0eae302404c8c0701ee1adc355873500ca29645368a7904de08d435f8bf91b3a302c46e8bfd09c205143ca852f0542113c0e8822c91bb368c1b3816f057a0ae428382231a620d341d988da8d7f277c60989b11c021c2c297821b099e13840e882bb85762ff22c9c9eb0fb1063627780b39366374a04cc09b0d66) (ReplayFast.packedGroup 6 0x16d62da8c068e232fe43888c068e1f30343878bf88e1b30343868c069863301c6188c0c8b7316e460345b38b66301a389cc0d0e26301a38ec1ff0f661c7238dc7b30b321c6a093cbfb1812049c600411d97f6302408e8bf6831f063c5fb438987123002087cc01021e2fea085cc0102162fda13dc27b17f509e613c8bfa84eb09d45fd411597f604545fb410997f604245fb4111981204445fd463d8c7a302a333cc0717ee199c6054663981a302c3318c068c7f18fc605465b9812301c32d8c0a8cdf3024606866f180d19f66068c070cfa2fda523cc0d1a2a303a4facc4517ed19966078c070cca302a466cc0f148e3022334cc0f181a19a46054681981e30343408bf68cd73034605866b17ed19fe607867f17ed19b66078bf70cda302a343c7b3030617ac30e88cd0d0d1f1e3e38c0c8f931f2460647cf8f9e303246bc8d7181d25ce4b98c108f971f2c606499f933e304a4edcc13181a276c60849dd980a304c4ee8c1093b3303c60989d91821279e6078c1113ce30124f0cc0f1826278460249df981e304c4ef8c0c93cb303c60689e5182127a66028c1113d230324f5cc05181a27ac60749e3980a30344f18c128e3f16640ff871e86f3254c466851f0f6627d2187c379061d04ce1bc8259030617ac099412b84b217ac0c1812a98cf300c6338bf6825f09641bc85eb030604ba60ccc7d17ed232630e88cd12fe23222cac5990b2916462cc861d0b21165e30e85969187304c4618c028ca7194c60543b98772300a2c7cc070b1e302260bc5eb182e302a4a7c953129d25364a9897f1299232e30e8c18872b0e5430e897f119525464bf8950935f26bc6094c779826300c6058c771819095612c825484a70a1c12c825285030a045fd427d84fa2fea13fc27f17f50a0e1418bfa86e30dc4601437586f20dd21b6c36d180134b66968c0087630ec460143af875e300a1b3cc0106ce300a1b7c36f18050dce1b98c0286d70dac6004377872a0dda4bdc97b182125d64ba8c10876b0ed460143b38766300a1d4c3a918050eae1d58c02874f0e9c6014345868a2ffa1a3c34717fd0d261a48bfe864f300c1938bfe866f0cec19b4335866a300a197c32f17fd0ce61ca833886670ccc601432d865a2ffa195c32b17fd0cc61988c028a3b0e54143897f0a3907f614381fc83f307fc14381f883f707fc0fd4c71982631c460148fb92a623ea23ec1ff0a3e11f223fc33b03fe11fa1b2cc0306ca3002284cc130a12300a28bc51f12fe0a1c28b43ad875a300a27ccc0509f2304a27acc0309ea301227dcc0509f6300a28cc395050e25fc28f8518855f0abc5fe42ab85562ff2298c5311809146e1ca828712fe147c28d4515872a147c4bf85148a27304c5fe8513180536167048bfc8a17304c2858bfc8a0f2ff42838c028a0b30145fe85051825140e6028503182514066028bfd0a02300a27ecc0509fa2ff227bcc0509ee2ff2327c64f1815195e32b8c0a8cb319646054c7b981a304c5fb8c0318f6302a2b2c565181115666048559180d307e6048c0b183e301a2b1c5631811155e6048557180d157e2af8c068ab730242ad8c068abb157460345618ac2301a2b3c5eb0b32159a2dbc5b7180d27b64a987b312fe23344f649f3919a1ecc4bf851f13e531965fb8c65180531ae5fb8c6b18050d561aa8bfe846708cc5fc422f845e2fe2118c23117f114ce2998c048b83170460345bf8b7e301a2e2c5c5180d170e2e18c068b7716ec603438d871a30024bec97d182125e64bc8c1087230e44600453b8a76301229ac535180902be0ff8599067602ba341c7b30c3a17ac46685990d051a263d981830c3a23342cc86888d0b1ecc0c185eb0b321874342468b8f6623342cc85eb03061a2a049cc0701262ffa052cc0717ee02945ff419383262fda0c8c19117ed0d2e1a58bfe844f089c5fc40a3980e2fdc0518bf8991f323c5fb409597ee02545fc409f980e027c5ff43bf877e301a04bcbff012e2fda045cbf701162ffa054c33b03fe060c05440ab830607fc2cc80aa861b0cec18643bb8676147c0ff83ba8c131824604460b8c1630222f3c5eb0bcd0f0630e83c1180517a630e85e88bc718742f585e28bc330242f08c0a82630de412c85eb026104a612c8379030604a2096c3790bd6060c096417d8c3a060c143817c82ff0e5414381830c3a05fa0cac19517ed0af615e8bfc85830b045fe42bf857e2ff20cdc19b17ed195632a8c0a8adb17ac2b641cf84b2073a0e6c1ff039915ae2cc856a83ef07dc5fe41f197fa07c45fc4121980204845fd411b82362fea08fcc0917ee047c600412598020494604411797ee045c60045e58c3a17ac2f247b18c3a25fc14387b083030e5430e8287030106660cc8bf6832f065c5fb419d833a2fda091cc0902462fea330cc0917ee1984605465d9812303432e8c0a822730240898c00821b30240868bf68233302408c8bf68ce7301c5fb8673181119de6048c0d0cee2fda338cc0f180e19c460446759812303c33a8c0c8cf3303c5fb867918111da63b48bfa8c1f183c604476798221d9c5fd476197f630443b08c0c8eb330443ac8c0c8ecb30243b28bfa8ec730243b18c108f871f0c60647cd8f9a3032306c60d18111d766048c0d0eba30423b6c2590bd61ecc3b6476f8f66254c12c876e8ebf30245fd875f18191dae4a987b30bd6)))) (q (q (ReplayFast.packedGroup 6 0x108a67dc1e91baa0fe2601c3c507ba0f7c1eb8bfd19f6300c1aa83531a3f0c0c193800e99b31d2c64fcc9f0a5d300e67d8c0f13ca236c52b83fb07fa19e4336867f06aa0d4c18283290fd60dcc1de84cf0a2e347c170874b020212e41b9883b0e0a1e0c4df84030f7a2d845b58b5f17be2bcc5f58a69163e2bc45f4852f04de119c2298c031a0e08cc068871b10b61a644998cd9132d347e0848d0699f7303c4f28a57137e029465e8c7d0e0a057c173846711b619b40c987830f7a2dac5798af108460d1c6d587c501b2133c13e84b90a5d33b611a80ac94af26fc0cf8ced00ca029463e870505ce119c10e8a57178a2d8c46d866d0f06237a676c41d06a9303e60788d91a3619fc33c83fd180e30f467683051006025c2b386b312a225da676cc0719d30c141aa4cd9920624040808cd110f21f8c6e88b73047e35aa668c6070c0615046cc4c0f91ea303660388d898170b9c23388df180b35944984c0384661b746394bfd93b234224bfc0d904f91af621086bd039922fe1ea83e70f6736fc29d84f5187d1eae60588bf180518764bf861d0f661eac5fe4bfb9af62fea600cd1f17f52fe65fc8ced18192ffe66c8c04864b2fe45ff8c03064a2ff25d9cbfb17f22ecc5ff433b867636ca47bc33b11ed02666078c0101323032603cc0f19a2300a2c9cc0f180a164c6064bf7980e380c5ff465197f630146bc8bfc8bd730345fd8c0117ee37ac6074393981619446034259981633ec607418384b2060c2f583928fab060c3ea4599981617ac6ff41ff83fe060c2cc8d669827304c6748c0e9b13369c5fc409b9802026c5fd48dd83fe23745fe42b783fe0adc5fe4a8f951e2ff2241cbff090630026afcd5f17f919ee6018c050cf630021c5c38b180114365ff8c030a1a30026a4cc0f18062ffc6a48c00840b08145ff40a1980a304c0508bfe850b303c6058285181930266048bf71bee30023cfcc011806302c2f5879e9b0f30046fe8bfe93572ff460689ab18251afe35f8c04915b303c60088ad18050ac65fe82b1180514e66028bfd0a722ffa6b7cc051b0e2ff204ecc07013a2fe24dccbfd181226e45fb40b197f202c46024d6397f2368c5ff4d5d980a304c6f68bf89ab330345fe8d9b18151d5e604875718190ab619d859903fe0ab2143c183050e18746d44d279be2303a4ebcc09181a275c60344279802300c607842717fd06d66008c03181e06d45ff4d239802300c6918bfe9a0730246818c0e983b302c60e8c089a2b30246b18c0e997b2fdc65e8bfe990f2fdc6438bf88a3f2fdc5ff8d6f17f902ee3d9851f0175197e6078c031816197c6044d0b97f236545fb48a99802304c60788a917fd09960ff826498a7302c5fb8c53180531365fc8c0317fe2fdc6268bfc9a13342c6074d0797ee300c6ac8bfc98232fdc6938bfc935330446078d09180913fe60284ff1825254e60989531352303245acc13116a303a673cc131806339c6074d05980e30146088c0b180634146074cf3981e30446838c04994f2fdc0ff8ca717f931fe6018c7f17ed32ce6078c0319e6304a654c7b30bd6254c65944818902303a642cbf9190a2fda460c8c11815231660588c5180522be60788af182522ce60788b31805320e6ae8c0a9177302c45d8c12917b300c45e8c12987b30f460748ab981622ac607494b9296304a4a4c9491821268e4d18c12928b30444a28c1284ef09dc5fd41c983922fea488c9111825093e5fd824f17f923d647a8c10854b0a945fe42a985522ff2153c2a717f90ede1db8c0283eb07d45fe4257850e095a0e2c1c517f106f65fc81bd17f507065fc81c117f506fe5fd81bf17f1071e0e38bf88387070c5fc41f383e62fe20f6cbf903da2ff210fc21f17f107be5fc81ef17f911c65ff847117f119363268c0a8c97192c605463b8c76302a2c4cc070b12302a463cc0b1806231c60949479826251c6084511982614445fe450f9826143c601446f980a11bc5fc447997f2301423c8bfe88eb2fe423a8c0488ef2fe423b8bfe8447088c5fc422184422fe2112c22517f130b66038c2d181d0c2e1858c00860330041808bfe86130c246004305860a2ffa183c307180116f62de8c06869b0d345ff434f869e2ffa17ecbff05fa300217fcc0105fe2ffa1a9c35317fd0c0e1818bfe88e72ffc2398c0488db30142368bfe987f2ffc61f8c0498fb2fe46418bf68c2b185460446198c3230222c6c58d180d0236603808d17ed0246603809117f1023e5fc808f17fd02265fc808917ed09461288bfc849b2fec1268bfc8c87190c605415f9806057c5fb4165980605945fb41679816059c5fb4161981605845fb4179981605e46014173980605cc605415d97ee05745fe416f980605bc5fe4175980605d45fe416397ee058c5fe4177981605dc5fe417197fa05c4605416997fa300c0b48bf68eb730343ad8bfa8e2f301c38b8bf88e2b2fe438a8c0c922725fc489479d981a304c3ce8c0a8b0f302c2c38c068bbf302c2ef8c088c83190460546458c8a302a323c647181519263248c0a8b17301c2c58c0a82db302c601816d17ed22c660588b1181d31866548c129173302c60788b9180505ee6058c0302f62ff20b5cc0b17ee05ac5fe48b79826300c45b8c0e8c2f185c60446118c223022309c613181131166048c0d18c2301a3ebc7d718191c6660387191819) (q (ReplayFast.packedGroup 6 0x301620f8d8e95230b84548838d1a5a34241fe89c31ad6238c41b870508ca30143df4aaf88460f2c1b98bfb1b1e2a461848c0c88470f8c1e58b350a2a0dcc4d8883708462fec6c78391083a0c2418383671a5a301c633800f0fd60cd40ca8d330112015439a8d7111fe2082211c9d907fa108c39a874b023e363c1c8841f1a5a25444bd44238846047c33c8db088470b842328705106e27644d884030f7e2d845b58b6516ce2f7c5798ba316d229a458f8a9116222f24498892f11fe241448089030846301c46d866d18d2363c1c68c2b01c2045c696800f19a21fac01d87f5066a2abc410856f0b5131a6175841d060e319c634810b0712064c0078dab062201741a1808518e531a663383fb07fa0e441b38d2d001e1fac19a88210f8a015428b8d068847238c20187ed0612363c615842301c2045c0cf800f04e600ec6348aaf156a181c2ff8b971082360a59ac51506e637046e28dcf166a37226e9c3e31b71373e17e8db31b1e033c1c64dc987960f8c5fd867f1b6137166e086711b8a0f2c1f1811f1b61371617e8db30226363a6e0c3e907ca029417e8354966b14541b98b3511ea107c6c7838d019e36cc1e583e3180e36ee33f88da9b672fdc1aa4b358a2a0dcc59a8db29b7319fc68d4db385fa120c6c7838d005a0d54067812b01492cd61b983cb07c619fc59a8db19b1e0c246d1cc0711b52cd61f1867f07960dcc503c1170216319c5b8800e8a2b0dcc20d84171b1e0e34067851507ca0f2c1f18bfb022e047c633800f166a281c33f8b71811a066a59ac7350e9627944be4a0786e6105c6c78515071a0f2c6968bfb07ca106c1fe8da31ad626c44f2870505c21efc62b8373082e363c28a8bfb07ca0ff420d838d079634b46d18d6b13ca0b8438288371362033c1f18117001e00ec08f80e1089e100c50387bf0fbe2d845b38bdf16d229a45e48931125e24144818aaf0c0e21042ff4aaf8a7e150c4788ba9179a2cd45578692940f0dcc20b8d8f0a2a2fec1f283fd08360e341e58d2d1b4635ac4f282e10e0a20dc4d883e3089e281c6d287830f762d9c5b48bc9126224bc3fa890110fa1f8c5c78bb716e136a64df8da79202266a6d2c8b916eb19b446d4a0786e6105c1c68d8f019e14541f18117001e00ec1e58c67023e34b41f280e10836181c30185c7140e22e4336865300aa066a503c5430a8214f42e68007140e2d745ba87e3100a200c3f54b8197462e0440b4da38a2a0f2c1f28bfc9b3b15c4318451586e6105c1c68d8f019e14541f483d3181d2e865b08b6517be2e8c58f8ba117853346303853f19a12abe4fb8aaf000e31a411e826e9787217c46a88470c052c8e5368aa197462c8a52bcbc3178a2fba28ac47706e6105c1c683571b1e033c20d83fb07fa295c4df8d9d09be14541e88377022e046c4298857001e0b644ba897b13ca1cd43848cbd07f60ff41a788db0622016433687bf11422dac5798aa1074a05546cfc255056d36761fe841b082e0e346c780cf14ae0fec6968c0f1af20d3c0128bf7001e01540278d9d12ea25ec4f28d9f10061acc2b3860e9b3f301c3f588db1042183448986e10d0a179c32c4d9d87fa2542663cd17198e062a6bcc329064e1fac00780311005303e08b8cbd15e3003c193834e94af27644ba894506ee34221b9c3c507be2ff41eb8a57137e11dc20d844f07be0f741e28c0f11b2236c4f286790cda19fc17387090f061ef45b08b6b16ca2d7c5b38bdf15e62e8c5f58b69163e2bc45888be9179235e44bd873506e614bc1be84b906fe1d9c30386030d2e150429f85cb0b921b046cc8dd11af7209449743738e6a26fc20b84770836113c20183fd099e135426d84e107f205a45578ab3156a1f141de8bcd176e2e5c1a48329064e2ea45e98d951af620ec1b98985128224bc495868f105623c26bdc3750fd6002c40186b30acd0dce5b9883b06e6003c0088d7b0a8237a43f18d9b9202264a6cac0e1032935ee5018b730bfe181c2e68879000e1f8c0378e1a9af30f7c4f289bf07ba19b43c182e70e121ef45af8beb17d22d945d18b1116d62bcc5788b6117be2c7c33f8679078a100c1fe893312a2215c6bc84cf09c205a41de4d79937e14bc4cc899706fa129c1bf890507f22ad45cb8b731bd220ac2a085a90c3e1802607ca57082e0f5c23b841b089e0f7c1e2840307fa30f46078d6b92a225d2607c3c507be301c40183d707ba235c60780a50ac2359e633819a981f0f141ef88b913ca1e0c38482e711ae301c401853d0fda22044df83d707ba1ef45b08b6b16ca2d7c5b38bdf15e62e8c5f58b69163e2bc452e8b1117d22f2460784d509b60fe45578bcd1752359c6b5857500de16aa6b5c4db09aa0fe455a8b97140613840b48c030436019403d8197069e001c0188327016a003a6b3c68d120623c44954c0f8a5e26641be84b906fe24cc4bd87350c0e1da2601c4d51805295e1eb83df07ba0f145fe89bf181e279452b8c07117223d4182878306aa01940528c7d0e0a0b9c23388df16d62bcc52e821d033e108a601c4db09c2375a52bc3df078a0f741eb8bfd181e27944df8a57180625cc47a841f06aa236c1a680a5197a31f4336819303220ca438282e708ce1e0c69987eb0f7a12e41b98b6b077a2bcc2678af10a5d2ac65e88ab107f1300e1e283dd07be0f5c5fe8c0f13ca295c6018c670606) (ReplayFast.packedGroup 6 0x1d341e087470e7612046fc8e4f12fa392c00781131c8e0e441ea80dd0c2e186433886b98d7215aa725c73502461d3439d87471c9e25e424083c105be392c1e883d511b2346c12c8c130ce2051c3c1853b187e11e44de88df01022dac5798a3b094238060c580e10721363670082fd1b19392e091874d0e6a1cec3a38e4f12fa392c20d80ab0a75392e39a81230e9a1cec3a38e4f12f20f046fc84811c96100472983e91819394e61f84fb0a69392e193800d0e8e1cec3a68365128e12741dc8c0707d227047254e4f878237e42408e4f13ce0f440558c071c8e003c1938e5308020d946a483b900ae013c24e897b184623f4357822b08fa0d4a729c00f064e301c22088ad1a5a013c1dc8e5188760d4a6c3c23118e61ac40e74441864e301c3f58447009e016c1a984411041111e6d58d87088e0e241a64e4f93620f046fc848107d20f544ee8e47001e0c9c72584731c05392e007832700760b7c72584f506ca19ec1c5839111021eac09a8175009e03843c18e4d12660d4c23c88df16d62d945af8af317462fac51d8b2f17d2062c31c89930102333a726c2530949392e61f8e49880213ec2994e47822639161b383909bf30494286c2ff1b1d12061e083011b1e0e3407081250226003c240850d07d20f541b28327167730fc1a6450d9362003c01d830105be279c4ec83d101560d941938401069a0d3c212844f08e210fc21d8065009e37fc28688b90f061ef45b58af314ba28ec10d818b028a378c35fc6c10c3912061e083011b1e044c092800f071a1f9c4be897911ea128420083771a1e0d341a7846d009e0fa44a8848087830f8c1ec83cd07ce279c4be89790cbe0f04092833b071a0d9469688d912a222da19dc7ff06750f066c78391083e1ffc1b28d2d0802301c3f5833b09f60ccc01b83c10c31048e39a8e3d02460f8c1ec83cd024e363c1c886bf180e0ebc4008b3a8d7f049c1c883671a5a0d946c788db119a37e400786bf06122004200861909f60cc41e04df9824e0c2c18380370fd6100430c84fb06660f0235fc30d083a34ca091c12307ba0f4409386bf1bf2111a6f0cde103d1111e6c7839105fa0bfc18083651a5a0d9c200800f0fd6343c1a982b500aa111a6fcc1271b1e0e4417e82ff06020d141b28d2d06ce100400787eb1b0e110402d88208d7f048c1ee812707a238f42b2cc1b180d14564c989571255048e71e87350a2a1afc61f8123078e049c5018390824711e42398c3f180e13d40918b3b0aca158c0e68d329677349446b8dbe824730fc27a8c070222048c61e88b91b7e235c2f486108247048c088800f064e30fc27a847908e620042b1834f039a013c140849f076d1afe35f8df9078e2cea709c081031537e60938391093214ca35fce3d0d7e049c1c881b510a6384c1bb46bf9c7a0f1c6038c3d0d7e37e41d985329bf3301c1a683051002100469284fb11ae14d235fc1110246003c1ba8327069a0d4c182804f080213ec1db45159c7a1cd428a83c7024e363c1c882fd05fe0c046fc86bf11b619c4709837710b218642b58e438d7634ca709c0d905051afe1ff86be9bf330fc501c49f0505145628a84790e120b9461f844f1c7a1cd446d88d9119a19c44d889e113ce02043c187390e8a237c5018b6b049e2bcc1408a5d1bf1145628a8b3b89ea14ca28ace3d0e6a145468784010a66133c28185010f0e0b4c46d88d9119a19c44d889e7028a1c1439c87451a2e280c5b581bf15e60a0453e8e1294071e1c46686711a2e05140408b6b15e628ec0c5853703ae074c3498b3716762f445cb8aa514060fb407880e5000d145628a8353069a00a415a4e4195e628ec0c545159c7a1cd428184fb0a0214542004e3f83a2360a28ac2d311b623641a98515119a19c44d880651a66051438280e1198d0ad61dc82b50f8938f61f383e907c20f540938e3b8722363c1b283671a5a0bfc17e8301187e100400787eb09f6343c71c850d06a538e640c835300a2113271bc1450c6d38d617e847706a138ce40e833698d722446354e3190ea1fdc4b84e2f9172236a716c92b130625b2715c5bf0b861ab42b6460b8c1616fa714c93712dd389e3d4865499fb2edc67e4e258b1616fa54dcbdf1535388e37285969c431bac38285c49baf0ba417082d51bae067270fc2e905c20b9c16a80891b92342a70ecc030435385633888da9c2708d414f4e098246003a703c041199d38061fe8e009c070bf41a64e0185fa327c1c680cf06ed37fe3828709077d37f669980cd050137e60cf821c9bef017419c4df38056159a6f8cc3d11b1371617e8dc49bdf014c19c4ded8ece1a5a6f5c6651a3537a644088d89bbf106c20f834c9bb3133c26f84e102d21f126ebc19b022a30426eac6d7182d373e37587050b8537260848115001d3716696838c948722845214dc185fa0e326d8c4771b0706fc6394cd99826236264fc2fd1b1d31a623389d5193d2cd64d889e508ce1c1466c4aaf869e105c1a94515883210741a64423822e319a1b9c329069902ae1b9851501560fa41f283d305fa363c6158117197a003c193835081572cd428a837308460bf46c7838d019e2abc1aa834d0156303a557c3730a2a108c17e8d8f071a033c1e88cbd06a902ae0128d63064e02aa211c3e308461a04548c9e51a35108e1f183cb166a0dcc2118aaf15221cd43a5897d023e))) (q (q (ReplayFast.packedGroup 6 0x3a2277dc7050f7d3be60b9800e9def023c77ac32706a53bce2c389149de324044974d438fc6160c6a18b6e862b202c3f1883916da2f345c24313862a0c4c6204eef8ade16fa776c9c70e921efa775c9bd1a2d3ba609a856f0ca53b9e28183b895f72e5c57d4e7d828a04f473e85dc8b2b1b7c2ca4ee592d23b8e48c89969dc31b5c38e4edf91ce029a76ec6d70f5d3b5e0cd8ed703393b6e0468c8f1822003c08581989db3147c7608ed7822e3042763ced3190e066c763819c9dab045c0074ed3821605840cc4b3d967a1a4a768c8e912e13b3e27f85349d9b10ec23f83fd0a393b2e159821d165f074c6374b1180ca025464380a30f76042c382883716ca06645d1813518ce05845978b1111422c7c31b85f10b613b260858ec7822e059c0074ec58c0617342e58c349d8724cc4cc4ec1833606640858cbc9d7f075410d4ebd942225c275dc53b016213dc6df4eb98b7e170c3568eb78e221a5a75aceab0a653ace73c85329d63140429980b11d5f0d941c84ead837a09f2755c36501613aa63dd87bf0f0a1c143324e998a763a640584ea791ce154a752c53b1b7e11e405883cd09e93a8e23c83529aeb35d425884c307f13a863bc877f18d920b64168c629d3f24cc47f89a693ef086c159821d03aa074c00389f713f62f345e88a3d176a243c49588e911ce06ea102c07f04093a7661f83290cf53a6e30186070b9617342a0854318693a6627a8dbe9d2f08dc2098cda9d2b140429a4e9395c213c2748c6691172312a747c04f03013a363ed87d90eb63a2e3cd86969d131f6c3ec875b1d0f1e5c34b4e858b9217346724e8389d62662740c6a5004206ea393c72f0e4e0a6a55bcab707f139fe2dd85c500aa165a73eca0b1635383e70786389cf700940984b1f96c22d945ef8ba3163e2c442d785730ae23342670cbcd19c131d60328c748d3b2f3434e4cf78bba1a4c67b8b149cf313dc73c4cb587f232d456c4e7989fa100273bc5bb0b8600ac2b64e758f0e13bc0a1829e8d7b0a0c140802d0d7939ce2e185c5103620043f54e718c2e216406e85e89cdf20042b54e6d84b2236a735c9d919b139661a98449045d381e61f8e0393ce14ea6c6c33b1b1d22fe00580dd01b2185c30c827f0ce2200435d856a83f31d243a6812682ff049c1c8412d93ce2362091c73502461d243a5817f025a0f441e383d5079a279c4be89791b1a22fc46c838d0602279c6b7884f19e634e40fc48bf9cca0364087828283f30e341c88301021e397c3f5825910361a145fb835300c611b423c8e5903f104b60bf81230e9604b41f383e907c222fc4a4800f064e23cc1b28c3f198e1f1427d8e030801331e19388f30bdb34b42f648f3871a0edc17e84808bdb0c9c1b283af187e0d3417e8301080238e43f5412d8e6a048c3a4874b0e6e1d0c0bf812d1362279c4ec83dd07c60ba40558e511292003c01d8327115a35241b28401084a111c220888111721fb418087831b220d3c1a6806517ee023c6ff844f11e6237c5b58b6515e62e8c52e8b2f1622086c6f186d10c6217962f685aa825b04b42f283dd1ca1179609688bf001639441ec8d6f05a603e44be89791266381c46c88b7117205142f289bd1bfe01946634e07883e1ffc18748bf87c23942240c4f5090104b6096868787d222fa240c4fb080104b609683dd07c634744a4800f064e236460388b906021a14143cbf7069d04b609689790d0e0a1c24088d89477140c3e244818d0e00244be833b071a0ebc6df428789020c9c6a4412d87b235bc07c897912660a1c096802f004a179668d82d311b234241aa888111721e1c23c8685028a26f446f8b6b16ca2d7c5798ba317d628ec5978be9031618e47038992850f25e44998d1b12fa35bc16988d91a12220460388b90f0e1ffc3428145137a36cc2278c3f08f2128c38488df04fe2dac5b28b5f033e2bcc5d18beb14ba2cbc5f4821d042e18e44c9803d199d05fe091874b0e921cd40bf83e107ba0f641e389e71ade17944be88d9180e22e41da87ff050e0d3a2f2c0cb01a60a0a0bfc1230e961d2439a85e507a20f544f3897902fe39a60878e6781aa0e420bfc3d1079a0f544f38d6f1cca0e34180817f04b22362732c85709420dda2f2c1230e921d2c39a85e507c60f9c4f3897d0d0e002419d838d07622362343ce511cbe003c6c780331a651796091874b0bca0fa43434e639a5a0e42343c6871cc3398417f8e51001d39866c78e5f821e04840074e598d2a23f2343c1790d0e05d43c282d300b6013c1938009026a39640708e5d071a0c04489867b118627041a9847911be2dac5798a3b031602047154913864e244a72ec3650712396e61f83509cb3013c193839106ca244e61f83528bcb048c3a4874b0bca2524728800f122605e2728c10f1c892526090850c922700240068327009e016c1a78301180e1fac22088d911b620844ec868512261a5436d856d0b81179609187490e9630f46968dc50722043c0908a0f001e0c9c0bc83b90bca252472884008bcb179442d4e579206238272ac2550159393e1dc83b7180e0c0463c834f141f013c507465f81960eda1e0cc3d10ae0ee2091c73502461d341e083e107ba0f1c4f389791a36197c499867113ce0b7c46c8d0911021e0c4de87050f7a2d7c5f58be91332392e2678dbe8903128461f88d9075e14d21e0c7350246) (ReplayFast.packedGroup 6 0xe4473289788b73197430b85e10b722e8c5fb8643175531a64ee87690a6a25e44a38c3e8c8f196c32786570bc22fdc3234c5f8cb61a5c3b18b9698532bcc2bc869c983f06640ce864902ce058430a802b8056003a60ec199033a059c0b08c0f991e003a605c7071a5e23525f5c199033a058465e46c388d21c2c56786c297bf08ec3c6893704d629c459f4bcf8ea606944738c5f04d51ba6320860a8b73185c2dc86e8903313141c846e98c2e30a42f08c310b1d19161aa8353100234e22dcc6450c8221446928c1d0ab2155c2dc80510fd61a5c40c86e88c872f3c3218c31183e16f25e7c05b179d2f462ab8610979f30c42e14abb89ce08e455d4bcd91ca25a255dc4b112722aea5e2c6f7176f240c4974bab9746195c32a858b0b0e178400787570ab634925d1c7970eae1a5c5cbc5571a492e4638b85c4971b044c092800e971700dc7374b8780b20d4a323c6430c8e2e1c60f85be8e2f1c5c75b4b8780b2162c5c38b898ab216fa5c3c5df0fd6170c2df88210aae1b6c34b4b838aae1c5c2de4b7f8c2a185c2ab876e96fb00a46c74b7b82f21f14030865696f3327c6914b77877a2dbe1b28b6d987e14ca5b4c6170caa194c36f8f428667363c05888f7037a026a183c3350666003c1838400962326f4588479f809e1e7a59acb3513cd2d761738c6896b71c246054ae58216303a56fcae515bd2b365728acc955b2b945564a4595ca2912542cae515092a665728a9894a32b945284b3d96ba2cf258ccb5d16312c1e5ae8b0695fb2d7457e4a2f96ba28ba527cb5d149d2d665cb8b90962f2e5c58b4b05972e2c12554cb9715512a065cb8a80952b2e5c54a4a8b972e2a2a5abcbb71b012b0e5db8ac287f32edc1fc49ff976e27fa581cbb716052be65db8af8968f2f445a34abf97a22afa003cbd1000d2d565e88bce968b2f445d54af797a22bda579cbcd16892a1e5e68a86892f2bcc24b443995e610e220acaf30829032657980c880472bcc0114a7195e629c2399cb690e651b565b486d495932da45644b2596d22c92598cb69166129be5b48a6e96a32e8c5a84a15974628524fdcba313f52d365e28b4c96932f145a44ad5978a2b52562cbc51589289e5e28a2694372f1450d404d978a0132426cbdf10991fee5ef87fa96872f7c5a146a997be1aa255ecbdf157928865ef8a20969f2fac5a74b4b97d62d2a59ccbeb16712b4e5f58ad2909b2e244264b53971a21325a8cb8b10992d3e5c3884c902f2e0c40b4b4d96fe205a5a5cb7d102d1fee5bc87fa96932dec3fd47e396ee1f8a5a3cb6f0fc52d165b687e28e672d643994b4396aa1cca5a0cb570e652cfe5ad873296732d4c39946d5969e1b5259bcb510da92b565a686d495a72d2436a4ad196961b52354cb410d512b265a386a8958f2d143544ac596861aa2349cb3f0d252b0e59c8692957f2cdc349449795aa125a55ecad1092d2aee569849688732b2421c4ab3958e10e2513cac5087128965618438882b2afc20a4a219576105250dcabd08290fe655983f88193289c0644a15944a0322026ca210099008e50d802293f72854011400793f6001a703c3fd0156381a7a8c33906a13b96685810b190e3b5a588cb1118f9111e68784469c7326cc772451593661452220c00d08811e7e006879e97d321d45f44b3585b22cd229bc2cf0a6d34361678d0c917f033c45f4c698e1231a2605c9d5181536de3c48db6865b0cb471c4d7193aa35c23eac9b10fa927d616489f498cb31940b44f2b859e3caa73ec0c11cf93b6e76d8ed69ceb0b4c73a4f4f81f23652539c2d114e5394e1ff8e5298ff137c63f4c2785aa309a642c467190930864e88c209c3f27746ae4d8593ba0282192cd850649374e1f28dd2981319e46044dd793b2346a373ce1f1bad099637382649e9b14041de4f4b9a1604346434f49813a163a7a3c175001d38260888e089e8b128c1414f438eca1a5a7a0ca1112613cfe280817b0f893cf66998283037a09340074f3b837e34ca79cc171001d3cde00285849e6b17843294f3391d224aa798cb150bb53cbe2ab869692ef251c4bb4e118566384410d4f2d8f8a03541ba4f2b83ae1e041504f29861e0d3a793c5af125e086c2b788ff03a21ba2792c43b050634cc24d841908013c8e3848eea9e4301940c54f1f88f214ea78ec6d90b7d388e2de8e23045529f623c8db294d316f411581c10ad929761618f150f7208e411b8b6116d62f7c5798a6914fa297478dc273054208047834f1984ae0a0278bcc310fb53c56137829f1a26299a5f4c541039606cc3034ab589de26cc16187b9156a2d7c480889d17d62fa2789c1a104e53c462ba85ae9e1f181c6fd85b09e1b0b3c4e38f0b8f0a237a784c27d0ece0732783c2c3043608740ea81d3034606842254d778c0635dc3034f058a7e16c2781c9b312de25c449b8935165224bc5e58af314ba0acc10d81d5142726cc5094ecd8a763b346df4d75920a24ba5f4cbe91335324e5b98119021a319c5eecc8703352dce0ce819902be321a5b3c21d1926266255ac9b305861c243c3874d0f722d845b58b5f16ce2f7c5798beb16d22f7452e8ac916922f244b8896f11ca239c49b8935014e37443f181d716da2dcc36a8bcd172e2e1455a8d7508b213b4159892f08720cf42d088389e03350c2a58cce94972edc5254eff853e08d413e4efd97f2)) (q (ReplayFast.packedGroup 6 0x2c1453042f18cf23072082c2f10cf2307c52e82f11f0e19e408280e1023a046408f8eb718ce3efc2b58a910f2a12e44df82c709c2119c2978aeb0e161b4c6988ae918723ed44c78fbc8ad719e452e8e2e820b3e1c4df84e114ba0bc433c8e71058e3c6c3ca8b7308ce1c2c2b58a91097a14bc5748ae715d62bbc61c8d13193234c43698fb3020a0a7c1508fcb1591041609a81510296065c53d89ff00ca28ac10e8105034a263c1c74ac9853e0a8411d82370472074c0ea8a0b1e0e28443498201159115ae33c82f114ba2dcc38584671f0e3c6c3ca8e71058e26fc27084b90a5e2b9c5758aef1a26325464c8d310da63ecc5488fb510ca21dc2b5829f05423f247e5c23b046e08e40ea8f0714221694498456b8f2a0b1c4df84e1026a05440a5819714f6311c032856b113631227e4c70b08ce0b1c4df84e1053e0a8411d823903aa35ec50881a515931d4c5644fb58f2a0b1c4df84e108ce1c2c2978ae915ce2bac6488d1319321b4c1c28fc10d263ed47e3c14b1f8b08dc14f4f1b94ba19e40b681989ce319e43af8f8b192606740cc82ad0056349252ec2f10cf2297460fc9eb1a35302678a8239046e2ba45738aeb1872344c64c8f1a94bb0bc433c8a5d058e0b3408e875f033a066464380d70c2d29767d88c1f05e23e1c33c83c518122a4452e819d0332321c04c80d701aa3f1430a4a5d937e119c0aa879509de12f42978ae71a2634ec52e4c098cf21d7c0ce8c091ce202647e2cb8b18f13f0e15985a1166d3f063a08e28983f0f1408f8c1e9f7f02240cd4fbd90ca21dc6bd81a50ea609ca6bdcb3d1ba235ec6244fb992622ca44974c1f8cf2307c46d4fb588ce3ecc505806f1c213ece0d0807b04390e16473875312e10bc67d98679070a043475b82f102ca2f743838fb500760474164811f01c23e1c3c389bd11be2d845b18c390da63ee46794fbb91e2155457e8bae9f730b243a684c504de09cc11d8fb7846e31ba369c1d70ae2240c56a42f19f6a0e1475b803b023a047c7c388a102aa13bc1648787137a1c143de8b6b16ca2d7c5b18d551a8a325414f82a10c7218dc4cd8999047608e411b86d30ae621244828f770bb62c545258b5715860fe40f482f1034a23ac23084bf14353ed67d983851d6e00ec08e811f021a046407086791a5e2f743828e2f156b3e1c33c8cf309de26f416487870e9a131455a87b910ca21dc5b08b5f18723254139826f0342069411b8a0b016622743f14fb3870a04741648eb7023e3e1c3c384e1138612e47d987050f7a2dac661852f07ae113c2338ef69f670e147d8c3c5023d3ebe4cc856b126a37927d6c4611f53068c10e456b933626640598905127206942b58d68870b19e41c281988ad7118410e43859f0e19e409a83850ad626f43828faf1f5a3ea27d7c2cf1cce3e927d6c7871a2a1ef27d4c15f1f52319a7d5cd0f06a13ea633c83911b1e34b401b8f918bd2185268acb6b16ca2d7c6aa8d4514bb325468a456b870a19e46978b7d03390e167c3867914ba0e14167819d16e63e9404a80d70c2a185c359856b0fce1f941ca88da9dff00240058180870b3e4452e8f870cf233cc3c38135137a1c143de8b6b1aaa2d946a28b5f192a34540af8fa518ce2d8c6988385098a06747d480271dfd0e163c38135137a1c143de8b6b1aaa2d946a28b5f192a3454633801102be3e945b18d3116c232441c28fa982be04d40ce8f8b005620dc2348615125e171c4c68636870b0da46aa8705137a1e1c14f82a11e56074c0ea8fa90e9a08ec11c8e6f070a284a7d4c19d1f563e2a68ac8a109de18e431b8999053e15cc2ba85c7018a1cbc42486150c2e176c7bb86b3162a00445ab87ed0ad5297633c8fa919e619e40b08fa5059e34bc008816d02ce04d47c38d1509de1e1c4db87050f722dac6aa82a1053e2d8c69883691e56075452e819d17d63eae032883708d2087466f893094bb13bc3c389b70f722dac6aa82a103aa074c795829f098a2ad411c823b1cde0e165088461034610541c28a5c9a2b19e439a8d1503393ea61e2816c9f4f27c468d4fa5990e0672794caaf1e513e8e05a80069f431e843eb4f99960e2eea7c4c0dd07213e1e7c4811f1f0e3e6445b8c130796306a7cfc5711f3b134c26c8d4b177a243a7cdc9df1a353e6633c88da9f2f028c0ce4f9598c2236a7c9c84512dd3e4633c83d7078a3e2a7c7c8b711b53e36472842c9f1706740cc815f19793e267c3867911b60f1445b4f878cf23e164f08d1a9f0708ac23a81ce9f0314146df4f7f93c60282767c2fd1d9d3df634a86ad0f621f4a7bdcb19152d3de627a838a9b37311c7bb8c49126e366a7bbca0b1636176a4cecab7189224142768935133915fe5ab857f13fd3dd628188c30f893dce040870b1ed53dc63e28f6f8bda0eda7b6c05900ae11327b5c8310b6100ae027802a9ed30edc1de881d11913d9e42c85e89ecb22344438c489ec727744be89790a6a251427f88f50fd53d864a389789ebf27747aec5030a693d6e52b89929caf24c449384591cad3d6632d85590c213d5e23c8ef69eab002400681289ea7002400681290cc2059c045819a9d6f0464086800e918305e419387c49177230445d87ea9cdf0b3c3dc8b6b1aaa360614f82a1046e08e469cc1d5089534be0b38161001d2e564538b5717292eae4e087870f752e8e35185548c87) (ReplayFast.packedGroup 6 0x3fdc0a38501198e2dda7fbcd6f020a020446d8feb04b2113c2988c3f0602086c1c6849f1feb07440564feb91b63f2412c805306020d327f1c7af1eaa3e1418284791fae3f8c0328fe71fb711e44de80e1024e04945c68fdb03f207b45b08c73046230e40cf86b104d6073c38d823505fa1b5c1a8805905713f8e18287af1fae11e47aa8f85020a3f8c7f3cc9f1d6533b60c5826f026a33b27f1c479137a03840938113171a3f6c0fc8d6303da2d845b58c73046230e46c5819f0d62062c135871b026a08d436b82b89eab04141e387af060a3d541728fe29eab1ebc08283c7060a3d540408fe29eab3d5408287af1f0a26f409187050f7e2d7c64a8b6508a22dac6c5836916c2324461c83c71a36279c1828ff501ea1314137827303163f9c0d08feb11b53fd608283c70a023f8c7f9cfed0a653fc64748fef927224d46204fed889e30fc10e824f1fd3067c13e4f55820a1ebc7c289bd02461c143df8b611872346c4f3830501c23d54032808108f22e1c2628273033e08cc63986dd0e361aac356861101a204a6094802f06a93f966238cdb189223a4208887716913d5607081050f5e3e144de81230e0a1efc5b58d8b06d22d8461c83c71a36279c1828501031604d47f28f55098a09bc11a8fe91fcd3fae05f84c5137a1c1444088b9180e1e0c70d81410fda3ebc4ff8c47091e297c624824b10ca28aa7f4c8dd08da14ca7f3c235026a1ebc08283c71f0a0c1428082bd015a07c446d8ccb11713f9618287af020a0f1c2808705170e38240888d03064e30f41db8375049e14cc666c0ad089e33327f1c4791fa93f8645c8f3e9fbf1f9c3f283949a2b185430b86b317152e1e23c8e0903da023c6398231170e1ac468a86d70e353f76358871a9fb71c1477d87bd0e9a1dd43c18e0902ee34527ecc21d08b207ac10a4d1588f2023c0f68d1518e53f5e4f38d6e9fab14042994fd393c202823d7c10507c61eba72ac4510b5d38a657d838e8f5f041418287af17be049c0898b8d07a2346c193817511b622dc60389f1060202ac1a78a8f00a20e2c72a4d1584ea0ae2681c32702ea1f125efc3dd02091ebe08283dd11b604141e885648a9335a454082f8860b1c1408282d31c523e144de87871dd62d845b58b6516be2d8c61c8d8b08a232546988123060a345441b8083079a16c42d7856f1fa603840938b8d031600ec09a8145026e340c45c89e70ca6195c2e387af0d823f542a480210a8e09ac5ef828d157e02cc580880f0b093f56003869d16022bd42c287dd12022e8c4934fd39a2a20dc08287051c523e147758b6508a2020c2d8853d079a35143c386150b8e236c4408e3711713f460038a889f9f20b44988e1398922bf45d14d15860a1c140828e291f0a3bac5b58d8b05a634547e680e1171a236c45c81451c263d5a7e6c56511b5345618281050e0a38a47c28eeb16be32545b58d8b1aaa1e1c4de82d3028613bc73a82a11a2a03840938b8d031608dc01d808100ee29ec52688db1102266c482890303d134563828e291f0a04140a183051dd61e1c4de82d31a2a236c60d8258860b041409187051c523e147758b5f192a2d946a28b6b1b162d846488c390f0e26f416983049f9715c46cb499d90ee0e12182c10507b20f1c68d89e711b6220445c8c07187a051431c86370fda15c42ba85730b8e3f340c58065010201dc7e584791eae18541aa83531c1200bc1828d0f098a04a4200898f04e602d42428a7b188e26740d8838e9f9b0394078837d0702366c424896e9f97019404084790c893f2646d835506020962714c1050e0a27547148d1716d62d945af8d551a8a32547e483d111b613843c389d5110222e46038da91332051431b87ed184e1cbc4248b57092a2f4c4a04fc9820a38a44f88d1c9c5304141e88f8e8cf31b3c48741058cf204147148fbf937202346478eb718220662178c58b05e13d2e2808dbe9c5319e47a58e29183d3ef60f583231f6b2a2c5264fb18f061ef207dc0fb1e253e1e1aa82ff18213d2e08286791c5226e47a581690a020664086811f1d6e014c02887c5076e02b461e8f83893e0dd27a5c679020a3e1c4de8f4b023e19e408289b91f0e26f47a5810d078632f27a5c9b91e961c1c28f8199055a04d40b5802b0f06228430a8d250b8e1cd431b8d3d0f6938a6714811f07ae04140868679197a26e27a5cf4b13711d1e0d2874704e538a633c81051c5205a40cc4e29820a19e41e5851e94571ce471441819272265a082c6790302307c082867914562dc47c14f97913636a27c1c679020a2b24515cfb114553c6e697819a970724e44cc41818cf204140c08b8316e3046475b8c6716e139c646d8c3d0b1d2e0e33c810503022b260ce8199156b323c6334181820a19e40c0811d0232043475b808d15922ad45ee805b00ae2e0c38b8b679f0608c255acac903023adc01d811d023e03843848ab495933ec40c042f1971209620c0c1050cf23e5c0c08f87020a28ac17881550cf233cc38482c909de26f43c3874d0f722dac6aa8369053e08e411b819d00ca02942348f0683033e1c0828a2b05e222840aa84ef137a1e1c33c819d0332019404680a50146060423482cf0e12346c05a80d713ce185c39a8f430f721b045b58b5f1aaa0da464a829f19f22d9a515c1050cf228aa52eca5117b128ae0ce86d3879602922b5c2490b06))))) (q (q (q (ReplayFast.packedGroup 6 0x271c38281230f7e2dac1b480e5060a23340938fbd1fe52ffe0c581350a023aec46b83bd06ca02c45ff4b87820a271c38281230f7e2d7c64a8b651a8a2dac6c5836901ca0c144668147079a062c0708c9f1cf23f647f38ff301de038c5c385750c7222044508ffd93c223625c3cc9f1cf23fcc0828147170e27846c78ffb860233625c3ca7b1f5a228431c86370ae22e1c396899909d613946b44fd9820a0f3407289c70e0a048c3df8b6b1b160c1446681470316038464f8e7920092e1e5058a7b0d2629340d28fd896f32e1c5bc4d2181c200440778e511f7a3484007486593c23422094c0e11d61039608283dd060a2334382810501ca03d416f81290f0a051443280811fcb062c6628b6519db048c3db4865820a0c144668129028a039416f80f5198e33b4035807710ca279c74c499d9336265c44a894090cb1e1438289c7098a1d346348b6116ca2d8c61c8c911a8a09cc137898f046e219431c8633108e3dda432ca0b098a16742d085730ae22674349886507093d561198c730dba07f2676c14505be1c140c58cc516ca3bac4f08e9891971f947354129820a0f640828305119a039407a8ffd198e140408280e505be03d40948305119a1c147fb89c7098a1d346348b6116ca2d8c61c8a9b19223514139826f033e08d46768065010601ac03b84791eaa31cc119878303e21c6c1aa86990d561ab41758ccb0c320af42e388cb026a18dc319883b113616742d08571133a08f40618b3d070e21dc6244ced81ca3fdc262874d020a03d416f870518d22d8461c826f046a2dac6c58cc70a020c14466818b07b233b409a847903e20af46658f5498d3271c61740e58252041407282d305ca331c7fd47af8a6609f412780b0884306f469940f191d21eba072c10507b2331c07289bd138e31a2072c105202602046638fe5060a23340a2878502521c1446f8b6116d62d945b18123192235541b48d8b08a234c40c58e1b01ca03c429b837d0702074c5058aff202a1084808897113ee239c4728555196d10863b48e5312fa25e42108535089e30fc10e84a3033e09fa210c4cf09ea0a7c2008235084209fa80ac9e12022279a809ccc7020a0c144668fe5028a1e1438284791d3226c44f089e70f7a2dac6aa901100ca0d4c6878533099e13d471fc2a11c7e1002808c7850e0a1ef45b2845116d6362c5b08c91028a062c70d812306fa0e04078897112de239c4728935014e31242b88afd1a993f9608283d91fc9403e4d88dbea00b1e0c7f6c9e11b7d3f9e23c85329fcb041418288cd02523f5c4e38705078e1ecc4f087830f7a2dac1b48fd508f202047f64129820a0f740944e958f7a1efc3c1874d13b23f9a094c0e1060a2334082812901020b946638e951fca279c8028145031633145b28f232013140c6df5005820a0f640828305119a03840948e951ffb3f947eb4fe78f0634227f2c2e501021c144e384c50e9a3bec5b08b6b16ca30e46488d8b08a21d1c13780fb0316386c0a0813b14162bfc6a685710d261cc44b6896f11ca21943f14e95998e041409482e501020c1407088cd1c120f646908145031633145b28f231e1a31a62818c689a4314046818b8791ae1eca094c10507b204a2306c50103da3ff2094ccc7060a183407088cd0e0a041423c8b8705a61e140a28d2102523a545b08b6b16ca2d7c61c8a9b1aaa362c6a28c950316048c03580771fca394c29a89791ebe133c27a8933137a0a7c2008997046e08e4201890508953f96082807700d6019418288cd0f0a0b4c07084c5131e09bc11b8fe711b1267662384c5189226747f24fe7919a04144408e3706aa3ddc175886510960e1a74ac2d30f6e3bac3a68f5e82530b4c23c80e11362235c4f387bd025213143a68b6116d6032c0678c391aaa362c1de82730316133c63a82a09a4311e477b8e08970f11e46638305020a2e1c74a850111ae04a406580cf077904a66b18128998f0f1c08247af88be24c2182c105060a1ebc66380831fce3484805900520120b941e68fbd8a0211a441b87051b1e36fc1c8853305d627841b284170f0610043de842516d62d945b18c9706d211446988343043616bc70d8bc500963ef2804c7af198e3f9c690830520123ac2806c6151c8e17a2805c9b11a3540261e68104a00f133c2994d219fce1ebc0828cc7010620dc182870501c2049c0898125171a0b7c01d83cd200a2d9c2349007189622dc60389bd0f061fb43de8b6b16ca0da46c58451043a3ecc0c585b10d4a04ec690500788d20b7c04188370e0a26c44f089e70f061ef45b58b6516c60da46c584511a623ecc0c5882d0d8604ec5004b6782ea140475d81ed015a278415f861d04aa1a5436b838b00a62d9a802c105198e0f347174ffb8a023fec802817502de3ab40075005815a07c47a18282a00707b400750018f4a1a5a7ffc1f1057d3ff60ba80ad1ff7093c7fcc0b10a653fde4f38eba9fcf331c1ec81049eab27842828534998f1ebc18281051eaa331c1728fe385be11e40938fe69a2b171c30a4cc7820a1ebc7aa8f85137a1c141828fe3198e048c3df8b651a8a2dac1b48c9f1cf202047fb844f187e086c6fc83911b1e0dac24f81d1001e0aec05688db0eea04d40bb88810c6e171c68a4ff7860a1ebc7aa8f85137a1c147f18fe7198f2e34070810501023f5c0fc87bf16d60da46c5818b026a) (q (ReplayFast.packedGroup 6 0x1cc38e86c10ede160c30b8b0101c2001c2ea80c5179e2afa7accb090b053a8e3c188a1028e26dc3dd8b651a8a18dc2e38b6b1b16062c0708b7e85e30efc75140918036331c33888db04b2156408280910bc219042df83cd17ed024612c85590ce23d6430a8b8d0b160bc404885bb141e1aac7709018961f06841358b0f0439406630a8d2b0b162e3280bc4ef133540566f2901303c635a2809cde5014e35a4808c905132d401650c8bf29fc73794624838f0486311a7edc8e918813f466708a3d03713ace4b68985124d21de472887712e1089e04e8111049a09f40df82271d65089611282230b890246338809105e13ea62758d688f4b1e941c94e9597ee19042df46e98ab23d6469286e90bc22fda725ca8f1a4533b609a8145151e1f12659cd8f10023e424cece091e79117622e8fa8919b2334717450b951e05bc1de4305857a02b40f88cca81cb06fc13e401b820a006c1f18ced0a16006c4ea810501ca0c1446687051d2a020403580771c96041417487850f7a2d7c64a8b6b1aaa330c5b08c39028a01942888643064e03840918fb5071a0bf465984e114e6309c11d8237047227fc6238bd31f7a12f425a8ab7086e26727deceb104e53ed61c4834e9d6314bc150844f18e9392e72385110c860c9c0ba8e4a9d2b142c00d89d5020a0ba40728305119a1c1474a8785028a1ef45b58d8b031603843214e9599da142c00d80e5060a2334382810505d2275474a8b6b1b160da45b08c391c8e1444321803b064e05d4070818b0276048c725846704363eb40e88eb1043a068425484bd188e02ac55b8a8f084a3b3e1c584009d6309bc11a8b5d099e02b2725cd631c070d3c71a8389151e0eda676c01b020a0f8c07281270a16190a5bcc007188e292455b81e91272244e4818996834f00840d385ab0ae2300a321c3911b1e1444696836505fa0c040c645119bf2391c007450b803604a61e88104820f142c288840080370394082801b0102020c08382d31fc5041e082801b0102020c23c806501ca04a4321810701c222fe6fc8e470722003c1b289128c87279c6fc8e530a6a391c00784f5064e100417e8350820f0394082801b010604a4321807700d60c144668705020e1d346348785028a2d845b583ed187235545528007046e0a7c137829b086212c42618ab08c87049c69a4129820a006c0408083025211e47014129820a0394091801b0102020c23c807700ca0c1446689c71df62dac5b28b5f143a35546a28c95020e1e140948643117d27f64748cfe917f278476783548c872de411b8e74825311e408281271d4a1d8c2998c9f13c224047da4107820a006c040808300ca039475d89e11fb6041a00dc0e5020a006c16982e505be049c75883cd020f327c23c8eb28037039418288cd0e0a04140948785028a006c4f3810716d6362c0c580e10722363c3218d2d06ca36fc28184fb1ad6107c2004643820a0c144668129028a1c1407287850036041c5b58d8b031603841b48d5513ce27f429b81d30c8603bc7d68e4b1b01190e6c7839113ce1da445f864293fb3a94082410799da041200dc105060a233409481450f0a039438289c70f7a048c5b08b6b16ca2d7c5b18c911aaa0da46c58d4508a234c40c58e1b0036041c29b8cf903a6075c071883708d216c410e882d1262007412d86a517462bd44fe869d198219e405e89371671038e07083ed154a34d407780e3000d34d664f8b8f9ca2363c4a483910602003c43fcd2d06ca06362208400820f233470d8105028a063441b85af0b6215c42ba801d020e038c00389ff14f629245da8b8f1a420a6c11d825f071e0e14473854510fe25b449a842c9a4307a422b8437125d041e0708107072202e41b2829f0162401a0c6c0e11c360fb4552818d01de038c00385750b5e18e4319882b108e2d1a0c6c4791ca20e442998d63074e0d4a00dc105060a233409481450f0a1c144e387bd16d6362c0c580e116be32545b284511a8a0da46aa8b63024603941e68c9f1a4214dc0e9818d003603bc5bc8fd28037006c083418d828a02f405c8e37073a0a7a083cd35020d006e00d801d043a16c46e38cb7158a113c48d8fb50a6a2784450818c9f6b133c27f8d4d9142266a690c105060a233409481450f0a1c144e387bd16d6362c0c580e101ca0f345b284511c362d7c64a8d55143a1d8a5c3cde90c7119e649786790b5d2de60a28785114239d4277823b1c6e18e44cc8575126a3dda3b1c479028a3a941c8853313c20d5c26788a10542266c1d28047120610dc1908fb503d11b0e7e88322825304a407286c301c20e446c787631403279c7a54763820a0f344f38e07060239e429a8c3f094225e44ba876311f91b0e09489e71e9604a44f38305119a1c140828123028e062c6628b650f6e1e0c7c0412981ca0c144668705020a271c09187bf16c22d945b18c9108a234c45c38a0101c204a46908fbd01c62de441b84690b5e20b42ba86c296f314044668e1b07da2de45528aad02ea05bc57b8007001e15d417f85af1a9a2b0441588e7070a25b441f87e29fb3113c2994f6f927225b25ffc00f1ac60bfc1aa4a01970e04144e3870502461efc5b18d3116ca11445b58d8b06d2039418288cd031604d40a0813b17fe3ef47b7883708d220b47d986c394021b0a7b7c50116f22e341938f6f1a053ef65c38501020a) (ReplayFast.packedGroup 6 0x22544cc4e718de62eda6acc8e70dfe24c23cdc901169519d62b889030c72266c5988bf28c8702cc44e8c488553187436b82be825322747f1409191ce1aa200dc01b0cea024468d41058e320efc2e14091820a024400d89eb07a204a4321810500360f8c4f54129820a006c4f582a913be2794048867501c2049c0898b8d0f3604a47d488db13620b4425e83e3028a1e542708881180e1fb45b384670e1640642978d4f0d3e30225b3cd63064e2336180834e8f3704141548fa9028a006c4ef8795025227ac4f28091024e12f407082d109c226c433a88db1102301c3f685591ce21bac38c84670a5e353c3a98c0885532d9c09482a90122049c00d86751a4a233430b88db1a4e301c4008c7906ce17a2154c129003627ac04881051ab2006c4f589e502522d9c154810513be26c4048867501c2044c5c681750f363ea41f18327115a236c4408c070fda19c4180834f00a23a2c80688030a7a406426782c10716095280cc70b010212f423382e30a5e2b9c5758aed192a32646a98cc51c3616ac0c5862b1f5d40366ef88fa9f5304a44664ef9887611f2738c091171a044c00d86751ce201542dd479b825202440898b67003619d477c87d30f361a5c04c8e709df3006c6184b6780360414048875f0eae1f0c0948b6713d635661f1864296cf2e340fb8fa890870d9412a4611926a210c4b745638ab216ea154c01b012219d4094900d0ac6049c5fc8b670fa602640e0822b055209fa2b1c01b0252024480686750c22349477c8d5916ce158c6d14d598e2a2e2c6c74611803604a4048900d1ab219d40898b8d03da40643e38b67013208ac0e386bb151e18442f48d2d187a02a280cc091171a07b40948fa8a01b1d7c3ab87c303e23ea41c8836706ca095415c83ad05753ea60898b8d02ea0afc15c850704a93be638c855716cd04a600d812913d519c62b186709ab319d46ac4ea3941607646a54e27925e24c44c588e711ca404a631c82b18c538864b58917132538561a78355087a0ce26accbf91ab132ce49a896e97bf24dc392896e972327fc66b83f896cf3a2c3e94711926a2662338cd250c2203442f4409197be006c33a8c1e80bf1c643ed401b80be024445b801b1c290cae0bd8e26844f33040ed869c8123041402f801b0ce2346c1e889e080bf006c33880911a36089c02f89e71362041419588db0f0622046038c3d0ab22e4446f8b651a8a2d9c1ee900d02261c425c8c01b0122089c02f867111b6301c2ac8d1b020a279c5c8809d07ba391a113c01b0ce2024408282e905be0b9416988db0ce2301c2ac82268e230f8c5fb40a9877a01641dc405f80be0cac3c18105003619c40488d1b13e226c446d8881180e30f43f685590e22237c5b08b6b16ca2d7c61c83691b16351464a8b671d4602a4710812719653886338878316ce1c243a68e209d4719c47e6811317ed38860328fad0ce211a410e821b03420694059843101523e440708b8d198e00ec09d8a7b1ad212c4700c48f04dd02a6005800d01512d9e2df85c50ade1b64318871d0b8e1aac308471180361c44723809c8e23006c33888db180e15644598881020a346c4d88e210b7e17143de87111c02165c1138009001a2d9a68ac55b179f05e477c4111899e14c415081d10461017e00d867111b60cac3c1801b0ce2024468d89b1180e156402f87bb0f7a237c39a8e210c223494068809c80bf006c0488c070ab219c44408bcf06561e0c0828b651a8a380402f813502ea18dc7048d1480bf006c33880911a3627c41958bcf180e15640828783110238041ec80910a02006c60385590ce230f402f86150bd2253406e80db094a2db202fc01b0122301c2ac86711c1204440498e710b7e1b6402f861c9c032d946a28b6b1b16051471b85c70c2a03846634227844e2e425e7c32b020a006c33880911a3627c44d888db0e9a13143c187bb16c2324443b80f5187209bc1398b5f192a2d946a28b6b1b1619c44408c07116615646638135028a380407d8747034602cc2478bce9c0314043a680f5098a1eec5b08c3904de08d405681ed07b225fa663c18b0c7201947774bcf828a050409d8a7b14c235a4125890514fb24dc4c9497f877e17142df87110b2d23e65338d1305350cae46680918122041400d867107a233ca0bfc2b9057e126c12a4091998e006c33888db12fe214c082817f05be006c3388091114204140a38783198e048c4db87bb16ca351431c856f1a3625fc69388db10a6380403285bf0ab6155c29e85c31b9e010431b8b5f192a2d8461c8b6313e220ec53e807f00e61c74360876f0c2e03845c68ea306220cac1c682fd0802121447c80c50e5e3dda47cc041114209ac5e7820d0346080447c89370baa266453d8fa891f323e466784eb144d3a8e45081470f0626dc3dd8b651a8a18e42b78dcf16c634c475183531202202c75cc44f125d29f666383910036331c0828113171a0f34178847914fa017417e81cf18e538060a38783136e1eec5b58d8b1c0125fe0488cc7003619c446d8d1b020a048c1ca8805103620744f8897f05a60b9416f82271d7125fe4f888a1028e1e0c4db87bb16ca351431b85c71d46049c30a85570ab60f341c882f1193e073480c835312fe2fda80cc09b187d3a8e3c188a1028e26dc3dd8b651a8a18dc31c8ea30b8e01940208dcf0b7e170c29e85570e2e))) (q (ReplayFast.packedGroup 6 0xc2c2008331001d18ee69687eb06ce0d9401287710a020eac31d840111ea363c185800f03ea0f9c0cc8dbf057e2774464863e91eb14cc21f80ad07ce095408d463b8fd623d41848d8f07ce045c00782790a6636fc22780b1136227a44ee88c90c76021403f86671db518ee3848b6f05b60f9c08f819b0e9618ec3338efb00c62dac0e8836904352dbe1f3811a84f301440568dbf13ba254412a827912f500963b8850116de009428083b71e9a343c1948327001e09ec3f5884f1b8a357a13dc3010719009617f838d0a020bfc6c780251cee343c774802d06ca34b41d584010fd623d413d4e779cba0eda3b8c17502de003c3b88e769dd30ca41a74e7785fe363c1c6802507523972688c8311b651dc61f381688ec727a46df427b9c9630fc241427783a630d2110c703037505c63b181710e0a006c4d8873513ce32a43b8822105ca020477d8b6116d62d9462a83691b1635142288e2f0f06332c70d827b1a22051413b818b01c23f32688c78301020b9438285010a66113c10d81d10c3a194409a8277187d09ee43d80f90316050474d422182e2006c4f38ca9060a1dc43b1870513621cd468887830f6a2dac5b28d8b1a8a11447748e5119960884169814504f609de41b80831bde16bc70d818b0a86150429f85751b9a039c6238895189108862808e7704ee0882774c7050e6a1e0c3da8b631a622d946a28b6b1b162d8462a887b01f2181c30185410a7e172c2e48dd11b123f5416981450316383c035889b1d3536262278479106e24ba688c7631c5d09ee23c8fcd04f63622534c18b1dd216ba3b1c3d102e21c1400d89b10e6a1d8c17280811df62dac5b28d8b1a8a11445348783028e228431b86391c36062c2e585cd0be215d40798dc7186929a639a89b1003605c43b182e51df62d942288b6b1b160da46aa80810e0a29a43c3814309de343473a82a103163cac12d81d301e6039c10e8a7b141611845848d69199b34446804a698e6a26c400d817113ce1dc41e38763079a0b9477d8b6b1b160da4040870511b6006c4558259060236441c68d8f0316033c72f8279026a0ddc7f584f719991d8e00d89e70ee20f1c0b88ca9060a1c144d8873514d21e0c0a388a10f6a2dac5b28b5f143a35546a28451192a18dc31c85c90b9a15c42b9857518da37bc23c85331cee0b4c08887631cff023c72f4e7784ee41826f7c837010616c2534c3c702e2236c00d89e70ee232a4182870513621cd444088ab04b21fb453482d30f0e050c2778d1716c22dac5af8d551b16325473a82a10166074429f8091033e096c790822a94d309dc830853101620884800894d0d6a1acc35b84a510060e2413e42218576412411087ae92e737bc1a643058d561c6a0b8c01b02e20c144f8897307ba236c6038e771ca20f8c1808bf714d139de1f18301071a363c4018367006204aa534c38d12ff0eac1a74645805e04aa182c1710036279c65483050c9638bc46d88b3206e39fa182c01b13ce1dc465481711362191471787831ca2027439a88db110222cc603830505a605143dd8b651a8a18e42b785bf10020e341b283af1ff119160b88e2f11b622cc61e83d908f20efc7ab864512fd0c1638b850104ee39fc1828561066705bc7a3417187a2006c39a89b113ce1dc40b8856b1142051c3c18ca9078e236c7ef833305ca192c46f8b651a8a18e42b78e770d6616ea2b5c8a1028e1e0c16984ef0f762dac5b28b5f1aaa351464a8a39053e38dc31c8b8313361b4402485c90b9a24042b543338ee21c5c13b90610a6211e419983051cbe048450781ed00b629a20b8c17111b541862998e79037e09f40878d889acb1ed46b2882ca0bf239c59e41718036279c3b889b10e6a220412c87ed02e20b4c3c3814309de1eec5b58b5f143a35546c58c95053e0a844cc80b313362e0c49a89370d1a24044828b57168e297c5248a890492001407380c303d2062c1d2807f064105c63b88ca902e2192c1e383cd0602363c72f905d8b16024c2e1464b8d561c720b8c7710c960f1c82e817702e2397c6c7830b001d417638b8277057a0ae473c81ed037e1ebe72f827c8c97400432587170aba16ea13bc27904ee093c3d780b1054e3682077c0ef1e25416e53287e281d303a411b826e8e273a343eb87131d15416602b800e9e7305dc79c50578e822dfe3c68b7e9f3316147cc890ea0ab2d1447850538d4e104c6a050518042336a827c1a114f541366a0823d19b5412e4e38efaa09307b415d504791ce10b2822c6e50dba16ea821c89f1bc93c7678e85c48dc3364c37089a6a083129c55b4d5f9abe1002607c08d181d40fe0f58de3149206a40034d15963231225b4c6151a2a2da281ec179001d395672a8b64a07707441154b7f926e08ec5a14b6996fe2da281cc5e10c2a40de35986969e6b05cc79a503580ca06526e7c7090146373a819c1f7057d40c64808de4a05f24e449b88e09e9324dc4cb4b8389ca2e0a78bc7171e911bd62b886f50b5d275e11c84e3053d1e6678b89d70f321d5a57bc901120a0c8a2aacaf70aa940b66f28bb8a05708dc7bb502980ee311a813c8e512d540964d980b31332266c6d48753127224143f182730362352a811c1f700c5408669888e31261407e498892b104a243a80ec2a103a6360280dc21b042a101c0d08d4b156e1a4c2be8c46a0331e9c34b4fa9926a) (q (ReplayFast.packedGroup 6 0x19fc3368c6302aa1f8c14f863714ca17341244ecd8a76113c00d8b87134624b47668f05201e33be38280a30cfe0674677819aa01f26f43da8d6516be2d8c64a8d310166239c4984f05906e36e26f8c9a30a7623f421d844f099e006c5c389bd125a201c1fe840308ea11cc28e8709059e1ee45af8b63192a34c441688d9110222e451f8999196f24147f748fd887623f41fe841b0a3a37c46b548fd880213d424e897512f21ad447e87e70fca346c46c83950cd92e1e39a874912f214ec4be8dbf093a106c21d80b108fe30fa4d1c9e111b227846ae8c130fda3e1433688b702aa22044f08db90e0a24b4403801b059e268c5b58b6516c60da46a28451170e18dc6e685cd0b961d0c29f87e3141606a403d8ac5196e08724d1c2cf1e1a1edc3de8735201e268c4bc4e239a8a11447828dcc925b1e1c3c28f5713c236d2403c92d100e240483b4807925a41dc4968805137a201c3758705014619fc0cd819d19de0b246e78c95113a05b46338165005a00c47114dcf8cfe33cc5af801b0e921eea677c7050cfe372402d8dce900f26f400d880716be2efc6778eb98e921ed2677c9e70a7633bc75c4b7585921d2c3dc4807937a24b464a880713ce3a6444ec89d202d201e4de801b0e921ed464a89bd125a2d945b184511a622dd433690811336201c44e880f02da066c03285af0145420633684cf09de05b445c8b73077a033c5ee4b75992a34ec4de889b1336264c27684e7126e2dd44938a110af62b4c149863896eb1f843ee8827104a0c5463e908a925b1f843ee801b0e120b3c49689b113ce27843a487870f722d945af8b631a8a34c45ba889b2102209c4128315014a422e33f8639026a066a5bacc9512022dd44409017117124b649687851eae36d63368c4a925b24b400d8749211636e4167904b16ca11446a28cef0e1242344068813120e16a42d7806f1f0a36d4336508d925a006c3a4908b1b720b3c8258b6508a235145af8cef138e1c246b6844f1f0a19b42b98b871c3616a41048ad31b6a227c7ae4db58c7218c40a58db4a11733bc4e3801b0e920b3c38487870f722d7c5b18d31210e420664a89010f0e271c384889b147e264c27684e7126e285c2bd908099df20946dc492d859e1c248438785125a23fc4068901102620248458f631a36236433f88b7010a0554677508b8f0a25e439a87b716ca351431c81550a0622dc4d3492da10e1e141678709125a26f444d88df16be2d8c64a8d311336264c26789330a6a25d422788e3125524b64968d84a11328241354f63928e30fc29a89a311b124b68438785059e1c24402882708d235b44de892d0f6e1cd44be8f63083613fc6df492d859e421c3c2882708d235b44de870916c634c449688e312ea23644d18dbe9adb1c246b688dea10f19b468d508590ea218c3f1508390ea218c6f28d99071e08ec59c895d131d42060eb8ad2970f35145c344ad895a09ba833c26f20ce09ca5c3c57502a22e1a83fc13701ce062a83dc0f70eaa41ea83ecca9060941ee504826ea0f3139c55b507793c235722f7c9c70e0a1d2449c87830f6a2d845b28b5f1922114464a81cb12de25b42d885af1c36218c48c88e70bde15c46248997167a123c5a1427199c235a451e8a7b0b9a03ac2ff853f0b3a06e431980bf04e141d63368ec6a0e722845c18d6914f605342e68636a0e31e1c3c1866d20df05ac0cd506d86ae0e32834cc6702ca41a2835c11b032a341c6338165037a31cc7aa84450a6541a60e18f549b0f0fec2228d86881310242028970a0cf101c50450658de615c44818ad2a0c7003c12981eca0c307c434b504989c2137c0b44ed582163b52152c1ed054a003c08b8194a06f30e462a82730bfe14fc0dc500382d2341c056810b022e400a819c30b1b1d3fae2b886329fbf124c061844a9f63046c1414f8389ba055414f4f7b8f021bb43db4f578f0e1e1463047a78f4e40ca7a3c84b0bba3dec1b14f2993b23d82790c13714f51b864d386e1122939de4e08fb09b3f05bc0074d5f8e2e08ca60cc77505792dbe6bf82bc91ef06942a9450b87fe0ff4006816f06de142c71983b691eb27fc51646e98cb61ba2462ccc516ca237a3b8c6b511f918fe37281fa8663019c0398c46804b00941f082b18a021d8c01281690a6636fc4d889dd066230fc15880ad057e127c12883b71e9a32f419381950336003c08c80310c7e187415486830dbe1702158c46d08f230fc0b485010562127c128824f076e31ac65e82db064e06540fd800f023200c436e86e518321d2c2e083359062302a158c169057a237415b82b1001201441db8853033618fc46487e51e510cc61ed802484f303647c140258a021dc40128279076e3d3440e83310a6636fc21e89dd066e002402e8053057e066c31f8f690fce23dc1c6433187ce009213cc02507ce0cc43f288050a020d940128ff908d220cc69683670ee214cc6df89b113d2277438483350f8a2204462881b0f062dbc00788f70076363c070811f023623d416d874b0802237c20d8b6b16ca2d8c5d0827906d235146588d3100c6066c46a8bc503a21a0c4358d4304361f8c31c863100f203045054b6f822e2df40ca4335866a0c1c00781171b1d18ee0fd82be866314041b28ff91a5a0d9c01287710fd618ec3e283091b1e0cc41f38d9f02350cc6280843d0a650c261b383650612) (ReplayFast.packedGroup 6 0x24ac498896911b6240c48287f3130a40bc60382590122055412e829e892f324461c801b092e18145bf892b120a236c4408999016624e46a584c3036237c413985fb01212dfe4738adf0165125e648801b210a1f8c49a896911ce125c349890313262b7e44088da892f173c5bf43a380361d2c16489bd0cfe19b4754870516c22d945af8b63192232546988c63074642143f18b51126a172c44a86110912264c4b48b7f1206241450843a398c63254648860507462b7c24b8997120a403c6a584b112d9125e49c8981092d2b7e26188e91ae5181627684e71a96130c474896d130a24aa1d1c999133602cc49c89050a7e352c0d88090867b268c4de892d100e006c5c389e70e9233bc3da8b6116be2d8c64a8d310746133c298833d1c4e266449c8937126a18147dc8adf0cfe20ac41b80b30fc61a6429f8d4b0122067c0d58c7d18e608cc36e871a95bf006c49689a3137a2e1c4f3874919de1ed45af8c950746133c7138999126a181449c833d16d60da45b088071c46236c1678adf01661f8c6a581ab043a0244032853d0a7e06740cd85bf00b6372256fc01b137a1d2467787b516c634c45af8c9516ca35145b08c550fda318c416825921260294780819c8c0b0cf45c389e71346006c49689bd0e9233bc3da8b5f192a0e8c2678e27133224e456f8903126e284449a8b631a622d942288b6b1aaa2d846488c55100e246c80a8e23059e118472b83f91a96297c56c90850fc637c42a58b49098e02441c182030c0a0a7415080c1049140564cc89351272006c33f8f33205e352c766853f0fc6371c10680909e6732442038405039642540594ecd927240bc558853f159616c419f846a9c4f2b7c1d184cf003624b44d189bd170e279c3a48cef0f6a2d846488b5f192a26047138e3910f6046c6c78391009e19b44508e511a6a0eb42348c870329389e56f89a313020e8c267801b125a201c4de8b8713ce1d2467787b516c232445b18d3116be32545b2845116d6355462a8ecd1e66403c336908f1c460b3c7138863112e211c301816d01c20662713c91711ca26044818e27165231241228b0716860a7414f8c150182074c2a18c46a01f245c47288e71302240c64a88951b32389c594824516713cce440801b12d224c443d811b11b619fc3368837114234d2766c881080623a44b684c102360e4446d84990cda100445084fa95bf0cf41d184cf003624b44d189bd170e279c3a48cef0f6a2d8c6988b5f192a201c4cd89971102211449c8adf0fc6352c799833d13462e1c4f3892d003626f43a48cef0f6a2d7c64a83a3099e265c49c8807133621145b18d3111022b7c3f18d4b0a622d84648845f08c2102463e8e2310f619b4450906a95bf2394493882b1b750cf65c383a30a62133c00d892d134626f44f3874919de1ed45b18d3116be32545b58369193a201c21283f307ee24144cd833d1c4619fc33688a109ea10040df849708ae31f477b8f54892f32544cb899b108a24ac63188e720264054832433d859e11640ea892f1566086c1888065067a0d4a1d1c01b125a268c4de8b8713ce1d2467787b516be32545b58d550a66113c80782cf092e075448284ed08720a844cd8311026a0e8c44087c4892f403c00d892d100e268c4de8b8713ce1d2467787b516c23244299844f16c634c45af8c9516d62b7c0e58df110f6218c842811b1b1e0e441758357092e24e449b89551a9624ac51081ab1ba1125e4b688e91a96139c24b8997048a2ca256fd00f059e006c4968807134626f45c389e70e9233bc3da8b61192214cc2278b631a622d7c64a8b6508a22dac6aa908b0236363c1c88357009e19fc3368ecd16a22ab456f822d212e42344b18931106e0fc284bc939126e2564263892b081a374484ac53f012142364b488e91a96121424584e7187e0a7c4cc8085106e18b42d7422d926a218c1164b51a10a1f8c49a822d8b9622545a8404f833a066402780290459422e00d892d100e268c4de8b8713ce1d2467787b516c22d8c6988b5f192a2d946a28c55095e13046a5908b211a423c8498f01033a029464783c318cd424e0cd8199011a3722847cc1d1b9202340b3819aa11b24b440389a3137a2e1c4f3801b0e9233bc3da8b5f16c231546488b631a62422c43d8c9516ca3b343f1893512d2239c846908f09de424644b80b2a11f05b445c819b03321f140298dc8a11b172c44a860306f62d42845c01b10f619fc3368ecd0fc6172c49a8895169e0dec301500f803624b440389a3137a2e1c4f3874919de1ed45b08c910a66113c5b18d3118aa3274711867f0cda3b3405884791b12121441b8903120a35644988d99014e23a46a583f90fc6421456c88950c0637c45a9837b098d3b367ec8c629c4726f43a487b516be32545b284511a8a2d8462a8f05026a3b34780819d16e6019463e80a3114220dc7118ff18a8216c2780c1350e9226f40708dc9023600ec0b2887b1d3613bc45086030c0e28fc31c85c90b96240c7804f05833204245ee4ecd82c234bc08a8fa499df1c246774df1839625bc7f88970970f2e1c6df4db5937a2d845af8c91192a28ac4b88b2913352e1e26789a30a7610ec47e8df10802121427a8b87110222846da4b878a76113c00d8b87134626f449688071d9a11e438482cf0f722dac5b28b5f16c635546a28c951a62266449b89351a36)))) (q (q (ReplayFast.packedGroup 6 0x8ec2778b5f192a2d8462a88db0d0a2c44842890111392c4630386030a8214fc84885dc959b11e477b83ed001e3e8c552481d881211e42f7835505d60d4c1ca846b067a006c09a8143028a2c4445c8d0f05fa207469145ef80360cf4169874b08d61e1c1ca89b70f762dac6c58b611922315454d8c39081203dc0328d63031604d40a1814511722b345ba887b098a2c443018a2b04e625bc00f85ee96eb0d9c1c64b11828a050c169874b0f0e26dc3dd8b611922315454d8c3901ee12b443d84c50c0628ac5888386959b0bac1a38dab06ae0d9c43d84c5070d08be09e806b031507f643d84c51f82181c13989710a86414a030c40908f2006c1df82f106aa2b34030869716ea00dc01985c10dca08ba030c3bf0d2a018435d8e59045e01740fe4b758d2e2e1c11786e516ea17025c3c41d039d2dd6400856c80c317142e08665103e01842cb4acd88121c5a1b6c36d0949207627a8400872b006c19e82d30e9611ac3c389bd0f762dac6c589e7081211e407b88d91a3623f434283bf05e20d5440e8acd072a213c1d14acd876614d247ec8b904b2050c1e3818b060201941aa446b88120cf44f088fd159a11e45ba89e11bfe11aa5bac3c71a112c460638f46959b0cf41e6886495971e143dd44ad847212b247ec9e111fa268e63088d8925b104c13948fd91fa0cf400d86851f0923f64f08409067a006c07b874b05a6346c3328785028a1edc5b58d8b031601944f088d9116e0f1c1e6847908d522967ab8ffc88d723641aa830118251026204844f08d61e1c4f0853a88d7102419e801b01ee1d2c23588a50286113c1698533092e133c3dd8b6b1b1635540c5820905412296204833d003603dc3a582d3114a0844033820d00e61edc5b08c3904e609ac2028459141122962358409089e0cf400d80f70e960b4c29d849713ce1eec22c846116c22dac61c8d8b031604f445284c509620fb45548d68914b03bc83d45ef909239f2235c469081310244de840913620cf47e98dbf079a140a204c40908d617ba408c665189517be2f78409067a006c07b874b05a61eec5b58d8b0316201e0a18771828a1bc63328e2e8bdf102419e801b01ee1d2c169807f08d6125c7e987bb16d6355453885ef1cea09ac13787b30402279c14d829d098a04d40a284cf11722dda2f7c01b067a0b4c3a5840900fe11ac24b87bb16d629c45af8c9516ca35147e9807300ce03dc11b8239047629ec5ea85ef03aa0804144828b141209cc00d84c313ce26a446c8deb1102172c4a089988bdf08dc505823b00360b4c3a587bb16d60da42f78c6f0d261bf410b45ef846e311c5cc801b05a61d2c3dd8b5f192a2dac1b486f1042e068c5048d5509da24346c08a390872266c4cb8143102221144524497936226f4050446b8f0e117e3c286651f09115e69683bc88130cf400d84090e0e020407b874b05a6295452c8c99187233145b1907f03161edc7bd813d051e1dec637826a88131c1c19e8081003603dc3a582d3043a086c7d981a303aa074c50484091362279c77d8b6116d630e46c5845704dd1026383833d01020b4c10d81d303aa08740d18fb300361d2c204904b16c22dac61c8d8b20f6115e83f84b11e0d1026383808105a6086c0e9821d034606947d9874b1b7e14ec267840908ae26f43c38d171cde2d945b18143026e114469887b314f637bc41b8bad0a8223c4498445789fe140c20fc41708360e346c78975019e3992204c43b08120f64239440988020f1c27a43f180de3c1a1d1c97512f2107c3ff8770867b0cf44f389a31b7e14ec4f388fc867b24b44d1833d0592125c00d874b137a201c1d1844f16fe2dd45b08b6b18723554204845908c20fc48428d4b0472139c258826d04060a721f8c01b192211646b9846108d237c42588d6915520fc2204c01b125a268c4de833d0592125c1d1844f16fe2dd45b2845116d635545b08c9118aa2d7c3a5880719de2c44336845f0812115c6f884b10a66352c55884cf159638e42358935067e20dc7f887e288af13b422b842b18fa41941508cd1026a365222fc92d100e268c19e82c9092e0e8c2278b7f162219b400d89bd16ea2d845b58d5516ca35146778c5518722d7c3a5887510c6421422f83f307ee241427684570856266c63e90650542404c09a86270a7e065407085fe88bf2b343a582c908be31f42358407080a09b4139823701c203f42fa8195141604d4640445f88be0cfc41b8d4b096217ba588c44f003626f45ba8b6119222dac6aa8b6519de114461c8b5f0e960b245c3806518fa115c41b85af0b6214fc6b99075162215c42fd90829ae721ec2628df0970f324462a844f033a066c07080cb026a2e1c6978c67001e13bc4eb88a100760a847998e9b085635366a5908499df19fc051819d03361c5c3024b87801200b408b8f5510f613142128df096ff1bac3848705014619fc0ce819b0c0b08cc11880cb005a416224bc01b0e9626f45f98c95193a1ee43828dce874724b440389a3067a0e8c00d874b059226f424b86eb0e121bbc38286fb0146373c0ce819b1a2603845bf87bb16c230e462a8c912106180c3028d9896ff04d48408d2f054200b481d4605803621d447281cb12d21314261902f20ea045c48284ed1a9a319a24bc3a300361d2c16489bd16ea2d845b58b631922355469884970fda072c47288750986) (q (ReplayFast.packedGroup 6 0x346c46c8665110222dc03f82d31e461c242348b6b16ca362c1b48d551a8a062c83f821b043a38dc07981d304b61724623829f1c2206ac486440980d20cf40efc01b1a36236434288b882e31e1c4524069867a0f340ef81710e0e01a4070833d003603e46c7812305a60c0420487870f6e2dac19e801b00d203e409182d303be05c438380e11b1e0c0420487870f6e2d7c64a8b6508a235140408d0d09de039c07983691aaa39d41508f2b04b6074c10e8c47000e2c0422f89b113ce118455b90731999117e00d8d1b11b21a1412c440993c233620b8c33d003601a407c80e11b1e05c44f083cd1ff505c60ef833d003601a407c806101c2363c091817108d6228427787871e4626f42b58b5f07463254761417189de1e1c0308d8f067a19946f581711e462dac5af8d55192a39d411a827f083a00cc0e686990811077e19e801b00d203e403080e10722048c83b81df0bde26c44f387050ad6117a2f7cdbf0a7610ec47e446b80c20cf400d89b10ad6279a22fc06120ee1e1c19e812305a619946f5817113620a0c3dd823516d6355473a41df867a006c034806120ee048c75289e701c20b4c3c387b716d6355473a823502530a0c13e81c10ed501a619e801b00d2077c094868f0e86117c37c853f08d6020c7e9446b85a6062c5198a35198a31546a98b650bfe181c2d585b10f6e21043f7880b0f0a312458c8b071e6e177222fc01b03be04a43a18069067a0b4c83b86fd08be1edc5b58d8b031601fc7e9445f80d2117a0efc33d05a61e040ef889d0f0201a44f0833d05a6006c5b58b651b1635546a2818b1d4a346c040806700e6075c795866505360e7446c8e370c72304c06285cb0af61fb461a41df82460cf2094c06913c20cf4169801b03be04a423585ef0102019c0398f850cca236460987ed0d8e0e3c57d8a7b0aa6173445a8b2b18aa048c2ff46c780361cdc2e487b71a7a22d22f7c46b03be0cf41698fe488d701a4452445588aa3afa0efc709025341dc034c33d079a01a2088ca4d03d101a60348cc516ca1e1c19e82d302462b32034c06909de1e1c030833d05a6006c1e3818b0246019423584791d4a125c29989e70f762d845b58b5f18aa355464a8e75054204440e8803d18e607040ef871b00ee1b0470c80b3112e04a20efc33d024601840ef801a88d70184032833d00360204235835300ea0c4479188a109de1e1c5b58b651aaa28746a28e751e560e9471b84931d0911ae277878700c2006c19e8c3f1e4612145b58b6516be35546a28c951cea3cac20488a11d0a38da204c66511b633cc44082590fda02ca034c4ef0f0e018419e82d300361a64347874300d21bf43db8b6116d62d9462a8d8b1aaa28746a283c7031639d4032808100fe01cc4a48409187e26f42428df5016a031400785ff0a7a26a42b586651c4910260c5807f010201cc03283c709de006c1aa835306020c442b680751142331c71b83a5185a124c6fa4069867a0f34030801b0e8613bc3c3833d05a611e403483c703163a94032849713ce1eec37d8b6116d635541508c75012214fc0efc56b00eb19947e44069946233146898b6505421edc0e886eb0df20efc11840618812077c03a806108d61e1c19e801b01ee1d2c1698acd16c22dac5b18c391b1634c40c5806906820cfc4de86fb126224bc47786a7120a4222204c5ef100e0cf20efc5ef067a201c0ef807500c211ac3c3833d003603dc3a582d3159a2d845b58b631872362c698826b031608dc11d8069067e0d0453d838f137a1bbc5db41df80ea11ac3c38409067a0b4c3638ad3037208a44868a410ee20a8414f82370472336c0f081de95a711ac3c3833d00361d2c1698d1316be2b32486c4ed20f11dc609e8f208d8f17bc03a806108d61e1c19e801b01ee1d2c169840d0826101c1e689bd0f762d845b58b631872362c698826f046e08ec3b8818b00d20d0453d892912621b1c1c7489d8dde1eda2f7c061067a0f642f741df8372350451e8a4104763384276829d053e077c79045ef80c20cf4041807508d61e1c204801b01ee1d2c16983cd0bde2d845b58b6516be2d8c61c8d8b08a23254698818b045e41fc0a28a7b000e2b6c5808b9316222eb444e823904760a34144838f19de09cc6408a09099224344db8ad31336265c2bb8caa990310146404cef99b6101c640c9bd106e39c25d6c68d0a7e3402588ca7b0dda1be41c7823b113b09bc135840d19b517be00d874b0e0a1eda03ac06108d61e1c19e801b0e960b4c03a8543072b26f41ca8d570f7501d62f789e700c20cf403a846b0f0e006c07b874b05a622746628b65159b26f43dd48fd8932147244ec18b028a37aa2f7c061067a01d42358787003603dc3a582d3136e1eec5b58b651b1611440c583cd028a22e42f7881d8cca236a2f7c01b0a860e563828dee83fb150c2d8406180360cf4169874b08d61e1c1ca89b70f762dac6c58b611922315461c840901ee0184117881d031601dc2f7887b098a07f4139826f12e21a3474b45ef867a018400d80f705a61d2c2358787072a26dc3dd8b6b1b1620740c58077081211e42f7835306220d541178b651a8a28746aa82ff159a13bc4eb8e75046e27fc549889d110223f41d28e370b960d8244ec33d00360b4c07b874b08d61e1c1ca89b70f762dac6c58061045e20740c580771aaa39d411b8a0b1636) (ReplayFast.packedGroup 6 0x11360de800b0012321c6e48f5504fa0ffc12b443580c201f41e583e307ae045c6c7830b181910265a28bb4875b046c1c8407d88121e1400d806108ca0f5c1e580e313620b541d6874913e21eec45b8b6116d62d945b18dbb18aa355464b8cc31a8a114469888370e0a03c44978931089a14bc25e84ab12c6046c6c782eb00fa10dc21a82a1068604d481a407d906e01c44d8801b15622adc5da83bb00fa40d462381350b9a0a7c05c8602889b20dc0388465125e13642698ab1156e2ed41dd807d188e17340a586370c6620347cf43bb9c3619e2038c0711e210eb620487850036018423283d70796038c4d882d513b213841d6852f15de327446f87bd0f761c143a5867f023639447d243ad80c2276427080ab08121e1423283d70796038c4d882d50ad604d463381171b1e0e4417583ad07620d941d48401084a36ec41b87050f7a2dac5b18d55192e34c463282a11ce224bc498848b03a223fc2078ab1089a29241dd81e900e2011c1a1456b80c2276427084090f0a0f5c1e580e313620b5400d856b0cfe236c4408c070fda1be408d8e51181e065a37cc74b096a12a43dd8b6516be351464a8f971336240c4828ab11a962c043f185cb0d8f18c431b80450b0515ae4ec84090f0a006c030846507ae0f2c07189b105aa20dc38287bd16c22dac5b28b6318aa325c2288d311ce224c4497840f120a15ac3a584a91562338455b8a49175211ac29f85b1010a01f403881e9141234a22b5c83713b2006c08d90351b1e16bc2d882eb0aea14fc2a0834311e22bdc5438ba888d723c459e87f70fea17242fe445f8fce34b4731838d022e0c32204c06101c60f2c6d2439586ca1002096cadf133103967288c8681c70f8c0304083896e2ada034c0e7188d018619e80690286051445c812d067a01a40a181451172006c071886310ea207446c8061067a020c00d874900d204dc09e82d3136227843c387bb16ca2d7c5b18451192a34c441b8705072a16bc078853f0a86311c624890d101e02ca071c33d00d2050c0a288b900c2006c07189b113c2207416987490f0e1eec5b18d3116be32545b08c55026e04f441b8705072a150c62380f1121a061407243b391d224c2030c33d00d2050c0a288b9026e04f403082d3003605c4432878701c626c44f387490f822d845af8c551922325446d866507662304204887b0c0e03942a184ed09ce311c55b84c11da1102672f8d34876705140a188b911b619944f389b110ca05c400d84cf0a621204072887b1a6a0bf472f83270699039670c8137027a181c301853f0a8602cc6238847189239f44808f4881c701a419e8143028a22e446c406980d2039407189e71ca60ecc28188b711963d8c37043b380d2039403080e313ce346c74c833d02e20b4c00d87871e4626f45b58b6516be362c6a28c950316020403380730cca303446c87ed110238dc31c8c2d0b92172c2bf8a0b0fc62f4c4808993133612444a040e380d2039407184811fce01a4432806901c6120400d8749067a0184072817105a61e1c3e08b6116d62d9462a8d8b1a8a062c0328081076621ec303853d081216fc46d856f110218e445c44098e12006c3a482d30f0e1f045b08c550c062dac6c5818b00e6019c0408b631a622d946a28d55136e199461685c90b96311c2048fb90412118448682a08813006c30185cb0c0e1fcc7628315113618e21d9cd351cbe0c9c72e8e4e82e3006c07080f91a69038e00d80e500d20cf4169847302e21c247768b6b1b160ecc29a89e10f0e1024032818b01c6112e0e98536881303942398069076614d44f0878700360cf416981710e123bb45b58d551b16100c20482a1121a112c29b818a8897019c0398c4706a60d5405a8d1e881303942398069076614d44f0801b067a0b4c0b887091dda2dac6c58b611922100c3a481d503a6075c071807306a60d5419382fd060621ec0078a13016a12bc22543b380360cf4169806901ca01840b887091dda2dac6aa8d8b16c2315454d847308061d2426785030f0e0a7c15081d503a6038c032808100e63f7c1a98355064e0ecc17582fd0606236c07c887b001e19943018387016a17242458df481c7006c0c580f901c505c6072806108e60cf4169801b037e3f4c29987870f82133c5b58d55053e0a8411a81d1050236c46d0907d077d03960348061067a0b4c00d845f01ca019403f84091d3211d4267850313ce360c3c387c103a22dac6aa82a081cb0cf400d806902e23644169818b198a2d940728e991e46342222fc17100d20cf416984810812039422f87871a11117e68489bd1d32006c6c888c5031503960348061067a006c4d889e713c21e1c072440982e201a419e807f07b23ad41c6417180d2018419e82d3003605c420489b113ce27843e08b6b16ca362c6aa8d4501ca0194041807f08be0f6423584cf0a6602c423a83650722397c090856a88d7006c22f829f054208d40e8846b1cbe04841c4856b08ea360a2b5c30d1002120405488811172235c663446b872209f41b281bf0162392222fc0e101f20e441b280b10a66133c27d8e3e81cb0b4c3e08b6b1aaa362c0c5907f07b20384079839106ca117c0588533099e13ec14f8401046a039222fcb6b1aaa0da45b08c910e1211a429b821d03a6096c623829f121a06ac474840d1b863842204c409067a01a474c81710036))) (q (q (ReplayFast.packedGroup 6 0x3e4e0308f008e431c84397826a9f0b1c9c815829a9ef7264c48089030b05175e53d85d71bc93dc6162813d00ce062a7b6c0a9001e032c1c84f6385fa0c0424087ab1a453d1e3f18f45920a352a79bc36315321f8a617c9cb185d3c66004800d025537064e5874d0f750b4e169814307aa41da169c2d308f20b2e299847909f60b2c2404d0d88f234341aa42d388f20b4c2998d6306ce37042404e9790622c1c62385430b5a3dac3798584976701844f542d387c2018474b42d18a0614ca165cef706aa10747aa42c585a20b4c79b814305961ecc4f583e105890b2e1ec82c59e6e050c16882c505960b4c74c89eb1e321f2c1f384791a1a14cc2408bb316ea358a78cc2c505960b4479b81431e76043c1698f4509ea12040df8f189e8b3a644f587fd8ffa14ca79dc2831e76120429980b1093e0e4279bc2d105a6278c1658d5c9e6b1cb44b446c5800e311c5808c490b06239448186c5124d301623c8bb318093cce3ad86969e630f9c4f54f2387261a5a34fc6010c061a7c2a94d159a2a1772525c1e91496297a790c1a504293bf63348efc9e3f1d440d2826a9b972adc5838dca9e2f2c6459e87510a7e181c2ff88410bb93a5e4f58f1e9b972cf43808bac8e4b090c392872f188e150c2ff4c418a8616aa0a1c3d51d2e13bc0a183c707a20f3403089eb050a1e544508c410a763c7c2f78dbf089e30fc16580810e160e441c6849d01c20e8c0c589b3146228d433a8d131a76325464c829f19f238dc4cc8dcb0439310607a82c507aa0f4403083cd13d60a1445087951d2e13bc0a18f17031628c46898db114720a7c4eb8f1f003603d4162818b146234ec31c85710aea08dc63685731c6e172c51a8d53193207543858dc71f5a310278bc0811e3d3c065238c1e9d8700540434ebf8eaa21ec4b746a3858a01cc80e469b8d461a6c4934ea987aa3a9274bc3d51d2e3a961e880609d2f0f5452383d1183d3a5636f85c29cfb240c3c9899a88532414214892e9ceb1d4c0484e6f838208ca2dcc75f0b71397638182149cb31c0c59e4e4992c624c2721c75d13d225f271cc1a5034623823d8c6950f6136c611d878d053d2e2e4818db0940706bc3a8826a8fff038430145b7992a2e6a2dac49f1c9107ce07a80e10ed207cc2da8a0318f116d63b485b51c7225ea2dac7691e8909fe3ff8c2283e709fc07a876901c22e2c12b800b01b6036430b861918f216d42db85570ab21a5c699841d08020734186847103e608c271fc8ff135d2e2e07a87690d130384141427f81ea1da40708e3f1716349430c8e5904fe25f44bd885512a2276c34485e11c85396607080f50ed22e2c30c8e3f18f20374721c257050509fe3ff8c2304fe036c12b4b8b81ea1da40708e5918f2390c5c54e5981ea1da471f80e10506392606c82569c7f038407a8769050603d43b480e10946127c4bd8c791c731ffc6118d328d8715d42b986c29c5314f430c4dff911e37fa511cd150bb5021e34e8a23010d389e4a5885a9c4b30c43e94e2389a613646b44dff8f2a38da488cc711186348c0548d2d06ca1fac200891108e23db26edc83105e11d063a087531679373e22c8461156d36ee0e982a09747239c7148ba29b631e4c0eb899b200a0a824fcc38513f1369622c82128d730bfc1a840378eba27a435c80369b43068c1094d9583ae0e3a3ccc66f0f3136064c989950f262cf44864d7386ca31e269ec50313c636fa250c833142224a201bc03709420e4269ac901102d343623c82fd180b120429947fd87ce11e2250c75d13d225f44bc84a1180a100235cc97d12f20e44732800b01ba185c30c866f0ffa1ae201bc0370721197625884c3156d00de69683670eba27a46c7897d1ca60cec01b86191a4a17a432e4ccd895212d455b40f581ee006c1ea80f498eb0f5400d40f581ee03d463a80e11a1a333407b8d1f87d2006a686c0e101ea31d407b801b07d222fe64f8cad117e37e4679c481056933be4058041186933662278c3f08f212143848f06999b33347578c3e999b327c2408cad199a0e42659c85d196515fe2bf8f30999b0ec41b3834d05fe3dc40074cc793da1eca656c3270a2132ae14f84310535323e41e8f9299030ea463c4c7581ee30b61f3801a976f194c79a903c968b05140a188c69623156430a85e11d292be632d864f0b16161c30a86170ab640e40074af78cb617842ef8f1695df223c3ca863895b71a940108d4095a715cc7e54acd8e0e021423489d1043a32b43de4a878f0e1e1446349a9a0c20afa47ece1500ba0d3a45ac8b50de1231632b86ad200122d61e18806914b1d2443d86068d5b170c35685be913b028c83748459b920662403c6651a360f2c4f5807d079a3b6a38dcd2f181e066a10fc21f04f91b3648186cd13350c2e38d85890abe1994717830b100e0f3408b430b801600245fb82ff1c2900e62b0830b0071201e46d903304b1200625990408c9b0e3c57d85528abf157c3328801191e1c6c2c4906f0012066c0ce864d02da00bc625807d1c290cf619e906e900319941e38e2e8fdf238c6ed46f98fde1a5a2afc71b0b0e002c3328c310df21a5c2af85c517ee0f6404c47ef8eb61f4a2b4c56915d11dae57c8a5e8df330c4332871b0b0e323c37c85c48e371994005881d117209642b085bf17ee0f3464746fd8e9226dc3df46f98abe1a5a2b5c8451281) (ReplayFast.packedGroup 6 0x31cc20e83cf06a92f761e78c7c8c1b23c449345079d76279c158c3d500490abe4198831077d070e15781c3182107c63aa886f0c06173453d8c471ad21974768412589ee36fc27b8fe703e227ac1f38124838b0d9484d4125856207c40928ebb13d61f240cd8ee507b631f2092c4f705620af40f883fd04a2321c0e28bf9024a11e415f81ed093e0f3c85641258d02164a019c125006631e2158c1f109ee0ac42998dbf1e6211e2158c1f109ee05a42998dbf08f2088e1e789ea83e313dc3068223049e089485481ed1e7a372409481f0844b045475642238c1a13dc24282b100361d2c7fb85331b7e271c227847913c2089411187830f6a2d845af8b631922359462a8d310a0e42f441b8d591b1239c449880f1120224146cc80a71a96284459c90851456097c7ef4507856218347fb89c709ee14cc112801b0e9636fc4f082230f061ed45b18d3116c2315423c844f1922131443881011456219c7dc83c3106e05a4283867f17b9088e27b860d056214cc336833d044609440b58bdc844b1bac38280a30cfe066c6858c11005a00c4112822a87ff25044c942b1856213dc29983cf08f10ac627b860d02d20ac42998dbf08f227b41ff83db06c90ffe27b83ff1e9a0edc4cf8e3303da0afa19ec66d0679088e04a8223215141de4f68eba9abf0f8400d494d904e3ee23fecc430c651f9e62a8c910c0e25a447285528c8b1bbc37d8b3c8c1b13dc7f383d91abe13dc2998dbf08f21ff400d89e720ee183432287e7129a0e423f3cf190fcd19160058645129b0f341b247e787fa003c1b584a5071a0c343f3894c8c1b13dc6df87fd13ce006c29984791abe04a472f83cd0c19310e69d8b1c933b17242e68c428ffb13dc3fe41f183e23d0c4ce487b9cbe3ab231ec5c50c7a1702438c87b10e2006a6afc4f70a6611e41ec84f70a6611e41278251093e0f9c322c01b072219141c6409d813a357a85ac9eb0a69071e34b8bf9038d26760f6899c8ed71dac1254e3985760afc06982549bfb12b41378273047638e2140c2811bfa42d2862c217043a00f40f54f3d83e207b46f68dc91e79219e43385cb0c05430e6e687910f162cf2860c1550c7142fe348824aa17b19fc76d50bb8eee1eea85cc8a1147d429e68784009f7b393c1a7836717ed3ebe1d5832718f203848408e5e91c30b1c7de451b93663eba099c26b034a09bc20688e0825f04bc00581328a3314641ff851aa04b12f48124fdb82963f6a5bcc9b316f1404e4d990129b3726cc6cd46c593661b12604c2c318113e7e4e28f9e8943271425049f9936627e2759c9b31d651d1634787449be326cc6f84d65938e359233ac78f0ce9426e1ff90a6936b26d484d503b939640ea7dcc9b31f7134a616a8d28a03b0b0c80e4ba38fee2e8a5b3c00d16cd3df63598f7c966b2cd400d50ab912642aa39dc2c90e753afe2628ebea16f05145774dd58db23752501c0fd140532ce4da8cb29bb720cc6ed50658f1e41926c3c43b1b0d03be16b80ee9a2320cc68846718fce19c2676c14719d928ae4db8a2a8e8f0b6c3a34f9d89c23e7251cc2c5147122a64ec88a889f3277427c508f80c2307a302ca0f0c092276333908e8a17199c44e41f383e6006a283c5070a15017e33e805e9f43278c7d04d5d93c63572195c8c7065530763338c1c9f7f19cc7df4e3d9c7a006a4a8c4a312a12e1e0198b86a16b128c12b50b39d461f8a652c4b7194920be2a0882f0b61087e126821f015942c64408893215f0d9c1de4bcf91222f3a856c2bf077a0edc0f78e32a15722044478c71077942a660880aca14f0e2c852ce330779428e1c6833b12e942865b984238846066a7edc0eb0b9a18dc31a85ff0f163f6a84fc4dd02aa0a8284ec6810339426e4478835213321bc46a41c7838e08ca0e1c1c318e5425e139826d0172092a84ac66d1f91423617e8910a11709cc13780c518dd1ede16d87b6a113204c3678d969c2f21ac70b4bcf9102223c5e78daaa10705b43d587c4944b075451244bf897e42060d18272a09f352c6b486930e42174482746578ade1dd432b507f9bca2ee42165059879e009281ec707010a395672a87bca04f1c040d2821c9ea721a481346619ea6198400d83cf02da40f27a9c66120fe41645f58f531d6d41fe330811d17d541f6383883113a2395446f50598cc2416283dc16d033541e60e9821aa0c705ac26e816ca0c31c2c7dc481f903e0d3a82cc11f17d53c4e00e8f12a08f1a9c139472384761c8c137504187be006a191c323141a1f8a81ec19900360f6c08f503b85b61d34605503987ca006a19cc33908861124160503586d22fd2819c3cf003540b6816890ea0630a7412e82168e8b1d144b8902b92d240562468942a01f352c5d8473b84761cec1374a5794ae266a791d0311ad118262ab86091e453ff66248de5167a2ee48234ffb98e63d5422483509fe305b40ca4fe598fa06522bfc2370afd37061648dc09353055431b47f9838206fc08389a88a9323c459e8bae8823008420887f90a913f7e39b85c90c0522662e588990c6d3f6e29f8ad29f9709cc137824b186e297c0d88ac282270d9c0898c789e5b3cb41dc4e6f912615c43be863889f3251c27c89a6838b39bc3878bf90d2e08cc11881c503de418c12884009f47282c8424e6f8e1e2fe473786968e1f07c438782309f3f24bc49588291fb5)) (q (ReplayFast.packedGroup 6 0x2c6446a80c509f721bc2ed4445813a24dc09282d3126a0bc44478795138a405c594890109de39f41e78c7d08f22c243f1869310d220a42218b9d0742160c2a287fb05d60d52025ca0d1532031c1d2804b0641031e063836088872714434882911a90e86169809d05e208c41e78c7d08f200ec2ba8ed5033a19f4187c9ed0a7508c61e4812505a608c45b983db08f231f40cd816518ce00bc0168ffa84630f6c3d982d318fa11e404e887105e2223c4e289ed0f9e19f433b8c05046220c40808755098a074446a8b9d17363154648906519a235dc509857312020c645a542f1813a0b4c1878c7d05e241ec663866a85e30f24187809d05a6198443789c51d8e199c33582f1106227b45b287b31962224446a430f813a0b4c1ed8ec70cd627b449642f185a6198404e81250cce19ac38287871d710b2e1698225823e067204ec2cb013a0894092853b079e2eca165c2250a66110c16582d318fa0894178871704610bc61d0822505a604942268443059631f404e8e1f088a14741aa83fd09320eb418782f10fca37da1d0c09d1c3e049422182cb05a631f411283a1088a147424e835508de3d5402e82f0888708944f4853a85970b4c63e8e1f024a0274112806113a21e1c382889110620b2c24285330936126424e844311aa2e9464e87bd0f6a0b2439a83c91f61110e448878713a213bc22182c90f7a0f245b08b6b16be0e441c68c551aaa32540708ed5023e405c4cc803b10be21ac237890118e6379462481d117aa0a74392894088df09fc5c386b712f5110e1d688731802047414142cb813a387c09282d318fa0894299851d08860d4a04ec2d3013a31f411282cb024902760928e1f05a63a644f48bb3136208944198533099e120427d840308de028c6499069032a066c070866716fe06fc084809c96ff223c3c382c90e961eec5d08b6116ca2d7c61c8cb1192a235451f899910d6240448287e31a9608e4246826e88df0894169853309f6120426781251d322ecc4198e1f13d21e1c4d8870508de362416487bd16c22dac5af8b6318aa355464a8d311e9a41a40ca819b01c2047c3a586831742385c5bf88891b4d2dfe6f28c49149a28bc5bf4f4d990e042c7224d89844a0b4c072906a96ff0b247f88ed5007605640e88d2118e61b047ee823082b30a74150823702b111be5bf8e98844b0b4c058847908de089404a8c870112362427a8c6706de42941db4d8988f20f3c7a64225816211e470f82d3024a3d441128bb300c2427474c8dbf0bde045c24e90a2844b11e411289e9125b0f3c74c422588f2049416988331c3e26ec7a882250162121422782c90f0e3fdc3308ec70e96199c3dd870516c22d8c1e78c3918aa34c47f88d891262038448089051742385c6f28d69081e24b27fbce1f08f20b4c7a880b108ea0f3c27a8365071a0e4422f802f18ce3da2649c67319253d4623c83db1e9b04941698f3197660184782c6811a353b464808905156e2c1c6688582844b11e40928ed10ec201841ed8479024a0b4c768876100c2046c0ca8f05044a0f3c6334f05824a16d41c84ed185a6049476885b5075a04947828bb307b611e2782c0b11da2128c4bc4ed181623b44298849d12f13b461698fb11b7e11e45bfc12507b62eca2b5c905132e15ac4cd4a0f9bda25e22deca0f0b79215642a864e85a704945bf806107ce0b4a62fc5870b162e3462f4ecd827a04dc6234ebb89fe14ca27cc8ff09f1138e271824905353ab614d8e7f89ce09226dac7c501aa0ee25bfc12516fe0b4a309c5570c252dfe0928b7f02860f9c5d98e989a2b1d4c4b087411ba21bcc4934b7f879a278c74c47af84d612c412542a7993e39e20e1c2df18d1049615381c3024a02c4358c3d51fa90a9e0e1812501621ac43d785331cf214040df83cd054e31cc73f8c9e8f5f006c09280b10d62070c2998501079a39e428084fd193e0bf478c838d019e0ddc0c187e91ea10a9e0f682a70f5d1ac609280b10d623f524dbcc3918aa32441398607070a25c420990508c87424432146b1878e070a20ecc551922180c70c8969109234520e1c41d024a02c473c86b1038626da19ecc470cb9070e28281c320ee0cf24dbc70f038d1ac619e8c7d079e140219ec41d0a0a140419e8125016227ac29d433d824a02c4803833c874331f41aa8c7304621ac45c3433d83860cf443890750f0626dc450812501622dfc00d87490f6a2d7c64a8b83147e240448290851a9610742018e78867b04940588b7f0036070c1d0833d083a133c73c84031b6a05ac3368f049b6b1d244db878311421ed45b08b5f18aa324464a8b83147e26646da89031202241449a86071ad240bc2a58de49b6b22843a489b7147e240c482837d14250e860e1801b0e9204940588b7f136e42f483a878311421ed45b08b6516be2d8c62a8451192a34c41d080e1200e28fc4cc8903120a24dc49a85331b1e39e417e8403106e3b347dc43a19a8a22843c187490c06181c7ef8e190b9614fc2a18ad301663744707815307423b144128b80867b070c00d84c50202070c00d8749024a02c45bf89b7078631f419e907111421ed45b08b6518aa32446a288671b6a0e6c2758639142615ec6f841c39d76279c01283c90385342e3bc872d1331141e4248940883b04947fc41c38a0e3aec4f38025024a02c42998e7917ba070c0ca8ed503da) (ReplayFast.packedGroup 6 0x3540308893067e02521d0c11d0ce6067219fc33f09de0b3c3c281550e12237c5c58b6116d62d945af8d551a8a3254150829f0c7218dc44c82531332405c0e98495018a24046678df51a861d0c475855103521aa219fc06111260254167878502aa361446f886f16c22dac5b28c911aaa351465886371132094c22188d50b9a208c3f18b571bca29945e982c9071e075c2718f2a85e3075c5b5836916c2315438482cf056614dc10a84611d02181a164c8e70e890a8e06a806111260254167878502aa1c1c103811b092e1ef45b58b6516c635546a28cb108a234c473786390c6e15d42b982a31b0a20c422188d510ba327c7fe87e3168e13fc39385d514162ed429981d500f6113c33c42a3859e1c1c3de8b5f192a2d942288b6b143a355427789991a160a8414f884903aa1254062804b1bea2c6c3f1807b08f6176a103c3c900c1035606a812597663c1206ac893024a055404a83cf01163dfc04b8cbd014a37243ca84ef07920b244d889e90e1620c40698ec10cee1f34437828311aa08d45d38b9b173e355469d8d3105460a7c1298899040e3ee2069c0d301aa0a0c13e8c790eb60b4e17e81cc85a3278c3cc42538b921e2c31b4125824a1a041e481250d02224c33e867702aa025408d81951dfe094c7bf879509de20c44dd82c913d21f34437828311aa08d45d38b9b173e355469d8d31053e0a8c44c8637040e172483042c9812a14ec6df8c3f08e63c9424d875b039a09f2129c3cf0d0108c6799870d1d2a1f62092c19d02360f248474095824a0b4c04a8f30818734c47dc4095818608c4281825301290abe4e28969184224cc71f425387b63f9a118c3c901290716508893101e20cfc6a585b10a7e1a4a058c7911af90276424872d1b2d025604e80c3012a0f3c23c835505fa3aea04ec2d317ba025606182d31aba140c129809d012a028c6438c67021642c45b986830461027615780c305a6357404e8125138a071476a811b023e07e40b2886f033602c446a8c8d0591094e28188c704a50716169819d038a0652157c833055e3432164c2c9138a370477d87850ccd07160e282d10162027443780c305a6357409289c5032205b43c28dc11a1a2d944198cb111a90b4606182f08163030c17882d3018635740e285031102094c34180a3024a1e1404e874910de02c46e081350c4e2d840ca8c550ffd094e169816d1d6a0ef2058c12501860b4c6ae809d1b822d8464881c50e9221bc28189c50d06222c44280a31a1a20cc16888e512d224cc29980b108ea0d9425290ab01a6094a168c1250186357404e8dc116c634c45b58d5516c2324462a82c90e9221bc28189c51bca2f5457182d1047608e44a1896f12d2097c26188e70a66180c6b48d99089e1bbc187c90b125d0b46061809d024a271414f8cab09e212c41d041c581860b4c6ae809d024a27143308c930f0a20c438281c5061e2dac5b28b631aaa351469882f1059208c4445888505a2113c0588479105a12140788de5088a32ac6b442d181860b42222cc49163208dc11d85db1fd63ff21d0c97112de23a44728de51ad208e4248829e84630c3c5b28cb105a6324c418809d138a08c446a430f85a6030c6ae812519261c143308785023e02744e28dc10f6a1cd479d4231838a049406182d31aba19843c2809d05e237041188b651a8a18e2178c2d305a23aac1d64231813a217443482d3192619842b987e3155a379452685710aea07140618d5d024a1c144188785138a37041648b6b16ca2d8c6aa8d451a620fac31b8ffd1a421c9a0e2c2d30186047c28181351fca065404481c501620b42061c09d05a608c40618e9913da031c33b812505a6027411880c31d3227b4063867d10621f34178888f0f2a271443788d5173a2e6c5cf8c551a7632546a9830f0742038476a811b00761d5474d8d770ae639f4832829315dd0e866488c5505a6027479d81950eaa04d463386390c6e00442ba85710b9a17244ce8c6d1aee239c37f838504c61aa2187cc55024a1e5404e82d300ca321c0c980b51e761d541658151061e18c42d785ad0b921bcc636430f82a21d5462a86210ae2415c63685fc859718e431b85750ae217246368d770b6203f437f899c818f2dcc850810b190d030e11882f1111e04943ca809d05a627142778155079e31f4061899917e2351465886390ade031c165886f11aa20c433e810485970b4c33b82ca818f02741e78479061d030e1698125013a0bc411883cf18fa11e40aa888f0f2a030c5f88d450c6e031c2e682cb061e19da063c125013a0bc444780c317e232c4221879502aa351431b863917ea287449b8935127213bc11889c50742031c1d28311102a376c62488d5163213ea1d0ca93152e2d5c58c880b2132176a061c09d126a24e409282f104620f3c0aa84ef111e1e544e290171cfa240448283a1166634ec6aa8a1d1736110c6f287e3149a283454c844503d20c8415183a501860d82222c09d126a049416982f1111e1e544e2901712020e8469d8b9b08861f8c54c8de514c22d7c5998a1d1aaa24dc49c8231079e31f40aa84ef0076001476a8361033a0e9418880471bb60a8c46a824910de370433b43a1824a0bc44478795013a271480b8905120213bc73e8937126a24e411883cf02aa18e431b844514a2012c54f8a9d14322e6c1d084431a8607a462488310546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3abc7318e4b01160c9c20087eb103607d40314e1f8036381401583df0ecb047470f8195012e32f4126828304fa1d946c782fd039a31f270fcdf91821381600d8d1f1c3e3814746c9e90d0d381668f801b1c0a00ac26283d51c7139be6238dce9c733f546568c3f1ef205d40b78b8d001e0bfc6b94e1f9a3e006c158801b1062347c04a87091c0a0b5c040802b185e13143a68b6516be2d8c1ea8cad1962114464a8d311c3e38e470d86f51c86220433d8c3f0d61390e4e888310886302c42e896320fd38e64638f3e9c3f140426289d11062025438489ed1c3e14d40bd838b187d387e3c1888f0962130c81d85af10d221744ae85730fc626644c984331a95381600d8d1f07aa025400d802b1faa30fc239824f07c2049c1b2828304fa00cc3b281cc959b05d41938acd1ded09d613a822a959b11dc4bd8a8f071529f6207893092f711c423b84008fb7221c44687e28057006c1f2802a8e73238c4bd471f92e225bc3968a10843f05a4683821f190d1abe0ce8199004e319a250ca7d094100ae616802b0e7227a43ae86770fae02543ed86d70e3e1abc7214739985a198439c809508d21c2c0158085003620d416789d10f0a237c5668b6516c611446988f6b1262008435287f708263eea39cc02b003640cc01245558ae63792015c01b079e155400d8c2d07b619dc08f8da700551b3e11d8b4085770aec6454555812a1c242aa82cf0036272c042883508d230b43308f0d0f0a2d945b1903d159a114469885710ae616c449880211f9e2e8c42e88850e72302a2aac01b079e1554172809505b6047400d81691e9627b41ed8501012a14cc367847f1bef105c6c746cf8a0210fc21e82bf133e28ea314c24f056e0e2a2aac01b139602543848085106a0f9c1e786610a0205a4234855514b2326452d8cb108a22d8c5e485af0f7e237c49889610c5223522aac4690036272c0428835043a086c0e882bf0eea237c6b6903d16ca2d8c36784370aea114469881eb0b6220b46ac8a49004215526edc46901e2260c10e4dcb93c61eca6d3c199033a00a46334a37831628dc46a4c3b8d4e425a015cc3b00553626607855b18ce065a2f4c6771f1500ae33b8661003606647c5819d02be00ac1ed861518f234b42f44c3b80360f846c747b784de09cc4c78fb6866f1e344c942e98cb6185a172c2e505d2025216fc8831112379214ac053066d070e139826d0172123c3958c36817f1d3416f81c3017e02544e784bd0f7e2d8461c818504e5070e64c8b63038502fe3a682df042a02fc14a8cd518761eda05fc18505be085410e842b0e9a02fc61c8b61038502fe021826b04e602fc25884c30cba30dc527869103d5335607a828904d5270e04a82e50e121efc5b58d8b01ea062a4c1ce810d4a33524b9c45d08aa352a40cc79d0cc219ac3ec87d710321d646ea86db128a269240cc6ab0ee6198215dc2bb094638e23f4c4b10e5308e413746438f2218da28dcab7186e08a42e6903689ef270c26f90b886730f1c03ac9c71afa36241e882e50e121d2422787bf16ca2d7c6a28c95067201fc039806700ea35bc64689e108b21e0c83943398e9235f417287090f7e2d7c64a8b6b06d2362c5b08c91187236241e88d9f191a113c0c5839b079a0e7c09a8147027204fc27b87e913c21164321866511b63f2412c88b101262fdc3f68301069a1ca448089190672146c72f8ff286731dd44c1833912da093406c80cd10311ca64ca899b12721ca43ba877f186e0ce4099824c8c8711645af8c9516ca11445b08c550e92323470c8643123626544cd89390e521dfc6e5464396be32545b284510e1207f42d88c470a7e3a8432147e99b120f441e68d6e89ef0f3473c84f709fa327c17e838d019e0ddc3f4897306a9367e22780e10a6639e42348c9e80eb019403f808100e936266be846700c135f61e8809497ff3bdc5ff49a98f2a26a26aecc671fc9323622d8c8c9a431d5416e82729a1b0bfc0074d0b82f622e47254c8d88c20252610c5410ff5301661c8c5504de17fc397824a8bb32664406899683fb01ec0fe42478d1e23c45d48af30d3a338449e85d9048e2d0a600c4df147d2f761e88c0c903f002417f881f1c292e8633f909280d303cc0344b87864e024c1a94b7f8b0618ca5a9cab115c213ca598cc711a451b9637282c095af3b54572832707120eda54fc4ab096e352a54ec2ff1b3d25de44588851bc924b662a8c910bfa1fdc4b440838956020a405cdc50fd51ffe60d87aa8fcb338456b43fb87f60cdc6e247c18f5636aa3ccc0f314151d6e33383e507a60294629447b95fa2cf423d8552801b00340ae88dc8bb718c431c80c10bb51d16445888518911c9623a80a506a60ca419387eb1daa398a38dc30105fe0bf424087ab1ec60ea47b64717821e0d9c0b98f6318f11c4e3c187c08e0f3f7c32686068d6f3a34389870d1e651aa616b8fac8aa3172c49a822d16a62f8c5988df112d218dc2558789142113ee0358077133913c6035902889c71bcc8328e048937111423c83db0cce423a24bc0ff01da311a248c48d133111e6052866708f23c6a23dc1a10e4111e63338479005e2faa23cc009014a199c60e907b006238542c485be88eb02941808354888b30743338ed3022e1c6a19fc24f0d7a25da06ac0d500c20f3c151c0d500c20a8c4d889c101410a8e15180a50742) (q (ReplayFast.packedGroup 6 0xb0c12e80370af21e145b58b6516be355450e8d45192a18e431b85731b0a151e16189d709de27046d889990542141c42481d500962f6212ec1f30cc2006c1018893016e358401582a302aa025412e8f7f0e16271441882c30f0a37043a6903b16c22d945b1886910ba30e46a28cb108a234c405886390c6e34dc2b98e431ffa1f8c3db85d51416004c61a425d83e6198410180b7023e097433b8199033a399c747425d9ac20254385801b106207cc33080b70f2a080c277802b05460b0c44981551b8240ec5b08b6b16ca2d7c434885d1aaa35142288c9501660a7c4d48d37034a39d42a382371b35080e65b81f398ea358404a8081016e0b14015801b040607cc12e8145031633145b2857911e727a43d94579812a2744785425d805635842888cad02f22cea101c25d11e6395c71e80b7058a03d400d81451ac20254040818b146630e44c78a351a62354c64c820313c63d7441889c50e163dcc22786f51f662e8c4984203828a0b1404a808101ea062c51a8c991462344c44787950e1633e41014577889e401a101c70b138a20c407a8081058a062c5198a31146a287c61c8d131932354c6988ba5131e1aa42d7844311aa21748308203131e35a455b8de51a2a15e42bb87b691e7395c0158d61195a3aec05b8e3d01ea00ac6b08cad012a020416288f3031604d459dcf63167523ce713801b138a20c405b8e3d01ea09740158d61195a0b1404a8a33146a287c61c8d31174a263c22188d510ba1444830803b02f2116447983571576373c68a80ef20cd389e00d80b71c7a09740158d61195a0254440867b187e389c749c8830e16271441880f501020b140c58a33146228d461c8d13193234c44c786a920c21514101c4e704720a6410182689caf02dc71e80f504ba358404a8081058a006c3848c2f0e9a2d845b58c391b160da4077826f04e61fa411782370346282422c8f0684bb00ac6b08cad012a020405b82c5003638f407a84c30962097472b8145031628d450f8d31174a20c44e2870b1d26278c7ae844f187e24c433d896311022352749c88f1d25395e00d802b016e358404a80811c7a09746568e571d77278c4638f5d0cf630fa724c9c509623c1c52c8a5b19622f2472488d49caf00ac6b0801b016e38f407a82c5012a020426184b110621c2c72b8e93031604d47b18cad16773de459d4ac793f62b1a75ac1d71cfa40d410a4e93938a28d450f8d31174a2354221885d12c624c449384591e45395e00d802b016e358404a8e3d0962130c65688810cf630fc2a28e27826a3d8c1a645458e16271441880f501020b140c58545146a13b44c68d311ad2249c47282de8a8b220c38589c5106203d404082c5031628c451a8d131aa634c46d88f7320c211646b482df11ca151472b425d896203d416280950e1230bc5b58d8b06d235540c58137017e3364783825d0a66080c26785030f0e0a72709c8c11cc1381604a845908c22ac47494d6180360f7c6b04e018c6e18e442090889bf3327c75784011a1e113c2338c7d06a5358600d83d31a3e32de0158c699bf2047c7228c67197a0652004c44f08ce31f46ae800905fe06f47fd49cd93a61384447899b13323e5c2218cb68bd304742f449b99e42406a3e0c32702f23bdc4bd836504f61f023b2ca9f0fc5035e4618c71122205f41b380d71b6a0ca468787eb1c4e10021b7cc71077a1f141b790a6816f00ac00d8ebb016e3ad400d802b1d7602dc4dc89d11062025438486611c0a273444983c9023e35bc3b289ed119e40ec5b08b6516c621a442e8c39196211446988f1b00ca31a437a8e1b0eee3ff24e6c01b00563aec05b89b913a220c404a87090cc238142808d6110e2273416d874d119e40ec5b08b651102222c61c8c9108a2340c07d8eb71c26341c0328f6a9ac305a4280811f195a341c1db8367197931a616d89cb00ca32f405a8c34939b047400648cf85b631a2466c9ed1add02de75d802b137202dc75d86610056006c79d883107a60f7c0558169023e3abc5478d230802343c1db8367197a233c46688c2919f0edc69689f30f062d6c4718d6a816f3aec01589b9003620c44e68ebb0cc2381401583790e0a3cec17383d308ce0f7c3b2874d185e2d746b88b6116d62d945b184cf11fe30e464883691a8a32c42288d311f663cc46318d591a6e02dc46a896f1102223c49989a6816f1d3400d88cf10ba3cfc05b8e009a6f01bc78840b78cc234dc6b080b7017a1ddc84486349e7f10cc6b48ab11bca2b8448084f29e773aec015801b18fa0f4c1ef811f1a0d3cc6474845b18653c6e0ca850d18213c167c381949ac319846b08d36986b1d3438488d51caa16c443485730aea3c4c61a49b98cee26e428f808b1d6d3aee00d83d51a3e00ac00d83e11c713ae62b885a89d2b0b7c6b44e138036233c442897111ca384a70fc38b12f60d4a54ece4b153a363a702c02b0036381470f8e951d6b00941e4811f193e37e46c78eab9cf23a8660885330696065274ace950056381470f8d6f13620254330801b098a38e476c88930cee1c2416d8c2f16c634c441889ed207614144b18e998a66113c4984e959c0a387c015801b023a3a543b242ab850609341278cbd187e065415585329d2b0f24006c0950a023f546838c3f08da32f4127800c9c3f3814015801b1c3e0f4c25c8df91822047c64f8c1b0a22) (ReplayFast.packedGroup 6 0x25ac49a8dd08067006c019821907ce047210cc0b70ebe00ac33782cf05a6086471e83a101aa1adc3e3825c85a740e40194219859e02dc3af802b0cde2e5c743412786d20862086c015037500ce00d8033023a0f8409340338036156405b802b05a20b5427c85890bd20f842ac80b700560b4427c82d5059e1ec4086875f050634cc2da8c7900660b4a2c4c14301a9156600d83d3016e006c1f485e88aaf19bc3e944f9816e00ac2dc42d5816e1d7c015866f0d6e0b3c3e38e8b0aae0b5405b825c85ab382404985c4859f00ac05b866f0ebe3892089cd0f0d71043601583bf016e1c643af866f0fa604142e286df1e5d02de00d811307b602dc0868119859e0b5404a410d8226006c1e485890cc200ac05286730b66182427c86150232043475b8c67064e28ec7ba88bd0ab2163c78e864b0ce21c7230ac02b0b1219cc05b85b3014a065c0af8d89026a19843c2801b13a23c2c5b28d450c2a171c777863289f302dc2c486610b66006c4e88f0b16ca351427c8119005602943398d6689f302dc01580a509f1182682081128b6716240158c928b1b354431b40b7816e16266af81128aff024c2c6832702ea408a288c3270652165a102c4d51a95044e00d8511023e0f9c2888b8d0076047c172812701c2044c00d89d10056024c30480950e1216243c281451e16048c1ea8b6116d62d945af87b3064e30e46c583691aaa351464a818b00e616cc71b82050afe208c4148b87069e175c2278c3f06022f5424288c313da176c0d1826b0e42085c1458507133115fe00d89d10226182404a8511023e0b942c48f0b16ca35143c285b31c6e051431c80e116d6362c0c5807316c634c46588d5516c230e40918709171a00ec09388d510823e141048201126209ac39087f50afd081600d8511023e044c2c4814505ca03844e88609012a3c2c5b58d8b03162e341ea8327040916ce00d8511023e044c304858907aa220444785b28b13144408f801b07aa1622304c5111a3e047a2c4cb8d0056024c1938175155e156e5478fb5076d144600d8511079e14440158c750b1114463048113003600ac28883e70ce6156c63381971c8a303a2adc02b0ab6002c339864910a21852288c6090056363c1c88e471cc6144417e830107560ec41b28bf7170e1fac200881b087e018a304c113003600ac30b86730c820f3c72283911b12182430a4649805619cc7c846418056185c2c445df88aa177a2c4c6730b11185e00d83e70036347c1ea88be8b6732b433d8c3f022600ac51d85b3170e05f2102c67b187e081206bc0d71661184e5268d69081a4312305c3e9012918261b38f668bc332041a745df8566243a2d9c01b06ce0fa4773432f865e2cc22c4c0a503390cbe23b8bfe8227006c33083e70056196c0898589171a024c2c5832f0b662e2445d45b38056162c330865b0036194c1ea81788b13044c015865b0b122c4445d4589822600ac2c485df0bc219dc5fb85b30dd1177e015865b15f21e8c64486128b13044c015865b0d762be43d186970aae1852089c02b0cb619840898b8d0126162c0bb832f1a56162436b869700561ab22c4c02b0cb64172197c02b0cb6182a0bbc179028605da089c02b0cb6044c17485df0bc219dc35d86410c922fdc35685bf0e3a156c2ac86dd001e1fac197806285d300ac32d866105d218542ab855b0ab21eac0a190011e721822089c1130056185c33b86bb0b1216cc76e86468b6700ac32d85870b66192c69245898056044c30b85e117ee177c32d8d8f06020bfc3f58f390b11185e015865b0cc22be430a86170aae156c3b7900118be3aa45db46e98056196c32386ad0f461c72309c6130d2d044e330801b07aa044c430866100360f5409387690056196c3a685e117ee1ba43568ee10c8d1ba6015865b0b0e16cc37447698d761da2430c66100360f5433b8769824e044c3a6c02b0cb6185c5b487688dd33d0c69246bb8056196c2ef85e117ee163a089c7ab060200ac2ac865b0dd2044c7a18bf71e3916262c488c48cef00ac57b461980e6019c7bb45db8bae40742bcc4ed1ad113e601586730cc2006c0cb813502be2bbc6c48eee874300ac3399093156a0e821c0c4c1095e2ada12ec02b0cde1f4c5cb8e8a83e7313c3df40b79f7e00ae00d81f3079200ac12e8677005635842bc80b71b09036e4188f5f089e13e461f40b7803602dc6b08095059e097433089d11e162d7c64a8b65196235145b08c3910621e140f9888f11aa0dfc43688610702036c3a3873b1ba22b4c51f8d6d0bb6139c58c8dce81b7006c05b8d61012a0b3c12e866113a23c2c5b2883108a21c240158579023a1da41418619026a06540328cbd0b62036c71446198af21da46b0825d023a0a0c11a8d33003602dc04a82cf0cc227447858b651a8a2dac6aa8785005618dc14f85c7099e186429980350d7611cc0e644f989f224ba2bcc1f300360f24015825d0af219de33b8f8b1d6e022c0b2819a8af3358404a801b138a20c412e866103e621c405b802b059e3c2c5b28cb111aa223c28185791ac214ca2bcc88b110a20c404a870b059e27147858b6508a234dc5b18d3116d635541b48785089e30fc6b68d591262318c24288e912ee35a421981d512160a7410b821b002a3f8a12ecd5f03e5080e6878f2c83e7358404a80b70056006c0f98661023e080c0aa82a31126))) (q (ReplayFast.packedGroup 6 0x24644b543a9803617cc2fa8a12865b0cb41d483e1083b3f5c00d8871012a020407c870b0faa15f417287491dda382c5b08b6b16ca31546488d8b06d2114445286030316150c060815b0282011402185af043620944908f350839056e00d8603018227fc516815b1c363b122f6c2b7076d0dc61de87c506e2429a2f4cd7f02f60af22b2ce8b05790ea61ee832c86070ee46d58a8f06060cca1a5c7cd1a6506d617e82ff036a2a3c1998ece865b00ac64f8eaf0802363c0dacd0f151e0c0417f83331c960edc46187ab06ce34b40da88c88423327c1088e4b0722363c1b385ed1a19084619982ff1ae631e461f83a9069907d60198c9f151e0e446c78e6306ce0d941d583b106020bfc20087eb036b003c40d81f5065a0d2c0314033993e00ca015c01b193e342c01586851f9900ae01589e50aca2362015c02b0422236c60381b5060235cc61f4211842200ac68d85db93e23e3a108c02b0bb5047e2a882e3023e04d409d81410f8a0844267852e8bb7047464f809904d223ec1688da28baf24ac4ac89948bab006c2e58935169d089600d88950c5e18b4809853f0b55084600d8ae915da31545a8879919a1047e00d85510e160b8c08f84ab0422136c48285b301e608941168895126a16f65f889948b67163c0c542258036312407380690aea08922a8c01b0e1615046318daf1b8d089600d870b0fc63a8c10d8a5914b635142288bc90b5617c429f86330f1235ea108c01b023e12ac3858a9f1ad22a0410c87e31c16084407982f28433086400d411f80360b8c08f84db0a5e2ba4648896f12e2072c76f411f80361c2c1718df1023e2f9c2ba83691986086c601852e843322542a84211803615044158c6311ca1fec5e0411f803637c4112821117c6047c297882b04322d422c7c01b146628d462a8c9919a233d474d457d93d61eca015c01b023a327c6858685013209a447d82d1180e00ac46c42d18602200a015cc9f151e235c01542699be6006a112c01b044a062c5198a31146a315469d8d5319a2179431a4225803608942d58b0d1616324469d8df10be618d2112c01b0be217e431a8a1319222caa108caed042233140c5421989aa26344c38d4b11d224ac6988be112d5084600d8ae915d632446a98df10bf216aa08fc5af162611446618bc70a5e2634497411d993e00cc05bcc07060225fc63c4033951e00ae6818a9c8037006c01983cf0056006c1e48032805700ac63a8032806f1c0c7dc402b8056029405b866f044900ce05b802b00660b4400d83e500360f7c6348033005602dc68f82d0806700ac05b866f023a00cc00d8d1f07ce0f8405b89e90eba00ac01b8b8d01263112019c02b016e19bc019811d96e20472019cd5f0066047c08ec02b016e19bc56440338432006c4dd8033005602dc337858f058a051407a87951a3e02541f38cad04222e745d38b9b173e30e46488d8b1aaa34ec64a8d311ee2062c85b8dff00ca01cc2b78269131e16f42be88231052234c1a985c3070a30fc3758485023a23a42ed457d8066263c10c87950036223c4dd802b178a1edc3a98ccf1326255c494426984321e5401984c3096217a4504865d0536311c0eb85d50b65084668f809504321e5401980f5028a0b1400d888f1376110c108882311a609a40c58a33146228d461c8c911a2634ec64a8c99216e37fc2be83850166139c2768e21006624d40538de50dee1aa46b4457d843200cc26184b10bae000400281d30afa17a439389b91cb219722ebc0330962130c10c87950036223c4dd802b0bb6000c0d08721144624d47bd8999160e2432134c01b0422234c10c803301ea26ec1628d1f012a0f9c032807300ce0d4c1a7844f187e0bac24285d711d2130c0d18a21082a0b4c50d8b2b17ce29ac6ff896b04d2212411b86188baf006c10888230432223c2218d1f012a1e5401980f5028a0b142f48ab71ad228242eb8e3716562ccc61c90571aaa0a6c0eb85b38e8204ca108c01b0432223c2218d1f012a1e5401980f5028a0b144dd88d510ba08442d9818b146628c451a8c39192234ec64a8d31131e182448089031c0231243a08ab88c13264c4cd893912b625542768eb30dee285a2d9c2c50432051401980f50f2a347c04a82110036217444789bb00e6019c2de860911d2068c30785b312523174139460f843200cc015801b1202240c6248d430e821edc5778d4514d9182610c87950b7a006c42e888f137600cc2f48a090c1216cc1378a6714d6344c698829b041624ba2d9c96112b616ca304c2190f2a00cc48089030b72312427387411e2917a610c87950036223c4dd803309da241480e9005133516f6019846108b208341048a0911f209a2108c01b10ba086444789bb0066130c258896312ba16e44c985b317ea2fbc6c58d310316084449345b992023d1a2d9cf5b1251163e00d8d1f07ce38e22c4c67b187e0d4c1a6809f05fa33ca10cc661185a08622b1c2b31a322f1210cc02b016e30c410c439392423c1a174c9051449086601580b70cde1aec10c87570f2e161c1c986470b120ba42b188ba8b1300ac05b866f0c1e16f210cc6bb005602dc337821917a23a1a2acc213042a155e6e786f7167913e648b8d80851f0a3414780b28743083c1068fb885ab0a6c4c8829885a7263c6288fc0859f12a425a8ab084bb04dc7e24219805602dc2ab411d9256) (q (ReplayFast.packedGroup 6 0x240c2b8892b1b5a18d210cc01b0352379c1c74203803601dc03584f114f6282c54b8c4914c242141ad90bf043106ce00d806b01021d545f4889b112a261c5a38c4912da29242788be317b6079c2e6823d0365071e00d84db09aa133c25e80f701c21d545f4812f05ba071c09a81410276080c55b8d4b15620fe46238a891526004418d835b02560d9c1de8881044a29b453885e516a1089600d8a630eaa311c2a18c05165609bc077824b09c617243c481a90c6215cc8424203803612f407b80e10eaa2fa4474820314d629bc6988be512da261449589290dfe1bcc41280a68407006c09a84cf01ee04bc2018d23110223a409d814109b6135425e875505ba0384690826f035a311c53d8a0b151a298418d824b0d22370c0d48be1210a209411941c78036136c26a84bd01ee03843aa8be905ba062c5198a31146a362c61c8c911a7634c4690826f038e08941018ab71562293c54481e7063641942f2823e8407006c26d84d5097a1d545f48413040625b42e68987131218da112c01b0eaa12f461c826f1922000400282030a361a3c7e84203803612f43aa8ca50362104c4318dc31f963744379892a838f006c51a8d5319321d543858fad1c3635342c74181823e03dc0708203030201940c381af089e1c3c11281c7151d08ce2b989011699089600d80f7023e04bc0c0806501c206bc227835304061c3c2298c8d00d612f43aa8be9044a19d40d48863046629c40e382688467006c03b806b01ee038410184bd0eaa0b74690826f046641345f6868f11ce32447b7851a84d30c4468785e508021f8c2428d4a8467006c07b80e1097a01ac3aa81a910c6080c5f4812f05ba09bc81282350eea0f02112c88104d218b20d9c1b3154217fa0d7c01b00ee01ac10184bd0eaa2fa416e852f15d22b9c5758c3918aa324469d8c951a62348413781af0cea35dc43190250f120b8c82986ff1c5906be00d8755113622543f18a0b0b9a08f42ff85a30b4a3ee20c0c01b01ee038408f8203097a1d545f4812f05ba08cc547840308ee0bf40c0818b028204ec1a68311035e14bc229822514ce2c2c5ed8d2104de18ac2d5868d0de615c46208cda8b57114c25e85ab047e20942b989010b6636a2315c89b112a3124271823e844b006c229813b028212f43aa8be905ba3254112862f0352218c3208b0d0b5626644cd89390b7116ae00d87890c5631b42d589250b59190600d862f192a12f43aa8c39192209bc812823f0c5620943cd462f992a1b3483242258282226c44a862f0fc6352c1128939123a265a0d7c01b097a1d545f482dd15d2330c61c8c55136e17946908863210a31245328a0b0a8606bc60285ff07ee138c6cc4181803603dc0978a8f05fa03841018477080612f43aa8be905ba28cc5188cc51b1630e46488c9515da09bc2978453069a0c442f28df1210a08fc6a589030f1e06022f2c825113615cc69a423f80361d545098863210a31246a58939047e417c4b64233803603dc070811f040612f43aa8be9025e0b74119818b026a050409d862d1102301c2f283010a5e113c5ff8355019a02642b2462d9c960ef423b836717fd179600d84bd0eaa2ba45738c39136e32541378863046a30648124233803603dc070811f040612f43aa812f05ba28cc6628c3915da3484137852f033e08d422783c11d162fe404c823287830af40658bfe8407006c25e875505ba020438584670a5e2ba45758aed187231546a98cc501de386c0c5814102763e8c74d411f81ee047c1e083d113ca22dc28980ab1356340c4a389451cbe080c20043c187a203dc08f80ab151e0f743b089e51cbe25f44bc8327159a0f044a886bc823f0f4408f45d78dfe239c6318969125624d42dc42e3803613ec17145bd80361cf43a7895f0d263d144ca411f81ee047c45b85131a060f7472f45b397022fc2271c01b0ae2293c62381e70a86138a28ac5e50c650dae5968d451a622fc428a42e395a618d2134cbf90c0906ce44d889520ca182208fc3dd023d06a600d8a13036635da08fc01b01ee048472f810f066600ec19388ad06d62a3c20182fd155e377c1a680650132358c134805100aa113c74582b9046a179c34b86c1071a006c2a8870b05c6133c0708357075e0b4432c87eb100a208447f85bd023e218c8428de5150a0bd42d9818b0276282c2a18db7071e239c0d48ac68b6728d46628d3115da24ac4b1852e844b006c09d86270c5a282c2a185ff1bf616aa08fc01b0aa216f438582e3023e16cc6bb84ab163a2c8464a8d531a6208942eb45bd80361cf43a7838f014e379444a822d0b790dae1938d03076e301c7da809904d2403416840f781ee26c43208d6e81ef0cb41ea8641065a0254040865b054e0f1c64f8e7901ee279c29a8d8f072230fc1d1836b1cc903de00d80f7012a1c24172874b0f7e2dac6c58081031604fc09c839b028e0e7c5af8c9506d22d8462a83391c3202fc10d90270cc219be4f089a28cc31b34059877918dd0a9e00d80950e120b947eb8fd30dfa2dac1b483c7054e025232dc32d0c820f543234649996a131a153c2a71fe5191e4f58d6e8c830f44196461985ca0204384821c8c2f1c2410e821b0c2e3a040f580490b55185e10e821b1d021b442d546158ec21f5a307c8cb18360e446c787eb10ae0e8a304c01b0a8214fc6cb457d8036284c3a7902f132a) (ReplayFast.packedGroup 6 0x2b745268487028204ec5058aff137a0b942ff80950e121efc5af8c9516c231547c980f5181a23643f688810aa61a742e5856c890f13241fb8487091a244c0f5418d831a24921d5c9e51f263d2a0c6c3e7010f021c1e888a4810f0eac452892513aa0eac45280ab10161bc40438a8f07ba24b2043c9d9124a17fc16e87830f762dac6618d551b162d8462a8c3901ea05142708a7303160f747e3803d00ca238425a86a3010e004400c856d0b8e2514603818c928b306c13d8367025506364ec80ab031a361c28b8499093a3abc42d812b0fd6032c1948d48831b348c4648e4f1b6a34b41b2818d02f924b64a88a8f1c96232419982ff1f79202e1d58d090756202c49285ff114a02ac16e80f50f061eec5b58b6516be362c6aa8d45192a24b446c8881180e1fb44208a8f07ba2512420c14509c229cc71b818b0c723e5c73e803d1082350a496c3ab124a17fc45282dd10161e0c3dd8b5f192a2dac6aa8d8b16c23154055892d151e0f7446c8951980e251647d83011f7924b607a85ff0a2a1e0c16e814509c229cc0c58f97007a2f7400c87ed0e9d24965238a90914b0eac7c98fd6909f17fc61c80ef05ae03d413987470f061a740c586390c6e019c10683150b922f14845469d81ea17fc61c826f028204ec62389ff0d3a312452f8af51202154c51f848f10f120463f888f0901722e440843ab8756274c4dd8d8487570f541d543fb904620a462443ab87d20eaa0dac36d036a0d3a1d5c3ab0bfe0b9407a80950e1200943df8b6b16ca2d7c6c28d8b1a8a32541f087871ee222ec299844f187e12141fd8145111e42dc6ff8253114a17340398a0b17b22c242838f7a87f722ec2998c3f06ca09ec3d58533118230fc405867a87570fa4746436d9a1e0c9c19483ab11f61fac1c6884f07f60bfc200800f04a20db2405c8c910160bf45ba8bf690170ca4464880b07f60bf464f841b071a0d9c6bc48fb875609ea47cc2fd069e0e9e1d3838c90170ca44648ce91015232668784011d5e23162008d2306ca032c1c682ff02550a1e6da8286917f1e540a2888f1a76325485b8253199e264a45dc48105fa0e341d383af0b11197e61f8365071a0bfc1a2865f025522963ca8145111e0b5c07a818b146228d469d8c95193242dc6ff8253056617347838703167a0e3c5eb8b050a0e3dec4cc81d31b4224320ffce530a063d7461f8365128e09ec4618e9d0dc101d60ff8182803701d400d43398672006a44cc92d003501a6034801a892f125c00d451b8a36006a43ccc05003521d6452801a90e73b4400d486f9842006a178c2f1003507160e2801a8e271c4c00d44fb89f6006a383c7070035094e129801a83fb07f400d42cb8596006a417c82f003521b670b801a90d726d400d47e78fce006a434c99d0035219e861801a90c7413c00d4861936e006a42fc8670035217678c801a83e307c400d48579fb6006a094c129003521467ef801a90373c7c00d47f59132006a3e9ce2b00351ec678b801a8d3f1a7c00d47a39d7e006a3cfce9700351e6e6ea801a845b08b400d446b88d6006a3cccb5100351e5e5d6801a8ee73bb400d46fd8dfa006a3b7ce1900351db6501801a8ed337c400d475fa0e6006a3aed085003509c6138801a8eaf2c7c00d47559cf6006a3a9cd7700351d46742801a8e9f3b1400d474d9c1e006a3a5ce9b00351d26787801a8e872fa400d45e78bce006a3a0cf4f003504ae095801a826304c400d473f9c62006a39ecbc30035060e0c1801a8d171a2c00d46838d06006a342c6850035178e2f1801a8e6f1dcc00d470f9952006a374ccd100351b5e706801a8d7b36dc00d45998b32006a35dcd9900351ae66e6801a8d53370c00d46779b22006a339c79f003519c66ee801a8397072c00d46699c16006a2f8c5f1003517ee2fd801a81f303e400d45f78bee006a2f9c5f3003517e62fc801a8cb71d4400d46598e9e006a29fc53f003519063a1801a8beb17d400d45c98b92006a315c73f0035181e39e801a8c071cdc00d40ed81da006a075c0eb003517462e8801a8b9b173400d40e781ce006a2a5c54b003515062a0801a8b9f173c00d45d38ba6006a2e5c5cb003503fe07f801a81fb03f400d454f8a9e006a079c0f30035150e2a1801a8a9b153400d41018202006a300c749003517fe3a5801a8bfb21e400d45e590d6006a2d9c863003516ae42f801a8b4f21cc00d458f8bfa006a2b6c5ff0035159e300801a8a2b181c00d44e38eaa006a1e0cc1700350c6e301801a85c731b400d42698ace006a11ec56d003508ce43a801a844b21bc00d42198eda006a0c0c3d113ca342208fc3d101ee047c0c089e511b204be00d812f180e09ec1b383ab03063ed2101c7890e6226620f3c01b0de615c43c7851483030f440c041c785fa11dc1aa4181835206040d9c9df1a1106a63348e2e8303006c08f84bd0eaa03dc09782dd01c2060429384d509b6071c040806b00ee061c0d98ab71a962ac4527822909e22a240f385cd063640dc5e082031fa234845338a7120ca179484281a88407006c3468d590352209484241b3803612f43aa88e9036629ac5378d3117ca25b44c2892b0b4e24a20d9c01b11d2136c26a84bd0eaa0b74690826f036206cc10188250ae624044948bc1178e32446a2896d131218e2101c01b00d612f43aa8be90406173411e82190de6)))) (q (q (ReplayFast.packedGroup 6 0x29ec51e81d30441208623381450f2a13840a182c5096e12ac7b8818b00e61bec2e485cd1bea29ec6238a77143235a45468bf303aa24147cb831f144d1bee2b689670acd1bbe0a2879509c20b146898d3b14e60a7c31981d50b92173465d469d948e1c641df85c51efa39844a48b67047911060d683e307a2110437d8a8e8acb2abc64f855b864e397a220c32f013e2fdc04c8333049a1592197ce611ca20c9c557855a8443084c110821a835b0f740b7808713e218041728deb0e262d845b58b6516be30e46488cc3192a0f8c19780f5097a09bc0e588210dde135426d8de9088206b4308822c835b021c30082e50e262d8464881cb187203d41398b5f192a31540d6868f0b921a74010856c835b04ec043860105ca1c4c5b08c91039603d461c826f04e62d7c64a8fcb186e1a340d6869c888303d41728441010d1bbe30084bd03961e0c4f88f970a5e3234229823f1bd2240c51f4441897a1c4c5b18d3116ca35145b08c390f0627c4300852709aa136c6f4880b0c6e1bbc2e485cd1f950cbe1978441104305bc04389f11bd61e0c172871316be32542708f9716ca35145b58cc31aaa362c5b08c910c02072c29784531bd21da471b85f5108111060b7808713e20f446f5878305ca1c4c5af8c95065e13847cb814516d635546138a7316ca2d8430084ab096e110407380f31722297c549824906b61a4434789370b9208b480986b784662262220c2e5010e05bc3898b5f192a2d946a28b6b1b162d8462a818b007a1102197c16f010e0f441f1832f10421adc0c280870e12119c0b789f107a237ac1f182e50e262d8c6988b651a8a1e0c46c8881180e1fb4405482193e218045ae84cf11b2301c1808fbd103b0c9c730480b8c6e18e42e485cb062a3ee235bc16f010e27c41e88deb07c60b943898b5f192a2dac1b4852b0a461adc0c3813b02820cbc38489ab043a37a43b5c783147e26643668905126e40fa197c3bf065d1ade0b7808713e20f446f582e50e262d7c64a8523096e12ac1f18b651a8a2dac6c58b6118aa062c032832f00ce11066f487830c0228fc4cc863912062574439432f9cc20c9c0ba8b671c6a301c725416f82de0cbc7c98a4710150cbe220816f012a0b5c04384e301ea1c24030877316c22dac61c8c551922362c19784c510e203ec43a87a310ee09bc3a3897f0aa6125439880c50ed50cbe04a82d713c234246f580f5028e0f340c5806511b2304c0bc8301060721746c7416f82de20820beca471f3505be1ee8441010e12f4271816f07a222dc1f1881d01ea0b741e881450f0a1eec5b08b6b1872362c6aa8cc304e609bc0c58eb100ca005426784d901ae3dc40d18a0881af22dc18180d7077a0d9c19740d7916e05f41b380cb193e31e418080d682df0f4445b851307c6340c0b78135077a1f1472583671a5a0ca417e8db3001e1fac20d8561100505be043844107a2144c45b83e31a0612f416e84e301ea21fc233870916ba1dcc5b08b6b16c630e46488d8b1a6209bc0c58235091e1adc032842508662374495833302de238c17f8db31b1e0d3c23e8dc51af121fe22083d10a2622dc1f1862d006605bc5ff847708e2231235bc4f316a62b844748b5512da1cc467f44418882278442d8a471f261ada42dc9e100c23e02410c9df148e3472220c3dd07a20f8c2208c710df70bf47288e61071a363c5fb83271f6913367288bf6888322dc37d84cd193e39841938b8701523ef423e8d2d0602110237dce5f01260c9c7da80a8899b0efc7308303864e2d9c71a891082f3304c45783011c29021e0bc83d1133a05e404389d5148e26c44df8ce6810f26740bc8087124a048c1f183dd015639447308bf700760c9c5c3834f089e0c046038e6b11b6199467689b910fe35241dc839100b610ec070840108fa1274181817905ca1e0c3dd8b6b198614bc5af8c951f2e2d8c6988b651a8a35545b08c55010e29cc613848b099a1bac37786fb0b821d4429e856c899b1e0c41083f3120a133451f892b125e2b6444a87f116ad20863f2840f125623fc481882103d21fac526885b160a171c5bf49b9899e138468149b78b9618c24dac2e50e1201fc10e455b97ee398419381751a06156c05b49ab8e12086a408cbb10d26240c497881112552496492899d87d205e24c8c413125519164ce86451321267630190ba93231ef43df87770efa190459e41b5836a392a4bfc7bf18ae0c6a4b0c03b1cc125463d588fb06a525161dc836512f524b61408978922729ec52643ab8bca16ac624417982f20f341d548bb93d235ba1d5c17907560f5445243ab82f20f54780417982f20eac1f3844b80c228021d5c9e90d0e0eaa0bcc8f305ca021c47988a5004a274404a870902460f843df8b6b16ca2d7c6c58d551a8a32540bc8785028a07fc48980f30312112c45d4913828a3dc40c580731177051444790b71bfe094c2e585cd14f6282c5ea8b091ef625042738495053d05e638b818d17ee397c0bc83271ec63de472d48a580c23f5a0ffc9dd03fd06363ff88bb1c25021e04383e3010e0f340c6808707ce22dc4ee88d890171e842c9cc310b251a8e0d287030439121e4bb8d68831b021c1e6808707c6021c0c683e7137a17fc17280f5012a3e4c4f3870908d201fc3df83d916d62d7c6828d8b06d232543c1818b043a117410d8141027606840d28c4714f6) (q (ReplayFast.packedGroup 6 0x843d78f1282eb0a9c0ba8e60860700cc41182dd111e06b41ea8501010e089441d89350b960c6c5938b1d1542362c69d8c950baa2f8c1ab89691ed2239c48b81351326043c0c5878f0f12010465142dd835a00cc1ea8501028e01fc0438f7f05ca1c240b78b6b06d20b7407080f503123fca16ec0870066051c03f81ad1efe0b940b78b6519622dac6c58b61192231543848601044a25fc2e485cb0b9a145416e88d51116189c0c5807300ce0cc43a78bd711ca40ac39f42dd8066021c112807f035a3dfc300814705ca05bc5b08c550a2a1c244bf85cd0b962dac1b48c9107aa208c41483fb16ae2bf41988bd30592154c010821d089e3f52160c939142e13b44cd42a78a023f5461f846d0c5108f656e820307f5089e32e84591789084e624855312021a6a101c88f044a24d42e58cb30baa25a418d848911d203e407a84c6838f2d940b78f7e835b0fa4019416f8e121dca0a3c60b006504764a18bcc821f22142e58634820b180456540938b921e2449b8203168101fe1f3803280732bfc753403380663e4c082866500fe04143328e2f078e00cc7c9810500720c2c79c866511b622e4458825911560c0404980f5007200cc082866502de3e4c1858f3911b622e445888ab04b20c04049810f17ee02d41728087012a1c243b98b6b06d20ce403286a3043a086c3f6888116be32546c5818b073604fc330410f91b6096418088b111720c0c70a40939b1e0e3472f810f06ee127c24c809311fa02b2082c0331e0200cc7c981050a023f64019816f1f26047404380f905ca1c4c5b08c5510ea2d8c6988b5f192a2d946a28b6b06d2362c43880950e1218044bf85cd0b96172408285010f0600e47dc87f3028e202c09a8141030e086c10e81d10ed610c435f903e828f17342e5889b0c4e3124095c3310315047601c80331f26191c019803902de3e4c04a808705ca1804389878316c22d7c61c8c91192a041410880e1023a04ac646845907da2a945588939096225b41378919091e265a095c03302de3e4c01c8105023a084407082e5010e1c4c5b18d3116be32545b28d4516d60da46c58b6118aa180404a870907da2a8c5558aad02560b94428897f0b9a0cc410d821d0d460684113412b846616cc3ae889b1202213c4b1892a823b14041088e5f01260cba082c2e5010e05bc3898b631a622d946a28b6118aa1e0c3008033012a1c2401c8f93067222840a3880b0466239449887f30a2a038407a8189054d01fe6bf859280730f6445a80331e0200cc04a807f08d205bc04382e50e12180438987831aca2d845b58b6318aa362c1b48d31136a00e407a86a30342062c09d814114162bfc2a985150ada16cc3ae85c9129900e6019806102de025403f80870c020f3428082e508d21c4c5b58369135607444da819f16ca35143c187091aca041407080e701e619dc0c28d330722398c387864b06ae1874116869706661a643598029007217043f5856f100a18cc3f186bb03b6282a082c03300c214046df81d1033e0b94043816f0e262d7c64a8b6b1b162d8462a8095031604d409d8141015a187415f82a9046a1b0438786df1a66397c09081050a7a16ec2e088d700a60ad2082c6010ada1af4313903f08621daa06fcd330e1e1872065cbf715e100ce1ee8033035a291c1e88e2e8067021c06f84bd05ba138c07a81ad148e05bc1f1803309c21e540a280cb08ce14bc5748aed181230e466286f71ee21eda065c4e105ba0f4438c83bf020a1714065852f089e2ffc1a983550016144418086950479032e07a8795028a0b742708f15046e2ba45738aed1872344c662827314e6062c01e8ec2806705bc06f80f505ba021c25e83d1035a0f8c271803308ce04742978ae915ce2bb461c8c5519223254662827301de072c0d280cb00ca2fdc0c580b50282282c57f85530ada14543128f970eb9032e06588f9151d0476043803308ce291c25e82dd09c603d426784d509b6032c032809f17ee024c04c8333016a0d9c74583b7077a343c1a38881084e033416081d103f64114360853d023a295461c88791f5e32e208ec0f50d46084c0d081a31a960fe46b4869314be29ec2e4878910f2050459586368197291c68d88db180e032c180811d0e1a1f1c1a7885d1a1e0ed431d40cb948e17142e18c07187a39cc2b0855d023a0d3c1998e8b0256144406686e480670efc01981c7151d00ce5238719077e171422080330c5a032c018812a8883291c38c83bf0b8a041460388b316ce15842ae859706663a2c7ff40df81be05bc22081430f49037e26681ad02de021c06f82c5028613843ca814507c61a74233852f15d22b9c5768c911a2634ec64a8cc514e63e5c0e981d703aa178c0328bf7031602d407983a914163d6431945e3828a1e545238c310b8615bc56f86388acb1a6443440df835a291c1f183d10aca027c5fb8333049a0d9c08780df1a4e178a2b2c565151e0cba266c16f0dde050c26687a5835a201a377c4cd035a291c6bf88070dde0c2c79c8c3120ba1be472f800f1f121e92403ca471c5d1bbe40384cd835a05bc220814307c613340a1869d08ce0b1404384b70956291c2b288411862170c410856f01ce03cc0c486ef14a60882410c087096e12ac2e185c50ade14f43778b1d14622082420c46709c210940ea890508fa29cc1a98a770622289a110cd6919c2) (ReplayFast.packedGroup 6 0x1f9a09ec147066204f211ec81d0b1104f65838b19006620a464c820f058a04740a38087044a08f409e8ecd0b020b5c18d85150bba008449b8969123e248410e423d8fc62c1c58c823d0002160416082d78c0e19646e8838f03ae1bdc3c98ad485830c6c2ee878d126e1c9c397896903aa0a7c47484e71a9505de0b98177001d08f657e8b19188e1a7c0e987270bb9037606e85e6844f1774348868f08f5083e08e807f00660fa41f083d502f63d8c7ea81ad987e0d941c64039926a174c4b48a0b007105d61f083d502e904760a3807f0066021c0d682d7058a051408e80e701e603d410187350246181c32c85f31efe28146ff86890f2a2ccc11a8d5a8407062407a80e7028a0b141f08225041e080c531806903a6089c7bf888f0f2a23545d38b9b1aaa34ec51c829b04a639fa113c7091e1a1e1429b420381e605141128a8315ba089c44788d5173a2e6c5cf8c55192234ec64a8d31040642dc6ff82530be208f462488e50ff6072c20582f2847b1e54480857b0582264a113cbbb044a3dfc3848f0d0f0a2d945b18537196234c40eb88d511163e343a2420f87c203d407383d511a2083c4b08068841f05141128a9707f6172c0958f7f126a37fc5958c91109a32cc244835a82573c343c28d3e823b0b5c0a282c5028e021c01982250256138c08e888f06661734107822711aa0cc47208ba6841f00cc043822505ae04ac271811d066617340a3823d028a0b14411882907f62bf4198818b146628c451a8c551a76326428a90b7060600040e985530e063c8208ec033010e08940a382d70256138c11e8145058a0f541f082dd023a0dac0c58331046e173418d8b27164229c46aa80c91a621fa4135835d03460804107820d152a35a414c8433125d0dae08e8afd05ba00cc0438225028e0b5c09584e3047a0b141ea81ad146628d46628a1f18aa32645b28ba50a2a0c6c78688d50b9217344f1833106d625dc2a58b3d1eba113c159436b89c6315428a8c390fd22f541b581a10a9a36542ac411d85ba06b401983d50a06021c112814705ae04ac271823d028a0b1408e8f71031601cc1bb831b164e2c8462a8aa114e234c45b08b9d17c61fa478688d51b9e278c440874511ca25a474f892886ef2eec5eb82250b9217345058aff06d62e745e088d51116187c311874511ca0ddc346870308590dde5e08a7514161a4c50286f715a20a6c498890b191a28221b5c4e3187232443f48943067325a447387e6847b1f84442823c823b2f5c27182251466287c61c8c5519222e943f4831b11aa1cf42e4811d0e890b76043812b09c60b5c0a282c500660f541f08147044a23444118829047a0fec3f18de515322f5416e818b066208dc2e6831b164e29c406487e906b90b762718145058a28cc5188a35187231546488d3b19321fa418d8253128617344b48331123e0e4a11ec145058a172c18d8b27163a362c5388d3b1ee2062c129810f0c8601cc2c18b01000e2afc109c237103504ae16b8145058a06b40a3807f010e00cc11282130246181c32c8f7f111e04ac46a8ba717362e7c6c58d3b1a623dc40c590b71bfe22fc66785cd1272255c1988dcf125104ae16b807f035a084c0918f7f0f2a00cc44780870cb2181c0a282c5028e208c414823d07f6374459e8b8b0dee133c27684e70a66113c1b58f9f1bfe2f2c2e68d8b025508f616b807f035a084c0918f7f0f2a00cc44780870cb2181c0a282c5028e089449a85cb1bfe2cac5998d4518aa362c5f885670316264c03989030c99084e16b8145058a051c0438033044a0b7444783330b96173411e88d5173a2e9c5cd8b9f18aa362c69d8d310a2a3dc40c590b700e60cc43628a0b0fba2bfc109423d8066021c11282d705ba0ccc2e685cb028a0b140a3823d03160cc41fd43339bfe310c18d423d806620a441182d705ba1e544478145058a06b40a38087044a28cc5188a3518aa32446898d3b1932145418d823d216e094c2e585cd14c60cc418181d31d5a28e2181cc471a8600840eb86f704290b7616b8145058a06b40a3807f010e00cc1128f7f0e123c344bf8b6116d617242e585cd18aa32446c585151ee2062c039833114162f5c57f82c90aa61f9c80a873e85af00cc1ea83e1035a051c03f808706060b5c16e80f502e90b5e16b817486070f541f084e302e90b7601982dd111e0f541f081ad028e01fc0438225060623545ce8ba7187231546c58515063617242e68175044e298c198832f0316050462342278066021c112888f11aa2e7462a831b0b9a172c2e48515173e34c45d38d8b1922051c199818b00e6019c11343338b9a172c2e48033111e021c11288d5173e34c45cd8c95173a324461c81470282188431282270a9e03bc2a68c490cba3744059842f1695089e5058a7b15fe084c2a5873f044e0e3a181c03305ba223c1ea83e1035a051c03f8087044a208c414830307f60ccc0ba8339164e2c745388d3b06ee062c03383310b9a18d431b878f1a850dde1ea850107c204d409d8141188e1ac40d08c3f08da09ac1b282350bd90ce65318515063617242e683310316050462386b10a9a113c61f86bb090a1bdc1258b0e866700cc18183fb14c62bf441483d507c206b40a3807f010e08945198a35187231546488c990a2a0c6c2e485cd066205d419785530e061a8c1c2881b1f5a11642588c36865f))) (q (q (ReplayFast.packedGroup 6 0xe41483fb16322bf4113800304250326090803307aa0f841f4807f047a2fb45ce8113041e021c019822509c60324441893511aa0c7c0198b9d010e089408980c9110623543ef811d028e083c1628b6102de198c5198f7117da04841ea807f0b8e173c0c6801100e606840bb818b0caa083434c8e868193021c271811300660f541f0820f028e0894065831b164e2a845388be30192222446880ef0f1a24dc36740ef858a138c3f48bc1027a03bc47289691302249c49487030aad03be16284e30fd228cc7b88a5518921f8c6238331034203bc0c584c319aa36946a540c9858a138c112831b164e29c43f48a331ee22fb45ce8a550886235441183fb0fc62a6406440cb810e138c1078033028e28cc7b88bed02260b1411280cb0d221a3c3c6893705a612c4261820b051e23944b48be714e2218c2769010851f222416f85792025082e5f68b9d044a110c19c40cb8b8e021c271811d0066051c10782c516c205bc3318a331ee22954090811307aa0f841f4807f044a032c44488d1027a177458a8b1b16ae27fc54c854f002201cc0d0835f0a2a05dc0c58b27164a19545388abb1d0e335434c8558827b2f0453a8a33058a04dc11b818b05aa082c1048fb88197138c5b0816f0cc62f045ce82250886235441183fb0b122c6458383290e3617742c080b5046e0cdc5fb80cb1a221fac2278c3f08e6363c24284f506e200c4199863c8243044c01983d507c20fa410782c5023a051c03f8087044a22043d587ed060204842718cc70cc604f45198a55173a2fb47b888d510460ba41fd87e3160e2a642c0833906b60c6c5938a710fd203261ae80c900e606840c5826b19aa397414740c9988e3b3411b80c886b70fec58c83370bb90ce63c6893705a6264c25884c30b710cde1fd88231782138c3f68225016a08dc2e88bf7019634442b0844f187e171424283338dd60ccc473881b125629bc48285b917ca130c3b443339ba22cf40eb879315a10ba60198881010e089409e8b9d11aa2fb403f811d07d20f841ea87ab0242138c089820f126a0ba418fc31b163a2a845a78be30c2225a426188e7122e0cdc6c042e9810e044c49a80331102089409e8b9d11aa083c0a38a331ee22fb403f811d07d20f841ea87ab0242138c3f682c50b9e063403981a10316083447387030a9a25a45628be0841b24d42718225051e09ac5378be5196625a426184f8831b174c42589351046138c1128c47151a0c7c0c6851515422c945f18abb196625a46e784c30cba245c4868a24831b174c5058aff188e173c27180390aa62f9c3468a7121161fa4261865d1b9e2434174413d810e00cc03f811d07d20f841ea87ab0242138c4408113041e0b140a382251872315418d8515031a04f40018073034203bc2a68721098633dc2ee86f71d6a2c64486413d831a00cc043822518aa01fc08e83e907c20f543d5812109c6145429e831b041e0b1461c87e9028e044c663866306021fb4440813d1ee20b0405a8137046e17445fb818b04d6206c1a785bf034608041068dd10aa60c442b78af515fa2bcc67083fb121a10e440b42c194162bfc58d82c10bb904f60c68033010e089462a807f023a0fa41f083d50f5604842718515192230e43f688810226083c1628147146228d450f8d13174a235441183fb1bca2bf409e82138426154a0c6c033010e089462a807f023a0fa41f083d50f560484271831b041e0b1461c87e919221fb44408113028e24d465985cf12d2130c473818d00e6068413582dd03160c0e66a828f206a156216eca31143e32545d28d81122e1cf20c6c0870066089403f811d07d20f841ea812109c63244089893512d2239c62a831b0b9e145410782c518721fa43f6814700720c0c0338f7115ea2bf451a8cc11b9e3264159412186021c5c0c681210195044e01983d507c20fa410782c5023a051c03f8087044a140c46388c105ba138c0b98bf7001e0bfc77481c706661c240b7897f02262d82199c9e30f3a0ce46c98535129630fa0e3c46d1f55044e043803300fe051c08e820f058a0fa41f083d5038e3dc44638503118205cc00780110666044c2e885c717ee0bfc774835b0cc6278c3ce864f1ca63bcc4d6435b841e0b14043803300fe04741f483e107aa0b742718147044a071c7b888c70a0623040b9800f00220ccc0898237187204dc0c5826b0402206c0b78b6b0a66355461f829b06ca1e04726838f12662bec181433380660f541f083e900fe047428188c702e62fdc460800f05fe3ba404382dd09c6083c1628147044a20ec19985d30b120c6c6878c5516c205bc19c417382e642ba089c2dd09c6231c2818225188e282c5cc83fb15fe2c6c089831b164e2c8462a8a711a622d845ce87e902de23546e7866313c61e7445389ad100a203449786eb0fa2394c39b86951229044e16e84e3118e140c46082250b8e1774396830316c22e740b788d50cc6278c3ce88a70c9e26b432a88050b0e05cc48a8bf7001e11b40894333810e00cc03f811d07d20f841ea82dd09c6083c0a38225058a071c7b888c70a0620ec2c48d0f06520ce4384816f12fe2dac299836919b201cc5058aff06650ce633189e30f3a26b448a858707810cce2e3884906062d840b7866313c61e744d68ef30c9d0c0e648833885bb231c11e41c7998a071a16bc0f503190b063478607126e) (ReplayFast.packedGroup 6 0x2043ca8cf91f5a2adc8138fb305663c1c59e901d046e17343158253130e2cfa09ec9e50f6504de26984ab0a5d04ce01181b30006020401181131392119c2a8870b058a138409081450f2a062c5198a31146a331462a8d13192a3264576829f1f2e0acc67c852f09162a7c25b87e301de22542de4121804606a2060c0030e1602041628c991a62086c49881d511d2338451e80c0823b119c16280030e16020410d81d5056608744e48c5519220c6c28a8ca50a86260c2e8822082272ecc3d940ef9ad2352c6f2875d0197172c18d402387d20f541f38022813f27a43b0853b1e4a36fa011c09f004a000c04a870b0102008c07c80f301ce20c447981ff13a23bac3c38b65196211447b585410bf623540c28889110609dc29b40c989221f92011c3e9013e0ac41628003012a1c2c040809f10620f9c1f083d503fe26ec06485e5004623cc7308d1700762dac5b28b631b161144698818b1ee607f409b853f188e2ebc1d58901125e249c23088f0804703242d585e5013e0f9c1ea83e103fe26ec1628003012a1c2c04088310d0e27a43c38d17024641f45b58b6516c6270c022836908a234c40a281371f5a3dcc0fe8c29004614fc5d489010c19032604f83e707aa0f840ff89bb00060254385883111e6000c04080c9058a1a2c68b812312fe2dac5b280ef1815032616280c8804704dc1f083e70006020462487e31d9a1e7c542854303422c4c17a8022813f0fa40658003013e03841f380f6813f000c04a870b0102032c04f8225138a20c41f383e107aa03dc7bf81f905ca1a2c0b7897f0eae171c19540cb8c16000c1f480cb058a044c07c809f044a271441883e707aa3dfc28186011816080c4408e128227000c3858081013e08944e2883107ce3dfc345816f0c02302c4bf8b6b16ca1d5c077c8810b8e362c2288a688197000c1f4870b01020b1404f8225138a20c407a84e30cd20f9c1f083d50196062c5198a35143e31546a98ba506361cf42d788d50c3e203c5ca40cb8a0604d45a28b76813f032c34389ef0d620f8434389ef012a0f9c00183d5058a02040658225138a20c4299848105fa19dc04f80c9911e051451b409f81961a1c4f783e707aa14cc24082fd0cee100c26780c90d0e27bc04a809f058a000c3858081044a27144188a35143e32646a98ba51ee607f42d788d50a8214fc441888905be2d1c5208b01037608540e981d70b09032616280030d0e27bc04a870b010208944e28831045e062c09b80c911062224077854111ca19a46e386070cb22c342288c55178e159c493890319ed03be09b80030e160204112883116ae312458a8ecd0f3e150c586874918aa181c2ee856681931a1c4f78095044a2714001883111aa2e6c5cf8c951aa639f47b985410a7e0b8c3c680b28183000c38580811932354c698821d03fa35640dd409f858a000c3858081044a271441880f509c61d242a1809f019223545ce8ba7187231546c587e9063608bc0c58dcf0182311a064c09f08b2323400182251062020438580f509c61d242a186691106222416f8c491ad23b342588e92813f000c112883101021c2c07a84e30e92150c33482c5138a158c04f88d51106222462486091d9a0b4c25880c88197032c08980ef13de02541f381748227032c00183e901de0f9c1f083d50a62197c19640ef81960fa41f38d6e8197113c11289c5000620c41ea80cb07d2025434389ed0a62047407788d51102223c1f383e1187e230408940ef80061c2c04082c5174e2e7c07783691aa634c479987c31e4d04760018831138a089422783e90d0e14c44f6809501960f543e387cb0f9e03bc46a8881111e0f9c1f08b7b187e044e33d8e5f0e3635ca077c0030e1602041628ba7173e362c1b48d531a6208740fe8d591262067c4748d330376038452087710315032e2278225138a000c41880cb013e1c2c30540cb80060f5411289c51062235444083e907ce0f8404a8c3f06ca121427a83bd026a03262a284c31d25027e27180f5058a000c5ce8ba7173e30e462a8d8b1a621fa418d8515045e39c46ac8931125e150c36b88e9120a09ac4318fd0810f315443c85cd0ad900d60e6809f006a170203fc27308221452039c29b19e20a82033c13b0b9a18ca01cca8f1c960db41c54033951e06d2001c087000627243ea89c51f25000e019807f023a0fa41f083d50006038416b400380660f541f083e900fe048411e80c91922315461c8113041e0b140a3808700660894271831b0a2a000c444888300721a44347893712d2239423d8c48807300cc0898003110623444448087044a032462a84e30a2a0c6c10782c518721fa408e81470072177458a8b1916ae373c2a7854b058233dc033856280730b1427187e9026e08dc01c8a311a260b540eb81d5026500e627182c5046e09ac09b80cb03162f2c1008d5505a9000e0198087044a032462a84e30a2a0c6c10782c518721fa46488113028e000c3ef89351966173c4b484c311ce0b747b8803900e606840c5830304d5000e0198087044a032462a84e30a2a0c6c61c8113041e0b1408e8147000623545d38b9f1b160da46988f7101de174439081a1058103be1078033028e3dc408e82c5019230e4043822518aa138c18d851500061fa408980cb0bba0b0458a80730342153456181d70ab1032e27182c5026e08dc0c583a104d5)) (q (ReplayFast.packedGroup 6 0x23941798b48828f000c03b806b00d202544e4813d02420f7427080c1058a051c0ba852f089e32346b48a7b031b02d45ff4175800601dc0358795028a025427082c515d22b9c62a8d131a763254539829f1f2e05d40f48a4914a2001c3ae85cd00ce16742b34175800601dc03586910ae2019c6714147800601dc0358795028a13844e482c508a624142978ae915ce31546898c9514e60a7c7cb899703c624d449b860919c617342b3895b0ad904f606080690046025425d81a9027a017602e808f811e398202ec0d718e2143c0df84771b0638d402e8f54827b008c03480950352051425b84ab13920b1400184e10f2a04f40c58a33146228d462a8d131a7632546a98a731f2e051c54f81750a8220ac3b785ad0df61b2430f85bc82eb000c3f180ef112a079c2de41478f2a13844e4890519ae078c4cb895d12be1d4a09ec02300d2030404a84bb03521e542708145096e12ac4e4800300ca01ac03b8e61064e0d4c2278175028e35a45588a7b149217340c6813d03d229cc53a8a7918aa351437d859d0c6504f63ca80030d2204f4738418d8b9a000c2d085a5031a019a0bac0030dfe1bcc2d1859f09f605d20c6cc430df5051e48281af0f2a05140018147125e24ac41285a1031a25640f186d517e6265a0d7c795177e04f464a8f48831b000c41585a10b4a1aec0bac7fd0df5051e34788e7125604f6001807700d605141628bc117962f1c62a8d551a8a0a7c67185cd00ce167437d413396ce301a060c069012a0f8c16280c1000601a404a89d50bfe3bec5af8c9516d6330c6aa8d8b16c230e40118133028e1a140a287851bae062c270813d11c1051e011813317fa04cc1628003018201a404a89d50bfe3bec5b58d8b045e2d7c64a8b6508a2330c6aa8b6118aa30e4382802309c21e1c12e81470e7609bc29783dd0472114c22d90671ad22adc03b854316b21ec42d885151cfa20ac41e887c828f03043c38023117204cc162800300d202544ea85ff1df62d7c64a8b6b1aaa362c0a38135027a062a0a3c02300d2025425c80ab1a46051c68788ad1b560d9c2234147804601a404a84b9015610041b28eaf093a0e346a4885d08de0d1c1a28f54827b12a416284e104ba000c278818717ae33346d8856a82670b1400180c100d202544ea85ff1df62dac6c5822f16ca11446618b611922315461c8705097a263c3b787e904de08dc43085b3026604f42978c8d08a6419c6b480770a862c5c6f2856d1c36177209ec237097a0b14001822f09b20a340c5807709e228245eb89fc826701a404a80c10006008c071c9f103bd0306034809507c6008c0608069012a27941ee802300d2025405580e308e223645ff812f084d038e011840106ca3abc1c6812f0746127446240c1804606cc0348121012a138400184e3139212f43a182c5028a1e5478a823901c6323422980c1031628cc5188c55192a3e5c07740e3897a272400181af1935030604a8453191a138427184bd13920b14001806b00ee419c5048a6714de344c5f281871e2a36c414c879303d2378452488e71ede2ac2034c02301c6038407c80f50266018403483e3023901a6011806108ce275407a80f301ce000c3858081058a05bc0348b6b16c60da46618d31026e27dc41280c0826704cc07183e300462ecc33b853b1b7e105c21d847e8267038c07a80f901c2008c089811d00d2277c01180e301c203e407a811d00d2342208ec0ab171d01a627089bf08ce03cc07380030e1602041628551026632646a9811d043a086c0a28e1b0f2a096c0e9829f00d2282c53c8c491a8a1e6442588951c6d04ce27089bf08ce03d407980e700061c2c04082c515d629dc2978137030a12dc0998a5b179204f41fc8ab714be01a40e9829905421cac124413d83aa241414c82a112561cac3c988e719c904ce10d81d5044104764df846701ea03cc07380030e1602041628c991aa60874159821b04b6074c53d800714822c0468085fb0bf217c41718e810f1a24dc652873317c9038e011811d01c604741f18133023a11a400188370e160204162802317663a440a2818b146a362c64c8d531a620874159882f1bde07f469b8e1b033e14fc4348d09027a1d84496413d88d20acc10e845513661e5405389311bb6337c3038b3e826704741f1811d08d2000c04082c500462ecc7488145031628c451a8d8b1a2634ec64c8d09058a000c3858fb301023eb40a28795028e139c80e411d8046000c0998061027a04740558175116e375c638868511820f7473041758266047409e802300c2119c4ea80030e16020416284e11a2e0f740918b6b1ca22d746c583691cc2062c4d58619064e04d40a281d5081a22b445c88c10fca111c2428516823b04f4011806108ce27540018081058a05bc300855116c22dac5b18d8b06d2330c0c589ab026e0754149811d01822d742d988250ec904f6011806108ce2754001870b01020b142ff8efb16c22dac61c8d8b06d2062c4d58fb305123b340ea8ccd04dd04ce011813313ca04f44798d0908ce008c4f280030e16020416289bf09c20f7414281450f2a062c5188a35198a344c64c8aed053e087467c852f091610343f2413d804604cc4f2813d1a12119c001870b01020b1401184e1050a05143ca818b146228d46898c9914e636c412e8eca827b008c099813c828f0b14001870b028a) (ReplayFast.packedGroup 6 0x1a342b8877d00ce336a06bc0230006010c071805c817f000c040805d05ca1c143b98b6b1986010c4ea804d004614bc267808f0d0a176c68e408f917205ec316404380060134011804307b21072021c003012a0204011805d0e0a0b94026804301c2039c07980f51b3e05c46c7844b1faa20dc17584170ee611fc5b58b65084a10f464b84511fc20d0c36185ae8087008c02e8043089501163bc82468087000c04a808100ba1c14172804d0c021dcc3ea8b6116d62d945b18c551b160da42288d310ede062c021883708d216bc0fe892f1356011436884371026056c0f5807594a21d72021c00300ba0b9404a80810e0a1dcc5b58d8b031604d4026802310ca0a9c04a800300ba1c1404082e50ee62dac6c5818b017e06840cf83691f5a013407b80750faa008c1f68aad154a2d8464886010086113c22c83531562343c2428939096210044b688e30905010e001805d05ca0204382877316d6362c0c5860116c231543b78b631a622d942288369009a1f544d5804302b61d744128ef080bb01741f1805d079a008c02689eb1e950176026805d0006008c08f89bf1392060202ec04d0046191a026c05d079a0132034c9d90c1d017602680231d4a01340a183d11efd0136034809507c60174034804d01ea03e433b8e6106024232026c069012a008c02e80f901c203d408e89c901ce0b1400184e1009a1c143008d170f0e2d845b58b5f192235546618c95011e14bc0c28c8d08a606346138937127232ea047c05d030a01a404a84b70956272400187051a2e2d7c64a8b6508a22dac6aa8b6119221e1c30084e100ba03d407980e7058a309c1508b9114be0924348868f0e5e24dc35b89970bb2404c48285b3156e2de44b484f10092245c2d7404d80ba0624011805d01f2038407a8069012a047416284e11392023c0d481470a5e323407380f3028a1e5406b800302ea29d453c8a19192235142288bf3009a35a449c818d0c0e19640f3838e809b01a404a84e10046017407a80f903521e54070811d011e05d450c8bf31f2e29e46a28a75192229dc16280e701e6051406b8003151629ec18e8575027a01320bac069012a0b1427089c9028e14bc02e80e701e603d40a2879501ae29cc14f8175127205dc0c3899717da2fc46488d450279061e0018575028a0b1448d8919123a16bc3388b0d1a76324409e4177991a02544e4800314f62de45268bed17de2fc40f48c911aa635140f386c9124225b20bacc8d01ea03cc07380031ad20fe453d8a5f0aea09242e48607126e18cc5958d4519222fc40c64147858a01a404a805d01ce03cc07a81450f2a035c27089c915d22b9c6488d131a763254539829f1f2e04f453d8a0b16f229843ae83f517be092209ec795028a000c2ba81e1075218ca06bc4e113920fdc22989050a5e2b9c6898c95053e335c4cb893719c5023e011806900ba03d407c81a901c2025408e80d708a6023a06bc069012a008c02e80f901c203d408e84b7095603cc0738d6912c229ea047c795028a01a404a84e11392017407a80f901c20b140018905011e29dc50c8d3117e63e5c09089970dfe1bcc4ac80a7105624a2047c425012a1e54270829f046a09f40df8eaf08010176034809507c6008c02e808f17f90306297844f17fd023e034809500ba0304011808f026a051445c83dd012a394408e8e611ac60c9c7da8daa811f0b140018069012a26fc04787051a2e2dac6c5805d004603040c5806507ba04747308949064e3ed413d8c071b5605dc34288da811f01a404a805d0182008c1ee876113ca0254728811d1cc225f44bc8d63064e0a047da827b184501760608069012a0b14011800300ba1c143b98b6b1b1604f445b83dd01ae04d4598808f028d035e162818b00ca051c63880d6828f327c2ad8e3481af035c45b88c102e6397c0078c9f05fe1784598413d858a000c02e87050ee62dac6c5822f0c022d8462a876f16c634c45af8c95198635546488b6500d202544e480c109c21e1c4f8813d0a5e0f7468e8c8d08a6051c0c3818d0d0a24e40ba418d9dc625b20bac451000635a46708a81160a1dc451e82f50f2e150c0db89fa828f01a404a82c509c22724001805d0e0a1dcc5b58cc30c022d8462a8d8b1aaa2d7c64a8b631a621e1c09e852f08a6323422783dd045e062c1508077031a2de209ec09509c2000c3b789c9095612dc09e852b024224142dc8d690b661dc42a18514827b025425b84ab09c20b14001822f13920a8429581211206241467d4121932e2564495405d80d2025401180c10242277c77e83dd00b9048609e8069012a272406082c50006138409081450f2a051c0c58a33146228d46628c911a2634ec64a8d5315da29cc14f8f970a5e32342298175127209144cb89991236240c48e88950c1216c20bac0951392000c1fc8d4b14be1d745ef8769049219640f380051bc1051e0348095027a04841ee81470f2a025427089c9058a24e40ba81af15ce2f6c29781b314322fcc4cb899912322254354896d12d619641198dd083670fdc001807700d61e540a2809509c20b14539829f03d2090448941af87ea0fdc001807700d61e540a2809509c20b146898c9514e60a7c1208b7882eb24e41fa800300ee01ac3ca8145058a15c433a89031136265c5fa8bef17e235546a2829f00ce124c2788a0b0f322a0c3ae85411056))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc1a180f11aca0c4a09fc0030236363c4a48c9f1d55038e00080f901c627b409dc003023614ec6df8df71cf1038e001822500d62244000809501f2180406a8119066a1112000c003012a03e4384800100c242f409d808505b61bf45b18d3116ca11445b5836916c230e425884c30c0220dc23485af178a356449789311356087448280e28277000c04a80f90e120b6c0008061217a1bf45b18d3116be32545b284511a8a2d8462a84b1098618040358ed90cda1e0c09e8ed5007604ec0fe81270ebd04ee07088a1104a20ac09d80ef12ba3a0a09ec003193e2b0473c82ff1d4104ee00180e11daa00ec3a5400181f201ac1e788cd00060894035889101f2025416d8709185e2d9465888d516be32546a28b6b1aaa2d8462a84b1098618043c39017000220c422240018f0e13bc0aa8f2b15de407400080fd10e503e600180f9023604ec34083ad009e363a09dc06b01f204e61e7812f8006046c08f82a31ade3b643e682aa81f3000c07c81258d02307a07cc06b079e03e4047822500d6224404a811f0e1620c446a8b9d173e31546488d531a6234dc0fe8125024f11646ba4125896219740f8812381d6311a07cc003024a01ac26183cf044a2244277809501f21c2c41888d5174e2e7c6aa8d5303fa047c0aa87952039047e001866b1d823b245f540f98006126c052867d01ef3b040ce8eff1daa016c02c8081800602941a783010fa501ae001809500d6046c04081690a023f540068199032a36fc07a89ed1742235c15683911b1e1f141b28307087a0a5207ac003023605a40ca806503323f5422785011b7e003404a808f01e617ac3e487cd0e1621ac15f8d33174e07440cf8126810301ac05f8bb313da020205fc003023614ec6df848109ea106420b827d1856095a040c00300d6046c04086811b4e363a040c00300d6046c0798795012a02fc07380850e1611a44198551111e21ac5cd8b9f192a34c40408d59016503ce001816d0cd60662073c0030cfa2b2205fc06b0f662ecc112809513da01740338795111e1c2c41888d517362e7c64a8d31010226644cd8935126e24e4482906108c21922040c06b099e139c27685330c92113c1d9406b800601ac28085330102113c6df84b10986138c04a80bf05b61c244f690bd1df6021441b8b6116d62d945b18acf18720da42288d31135608742d78bc5125e24c421b80e38092098c4b1886312fd02fe001850102d202544f582251066032444788d517362e7c698808f0e16318c49785b9107617541ab8f68811f000c33e8eda8103000c0b48c3f1ef20c9c1a48ed51a0d01ae25884c300d6020400180950586138c234808f00c21c245d5878710662d946b6803708a2241422280bf1ad1023e00180d717661a040478c4b0a7612041d784170719035e001809508d20b0c2718225106600dc222816d0cd61c2c04281990336158c56780e11daa00ec06b88d5110219ca06bc2c3173a2e9c61c8c5506d20c6c22a8862806f08943ca888f11aa2e6c5cf8cb1192a34c4049899b133239f44828935006e40ba064c00310660254234844502da19ac38580850332066c0708ed50e92014c29e87c5076e420c440838911aa200c8108b9e810302046638060810301ac04a82c30f66017403389eb0f2a223c3858831044a23545d38b9b173e355464a8d531f8e266c69b81fd120a0cf2035c4b10986133c047808100d502fe1128085106a20bc16f903a811f2ecc6df40818006025423484ed0962138c11288330102126c3ca888f11aa2e745cd8b9f192232546988bc5094224044c2896911ca239c50886bb20ad0206419822508d2130c25884ed1ad22434161870b010a2b3c2a88563167a0b7c46a8e49173a174482b406b800613b46708aa307d5019e00180a50cfa108c0ce405d800605b43358ec0809b150c04340438b9a311a015c6590c0e1a4a011c85f1285006e20381ba800700ac1e3802b07a2000c1e6802a8007013400189b11add000e026800301ee0384011805d114a008c015805d02460254021800305ca1c143df8b6b1b16062c1cd839f027e04e45b18d3116be32541b48b6118aa013400d85511356186442d86cd00ce1de481f82e3120a145449589551329019e5c189990166266c49a81ab0b71010e0158003010235f2015c04307ba010c001804d0046019c07083e30055019e02183e30046017402189d500061c14172804d01ee019c0558d0b151e1a146eb87830f7a2dac5b28b5f1b160da46a28451192a01ac0c58e1b026a050409d81231c9600e44408c0706da10043f68301076e10941a7834d06ce358c22781831356186403b8b5d034e000c6238a7b189229342e58d9d03d501de291840d019101ae0268023008602ac547800301ee01940358e61025e23247da83b880cf013400180f70046017402180671cbe01dc4f888b70a26340a035c023009a0c9c00180f700ca020471a8fb5151e393a033c05d05ca000c382877316d6362c5b08c390c02010c0268023097a09bc11a8067031604d4035807713e222dc289862c80ef008c00181df00b901ae25e805d05ca000c382877316d60da4300804d08ce2d744d584cf1fe9019e02e860105ca000c382877316c230e402184bd04e609bc5b28d45192227540268023010201ac03b80bf191a114c06b8513011e019c826868f11ce337428d40678006) (q (ReplayFast.packedGroup 6 0x353c5758d311ab1004e2708155114219d43ca82c709c612f40968be717c62f6c6aa8cc3154235142288c951f8e427c7c1852f0c723e5c165842b0092116c3748013141104b627184bd03960e1450984531a9d03de001803700ce030c34080c71d8e05543ca80010a32228416384e3097a1384415883718fa3b0484e80e11daa3c5402c8235069e0d4c1c4844f12f614bc6a784a515d2239c4998c9112d9030e001868101461c6484e819b1daa016c2e140678006000416384bd006e1a0427084670a5e2ba45738aeb1872324464a8c991a62019c03a8825106e030c46d888104b239f418080c91b1d035e412870b09c6072c4b8876913f2245c0ea87931f85030e3858fb309c6072c64a8d1301ea1e547e3875d025a282c49c83f080eb1c2c6488c3909c62f140938931125e284c47489010b661d746a590610fd20ea482b40678006000401b8681088a017e25e84e309c20b1c233852f15d232440e58aeb1a622b9c64a87951f2e017c5e289f90b6631240338e591f71019e2e4905680bf138416384bd08ce14bc5738c950f2a3e5c6898fc709c62ba464881cb15d6326461c8cc3025a24d449b8af3170a20e402f88db1102409405985fb0e06069473a405f89c6072c4b8876913f22ca448f81d508aa2cdc03c8cee806f00041e98003000227bc01b806700be20c408d822509c202fc3ca888f11aa2e745cd8b9f192232543178d531a6226644cd8935126e24e44828b2900ea02cc59e902f10de020c17681cb1aba1cd421040758006046c37f8d59038a002202fc0030cfa028c118805e80cf00dc0008467059a019c418870b00ea0f4c05fc003023603ca03ac22509c21e5444788d5174e2e6c5cf8cc3192a34c4297899912b224c2033c3d301c500de001800109c20b1c01b804f00ce19ac76340679062138c25e822509c21e5444788d5173a2e6c6488c950c5e072c1c2896f1f2e029a027c83109c612f411284670a5e2ba45758c911a6232cc7e09060806f000c000867d006e028c1e990a0806f000416384e3097a089427084670a5e2ba45738aeb198632446898c951932072c01b8823009e27e44488e7c806f000c1128001097a138c27082c708ce14bc5748c9112e223a45758d3118722f1401b80c90eb5013e00184e3196608947e081cb070a37444b8882307f6247c4fc8a2f0f2639f40eb8b370566223c02081588003000c03a811b012a019c3848601000204ec4f6813f217a0eb46c78469010a20dc1ab82eb009e154433687830f6a2dac5b28b5f16c6325c6a28451045a3254698834303fa34dc70d80f1024e1d7c191400180ea019c3008001023201845d58787044a27b45b08b5f017e324464a84ef1122072c4b888e7016501d600180d700ce025416d87090c02030c85e8efb16ca2d7c5b18d4508a23254698807501ee07f40938125025e1e0c69b875e825f000c04a80670e12035c16d8601018642f477d8b631a6203dc092812700022d8464881cb187205ac33681991d820384234826f178a24bc480823e824b32341d940f9a0ca1bd41048bc481ef000c03a80670c02000404a82db01ae030c85e8efb16c232440e58b5f192a2d946a28b6b06d230e43848825106e3b64336878311422e0c07a85b30eba37945288a6501ee03e448284eb147d03e66b48c8d0346431207bc8a1192a2e0c348862f20ca425c27581db0342068c3af40f593f21da40ee906480eb000c033809505b6180406b80c3217a3bec5b18d3116ca11445b5836916c23244384800101ea03dc2348085178a24bc2d789ab120a240402481eb00ea1da207bc0030a0205a476c8d6f11ae2dda07ac0030a0205a441b8ad70421030e06b8067012a0b6c3848601000208944f68c2f03e635bc5b18935126e11a441980c281af000c0338061044a0004300809505b62eac5b08c9112e21c240f98939126e24d45b18d3116be32545b28cb1193a1e1c1c281cb11d22ca406b888f11120a3c4c384450ed2075c418845908522aca06bc22511aa02cc411892109da3e7a033c06701ae03d409d8223025d035e001806701ae27ac1d685ef017d035e001806702360254112813901c603cc38588310f2a223c46a8b9b173e325469880d70cb2181c07b862f133202cc59e89391b9e318a07bc00300ce04e408d80f30f2a035c303888f01c620c411288d5173e34c404a870b099e139c2768533089e2f147a040d78006019c08d80f3111e038c418822511aa2e7c6988b9b192a2e746488001012a072c4b88cb312de239c49b80b30aee4182033c00300ce0492064c0030586138c0708ed500761eda033c00300020254033808f00d605ac3358d7f03363b4c0cc8ed500a205fa035c8310e160894271888f11aa2e745cd8b9f1922354c69881cb12e225bc6598fc1070a24e48308b2915a6116450b85af04124192033c067079e019c419809508d20b0c11284e30002038c385806b010a316c07980c91e0623a407084cf17ce035c53887e881c7000c33e8a0701cd019e00180950002047c035867d00ce029407b406b911e0894271870b106223545ce8b9b173e31546488d3b1aa634c40e5896f19663f0469b81fd1272215c73790608003000c04a806b01f2180438480010236038c03083ad1b1e42f41ab82eb009e19b43c188a10f6a2dac5b28b5f16c6325c1168c951a622e0c09f8469010a) (ReplayFast.packedGroup 6 0x40b48195013202fc17380e4817f000c30080bf10621c141128efb16ca2d7c5b183e5196232546988c7d11aa3cc42338b5d1ae2220c4c580d38956048205fc00307ca029204cc003009e046c0098169032a019401f82250c02000426784db09aa087c23382e70e1205bc5b08b6b16ca32441b48451043608740e88ca5015a3384558824d147a292430b8c0e809f000c000803f0c02004c25e82e1009e015c77d8b6116d62d7c6488cc3192a072c04c84df16ba14bc1e5845b18fa41d483884f7114204fc5c185b88133000c01f800105c2180400984bd009e015c77d8b6b198602645ae852f089e119463e8c4d1dea3b5204cc003002605a401f800105c2180425e804f00ae3bec5b18d3116c2324438284cf09b6135404c80d3017e11943168c4d02663b5205fc125039639c405f892e81a7000c0b4883715ae313204cc03f000227c4027809309aa136c25e860105c2004c02b8efb16c232440e58b631a622d7c3828467013235c40928bc5017f3cfc2d98a128133000c412883701ea0fbc556875c8127000c8434057800642f2027c03f00020b8425e8601044a0f4c02787051df620c40f98b6116ca2d8c49a8937127232446588d311f72072c46a8f3108a63a52027c003007e000425e89f10c02004c0b4804f16ba028c6838ed51ba60c9c701404f8006004c0b4803f000227c4267804f0146142c683900302163b541528dd30afe1872027c4d509b6089417084bd0c02119c38488cf03e62d8c49a8937130a34c47dc88231f3d00fe0018013007e046c02785eb213a304401480030236363a027c00107a6000c01f811b002600040b480e7017e17ac0ca888f044a20c403288d5173a2e6c5cf8c91192a34c402780570c5e14b40498003111e20c411288d5173618bc5cf8d311aa632540328d5907ca313465e870b1a6e154405a8f6b01661e241714057800620c4112811b00260004267852509b61354294821f1ce21c2c5098f311a9600aa027c831044a223c46a8b9b192a2e9c6618b9d1922000402780570c5e14bc049c45308b615f202bc0031062089444788d5173e34c46a98ba706d22e6c08d80130002133c10f84670e1603e469b821b1e62300a027c0031062089444788d5173e34c46a98b9b192a2e9c1b48cb10236004c00084b70956013c31785bd0126015c1f28c4c80af119c3858d370436049c6ac8de2809f000c08d84cf0a42087c738870b1a6e387201fc003000200fc00983d30d020f2c76c403f8006000425e805709c6004c01f804f05b23b94340866b044a20c444788d5173a2e6c6588c55192232543178093070a072c6598a1313f237445698b4b062e0c6462680e10ea5013e001803f002605a42718001097a013c3408ed71db2066404c846501c23b54745852f00a215a415c404f800600fc00084bd00ae138c0098225009e20c4772866b111e23545ce8ba717363244661862f0a5e114c509403f8002004c01f800302d21a0476b819901323b54745805118fd00fe001800109aa136c25e805709c6004c112883101a63b94335888f11aa2e745cd8b9f187231546488d3b1aa634c47e08385039632cc4b8896f0ed2284c7388dd115a623a449189891c3616a45a5803f0a8609c2069c001097a015c03583e500b9015e04780138006000427080130c0204643c3805701a63bec5b08b6b16be32446618c95025a04bc09f8141006e072c297845b031a41d449c85b909ed050600084e100261e1c08c860100ae034c77d8b5f192a04bc09f8b631a621c1425b84ab0a56048663185b9024104fe44b8710825f000c00981190c02000402b80d31df62dac661811b09c204bc2978465001104be001812d025e015c83a80130232180400080d31df62d8c6988b5f192a2dac6aa87050f0e138425b84ab0272119441b8d65024235642dc8895016504e6001811b1fca35740b28c65046a21ea097c003025a004c08c86010002015c0698efb16c634c45af8c9516ca11445b58cc306d22d8464887050f0e13842338b5d026e318c25b81210b72240c48289350b66020c6b489691332175c59e8aa9122e211c1f781fd167202141218220825b000c00981190c02000402b80d31df62d8c6988b5f192a2d946588b6b19861c1408d8787044a0f4c1f288311e6200246ac8e7111aa04dc6318883051d034e4f880d301ef000c6dc40d38006046c3c381190c0213841128bab16c22d945af8c911962325460e89cd1f2e0fcc25b876880af000c0098787023200044f8860109c212f402b8efb16c22dac5af8c91198632540e5852f031a114c22d8935127235a42dc8de513363e5c16f908680af000c000801313e2015c1e98db880af000c00084bd00261e1c08c89f10c0213843dd8b6116d62d7c6488cc3192a072c297818d1ba6114c22d8935127216e46b4899b15520b7c1f7403788ce1c246504013800600dc3408013023617ac02b8e691f49030e00183ac80af000c02b8013006e046c84e85eb01ee030c7478eff055a034a061c0031a5e009c06140f78006004c01b811b213a17ac34086af18ce030e01480678006046c02ccc790b6a09f202bc003002600dc08d909d00021b4c0714013800600dc340800109c212f41638067018e3b1c4508795018603dc0098233025a113c2328c7d1d82427477f86051daa1c5402c80571c6a073c642412d8a5e))) (q (q (ReplayFast.packedGroup 6 0x34084818f02be340c46b80ba84a3060c0528175017604d40a28193114200c4777863880d700ac00083c9198d00ae0358647050201ac04a81450a02044c015818513d642d405d8539187e022c0af825111b900ae38580c5000221c4447883111aa2e745cd8b9f153631546488d531a6234dc07c81fd024e04941448a130cb200ac8178a851416352c7a980ed06b20be41c3428990e212bc14441138312029405d406b812a031400088710f2a0a3c03580d5022607e4447870b106223545ce8b9b173e324469d8d531a6234dc07c81fd024e284c32c802b10d2282c073c14b0c6d01ae035828101cd01ae03580e7830a423a035c28f012a031403580c5111e0004080828f10e2025416182d309c6062405280e7017604d40ad801100620a5461c8c55192209cc28a838512e221dc209855315ea2bf4660890d17150a560628b2b1dde2bba147c095018a000443884c5095e130406a8113111e07e4385883111aa2e745cd8b9f18aa354c6988d3701f2049c144c3811a96125c015875283f3062407381eb022a056a0eec181033a07740848190818b000406283d7051206041478295018a0004030816b02ce07e402983c31fc1015602a8598852b031400083d70512060414a816b051e138c00084c50202031443880950e120b6c3df81f302ba02ec2348b6116d62d8c49a8937127201943aa8c3918aa32441b48d311f72086c05a80fb10ea1cfc22e882721650a561478001018a0a241eb8060851f0a2400080c507ae000406289eb07863a42144c0c507b60002138c1b3017509ae0c08270818b031400083c504d60a1645c82778302236a138c16b02ce022c0fc426b80020f7c062416780f602ec0b3818e8403062c079822101af022c0c74075858e1384000887108ce14bc5748aeb1986324464c8d3101ae01d2062c0c504ba060400083c904d60316119809504e20004438810109c6080438482db03e61efc4bf8935126e24e45b08b6318723154698826f04e61dbc06281a30bba2c541fc8b57104a049a100c0950002062c10082771afe05ac05d8755011603340688b6f057234ac27e863e84ef09dc14089eb05090a061e4800084ef062c1008233012a09c4000908f044201943aa808b012e03440678277099e0a2438582c309c60004080887110621d0c3a4853f11aa0a045ce8b9f0f2630e469881271bf90a260a3823311022f3c329865506521652140c00110e223542db80b284ef062c100800104421d540678065028e138c0808233012a09c443880df076e0ef41a387ab10621c2c3a488d50a7a2e743f7880284e3000425d84c504ba062c0c088cd000212ec262825d0316081c00084bb098a09ae12e8181198e062a12ec2010212063c0af8167017509666488c390c021d1c13981a10346352c55b8aff14c6021c39f855284af046c0ae40bd817a163a004c189014a01ea001c003001109160018df8801b000c006424180063c1211fc003103108f6001849a8467000c23c4231800611d2117c00315ad031e00180c6845b000c392422780063572111c0030889035600180d48443000c83d421f80063b52109c0032105084600190a8841f000c84a420d80063cf2105c0031fc908260018ff08407000c831420180062faa0ffc00308bd07e6001884483d7000c84941e7800622720f1c003181d077e001844c83bb000c83741db80063ec20e7c003054907160019048837f000c80141b7800641d20dac00320e106ce0018d2e835f000c7c541a980063b4a0d3c0031d8d06760018b728337000c76b419980063b920cbc0031d8106560018ed8811b000c04641678006059a0b2c00302c905ae001816a82c7000c0b1419380063042044c0030111045600181148323000c643411b8006046a045c0030115028e00180a2814b000c052418f800637220c6c003194d062e001866a8313000c33e41878006199a0c2c0030d01060e001867e8303000c336417f800606420bdc003032505de0018c7a82eb000c28f4171800631320b6c0031bb105a60018c5282c3000c63e415f800632f20aec0030331056e0018c6682b3000c0b0415780062b920a3c00302d9051600181688287000c683414180063212081c003020504fe00183ee8267000c0af412f80060572096c003031d042e001810a8213000c0844121800627d208bc00302ad03960018c6481bf000c63540978006025a069c003032902ee001819a8137000c1f540998006045a048c003032d01ee001819c809f000c65e8367076e0d1c615403f8a7e1c042d8401380f601bc623400180060004009803f0c02013c08d8099217a1c1406f84df01a641d43c188a10f6a2d845af8b63192232543178d3109ee04fc5218b831f2e241449b86090176072c05985b908b635640488837033e31f404d897b1e0902ee3c18f97126e182462a870513e2180425b895d024240bc37480bb0121034e00184df0c020b9c77d83cb16be147c64a866d0f0604fc06940df800600fc009804f013242f43828001023618040b48195033219b43c187b516be325406f8fa901ca034e30087050f6a2d8c6988b5f192a119c5ae84b701a5037e001803f000202643008013009e42f4382811b02d2066433687830f6a2dac1b4819500ca133c10f846705ce26ac10e81d1033e037a05fc70f1a65026600083d30006004c027811b007e) (ReplayFast.packedGroup 6 0x103c56c87eb0902085c10e893116060ca40e980651062084c2c180d3026a2bba06fc88f01be051c2408f6308e62dd41d3815f06a1071e006825f000200943c380950232237c5b18d3116be32545b28d4516d60da43848e7d133626644808905091a071c04d80e7154a2a9c5558ab116061184206840f1f5a085c498801303a620a42c189b7168d097e0068001004a1e1c04a811911be2d8c6988b651a8a2dac1b48709099e139c27680df04c2046c3f285330996306c7318461081a103c56c87eb042e24c458188051d3a075c14981d31062097c3ff40df9102223c06f81731182051c696815f043e3d8c60d8ee90fd509860068001004a13b42738787012a046446f8b631a622d946a28b6b06d21c240e380e704c2026a144c29303a6097a130c4ed09ce2a945538aab15622c0c230840d081e3eb410b89310026075c14981d31046097e2c18aee838f051c7b1809b16ea2a940af8ab1071a071c2018394801b000403a800d00020f7c47940e78b9a039a006c00100ea003407cc2fd02ae327a006c08b01c6017400080330f2a223c07c88f3001a0b1c09c825f02c20984122c52f089e09140858bfe85032adc1fc8b3d17a614fc32d85070b1d09863ca82c7111e04e412f883100022ba45738aed1872344c64a862f196236a44cd899911aa24142f285ab16ae37945e9826112820e3c1fa82390cb61db46a3826c84c308ec39180e501c2034a12fc831111e119c385852f009e2bac57689011932354c6588fb31a6e235462383aa84a3038404840a7814a05a410f8099014d08864808ab70b722c1c2a08c14840b16ac1d58b07182a17ec2fb861b0c1107ae0de822683cb1e545cd8d3b174e35546d885070c6d076616382d9038b2b3410f8170827317347e3814b0b1904be0098f0714b2114469b81fd188d03e602e800111e602ac019879501c614ac447800d106203e42f285ab011612d408b899b009e2fbc5f886f30dfe34c46a289290a9223c42e48ba90c6215cc579408b82362524730815b0116034a08bc4a9096a16e2027ca57125d00ce0a28a8f009e00ca07cc0e31062000447980ab0a5614b402e888f001a23545ce8ba7173631546aa8d3b192a18bc07c813902c2045c09a814501ca2bbc130825f0aea1d4a08bc88f000223cc00680d30066038410f87950076266c3a989050c56196c6de40f9911e20c446a8ba71aaa0da4000870b01f2046c3b081db1a6608d40cf80e5043a019406940f99062223c46a80f90c5e2e6a07cc88f106223545cf8d311aa62e9c1b48b9d18aa12d425480010e163ecc619892f024e34dc4808ccd1a96311c5d880eb0b9a1ba42b385410d4103d605280c502b604cc17f8d11069e033621e847c818b0294048821f045e3be45c340a7864e162c040400d8002003403ac18515210036000800d099e0f7c3b1402d81e6062c2f48221019a057a006c4cf0ec6133c0e284e1009e08bc0a14001800200341e2802c80bf20946f2402d80ea031401687830c02017c000800d097621c438287b516c22d7c62a8c91192a25bc4b888771f523e5c47387691892029c83281e5092e1d2a03ac00d099e071427084db018a00b43c1860100be000400684bb10e21c143da8b6116be324450986c120ca074430e406b828a0ef41db80ad089238ca017c4db040900b607c80c50002003425d887100d6061408a810109c601d40b0819d017604d40a281c502b605943ca82c7002200b40178f151ff608e411b844f0a5e2ba45738c39192221846898273070a335c6528fd080eb00340358185022a0b6427180010202031402f84bb10e21c2c23380750e8605140ba80bb00ca022c0af80cd019e045c267852f15d22b9c5758c911aa6386c07a4117828a237468783b6822b06bc084818f02be059405d405f801a017c03581831f4d03e600083d7001902ce47a811680bf003400083d703120034062806b016607e402f80a503121c640ce81130b8a00c40ad40b3828a044a035c00107be0036035800d07860002035c06b022a031405987830c02025438487b516c634c45b2845116c2324462a8b5f001a0004438883701f2049c0788d370512284a08ac0c501661e0c30080950e121ed45b08c9118aa30e4000887100c2060c0a28501005613147e087a312e224e412540b380d6061460f406b80020f6c006402b83d604bc0c981e3022a01ea006c095018a00ac30087830e121ed45b08b6516be31546488d45192a01ac0308251001a0a3c00088710c0225bc49a897114560314450878310ee23a414088e701fe2b4c05981d90c710a3e00680c500561e0c30080950e121ed45b28d4500d601841288b5f192a2d8462a800110e213041408383051e2394415886e851f0314450800110e21e0c30087b516be2d8462a8b651a8a3254260828106f617545c18b631a6216e44c98a3f12b213ac49388251fdd0a0606288a10f061804000887110ea1dbc2a1853f01661d340ecc4eb02a61d7a006c0c500561e0c30080950e121ed45b28d4500d60184128845116c2324462a8c3916c62d7c0008871028a14041408a2b12de25c449a8939049621dc4738b2915a60764070800c83b334c4062800110e207644128d3701f21d4a0ecc7690dd21d2c0ec8ad48497040416d80fb04e609bc18d8413046a173461b824b084a297c67e88dc850314040a284c51ade)) (q (ReplayFast.packedGroup 6 0x1c00d87830002229427081190bfe1eec5b58d551f8e029c005800d000e006c3c18001114a138408c85ff0f762dac6aa8fc7014e330c05a80c08017002c0858226816b06bc0068001000e006c3c188a509c204642ff87bb16d635547e380a7016a1c145b18d310002001c00688a5027e14ac552892f120a0b3a0d7c0070002003400d8783114a138408c85ff0f762dac6aa8fc7014e02d45af8c951f2e330c41581af0a5e04fc48d8aa5147e22545a341af8002001c006801b0f06229427081190bfe1eec5b58d551f8e029c05a882b16be32540b28aa5027d06ae5ff810b1c8905963c18f97059e2d1c4828895147d02d60b0818311b6301c05b8b67043d029e01981830e1204642ff87bb16d60da42338037095204fc78380131555006e14280078002001c0b2800707be006c447800d0f0e046405380070b4e02543848f0b022a2dac5b28b5f16c61a0c1b48d451962325469888d51052208c05a86410c06096c04a84cf09ce13b4299844f03ea03942e586310c6e0a4c0a88217199e2642072c0011bca37445ea83fe816b003400385a70036223c08c80951e162d9465888d50f0e351407380a7022a1a0c0528b5f192a2dac6aa8709016a266c4cc8e7d123606ac07080ff01a604d40728253092a37d20d5c823105204647858b6b06d22d8462a85a712fe145442f809d07f615343528245188d02d6053800d000e169c00d888f023202547858b651962235441487871a8a039c08a8683014a2d7c64a8b6b06d21c2426784e70a66113c05a80e101fe034c09a863715de094c2e58cef035e08740d58e10816b029c2678533089e13b4273800d000e006c08a8683016a169c4478119012a3c2c5b28cb111aa208c41487871a8a039c5af8c9516d60da45b08c5515361c2428a885f035e3cdc1c382ef08221d3c122c1d3042d02d62d3888f023202547858b6519622354411882916c634c45af8c951a8a2dac1b48b6118aa1c243c3837d10a202d4320824504b739f435d838f160a1b1a122c095099e139c2768533089e07d4206821703ae0a4c35d863683eb00046a58810816b04642d380950e120df44478f0b16ca32c446a882310522d7c64a8d4516d60da45b08c550f0e00044bf885f07f637945838bd5016a266424680de816b2f5404a888f0002133c27384ed0a6635a406f844f081a264c10b89030511006e00383df001a1e1c08c80a7000e169c04a870904661ef45b58b6510620da4658845103fa235444088831112071c032815f1ed641f405a853f0a8230a46248a3d188e074c10a801b1355071e0a380d3031e0c9c4608aaf0901029e003800102ca029c447800d0bfe001c08085a702320f7c5d580950e122d845b28b5f12fe30e462a8cb1192a172c256809b0a2a23543f981af911e16e44118a3f0fc613b46a540a7800e0004053816587be0092053c00d0bfe001c08085a702320f7c5d580950e1208cc5b08b6516c630e462a8cb11a6212b4436809b106223540938e948137040425f4039842e096c14e4033832e06bc0b2821e800f00cc08d81f5001a00cc08d8e6318361fac19480070072029c08c84e100063c2c04d8cc8814f046c0b0822705fe0d3a04dc033000e046c00184e1001a046400080390f06223c7318c1b0fd60ca44f987091e162dac5af8369192a266451f8933120a01dc10e806507460d3a01cc11b1cc6306c3f58329028e1ffc6d5836702be0822019c007001a029c01c803305c217fc3c187bb16be32545b28cb116d6330c6aa888f09c22d7451f8f971cfa14bc482891b08b623542f285ab075616e45278239184a34a201cc0a7001a17fc00382e10002051c122809b1df62dac66180390a5e2d74055844f02c225447254039801a001c17085ff01363bec5b18d3116ca32c45b58369106209140a38039131a071c6b881608073001c26a84db10620034382800111aa149c05585e50b5630cc4978e71007223fc4808f3f08020eac209832504bf293c8624245814e00342ff800705c213845d58b5d16d6330c12240a7814e00ce07c8032838f22044dc821f0285029e00384b5095200342ff82e100021e1c2708bab16c22d945af8c551a8a3254053888f01ce28fc7cb8e7d133224146668d4b160e2f6406f86310d8e15d4623854301fa15b206fc5c90a0d029e5af8c9516ca1144658800709c200343c3814701361c1441880a71102220c06f87c1043e306c73187eb065236ac1b38365001e25ec17f837281bf1c145b18d3116ca114423381271ae22f1411040a7906239f44cd890511aa16ac110409b830e029a003c007023638ea003c1c70002037c00680250f0e025408c88df16be32545b284511a8a2dac6aa8b61187217fc12f8e7d13362664480820501ce001c11c893f053a2cbc1364007801a0004012878701be025408c88df16ca35145b08c3908a2071c5af8c9504be39f44cd8901040a039c48285ff16d60da43848007154a026a003cab108c2068c10b827303a603f400342058bfe046404a8709046620c41028c0a84bf00342ff81c7000200943c380950232237c5b5836916c230e438484e709da084c6b48aa90135084e23081a3042e0a2c13641c78002037c00680250f0e025408c88df16c634c45af8c9516ca35145b583690e12097c73e899b1332071c4808905091a046c3f284cb1836398c2018461081a) (ReplayFast.packedGroup 6 0x445d87831cee2d7c64a8007112226645b08c390bfe065434180a5009612142468495187e09bc0708240809701ec73b8b651962001c44888d510522d7c64a8a3f120224146a28b6b143a00240ca8683014a1e0c05680d3026a18dc3fa863900961f8a056ce7716be32545b28cb116c23154070821f12fe214401d85cb0159011e004800111761c2403d82db1cee2d7c64a8b65196235145b583690f06001c44884cf09d613941cd85330c6e1fd422785c9008e2354414882307f60394527868d019b069486240478012000445d870900f60b6c73b8b631a622dac1b488d3008d02b63c188d50a2a20a4411874f0a9a039203dc00700f6025e1e9809480f7001c1e4800707a600240b5800100f6046c069815f012e09340ed827d0ece327c0e6407b846620c4385800902d6065c08f800711220b6c2ff87bf18162d845b58b6516be2d8c61c836908a232546988127008e01ec3bf8779015a113c2998e7905fa327c0bd8354815b16ac2f28831125e35ec480853f07562c1c60a407b8b561794418870b133626644808903075637945838c150bf61824398893f04de16e42028612808f049c2d585e50012001c26784e50a66113c5e2892f120216e41d581a304bd00260048007078a011a03bc30b04e1011e0868009000e13bc000807b00ee01d408c87870e0a1ef45b58b6516be355450e8d45192a02b40618357036e22840aa86751f06427c07382531802290c1d28495049210dc0238a4a815b0004086807700ea1e1c0048007015a228406640ad821a060456f80770002043403a8787023201ec38287bd16be32540039017120a13bc4cc8e7d16d6330c5b08c5502c20024053820f0fda113c4bd852f090a12d408b883f015901de00482cd02261e1c03d87090f7a2dac6618d5506d2043400384ef08ce14bc005811b183601dc45080a680ef13bc3c38709059a1ef45b583691aaa119c661852f00162d7c64a8b651a8a000480b8999120a12343f28077081e08745ad85a12182029e0c08e6c80170b3400d8fb3014e002c25484b51a71044e000810d00e901ee000810d0012001c05281831a36236c4f288811eae044c0db80cd023601ea066c155023213bc00085ff0f762dac5b28b5f1aaa351464a909f13ae36c44d486391cfa405c4cc8437009207a452e85068103083c066808082270004086800908ce060c68d89e50232236c7ab8881014a001c27788df16d62d945af8d551986351464a801b0a5e39f480b8da9120a044c08d89490186306c3e9885318b1044e6668223160e05542c18638821b00241e980068183062c0d340ad927a0a02053c1491f890206052834f05fe06cc04080910b16087a004c0010012229403fc9e700b7061468d400d88a22962004c0070012035412e818b0f0e224408c80950e121ef45af8c95202e13bc5b58d5500362d942288cb1143a08cc1038901120a20c40fe88d50bca16ac1d580c30fc6311c1ab8a0d0019002600383c90011006e0a78dba800b00141f8400d82920c841d2400b858640c2004c0090f0e001c448809505861c243de8b5f192a405c5b28d4516d628746aa80011202002c0aa89a90a8e2bba005c0090f0e001c448809505861c243de8b5f192a405c482890109de39f44cc8b631a622d942288b61187217fc11982051062302c24685ab0442118453e4009800e0f2400089e9012a0b0c003889109de047c2f7853b0f2a05542278c3f0272121400488310e1604bc0278bd712020eac46a8b9b03ca32fa004c27b031202940048113043e026402d87d2800f0004006800700362294055800b028a2a3c0538161028601fc10680ad055209d203fc0070016051405381610002003445280ab00fe1d04547801b0f0617fc25c82e10f762d8461c826f046a0302053c001000e003445280ab001601fc547814500361e0c38482e70f7a2d7c64a80a7022a02dc1db810d0f8a220461e88d7133209e449982bd015a1b8c507410d914a02ac5478145016e0edc03f816d187a09e4060c2bd015a1b8c66540b7951e05146878401049e0ada053c00d0002001c452801b0156002c03f85ff09722d7417387830e121ef45b08c390bfe026c0178bb109b6135455b8c550202217c25c874716c634c4000846710221a44428846b0bfa16e4495407f951e051472580a706da057c1db8fb5016d002e003807f018204540c18001001a2294270811900361e0c38287bd16d6330c00581330a5d002e006801b000e01fc06081150306002c00088a5021a04ce227811c821b129c259878309c2046438287bd16be32547cb8b631a622d8462a800106fa0dfc08688510e6a19040fa8905132e24ac4998738823b077c77b818f044d04361be837f0dd21d2c0f090648183006c00681191e162d8c6988b5f192a2dac661836916c2315403f800b0002001c45284e10f063e5c233852f0966129c1be837f10a2043432080c0821b1c2408c800103ea20440ea8a451356043410b40c1992a217c05a88db03061d2c37481d320c902d64408c0713361fb42dc407f801600040068007114a138408c801b0f0617fc08084b90f762d845b58b5f18722a6c62a8cc3192a12b4074852f09720404139840710be3e5c2298d4b1ad21f8c54a85fd06c601fc1c3400b8002003400388a50016046c08e40a7821604cc1b384271d5e429c6d5400b801a)))) (q (q (ReplayFast.packedGroup 6 0x1f6435587370d2e1b7436d865112a5015600089e300aa016a03ac0012011015602a83cf000234f202acf7f0003015400089bb030a402a02ac9bd000101262b886ed0b5d011631585c9063500be3de8d57105d002625a9080800f0b1c25487288003001c00483cb000100a609a80d2800300a4003809f106e002423280750e0a0b842ff8efb16c634c449789051ce224c45b284511a8a2dac6618b6118aa30e4053804500aa00041eb81b70f0601c4017852f095212d46668ce1175211ac29f88eb0b62045c03285cb028603842b6402f92022414291898d005e23bc20988ed04da09cc35c80b901fa02ca017c4d5005e0fe455b8bb114be11ac3478c3a808b027c0228029814e01540a28009000e00041eb80ab17f6095c6c78eaf0186398c54780d300520cec18683091ad6235c15a404580ea00241738007010a20dc3828465000217fc77d8d7116c22dac5b28b63120a2404481836908a234c47d9821b0d463eb441785af126215240248044813f029c0a280550306027c05180ba813f015403a87090012060c37380a7005617fc3df8b5f192a2d946a281450de21e0c04f8f9716ba12a425a88db1102301c05a8a3f0fda172c481816516021b1a04fc0750f061c2400481830dce029c01585ff0f7e2d8c6988b651a8a2dac1b4800708ca136c26a8523019635c45e2898d01be2ac404f8a490199037e5b5836916c230e40d18fad04e6019412840cb8012135426d80750f061c240c186e7014e00ac2ff87bf16c634c45b28d4516d60da400384650682209c46d86a31f5a220401781f516121a442e486c6815b046c0a140a7800e00241e580ad00ea00240038055086a01f400080a70e6a0f5c5fd8d8d12f902b603a8007001217fc1e580a780ea0024270800700aa10d403e878702321194000815b01ee1c1441b8efb16be2d8c1eb80ab192a34c449888e303fe25d46b5893306ca12744cc88810779027e004802f16121a4c2e4809f0fba1b1a04fcbb1000e002423280010d2623c42e4892912021b1a04ec11b12fa34cc13f8d8e80ff1bfc32d9047126101d6000807500ab001c1f28008809f05146bf818b035203cc0cd8055043d011e2d580ca80631a8c7d688f08013001c0008009008e00c41e1844a808f00c40c2800113d2346a018c00907b6001a004c0010012279c01880610a7636fc280841f1cf100c6000807f0013001c0009059012a000400480310e12046c003883308d20f3c08c878711be35b45b08b6b16ca2d8c482890112060da46a28cb108a234c44988047010a07f441789ab043a074c0cf84130d4e34cc2a48735048d011e04a800100621c2408d80070446223c46a85e50756394458381e30d8e034c35d81350d4e18e410e806d0b0500c608d809e8013001c0009059000e20cc04a846900121c2416d85ff0f7e2d8c698892f1202049c4988bc516ca11445b5836916c200043c38031010a3ecc417845d13561a8c2a481d3048d00c60048787000e20cc04a84690e120b6c2ff87bf16c634c44978901024e24c45e28b65196235145b08c390002088c44788d50bca0eac58386c70bea1aec3a388ef103608e40184009800e000482c800113d214ec04a80070ec610ec23f841b082e100c1fe84cf106611a4161851d01c602143858009008e223c3ca8139009e020411c809d13322fb48368abc813b00044998974810304bc55b404f80021d8c26789e90a760254003843b08fe0ff420d851d008e1e54071870b08d2013c48082c3027202140048403006212344cc8bed17ea2fbc1b48d531a621a8c10e821b1f6620bc038893104ce091c5024047828e03cc0c5821f017619cc6418d6a806332d42644009800e049c68c8454800f001c000804700123f5c01883c5009901ee0ba80bb02c6063a015c183005501367eb80ab023625240c9820b01a6057c1268f0903b500c60038001008e00247eb83c50002011c0048fd700f60b842ff80ab000e137c0188161036a06dc02b88a11df62d845b58b6516be30e462a8cc31a8a325427b8a43120a0204297845b009a121424a840104da07bc04bc19f028101366a58ab71ad22f6453180df0c6e04d40a68153041629ec070804c810312a425a8d4b1ad22f6406f8637026a05340a9820b14f603842a1856c8063000402380091fae01ec17085ff000e137c2338709006222843c180370f7212a425a8b6116d62d945af8c5506d2351464a84f71f2e290c4828903199a352c5278b0717b22ec486280df034a098c36386310ada11ac2cd8b5a806301ec3848001008e00247eb846705c217fc055800709be024c04b877f0ef2020477d8b3516d62d8c25484b506d234c40188905199a07d452780cc806302ac040870908ce35c4495882b11c6029c2a482d118361a640188268810306040528080812f011c04b888104ed025e03d87090002011c0048fd705c217fc3dc8b631a622d7c64a8b6b06d2001c26f8037096a12a42338999133624144818ccd1a96293c86281a5102224f408b87ed014d01ee0008075008f001c1e48007012e001c1e9807b001200040ca88bb0d060294023804b8236034c4a48192808f011c004800111761c2403d82db1cee2d7c64a8b651a8a2d8461c8783032a1a0c0038891133228fc4808903009617942d583ab16ae2c1c5e986c70b92141c04e85f5091a1d1a025c07b0012) (q (ReplayFast.packedGroup 6 0x40018039118e230c34181ad0461007e00180010072271c30081190e1212f4233803302422d745b08b6b16ca133c26984d91872315464883691a8a32c410981cb1c46352c55b8aa917b204fc1bc822503e624cc00f89a71b2623fc3ba8d6d10620a1c68783290dc1007e000800302321c2444088c7150e039c46a80e51e0e208c02e8de502a2010408740038002000c0c28f9a8007000c04a83d3003d013e4bd811c803f000c04a83df000602541f2800302c2004e01c80c7035625ec23b8365022e04b463c40038002000c009801f13c63d2c449818b013e02d200fc3d30026013c1ef80010f42051428982bd049e093400f82bf0006220408d825701a6035c02880af04ca009c1a589ac809f0f7c00080130f42144c0a282bd0006220402790b110860ef2009c00100062204009808f13c601d4449879d03163a243eb8f330db61b643cd88551349023e1f283d3011d005e00b82f8816308a407f849703760912047c01307be022a009c0010026023c4f180b2811f0f940094067828e19540b980550bcd017607e8122802700040018881002601744f1823e80bb0f4c00983df00b9004e00080031126004c1ef8dca8027000400188931b96004c0018893110202ac00080391662056c04c8d8e8027000423389d30006224c44582c3044a138c25e80130312033403388e50396316c5f38be10dee1c0c5388cc31a6214bc49484d91f3a243c0d18bb504da08ec55f40678026029425e84e3044a119c4e9889311162214161874512ee2bcc57e8bd514fe019c711852f15d22b9c61c8c551922344c1c2896f011e001c072408f81c203f40488553026a163c311901c80cf12f42718467080623a40d180c512e2056c5f3801105ee1052009c4bd09c6089423389d310621c2c62d88e511d21d144bb8e230162019c0758012810308ec3158045164609ba006d027001a00fa02ac001117a115a01cc00105fe0c0417e815b11862cc200fc0010f42144c0a2801f057a09340f1401f800206243d08091057e30c40c781f70df1005e00b801f0439000e00080550072277c1f280010072277c02a83d3000500b608581ce8007000401c89df010220c44d889db044a23545cf8d311aa62e9c1b48b9d18aa000c3d080550a260514071802d057a0714233870b1a6e24bc047811b018309340af8142811f0004289802d038a1c2c23387a1028a0afc0e884e303b2043410d80e100ca050a040c001000600e44ef805507be023a001c0010072277c02a83d3000200e44ef805507ca000401c89df00aa0f7c0008081040207e401c89df13b6000c02a4081800200e44ef805507a6000402a803913b6138c4ef82251362032c41888d5173a2e7c62a8d5307be0f94040879d0316051c0bb88c70caa03042b785c70e1616bc18d806501c205a2065c0010072032c4ef40f3881223c206bc001028a144c0af8143031e046c1938d03076e22f41ba405b88ca0b643858cea8073016c02a83e5000200e406b81851bad035e02a83d301ad037e08a80df02b604b421040df8002082c084818f064e0edc3e288bd1ec20dd206bc05507be00e405580d7000200cc0898c71022e056c09682ff01be03cc4a28350822f000463880d3043e0c9c70f40d780aa00e405583df0066035c089c00118e2057c0bf836f06ce230c47d83b681e70ec463c40df82b60bfc64040d780aa00e405583df00f70004638807b02b60bfc1aa834f1a1e11f203dc22f01a500e601c805b07ca015201cc00100721e8406f81850fb21f5c0ba86ab0e6e035c03d40df80aa0f7c06f40e387be015206fc225007201544e4808f106223545cf8d3107a600043d089c90a2605140e282bd08ce1c2c49788ff135a322c45e84a3129d00e601c805a81631c2c16689c9097a138c567852f00ce2ba457580fd01d6324464c896f1e0e24ec708403980aa0f9402d805507a600e402d4067858e119c385852f15d22bac61c8c55193234c40038005021a24ba01cc05507be089402a89c901be20c446a8b9f1a62354c5d38cc306d22e746488c5501c6062c04080038236000c03382cd0071019e08d81eb044e0bfc03340399392089441888d5174e330c09b8b9f1a6235646a98b9b1a7635541b48b9d18aa1c2c69b8f3103fa24bc4988c6301e602c4297890b12ca00e43a940b19ad229ec0a580b08073075448589090072085c35d878b1306163a086c74b120e1d4a079c4d91c462adc53d822901ce06ec14b82168103089402a89c9106223545cf8d53173634ec5d38cc31aaa0da45ce8c9118aa30e425e84e3058e0e144b8896f11d20204079852f08a6043411c8007127609b407e80eb1a821e446a3410d91d2138c6a58bd901ca03841058135016302c407ac253142103ce16384d309b2388c6a58bd901ca038407e80eb04163f4453d813504da15d4148863881cb00043918047128502064e48225097a138c4b888e9058e20c4233870b0a5e04dc00281fd09b20202071c001106208944e48115018e12f427182c708ce1c2c4b7852f026e001479881fd1266133c26c8c770103020407581f081bf037c000805507a605f206fc189019602e2066c0a501ea0bf4557815719020242065c05507be038a05cc00119cd02d600085050f42278c7d086150fb21d6436e86db057502ce1e78074814f00046c2409f800214143d089e31f42) (ReplayFast.packedGroup 6 0xfec5ab8afd17a60b24014897f10ea1aec2a981d70032008410a40298006298c57e8785023205bc5b58d5516c23154300800b0b4e03b407f84970aa605440e9858f0e4e01ca00fc003023205bc5b08c550c02002c44285cb10be04ac0708028800b002c1ed80010006002c08085ff0b4e274408c87090f7e2d8462a8515187212b404d8b631a622d946588b6b1aaa25fc006800504661e1402385cd003e2354313802f003240747028d6d126210cc3fb8486805f000c000800d000a08cc384800b0b4e27442ff8119020225fc3df8b6519622d8462a80470b9a007c46a862711161e1428a8c39095a026c5b58d5506d23c1c67c8e051a9640742a787e2803f000c00581010bfe169c4e881190e121efc5b08c550a2a30e4256809b16d60da4414882307f6379457e8d6908b207547838217003223da002c0030002002c08085ff0b4e274408c87090f7e2d8462a8515187212b404d8b631a622d946588b6b06d2324400688310a86302c39e888101b613143d1873b01d2250c5e983f913fe1164002401b834a1a4a006c3df0017000400181190e12002c00f8469001a018403e89d5134603dc3c28f0b010a20dc5ad8d6d1caa2dac5b2802f0ae60da4228809f043a00fc5da841320a90036000801b001a023c281400d8002000c4e88709001620cc2348119003e006c02c85ff0f7e2d8c698893111c6003411187851ada23fc5b5836900da2d946588d4513ba024c03c80b3110226b43d68695043225f2059c00100061e1402c89dd13a2039c46a8c47075625f440989070c62159410c409380060004005846913a20464419801b003e016400682230f0a35b447f87090bfe1efc5b5836900da2d946588d4516c2277422e8455043a0acc35181a110d2282404988811116269c4878933176a2d0c55f409391aa18c42f285ab1026350a02cc00113ba046c29d8dbf09fe105c20c8058801b000c005808510662744234801f02321c242ff800d0f7e2dac5b28b6306d21144698845d0b5e20bc4978931102603cc04f408f879e002a00fc003001604643848601003e01844e582250f7e2d845b58b6516c631541b48cb11a6211a4419882d125e24c403688d5101a239c049808f047a1d144bb8afd1772027c03c874f188e154c05e409f8006000423481190e12177a047c00100061c2430081190f7e2d8c69880f108d224c45b2845116d60da45af8085011e07f42d882b308aa08744fb898319be1dec2e8893b1671024e0018061044a18044e581190e121efc5b28cb1106623545b18d3108d224bc4068b6b06d201b44168b6118aa30e4049823d0e8a221402e87e30fd214543a7801912e5024e0018001101a2dac1b4846900da20cc5b2845102321c2404282b308aa024c7cc85ae80db000c08c870900da41e2049cb6508a220bc41a80710eae01743a2401f8006002c08c89cf08c6006c03e816f16d6330c09b801f01ee023e001811902de2d8c6988b6508a22dac1b48709010a20dc22a821d1ab207f40788cd2803f000c2318119139e05bc5b58cc3026e0da45b08c390c021c2425e8b5d0426374c26c805b000a2adc0eb80030c02046425e805d0f6d006e1f2800b8036029c00d801f0016046c1e98083800201a2005c001003e006c005807b87a601d64ec80928017000c00085ff08ce275400f84dd0036046438487851e160f4c5ae8b6b1bae060c1b48d550015007e0008003003600cc00e801f0d06051c46380ab1661007e0008bfc803b029407c807a8037000c08c87090c02271c00f8075003a035403081e7044a20c48258c0b16d62d945b1839d111a221c1cf8d5508a234c479581fd016a2c1c60a853f0a8218243bd801b1fc60a7a00ec0750236007c1e9808f030602940488135003a0c2c0d9401d8006119c26e89c70c0204643848785020a2d745b58b6516c612ac25b8d551a8a34c47958f83213e1fd40ea8ce107f2352c0418a2917a600744b1875d16b62024495401d8002000c4e38119020a2d846488c550c020b2459e875110a2090c2c7801d0205023e00f83d3011e0604000801f07a63e54047c0030002271c23387090c0204648258b631a62318c5b28d4516d6355426e8b5d096e12ac0aa87850fea3cac84f81d51562352c5da87e3203e227c07a40758006007c08c870900ea01846178b6b16ca2d8c1b48d5508a234c4047809f112622344438187106207f41cb839f073a3cac059806f016a2c1c623805d182a08dc50a85d10c1102d60018001111a271c5dd8f8d1ec902ce0018f2b0e1220c40fe81191f5a02d47b5409f8002000c08c80610e1230bc5b28cb11a8a2dac6aa8b61192208944e38601088623544188823047a05543c287f504a6275c6f28c4917aa0b244a18b3d03e63cac26184e91ad1023e0018119003e01d40308709185e2d942288cb11a8a2dac6aa836916c2324462a8c39044a023c4408893111a221c11e883103fa0e7c1ce809f0166000c795860101c2032428a84c3016b18243bd901c8167024428681b2813f000c38481fd023201940af8fad0b5e056432b901c811f00040018061044a271c22188d51062208c11e80a502aa1e143fa82530c723794624856f17aa170c35682c90e3a1b0459e40758006180425e84dd16b9007e0458003003e018401980410002000c281803902ae35cc61f8355045a057c34181728083))) (q (q (ReplayFast.packedGroup 6 0x276407b8837010a016c6b88931105e10dc80780308033000c000800d0bfe0b9c38489d50f7e2d8c6988b6508a22dac64b83690012118c0028b5d0796133c0a288b70f8a0c4400c8837010a016c7d983431c36117441782fb150a10c45de86788033060c46d40178efa1ae2006c3e5001300040028009003e000c0008005001200343d4816b00460b6c0538709185e2d8c6988b61192208944e580170a0a0afc0e882bd046618044188c0b024a22041ce8399055e23943ed8019096214cc6a5844f187e289c2518e3e8033000c00080050012029c300800d046608944e587a902d6008c16d88311816005c2828709185e2d846488b631a62220415788e51eca30e415e8235057e07cc137893300ba26bc01d8264802f00040028009001a1ea40b580230a0a0af446383bd093e036412a400d8002000c0028009014e180428287090032271c0068ba5193a1ed43ba802302c6063c00b40238002141415e824f16d9005e2998c3f08da093c00b400d8002000c0028009014e00647e98225001a224c4e385050792235408d88310a66029461f847301a6093c0c9828304fa207c387864b039200d200cc001000600340028009014e1c2400c84c51ade271c46789e116ca224c1128cb111aa110c09e800310461c244678b6118aa30e411289c705b6180400280e1043e011c4bf8515008a00ec1fd85cd0e9e298c1974019800200247e9800305b600340028009014e18043848893139608946178b6116ca30e462a8cb10792235441888291046029400c80d30a1a064a00cc00305b6038410f8273007606843a7400d800200240028505028a003400580a1133e1f142998473016d003600280090046029c00684c50031008e000801f93c235ba00cc00100060b6c0028009014e1c243b98b611922315461c89c7028a1804282822503e625c4006810104de011424a824a801b00040a2850516ee01040ca4009800a0064004800d003e000425e807a801b00641e28003001a2dac1b480050046119c17387090236012c032815f043a09347f4400d8006000401480230012275417380050e1219140b787bf009a2764055873510021094006402987a60062011c0030002002400c89d508ce0b9c00287090bfe12e425e87bf16c22dac5b28b6318aa0da46a28d3107a6375c04189d90156232c0c180e1043e04b40838fb300761e9c0118425080224544a38f29191625d435a90188047000c00084b5095212f425c85ff13aa0b3c6668d6919c22ed46238b59175205342e6831b0ada14fc2a088f110fa24ac80f86cb0fe9007e1e9826a8013002400c83d3000206047ca400980320f14004400d8002001419f84008013000c00082e708ce00641e989d5000a1c24004804d005618040b78b5d16c22d945b184d109ae32446a28d3103960e6c1ce801d11d204944b8896d104a20fc6f28bd5177233fc348901e8013000400182e700320f4c4ea80050e1217fc5ae87bf09a2135c5b0839b073a00240c180a51bae0964070809102c605e446d40098006275417387090bfe1efc5b28d4516d60da45b08c3916ba119c0028fb3001a068c7d6800900de03ac53d8a4d14c243143489096801b000c2ff80051a962adc00f87770efa003200fc6390c6e15d4021401d800600040e58d6907f22f4c00d87770efa284467f401b8c721fd42aa40198002001428981450032006c25c84bb07be22dc05580b70f89006e0008019000a0514289801b118e0ef41ef81810656216406e401b800200140a28513003622dc68187c51a1e00740c780c111b9007600080030036006400289d508ce0b9c38485ff02022d743df8b6116d62d8c61c8c5506d234c404d80fb0e8e09bc42f848f16a610c421989ab1ae224ac3f8801d17fa0c5443887070efa2b5200ec0030bfe1694412905b010d006e1ef80198006000400281450a26015400e801900361a0c4638d030f8a087c1948c1b0fd5006e0028194803300042898145116e392c1178c9e802f0a0c387818c801b006c0e1400b8002051428982bd049a093c06b400580060014006806107ae002a006c005001a060400b80a500ed005e0008003002e1e043bd800b000a018400681811bae12ec438860113aa046477d8b5d16c2134c26c8c911d79005e000800300160014030800d0302375c25d88710c0231844ea846702321c243dc803716c22dac26784d309b213741018a9b19220da41de81cb12e20d5c47488e71c462adc5408019002e0e1a006c003000a0184005801f078a003200fc0030002001403089d502323c2c5b58cc306d22d846488c5508ce002c384860110e212ec0f98971026e2d7447488e709b20fe455b8bd3003221440114019800600140308467001604643848101016100360008bfd000b002c1e4800b07b60004001800d000a140c4e8800b0b4e046438480a702de2d945b18cb11a62007c46a8881005e08cc00c88e51d3100660008003023205bc5b28cb113a2002c2d388d50e121804014897f0c4e2d8462a885110ea222c442878516c634c43a28ffd15fa08a434682f10032154a014c003023205bc5b08c910c02274400585a706fa072c4b8874511ce00a2017c0030002045428186830a66051c0e383491475007e00080030232003400280a702de2dac1b48b611922315430089d10016169c38488311052208c11980a5003e) (ReplayFast.packedGroup 6 0xd4229830e801f000c00480050e0a2754005801b0f6a2dac6aa8b6118aa00540b08007003a05c410581eb023204d4007848509a625ec15081d118e5007600380268037000c00480050002004c00380170e6a18044ec80ab003331c406f400f8012000c00a800b0e0a275400b87b5001e2d845b285c918aa32446a286330b1e18dc18d85750ae6150424b8c49191e006200ac0010026005c4388bfc8017000c00387750f0a002a007c0050006002438289d50f6a2d946a28b6b1aaa2d846488007001e00ec2ba818f0c6605c408c8cd70e3e0062007c0090006001438289d50f6a2dac6aa8b6118aa001c00b875301c203b407f817119c629ec08c8cab02220a6a003c009002e0f14004801707ae000c00280010012004c007818313aa005c08084b905c217fc6eb800d10e204143c2808116c22dac61c8c551922355413980e9000e217c43a87a3194a2184010894302a22e445e9400f8012005c00883c5001d00461eb8008801f000c0048017020212e417085ff13aa3bec5b08c3904de324400784950f460062007c003001200042ff801702020b844ea8efb16c2315442f84b9187209cc1378b631a622d946a28b6b19861c14009800f07e6116c0d884130a5e24c44158825006a2d1c6248ae3172613cc451828d10cd003e00180090002001400988b705c217fc00b84b90202275477d8b61187209bc11a8c5510be09cc5b18d3116d6330c382801b0a5e133c00a814502e2340c5a983bd057a10cc0679019125e003c34c8035002229040dc40158006002400289d50bfe0b8477d8b6b1986005c25c852f02022d8462a885f187209cc5b18d3109b2388c5588035176a01fc01880151fa1006e00180090002005c08085ff18aa217c64889d508a6352c5ec801910e21e8c0228942803300040098bfc802f000c00980170e6a18042ff8018802f0004009801b004a005c08d801f003a27640618d8f074609f406c8e64803b000c002801b002e007c08d801300ae09f4699824d0e1e06440e783050455005e0048013003600941e580050002004c00b801b00ae06640b08e071196041c041821f0132042c09681ed0f4e08442c8806304aa22a424f838c802f0024001801b0026015c4ea82e11df62d8c6988b651a8a2dac6618b611922009438284bd039600a4297839b073a134426b801d11d204944b8892b104a16cc015868d002d00a600180050012009402b89d505c23bec01484bd16c230e4227803301c2087c13981ed012d00ce0028161048100a61e58008804b001400088b70a2605141de836706ca06440568255037d006e00480010026006c08d8029079601a40048005000627540128b6b1aaa04643c28f83046a04a2014c0050036046c009808b1ca200cc0c88028806710d400140318012000c000870516c634c45b2845113aa0eea00dc003001200044ea802516c634c45b284511a8a2dac6618d550f0a0464009803102aa13747c1909f0796275c3fa80331c0e276407b8705003614bc041821f007600dc2128437080224ac4a388e312e900de0018009000a12d43828ccd1ad2282452780350a863ae40f4401b8006002400287050fea116c2298d69156e293c01a801b0a8216c42d4803d0ae207a200dc7f52086006a01ac82b00bd00ce001800902321e144ea802516d6355401884dd1f8e2d946a281550fea275c6618a1d16c2324425e81cb0a5e116c2298d69152a37941b0889f074a205431c40318002004c5fe80030012004c018807d1ba6002400184bd13aa00945b58cc30232119429784d9026e2d8464881cb16c634c45b2845118aa30e4382883700e203c46ac892f156e017439d80ef120e2cf2018c005000222dc01c803112f614241b28d8f0152087a018c005035500a60ad80d2802700241ef8009005200bc1e98012805f0f940044013800a028c0028012805b00040028513028a050c0df802d057d007e00281c1003d00ae000902c805300241e9800300120f7c34183e50065009e070818f00761d4a012c00302322b2a00fc005000206f480c81930ff100360028161028a02ea004c095000b0004006801f0cde00241ed80010006001400f87a9001a14140b582bf0012088c0428025023604ec06989dd0a660144057843f004e02fc0fd40258002000c4e8800908d2001400f87a9001a14140b582bf03a21c242ff82db195d007e0008005001a14147f6800907b6000c004802500521a0c1e7801e8053046c002825703362df40c940258002001400685051fda00241e783db0002000c01489d10e120024234883305b617fc3df8b631a6224c40068b6519622d8462a8c39000a14140a28025044a20b447388d512ee42c43a28a6103c62bf406980e112fe145402285cd065e154a014c003001a2744004883305b617fc38487bf16ca11445b08c55000a02143418049079e386c01f882f028a009435d815d044a038418d400d80120f5c00483cb0002003408d80050012144c0a2801f01a60f9415688b70f8a014c5be800e803f0004002851302360014004814501a6078c0468367049a01aa00cc00113b20272006c019003e12f40068023800201d200fc0010006001400c85ff001a1ea40c08c6100122d741eb83cb099e019a00cc00907ae000400185ff05ce1c244ea87bf16c634c45b2845116d60da4006800908c6006425e84a9096a)) (q (ReplayFast.packedGroup 4 0x24001800b80b602e409880d1019e002c01a83bc800721c45b18d3116c2324462a800306360154424801c8033006c00c8052804701040c74007800e008a002c005000e077202fc00702cd0176003817280b7001c2af400390ea000a000c00116610026652800880b3001c10440578e76000a02ac00515b5014e0028007036d014600381b2809f00140ce404d9df6000a025c001000e231a024c001000e1ea2023c0010a25011600284768087001c0b54041800a022201fc005032100f600280a28077001c0c34037800e060201ac001134100ce0038168806300140b0402b8002375a014c007028d009e00281bc804b000c170800880430464001401f8972002200dc3c5001100661e98008802f180400140158bfe000a009c00913aa000a007c3df0011002e32a80078012005c1e280130016060c003800f0229002e004801707ae002a007c00907ae005a005c009002e0f1400480010026005c00584bb17f9002e0008003001200140038013116e007c38289d50016006c3da8b631a622d946a28b611922005400786c10ae20064010801d090a013a010c009000627542e58c8f0c61007e00080050a2605c4681818e8033002400280010026001c00b89d9015637b400c401d8006000400486910e0a27544b8896f11d2250c5e98bd507f2) (ReplayFast.packedGroup 3 0x18031005e0002001c0050006002400d800b0236001c02840098012003c002811b00b1002e00d80050236034a004c005006e017a003c0271a65000600380170001001600a800080071cd4000c013000200640018009001e0012004c0010032000c0218049008e0af411a8025003e04041378c3916c20044026803b0019000e023804b009200b402e803e80030064001800f005e012c01480310072000402283548007006401080530012000c0268037005200f404880090096002a004c037005202ec011804e80072d846488c3900a6006401b804b0052008400f8101095a004402b8273006200cc01588710f46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h60 h80 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2558 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3322,Z567,Z567⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3902,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1947 u40 40)⟩,⟨⟨Z159,Z2787,Z159,Z159⟩,⟨(R (R Z720 u80 80) u94 94),Z3493,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R Z1445 u124 124),Z2076⟩,⟨⟨Z267,(R u60 Z3004 60),Z267,Z267⟩,⟨Z922,Z3644,Z922,Z922⟩,Z1587,Z2238⟩,⟨⟨Z352,Z3222,Z352,Z352⟩,⟨(R u24 Z1111 24),Z3789,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z1788 u33 33),Z2389⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2626 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z594,Z3343,Z594,Z594⟩,(R u89 Z1324 89),Z1990⟩,⟨⟨Z184,Z2807,Z184,Z184⟩,⟨Z749,Z3543,Z749,Z749⟩,(R u89 Z1491 89),(R u41 Z2123 41)⟩,⟨⟨Z290,(R u60 Z3067 60),Z290,Z290⟩,⟨(R Z960 u17 17),Z3674,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1607,(R u41 Z2281 41)⟩,⟨⟨Z470,Z3247,Z470,Z470⟩,⟨Z1165,Z3829,Z1165,Z1165⟩,Z1828,Z2418⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2687 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z632,Z3417,Z632,Z632⟩,(R u89 Z1371 89),Z2015⟩,⟨⟨(R u1 Z207 1),Z2830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z776,Z3572,Z776,Z776⟩,Z1518,Z2170⟩,⟨⟨Z307,(R Z3130 u57 57),Z307,Z307⟩,⟨(R u24 Z1008 24),Z3708,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1724,Z2339⟩,⟨⟨Z498,Z3272,Z498,Z498⟩,⟨Z1200,Z3859,Z1200,Z1200⟩,(R Z1868 u116 116),Z2463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z681,Z3446,Z681,Z681⟩,(R u60 Z1410 60),Z2060⟩,⟨⟨Z247,(R (R (R Z2892 u88 88) u116 116) u118 118),Z247,Z247⟩,⟨Z793,Z3608,Z793,Z793⟩,Z1563,(R u105 Z2208 105)⟩,⟨⟨Z330,Z3175,Z330,Z330⟩,⟨(R Z1067 u17 17),Z3759,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1754,Z2371⟩,⟨⟨Z530,Z3299,Z530,Z530⟩,⟨(R u24 Z1217 24),Z3876,(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z1901,(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2577 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z573,Z3326,Z573,Z573⟩,⟨(R u25 Z1292 25),Z3908,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1955⟩,⟨⟨Z172,Z2792,Z172,Z172⟩,⟨Z735,Z3500,Z735,Z735⟩,(R u25 Z1452 25),Z2081⟩,⟨⟨Z275,(R u60 Z3008 60),Z275,Z275⟩,⟨Z927,Z3651,Z927,Z927⟩,Z1594,(R u60 Z2242 60)⟩,⟨⟨(R u24 Z365 24),Z3227,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1127,Z3803,Z1127,Z1127⟩,Z1797,Z2396⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z2639 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z612 u80 80),Z3372,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1343 25),Z1994⟩,⟨⟨Z188,Z2815,Z188,Z188⟩,⟨Z763,Z3548,Z763,Z763⟩,Z1503,Z2143⟩,⟨⟨Z294,(R u60 Z3074 60),Z294,Z294⟩,⟨Z969,Z3680,Z969,Z969⟩,Z1612,(R u41 Z2288 41)⟩,⟨⟨Z474,Z3260,Z474,Z474⟩,⟨Z1186,Z3842,Z1186,Z1186⟩,(R Z1839 u40 40),Z2428⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2698 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z643 u9 9),Z3424,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1381 89),Z2019⟩,⟨⟨Z218,Z2834,Z218,Z218⟩,⟨Z781,Z3579,Z781,Z781⟩,Z1522,(R u41 Z2174 41)⟩,⟨⟨Z314,Z3140,Z314,Z314⟩,⟨Z1023,Z3716,Z1023,Z1023⟩,Z1728,Z2343⟩,⟨⟨Z503,(R u60 Z3277 60),Z503,Z503⟩,⟨(R u24 Z1205 24),Z3863,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1873,Z2469⟩⟩,⟨⟨⟨Z147,Z2745,Z147,Z147⟩,⟨Z692,Z3452,Z692,Z692⟩,(R u60 Z1414 60),Z2064⟩,⟨⟨Z255,(R u60 Z2959 60),Z255,Z255⟩,⟨Z797,Z3615,Z797,Z797⟩,Z1570,Z2221⟩,⟨⟨Z334,Z3179,Z334,Z334⟩,⟨Z1072,Z3763,Z1072,Z1072⟩,(R Z1761 u97 97),Z2375⟩,⟨⟨(R Z536 u9 9),Z3306,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u24 Z1221 24),Z3880,(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R (R Z1923 u97 97) u109 109),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2588 49),Z35,Z35⟩,⟨Z585,Z3332,Z585,Z585⟩,⟨(R u25 Z1296 25),Z3915,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1971 u118 118)⟩,⟨⟨Z176,Z2796,Z176,Z176⟩,⟨Z740,Z3515,Z740,Z740⟩,(R u25 Z1460 25),(R u41 Z2090 41)⟩,⟨⟨Z282,Z3043,Z282,Z282⟩,⟨Z936,Z3656,Z936,Z936⟩,Z1598,Z2258⟩,⟨⟨Z386,Z3231,Z386,Z386⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z3814,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R Z1812 u97 97),Z2400⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z2645 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z616 u80 80),Z3392,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1353 25),(R Z1998 u40 40)⟩,⟨⟨Z192,Z2819,Z192,Z192⟩,⟨Z768,Z3555,Z768,Z768⟩,Z1510,(R u105 Z2147 105)⟩,⟨⟨Z298,(R u60 Z3078 60),Z298,Z298⟩,⟨Z979,Z3686,Z979,Z979⟩,Z1639,(R u41 Z2295 41)⟩,⟨⟨Z478,Z3264,Z478,Z478⟩,⟨Z1190,Z3849,Z1190,Z1190⟩,(R Z1844 u40 40),(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2719 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z658,Z3430,Z658,Z658⟩,Z1399,Z2025⟩,⟨⟨(R u65 Z227 65),(R u24 Z2847 24),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z785,Z3591,Z785,Z785⟩,Z1555,(R u41 Z2185 41)⟩,⟨⟨Z318,(R (R Z3157 u109 109) u121 121),Z318,Z318⟩,⟨(R Z1039 u116 116),Z3724,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1732,Z2347⟩,⟨⟨Z512,(R u60 Z3281 60),Z512,Z512⟩,⟨(R u24 Z1209 24),Z3868,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1880,Z2482⟩⟩,⟨⟨⟨Z151,Z2749,Z151,Z151⟩,⟨Z696,Z3458,Z696,Z696⟩,Z1428,Z2068⟩,⟨⟨Z259,(R Z2971 u57 57),Z259,Z259⟩,⟨Z902,Z3619,Z902,Z902⟩,Z1575,Z2230⟩,⟨⟨Z341,Z3184,Z341,Z341⟩,⟨Z1083,Z3769,Z1083,Z1083⟩,Z1770,(R Z2379 u109 109)⟩,⟨⟨Z545,(R Z3313 u124 124),Z545,Z545⟩,⟨(R u24 Z1227 24),Z3884,(R u24 Z1227 24),(R u24 Z1227 24)⟩,Z1931,(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2612 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z589,Z3337,Z589,Z589⟩,(R u89 Z1317 89),(R Z1975 u118 118)⟩,⟨⟨Z180,Z2803,Z180,Z180⟩,⟨Z745,Z3525,Z745,Z745⟩,(R u89 Z1484 89),Z2117⟩,⟨⟨Z286,(R u60 Z3056 60),Z286,Z286⟩,⟨Z956,Z3668,Z956,Z956⟩,Z1603,Z2267⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3235,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1155 24),Z3824,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z1818,Z2414⟩⟩,⟨⟨⟨Z87,Z2651,Z87,Z87⟩,⟨Z621,Z3397,Z621,Z621⟩,Z1366,(R Z2002 u40 40)⟩,⟨⟨(R u1 Z199 1),Z2823,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z772 u80 80),Z3561,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1514,(R u105 Z2151 105)⟩,⟨⟨Z303,Z3109,Z303,Z303⟩,⟨(R Z988 u81 81),Z3701,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z1657 u80 80) u88 88),Z2332⟩,⟨⟨(R Z483 u9 9),Z3268,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1196 u88 88),Z3855,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1859,Z2458⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2726 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3436,Z671,Z671⟩,(R u60 Z1404 60),Z2029⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2888 u88 88) u116 116) u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z789,Z3601,Z789,Z789⟩,Z1559,(R u105 Z2198 105)⟩,⟨⟨Z323,Z3165,Z323,Z323⟩,⟨Z1050,Z3739,Z1050,Z1050⟩,Z1750,Z2367⟩,⟨⟨Z520,Z3292,Z520,Z520⟩,⟨(R u24 Z1213 24),Z3872,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1891,(R Z2486 u80 80)⟩⟩,⟨⟨⟨Z155,Z2753,Z155,Z155⟩,⟨Z706,Z3464,Z706,Z706⟩,Z1437,Z2072⟩,⟨⟨Z263,(R (R Z2994 u121 121) u124 124),Z263,Z263⟩,⟨(R Z907 u17 17),Z3635,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1583,Z2234⟩,⟨⟨Z345,(R (R Z3208 u94 94) u118 118),Z345,Z345⟩,⟨Z1095,Z3776,Z1095,Z1095⟩,Z1775,Z2385⟩,⟨⟨(R Z561 u73 73),Z3318,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3896,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1942,(R u49 Z2532 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2574 u116 116) u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z568,Z3323,Z568,Z568⟩,⟨Z1288,Z3903,Z1288,Z1288⟩,(R Z1948 u40 40)⟩,⟨⟨Z160,Z2789,Z160,Z160⟩,⟨(R (R Z721 u80 80) u94 94),Z3495,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R Z1446 u124 124),Z2077⟩,⟨⟨Z268,(R u60 Z3005 60),Z268,Z268⟩,⟨Z923,Z3645,Z923,Z923⟩,Z1588,(R u60 Z2239 60)⟩,⟨⟨Z353,Z3223,Z353,Z353⟩,⟨Z1112,Z3792,Z1112,Z1112⟩,(R Z1789 u33 33),Z2390⟩⟩,⟨⟨⟨Z61,(R u60 Z2633 60),Z61,Z61⟩,⟨Z599,Z3351,Z599,Z599⟩,(R Z1340 u94 94),Z1991⟩,⟨⟨Z185,Z2809,Z185,Z185⟩,⟨Z750,Z3545,Z750,Z750⟩,(R u89 Z1492 89),(R u41 Z2125 41)⟩,⟨⟨Z291,(R u60 Z3068 60),Z291,Z291⟩,⟨(R Z962 u17 17),Z3675,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u24 Z1608 24),(R u41 Z2282 41)⟩,⟨⟨Z471,Z3252,Z471,Z471⟩,⟨Z1167,Z3830,Z1167,Z1167⟩,Z1833,Z2425⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2688 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z633,Z3418,Z633,Z633⟩,(R u89 Z1378 89),Z2016⟩,⟨⟨(R u1 Z211 1),Z2831,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z778,Z3574,Z778,Z778⟩,Z1519,(R u41 Z2171 41)⟩,⟨⟨Z308,(R Z3131 u57 57),Z308,Z308⟩,⟨Z1013,Z3710,Z1013,Z1013⟩,Z1725,Z2340⟩,⟨⟨Z499,Z3274,Z499,Z499⟩,⟨(R u24 Z1202 24),Z3860,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z1869 u116 116),Z2464⟩⟩,⟨⟨⟨Z139,Z2742,Z139,Z139⟩,⟨Z688,Z3447,Z688,Z688⟩,Z1411,Z2061⟩,⟨⟨Z249,Z2946,Z249,Z249⟩,⟨Z794,Z3610,Z794,Z794⟩,Z1567,(R u105 Z2209 105)⟩,⟨⟨Z331,Z3176,Z331,Z331⟩,⟨(R Z1068 u17 17),Z3760,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1755,Z2372⟩,⟨⟨Z531,Z3300,Z531,Z531⟩,⟨(R u24 Z1218 24),Z3877,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R (R Z1918 u97 97) u109 109),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2578 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z574,Z3327,Z574,Z574⟩,⟨(R u25 Z1293 25),Z3909,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1957⟩,⟨⟨Z173,Z2793,Z173,Z173⟩,⟨Z736,Z3503,Z736,Z736⟩,(R u25 Z1453 25),Z2082⟩,⟨⟨Z276,(R u60 Z3009 60),Z276,Z276⟩,⟨Z928,Z3652,Z928,Z928⟩,Z1595,(R u60 Z2243 60)⟩,⟨⟨(R Z375 u40 40),Z3228,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1142 u88 88) u94 94),Z3806,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z1798,Z2397⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z2642 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z613 u80 80),Z3375,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1344 25),Z1995⟩,⟨⟨Z189,Z2816,Z189,Z189⟩,⟨Z764,Z3550,Z764,Z764⟩,Z1504,(R u105 Z2144 105)⟩,⟨⟨Z295,(R u60 Z3075 60),Z295,Z295⟩,⟨Z970,Z3682,Z970,Z970⟩,(R u24 Z1617 24),(R u41 Z2289 41)⟩,⟨⟨Z475,Z3261,Z475,Z475⟩,⟨Z1187,Z3843,Z1187,Z1187⟩,(R Z1840 u40 40),(R Z2429 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2700 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z644 u9 9),Z3425,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1383 89),Z2020⟩,⟨⟨(R u65 Z221 65),Z2839,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z782,Z3582,Z782,Z782⟩,Z1524,(R u41 Z2182 41)⟩,⟨⟨Z315,Z3146,Z315,Z315⟩,⟨Z1029,Z3718,Z1029,Z1029⟩,Z1729,Z2344⟩,⟨⟨Z504,Z3278,Z504,Z504⟩,⟨(R u24 Z1206 24),Z3864,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z1874,Z2473⟩⟩,⟨⟨⟨Z148,Z2746,Z148,Z148⟩,⟨Z693,Z3454,Z693,Z693⟩,Z1415,Z2065⟩,⟨⟨Z256,(R u60 Z2960 60),Z256,Z256⟩,⟨Z883,Z3616,Z883,Z883⟩,Z1571,Z2223⟩,⟨⟨Z335,Z3180,Z335,Z335⟩,⟨Z1076,Z3764,Z1076,Z1076⟩,(R Z1762 u97 97),(R Z2376 u109 109)⟩,⟨⟨(R Z538 u9 9),Z3310,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u24 Z1222 24),Z3881,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z1924,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2589 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z586,Z3333,Z586,Z586⟩,⟨(R u25 Z1298 25),Z3916,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1972⟩,⟨⟨Z177,Z2797,Z177,Z177⟩,⟨Z741,Z3521,Z741,Z741⟩,(R u25 Z1464 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z283,(R (R Z3048 u121 121) u124 124),Z283,Z283⟩,⟨Z941,Z3660,Z941,Z941⟩,Z1599,Z2260⟩,⟨⟨Z392,Z3232,Z392,Z392⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),Z3820,(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R Z1813 u97 97),Z2401⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z2646 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z617 u80 80),Z3393,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1354 25),(R Z1999 u40 40)⟩,⟨⟨Z193,Z2820,Z193,Z193⟩,⟨Z769,Z3557,Z769,Z769⟩,Z1511,(R u105 Z2148 105)⟩,⟨⟨Z299,Z3105,Z299,Z299⟩,⟨Z980,Z3688,Z980,Z980⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),Z2300⟩,⟨⟨(R Z480 u9 9),(R u60 Z3265 60),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1192,Z3850,Z1192,Z1192⟩,Z1846,Z2435⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2720 113),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3432,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u60 Z1401 60),Z2026⟩,⟨⟨(R u65 Z231 65),(R u24 Z2853 24),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z786,Z3595,Z786,Z786⟩,Z1556,(R u41 Z2186 41)⟩,⟨⟨Z319,Z3158,Z319,Z319⟩,⟨(R (R Z1040 u88 88) u116 116),Z3733,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R Z1736 u33 33),Z2348⟩,⟨⟨Z517,(R u60 Z3282 60),Z517,Z517⟩,⟨(R u24 Z1210 24),Z3869,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1881,(R Z2483 u80 80)⟩⟩,⟨⟨⟨Z152,Z2750,Z152,Z152⟩,⟨Z697,Z3460,Z697,Z697⟩,Z1431,Z2069⟩,⟨⟨Z260,Z2989,Z260,Z260⟩,⟨(R Z904 u17 17),Z3620,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1579,(R u60 Z2231 60)⟩,⟨⟨Z342,Z3196,Z342,Z342⟩,⟨Z1084,Z3771,Z1084,Z1084⟩,Z1771,(R Z2380 u109 109)⟩,⟨⟨Z548,(R Z3315 u124 124),Z548,Z548⟩,⟨(R u25 Z1256 25),Z3885,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1933,(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2613 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z590,Z3338,Z590,Z590⟩,(R u89 Z1318 89),(R Z1976 u118 118)⟩,⟨⟨Z181,Z2804,Z181,Z181⟩,⟨Z746,Z3528,Z746,Z746⟩,(R u89 Z1485 89),(R u41 Z2119 41)⟩,⟨⟨Z287,(R u60 Z3061 60),Z287,Z287⟩,⟨(R Z957 u17 17),Z3670,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1604,(R Z2270 u124 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3236,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1156 24),Z3826,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1821,Z2415⟩⟩,⟨⟨⟨Z88,Z2681,Z88,Z88⟩,⟨Z622,Z3399,Z622,Z622⟩,(R u89 Z1368 89),Z2009⟩,⟨⟨(R u1 Z200 1),Z2827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z773 u80 80),Z3564,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1515,(R u105 Z2152 105)⟩,⟨⟨Z304,Z3115,Z304,Z304⟩,⟨Z989,Z3703,Z989,Z989⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),Z2333⟩,⟨⟨(R Z484 u9 9),(R u60 Z3269 60),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1197 u88 88),Z3856,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z1865 u116 116),(R Z2459 u40 40)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2731 u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3437,Z676,Z676⟩,(R u60 Z1407 60),Z2057⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2889 u88 88) u116 116) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z790,Z3602,Z790,Z790⟩,Z1560,(R u105 Z2199 105)⟩,⟨⟨Z326,Z3166,Z326,Z326⟩,⟨(R Z1063 u17 17),Z3741,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1751,Z2368⟩,⟨⟨Z521,Z3293,Z521,Z521⟩,⟨(R u24 Z1214 24),Z3873,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R Z1896 u33 33),(R Z2487 u80 80)⟩⟩,⟨⟨⟨Z156,Z2754,Z156,Z156⟩,⟨Z715,Z3465,Z715,Z715⟩,(R Z1442 u124 124),Z2073⟩,⟨⟨Z264,(R (R Z2995 u121 121) u124 124),Z264,Z264⟩,⟨(R Z908 u17 17),Z3637,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1584,(R u60 Z2235 60)⟩,⟨⟨Z346,(R (R Z3209 u94 94) u118 118),Z346,Z346⟩,⟨Z1103,Z3778,Z1103,Z1103⟩,Z1782,Z2386⟩,⟨⟨(R Z562 u73 73),Z3319,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1272 89),Z3897,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1943,Z2548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z569,Z3324,Z569,Z569⟩,⟨(R u25 Z1289 25),Z3904,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1949⟩,⟨⟨Z161,Z2790,Z161,Z161⟩,⟨(R (R Z723 u80 80) u94 94),Z3496,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1447,Z2078⟩,⟨⟨Z270,(R u60 Z3006 60),Z270,Z270⟩,⟨Z924,Z3647,Z924,Z924⟩,Z1589,(R u60 Z2240 60)⟩,⟨⟨(R u24 Z356 24),Z3224,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1114,Z3793,Z1114,Z1114⟩,(R Z1791 u33 33),Z2391⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z2636 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z601,Z3366,Z601,Z601⟩,Z1341,Z1992⟩,⟨⟨Z186,Z2810,Z186,Z186⟩,⟨Z761,Z3546,Z761,Z761⟩,(R Z1497 u94 94),(R u41 Z2126 41)⟩,⟨⟨Z292,(R u60 Z3072 60),Z292,Z292⟩,⟨Z967,Z3677,Z967,Z967⟩,Z1609,(R u41 Z2283 41)⟩,⟨⟨Z472,Z3258,Z472,Z472⟩,⟨Z1174,Z3831,Z1174,Z1174⟩,Z1834,Z2426⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2692 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z634,Z3420,Z634,Z634⟩,(R u89 Z1379 89),Z2017⟩,⟨⟨(R u1 Z212 1),Z2832,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z779,Z3575,Z779,Z779⟩,Z1520,(R u41 Z2172 41)⟩,⟨⟨Z309,Z3133,Z309,Z309⟩,⟨Z1017,Z3712,Z1017,Z1017⟩,Z1726,Z2341⟩,⟨⟨Z500,(R u60 Z3275 60),Z500,Z500⟩,⟨(R u24 Z1203 24),Z3861,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z1870 u116 116),Z2466⟩⟩,⟨⟨⟨Z141,Z2743,Z141,Z141⟩,⟨Z689,Z3449,Z689,Z689⟩,(R u60 Z1412 60),Z2062⟩,⟨⟨Z250,(R u60 Z2957 60),Z250,Z250⟩,⟨Z795,Z3613,Z795,Z795⟩,Z1568,(R u105 Z2211 105)⟩,⟨⟨Z332,Z3177,Z332,Z332⟩,⟨Z1070,Z3761,Z1070,Z1070⟩,Z1757,Z2373⟩,⟨⟨Z532,Z3304,Z532,Z532⟩,⟨(R u24 Z1219 24),Z3878,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R (R Z1919 u97 97) u109 109),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2586 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z579,Z3328,Z579,Z579⟩,⟨(R u25 Z1294 25),Z3910,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1965⟩,⟨⟨Z174,Z2794,Z174,Z174⟩,⟨Z738,Z3505,Z738,Z738⟩,(R u25 Z1454 25),(R u41 Z2085 41)⟩,⟨⟨Z277,Z3018,Z277,Z277⟩,⟨(R Z933 u81 81),Z3653,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1596,Z2254⟩,⟨⟨Z380,Z3229,Z380,Z380⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z3808,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,Z1800,Z2398⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z2643 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z614 u80 80),Z3385,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1345 25),Z1996⟩,⟨⟨Z190,Z2817,Z190,Z190⟩,⟨Z766,Z3551,Z766,Z766⟩,Z1508,(R u105 Z2145 105)⟩,⟨⟨Z296,(R u60 Z3076 60),Z296,Z296⟩,⟨Z971,Z3683,Z971,Z971⟩,(R u24 Z1620 24),(R u41 Z2293 41)⟩,⟨⟨Z476,Z3262,Z476,Z476⟩,⟨Z1188,Z3847,Z1188,Z1188⟩,(R Z1841 u40 40),(R Z2430 u109 109)⟩⟩,⟨⟨⟨Z113,Z2705,Z113,Z113⟩,⟨Z646,Z3427,Z646,Z646⟩,Z1392,Z2022⟩,⟨⟨(R u65 Z225 65),Z2840,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z783,Z3587,Z783,Z783⟩,Z1525,(R u41 Z2183 41)⟩,⟨⟨Z316,(R (R Z3152 u109 109) u121 121),Z316,Z316⟩,⟨(R (R Z1037 u88 88) u116 116),Z3719,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z1730,Z2345⟩,⟨⟨(R Z509 u73 73),Z3279,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u24 Z1207 24),Z3866,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z1875,Z2475⟩⟩,⟨⟨⟨Z149,Z2747,Z149,Z149⟩,⟨Z694,Z3455,Z694,Z694⟩,Z1425,Z2066⟩,⟨⟨Z257,(R u60 Z2961 60),Z257,Z257⟩,⟨Z898,Z3617,Z898,Z898⟩,Z1572,Z2228⟩,⟨⟨Z336,Z3181,Z336,Z336⟩,⟨Z1077,Z3765,Z1077,Z1077⟩,(R Z1763 u97 97),(R Z2377 u109 109)⟩,⟨⟨Z543,(R Z3311 u124 124),Z543,Z543⟩,⟨(R u24 Z1223 24),Z3882,(R u24 Z1223 24),(R u24 Z1223 24)⟩,Z1929,Z2522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2591 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z587,Z3334,Z587,Z587⟩,Z1314,(R Z1973 u118 118)⟩,⟨⟨Z178,Z2801,Z178,Z178⟩,⟨Z742,Z3522,Z742,Z742⟩,(R u25 Z1466 25),(R u105 Z2101 105)⟩,⟨⟨Z284,(R (R Z3049 u121 121) u124 124),Z284,Z284⟩,⟨Z943,Z3665,Z943,Z943⟩,Z1601,Z2262⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3233,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1148,Z3821,Z1148,Z1148⟩,(R Z1815 u97 97),Z2402⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z618,Z3394,Z618,Z618⟩,(R u25 Z1356 25),(R Z2000 u40 40)⟩,⟨⟨Z194,Z2821,Z194,Z194⟩,⟨Z770,Z3559,Z770,Z770⟩,Z1512,(R u105 Z2149 105)⟩,⟨⟨Z300,Z3107,Z300,Z300⟩,⟨Z981,Z3697,Z981,Z981⟩,(R (R Z1654 u88 88) u94 94),Z2329⟩,⟨⟨(R Z481 u9 9),Z3266,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1193,Z3852,Z1193,Z1193⟩,Z1855,(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2724 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3433,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1402,Z2027⟩,⟨⟨(R u65 Z232 65),(R Z2861 u40 40),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z787,Z3596,Z787,Z787⟩,Z1557,Z2195⟩,⟨⟨Z320,Z3163,Z320,Z320⟩,⟨(R (R Z1041 u88 88) u116 116),Z3735,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R Z1737 u33 33),Z2349⟩,⟨⟨Z518,(R u60 Z3283 60),Z518,Z518⟩,⟨(R u24 Z1211 24),Z3870,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1886,(R Z2484 u80 80)⟩⟩,⟨⟨⟨Z153,Z2751,Z153,Z153⟩,⟨Z702,Z3462,Z702,Z702⟩,Z1432,Z2070⟩,⟨⟨Z261,Z2990,Z261,Z261⟩,⟨(R Z905 u17 17),Z3632,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1581,Z2232⟩,⟨⟨Z343,(R (R Z3206 u94 94) u118 118),Z343,Z343⟩,⟨(R Z1093 u81 81),Z3773,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1772,Z2382⟩,⟨⟨Z555,(R Z3316 u124 124),Z555,Z555⟩,⟨(R u25 Z1257 25),Z3886,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1934,(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2614 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z591,Z3339,Z591,Z591⟩,(R u89 Z1322 89),Z1977⟩,⟨⟨Z182,Z2805,Z182,Z182⟩,⟨Z747,Z3536,Z747,Z747⟩,(R u89 Z1486 89),(R u41 Z2121 41)⟩,⟨⟨Z288,(R u60 Z3062 60),Z288,Z288⟩,⟨(R Z958 u17 17),Z3671,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1605,(R Z2272 u124 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3237,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1157 24),Z3827,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z1822,Z2416⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2682 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z627,Z3412,Z627,Z627⟩,(R u89 Z1369 89),Z2010⟩,⟨⟨(R u1 Z201 1),Z2828,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z774 u80 80),Z3566,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1516,(R u105 Z2153 105)⟩,⟨⟨Z305,Z3119,Z305,Z305⟩,⟨Z999,Z3704,Z999,Z999⟩,Z1712,Z2337⟩,⟨⟨Z496,(R u60 Z3270 60),Z496,Z496⟩,⟨(R Z1198 u88 88),Z3857,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1866,(R Z2460 u40 40)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2736,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z677,Z3439,Z677,Z677⟩,Z1408,Z2058⟩,⟨⟨(R u65 Z239 65),(R (R Z2890 u88 88) u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z791,Z3603,Z791,Z791⟩,Z1561,(R u105 Z2200 105)⟩,⟨⟨Z328,Z3167,Z328,Z328⟩,⟨(R Z1064 u17 17),Z3756,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1752,Z2369⟩,⟨⟨Z522,Z3294,Z522,Z522⟩,⟨(R u24 Z1215 24),Z3874,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R Z1897 u33 33),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z157,Z2756,Z157,Z157⟩,⟨(R (R Z718 u80 80) u94 94),Z3467,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R Z1443 u124 124),Z2074⟩,⟨⟨Z265,(R (R Z2996 u121 121) u124 124),Z265,Z265⟩,⟨Z920,Z3639,Z920,Z920⟩,Z1585,Z2236⟩,⟨⟨Z348,(R (R Z3210 u94 94) u118 118),Z348,Z348⟩,⟨(R u24 Z1109 24),Z3784,(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z1783,Z2387⟩,⟨⟨(R Z564 u73 73),Z3320,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1273 89),Z3898,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1945 u40 40),(R u113 Z2556 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2576 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z571,Z3325,Z571,Z571⟩,⟨(R u25 Z1291 25),Z3907,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1950 u40 40)⟩,⟨⟨Z165,Z2791,Z165,Z165⟩,⟨Z724,Z3498,Z724,Z724⟩,(R u25 Z1448 25),Z2080⟩,⟨⟨Z272,(R u60 Z3007 60),Z272,Z272⟩,⟨Z926,Z3649,Z926,Z926⟩,Z1593,Z2241⟩,⟨⟨(R u24 Z359 24),Z3226,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1120,Z3801,Z1120,Z1120⟩,Z1796,Z2392⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z2637 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z605,Z3370,Z605,Z605⟩,(R u25 Z1342 25),Z1993⟩,⟨⟨Z187,Z2813,Z187,Z187⟩,⟨Z762,Z3547,Z762,Z762⟩,Z1502,(R u41 Z2127 41)⟩,⟨⟨Z293,(R u60 Z3073 60),Z293,Z293⟩,⟨Z968,Z3679,Z968,Z968⟩,(R u24 Z1611 24),(R u41 Z2287 41)⟩,⟨⟨Z473,Z3259,Z473,Z473⟩,⟨Z1185,Z3832,Z1185,Z1185⟩,Z1838,Z2427⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2693 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z638,Z3422,Z638,Z638⟩,(R u89 Z1380 89),Z2018⟩,⟨⟨(R u1 Z213 1),Z2833,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z780,Z3578,Z780,Z780⟩,Z1521,(R u41 Z2173 41)⟩,⟨⟨Z310,Z3135,Z310,Z310⟩,⟨Z1018,Z3713,Z1018,Z1018⟩,Z1727,Z2342⟩,⟨⟨Z501,(R u60 Z3276 60),Z501,Z501⟩,⟨(R u24 Z1204 24),Z3862,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1871,Z2467⟩⟩,⟨⟨⟨Z146,Z2744,Z146,Z146⟩,⟨Z690,Z3451,Z690,Z690⟩,(R u60 Z1413 60),Z2063⟩,⟨⟨Z251,(R u60 Z2958 60),Z251,Z251⟩,⟨Z796,Z3614,Z796,Z796⟩,Z1569,(R u105 Z2212 105)⟩,⟨⟨Z333,Z3178,Z333,Z333⟩,⟨Z1071,Z3762,Z1071,Z1071⟩,(R Z1760 u97 97),Z2374⟩,⟨⟨(R Z533 u9 9),Z3305,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u24 Z1220 24),Z3879,(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R (R Z1922 u97 97) u109 109),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2587 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z580,Z3331,Z580,Z580⟩,⟨(R u25 Z1295 25),Z3911,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1968⟩,⟨⟨Z175,Z2795,Z175,Z175⟩,⟨Z739,Z3506,Z739,Z739⟩,(R u25 Z1459 25),(R u41 Z2086 41)⟩,⟨⟨Z281,(R Z3025 u57 57),Z281,Z281⟩,⟨(R Z934 u81 81),Z3654,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1597,Z2256⟩,⟨⟨Z383,Z3230,Z383,Z383⟩,⟨(R (R Z1144 u88 88) u118 118),Z3813,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1801,Z2399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z615,Z3388,Z615,Z615⟩,(R u25 Z1352 25),Z1997⟩,⟨⟨Z191,Z2818,Z191,Z191⟩,⟨Z767,Z3553,Z767,Z767⟩,Z1509,(R u105 Z2146 105)⟩,⟨⟨Z297,(R u60 Z3077 60),Z297,Z297⟩,⟨Z972,Z3684,Z972,Z972⟩,Z1629,(R u41 Z2294 41)⟩,⟨⟨Z477,Z3263,Z477,Z477⟩,⟨Z1189,Z3848,Z1189,Z1189⟩,(R Z1843 u40 40),(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2718 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z647,Z3428,Z647,Z647⟩,Z1394,Z2024⟩,⟨⟨(R u65 Z226 65),(R u24 Z2844 24),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z784,Z3589,Z784,Z784⟩,Z1553,(R u41 Z2184 41)⟩,⟨⟨Z317,(R (R Z3156 u109 109) u121 121),Z317,Z317⟩,⟨(R (R Z1038 u88 88) u116 116),Z3722,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,Z1731,Z2346⟩,⟨⟨(R Z510 u73 73),Z3280,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u24 Z1208 24),Z3867,(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z1879,Z2478⟩⟩,⟨⟨⟨Z150,Z2748,Z150,Z150⟩,⟨Z695,Z3456,Z695,Z695⟩,Z1426,Z2067⟩,⟨⟨Z258,(R u60 Z2962 60),Z258,Z258⟩,⟨Z900,Z3618,Z900,Z900⟩,Z1573,(R u60 Z2229 60)⟩,⟨⟨Z340,Z3182,Z340,Z340⟩,⟨Z1082,Z3767,Z1082,Z1082⟩,Z1765,(R Z2378 u109 109)⟩,⟨⟨Z544,(R Z3312 u124 124),Z544,Z544⟩,⟨(R u24 Z1224 24),Z3883,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z1930,(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2600,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z588,Z3335,Z588,Z588⟩,(R u89 Z1316 89),(R Z1974 u118 118)⟩,⟨⟨Z179,Z2802,Z179,Z179⟩,⟨Z743,Z3524,Z743,Z743⟩,Z1471,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z285,(R u60 Z3054 60),Z285,Z285⟩,⟨Z945,Z3666,Z945,Z945⟩,Z1602,Z2264⟩,⟨⟨(R Z402 u88 88),Z3234,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1152 24),Z3823,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z1817 u97 97),Z2413⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z2648 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z620,Z3395,Z620,Z620⟩,(R u25 Z1357 25),(R Z2001 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2822,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z771 u80 80),Z3560,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1513,(R u105 Z2150 105)⟩,⟨⟨Z302,Z3108,Z302,Z302⟩,⟨(R Z986 u81 81),Z3699,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),Z2331⟩,⟨⟨(R Z482 u9 9),Z3267,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1195 u88 88),Z3854,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1857,(R Z2457 u40 40)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2725 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3434,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u60 Z1403 60),Z2028⟩,⟨⟨(R u65 Z233 65),Z2874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z788,Z3598,Z788,Z788⟩,Z1558,(R u105 Z2197 105)⟩,⟨⟨Z321,Z3164,Z321,Z321⟩,⟨Z1042,Z3738,Z1042,Z1042⟩,Z1749,Z2366⟩,⟨⟨Z519,Z3284,Z519,Z519⟩,⟨(R u24 Z1212 24),Z3871,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1887,(R Z2485 u80 80)⟩⟩,⟨⟨⟨Z154,Z2752,Z154,Z154⟩,⟨Z704,Z3463,Z704,Z704⟩,Z1434,Z2071⟩,⟨⟨Z262,Z2991,Z262,Z262⟩,⟨(R Z906 u17 17),Z3633,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1582,(R u60 Z2233 60)⟩,⟨⟨Z344,(R Z3207 u94 94),Z344,Z344⟩,⟨(R Z1094 u81 81),Z3774,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1773,Z2384⟩,⟨⟨Z556,Z3317,Z556,Z556⟩,⟨(R u25 Z1261 25),Z3893,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1941,(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u113 Z2617 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z593,Z3341,Z593,Z593⟩,(R u89 Z1323 89),Z1989⟩,⟨⟨Z183,Z2806,Z183,Z183⟩,⟨Z748,Z3542,Z748,Z748⟩,(R u89 Z1490 89),(R u41 Z2122 41)⟩,⟨⟨Z289,(R u60 Z3066 60),Z289,Z289⟩,⟨(R Z959 u17 17),Z3672,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1606,(R Z2273 u124 124)⟩,⟨⟨Z459,Z3245,Z459,Z459⟩,⟨(R u24 Z1158 24),Z3828,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z1827,Z2417⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2686 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z628,Z3415,Z628,Z628⟩,(R u89 Z1370 89),Z2011⟩,⟨⟨(R u1 Z205 1),Z2829,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z775 u80 80),Z3570,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1517,Z2169⟩,⟨⟨Z306,Z3121,Z306,Z306⟩,⟨(R u24 Z1006 24),Z3706,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1723,Z2338⟩,⟨⟨Z497,(R u60 Z3271 60),Z497,Z497⟩,⟨(R Z1199 u88 88),Z3858,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z1867 u116 116),(R Z2461 u40 40)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z679,Z3445,Z679,Z679⟩,(R u60 Z1409 60),Z2059⟩,⟨⟨Z244,(R (R Z2891 u88 88) u116 116),Z244,Z244⟩,⟨Z792,Z3604,Z792,Z792⟩,Z1562,(R u105 Z2207 105)⟩,⟨⟨Z329,Z3168,Z329,Z329⟩,⟨(R Z1065 u17 17),Z3758,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1753,Z2370⟩,⟨⟨Z529,Z3298,Z529,Z529⟩,⟨(R u24 Z1216 24),Z3875,(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z1900,(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z158,Z2757,Z158,Z158⟩,⟨(R Z719 u80 80),Z3488,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1444 u124 124),Z2075⟩,⟨⟨Z266,Z2999,Z266,Z266⟩,⟨Z921,Z3641,Z921,Z921⟩,Z1586,(R u60 Z2237 60)⟩,⟨⟨Z350,Z3211,Z350,Z350⟩,⟨(R u24 Z1110 24),Z3787,(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z1784,Z2388⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨(R u89 Z1277 89),Z3901,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1946 u40 40),(R u113 Z2557 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)

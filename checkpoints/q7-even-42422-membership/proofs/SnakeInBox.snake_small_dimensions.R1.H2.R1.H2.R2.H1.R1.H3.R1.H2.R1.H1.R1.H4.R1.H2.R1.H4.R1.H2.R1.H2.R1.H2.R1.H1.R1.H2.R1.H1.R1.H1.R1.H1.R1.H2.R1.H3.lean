import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727060930661) (lf 57349) (lf 57349)) (node (lf 963870386419851398) (lf 3195187) (lf 963870386419851398) (lf 963870386419851398)) (lf 8781505959233624260750) (lf 185823505596500)) (node (node (lf 22541666230281) (lf 2007157) (lf 22541666230281) (lf 22541666230281)) (node (lf 10805813397) (lf 1277980) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 8120901657)) (node (node (lf 112710479093899) (lf 1153058410315284696) (lf 112710479093899) (lf 112710479093899)) (lf 125905692598437) (lf 69823216705583) (lf 69825364451407)) (node (node (lf 88520417992845) (lf 9408965512754617893054) (lf 88520417992845) (lf 88520417992845)) (lf 32438747488267) (lf 12175328519692063694858) (lf 6778560549))) (node (node (node (lf 4630683653) (lf 62129856929839) (lf 4630683653) (lf 4630683653)) (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (lf 483383) (lf 16443449557)) (node (node (lf 756688309946753156) (lf 136905641074869) (lf 756688309946753156) (lf 756688309946753156)) (lf 423372451913875478) (lf 101716973658265) (lf 6376087579)) (node (node (lf 7527046286980976582788) (lf 13946297033705294348346) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 10847144912193109426215) (lf 1613893) (lf 140202699579599)) (node (node (lf 15944596496389) (lf 3195139) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 486439342458880068) (lf 6912794663))) (node (node (node (lf 2617319431) (lf 140203907735787) (lf 2617319431) (lf 2617319431)) (node (lf 32437539397643) (lf 3228003) (lf 32437539397643) (lf 32437539397643)) (lf 12416622741) (lf 6376054807)) (node (node (lf 10403045515) (lf 65427854778423) (lf 10403045515) (lf 10403045515)) (lf 8191210140627843104918) (lf 1532075) (lf 53332555702301)) (node (node (lf 43433863536647) (lf 68727262249052) (lf 43433863536647) (lf 43433863536647)) (lf 31338833174537) (lf 5302181895) (lf 141302345490653)) (node (node (lf 99516071190661) (lf 3293455) (lf 99516071190661) (lf 99516071190661)) (lf 11611185293) (lf 61028197556295) (lf 7584161893))) (node (node (node (lf 13355901063) (lf 9372026984762366017742) (lf 13355901063) (lf 13355901063)) (node (lf 102265051635850) (lf 3342709) (lf 102265051635850) (lf 102265051635850)) (lf 4353710855362368028694) (lf 1777753)) (node (node (lf 42332338626565) (lf 1144050661371723958) (lf 42332338626565) (lf 42332338626565)) (lf 1008894837821472912) (lf 102266662387868) (lf 121510330736797)) (node (node (lf 113811198697611) (lf 572024230805094462) (lf 113811198697611) (lf 113811198697611)) (lf 97318121824393) (lf 5973254153) (lf 876645)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (lf 105015240155279) (lf 113813078204559) (lf 8255266859)))) (node (node (node (node (lf 1106053) (lf 68727060930605) (lf 1106053) (lf 1106053)) (node (lf 48929945346069) (lf 3326259) (lf 48929945346069) (lf 48929945346069)) (lf 97318524493969) (lf 6241853525)) (node (node (lf 84122371432583) (lf 66528306044981) (lf 84122371432583) (lf 84122371432583)) (node (lf 121506572181645) (lf 1425454) (lf 121506572181645) (lf 121506572181645)) (lf 3825639449) (lf 136904298930389)) (node (node (lf 112709673787525) (lf 1153058410315055288) (lf 112709673787525) (lf 112709673787525)) (lf 125905692565637) (lf 105015911243935) (lf 52232641437727)) (node (node (lf 97317584773263) (lf 141304358969585) (lf 97317584773263) (lf 97317584773263)) (lf 10994736874783114616842) (lf 128656552321162) (lf 15369543845))) (node (node (node (lf 10000343173) (lf 69826572574799) (lf 10000343173) (lf 10000343173)) (node (lf 101715631349897) (lf 3277139) (lf 101715631349897) (lf 101715631349897)) (lf 1532087) (lf 14832803989)) (node (node (lf 2885787659) (lf 1135043461982617780) (lf 2885787659) (lf 2885787659)) (lf 105014166282391) (lf 833265998702641304) (lf 4501428942933745811482)) (node (node (lf 43431850270731) (lf 139105067163835) (lf 43431850270731) (lf 43431850270731)) (lf 96218610196615) (lf 5704818693) (lf 1144037465621446862)) (node (node (lf 46730922074117) (lf 3260675) (lf 46730922074117) (lf 46730922074117)) (lf 59926403915789) (lf 486439342458830860) (lf 16040911015))) (node (node (node (lf 4764852231) (lf 132507192058063) (lf 4764852231) (lf 4764852231)) (node (lf 50029859659787) (lf 3178861) (lf 50029859659787) (lf 50029859659787)) (lf 2007221) (lf 4353854988144777674774)) (node (node (lf 13624369291) (lf 13798732086115580952630) (lf 13624369291) (lf 13624369291)) (lf 88521357631641) (lf 12819325083) (lf 68725718556701)) (node (node (lf 81605370723245044522893318) (lf 16980599005) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 57728185999397) (lf 127008023109831) (lf 141302345490593)) (node (node (lf 810733705035423876) (lf 3227925) (lf 810733705035423876) (lf 810733705035423876)) (lf 61026049810471) (lf 61028197556239) (lf 7047258153))) (node (node (node (lf 13745036271623) (lf 62129789829224) (lf 13745036271623) (lf 13745036271623)) (node (lf 51129237069837) (lf 3309943) (lf 51129237069837) (lf 51129237069837)) (lf 16577405111) (lf 8120901719)) (node (node (lf 24740957888517) (lf 2039929) (lf 24740957888517) (lf 24740957888517)) (lf 24741763391493) (lf 138550546104476) (lf 1135030266232471708)) (node (node (lf 113811198828687) (lf 141304358953183) (lf 113811198828687) (lf 113811198828687)) (lf 6789194545579406164104) (lf 48383209799688) (lf 1925349)) (node (node (lf 87421443301511) (lf 3227941) (lf 87421443301511) (lf 87421443301511)) (lf 131403384971431) (lf 131406606491847) (lf 16040943819)))) (node (node (node (node (lf 1089541) (lf 59930162339885) (lf 1089541) (lf 1089541)) (node (lf 396330512580509704) (lf 3293509) (lf 396330512580509704) (lf 396330512580509704)) (lf 132503030833321) (lf 7852499029)) (node (node (lf 92918464454789) (lf 13724936103172250566708) (lf 92918464454789) (lf 92918464454789)) (node (lf 17044242358287) (lf 1966192) (lf 17044242358287) (lf 17044242358287)) (lf 66524279119897) (lf 1008925627905638552)) (node (node (lf 95118293049477) (lf 69827377979483) (lf 95118293049477) (lf 95118293049477)) (lf 30239724216359) (lf 140200551833775) (lf 105784551419033653416149022)) (node (node (lf 97317584773257) (lf 141304224751841) (lf 97317584773257) (lf 97317584773257)) (lf 96218878664843) (lf 59928551710789) (lf 7986815079))) (node (node (node (lf 11074117765) (lf 69826438324271) (lf 11074117765) (lf 11074117765)) (node (lf 7969822190145161576596) (lf 3244381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639445) (lf 9003002018649834291348)) (node (node (lf 2885902347) (lf 69827109511255) (lf 2885902347) (lf 2885902347)) (lf 122606218076311) (lf 1116994424494424216) (lf 53332555816989)) (node (node (lf 25840603766799) (lf 2072701) (lf 25840603766799) (lf 25840603766799)) (lf 127004935774343) (lf 117111747289221) (lf 1843297)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (lf 59376648093708) (lf 121509793800333) (lf 1108016365720617126))) (node (node (node (lf 9597689991) (lf 132507191861423) (lf 9597689991) (lf 9597689991)) (node (lf 10404369013426501156891) (lf 3260783) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 14564384919)) (node (node (lf 15944059559947) (lf 136905775440087) (lf 15944059559947) (lf 15944059559947)) (lf 123705863954585) (lf 16845856923) (lf 105181121517887267174711324)) (node (node (lf 87420906365063) (lf 16980549853) (lf 87420906365063) (lf 87420906365063)) (lf 468405150323884068) (lf 126457663250566) (lf 141302345441441)) (node (node (lf 17044108140551) (lf 3162391) (lf 17044108140551) (lf 17044108140551)) (lf 495430047025676326) (lf 61029271330831) (lf 8121032745))) (node (node (node (lf 1677795335) (lf 7584202856) (lf 1677795335) (lf 1677795335)) (node (lf 50579481247756) (lf 3195259) (lf 50579481247756) (lf 50579481247756)) (lf 12282290327) (lf 66526963769429)) (node (node (lf 80999653353768227677749252) (lf 545000433883349048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 55528088969221) (lf 8523341883) (lf 69825498701915)) (node (node (lf 9346855575561) (lf 140204578693311) (lf 9346855575561) (lf 9346855575561)) (lf 828759099802173576) (lf 57180510781448) (lf 7852597349)) (node (node (lf 118207768879239) (lf 3211559) (lf 118207768879239) (lf 118207768879239)) (lf 105015105872015) (lf 999912930287337614) (lf 15772246187)))) (node (node (node (node (lf 1409392645) (lf 110016824868412175078228012) (lf 1409392645) (lf 1409392645)) (node (lf 84122774184073) (lf 3293511) (lf 84122774184073) (lf 84122774184073)) (lf 1080961229026328744) (lf 7852433429)) (node (node (lf 684626317392527492) (lf 139104933028069) (lf 684626317392527492) (lf 684626317392527492)) (lf 52228882915343) (lf 66524279021593) (lf 8255152219)) (node (node (lf 6346382602072256233604) (lf 68727731871803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 56627600613383) (lf 1144019321196298414) (lf 123710025162911)) (node (node (lf 792721505079378060) (lf 1157564759124410592) (lf 792721505079378060) (lf 792721505079378060)) (lf 102816082649227) (lf 59929625468997) (lf 7449927751))) (node (node (node (lf 7231862348606289805445) (lf 61029808201775) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1269787) (lf 3293535) (lf 1269787) (lf 1269787)) (lf 7852171285) (lf 7986683991)) (node (node (lf 9597722763) (lf 66528440148023) (lf 9597722763) (lf 9597722763)) (lf 122606218043535) (lf 8254873643) (lf 53332555767885)) (node (node (lf 43432789794827) (lf 68727329366109) (lf 43432789794827) (lf 43432789794827)) (lf 1035927981531652230) (lf 125358554259588) (lf 53332622934104)) (node (node (lf 10182981059645553156100) (lf 3293453) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 95119232770189) (lf 120960038027404) (lf 8121032807))) (node (node (node (lf 10134610055) (lf 140203773452495) (lf 10134610055) (lf 10134610055)) (node (lf 102815008792731) (lf 3195253) (lf 102815008792731) (lf 102815008792731)) (lf 7986421815) (lf 16577650887)) (node (node (lf 42333143932939) (lf 140204310323383) (lf 42333143932939) (lf 42333143932939)) (lf 123705863938193) (lf 12148121757) (lf 139103322218701)) (node (node (lf 113810124972175) (lf 69827243728991) (lf 113810124972175) (lf 113810124972175)) (lf 97318121824421) (lf 7047159879) (lf 1153045214564941984)) (node (node (lf 47830433718279) (lf 3293463) (lf 47830433718279) (lf 47830433718279)) (lf 97318524510375) (lf 495447641359466510) (lf 7315742763))) (node (node (node (lf 1140924421) (lf 16175186096) (lf 1140924421) (lf 1140924421)) (node (lf 121506572230805) (lf 3309947) (lf 121506572230805) (lf 121506572230805)) (lf 1515577) (lf 66526426865689)) (node (node (lf 86321394720907) (lf 544999333566283832) (lf 86321394720907) (lf 86321394720907)) (lf 10773348927599102173188) (lf 4228243487) (lf 53332690001951)) (node (node (lf 1140965388) (lf 9445881521099734106302) (lf 1140965388) (lf 1140965388)) (lf 25841543503883) (lf 43435877294091) (lf 7315693637)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (lf 8781505959783715651750) (lf 8781650092016033906830) (lf 62129722712109))))) (node (node (node (node (node (lf 90117) (lf 62129722662989) (lf 90117) (lf 90117)) (node (lf 1253401) (lf 3227955) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 1761493)) (node (node (lf 1677860873) (lf 68727597867109) (lf 1677860873) (lf 1677860873)) (node (lf 10805813389) (lf 1294366) (lf 10805813389) (lf 10805813389)) (lf 66524279136297) (lf 136904298930391)) (node (node (lf 112711552835723) (lf 1153058410315284664) (lf 112711552835723) (lf 112711552835723)) (lf 125906229469349) (lf 34638307647519) (lf 52232909873183)) (node (node (lf 97316511015053) (lf 141304359002361) (lf 97316511015053) (lf 97316511015053)) (lf 58827831894059) (lf 129206509478091) (lf 4280131071041755185188))) (node (node (node (lf 4630814725) (lf 69826572574823) (lf 4630814725) (lf 4630814725)) (node (lf 101715094446217) (lf 3162451) (lf 101715094446217) (lf 101715094446217)) (lf 168229171806260) (lf 14564368533)) (node (node (lf 1138699) (lf 139104664461525) (lf 1138699) (lf 1138699)) (lf 423372451913875470) (lf 136901614280873) (lf 8255135819)) (node (node (lf 1171471) (lf 13946306040904549089338) (lf 1171471) (lf 1171471)) (lf 10847144912192706764806) (lf 5704884293) (lf 122609976598687)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 24741897609229) (lf 414373501882368012) (lf 4353927054535982366758))) (node (node (node (lf 4764803079) (lf 132507192090831) (lf 4764803079) (lf 4764803079)) (node (lf 50029725442059) (lf 3260771) (lf 50029725442059) (lf 50029725442059)) (lf 16443187381) (lf 7986667591)) (node (node (lf 11476787339) (lf 13798732086666477748278) (lf 11476787339) (lf 11476787339)) (lf 8191210140627843104910) (lf 1532059) (lf 68725987057693)) (node (node (lf 43433863667727) (lf 17249050875) (lf 43433863667727) (lf 43433863667727)) (lf 57728185999399) (lf 5839052807) (lf 123710025212065)) (node (node (lf 117108257235077) (lf 3326223) (lf 117108257235077) (lf 117108257235077)) (lf 792728653582860428) (lf 43435743043599) (lf 62129454227497))) (node (node (node (lf 13356032135) (lf 9372026984762366017710) (lf 13356032135) (lf 13356032135)) (node (lf 102265185853578) (lf 3211639) (lf 102265185853578) (lf 102265185853578)) (lf 12819308727) (lf 6510288983)) (node (node (lf 24740957921293) (lf 1144050661371592886) (lf 24740957921293) (lf 24740957921293)) (lf 1008894837687255184) (lf 138550948823212) (lf 139103053717661)) (node (node (lf 96217938911367) (lf 572024230804963390) (lf 96217938911367) (lf 96217938911367)) (lf 101716705222821) (lf 7046995977) (lf 876647)) (node (node (lf 10256632915856673923078) (lf 3293467) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 131403519221903) (lf 131406606491851) (lf 7181262891)))) (node (node (node (node (lf 1138821) (lf 62129722466349) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 3350935) (lf 31337759285257) (lf 31337759285257)) (lf 132503030849705) (lf 5973385285)) (node (node (lf 92918464454791) (lf 68727329300565) (lf 92918464454791) (lf 92918464454791)) (node (lf 14832345237) (lf 1671244) (lf 14832345237) (lf 14832345237)) (lf 8120639541) (lf 123709622493337)) (node (node (lf 95118293082253) (lf 1153058410180837560) (lf 95118293082253) (lf 95118293082253)) (lf 1026919682362613892) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 88520417976457) (lf 141304358969569) (lf 88520417976457) (lf 88520417976457)) (lf 10994736881380184383498) (lf 128656686538890) (lf 134155788124324))) (node (node (node (lf 11074084997) (lf 69826572574767) (lf 11074084997) (lf 11074084997)) (node (lf 119309428072601) (lf 3293523) (lf 119309428072601) (lf 119309428072601)) (lf 12483739828) (lf 16443416773)) (node (node (lf 1812062219) (lf 1135041811574325428) (lf 1812062219) (lf 1812062219)) (lf 122606352326807) (lf 1116994424628740264) (lf 1810525)) (node (node (lf 17043571204103) (lf 140204578791611) (lf 17043571204103) (lf 17043571204103)) (lf 127005338443943) (lf 6778560517) (lf 1008928926440472734)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 24741830492172) (lf 121509793849541) (lf 16577781959))) (node (node (node (lf 2617434119) (lf 132507192058031) (lf 2617434119) (lf 2617434119)) (node (lf 50031738740763) (lf 3244397) (lf 50031738740763) (lf 50031738740763)) (lf 12148056213) (lf 14967054551)) (node (node (lf 13624500363) (lf 140204444672231) (lf 13624500363) (lf 13624500363)) (lf 88521357631633) (lf 16845889723) (lf 68725718491165)) (node (node (lf 87420906365067) (lf 141304224719069) (lf 87420906365067) (lf 87420906365067)) (lf 57727112224777) (lf 118211393151111) (lf 141302345474265)) (node (node (lf 954862087519273109) (lf 3277077) (lf 954862087519273109) (lf 954862087519273109)) (lf 61026049810447) (lf 61029271330887) (lf 8121098345))) (node (node (node (lf 22541129293831) (lf 62129789829224) (lf 22541129293831) (lf 22541129293831)) (node (lf 15944663597068) (lf 3342711) (lf 15944663597068) (lf 15944663597068)) (lf 12819292327) (lf 5973401625)) (node (node (lf 42333143932933) (lf 66528440393833) (lf 42333143932933) (lf 42333143932933)) (lf 55528357437477) (lf 1564735) (lf 1135028616360984732)) (node (node (lf 7600770206283894702214) (lf 140204578889967) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 828759099802173604) (lf 57179302821896) (lf 1925351)) (node (node (lf 100615985504407) (lf 3260709) (lf 100615985504407) (lf 100615985504407)) (lf 105015105904783) (lf 122609439662223) (lf 16040943787)))) (node (node (node (node (lf 872488965) (lf 68726792233005) (lf 872488965) (lf 872488965)) (node (lf 396347555212083220) (lf 3342661) (lf 396347555212083220) (lf 396347555212083220)) (lf 132503030833297) (lf 6241820693)) (node (node (lf 92919001325701) (lf 13724936103172250435636) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696870935) (lf 2031736) (lf 34636696870935) (lf 34636696870935)) (lf 3825541145) (lf 1117012018962530456)) (node (node (lf 112710479093893) (lf 69827377979451) (lf 112710479093893) (lf 112710479093893)) (lf 25841275035655) (lf 140200551833759) (lf 105785658223678075989245982)) (node (node (lf 6493974569610265067656) (lf 141304224686305) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129204361732267) (lf 59929625469003) (lf 7047274567))) (node (node (node (lf 11074183301) (lf 61030076637231) (lf 11074183301) (lf 11074183301)) (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852204085) (lf 1761367)) (node (node (lf 5033385995) (lf 69827109511223) (lf 5033385995) (lf 5033385995)) (lf 105014032031887) (lf 1531963) (lf 68725718605901)) (node (node (lf 43432789811215) (lf 68727732084845) (lf 43432789811215) (lf 43432789811215)) (lf 819750800968704134) (lf 125907840311429) (lf 53332690051161)) (node (node (lf 10182836931263069331460) (lf 3350935) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11879686315) (lf 120960038027460) (lf 66528037642343))) (node (node (node (lf 10134560903) (lf 140203773485263) (lf 10134560903) (lf 10134560903)) (node (lf 10404369013426366930954) (lf 3285391) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4228325431) (lf 14967038151)) (node (node (lf 24740152582155) (lf 136905775440055) (lf 24740152582155) (lf 24740152582155)) (lf 123705863954577) (lf 12550774941) (lf 123709890928845)) (node (node (lf 96216999387271) (lf 1153060609606975708) (lf 96216999387271) (lf 96216999387271)) (lf 468396903785332744) (lf 126458200121478) (lf 1153045214564942040)) (node (node (lf 30238650343447) (lf 3211543) (lf 30238650343447) (lf 30238650343447)) (lf 495421800352890894) (lf 495447641359466566) (lf 1925227))) (node (node (node (lf 2751537159) (lf 7584186472) (lf 2751537159) (lf 2751537159)) (node (lf 50579481198604) (lf 3219847) (lf 50579481198604) (lf 50579481198604)) (lf 16577388711) (lf 53332287332377)) (node (node (lf 81000833945388945089052676) (lf 545000433883217976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 55528894341157) (lf 4228309039) (lf 53332690034719)) (node (node (lf 9346788458504) (lf 140204310257855) (lf 9346788458504) (lf 9346788458504)) (lf 828759099802157192) (lf 1663051) (lf 7047258181)) (node (node (lf 118209782161559) (lf 3260711) (lf 118209782161559) (lf 118209782161559)) (lf 131404458746023) (lf 1071970524325265550) (lf 1126030764498567338)))) (node (node (node (node (lf 2483134469) (lf 1957999) (lf 2483134469) (lf 2483134469)) (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 1080961229026328720) (lf 4280059004650550493204)) (node (node (lf 756683911430455428) (lf 139104933028053) (lf 756683911430455428) (lf 756683911430455428)) (lf 52228882882575) (lf 101717107875993) (lf 6241869851)) (node (node (lf 7526974222789667537028) (lf 69827243630683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 30239724199943) (lf 1144019321196298398) (lf 140202833862863)) (node (node (lf 792721505079378056) (lf 1157564759124345056) (lf 792721505079378056) (lf 792721505079378056)) (lf 129205167055019) (lf 51132458639373) (lf 7449927719))) (node (node (node (lf 1105927) (lf 69826438094895) (lf 1105927) (lf 1105927)) (node (lf 17044376608779) (lf 3318163) (lf 17044376608779) (lf 17044376608779)) (lf 522448346657619988) (lf 5973401623)) (node (node (lf 10403029131) (lf 69826975162455) (lf 10403029131) (lf 10403029131)) (lf 122608365592727) (lf 8254873627) (lf 68725987057749)) (node (node (lf 43433863536651) (lf 68727664967788) (lf 43433863536651) (lf 43433863536651)) (lf 1384489) (lf 1630279) (lf 6510329948)) (node (node (lf 86321931657349) (lf 3326221) (lf 86321931657349) (lf 86321931657349)) (lf 11611234445) (lf 120960037978252) (lf 66527500754985))) (node (node (node (lf 11208351879) (lf 140203773452463) (lf 11208351879) (lf 11208351879)) (node (lf 102814874558603) (lf 3228021) (lf 102814874558603) (lf 102814874558603)) (lf 3691307031) (lf 14430036119)) (node (node (lf 42334217674763) (lf 140204310192311) (lf 42334217674763) (lf 42334217674763)) (lf 123705863905425) (lf 16980025517) (lf 123709890863261)) (node (node (lf 113811198713999) (lf 69827243663455) (lf 113811198713999) (lf 113811198713999)) (lf 101716168335525) (lf 5973270537) (lf 1153045214564909216)) (node (node (lf 47832447000599) (lf 3326231) (lf 47832447000599) (lf 47832447000599)) (lf 105015240155303) (lf 495447641359433742) (lf 8255299691))) (node (node (node (lf 22541666164741) (lf 140753663541424) (lf 22541666164741) (lf 22541666164741)) (node (lf 10537361549) (lf 3342715) (lf 10537361549) (lf 10537361549)) (lf 3825655849) (lf 8120967257)) (node (node (lf 95117487743115) (lf 141303956299961) (lf 95117487743115) (lf 95117487743115)) (lf 10773348927599370608644) (lf 8523341871) (lf 69825498701903)) (node (node (lf 1140965384) (lf 9445881521099733975230) (lf 1140965384) (lf 1140965384)) (lf 58827026571307) (lf 12175256455500821782538) (lf 7315693605)) (node (node (lf 819742003801809030) (lf 3309867) (lf 819742003801809030) (lf 819742003801809030)) (lf 8781442908838841073806) (lf 712789) (lf 68726792478797))))) (node (node (node (node (node (lf 90119) (lf 62129722662957) (lf 90119) (lf 90119)) (node (lf 13745439023113) (lf 3277107) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526737) (lf 1753300)) (node (node (lf 2751602697) (lf 68727597867093) (lf 2751602697) (lf 2751602697)) (node (lf 14832378013) (lf 1376296) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 123709622509721)) (node (node (lf 86321394720901) (lf 9445854497302812229816) (lf 86321394720901) (lf 86321394720901)) (lf 125905424130181) (lf 69823216672815) (lf 69825364451359)) (node (node (lf 88520417992841) (lf 141304359002353) (lf 88520417992841) (lf 88520417992841)) (lf 58827026554891) (lf 113813212455051) (lf 16443547845))) (node (node (node (lf 2508919334607006007301) (lf 62129856897103) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 119307280490633) (lf 3195219) (lf 119307280490633) (lf 119307280490633)) (lf 1499317) (lf 14832804037)) (node (node (lf 1006739467) (lf 134705544077493) (lf 1006739467) (lf 1006739467)) (lf 423372451913842702) (lf 136901614280857) (lf 6107521051)) (node (node (lf 17043571204107) (lf 140204713140459) (lf 17043571204107) (lf 17043571204107)) (lf 10847144912193109417990) (lf 6778626117) (lf 140202699579551)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (lf 59926403964965) (lf 486431095920295948) (lf 16577847527))) (node (node (node (lf 1543626759) (lf 132507192090799) (lf 1543626759) (lf 1543626759)) (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 1482917) (lf 5839052823)) (node (node (lf 13624270987) (lf 13798732086666477617206) (lf 13624270987) (lf 13624270987)) (lf 8191210140627843072142) (lf 2056379) (lf 68725718556749)) (node (node (lf 81605370651179753903570950) (lf 139105067245789) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 57727112241161) (lf 56630151012359) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 61029271330891) (lf 8121032805))) (node (node (node (lf 7305658333200028598407) (lf 9372022478413690945710) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 12416639143) (lf 66526963769431)) (node (node (lf 42333143965709) (lf 1117028512710705334) (lf 42333143965709) (lf 42333143965709)) (lf 1351717) (lf 138550948823196) (lf 139103053652125)) (node (node (lf 113810124955783) (lf 572024230268092478) (lf 113810124955783) (lf 113810124955783)) (lf 101716168319113) (lf 7047159817) (lf 194620672491620)) (node (node (lf 10256777044238889312262) (lf 3326235) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 105015105904807) (lf 122609439694991) (lf 4501501009324950503466)))) (node (node (node (node (lf 1138823) (lf 68726792429645) (lf 1138823) (lf 1138823)) (node (lf 48929945329673) (lf 3178821) (lf 48929945329673) (lf 48929945329673)) (lf 132503030849681) (lf 5973385237)) (node (node (lf 92919001325703) (lf 68727329300533) (lf 92919001325703) (lf 92919001325703)) (node (lf 8117288054694580748428) (lf 1687630) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 31339638497305) (lf 136903762026649)) (node (node (lf 112710479126669) (lf 2056315) (lf 112710479126669) (lf 112710479126669)) (lf 1026919682631049348) (lf 140200551866527) (lf 69825364353055)) (node (node (lf 97316510998665) (lf 141304358904033) (lf 97316510998665) (lf 97316510998665)) (lf 10994736881380318601226) (lf 1679437) (lf 1892455))) (node (node (node (lf 13221568645) (lf 62129856700463) (lf 13221568645) (lf 13221568645)) (node (lf 6789122479188201341064) (lf 3342675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 14295802005)) (node (node (lf 2885804043) (lf 2023543) (lf 2885804043) (lf 2885804043)) (lf 105014166282383) (lf 1116994424628740248) (lf 53332555817037)) (node (node (lf 25839664226311) (lf 138555311341754) (lf 25839664226311) (lf 25839664226311)) (lf 100616656707719) (lf 11953940565911115702276) (lf 1144037465621446814)) (node (node (lf 29139004465157) (lf 3293443) (lf 29139004465157) (lf 29139004465157)) (lf 59376648142884) (lf 112713566560397) (lf 16577781927))) (node (node (node (lf 4765048839) (lf 140203907735759) (lf 4765048839) (lf 4765048839)) (node (lf 10404224882845128286218) (lf 3309933) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16443154597) (lf 14564384967)) (node (node (lf 7453250302387237781643) (lf 140204444672215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 123705863954589) (lf 12550758555) (lf 105181121531399715726983244)) (node (node (lf 96216999387275) (lf 17249050869) (lf 96216999387275) (lf 96216999387275)) (lf 57728185999369) (lf 127007486173319) (lf 123709890961569)) (node (node (lf 954862087519248516) (lf 3293461) (lf 954862087519248516) (lf 954862087519248516)) (lf 61026049777679) (lf 52232104501263) (lf 66528037642281))) (node (node (node (lf 1140924423) (lf 62129789829224) (lf 1140924423) (lf 1140924423)) (node (lf 414347110381682700) (lf 3162491) (lf 414347110381682700) (lf 414347110381682700)) (lf 12819292311) (lf 66526426882073)) (node (node (lf 42334217674757) (lf 66528440393817) (lf 42334217674757) (lf 42334217674757)) (lf 29139809902597) (lf 4228341807) (lf 1826911)) (node (node (lf 7600842271574514024582) (lf 140204578889919) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 792726454291169416) (lf 468422744456331272) (lf 15705358564)) (node (node (lf 118208171548823) (lf 3309861) (lf 118208171548823) (lf 118208171548823)) (lf 131404458746027) (lf 131406606491791) (lf 16846250187)))) (node (node (node (node (lf 1409359877) (lf 110016824881924623630630988) (lf 1409359877) (lf 1409359877)) (node (lf 396347555212083208) (lf 3162439) (lf 396347555212083208) (lf 396347555212083208)) (lf 132503030800529) (lf 7852433477)) (node (node (lf 92919001391241) (lf 13724918087123332661300) (lf 92919001391241) (lf 92919001391241)) (node (lf 52228882915351) (lf 2064508) (lf 52228882915351) (lf 52228882915351)) (lf 8120639529) (lf 6376104027)) (node (node (lf 112711552835717) (lf 68727732002907) (lf 112711552835717) (lf 112711552835717)) (lf 56628003282983) (lf 140200551768223) (lf 123710025162959)) (node (node (lf 720655664502898824) (lf 141303956250849) (lf 720655664502898824) (lf 720655664502898824)) (lf 102815948431499) (lf 51132458688525) (lf 7047274535))) (node (node (node (lf 13221666949) (lf 69826438291535) (lf 13221666949) (lf 13221666949)) (node (lf 7969822190145161576584) (lf 3211615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557072917) (lf 6376071255)) (node (node (lf 5033517067) (lf 66528440279127) (lf 5033517067) (lf 5033517067)) (lf 122606218076303) (lf 4228341787) (lf 51133398229021)) (node (node (lf 43433863553039) (lf 68727732084829) (lf 43433863553039) (lf 43433863553039)) (lf 1035927981531660455) (lf 116561924366468) (lf 53332622934104)) (node (node (lf 10182981046451145187332) (lf 3178765) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 97318390292621) (lf 990904631520952460) (lf 7584161895))) (node (node (node (lf 11208302727) (lf 140203773485231) (lf 11208302727) (lf 11208302727)) (node (lf 10404369013426501148682) (lf 3309935) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825655847) (lf 16577716439)) (node (node (lf 42332338626571) (lf 136905775308983) (lf 42332338626571) (lf 42332338626571)) (lf 88521223381137) (lf 16980074669) (lf 139103322218709)) (node (node (lf 113809185431687) (lf 2089087) (lf 113809185431687) (lf 113809185431687)) (lf 468405150323884040) (lf 5973270597) (lf 1013431976714764448)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (lf 495430047025676302) (lf 423381800648753166) (lf 7449976939))) (node (node (node (lf 13745036271621) (lf 141303419363505) (lf 13745036271621) (lf 13745036271621)) (node (lf 86322065875085) (lf 3244411) (lf 86322065875085) (lf 86322065875085)) (lf 16577388695) (lf 8120901717)) (node (node (lf 81000834017446539126980612) (lf 4464643554372395663416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55528357404677) (lf 4228309023) (lf 53332690001999)) (node (node (lf 9346788458504) (lf 140203773386943) (lf 9346788458504) (lf 9346788458504)) (lf 1400875) (lf 50033081294923) (lf 7047258149)) (node (node (lf 100615985488007) (lf 3309863) (lf 100615985488007) (lf 100615985488007)) (lf 131403384938639) (lf 1071978770998050958) (lf 68727060930667)))) (node (node (node (node (lf 4630618117) (lf 69826572574827) (lf 4630618117) (lf 4630618117)) (node (lf 101715094462601) (lf 3244363) (lf 101715094462601) (lf 101715094462601)) (lf 450613) (lf 14832836821)) (node (node (lf 756688309476966532) (lf 139104933028021) (lf 756688309476966532) (lf 756688309476966532)) (lf 279240221072211982) (lf 136901614297257) (lf 6376087627)) (node (node (lf 7527046286980976582794) (lf 69827243630651) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 56628003266567) (lf 1144019321196232862) (lf 123710025097375)) (node (node (lf 792721505079361672) (lf 3162371) (lf 792721505079361672) (lf 792721505079361672)) (lf 1053944578930204810) (lf 59928551661581) (lf 7986798663))) (node (node (node (lf 1006706695) (lf 110621361578709332567834702) (lf 1006706695) (lf 1006706695)) (node (lf 32437673631771) (lf 3162467) (lf 32437673631771) (lf 32437673631771)) (lf 1515701) (lf 6376054855)) (node (node (lf 11476770955) (lf 69826975162423) (lf 11476770955) (lf 11476770955)) (lf 7010483411371519295630) (lf 549473243359428634) (lf 53332555767837)) (node (node (lf 25840603750407) (lf 68727664967772) (lf 25840603750407) (lf 25840603750407)) (lf 22542605918217) (lf 5839118407) (lf 6510329944)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (lf 11879686309) (lf 1695823) (lf 7047274537))) (node (node (node (lf 13355835527) (lf 131407143362735) (lf 13355835527) (lf 13355835527)) (node (lf 102815008776331) (lf 3277173) (lf 102815008776331) (lf 102815008776331)) (lf 7986405415) (lf 16577650839)) (node (node (lf 15944059559941) (lf 135805189939383) (lf 15944059559941) (lf 15944059559941)) (lf 725166411895472272) (lf 16980025501) (lf 139103322218653)) (node (node (lf 96217938911371) (lf 69826975227999) (lf 96217938911371) (lf 96217938911371)) (lf 92919941079177) (lf 7047012361) (lf 1153045214430691488)) (node (node (lf 30238650327047) (lf 3162395) (lf 30238650327047) (lf 30238650327047)) (lf 97318524477583) (lf 122609439695047) (lf 7449960491))) (node (node (node (lf 1677795333) (lf 140753663541424) (lf 1677795333) (lf 1677795333)) (node (lf 121506572230797) (lf 1179664) (lf 121506572230797) (lf 121506572230797)) (lf 3825655833) (lf 6510288921)) (node (node (lf 112709673787531) (lf 141303956283577) (lf 112709673787531) (lf 112709673787531)) (lf 99517413531813) (lf 8523341855) (lf 53332689936415)) (node (node (lf 1140949000) (lf 9445881521099197104318) (lf 1140949000) (lf 1140949000)) (lf 32438613270539) (lf 12175328513094859710474) (lf 7852564549)) (node (node (lf 963870386419859607) (lf 3326251) (lf 963870386419859607) (lf 963870386419859607)) (lf 8781505959783715651726) (lf 745557) (lf 68726792478765))))) (node (node (node (node (node (lf 141837671120900) (lf 68727060930637) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759301653) (lf 3309875) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849709) (lf 1744981)) (node (node (lf 2751668233) (lf 68727597867061) (lf 2751668233) (lf 2751668233)) (node (lf 10537312397) (lf 1409068) (lf 10537312397) (lf 10537312397)) (lf 3825639465) (lf 136903762043033)) (node (node (lf 95117487743109) (lf 1121531563521802424) (lf 95117487743109) (lf 95117487743109)) (lf 99517413499013) (lf 69823216607263) (lf 69825364418639)) (node (node (lf 97316511015049) (lf 141304359002337) (lf 97316511015049) (lf 97316511015049)) (lf 10994520702001000833034) (lf 129206509461643) (lf 16443547813))) (node (node (node (lf 9463472261) (lf 62129856897071) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007061) (lf 3227987) (lf 119309428007061) (lf 119309428007061)) (lf 1532085) (lf 16443482325)) (node (node (lf 1812045835) (lf 1135043461982748852) (lf 1812045835) (lf 1812045835)) (lf 88521357582479) (lf 136901614182553) (lf 8255135771)) (node (node (lf 25839664226315) (lf 140204713140411) (lf 25839664226315) (lf 25839664226315)) (lf 100617059377319) (lf 5167947781) (lf 140202699514015)) (node (node (lf 29138736029701) (lf 3252619) (lf 29138736029701) (lf 29138736029701)) (lf 59926403964941) (lf 486439342458880012) (lf 16040911047))) (node (node (node (lf 2617368583) (lf 140203907735783) (lf 2617368583) (lf 2617368583)) (node (lf 32437673615371) (lf 3342691) (lf 32437673615371) (lf 32437673615371)) (lf 1482901) (lf 7986667543)) (node (node (lf 11476885643) (lf 13798705064517816729654) (lf 11476885643) (lf 11476885643)) (lf 8191210140077751713934) (lf 12819325099) (lf 51132995575837)) (node (node (lf 81605370723237347941498886) (lf 16980599029) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 31338833158153) (lf 12027736550504854511622) (lf 123710025179297)) (node (node (lf 117108525670533) (lf 3195157) (lf 117108525670533) (lf 117108525670533)) (lf 25841409253391) (lf 52232104534031) (lf 66527500738601))) (node (node (node (lf 1122313) (lf 1974385) (lf 1122313) (lf 1122313)) (node (lf 15944730714125) (lf 3277175) (lf 15944730714125) (lf 15944730714125)) (lf 12416639127) (lf 53332287348761)) (node (node (lf 42334217707533) (lf 1144050110474928310) (lf 42334217707533) (lf 42334217707533)) (lf 29140078370853) (lf 138550948757660) (lf 1135030266232471756)) (node (node (lf 113811198697607) (lf 572022031244836926) (lf 113811198697607) (lf 113811198697607)) (lf 101716705222793) (lf 57180510797892) (lf 1892581)) (node (node (lf 10256777044239291965446) (lf 3178789) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 96218744414351) (lf 131405532717199) (lf 16846282987)))) (node (node (node (node (lf 9262121092) (lf 68726792429613) (lf 9262121092) (lf 9262121092)) (node (lf 252215324504653832) (lf 3260741) (lf 252215324504653832) (lf 252215324504653832)) (lf 97318390276241) (lf 6241820741)) (node (node (lf 84122371432581) (lf 68727329169461) (lf 84122371432581) (lf 84122371432581)) (node (lf 1302559) (lf 1835104) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 136904298930329)) (node (node (lf 112711552868493) (lf 69827377979499) (lf 112711552868493) (lf 112711552868493)) (lf 1368103) (lf 105015642808479) (lf 105785658228184424664186958)) (node (node (lf 97317584773261) (lf 141304224751857) (lf 97317584773261) (lf 97317584773261)) (lf 102816082665643) (lf 51132458688581) (lf 7449944167))) (node (node (node (lf 10000375941) (lf 69826438324303) (lf 10000375941) (lf 10000375941)) (node (lf 7969714099905612644488) (lf 3178845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639461) (lf 16443416725)) (node (node (lf 5033287691) (lf 69827109511271) (lf 5033287691) (lf 5033287691)) (lf 87421577519247) (lf 1116994424628641944) (lf 68725987057755)) (node (node (lf 43431850270727) (lf 139654822969530) (lf 43431850270727) (lf 43431850270727)) (lf 127005875314855) (lf 125908377247941) (lf 1144036915261587614)) (node (node (lf 46731190509573) (lf 3318163) (lf 46731190509573) (lf 46731190509573)) (lf 59376648142860) (lf 121509793849485) (lf 15503777959))) (node (node (node (lf 2582715319200744800263) (lf 140203907735727) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 10404368998033204142090) (lf 3244399) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 16443154581) (lf 16577667287)) (node (node (lf 1155085) (lf 140204444672183) (lf 1155085) (lf 1155085)) (lf 88521357598865) (lf 16845856939) (lf 105180088500219139439820828)) (node (node (lf 113809185431691) (lf 17249050845) (lf 113809185431691) (lf 113809185431691)) (lf 252224121671548936) (lf 117661570228358) (lf 141302345474209)) (node (node (lf 1237015) (lf 3326229) (lf 1237015) (lf 1237015)) (lf 279249018239107086) (lf 61028197523471) (lf 7584161833))) (node (node (node (lf 22541666164743) (lf 7584202860) (lf 22541666164743) (lf 22541666164743)) (node (lf 50579481247764) (lf 3187075) (lf 50579481247764) (lf 50579481247764)) (lf 16577454263) (lf 6510288981)) (node (node (lf 42334217805837) (lf 545000433883349080) (lf 42334217805837) (lf 42334217805837)) (lf 55528894308389) (lf 4228341791) (lf 53332690034767)) (node (node (lf 1187857) (lf 140204578824415) (lf 1187857) (lf 1187857)) (lf 828755251310133384) (lf 57180510797832) (lf 1876069)) (node (node (lf 100615582834823) (lf 3326245) (lf 100615582834823) (lf 100615582834823)) (lf 131403384971407) (lf 1071978770998051014) (lf 16846250155)))) (node (node (node (node (lf 4630585349) (lf 110016382146554406048989228) (lf 4630585349) (lf 4630585349)) (node (lf 396347555212066824) (lf 3211591) (lf 396347555212066824) (lf 396347555212066824)) (lf 797232803100295312) (lf 5704818709)) (node (node (lf 6198790635083801870468) (lf 13724936101521842143284) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34636696870927) (lf 2080894) (lf 34636696870927) (lf 34636696870927)) (lf 8120639513) (lf 6241869899)) (node (node (lf 112711552966797) (lf 68727732002875) (lf 112711552966797) (lf 112711552966797)) (lf 30239321546759) (lf 860289795624386718) (lf 140202833862871)) (node (node (lf 792713258540826760) (lf 1157564759124410608) (lf 792713258540826760) (lf 792713258540826760)) (lf 129205167038635) (lf 59928551710733) (lf 7986864231))) (node (node (node (lf 13221798021) (lf 69826438291503) (lf 13221798021) (lf 13221798021)) (node (lf 7969822190145161560200) (lf 3244383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852171301) (lf 5973401671)) (node (node (lf 2730307288387953983499) (lf 66528440279095) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 105014031999119) (lf 3959775259) (lf 68725718605853)) (node (node (lf 25840603750411) (lf 68727732019293) (lf 25840603750411) (lf 25840603750411)) (lf 1035927981128999046) (lf 125358017388676) (lf 53332622934104)) (node (node (lf 10182981059645284720644) (lf 3244301) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 11611234469) (lf 112713499443340) (lf 62129454243881))) (node (node (node (lf 13355786375) (lf 131407411798191) (lf 13355786375) (lf 13355786375)) (node (lf 87421711769739) (lf 3178869) (lf 87421711769739) (lf 87421711769739)) (lf 3825655831) (lf 14967038103)) (node (node (lf 24740957888523) (lf 140204310323415) (lf 24740957888523) (lf 24740957888523)) (lf 123705863938201) (lf 16980074653) (lf 123709890928797)) (node (node (lf 96217938927759) (lf 69827243729007) (lf 96217938927759) (lf 96217938927759)) (lf 468405150323867656) (lf 4765294601) (lf 9445746397716005191840)) (node (node (lf 30238247673863) (lf 3277079) (lf 30238247673863) (lf 30238247673863)) (lf 495430047025643534) (lf 495439394686681102) (lf 8255283307))) (node (node (node (lf 22541129293829) (lf 17181843694) (lf 22541129293829) (lf 22541129293829)) (node (lf 10537361557) (lf 3277179) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651826838) (lf 5973385241)) (node (node (lf 81000834017453136196747268) (lf 545000433077911608) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 10773348923201055662084) (lf 8523341879) (lf 69825498701911)) (node (node (lf 9346788458504) (lf 9445881521099734106334) (lf 9346788458504) (lf 9346788458504)) (lf 32438747504683) (lf 58829174317131) (lf 7852630117)) (node (node (lf 118208171532423) (lf 3326247) (lf 118208171532423) (lf 118208171532423)) (lf 7010555477762724118670) (lf 1071978770998018190) (lf 62129722712141)))) (node (node (node (node (lf 2483200005) (lf 62129856929871) (lf 2483200005) (lf 2483200005)) (node (lf 119309428007063) (lf 3293515) (lf 119309428007063) (lf 119309428007063)) (lf 483381) (lf 14564368581)) (node (node (lf 756688309946753158) (lf 136905641205973) (lf 756688309946753158) (lf 756688309946753158)) (lf 423355409148067854) (lf 136901614297241) (lf 8255168603)) (node (node (lf 7527046286980775231620) (lf 69827243499579) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 10846928735012546469894) (lf 1144019320927797406) (lf 140202833862815)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 1053944579064422538) (lf 59929625468941) (lf 7986798631))) (node (node (node (lf 1543577607) (lf 110621361574202983892762670) (lf 1543577607) (lf 1543577607)) (node (lf 50029859676187) (lf 3195235) (lf 50029859676187) (lf 50029859676187)) (lf 12416622757) (lf 7986733143)) (node (node (lf 13624254603) (lf 69826975031351) (lf 13624254603) (lf 13624254603)) (lf 8191075032088930599054) (lf 1564859) (lf 68725987057741)) (node (node (lf 43432789794823) (lf 68727664902236) (lf 43432789794823) (lf 43432789794823)) (lf 57727112241189) (lf 6912860231) (lf 6510313560)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (lf 11879686285) (lf 52232104534087) (lf 66528037642341))) (node (node (node (lf 11208417415) (lf 140203773255855) (lf 11208417415) (lf 11208417415)) (node (lf 86871888846986) (lf 3309941) (lf 86871888846986) (lf 86871888846986)) (lf 7986405399) (lf 9076798002144061472918)) (node (node (lf 24740152582149) (lf 1144050661371723990) (lf 24740152582149) (lf 24740152582149)) (lf 1008894837821505688) (lf 16979959965) (lf 139103053717709)) (node (node (lf 113810124955787) (lf 572024230805094494) (lf 113810124955787) (lf 113810124955787)) (lf 101716705222823) (lf 7047159877) (lf 843877)) (node (node (lf 47830836371463) (lf 3244315) (lf 47830836371463) (lf 47830836371463)) (lf 131403519221927) (lf 131405532717255) (lf 8255266891))) (node (node (node (lf 2751537157) (lf 17181843632) (lf 2751537157) (lf 2751537157)) (node (lf 14832345243) (lf 1245208) (lf 14832345243) (lf 14832345243)) (lf 8120639543) (lf 66526963769369)) (node (node (lf 95118293049483) (lf 141303956054201) (lf 95118293049483) (lf 95118293049483)) (lf 95119098552453) (lf 34638576082975) (lf 69825498701855)) (node (node (lf 79724190736521) (lf 9445881518900173848766) (lf 79724190736521) (lf 79724190736521)) (lf 58826892337163) (lf 12175328519691929477130) (lf 7852564517)) (node (node (lf 963870386017198214) (lf 3162419) (lf 963870386017198214) (lf 963870386017198214)) (lf 8781505959783715618958) (lf 745559) (lf 59930564993069))))))
set_option maxRecDepth 524288 in
private def p700584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6439d46e7845a2a3c1338a81033e033c11c828d0d5600643738a8b0dc218143198b8e972313d40ee82a4971f1cfc39d860d0de606d45bfc601138a29bc51146e7845a099c540819f019e08e4146895116fe029c00c858d01ce2a1c59e86e714fe067c303861d036a27144cf899d000e04ac5c58b8d845e119c11b4b8b80ce05ea5a9c84b108a1db2116ca8f04ce2a040cf80cf04720a344a88b7f0d5608b45a98a8f04ce2a040cf80cf04720a344a88b7f152a08b400c80a70d5623a439f824d8ce62e2c20f8439049a24f44ef86a7134e289c5c44b8b837227144e6899f135e277452f824d09762caa5c4c6670ce618025c3c46d170d2dfe26f86e5150e039c5454b73839e08525b6c9550e5108b600c80a704ce2d74541819f019e2a0411c828d0d562a3c53f8b6d045a10f45b980f70742181427181ed16fd08b6547895116da29fc541819f047218140f68231045a192c0338b87857e2e16091817a96db067c0678267150208e414686ab014e006430381b5138a267c4ee8b6c9707197432a82c09703240c327890a96ff12fc1608b7d8dda1cea5b9c58d0dcd2da64848a929313267c511860092a3067c0678267150208e41468a8f13121094214845116d22a54371894f12a22dcc3024b7b901621ba5bbc8410ed92dce0cf8a8104720a343558b7316ee11a439f86610cfe2de64808a9296ef1cfc330867f16eb242c5494b7394fe2cdc5b78a9296e319ec39c4b6f8cf61cfa5b6c24f0d421cea5b4c19f019e099c5408239051a1aac05380191262138c1d080f1136a26dc5ae899f134e27744ff89c916d12dae048800e96d32d8c2118b67837212ec30c893c96c7107c1298b458de61cea4c4c19f019e099c5408239051a1aac0538019160a2a5459e8989087a138c2598b630c061b9c2c680f3136a26dc4cf89a713ba272412985fd0d4e2d140dc4b63833e033c1338a8104722c1459e843d09c612cc5438a95051a1aac0538019164e204c54586e10c092cd64ef8a6514052c9e5ac893f164e25024c4ca8f033e033c1338a8104722c1454a828d0d56029c00c8b350c061b9c2c680f3136a267c4ee89ff16ba262425a84f516a3094c21186a7168b10e449e4989814e0064133858d01e626d44cf899d000e2d145ae89b7134e27244ee8a81033e033c11c8b3d150e2c1454a8a7d051a1aac5a78a9316c62d444048a9113122a5c5b2c6ff0e752d465ac8b5096c7099c540819f019e08e459e8a87160a2a5414686ab014e00645b18809074e2a4443f8877081a206c544813d07a92d8e5408b05152a2d6459481b9152e17f4466825312062d86259844908552d764db89a7139226d44cf89dd049a093c20f85fd03712cd613380cf014e00645ae8b3496bf1aac39d4b5d951e18140cf8a8104720a343558b05152a2cf4543861d0c4e1b84545881316ba2d645a98b5196a22a444c48b29152d2d764858b5296b72a344268a90967b1364269842a966b067c0678267150208e45828a95051a029c00c8a7f168a2cd41478b3d16ad2d6621c894096af08c411b805304012d564c48a9296a72d3c5494b51901224fc4a084bb164f1a9c5934b4f8cfe1cfa5a6c71712f625fc3f3892c969723544844b4992261a9c12989df134e280c5138423035618025a3c68504612d164da89b7133e269c4ee89c9036706cc0da841f168717f41294b418dae18140fc871905812cfe4bd8a96967b18743024b3b811e003a59cc479092a2cb41164b3791aa127c3438904966b24c40cf80cf04ce2a0411c828d014e006407980f10b1a2cd44cf89c5036a181c3734b3590261aac4ee824d166712ec49f4b3192c625943cb88c6965f118c2154b2d812a2a12595c93d127e1ddc44a4b29927e2504489891108722c9e30c825303722c964ee8a6f13892c8e3e7887296432bbc4844b1f88d2118c4bd4b1d884e10a42544b1b96321c645778b0f0eb92c66577875a962f1c6c42f815b0bed2bce40d882915e60ff258ac2db04692c4e10282090ae12c264678b0908552c4644d889d113218142158ae10e2e2334288897e95f7142c57d4af58e2e2bd2587c6d50c092c3638b8b0b919a25ea583c899160e2b844668978961310f44854b0791361812582c4dd09ae10aa581c22d14fd2c0644c890295ff2154492897895df1a0c5774afd92ee25fc4938afb8a2210aa57cc1a1034a2b1a57bc5270a462b1e0038ac70c012bd6466865e95e7056c5464af18eb21d743258aef8d121812576c153029a003a575c12302b60a8c3868a8c95d30204573ca8515cb104443f4ae3882a21fa570c85510b61db256fc84f10f92b7644188f895b7056c0cb4ad990f62a4256bca450ec92b561bb83d495a71b0c55b8aab14462b465378a56959f1c6c3a94acd8eee1dfc1d84acb800e26bc4d64ac986ee0eaa563ca29158b294c4d44ac392ee2a5a560c84515112afe4278a96957b128c24e842a95771f2c47c4ab98f9a23e255bc6b10d7a180255ac2d314f92ace361873e95631e5c22f86470c02289451489a31356298c52188c9103a1d92557c68f14fe2ab604382169557184444b4aa981f60e441e14aa78b0616e2552c7cb0cf623ba195ca8506562a22551c585001d0dbe1b78a8495431f2c33d8566953f03142c54a9d8bde17dc06285889537202c439445991f223bc22c88c8953315c42b380430a8d) (ReplayFast.packedGroup 6 0x2a5c5a4893d087218645cb817a8497033c23c849714fe0b5c14686db0dae1d2c54586050462039c0f9822d967a2a1a103c20901e207641338a8111d226444c58a95152e288c16b82cd14fe2a0c27e824d040e092c0bd42078412099c54081d91446262c54b82cd15060b5c53f8991152a23a40538019045a081a511c1d904122654548898b152e264454a82671502029c11c8019033e033c14686ab0db62a2c4038b2892f71e841914297898a12fc4bc4295954e2a32104cb87150606cc07882091526125c127c24f17790a1643b8a90849f0a440b8820b8d020852104cb871506082454b84fd036603c4474820b04962ef2126c267014e00640348b510499092e13380a7003204ac14881710532001c10a899d13422694306899f1346269c4e28a6313be06e420e841f04a617fc3538b30841723a45c38a8304122a5c27e8267036603c4053801908fa1224105817b168612ec0958299000e258c4b2899d13421e5c4cf89a3138a298c0dc85fb118d081e23e84891686092c10384fd054a093c385861314461802116c0f104ce029c00c812b000e2e9c1274209970e2a0c0d980f104120a5c5de420981e2099c540822d152a2c144bd8285170e2a0c0d981d9014e00642288bbb1526020c24b8955052a2efc5cc820911e6085447c81d10f22001c46489a114e6298a116cb87150603c4053801904ce08b45d38007025606cc034817a977f07541528635042908b60d9822d092e2efc549422d92aa2e1c5418267014e00645e08267150225ec1428b87150606cc07881d9014e0064126822d052b0a440998bc3042908b611682098cc208243768752845b085414a822c849b099c053801900d205c41028007054a26744d286a1133e269c4e289df049a094a5e1ca8d0cc22b3a5e0c4b509ea2d0c21c893d12821a9c3eb892304a629e44f1ca3b13c52efe1338a8112f60a145c38a83036603c45dd81d8977b020c0bd4bbb95de1d4c38d8bba849f11f42448b430976093c12685fb139e2cac4d98a6097772a34599c083164f04cc0bd497b970e2a0c0d980f103b2099c54080a7047200640cf80cf051a1aac36e86db0dae181454a8a8b0c66039c5438b3d08a22e644bd8ba9152d25ee1338a81033e033c11c80f103b20a3436d8a8b01ce2a1c59e84d90dae181431986dd152a1aac5c38a830366029c00c88db12f62bec5448b270262201c599817a970f06cc07881d904ce2a0405382390032067c06782cd051a1aac36e86db0dae181454a8a8b0e32039c5438b3d1682144c54b8b29100e2e1c599cae9152106ce07881d904ce2a0405382390032067c0678a7f03660b5c003828d0db61b5c3028a8b0d0a039c5438b3d03e62e345a3806708c62d0454189ff825605ea078cb3304ce2a040ec819f019e08e453e82d9051a1b5c30286330db62a2c36e8a950d56029c00c8b2710262a1c0788b3d136a11444cf824f13fd2c9e1278b26977319843ad490995de2334484897b165f10f425f8b2e96bb104c43f497b8e2e25ec2628b4c9667099c54081d9033e033c11c8a7d05b20a3436d8a8b0dba2a5435580a700322d74078881316662c9a104c20905492ede0918143033210345444bb194c6231a5d1c253174618025d6c47717432a141938a88909b206c42685d915192e3e58284dd17592e2618983ce836726744d2899f134e27144ef81b296cf26940034b51974e001a3c9c5710ad21e4c2a342e18fae248a127c421176d08b6170822d133e2714126824f086210e410a893d03a21a9c518c00704a62e844d249e5908621243b6467390fe2a42229c9b313c90b860e982a508a60852127c4230372280c2fe89a713be094a126c41f16cd08b64ce89ff000e12d40e8812b05490766339816f045a2a3c13380a70032093410182e1051e093c30981d8849b099c5408a8f0ce6093454a822d003229fc1648a83171e184c34d81b509be272454389a701ce1b4651886d0849f1cec39f86a1049e2e8c5c449dd94ca289a126c22d0ce605bc5d8820305c20a3c5478267014e006412686bb03b31a6c5118ba70c02093c5c4800703b22774034899f138a2d42126c22d0ce605bc5d8820305c20a3c5478267014e0064126873e96a306e42188214849b19fc12649ff93ba27fc5a84bb789762e6449e4bb5909e2bec1fc4bb3876e0daa5d8c267150208b453f82c9150600640538673151e2e3c35d869b14462e9c0da8601000e271437c812b03be267c15289dd096a094a5c7cb8f175f1be439d4ba78d36184c4ce8ba713492eb64678afc8ce7099c5408a8f045a29f416a8a7f05962a0c05380190ce6184c34d8a23171218045d5c6f90e79288e34d86131446289c5d3c99f134e27144ef8ba68ce72a041658a8305aa19cc53f4ba9969224f25d3c253083e06e25d2c08704292dde4238b769747289c5d0ca6513bd2e7e426887c94db29bc5364b9b8d4e2caa5b1c9ff084519ce339873e9687108c4ff8a03133e269c4e289df168519ce3398b9b1446289c4cf89a7138a277c5b181b896872d0c0dc4b9d8ce61cfa5cdcb4517112e6621c8619037227144cf89ff1446108c1258600972f06e40348b939396254656280068dcf1c8442685ee845b2a3c0cf80cf04ce2a0411c828d12a208b437386ab17252e561938abd120e0dac23788d306020edc3b6884507f12e4e39f820d02f6)) (q (ReplayFast.packedGroup 6 0x167c006800b0132126c04d459f81fe03242dc80ff01820f34006800b063e026404d868b05ae06fc11884110c6211c429b830106d50f362098c74863f3144317831f05ae137c54a8b3d09a60a3411c86210c56220430380670b761d743aa8a8b132a263445386ed152627dc54b876f079a0f0c43c8375018e206c1318c4b188207ac546823109362a143e88c570b3d30a64d58c288b3f319c47888af187d0f362088413080e2a1453e8a89092a1f4427d8c6506aa23c41e6895702ee24ec2cf893c863f188418f89950eba0b6457280a098ff31c4544431f863e104420980a098bb04c40bd40a18142002404f431f9526314459e84df09a627dc54a87690ede1e1c1e18c5d0012002c18f839e98fb079c63dc60113a629cc5124c79987e176462a882f18792f763b28bdd000d31de45788f2863f0f141ba845114fe3144310862b00ce16ec43c8a8b10360fbc42783ed10a22a5c5468c7318ea29f404f833b1732119c18f8541025e176a63ac2d90331317662886210c06317416c81990eba1d5443c8151131a17b43974c5d98a2137c54a89f70f0e0f0c3b484d30c5621e42dd887f1516263454b8c5d151a21441cf800d013131ce376870d0eaa0b345414c71826a05ea62eca7d12aa16f45498a7f18a2019c04c80a10076014c02a805106762cf44fb84510ece1da43b7878710f20dac1e1881b10ca31741ba83c5063f125c4408607063e038406a8007135226b44d589af1452291463885750aee18043b287b918ad31c66368c6f0c0214f42e94c6f8d66244449e4c6d8e021c1c300431f892e1a04440860718d62a0c16682bd058a08e43768175063e22c44794c6b826605d2453c787089a26544c988a698d3113418549f78892137c453431f98ce170c2ba8c3f0c0222bc3dc87a3145a0c7c4d9c9b313ed319e62a8c5917de18025fecbfd13b531964b28967121e2444631c8b1115e30f2630c53d187d317e1c783f698bb118c59e4c518216019c6284c5b89f20a8a62cc5d30a7e1d9448787fb0fc9315e33488f898ab244435986a898a7101c5484c51819e05f453e4c4f846208dc0298c4d804e003a625c479092a125c624ca8514fe08dc623c08d0126003a622c23114fd310e3aa872f10a221e2620c2d10e3a1d5261fc5750aee30f6300876517df2fbc5144901932a240261dc881128130e60368079000d30de38f897c986b20b44364c3392fa2a5a618c813101a0bea617c7a10f2a15ba616c813076130ae188850507ad2b461bb850107a9274644b8ad113a130a65218764984f29043b24c258e3a2a32611c53d0bb530862ba857915ed307e18787b0983b098415f4b3b833206740a5824c8f1f21bc4398941127e1e3c3ed877116751b7e36f860498371bfc27e82a2939b26bc4e64c198a8e001c50b8a73134121ee098813310f5305e042817a90f72a345448851080e21ea504ca090c0226cc5164c1590a221ea609ca05084530460038149134229cc4de4c0d837230345074b9988222e62607c40b15bd272653289c897cf10441c8884510962f9a606c9ab1395302e5468aa38b7616e40168aa2981304b40bd4c0792fe2a5a5cfca8d173e2a5a562cac50845301626f8a9497c70b245f14adb88122b6a601c159032d2f462048bd096ff2dfc0dc4c01905a21ba0a8c14b02a12ffe42b8a889363001c4d989b08ee715a42b787730a592ff63b289b3148d2fee2c285b897f31bf439e485990b22a5a5fbc81b10dd2fd63d4876c97770d7417e8bba97e7143c2154bf188461d945028bef94a6290a5e6c415155221144258bcc97af0b2c5eb4bed8d7e1cfa528c9ab14a12cee44a87651676295a5f5c2cb17c52b160038ac514092fa61fe8a8895c72a145718a7c97cf1db418083c297cb11d40ff4be384ae0a325f0c82d10e12f7e04a840917a525e64bc8a9697bb26b451d8a44852b0a545454297852e2a5a5edc68d1136242a55fc4fd09f22afa5ecc2cf17af05640ca4bd58c1a2d225e9c2cf17a3055c0c94207859e081a585c4eb09f213ec5858a82979f100c1ff83fd064e0e3c2154bcd86021db2374c2650dd12f2e0368bc2957f2afc54448cd919a2a5a5e4c6fb12cd2f1e2b8856f0c2e15045c94b99909621143b6830117320daa5e2c06d0ade01240bd4bc3825e05ea5c9cb93036d2f062c185b696172a5c3928b0a977710ac28783f697531d942968a3d14de28325d3c423136628225ccc3e90785267e15082a3008a001c4ce89a1133e268c4e289d3036e17ec0f24b978c96195c1194b878f962dae40d887096a318343328b4996fe06da5a1c413173d26d600389b514de26725a0c60d0e7113a64148870840f081c044819c89cf13a421384e687270e4c5444b3b94de28f2594c5f11519099e0448b3a8413082453f424f905621ba0a8c151001d09360458b6a84971aac39f42098d0e07b41184207833206740a58b3a83b31874313890a83671f3443540f183b2099c5408239033e03c410482071526092c0d9824d059a093c541424d8366067c11c8267150207640788209014e0064067828d0d561b7436d86d7152a2a2c30280e70c662a1c59e8451049a2e645d48a97131a2a44511c807128109361338a81033e033c11c80f103b20a3436d8a8b01ce2a1c59e84510dae181431986dd152a08243a086ab0366029c00c8a8303f22d0415f85130246) (q (ReplayFast.packedGroup 6 0x48c0a785378a6e29f24d1c877131a0e1c5fd83fd15122a2c542809f1502019c4d18879001a180c4248552934726545498495131a2a5c27d8993152a181c4d1881b13ca1dbc63286ed0be202fc06583c305ca27de3e88356934717dc2f987490e3a02fc0cc8a8314fa04c429bc0e502e50ff6006840710a205841c883fd07f611ac19b876b0f5e2a7438e84bf0a350e1e04f8a8110ee181c0338387151a14dc53e89a314fe311c5fd8c8c935f154c42488789347181c04f8a8110ee0e1c546853714fa10444c68a97132a2a4c03389af15162fec3408aa300760154028805713ee268c27584fb151221441ff49a3990a085c10a81a1134527de2dd89f70a5e27924d1c993152a080c4c68a97132a2a4c30380cf194a001c6538a8318da1c744e985f10bee268c2d689e5148a2894180878b0c82180444089110d2a24f2653c12502e532960678993152a080c30389a11352268c4d589d3145231b40ea860118ff1adc63bc23f04e131b6208898d152e264c54a89951526181c541871d0be217dc2d689e5148a0c043c5864106d622940f3845109592a8e6268aa298ab21e4522c81b13ca1dbc63249af813e2a0443b8387151a019c3038537108b322453e45378822264c54a898d152e26545498067012a093407d8a7f01462fec0a78c851516066434086cb05a62a0c10b8215034606840ea81d303a2001c4d489ab140a28a42118601047a244c3828c5504e2165c49f43878a6e21dc1c38a7f190a027c5408993152a211454586cb131a2a5c4ca8a930c0e019c34089a7151226bc3b783010f16220463b89410d021b2c3fd8765148626ac5028a2918da291427884f7084631ae0d18216948b319449e895711e5269e41d84fb1946291440687fb134e3192522c93f1282220c632870718b126be5a989f6935b11a4471453790ee0e1c53f8845013e2a044c98a95132a2a4c3038067005a148454585370ede1a043658ca30ad2150429e8c3f0b421fec3b28a45135e26b42d180eb01b2001a62cc90f122230f259ac423166a09521c3c41110f2311c0338877131a2a5c04f8a8113262a5404a8a7d108a2a2c0728b5d1512028c345899515260e8440d8b530ede31ac54182d10eaa1bb40ba812f18b213c41c34c598c0e206c6328a94908b019c4228a7f188e02540818a7d13ee2f9c63f4845882221e443b82030b7a10444c68a97103621142dd85b9005a14bc2b987e916a6162c54f8a89001a02640cc82d315062fbe0a1870d0bb121162de80670206043c53e8c7115122d4c422852f0b1616ca4d3c76517de31b24d2c4fb12c90e1e365860704e609c462c8c6509ee108c0d68007134a26b44d389af13be27e4522838698b3280c50289a71356277c4fc8a43070f09541c3857518b1227e44f8a92994714fc3dc856e9943203464fc5250b512d7609a817490ef2b9443b8b5d014132763008a2914a607444d48006993708fc11d8af698c3176463085da9933043c2dd487790ee1a2c3ae4c978a7a18ec2b74c918b762a2a43bcc9110ee325c54182d10141325e53e8a8d00ce2c9a64ac3ff1511324e4ce800690ef21dc648c19110fd323e005800d01392fee0818bfa90ef0ad43a98a7d013e2a046478877077e21fa647c067191b2a2c644c0e502f921de2dc85e310ed31e6005800d01352fce544850917e50c7e24f84a50855027e04f82b314fa0c7c625c0cf167b019c0be487d8a7a15aa287c0cf02f9137e2878a88863f137c208831f10fd170e208887c8a9f015c2a7459f87f62a2218fc4df13ee263454b8993152a26545498c89151a137c208809f056629f42cf831f0c0e180c033881b191e162c2dc8a8b191a1bb43a2872f0e920a3c6488631051a312c290802d04722cf400784510076023429b8a7f0d021dbc18083c306ea085463c85690a7a170c0f38c5913a629cc51f4c91932a2a4c033819f037e29fc6428c50991b322404f82b314fa2a346468c8f80ce211463f4c8d99122a3426f809f056629f418f8067191a1db44258c7e991b206c4c68a9713262a544ca8a93151a181c3b783010f16187c3aa8c73059a319427e8a829913137c208859f10f2210c42889e506020f0c269839e990b265424b8a9298cf17c42fb87e90b113146340821689bf027c15984df037e0282200c4011511137e2cf831f013e0acc15a8631005a003c02a80530a422a1453e860700ce028416b8c51046232143ae875504722cf426f8463093e31044c686ed152a2a4c5468a970fa23224544840707fe0fdc40d87eb10960dd42c5876d0b721dbc5458c8d0ae215ac33485c318cd323611c860718f3176c29f853d18f1322609a84fb107631943b785370b720f362b985d8856b1a2c05042b382160f3204fc59f063e048c028800f005a009c01486310cc22bbc3458a9314fe027c166828d05660abc15a8b3d09b2125c644809102ae05643ac8a8509622a24546898d0fa22a5c27d883b07ae23dc645c30f115a11da644c12300ce321e0bd8a7c813f0c7c2cf8051001e00b401486310d16009c64282d90ea22b9404f4c85851a134c131459f8c06002c07f859f190a0b641e6828d02a2053c311875d0eaa26343974c8581fe167c6288c83801a002c04c4c81854a0a8c0e88a3098eb29944d24c5791062502628c2d7037e0a324fbc41110f1229e3f488788b3f2cf407f80c1079a) (ReplayFast.packedGroup 6 0x1b4c54747418e822a3a36cca8b151e1b6454a46e98e6224c437446db95162a0436d8a8e929f253c54a474f8e9e2a3a390ca970e422a3238aca8d0e2a2a3a38bca970e2e2a3a392ca970e4a2a0a3a1c743151d1d1e3a38a8e8e571cc414785bd0e552db639885bd16d91cb63988955051e1cb2391ca830e462a32393ca8d152e1c9c54142b985722a0a3a4c749151d1c7e5478a970e3e2a0a58dca8f184a2a0a38cca830e322a3a3aec75d151d1d563aa8a8e8ea71d4c547475b8eb62a3a554ca8914fa2aa4543487990f22a42375c93104ca163437544e392620e84271499b92621cc443389551335265e49888e912aa219c4cb49999262255439888e9133125f65418a93152a2c6c547485790ae21743b647298e520b12085ca7d02162a1a485c983113a242a4bbc97d08de25da62ac80910161b9654a86e51515313637f873c98871a2c3428604983b020c0be4bfb924a214c4be4bcd8eb61d7438a8b0e92ff25fc390860492ff17dc4bf86590c092efe21a81b696271a3c0418a7e95cb04cc0bc432783d60c9c24d8476954f12840de8236953b22144418c62948b264c58787589487069433c821694130c541898bdc8be316142f84a0589fa04cc38682a4935f160c2f849ad82e609cc040819f045f08bc53f49ab84e209bc06e80d103462b124d3c93f1282244c48889a3910a221c42248a58172313243fc6d30c090af60ff805f057921de0ce810902a2066a422ca09084507fe15e82c30cae07fa38ec6bf0e75170e02880c3001d16ee1b8836b00560c3229bc67f0e7912c61d783b106ee0dec17382eb17e112be27584f9080f0af454141d983b22a4a1c3c15d04ba1424161411b98be2a2204bc4b1084a12ba04ac11b0e3a025453f840714fa0e1c04b86d31516180c5878a950c3a189c3038537152e16ec5498995093a24042e187a511cd1c761c38537012e189c30e811b0e3a2a4c1c3840714fa025453f86d31516180c5878a950c0e16ec54b471d932a242a2ddc24d0b762a3407d86ab00ce1a0442285c30e9e06640a6871c908b09340338681179a1c764d38a888b7703ec572814f0e9e0662255c23d04762b121fec1d51939046e08d838710fd0ad6514860082372a1404a8a7f080e29f41c380970dae2a043698a8b0c062c3c54a86ab0c0e019c4ca898d0e821d3c6428a93152e1f44340811b0332033c01380fb013a014c02b8c67151a09c410a8239192e0ff415f411b94fe1a0454287d115022a2c033812300a2046c04e802b056a2a0c27e8bbf07da085410b88f703a6068c45784ab18b21fec1e1876506ea290c4d58a05084608f425e42b582b20ad454644ab89fa2efc1f6823198b224fa04ac40714fa0e1c04b86d70c062c3c314861d012a099c16d80fb013e06645418123029e2a3443f8995131a12ac54b84fd04621c340e782a4895710f4272842909550afe15f8a8285830b045414537931a21fa203c067012e1b4c54586d719122a021c3c0970dae2a043698a8b00ce104c42242d3824605d20bfc23904e1027e169814b0331025e0338877132a2a4c1c38a8502fe101c209809703321d4416d809f14fd0ffe0ea866d04290fb64068c56813f12543e88681042e23e40cf888107f618c204bc407082605fc04b8a8d10ee26545498387150a125404f8067004e043c07d818b1516003c133805300aa29fc34087d107da0fee290857087db181c4ca8a9313262a544c68a9715021b2c34089a7151200ec06783fb10362d4c3b783ed07ee13ac63286ed0e1a2a0c2848c1c87db2d4c301838f07720fb4130878b057a188462143fb8d022a041ff83fb098e09841398271042a15c447c819f192e326c4408a830c621d1415f440782fe025c1c3809f1502019c53e8c891516143c53e8a8d00ce16ec2dc802d18f2026c2c5805518e21fa43f88a89080e0fea0bfc067024614dc643805102fe32642dc802d018a003a29bc123012e21dc4ca8a93070e2a1424a809f1502264c54a898d00ce2a2c08d8537191229f43e8871c840f081c541471d951a06143658123152e181c3018067056a2a0c397870d09fa1d54330868b14fe2efc15182a5042e03c41fec1d104e609c464d8b12856b019c0ab8207151229fc34089a68237009c05c817f0235025e04f8a8100ce025c1fe812300a2003c01680270b762a2c29b82b513ca21e215ac067013e2a0443b8993070e0ff4091809700a2003c01680270b762a2c29b802900561da438e83c3098210ac1cf88a502b60ad43184537882614da38ec425085213921fec71d151221441fe88788e3b0ff404b8877013e2a044d68a8b148a26bc53e80e5078a019c0b9813115061c746338057001e21e40158843134526be30181990e92319c02b89ae948b26b443b89951526264c54a898d152e13ec1fe80970c0e009c007805718ce1bb462a49ad90ee26545498387150a12541e283fd012e019c4d680cf021e019c53e82b502e604c45418c41014126b655387d106ae0b944d1c3c309820e7a1fec09710ee26541c3809f1502263430180670826101c43a8a7d056a2a241fe8a8b1546014c02a80570be617dc2c187490e3a2a0c0988173019e16ec316852f01421db411889ad0f610ff60338c88812f21dc1c3809f15022634033800b001a2fec54583fd151229144d1841314fa0ad404b80e5188205cc0988a82948b)))) (q (q (ReplayFast.packedGroup 6 0x2a344248a9096ab2d6c54b4851951a2a444288a8882d32a345448169150505665468a7d02b22a0a427ca971512213c548436786ce2a120c4c18914f9061e0c38a7c88132a24542840914f9104e5438a7d08262a4258cca8718a62a22205ca891522102c542441595222a1420a8a7c90eb21d4548440d95122a442068a7c88232a1c5488411150916e62dc8a8a8b6716cc54545b58b6a2a2a567ca8f152e2b3c5464af195262bc454747578eae2a3a576ca8f16322a4a3acc759151d089e1138a7e844b089453f422b845629fa343ca7f0d0e2a4a342ca8f0d0a29fa347ca93151e1a3c53f4689951e1a2454946918e62080c34848ff91fe2a4a08bca811516045c543410d95022a2c0868a7c87730ee45434287850e2a021e0c3c1150d09ee13d8a8081ff2a1c07f8a8081f72a1c07d8a7c85130a24540427d84fa2a0213ac27515010416540810514f9060e0c18a7c831f063c53e40f9950203e453e41019516040454042d1950629fc1688a8e859f2a0c53e82cf14fd0b365418a81059a2a3a165ca8115060b2c53e42c995022a0c1648a7e8e9b1d345474ab5951e2ad45414221844229fa0c5c18b14f906060c08a7c845308a453f428385062a02140c28115010b5e5408a7f05ae2a3a16aca8114fe0b5453e42db951e29fc16d8a7c85b32a3c54082d914f925a64b48a968e8b1d14547494392862a524a6c94d1529252e4a58a948e971d2c547499595222d5454b498b95262a3c4c58a9693232a4c54a8991151d261e54b8a8f130e2a524c9ca9115262654547498f95222a4c4c78a9493072a5c5498983152926165488a97130a2a5247ec8fd152523ee47d8a92931b2a4454b898d151d239e5488a8f13262a523a8c751151d237e474895511bd1a4e47482030d250c361d0830c82430e84132816f0b1a0482433ca8915da29f208ec265074216340b7811c85c70994398816f04060b8a430c5bd10ce255443048e192aa239a2a8c5bd0aa1218e474895511c10f161e2886712aa218a570ca9715c22a22455c931115517ce2f98a8c87f30fe45444b0995262c2454b492d926224b254fc5bd153d21961e285bd12aa2192497c955125d26064c08a96961b2a4c54b8b0d151d0986132826089cb24c413284e484bf0a3c132825e8393099410181c885bf1cc41328203051e0b7a57eca95152e2bf45444aff95122a5457f8a96851b0a34540439b87362a221cec3a107390e5e1cb8a8687270e4c54343ef87de2a221c8ca8707222a221ccc39915110e561ca8a86873f0f141cf495392a62a521fac3f515110fce1f98a8887cf0f9c54443e987d22a221f2c3e515110d6e1ad8a8486bb0d7454243d987b22a22194ca8906522a1219bc33b066d0d661ac8a8487bb0f7454443df87be2a22198c33115090f6e1ed8a8886730f1419c432f865e2a12196c32d15090d861b08a8486bf0d7c542433586760f1419a4333878a0cec19948e591d22392100c28f040107f6101828f03f907ee101828f03f5072e101826503952bee54b8afb1511139e49882650742139a254c203067612a2454c93111d222a2256c8e9040612b226aca9509aa2a1a1c7ca89071e2a1a285ca970a162a2228dc955051e146a1f5c3eb15110fc61f88a8887c30f84544451d878a0a3c4aa851c85770aec54142a985522a0a156c2ad15050ade15b8a828a3f0f1414789550a3d14661e289550a31145e1e2828f0a2d145654b8a830a2a2a2226fc4df1505143654b850d15051426541850915110b76132820302de0a3c16e4af595262a5c57a8a8e8bdf17bc54645f78bee2a322fcc5f915192c5e5478a9714fa2a2458b8a8c8a6714cc545452f8a5e2a2a298c531151514d62c6853495d729f45758a8895e729f45798a8886e70dcc5424905920a2a4a11bc23714fd08ce1198a7e846b08d453f4b1594fe2a3c58a8a7c920f241c549490392062a4a04ec203067602721e1c3c3150d0d961b28a848447088c53f408f94fa023c53f4093950a024c53f418d831a29f20c2c18514f90246542809114f9022e53e808b150906460c88a7c81430cec101816f014102660b782030131106619d83c50742219c20c430b86760c2a04bc33b11d2080c04b4aaf951e2abc54945ab8b562a2a2d6c5ad1515161e2c38a8c8b1316342c4458b8b7a162a2c2ca8b0b0a2a3204dc16f0676026a08fc3a104ca163408f411984ca0e840b7811882d716f40b7828f02d5064e0c98a7c85870b0c54142c7858e2a0a162c2c5150506560ca8a7c8337066c53e45f58bea2a320e6c26503991a0e5478683152507de0fb8a8283f307e454141ed950607b453f43b5876a2a1a1dfc3bf150d136654084d9150d30165408c05150d0ece1d98a8682232a1c0888a808217042c540410f951629f40878a8687770eec543440f950e2a142078a7c88072a2454384031509045654381151515041e53e8107150d10165438a7d080a2a22397c5bd12aa0a3c397416d878a16f4147816c88370f14433816f0742106a20bc3c5067605bc1d084168333066453e4197832e29f20cec19d14f9044e54581131501040e5458103150d03f654580fd14f90426545810914f92bbe5498aef151d1b963728a808b5f16bc54545b18b622a2a36aca8f0daa2a52371ca950dc62a0236eca81152a1b745474b0f952a2c3c54746e195161b8454046d39516) (q (ReplayFast.packedGroup 6 0x310e1b6843f06e13106220844b06d530de3768c06984b041c4334bfb859e066a520c765149629945204bcd915e259a541c5a90a462a0a589c1cf040a019429d856e954f152c58b4a97820e09340078a9586520db2549c7b911ed2a3e06780ef0596064a500ca731402108a546c329001d2a263f78952950716a42d38525187d25564c28bba90af11141b547318b1a0a12394ca8d10ae2a222dec9550b7a1cc43948a8292172a4c54a890b152d25de4bb8a96950331545404a7f94fe310c5474a91951a2a545fd8a9695172a3454a8bcd151d25fe54b897f15192a165498b13151d0c9e53f8a8515120c9c5414a87950229fc5538a84948b2a445478a45152917c654585f115190cee19d8c68812b2a445438095151d2d4e5488c85151d2a8e5488b5315110c7e53f831f152529f65408c73151d0ace5478a81150e29f41598a9093cb2a2c5518a8c8b1b2a344f28a908a9f2a342c68c66840716f42a7416f840605bc6414b77952e2ddc5484901951e2a444808a92982b313c53f41ff840607fc54142bd84060af45414bf397e62a0a08dc11b150d2b9e5488ae7150d16ee5418a8f186e2a5a1c3ca89070e2a0a04fca8f1506027c53e43a1874216ec542487795062a2c43b8a7c981f29fc6238a8498172a3c5418a7f18822a324d7ca8b135e2a3243fca8b10fe2a3a601c33b0406323a5ffc33b02de31e2453c8a715212f9e5438a8915222f9c5424b99950e2a245488b9915092f3e5438a89179e2a1243dca8710f62a4255fcabf15212fae6058a8a849b29f41268a8484cf29f41338a7e972f2e5c53f4be3950229fc5f18a8297cb2a0c5408beb14f92cee53e8a8516762a0a585cb0b15252f065468bc115152f5e53e8a8315022f5c5464bdf951a2a0c6018a7c97b72a445448c1515192f665498a9517b629fa103ca7f040e29f25e9c20317c92b6e5468a8514fa2b6c5444bd194fe2a245428a7d17be2a0a5ddca9115122a5c6078a8497732a145448a7d17a22a0a5dbca7f14fa2a245e98a82976b29fc5468a7d17b22a0a104ca9304122a0a5abca8515122a1c5dd8a828dbf2a2c36f8a9482a329f40a88a8296872a5c5468a9114fa2d0c543428f94fe0a3c5ab46e795222a5c3738a8c97672a445db8a7c972b2a1c5d98a8492632a445498a85150e2e545444909952624c454b8909151d2d3654b8931169a2a3a5c1cb8315052e3e5408a95152e2a245c78a92973f2ee4547484d952e21345484adf952e2a2456f8a90971b2e3453f4b4b96962a4a59bca93166e29fa5c0cb9f15212c865498b21151d08b61168a8096b72e045494b4794fe2d1c5474b1f963e2a5a58ec33b04062c7259cca9115122ed454b4b2d94fe2ce453e4ae995222ba4543485990b22a3242eca8d10ba2a2242dca9710b62a22423ca91108e2a5a425ca9110962a22588cbff1519214e5468853152d21565448855152d2b065608a9090872a344218a9090832a5c4208a90925724ac54b492992522a524b7c96f152d249654a8925152d09de13b8a8085170a2c540427984f22a020e3c1c7150125ae4b58a9691a3234454948d791ae2a5a4b6c96d152d236646c8a9691a7234c54948cb952e232c54942599502096454148a391462a5244cca9311322a524a3c947152925164a28a94855f0abc54142b185622a0a1fbc3f71511236e46d8a9691ab235454948cf9526233c54b41f583ea2a0a26eca8109ba2a5244eca93113a2a52450c8a11525098e14782628387070c53f41bb94fe06ec54041bf94fe06fc54041bd950206f453f41c5838a29fa0e0c1c114fd07ce0f98a7e83d329fc0f48a828433086453f41eb94fe07ac541449b950a126c53f45e98bd22a322a4c549151923364668a92960f2a5c54a8a93160e2a2242fca8d1512217c54b4b0595262a5c5448a8f16222a524bac975152d25c64b88a9692e725cc54b4927952e249c54a4513952e144c5414511952e1444544449d95261274542449f9526127c53f44a39526128c54244a194fe128454244a59526129453f44a795262a142538a7e843b087453f421b843629fa10fc21f14fd136e54a84db150d2c065408b05152925264a48a9484ff09fc54044d39502134c54344d7952a135c540430986122a1a180ca8706022a12182c30515090c0e1818a84876f0edc5434307860e2a1a1dec3bd150d0d8e1b18a8495c72a545808a9286d70dac542436d86da2a121b4c36915090bf654282fd150d0bfe54382ff15090dc61b88a84957b2a4c55e8a8491d329fc5968a7c91c72b8c54845b78b6e2a2a0f7c1ef14fd07c60f88a7e8a9b1534546408d94fe0234542408994fe022453e425b84b62a0212ec25d1505095e540825715050f8e1f18a888bc3178454645eb8bd62a322f6c5ed15190536544814d14f9054e544815314f90556546815514f9053e546814f14f9059e54681671511058654481611519052e53e814b15050576544815d1505058e54481631505059654681651505057e541815f15190a9e1538a8282af2a0c544815714f90aae1558a828daf2a3c36b8a8091372a4c44d8a948d1b2a4c3468a7e8d1729fc3458a8e89c323a44aa88e284cb09941d084e08e372a3c54b871b1519160e54685831515177e2ef8a8c8bbb177454645e38bc62a322f2c5e51519179e2f38a8c8a97152c546415b951a2a240ad8a7c9093) (ReplayFast.packedGroup 6 0x263c4714be581f22f92586c98b16192aa62028aa8977f007c5df4bd38cba2f4a6d8c20701fa099a65dc725197536be0b1800e822704040894dad837e18126d5c0e302f936a637086049b4f07ac1624da582be003a6d1c31118f9368644388f29b3f29fc5454d9d86220d526cdc87f0d0a1c543ad4d998e2e235c2654d9786220f3a64ec3ff193a08526cac377140d364e17383569b2322c44b34d8f861a0db26c6c06702e931d60038c7514e9362e63188f69b13198433d875a9b0f09cc15282051af5361617483b09b0706841394d818a8215ba6bfc75b0dae35f638b86049af7085410b81d303a2068c0d08ac49843169c61085a89af322cc47b4d779aea042407e886704ce066a6bac19d033205341334d738eb21d74325872e9ae329fc3ae4d6f8dfa1c724eaca6513a935b6260839c9a6329fc6984d6b8cf61cf26b4c161001d359e0468d6586520dc26b1c8ad12cd3586487883112c9357e45788f69abb0c541888bf0941f294c5074d5b985612c2693c1330256349c2c04c1f915a307a6acc90d127d35560cd8d550339355e59d8d4b1aab041c0a84d4d9aa2099c0cd8d4d0339354e083800e9aa303ec0a78198945728ac3004d4f8e3617da6a6c10702aa003a6a5c19b033203ec1264d4983a608526a3c1231929351658d81650bed350e3e38adc933b08541ff821703a60744003899d134229bc53989c514c623244798887110a06e26a0c5a70b5215dc2bc85250a4e2f72658c32b196134fe5ad88e09a7b02040b94d3b85d60ec2661ccc307a934e65778d378eba1d6c36b8d358e321812699caef1a631d743ad86d71a5f1c543024d2d8aea15e45d14d2b8c2e00840dc4d2986ee0eba616c2e71859281e50384229a4f26c45104d25837a3112691c64b09972b0c60384cb125934860d181a51129009e013811e9a3f12041aa4b6394de2d8a649ca6f192527762c0860113ba287268ec13102f1330e1eb837b1985346e0e68d19846a00a46224d1782be17d268ac68f0eb91a464818b6911361a4255bc2e707610eee27584f903f20b1a185c30b07762adc18586ab1a2a1b042dc87f1019613541cf4d15956e3012688c67d0e79341e0428c709a0316e43f880cb0b1530e63c48538956f340435f830b0d5616e43f880cb145313041cf49a98bb215cc2dc430b9a2230141858d0715ce263c4c2867b0e7a1bdc55b8a2914a626a461c80cf07860c0468a4c3982f205f40938c389a0f344426a84db08563014360830b1a16341c18083c3022a040c007832d1a0a31c2688c30b0d86340411683c30602344468ac58d10f1344609a8d0b189e19ec6884d1384ee0b02688c17b0e7a019c0418d050dda1bf424d81eb059211ac16082771605342e09a883b0df6176c0bd855b0e79313e4ca8c4e86171aac68586bf0d86340426c83c31a220c2c3c48c909a2300dc6484d0f819e32b2685cd0b1a1b263c3394d0b8fa212546758085019e0d5c17283c29a13160c3f94d07930a313a682c0670106126c1b84d038dee1cf2680c6bf0d86045a67fc44d0f0e0c3267ec59f192a131c1ce47ef8d7e3012267c7ef099e0e7a67dc0ff0222003a67cc3f907ee2a8c18083c306da229602888a487430e843c3836a86771e1c19d4c7b98f6079267bc65f0c0933d63168c908b870fe42e18c9499e71e941b88cf180a611da677c1330bb133b6403886e99d702140be4cbf802a18345c94cb78f520cda589c08102f9199e55a82cf196e32fc58987cf0cce003c54d80fa8ccf033c216800d023e1b04249827304e221cc62b873b0342069410688030cce1a841ab860105f628ac51d89ec96272ad41678cb7092632fc0a8818b01fa003c33e87cf16252bce4158af299d308541aa81cf061e0192589c087042a085c1aa830f162532fe1678ab519ca32fa673c9990ce5339633e8ab28efb20343be894099c7214443c4ce18df61cea66fc9950ce533664798959127932fe1678cb70926063c55a842d19a633644c78cbf021e03f4007803b19bb19fc04387d1042a085c1ab88f711f2117c32381a505d62b4c63e8cdb8de21ce265fcab519b232fc4c74cd9831e19ca669c9850ce532de0c58ab5059e063c222842719a632dc3618b4f19a9335e5aa85f699a710b42138cd319ab2af41b94cd38f9619fc24b88f711f21cfc06786c1021e2b34569863f0e793346488893e999f2a8c43c4ccd8e4e17d2665c0870f9e0d5a664c6fb191a3214663c583198b15343b64cc386f22822660c98f15b132fe33d8c568caf195c5874cbd8cc21a0416d875c997707b41604cb98d1e2dd265bc67311ce21e44c2898f0cf632e465b4ca98ce621e44738985131e19ec647867311ce21e44c2898f0cf632dc3b38425195132e61818c72996f31542c64cb5861e0f5a089c113001d32ce05e800e99630bf41b54caf81ce05f247ac89711e914d60168534995b04d40bc4cab8656215a654c303087a215c653c373194b015419c46e38dc6181264dc4a118bd215e21e88569933110c226836a992f1bb43868151156a0b12647cc5510a1323637686fb0dfe05642fa4c878df614da642c6fb0dfe056463c4c838b0617ca63cc6ed0df617da639c43d06e531b6355873898d303e4082800e98cf160c2fa49a59076269262fc44506e5315e360873e98ab1bec39e4c53894206f45814c4f96ee2b62623c2570585))) (q (ReplayFast.packedGroup 6 0x3a6e16d808903353a6624b8e8d1d2f1ff44078a93034a1b241394a939456318c5498ad69d2739447498e9591ce19ca749ce811c5e394474584971d0e1c143858e8d1d1f1ff44078e8e9d2323e454e88f69d1f39447458e2f0a0e21e4339881b1bb61d3c2dc8dd10fa2021c1aa8cc3026e2822746ce831d0a3a243004e8b85b606740cc808f1bed3a2624b8e87136201c464e4e87834201f410b4e8586f2035c1d74e83910a1b244a04e819ca2043416c86db033a06640288bea9cff14b473eca1114bd39ee11d8af89cf3075473bc53d1162192273ac9531c1e16ca733c9b118ca20dc3b24e519c5e1bfc7288e669ce71f5c1d74e519ca204347178e718dfe39a2737c19f046539b636184fd0dfe09cc1388739047e08f411d867b0cfa198c3378989056a18044e28a5712a22efc0d683b1174e2cac4078c59106e22f44b34e6b92ca398c4878c28892312446354e6392ce259463288b3122606947318c129ca338bc37f8e511ccf35ac6864e519c5e39440cc86ff1cce19f416a8e698d861cea733cc4d1c5d399633986c3131d398e24882169cc332442dc82950b0a21e42c687891451397e5168a169cbb12ec1294e519c5e1bfc39d873d0d5619ec33e85b90ce603144c782670d86394272dc4a706e5396617f837282db0024005816c9caf20ec28385db0bb22594151853f0a8215cc05986a50fbe16dc2dc857f1c42189450e801114b21dbc29c4e558dfe35aa729c2671ca30b540ce4e4f92a21aec35782b49c970dec41983d49b1f310c6c74e438a62181271ec1b9042538de3e88e3711ed307e1aa8c1f11ed38d63618b6e9c5f38d47178e3d131a2ad438f87589c7b392c669810d0d86390a717ce4b021a337c71e8e2f0ce6263436189849c9738d46488e4b0ce626344c28e430d860b2c43b8199005a0542726c5f700ae2faa725ccdf1c7a3914724c6fd1ad5391e17f83c29c2300b401585b71c220f0a509c52d03ce276c5094a2994520f0a666c159199939164c686729c872dbc66f4e41892e125416788e910ed38fe30186e89c7b2d5443c4e3b892a350c47b88f91986221441e8a51056920f63cb883d0ffa38e63ed893e9c6f021c10a835508b60c544644e358d56337c3398b6f131938ce42788789c6306740cc814d049938be339898d0dfa2dc2716ccc300fe0ba41ab4e2b90fe1c5c714c6850eb5389e1bb837b17e13896404886e9c47287c4fd4e21936228842bf454594b215145234e1f919e2da270ecd710eb21d7438b861f0d25386e04186811c2938663e684e89c2f016c02c847699e301546784e158f9615c2709c0511bad032e5f480cb17d238463f8858a9c1f226c44c85389c1b1b642c18a4e9c17209c4108ad69c131af435886008233002400681189c0f0024006811902aa022c0cd4e05821203f40074e0382ce0ca464a4e018d0e37ca6ffc85910a61db26feca2b14d2231a6fdc2a3054a08ec11e81d3158937e6402886a9bef05540a7800e92372b2c4d88ad712361802527caef0ea61c5438d8605113624be4a984c5125d20fe41f8a59149d37d610a817b053614da6f9c68d0c0937c60988def810205ea6f6c6150a5937ae4668721158537a63e087b51851379e3fc8de5904221ba6f1c17d02f6034c06f812b12a137861d08b749bbf2bbc6eec75d1b7e1d6a6edc199033a179c6ecc155029e16dc6ebc02d001d37562c28dd38b6e18943744dd18b0a179c12681969b9f06640ce814f0499373638a85e30c0a187c2d94dcb97ea32426e4cc9117d61e2402a836a9b8f03740b94bf586e60dc43c48bf49b8b19b46e1c8b111ed0bc651582b515ae0bc44a84dc18b7217d46dfc71510fd366643f86050a623242679c5830a96153443f86050eda14bc6484115820604540074c39806e30e2613c67d0e7d2d9e3e7824c952f17dc02b854b00c208cc539c1c50c0929c60b38c9500c617da537c58514cb16e42fa85f30ca636a252dc7cd10e524c6205893094a7125c6794a3b8ed63662484c98b1211282e07d8a969387282c4e149bb941626ea4e7ca0b139d27be50589ee93fb282c4fe49db9416276a515ca3b145528e651d8a38943f28ec50f4a1994762862508ca3b1421270651d89c0937328ec4dc49d9947627624f5ca5313d527ce52989f294b329946134a0394ca280a211ca650845291e5328b66947f299452d49e994ca27a2513ca73144d268653989a0800f29cc0034a3d94e629c2516ca7314b1271e53989c6944b29bc5124a1594de28523b2ca470ec9289e51f8764944b28f43b24601945a1802501ca270c01268651286008847280c21140079342001a6dec20701f60b3c1338d54926310a44984c51892e31426abc80f1a7533e62058cf899e7020c6284b5788062d5a582c98316092e3e4c18b8e972b0cbc67943b387662e52583c983160d2a5e2048a9695d72bac0ab4aaf8cc22aba693c0af1a4d32c62018cb09a47193c6914d05810a34125c0c99517012a3e0738a8e997b19ec65e4bb382662eca1d0cc990741325e37d8c9698b704c462d4a7d8df629f25a8c67f16a12e7e33f8b9e965b125c5964ab9892a2ae26a5c40f1aad34e62078d4a9a6f0b3469c4cbf859a34da106c20d197d25f64c8897c864f137c1934bd7821a2f5a6ddc98b15e12bd63418af49b732c643394db7881632aa6dac40b0ce5238e4c288e29b67) (q (ReplayFast.packedGroup 6 0xdec1d682f9085e368275bc5670a5a3ad644188ee9d67001c6498a17141a151c3af88af1bda23ba758c00713e13abe56b8a111bd93ab629e8c3c9d5721e41b983010b193a7e53a89209c83395404f8e411c65399617e83c29ca31e3454c4e418cf6334c2948e3f86161cfa294c1310cf634740bd852916dd38be2c285f49c23190c46445298e7a1abc35d80d301be01b437c8ac6840f25947288966813f14a41038ab5013e264c516caf110fe1a0c38c875a879b1b6c648409f8a5236c43408207013e2ad443b80671c5e39041e681570332381474f803b0fa208541aa88f71b8a116c45781e7064a27ce4f989d6813f14a455a8877021e027c0cc81511c2205621e6ce2f0a5239046d88681040e2ad443b806718a208541e680cf021a03f47028491034a093401d87d111ee0d5c47c8dc5116622bc17581e70962274c5168a270ffa225a1e6ce2f09f614a47208ab503323a5459d812302a205646a180111076330a103c529040e36c433e83cd1c7e04321e6c529079a055c1038db10cfa06641658e3f9cca1cfa6d9c0e91b050f366d9810f040e14a46d88e2f09f60f341658e3f09263a846864e3f9b66043c71f4db3840e14a46d8867d1c5e13ec6d9849318aa0564339898f1d420434754c2cb03313a86043867d042e08543618cdb1d0e068c0d287390dee28ac15a8a5f1656256c4898a0703ae30ac1888951015a0f426d9ce2f09f6081c2948db10cfa36cc71f80cf021a381474486c319b600ec39c827304e21bdc0d082b512a221e41bc80ab10360f5271fc2071b6638bc2948db10cfa2cec16586c30e721bb437d815917be093404585851a2e17c442485531c7e2faa74bc4cd0739364645788b31d1212c46318a2b06f61ff452f83ab05ce225a1e6c8771b622cec0cc8c030246056470986fb10760f342db42079c5e14a46d8867d1c82081c6c8810d021e381401d8e971d3f14a40ab8e05021e03f4084810d1b62093419488770cce2fcc64a83f715820e7421484ad06e136c61678db110ed36467178207021a043c702803b0a52390433d8d911d2f021c2488cdc9b23081c067810d021e38bc744867b0a5239047438cdb18aa13ec702803b10f2206c2c6876f1d2e1ee474f86f71b213a7e5158a9319ce27b41bd841d05f20eaa74bc8f71b8a22cc4578ce699b71ac466d4e89834a1af41394ce7952628ac1bd89f506460f42103c67b1c5e315467186731c5e14a46738dd10cf63a241658999040d374633d8c54840f21e42948bdf00ce081c720858d0ede37443e884911d0e085c0d288f9112e29841ab89ef05f537466e8894f0b71339e2948e2f0cf6390474482cb09f6081c62a8bdf00ce08542488c51034a21e4673867b103616343b78e970e72259c35586b1116622c45f5803b18f93a5e33d86f70de228ac54989f514be1d8c1bd889707aa0f4447988f9008a11743e883229d13066462a815899a31abc6684e79906a2f32739c91312c9394663187e11ce533ce1bd8920936f20ec0a185070dfe306c15283d507ae2b444d289670d4e191c025837b08b624840f289db14f514a67288e930a52394471789b7019e0434084810f1c0a219c74d8ea11d2a1c3424b86811cf23a2463f8e96936f38bc27e85291ca23a7c679870d1d4e125c3408eab1d2a39e474389b705460a947578ea8936f048c09f8139032e25445238067136e085c07a81a518fe0ad2754c2a3054a08fc11d823d03a2074c4d88d7b134618041028ea89d5739442948ea70d02125c7178cf30e1a3a7c27e8e791d0e3a5474487fd101e3ab415182a51d563abe11f823b047a074c6bd89a30ac623e2756c70d09fa048c09f8139032e254456580671cc620d456b4eab8d02125c27e82a3054a08fc11e81d31526268c0d28ea98d92186a753c2db1ae93a2638684fd0d0239e47418e9d0c023a24752c1391d4708ec1514cf38a5239440ad8851032e066456c8dc10e9e1d245f58cf30bed3a862948ce29d3f0b6436d8e311aee06740cc8c031c26324274cc9db14d514a672885291d27264c3394e8b85b234ca6c3c271047a08ec6c34e578e2a21fc6e64ddb8eb216bc59445299c5e376c41d81430e1a141c72885290cc21a04334867505b6395c0ce819b019e04347028059007608bc0cf826b054a0f5c4d286a708b631ea72bc83b02861c3428388e907ae0c4c18882a3054a26943538c7a8a5338bc6ed883b02861c342838e57019e04340878e0500760a8c15283d515a20f5c4d28bcd12ce1a9c11d864706f6116c7458c7b03ca274c51e8007144e248429487c505ea2b3440787829d17125c74c8e8718ea248272bcddb1c5e050c3868e569d03067c6284ddb9ca23a043408dda9d033a2c0848e051bee3a6a6edce511d02376a747c4971d0e23e447b8dc5110a220c4578c6510623a82740ce931c5e394474080cf021a04247028df71d36125c7478e951d3331fc74c4e8f83aa22c46e28e8d9d3e0ffa740ce511d2a38bc7288e8b092e3a047438e931d1e3a32750cad7142228642968a989d1b125c7438e831d0a3a747468c9d03aa22c46e28e9f8aba192274ec6b719a13a4e7288e931bb50e0e382870b0a0e23e447b88b312b22a744d1823d070612f26edc10f0ce621e44218ddb0b1a1d3c64885b90f1216145144e939d0238bc382870b1ca23a4c06781091c0a37dc74d8e991d29) (ReplayFast.packedGroup 6 0xdac08a8c0f194a161423985b70f0a241a56fc09f1c7e04061158d3f1e36263c56f8d3f1e3608ac04f8101010a3c7c330867d131e027c56c8aa311322dd424f8dab16013c7e69f8f1b0456263c62a8bda9e3734fc78d822b132a2b7a78dcf1b013e040478ec0851e1d3c6e69f8ce29e33161467e4f178a7e150456b82eb06ae0d4c22a83249e23249c4a94a4b9406262452589c5177e20561d583b106f620526cacc7b145636545c44f0d893e2c02635c48d18d538862298a209a7f027c08080851e19329e3318ecc820308ac04f8f1100ce020c25383710202329c5d0832b19c63c5c25386fb0e761b0c4c78cc11546226469f8ae29a1b22645ad86de994f08ac66f8101013e038c1158f1100ce020c253837305ca01e40368673131e0eac36183790e761cfc4d8863507e71bc478c41018456329c78b822b013e3c440418ca719c6019c253837106562e846b3837300f201b408086fb07e61db43e98d0d026631342ad8c1b0baa1cec34d80b31c413436089844505920c3421581bb04b20a341048da887e71bec0898ba106060c14215800f04b60e6405189b107e634346268dcb8cc63b3439d4d0d97e605745f443f38df6206c1f983f5019a15cc67782c90586101c5b6c1ed16d9329e1158d0d132a3c44033809f0106129c1b98371189e1e1c6538b5b1be534361158d0d09f6027c788807900da020c0338d0b1b953c6633786009b9708ac2538371061e027c43c881b07ae04c409382c91b9626c40898ec903d2198411a4f11813e36ac786822b1e223c5e4ca8bba9e233c3467186fb1a223c4278ac76f15453c467868f11020308ac4c784a719822a8c425889915c62d6c5ba88e10cc22e8462681009e27303c00781bb046d3c467868ce3013e3c3e62a866302f61bec09781290e763b3475e89b09bc32af448143a1919e2c02112c1eb1601040625383a106e237845ad8c0f044a36a40808be2994f1d9c5b48ca716e93c3604f822b19be19cc4c7817d01a6037c0bd812d1dab26c44a88ec90cc619bc76682b50de21cea764c73d1d921cfa6e5c2c9094e21e4424858d10863b546e5836b06e21e2460785850b6d372e16484a708d6329419c8dcb03d236a43438234994f1e1c4678ca69e170de41d54eb389aa3acc2154f0987720db277fc38f098a0f0c67c830105fe0d6c194832b15461db40078eff018a1fca783c391181d3be617e843d1b6e11241e18373072602643b6802d0f152a5654a8e659cca32a426a8bf31df210aa732ce6502c605746078f05801e3c0e17f8f01878613041f38c4309c9399673284a117e613941c7811b06b60f0a732ceff17e6399417e83b307853bfe5cc8bcf17d20bf41c88c0f06e539965f983e51cc92a5608181150782303c54a4efd823610aa77dc0071596274c50381e5122622c44b14a0f842e05ec39e873f003204a45074ef989362e841d98cf89def1c94162450d8a1a144c2154ef585fa0da2779c23b04e126d61e0837281ef26d407b4e1191ee38442b749f3864627cc0f24ef1801e303c72c4eef83762c0a776c8ad11ed283e37786f50d76393c15a8a0f0ee53bae33d8c7100da01e439f8cad01a626c47668ee98dea1cf2773c0e319593b9611b8b030ca20802770c8871dc1393e29e85411c9d3b8e4d882eb0ec9284e22d8a129dc3123c47c4edf90362b6276ec1ed0e460b1276ac58d1daa05942f3815f0b6e3b6e299800e9dab3b5429785331dae0b0c16282571db307a40074ed78e46181276ac5b71922178c6d481ed05893b4e43c8eab0b1a0154180836a9da3221c767c913121e2fc2432c7690ece2192766c6bb0d5e1802764c6bb0d5e1bdc3004eb3974234126a3c03b001d257e3fe890f12be23ac49d422b8cf6027c6a38e3f0456027c042817d02f638cc05284951c8302143e8867b06ae15bc2b88bc50e7a008c31e85cd1d65351e115809f1c823b246a34ecb941e0ad2764c94f010a1f4433d817b024604d4763cb550e4e3b062b7853b0bed351e1158495013e02143e88e41129e1454427835502f60c3c6a3494f810a1f4433d817d02f6034c06f856f0ae21cf431e80490df63aca115c879129e027c11580cf1d8232b45aa4ec1929e027c1158e410ce62664654850f00ce020c0368c8f80f2033c33d817916de1cf409181270dda1bdc4d88e0902260b240f482bf04b209d4215849b1605253e4a7887897cf0ca40b18c94929f19ec4a7422b90f219ec115894f991e213a431c259085508ae04f894f0ce619ec5f389990456342c0be80e301a6037c372817b0e7a324409686f70a42001c50b87928457027c041806710f219cc5f389991952390433d8ec11a1621242c68b6f0e7a1aac37685b91922372c2ef85e70a5e126c3028863085607b432f822b1d8b0b14761c4c9057d2f9e04f8879129e39046698b5516ee04d45f3817a9b431ff46144be78cf6019c1258135103616e464885730f120db418783d30bae05e41d3853f1b41253e43c867b013e19cc71f884f10a22b045f38999129e162c2dc4ec19a160a5475fc6ab16dd0fee1fd8c909d77304c4f582f89b433aec6d08ebd81be05f26d0cebb1d7230246d04ebb9d7201b403c8da09d73049c75b4da18cf625445b7873d0d5e1aec6d086f505693ade06981789b4319ec0038c93159628d44f38a0d16de1abc35d87130c7e18f475b87c515ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1d040f6850907d72fd41c8838f04c20afc1f582c08a13040c08a8163058a0afc2848260873f040416883cd073e1b6c08b8c911e6234041e18c39045a025430f81bf17190e7e080898d09f6027c16883cd073e3cc409a883b07aa0dd40bc80cf192216e41e185731872176430f86ed0ea90e7e43c810110fe07b43a0898d09f6027c47382d1079a206c1cf813507aa0dd47998bf58786111427284c3097e0b021cfc81b020221fc0f68741131a13ec47382d1079a210c2c6839f06022cdc1e1837509820f44272830f10ad2cde08a85af02ca152c594439f82021d044c684fb013e264c1e68495010a1f441ab82e5166e0f0c1ba84c107aa0e7c09180c7057d2cde0808741079a033c08a816504152b762978f4893cb29fc65f43cd820239141e6867283af26c40eb8ba692bf1f1456e43cd879a21e2432c035045d15ee3408570879b027c4f281010af6206c4af8067010621945608aa3166e033c07183cd02e21b6c16b8bf50f1214cc2dc84a109360db42b9842b0652176400786ed0e1a0e1a59bc179024604cc1688b371e922fd429784a11ea22fcc3a2821f05892cde3a58f5490cb206c27d813510ca0f5c0bc830f079a0db401b8d8e92bf206c04f89e50202239c4c98b3701c6034c06f83cd0db614846388aa30ede14bc0bd8133025e3d4c4d88661194615c42b487650b9a257a7b1c00f181e3d6e182837293cb279443c4eed824604c458d85f493cb04042bd809f1036163442884fb13ca019c77683cd02e21e241eb830f06d93bb604f89e50106040447388511dda05e40988f309ddb139c36d49e58202239c428858d0ede206c4c9809f13ca1ee459b80cf01c6034c06f83cd0db614cc2dc85730b0a003c01d89b10eca37261bd87fd19cf243c3f24bfd884a138a105c993041611e45a98f1693cb040442884fb0b1a1dbc40d89930af6027c6e489e5019e038c06980df079a1b6c29087890a6614bc2dc8585001e00ec4d88bfd07aa0f5c1bd830f0eca0db4457808d0d0223da5fec1311ea619842b849e58af6040447388511b9213ec2c6876f1036264c04f8173024604c40968b1b0416279416687550cc223dc47c88af116622c44428ce718ca1a5453f89a7042a1ff45fe81e693cb040458d88510b1a21244c9809f13ca1484299852f1ec616142ef8605001e07dc7ad82d10ea21a04776865e9eb70afc16284c91eb53d8e58d85b91652046429d85530ada19343408c0a93cb027c2d98c910b0a04644f2800f1ec30c141b6837308ca0ce2105c6ab0db621fc3a7827104720afc0e7820b03d9372642888430b1a040404f847916a63d8406780e3079a1b6c6e48bf49ec305cc0988f171e6329fc6054f1785a21aac36d887f0e9609cc0f6819f188915ee0808e950af619ca43ec5b50bde14c4697457b8202264c3e8809f010a12541ab82eb05d215ec638817d02f63d3406780e3079a0ea41d1812f0db6148456585b90ae215ac43e89f50ae619d429f85cf1e2e31643f2457b8202264c3e884950af53c6678c85f48af7027c042835705d60ba41aa8ce310f213ec18983111036330c09383c713623cac7938a210ffa243c3f28f310d3615ea7afc7fd1ebb243c49f4f5b857e17c41304f598d56269a7abc11317c53d461688f509eab1aac36d887f0e9e09cc0cf822f039e28140f6469b92221a6c49f4f53859a3d4669a87549e9f243c4b24f4b8852138a758ceb106450f3606780e307993d2664885b3017e162a59bc17d013d01ae0358b370dea3b347a28f4a80d73d347a4806b00ee26c27a6c0d3025205e27a5cb370dde18027a4c17d02f6034c06f812f13613d1e14684c304c53d16338873e9beb37d40bd87270246335a7a1c7131e83280c51b4f3f88d60cda79ec6610e793cee5f4805b07f135a60b38d689e731bec7344f3798c623c279ac2bf058a13241304f33819e05e2798c5011e5f244c25e4f2d8a0e259a795c35706aa0bac5044f2998522b5c15a824915952d8e5b189c5036d3c2e33882b496a319c43328b510c020b9c78589b09e4f0ba41738ac49e4b0ba45654f239106203c4a04f21824604c478fced70bed3bfe0718178952b124c10a8217152a26c44a8860113ae18640f3894106220f441d2834e9b47280c0d78a469a7f1124222878a966f1cec39e86651d992a5617481a91b460d3a115ce891b662b1a080c1010456337a080c22b152a04046604adf824604cc5f98be882032b7c080822b152a263c5ed86fb1546226426d84d50856344418f8b3717b2181254acadf020208ac69f8a949df3215c1948ef89da72fcc5e74d3f813e019c04180851a7e129c08a837106e62e8417e842b097e3bfa54ac09f02f6027c0808adf19c608ac54a8a0f1e3d2a5656f8ce30df6344404f813302462b7c080822b152a3b4a78fc6fb024604cc7348ed2941f19f42498a0f02f93b4e116849f1da53c6e06e8aca9da70b2426c822d17e607ac2de840704ee082269fc083010a129c6b349ab9226244412a89aa9a1732d41b84adf813e342c56f8878994b05ec39d81230dda17d256fc09f15be0214080830b0e7e19f4331866f013e0404185817d019e05ec39d8123026204b409386ed0de20ad44a880dd059232946d481ed04fe0afa652c8430b1a32442dc87890b0a0f0c269839e95bf08ac0808879109216341808adf0cc219f42538ed31d56) (ReplayFast.packedGroup 6 0x101a5a8c473066d19fe0428daa8c430b943c543cb87960efc04f43cb813e033c33f8993131a239c27d83cb1076343c20a810d1c0a125401d8b370c4230ac1eb83d515a20c541bc8f271ab6203c6618c291826221c0d6843a8c43033c24a8b37007620ec09d87d11efa0ba41758acb14122b5c29f8620914f1bb438087550cc23a42310c8af0f450f361e68a06879719fc473898d1326027c43a83cb030610540c7810d01fa381424a88a70fa218845a88d57813e10543e884fb0d023a3a5a8c0cf09f6125459b87d114fe2d44605871518fe181430388a30cd228ac6ab8f7e9147257c6c546218dda17dc5a880610d020e0c79a43cb9e66228c33f88e7131a13ec4c9809f10ea033c0918131025a049c7768b1b0ae616bc2d685830bee3cc424b8a530d02205c4af8e6702260b342a6854b0eaa1db430286070c4231943c583cb05ca0eaa733c1a50342399a7bfcc65106e2b5a451c8a31e653dee36d8f7785ae29fc3aa4b518bea29fc2d7875491471bb433f88e7131a264c04f8875019e048c098812d024e3bb42fb85730b5e16b42c18f31092e020c5298681102e08540e7864111460b340898755057e0b142a6854b0d2609643b686070c4214643b7878b08a22a4c17281e712221a541d589d3127a0ddc4438a00914706940d089511ea519fe04f80cf11463ddc0c18415031a063c0868e0516a226144c784fb0df620ec24a896512ce39e445988b109621f5c7bd8ad10cfe1af43588f79945629e4490467f8df609cc39c819f0cc219fc4db8f789ef71bec41d896512ce22cc25887d7116200ec09d8f7b0d7a1ac410382f10f8e3df61d583c706a12d46361822b067b33844ca422b8d8612547bd8b7104e208e4139803b0dda1bf4377822b057e0b0c0018379039e07a42758b51079e0eac19e82149ef709cc0cf8143027608ac39c86610cfe3de60f4822e845709c411c803b0dda1bd437782bf045607a27bbcd0f11453dd63e38f7385d61e0a51bc5bd0c960b12451c09f10ea033c51b8985131e13ec33d88a3030610540c7810d01fa381424a87d111f223dc66d8acd116236447b886ed0dfe07a479a4f7199b61ce435e8c631062081a451c0cf082e228c0bc867b02463dbe63c873c9edb01e44a848a3819e05e4067867b024604b47b3811300ae15342a588a31ed71bb439e48a38bea16b42c1876d0c0a228c3c58303191f033c68e817d0106323a7b3c127025a19ec5b7817d0d7a1ac403c89510e7a1bdc15a4a37819e027c51b899514a2060c20a818d031e043470286c3007639b41398271033e08e476a81cf03d219f477cc49317493b5615f86ed0e723726330867d045d29460be806d00f205e40938ed4946f027c43a80cf133219ec6e48183082a063c0868e05092a1f443618271166e3c8c47b88f90e7208e4350863f110a1bb415a8a0319ae29446148a3700c220f418a8713095e0a641eb4dc9819e105c29487271b9217dc735c12302f1372639380cf02f2033c0918b6f0d86044c030805702fa020c16482c51b8f314c2864b3786f61ff41d749d58c421e2a40bc8311b91183e3b7876c87d7221430d43cd86f22b2a04fc09f0ce50e7e38f82d11c561d62080cb1b166e21fa04fc101013e26341cf83eb0c1e1c3409983cd0db616e42b98879103617621e6c879013e0f340808993131a239c1cf860f00ea2a8c3b7881b0e1a13f463288850d9224f44a08e79121e290440b407582661c3427e883b140a0a8c1ea83d7134a259c025845b047a08ec48788b1071627e44ea8a4703ca01d46e34d018c5a3d1a307cce3013e04041cf8131131a13f41e6899307d6183c43c49f790622822307c81b0b1a0f541ba83c305ca0c0424a808513ed0fae04f8101073e26344738993079a033c08b8103022a0fac680887919d604cc38684fd10362a8c3b78ef9092e1a047358c650c1e361a77ccc0f06520c041b64d0187d6338a453c87f0e82152c2fb43eb819e027c68e839f87d634041cf83cd022e324467185b910f2229c551878907860e442c5439f9a020fac1cf810111ce264c1e6809f1ece32442908f6910f23be45cc84ad085213927b4c0830fa215ea7b3c39f013e3d960678c1c9cd71a040418ca30ad205d42e68e6a9cc332644544d0187d60e7c04f83cd1a02045c7304f55810631c2680c09f073e0fac6808e61810631c41e68e609a03027c1cf80cf1a02040406783cd022a00ec473809f13260e7c24b898d09f6020c3408a531d0e05cc10a81a5024e25447a98879103616343b78e629ea7190415a86b717eb1a841384381800e0e045004509839e020c10a43eb8202239c1e686db10fe1d3c3a08bf50a120fac1cf810113261a0404f8083092e2dca284c11503ee14227a4c38f04c1399648787d9127d2fd643c83cd0202239c3a786db013e0e7c43f8741131a13ec7328993092e020c3408215039e2fd41ba881b07aa048c15f84c1018e0982732c0cf166e340609a8745810605ca1cfc10111ce0f34168839f1a021d1408b8a7f1ea21d5404a81bf045e0ac4146474582020e7c1e688e71a02027c3a28c911cca3d442978cce9ccb14844c986611cca391604287d10ae11d16080839f079a239c6808f3105a2040c08a81e91c8a1d147a88095045e07143168bf30b66162c1c98ac11e7539161e6811503d20e7c08082d10a11340616886db10fe)) (q (ReplayFast.packedGroup 6 0x13842128469061a0dbc0288f6e9dab10a476a4fa582a207a416782be9e4304d479045018a020ddc7974fa1922624444224f759106203c7ba4e738a0239ca7c5c35706aa0c4c7934e57913618126cdc92b063d343e29e866b0add16c611e84ff054512664668c0687972cdc63f8c3c877f20ec27d84951b3636243ac86ab10fe3c8c3198b371cce2a4c3808f52845722bc459832482030f2c08082848307243c49d4101830608ac1e5809f0932395c1df818f0202213c20b85b082030f2c115818309321b647c58d0f0201395e36c8af08933040472b84989f2b21fc3a68f909caf027c0c7822b019e2b94168808316262d7420544998202206c0c1822b0796033c04f8a2d1b0e1c3424c8413081a10540868e0509fa050c01d8d61054a0a8c5688c2b07ae259c11d8f27062a191c1d888c7101e38b66148a669b0f36ec43f8717191f1a0c3ad449982020f2c1158183145a033c5724101830608ac1e588430202046636c8a4e8203027c1e5822b030612640c780cf02321044042817310f6040458d8b9f95de1d4a08cc09f079608ac0c18499031e214408c84e7022512666ee8c8f0d0617b443f8758830708ac1e5849903061b641428b5516ee210456e884f16aa027c1e5822b149a343c0c74abf80f22b2a526cd710eb21d7438b8692830712641e58a4d1f2a060c1424335810e35ea0c1cb770ede206c04f84150fa212542098e05031e06340c1840d04560f2c0678b371b0e0cd455f8e2c866b1f441cf871f173e021c3ac875b066a33a26c3c14302763df41cf82e9010e3caa526c49907963e5414280cf195a213a40acacb14f22b5c49188831275126611583cb013e126436c8285102a10340c18415031e12543ac875d191e1bb433087d1134a23e4486888112a520567d0822b0796126414280cf013e21442c68dcd0ede361c1df822b019e395c04f8417092e1a040418e8702e612440968127159627b452682f91029373636c8a8b1b9a1d6224cc3cb050a08ac1e580cf013e206c24c8413081a060c20a818f021a13ec24a8c8f166e366c6c487d11cce257c4518fa38e0231926cdc4fb166e1bb44b38bcd116612c44078f5289333e846cd881b04560f2c067809f10a216343b7849909f604642088117092a02143e88e6702e6319443d8ddb05a1046606781191b0f0b3416b81310e891266428809f04560f2c0678ddd191e198409181650bda141c3ac86ab0db621fc08c8685082212643e883831b0d366e6cd8fa1819e027c6758cad0815123e173848f06ad366e0898115103608ac1e580cf10a216343b784fb166e3d4c3768ddb1df2366c3ac4f5398ca25944b38bcd0d92244c459876504e606c45d34ef99bb6395e68e82d09bb7020c3408c51092e3a1c10a8173034a3d4c6c5c12d024e2542647cddd1cae2b4e6ee87591bb60cd6326887e84572b4c1158c8f1c0a027c0c68415030610341e582851b162d545bb8841108e226473a88cd16b62de4326865100ca119419a4e758dbe3e0a6c5cad30796323c142822b013e104c0868e0501fa04240c7818d082a060c2068d8b0df62694486873b0d5639d43f4858a9b1713ec40d858d11323be44b28967121a22b44a98b790d56362a77cc6ed0dfe39b475082bf058a132428c8ed5884a0992750c1cf1df207a2736c6610cfa07a415f82c5046a132418f4ad3991e043404f8e05031e06340c183cb019e2b4c14286c316aa09c4139873f0e7608e40cf867d0dfa07a476a4d918cc21cfa569cc8f021a1b0c04f822b1c0a00ec209818f031a10540c1840d019e13ec13882730472067c7368ed503d2292e2498ea0845708ac04f8c8f021a104c20a849507960a145258b770ede19ec3e888f711f22dbc39e863f110225ae3558ad312a610b44b54a4b8456027c647810d0826105424a8e05031e060c20680cf09f619ec3e88dc311ee23e466d8acd1b223dc437686ff03d20afc11c826b04e2184c525422b9f42027c6478e05021a063c0c684150306103420983cb019e08ac7c44fa1813e323c209810d082a12543618f23019e103459b867b0fa2370c66d8e6715253e2e5608f8b15453bde16481e902c63bdc16481e902c6101c30282750d1a3052647c09f191e102c7cfc0cf19d53e7642782849f3724f447888af18b13e6647c88f30f7223227cbc27516053e3646688cf0c0a22842154f6780ae1ec2686c1e91605323e0678cad1f2a34341e580cf14a21b947c68d0d013e045c20b80cf1a3a044c01d817d00ce020c64782c903d2314a686c0cf195a34324b5c92704c916c61e5809f16ee22642d88953098a25ac55e8ae28b6322642d886df0f160d8c5ad4d0d87963e241e58f97019e29440bc817d1ece020c2538d0c9f2f027c20b83be9bf70a940e88dfa9f2b2d541e582849f271a1c7c8c8cd16d13e3e2418d9c9a372f645ad868703da082444e8d1a9a1b0a147c78d0d0b193e3e1e58f8d850a210c2c68f8b913224ba7c4cb5505093e1e34386049f0b1c943024f8395ba18121e5c0cf013e0f2c2058ceb08193e06487882f12c9284e04f840b13261f4420680851632239c24a898d10ea0d5c1aa817305d20bac02381231cce370c7998b1b0bee082c29d8a129e6731fc0928ac69b8719a46e14a13813e102c3e8840d010a125479886811b8a0854509856c9ccf221433a88f89b17198439c4d5b97e6) (q (ReplayFast.packedGroup 6 0x300c2498217042a1ce40e786f1058a0afc11c82590a02146422888d508c6240c3c28dc9013a00ec6464959859607b413387fd84ae0afa30ecda9149618721e3c8fb013e104c27d84150202125433d87d111ee22cc3fe86e50dbe31b437686ff12b225740ac8fa906ae0d5417582e905ce0c4c6618cdd078e2ed416781ed04ce0afc0518239097a3e2a3fec09f082a125420983330fa219ec47b88b31b861aac7918e67134e1ff44518de38de231945c2c81b050923ee3558333013e23ec37286df1d7e0a142c6889916b62e1420884a7010636aa5c2c58d11322d6c20b8c2713a7135418f48fb86660a141998ebf0d56027c42488fb0bc6177c2f3858513a61044528873b01c61bfc6d48f710e7d274e3558085184e317430e86030d0e07b4374865f0592235416282bf0992146230ec60503b21874313849f11c22de247dc58d1092027c1998ebf0d5604042db86250f0a23ec04280830822129c5288b5b01c636a247dcc5d1dae1cfc3308b7516f211a44708659170a2ca2396c1e718fa274c0d480068c4323e41ab88810c410cce080809f10ea0ccc4c788fb08162c642068f1d0e59329e4d8873b194e1cf2652c0df17b91cb6042867f194a32442dc82950b0a33144a58de30c06187c298862d001e059c2fb872d1a222e5a6f1c6050c661cec35d86af056a05ec6f181231e3d33167b786050a6214bc662800e994b02143558ca50b0a309c370873b0dda1bfc4a581690dd21814164854b0cb6193476e82bf001e13246eac31f1cbd33261648dd4994b1aac65248fb8666263c04f810111f6299420984151992390e64885b90a4215cc41d86fb0e761aec35788170bb2174c4d2873d0276050429e853f0ab224d449b8c5905e21e0a664c8fb190b1bec5af4a6590761bec09a8ce10d5626a247dc33309f6263c04f8875020223ec209841514ca32442dc82950a4215cc2c28c791992180c3198f6f190a3eb440b8ecd0e721aec35782b5145629a47218493010e08540e98b31126a24dc7d08dcb05ce30a4790c7bd06ad390e13382d50d0e390a766c6610cfa099c16a8e43832a048c6fb82a5006a390a664c09f02020ccc4c788fb0826105453285b90ae6161463c8c910a420a5427d88750c0a181c30f85310a5e18b46fb800f0eda3ec4664878d0a9a17dc39682cb17ae2e5c14680550cfa124c11c84c309c61ec421688ad102e14044b182150e7224d449b8dcb185231640ed8c129b971f247b94c798d8631e2532c09f020221d419988fb131e1aac6e586030dd229bc27d8a65190a3eb439c86610cfa099c16a8195024637dc15281bb1c87073c1174a65813e23ec2098333131e040443a86ab1b96180c3748a650b0616ac5378633082a1524329854b0cb619342f0876d001e3ec46e487390cfa099c16a8dd5837608ba6e4c0110ede13ec37886ff05962f5c15f82c504ce00ac11c82590cfa124c10a878b0a02146410b888108a224f44ad8cc3008a32360f38c7d13a606ac5004a6589f632342db8a650246061c0ac8df7031200d41528739039e3722537c14f14dd372e3558333131e027c47d8415020236a46ea8c799496099c5b28bb48d53244411f86a8949713ec52548fb8666263c04f8875020223ec64885b9052a161463c841114a2034c06f8dcb0c0a18cc7b78f2102f601b44d88ec91d9a19bc39d86f10c01372e298852f001e1db401d854d13623e9c6e58ec898f316e42c282951922021463c86031ede3c840bd4c79810a181430f85310a5e18b4007876d0a9a3e9c7348d1118ba2e5e16481e9051a3114261831e91f70ccc4c7809f10ea1aac5cb8c790b56160c72186030dd223ec39d873f0dfe3dc6330867d03da0b2460784a7046923ee3018417010a317476b8c270d0e07b47b885f70cbe059447d8e5f001d3dc60f686870a92152c3b6800f0612397c47e878a9cbf0b2468c4e438d560ccc4c7809f1b521814303873b0de21bdc3008dad0822038c5284dad99d6021406e80d102f604b44d84c798d560ccc4c7809f10ea04042db86250dd236a43198c790822294406980df194a01b439d873f13620fca63cc08519492e5e3558333131e027c43a81010b0a16dc31286e914ca2d940af494f893e08b2199c09f0666102c58c894f0819252e37f816918f10cce33d8c55066513862708267032a390c0a844e19b5a2f92199c09f020221d44cc867b09c2105424a87d11296324414a85b90b0a3eac7b788f7115a397c00480350a6600b43b68c1f0f62021c199847108ca2e5c58181890bed397e04f887509c204044cc867b0826105424a87d11296324414a85b90b0a3eac7b78c850e7223e430888f7115e18cc30185210a72003c6fb876f00763dc47d883570ada0b9c2a38e5f112d3ec603380871f5f0b540ca4f7189f6336c7b882b501ae03a44a84fad9dae05642fb4fab8fa2125433d86050a6214bc0078df70eda15342fb872d183e3ea603380871769252e35586e512961b7c39c86ed191a321437f85ab0b0616142f085490cb61db479a878b059e0b94043835689c319ec4cc809f10ea040412584e10822390624a8c17024e3902270c5b90b0a0a54648867b082e13843018f6f1e423ea400785330eda3bfc46ecb01065f0cbc46e87b09f5319ec39e8fa78dfe059463c4f6f8a92152c76d876c89c31814298852f001e1db4198854d0f62) (ReplayFast.packedGroup 6 0x1dec7cd8c591102221c3728a530d02068410a884d85f6079c4ec89ec8dcb01ac43f874b0e8202143a7898d013e21d436d810103da1b942d58dc11a2e05947098865001d1b9618781010b6e2f043c585850eda3cd42a487b1024622b40b9896101a203744fb46a98d6e1c1435441d986aa0d5c18a82eb15ad032630c8439169102860108b9280d70284080809f00d626147c481d90826103420a828516ee21044b588991cea23345ad8b790ca2192c4e386e5160216e423185730b162a7c06482c702861bf442649c7813e076420a80a100d626141428b7702023e24209884112d6226473a8b5b119a2de43438b1d19b925ae3b7867b0fa212544b586e50b7232442908a9f1f6215c24b5c67b11f21cf45b788810dea25aa4bdc42d04c925be6038513160120f64c284a71a360eea39cc09306dd1386465876c87e72f641ddcf930c090a66279831107ad076603580a1130a0a14050806b130a3e24080809f1036213c5bb8841026a341c2088ee70dca16e464885730f0a2f2c4a98b011cea162c54f896f08a2028c06483bb02f2037c56583d70bae27d44bd406b8142040404f81d900d6104c2068415050a265414c84950fa219ec39e8b6f0dea1bbc35586bb145616e464888f91a8615cc2908939126a15c42b3807f0a7e172c7278ad706f21f9214cc09f082a12543e8867b0826103405088f91cce350c47b88870532021c10b821506aa0d5c22f864706260c5417488c914c6271c51380070372035c59b4299813e105424a87d10826399c33d840d014204041f9829914de0b541338195024637dc00881bb1e8e028433d87d1092a399c14c84f90d5636a463686330de638ea1f9c3f319990a6624a88f70d861ce431f8d4309f21bcc51582b514aa20f414c8e3b07ae03a418a83ca853304dc09e829912a203a4138406b83b2027c270806b0822341c58c45298a1a301a262c6f50dde378a035c09f00d6020c5078c71081501ae0508101013e01ac2058ee7026a3bac4ca84a71f2636a426286fd02f2037c0698723194d13162538f930592181434681bf17c63122035c0a10202027c20b808500d619fc4ca8529164e145416484c50e4a181434681bf051a09641588add863e3112262cc33180e233c46684c5063e10ac22486050d1a2dd2294cda90d0e23345b484a516be2bec61b44e183b202840808285132a19ec29484e10106125c56e85b919220a542c28cc51be914a633d80a1013e104458c80850fa205ec09181311d8d138605081d9050a2654080809f09c2102c294872715ba16e464882950b0a303c6628cd702ca003c2998531006a1db430288d703da1ec41af8b031c6a0b2256ec0a11d7e2652270c67b010a1f445b786ab07f507660508101013e21045aa8dd1082a076433e80870926309c35586c30b72085c39e819f0dfa32120eccdd101422d544208b77109e04040ec8e430b72324456e85730a66374c27081431099138616a84e10e4a3b0a721cb5f0dc236a416a86ed0dfa390c2db85331d8705444ac81949c87162c0058dd283b3027c6e880a116aa21045bb887502021b0c71a81d90b72324456e85330e76374e37686fd059e05440ca826701921814374c1ed057d0766361873b1ba61bf416786ed0b161ba454f80c903b2065410e82be9ba302845aa884f026a2ef4050884f16aa04d44208b77013e21d46e88e41982e10426f1c66f1455374620b8ee71dd6129c7c98da91f053726442845898f32de45b4888108862bec4bc890d12752d2e32986591585292e41c8c288c3b24b44c04333986619544bc40a1813e0ccc050840b16321034525861d18f2021462a86610cfa36ac68d86051602127c5a54d1b9e1a2f6263ccdd10c39294642882849497027c050840d1632102c0428f0f0c3b02844288333050902865288a4b013e187420980a10666040463c8d1b1b5b19f462a4d1b8b7215cc648883b0df626dc16785d9134a048c486819512a6023c7074c8597ca162a63ccc85014130260a0831307ad247e0d18af912a2247c6094a65897e1462528c09f0c3a104c20a80a102021bec39d86ab1c85292e6e880a091f7399c632461d8c3a028243dcd1b0c091cc629c85b68c3b0404532428b9b520a2c104450991562dd21f9cbb5078f161413340a1813e0ccc1e382230142104c20a8101192216e42b9858507e631e4142858d0bce1dbc3c2852f0c0a18cc5ad8a4b08f21aec3578a2b102e2b5c3de83151f620d521f9c3c7020216e42b983330446028404f841309f6105424a87d10cf6205c7488e671a86378a111c10119220a5449787850e61028630e83c70666040404f8c910b720a142ef85e70b0a16343c285330a5e003c3028b5b08f202841b3835f094e019433e8508814311e404f863300760ccc0808085082e05f40bd80a510f607dc1f980f700360d3c18780650142088c3438b9687e71b0c7348dad07e61cfa391c06d181118761e383330202027c64885b9050a16142c685330cf6003c01d8e410822294406980df13623b221e3c333013e23ec209841509f60f1c30e86e50dbe0a1440d858d11322d6c66e8b1d0d0e1c8c5bc86ff1ac5337621e82648e471c8c0ac831f059e07b47618edc991b0bac1ab461d86660a141e3833311f6027c20984150d560404424858d0c3a180c3748a4b96ca18cc0ac8fa90e460b2c5eb89590cfa)))) (q (q (ReplayFast.packedGroup 6 0x1254209840d131a13ec7338dc30d563c8c7cd81d71076319438082b51ebe20ec3e88a9d185214fc18a87a283af01ac473809f00ea104c20a8495081a263427d86ab1e461d043a5874f10fe1b6c3e88dc310ea04041e585b70bea17bc091818702b237dc0a7865b002200d46628cc3045e1f4c41b808703ad0f2e03586db013e01d420a87d1092a263420988e7081a13ec6e18573102e0f2c04386811d1e0d547c7821503b20e0c18989c68797027c03a840d00d6239c4c68413082a125427d8573102e16143558f230e9e1b6c3e8810104ce2ed40ca884d024637dc6148011106e330a1d1c0d71de5075e5218f2b01ae0f2a03ac09f10ca102c372806b0746075c03a8f5514252196372806b074601d443285211ed2284e16b8d70938f27640f34815966e34a41d783791029219603a810119210e8e0eb807500d6040404f898d11ce16e464885730a4221942058411107613ec09a8c7102f201e403680d31362205c1ea85d90bae0e8c1d387010c7a14fc2ae86010eca22143c148658dca075c035810100ea027c64885210b7215cc473898d10ca2c647b4836705ae29fc7a887550c5a0a3412c82b109c610f46224865810a1f4409a883b0bb215c43308a7c8dcb075c04f89c70dc91d1602c800e8d9f275c6a182151cc60ab632081e684470b5c53f8ddc83af1d1403a82ad03ae088c04f841100d6102c43284f9026204042dc8c910b0a284c7c48285092e020c340821707fe085440d817303a2074c1ea80df01a603c41d389510546269c51987050c261b3a3a2c075055a075c111809f082201ac205874510c9285653f875291db1ebc1b7486596361d643a982d1059a1984432422384463e22432c0e30106125c59b82171d0e257c0b981a5024e04b45658c9315ae28343dc852d0ada1e7447b41d780ea0ab404f8411081601ac080898d11ce16e464884fb0ae616140eb8131102e3bfc5098b530106294c340821512be05cc0e880df01a603c456582a315ae1c143dc8e9083af01ac0808075013e16e414a8c910b0a33142b982ad08162634473887508222c6c7988d450bee2d4c0418a530d02003c091819f00223664299876d102e1e34197821512be05cc3b280e301a603c41668501051a075c12c842d08550ab61568851050a23b4156809f1632125403a806b0202263447385b91922161429088650fa202141ab8e671b860ba41738a1318a21a040dc821511ee15b44e281d1115e28542a34a1394fe0b5c3aa87151a021812476c2ad10a201d40358101163605a42fb85f50b06161420bccc519210ab624a809f082e0ab427c8a1314aa1f44042813106aa0d5c0b98313003603dc05488ec94ab284c15684f9026201ac04f8417092a263447387d1010a0d547c783571cce370c0b98313003603dc05480a707aa0a8c14e88310e0a228c3408c7a94270ab4035810100ea32445098a5504461c6c70e875305ba29fa52ac0750202284c04287d1055a04c42dc8573092a0d540b9831301a203744a88f89109b399c6e1884c94270ab4098806b020201d42dc8573092a263447387d1010a370c1aa8e6702e60c4c06880dd12a2213635482b4855b01ac0808075013e16e464882950b0a331424a8b1b1e62020415682cd0eb21d5443a86611a8a1f44507800e855b01ac03a8101013e105c2dc8f3101022c6c64882950b0a331450987590ea6187c34986330c9e21341118b5519ae0ab4603484d8d021f4424a8c6b042a3a1c1aa8f8f06ae350c025884c942701ac24a809f10ea351400787d10d02283e29989f7983e1db2476cb8507a90d9e0998c1685c331fc1388273047a08ec0648acb128224f453c82e080eb01d403586db013e0d9c20584110e8b04c477f436780ea01ac43f86330db61b6404f849506ce2c6407187d1010a0d5c733817505d204ac799436780d61b6c36c849510fe01d4319813109f21f4404283551f1e399c0b9831301a20374565895114d2275c15a823f05460a7438281e50d0238da03ac07500d61b6c43f809f06ce26b4476840b082204d4071874491db027c03586db10fe01d44d688ed12d62c624d6c71905a238a24b5c0e3162523b6683836780ea3e2403a836700d61b6c04f8411081621fc38c86d90d563c8c5c280e3166e13ec7a98ef91bb638a21b3c06b0db61b6404f836709ce2c621b3c06b092a21fc03a86330fa202141aa8f8f06260d9c1cf8681042a38dc74c81e686cf01ac36c887f00ea021424a87d106ae0b941aa83151cce3e3c31986ab09f6269c3bd8f9b18b22204035887f0e320a1440d858d12c21e2c29988ed0a4216ac2b6853b1652082e0b28da480eb01ac36d86d90d56027c4c6874f0e96082c1b3896b140a04cc0e780751632038c6c689ac80eb105c03a4367813e01ac36d86d9131a082c43f89f702620d9c77f841086cf13f424a836693ef01ac43286da86cf18cc35581310fa202141aa8f8f134e0d9c4188e6507a9082e03586db013e082c4b589c7810a31c46d58b1892d701ac36d809f0dcb102c773841086cf05cc1ab80d101ba1dec504420b80d61d0436d809f10ca1b9420880e306ce020c0b9812304150d9e36d86ab04e6067c3a5874f10fe07b478b8367045d2196035809f1632038c50946e5813e01ac43f87d1010a125436d86d906ae0b947338355131a18cc355841709f63e3c1898315134e) (q (ReplayFast.packedGroup 6 0x1fc04382db05aa2a541674b538cc61cda54aca9516a612ac1374b53952a1cfc39d86350cde1bcc5a44a958d7a1ac454a8af116912a5635886bd152a13bc5038af114552a5625586b10d7a09ac54a8c7b15e31be4560c6630e792a56150829d0df229560528ac68dcf2b0c3f686e6949b09bc5ea873e92b306f40dd89438856003c25980a3158912be133814b021a12bc28681bd17c636a43928958895f095c16184070e4a08646d48be288d329346dd42838fc61604711838c848f033c58082870506091c2348b3d171911a65808287180a0a0c1238469019e1984257846d03d611d40f781131286313453f4a518f962a6a4a1c66114fe2fe430286070e7a1bb437986f914a205f4300894300da01e460389b11d72217a529c12512a129464c08b3f10362dec4c244af98962c0a234cf9f0935091e580845105063014143827b09ae03e40828c69021a099c0f7822f160611e418f846508d2126c2318247095e284c519c7cd10e1284e4338a2d081a2b044abcd6d07ed12be330803b019e284c257840712ae04dc3e888f91efa2b341748f2706ee0f441d787ff1411255e33087d107aa23e41bb8379159a255a509c0cf0246054427c83d507ae0ddc1bc8315096220444abccc30fa201fc7c542478cc2033c40d8a13048e261460386ed0e7a29fa123c81b142628b401d8837106213ec41d8df7080e12c43e8881111ee30a43b28957048e0f241d28350848f0eac17482e71362304c12384bc945b219c2068c9494271f3454d49c7888a04541e183910726003c3b685331a7d26ae0dd821b0156101a4b5c15d001d24b6309821692032014453c7c310e5219640e87f910dd210635e8b9c8cab11cc3d6865511c1203e3208c7c8ffb195432e82c48ec7291c4df46cf818e3a5a295c261058d120e37a873687f7019c1b643e998ce3c620b9c6f10dee28aa080c3e906d902ae0ae8dae813f057c3fe407589060c44459846080d701ac03a8993050a01ac055807513260fec29583bf013e1054043867f081a05cc0a18101192214842098dbb05b213e440d8b7718120f5414c876f06f20ddc6618f2701d20684012452b80d601d44c980ab0cfe027c206852b028620ec1fd86cf114d14ae0b983fb80d602ac03a899307f6361c16d887f0e2e233434186d9013e10547ca8901050a110c58e84a9108224b458f43fb80d61b6c04f80ab00ea264c33f887f0c661b6420684f9082a104c1fd883b02861c346b082a3181230ac1eb8967047e08ec18a88c71bfa298c5138007101e14ac4458dca8cff2ad451643fb80ea01ac4c98285013e02ac209806b00ea264c43f87150e961aac36d86831bba105424986d91b66021c55a840d09f618cc40d858d0ede330c09e813710ca2b2c3b187bd03b10e0e249835681570e0c33f8133177a01ac08080ab192201d41fd89930d1e1d4c38b86050a5e2ddc142467f80ea01ac4c980ab07f61c7c5cf43fb813e0e0c1fd840b12d604cc6f7809f07f62c64205806b00ea264c0558d150cfe0b5a4b5c09f07f62c64205806b00ea264c0558d3715e225ac16843fb87060fec386883b026a02ac453c10113510fee1c1813500d601d44c980ab15e22ef41684383815605ce035807513262e7c0358075132604042dc85e3050902ae03586db013e0e0c58c80e30db201d4205817310fe18cc35583fb1b6609c41398d3d015606940d1812f114d0fee04f838300d61b6c58c80e300ea264c0b9887f15ca26b21c1c173026a01ac36d809f1dfe39020b9c07500d6264c1c181731f110e0e03a806b03af264c528417380d601d41c1808310fe18cc36d86d90d56027c1fd81d70822038c6d9827104e605cc05581a5034604b4453c95115f229745cd43fb870601d4035887f0d06264c6ee82dd0db5075e27d83fb03ad21363bf894087f71aac03586db00ea21fc4c983830db213ec2498875010618cc093812d07f616ac142881b0b1a1dbc42687bd10c921d606e8d8290cb25444d88a670eca243c732896107a21174463484d8ede0d541ab8311062a0b943c58881127a243c4d584530ec90fee091806b0e2a01d434181010b6e3bb4594858d0cb21e14480438380ea01ac4c98f8900d601d44c98a51013e01ac36d807510fe1a0c4c98ddd05a213f4355813103ae104425380e316d205cc139865d00ce39ba0ebc06b0db21b6c03a89930d5602140b980d101ba0a1440d858d07ae0f543b78e65141101d60358101013e01d420a87d103ae0e0c65e83bf010e0fea367c6ed0e1a2ad43ac43bf85b635c21c1c1d7013e01d420a87d1092a1034209806b0d561b6436d887f0c660e0c1df87170e96021c3408a4318d60d547c78e371b660c4c5318a6b136228044d08381048613b448c84bc877f1f4424a84fb10763c8c6048e6718ca1bb438687010e962ad40438681077e035c54a438383ae3e2403586db013e01d40eb887f0e2a1d2c3408415010e18cc36c84130d561f4424a840d09f63c8c6ab83551f1e23dc1c1895d06260c547ac8da10d9d1d2e16d86e594fe1d6a0ebc09f00ea10543e88495081a104c0358101131a239c27d8e6703ae16e464885730a42205c7ba86e5107631943868ab5114d1b9604f8075082a04040eb8c910a421f44372857b810e15ea372c06b020216e42c283cb85b6099c53f87550bca06520ebc09f00ea10543e8806b11ce) (ReplayFast.packedGroup 6 0x1b245154fdd83a20a921c4c76513fa0e227edc3d507ae0e2c4fc8a59063a291a7ecc9fd0c013f5e385896684633a0c1184fd593e20c8a7e9c7f510dd3f463e58be09f9f068c107457d948e26c450e857d0c013f363fa881d10d53f2e1aa822b11e115f62be86a89f930bec4f787649f8f15ac2b7860b0a59183e035881b104620742fa85f715ae160c2a4860e9f8b289450489e71f753f0e3fa8bdc9f83242443f4fb7879e0f5c3ee838a8e671dfc17d43fb8e660fec09884f9054609a439d43fb9f86206c7e0873301ca01ac06e80e301a20fec099812b1f661ca464984fd0ede29244b2886f0fae20621fdc3fb183609a45b243fb9f863edc0718fc10806135426d842b17422b8418083fb02f53f0e0718fc109b61ccc06e8fc309d62bec6268b650d7a09a43588c1b0542294c31d82b49f87038c7db8fc108061354399842b17420fe41c88fc306e2127429b849a9f8734446074fc18e6639a27aec7f51eb93efe201836a9f7b08fc1374e398faa38e27ddc35506a610bc17d4fb98f8620044394fb78e660374068808502f604ac4d88fb195823ec27dac8cf18953ece099813110bd3ec6704873a9f5b206c0358c198f9e21c2399c0d101ba30643998fac98331be406e80d1183201b44d88e091f593ebe2ae85470f3221c260ccfaf0e7d01363d0804d18313ebe37c86f301ba1af415a8a5302f53eb637c86f30e7e19bc15a8a5312a23eae036817a8a07021462e41b184e609c411f823b047a0ad40d881af1826282428183d69f4f10446694fa5909e2c6456c4b498c2e00845a44f9f892a124c3474f9b900a34ea7c5c2d11f0f1c7c3ab4ead8a7e3ab27c1c109192216e40168573032e048c2ec4f7d831e32427b9c63f0f2e30f27b8c6ff0dfa217a69ec2c91a7a0b127b7c6bf102616a27afcc691d510a165aa8284988f057c6234f5996360b443ad4285932a0a12787c8511e1d3d465c6822c9e670b2c20a8b3a9e3f28ac53c4f1d9d0a34a412a4bfb82b22fea78cc2e507613c5e30282cd0dae1d52710c2551c421602787cb1910f13c3647382849df3039c6024ef385920a32775c40b06560db2774c2cd05193b9e4c28f889da3104c3394ecd801231a40dd82d505193b266348fae9d8f10343394ec388d608b25d8c1d303aa28045d84ebf80e6360275ccdf70329390e7218eb91caa261271ec07b1c793ae60358bed0cf6390a74cc23d1d2f28ac53c89229c87390c0354e8f80d6259449f881b102639de20988789ceb074c1504e6f985a2b3444a4e63819e03bc7d74e4f940e3c9c56580ed076139162098d4c9c87263c4ca8e418d7e2d9271dc0d5159538de03b80e102f938ae4e58d2a9a932e841b84481890235225f8c355069e1dd41738bf0974702c425b8ba294a704ac5294e298bf6148c3c94e2380d63876360873a9c2719ec7224df58a4e15c26f9c44b039937be03383729bb722646274283816a0a0a6e9c5470a4a15aa6e8c6fd0e7536962188b488e8b08f4138461b80e235ea05cc1a50c3500be11b8235017200bc3a245cf8b9e15ba6d0cd570eca243c2bb882f0fc936364188c649b070fb449f8ed11281358630c88f89aaf20343fd87649aa7050c66144ab84e212ac1394d43907639cc6098951027615e42ec4b779bfe179c5adc5330b6d250e2198940895710c4255437d8d8a2b1a1a6c6691ced0d061a6808500e601fc043806708f211ec24a848716b60d043478b15046e073c0cf837d16ee070c31481c5128612ac6dd84fd053a048c13580cf0329250e0f581e91285097e007825f03d12dde04380670d1e08dc0428b151a36111c5bb4d3d83da181268dc68f00d60d1c375865696ef021c033868f046e07340178085162a01cc03f8b769a0f07cc3024b7796ee195c624c80710e5195e34789911a2a195c3ad4b77839e1a3c0ca8123152a2b145bb84ab05392dde7a881ed10fd2b1627e84fb02ad2a564c58e2b1b7525664c886d91a290df60438b5b00ce11e424a848708f601cc03f8958868f264c3ae434196b6121c24a847b00e601fc043806708f225646248a95090e11ec1a68347010a01cc03f808700ce0d0436086bd0d622b145bb8d071a360df450389cd036e09aa1bec37d172609aa68dc3a710e5341e1d580cf01ae2ed44a882b518db198c7744ac58d8209a456283ab16ef043c66e8be117690d0603f807308f6121c6838c49152a2d6c24a8341068e0214043806708f231b45bb4cdd880a2eda5bbccdd04e6067c1048b7699bb2b1406780a71596001c50389bd096a337420283d1079e20b40a24c6d958a08e41d580cf01ae2ed45658a0719ba338420c851518d9341e5ad808700ce11e4137819f1b2208da680c0fb1aa533765db819309da048c0ac8ca7905a0f5a262c73b098a1cfa636c15716fa0b0a624c067010e01fc0398085068e11ec24a848716b62a54624806b18da03bc65383cd0755329e2068157033532164c78bd898f707a46334c6d882636f2633cb03046a188c7c34c4b89aa10aa624c47912b1307e0f5822c97ab2f5414681bb160205440f582be97ab31a40828fa4952b11e4033808700fe01cc23d8495090e2d6c54a895992b22f065cf8604879b0ddc1e64b9f837e1a3411b4ac5896e02c45624b9d8cde1cfa5cdc4f902860a8a4acc687046a08dc0f881f312b12dde6f9823696b7121c23d808500e6))) (q (ReplayFast.packedGroup 6 0x3fac035502385a229fc1175021963607b410f8c0b1e2e21fc072817894e72c6c04182d11d8a087c10d808316360b44033822f099a12fc16144cd83da08e412c8c0b0d5621fc0728270870f2c6c04182d1010a019c0b48a7317e63b7416282c303d607a42158387099a003c53f8605038608dc253902110363fac428502197d20d7c2004a7381060b440428067094229cc2238b0294e7020c0f6808509420b44033901f14e608da80fc08314fd407611b823503823b62431cbf3058a0b0c0f58862a0373db406f89509edb05e40be803d1ed9406633d8823103a2dbc39e86bd02e6404456b5017837a06fc5f98ed71a794056411900880ef01dc5655013904621c2808c8050f7e21ca807c12b00d205d2806c76511662e9a805c38d13fa1d92317cb751f1a2da2147ce0116ea3e4c5b488cf051e18bc30250098f6621c2803c87310de1efc7054bab8cca2eaa802c6af1689112e2128d6706e6112c7725003903a2b5a800c6d70c093ffe439886512021edc56b4ffd921e2582012c2e90a4e00927fdc42106223eda6e9c48d05de0d5a677cacb13622b5c50d87c91ba501062818fe90262010437f806b02f2039c208830b0e7501060208c5d010604c47fd8d3102f2010462e8fe900d60354036807912a2278441d870d1fd201ac283813105463ff4129857519dd3ff625b83d49ff701b404180791fd201ac28381311326239c0bc80d501ce25447fd870b0e0a0ad4362888507da250449e87fb12b6244c7ed4ffb92a227844eb8acb13f6141c15182a51ff63edc129845b0bfe07927fdc421083e3bea136c6c7034a09b27fcc83115ad3cde29288110b49385e17984371e6d34c616b8d308f430a7425b8e168f2b1e543d0856a9fef1b2c409893e9feb1b2c1394ff38c2a182c4774e1d8dfe38726b1cd6316d13fc6403880b18093fbe35586db100e169a0f8c235046e06fc0dd860503e2003a7f6c8030ec91156459845511ed3fae3e588709bf31efc6fc4fe980263f9e3e58faa9fcb06fc11b4e17853a385c1524fe182620d6c0bc4fd78f862b5a7d9c1d5118d004e009808318b921160d281a3108930be617856f144e285c2a34fab905621c27cac5830b653d9e7ef827084c7226c6974013802601060b88d1c8027141c1318013105604c40bc817b07aa0f5c43780a90082201c40480f684c7098c16b8f3b8dba264468a4f078c061cba70fc5070842244c7398961127e24ec38587050c2237f270bc70504a5383611f87050545366e4588fd687f706bc363826c84c70fec1318013826205e40098c5c87f720ac283813107aa02a40bc426390560fec1318871068a31721fdc82b0a0e04c41eb42638dfe20ac283826307f63ac40208c5c87f711744b342638f2a21c2063c4cd018e098a1adc1711809080e493820285bb387c2154203957a10ac4678b2083df2c34302417183de039403583fb01ba038c06880cf02e2080c70b84e90ebd080e03582dd04060d9c5f084db15f6100c26a8abd08562e84467836b06e20bfc1ad8cf10131080e16e813300d63f9460b820310b72b8442d87b1860224aa101c4030266262c6cd892b11960cac51d87b104060db26cdcbbd06b534261e1838f09c9271e17e84a3196224aa16ec98b00d61d7c38d8d871fca0b744e3885f0d1e0e4c3a98d091b363e524e3c98b0e36361c42f82dd0d1e1d4c36c887f119a132a3afc6d9132238342dc43bd8dda1d4a0b8c17118ba039407183bd00d61f043e787b502e207bc06e80d1019e24ac180876d0fa61d7a495c40307860e3c55e836b17420ca44e3842a877b0ef4072806b0f9e07bc071892b024604cc098885d08060cac2cf838f157a32c41b8836b08560bfc4698f67013124ae0b8817a877b039403587cf02e207bc07184a7077a05ec091813302622174201832b0b3e3c1c1b843bd81ca01ac3e781ef094e1f043da817101ba038c06880cf02f604ac09889b10806359c3b287d30eda0c047b18391078505c60f780e500d6037407180d100ce05c43da87cf0f82020c03684a713622b2c3b287d3077a1db4180836f06e60c3c4958402877b129c0358f3b06e20ef41b74f3b861e0cac495c4f91c160f5a3f9c92b0fe53abe0e8820e83df03941fd80cf01a2038c06e81ee93ff13bc27a8c128ebf2b5c4ff8aca83df01ac3e581ef092e020c3408e1b0ade21c44398abb0ef21e643ea8eae83df01ac3e58f3b03de21c443989ff0faa01ac3e58c93000e292450b88190ebe1de42b58e150cd22c9c2a341ef9e76021403386d900d61f2c4388fb31f56136c26a835b05fe10ac274849b192216e461c85850d1618b400781ef04653ece36c806b17c220ac50ac71b130e28527d5c40309b613542158ba109360da279dc06b0f963f9470b8f3b1f56100c7d980670786130463984e49f6701ac3e58e1702f62c9c439812302563ecc4008d4f192614ec506856f0ad619d42964fab8f9612540428355182e3ee443888730f3604ac7e14f3b80d61f2c172835b092a02141ab435b94fe0d6a70bc87110e63f34411880115ae2b2c0958faa86b7100c17f82fd06022bec57088d9001e0e447f083f918722e841ad835d0c0618b4100823291b32bec5708bcf08063cec1c9838f0eda10ac46c849b1c2d3f96098817b00da2b2c7f1c87110e620047054fe185fa0c0457d8ae1179e03142db4fdf8d6e) (q (ReplayFast.packedGroup 6 0x413e70285b90db21b4c035874f209e1f2c5bc8b69088622ac3c285b6a09f3814033904b0b6e148429c878516f24136340856c9bb338146ec504b805a16da824c8990999411e204836c88d70ce42358471058d41162498216a08731643db886aa0831f844914915862628244d889150c0140fe44783fca07b08ec1354e2d9c5a232281dc2eb07593a6611f8e98a07328ac7054e1d847e1ac4138491f8342247a6e4ca0311762962445c0c904de08f44918a751406222c52c4d7795ae30a45158a671b912e364a08e83127e3c8c4438ad71852273453b81b7124612ec1374b5f96063b942388368935310140ad819287c72b844bc43e1824607c437e810d05aa18240ce83e110ce20b42ec857316be16e21f0c16d07c20f8c2028809130613341d0894712f107c608682d50c1226a46bb8195033a3ae40a781bb1c0207c45c684a7083208b26bbc10d11d2099c3e78b6b14dd26a608682d502b6217c0ca8a6f04cd182630489a91c2e056c1e382d51fe204346bb8195080a02245408bea878f38743048e17135240dc37f87cf0e76056c3559039080a043c2dc83c7032d40e635886bd0ff22014438873d1046198c61e5037894e10244748adb1f07359c7024e179f0626a470b810d1016042a70bc9a910521bfc27e8b650d7a1ac436186c1021e1fe45e4896510e21cf481b86391c2e1edc6fe50378c12129c2048d671f0631a470e8e04a06b1ed456b4f839052182437f9033081223a40ce819705aa219c5b286c10d563e0a819c829183126a630489a905aa40d48198d74a06b26a416a860901f204141338867033640ce5918408a063102479ec8e9032526a659189b70c12129c4748adb1c3a26a24dbc82910dd26a620480cf1c0a043c1948f1906d11826415886f1e7a20ac37f8b650d561b0c3608609136e050c08789a88c133cf43048b650d821aac474902f081e043c2dc8197052a16146fb82ff145140be4158b650d861ac435e86ff09fa1fe44b3896510e21cf43c88e170cc637f2816c40f032d3cf616a860911d21bfc816899b0a133cf423ac4a7173e2a1c11a8b690cba11d447087670a1140b630484a705aa23a45cf86ff1e7a08d430281f3160140a622f81e4a0430c5418888c6a03f25047bcc88116f13c464fe838b07aa0f4409e8315062226c46fe8ba7035a0bb4447848708753aee23d831106a139ae3e9876c8c1339ac3044e4b90de21c47dc87f51c9539ae41586ff09fa21bc5b2893712c9182641586ff09fa21bc43887b716ca1cf44b389650c121a6431c87d71c2e37f2725c7b70ec9385e21088bf1ef12fc63f183790afd234e23b8c9507ee234c3f58860968306fc0de850d1a7918ee44b8a2b14bd0b7648582dc869703bc13980ef069610845a0827107620ebc2d485a710de08fc11d87dd0f020a0c2c08a1f1c150d2e07785a90b4e1d141d883af10e618ec3f1833f06961edc1a48bf0968303bc20e84f504e20ec42d485a710de08ec00f86170b8a17246fd8b91172518ee01084350f023aea306c40b19810a4e27c8e6b0286392c36080ef1682183437e8271047608f414983131e4e0c5411f8e170c752d0636080ef16810a4e36080ef0dfa050c138823f1bc20a4c5a0c2730dfa1b045a0460d8d8203bc37e814304e208fc1888de104e60a9439b860d052539ae0a186fd05490a4e0a186fd01de1b0414983d7107218ec1758e1790220ec231dcc29056a18ec39b4de18aee20cc2ec4c4b8a463ab2241c66309052df63558b7c9293136c62544cd930613344a488cd12da1b7c4a94d3f810e14a410a86450add25262668983165e240a266c983099a25245bc41038722040c1e14c3785b2361a4a4c983119a1b7c4a98927161113364c189490c9e233c46586df099a1db44a98605124e187c69f842a9293260c4a48f11130619840358aef199221c439e881b186d33263e78de0985f24344a949498dbe25243258b3e91e30d4c1e882e9079914a63e780870cfa08541ab83550ade21c4439873d00961dec3ea85cb185d1336492895289931c7c294425f888a0992113c42f1c2d086e10d808300ce089c0e1d02314e60b4453f8605046e08d40e181eb04be097421543878c521baa113c21b044e2c6c04182d1010a126c215825914fe0e1c0358e6b0eaa3d6431486eb11cd0e1e041821b010a126c2158a7f04b2134426484a708f20e1c11c822716360b4403387cb099a3eac81085bb130208bc4c388ad033e09bc478893910e5133604180850436126c2158a7f09922c6c1688123099a0b1210dc3871636020c16880850436407c25387cb205a40840918cc9058540860419020a03f407c04182d100ce40a411b502d858233267d5850c84372c6c04182d100ce086c81681ed0d0a0afc664820aa05b086c0418b1b205729fc78b421b8106089c10d8a7f1cd53bb64d88d569cd701ac07283871636020c168806d00f2019c11782370eaa3d640f681e90d56239c8108123024e3bb42fb89b10ae6154c2d3878d1aad086e03580e51636020c1689029043639ac15f5029810629fc033808314e640a4302422781060b44033822714e629fc3028237205318a460550278f520dba812c7a70aa5408e53982d11fcb29fc7f2860494e70b440f686850469089e40d80850106019c24d84a7085629cc091820b2042408c0cf82270376302c355827301ca) (ReplayFast.packedGroup 6 0x34e4333850100d6027442e82631bb21f043e587a70f5221643c680cf1c0a043412f818d00ca07a433e8de71d1217b2333c06b0332066c5b38e048bc7098c3338b7d0bc5199e3558263013a21645b281588bdb2b5c2f3c1730e79140603583df103606545b38bea87bf37dc2f381090b71098e0358dd90f962bbc280806b1bb21f3c3e5809d0f4e1e946ee8263120e127425383df10fe1d0432f85e302b205540fd45e380d637643e7809d0f4e17c4594824d0b5e06521efc06b1bb21f3c3e5809d0f4a098c48384a7093a14043d387a90eaa178c2f68b1b0e2a07f42dc8e0501160192131c5011bba098c1ef875484c701ac6ec87cb11fa098c3e7809d0f4e1ea43b386d30e8222ac2268c99204e061c2f8824c8a03098c0358dd90f9e1f2c04e87a50ece1404369874f0e9a2da45bc84a31155140616c826300d637643e787cb013a1e9c1e28aef0a021d242f8824d09ce17a6087902c8a0301ac6ec87cb013a1e943a98b7907bf178c697862b0b65098e0358dd90f9602743d286d913222bbc3a9826316f10f160358dd90f9e02743d48df70bce06040c281890b6a0b1e01b836c855701ac5408c908553264474541f780d613ec43587f9100a1d944d98a25141a1a0424b8e8711ee23e44598ded0ada021c038832313620de41e84119847a140204ec81b00d6027408c815917ae07dc1ef82cf0cfa0aa41e281091c0a043c0c7866718323394438806b0f960aac3b68d8f0b06018c7b58b2885571da4155832917e601941fb85e90d9e0b1a1e2c1f702320f7c167867d013a01ac40d8bdf18320f12154c06b1036306404e811905522f7c1ef81f7059e19f4035881b078b103c56d887110de1f2c40482ab0eda092c14a42ab80d61da41e29048855304641ef82a9055607dc167809d17ae01ac0ac881b1c0a03f4087818f00c2017c67289af0eda3fac82483c512ad0f7e04e811917ae07dc0358159103621dc0ca8e0501fa043c1ef81e900c219f467286cd135e1db47f59049078a3a8420446cd8cfa3daa1efc03b02b2206c79a86ed0bd21c9c032830f07be13ec1e883d71f620de44e1814483ef027408c8bd702b22ad458d819501fa3cd404e811902b22ad40ca810f1c0a21dc58d8ad3103601ac03081f7135e21fc3aa866115de1f2c750886b081220241e2898683630c541a84119823206c403586cd10be3dc468886088d9b04640d8825f00d61b341e282950e631aac5b246cd823206c412f806b103637fc8248871013a206c03587cf10de01ac4048d87081e3f240cb425f80d6206c087810d10e221bc3e7880904be40bc398425f9ee2344481b41b1970e01aa08cc09d00d6097c0d886d9023216e42c185e70b0a1db41e28195032e1dbc56d88b705b63df43af87cf010e124c34085331ac2351c3664119903601ac60c81188faf19d455c86110bbf186413941198fae043c12f84fd00d6042406781b10db2027440d8119078a1da43f38f950a7218ac303861f12a626446fc85df031e1d54376897b92ca081c3f5c23f0d3209c22efc769021237dc0878e050336363c3a48063135d0466087806b1c0a00ec0848df7019e206c3948b1108121dbc74d81190f961a0424b886b1d0e23e447b87f9115e30a456b8a5d159608ec1d1826b03462aaa08cc991023106c63eb881b00d6177c0d847d785b237320d8c25f09fa027440d806b0fae1fac3e7886b1f9a20040d888b782b610140cb41b180d61f3c04e881b078a1da42c182950b6e1aac369887f0a4214e46978633002206c4091813d026e0654594857d05b614ec33b80870ad906c61eb83d5062a282461480a903611fae04e806b15b6103c1e281970fd6391c6fb47d784be13f404e881b00d6202443587cb0f821f3c3da8adb1c3e0f1474287d30ed2160c6f48ad70b7216dc35586d310fe14e449f89410c66004462c8acb111e04f4609831b07ad097e04e881b1bfe217c3b787d705b60b6412f88b712f6065c5bb8df692f71c6c035897b10d620243fa840f010e124c7d68355042e0c5433b866b18522b5c15a8fdf1f7925ee03587cb0f9e2bbc4c5840f0ea62024355887f128223347bc48b7903601ac2efce25021d097e3eb82d905b6217c27c806b0e36214c6ff809d10361b644c38753149e19843e584971d0e23e447b886b1102254c4938fc90bbe03f4087825f116e2ca466285b2916f16b43c545df8ede206c2dc8c910b0a177c30f85330c0a003c328803b00ca0c3c1e883d70fb202b46498acb14922b5c40c88b712f60f327e4cdf703022dda3ebc06b145e1f2c3eb806b013a206c6c3886a9b9b027408686db032a179c2dc4d8780d620240878eb916ee0652517c98b1b0d1f5e4c38dcc8d9b206c42f84fd12ce2594240835510d61e7c3eb8325864a26cc3b2429198d601ac27e9045034237ec7cd896712ca08541aa886b05221e7c3eb880904e2289434c8a2f0d993eb61aa8357062a10d400f8fc89ac301ac3e7881b0832217c382870b042e21ac40487f90ebe35845494f419e821c3a04ec06b103602745b3cc190115027604e858500d62d9c6eccb6b00d5027604e8fad11d11cc68248dfe813b38142dc86ab184e376470285b910361b4c43f86d91a5e2ca429d864d0cb2413c0cc875b0e623814035904b013a34e4828c80910d51cc62dc86d300d61f2c3e7898b081202441e287690e61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c64841cb80d61aac43f86d90e9a1d0c32f8e6511a21f2c0c8c6811d21018e0e4804305b20b6c04e81fd00c617cc2fb85830b0a34bc3a1824d0bd23df40cb81091c0a06443b683311b1d064621f836d0f160cb444f84430959018e0fe81c900860b6416d8063031e06441b1835f1082154c30187150e82003c01c844103950d7e03181fd008615243ce406383fa010c031854d0a92381443f81970cce16d2031c1fd013a010c0e482d905b60d7c3b685ad099e17d42f48197021238142d780630a960db421f86048b5b1d0c2ee85b286bf02743b485830bea1c543a185530b6a002402b80631b1e043a0fec1c900860d7c3a881fc86bf1484021830500d60b6416d809d001a161407e87410be634bc38a87490e8e14ec31585530f1a1eac5bc87cb0d0207dc0cb80670ad907de03587cb081e102441581f683fb027416d8ab5049a33142f985f70b5a34bc38a81970a620d7c007806508ce07f23a8c043013a1da43b585830bea17cc69787150a62154c02b80630bd2363c0c78dc0872f24a44a941c980d60c140218ab509fa0e5c4bf85e911ae1da404e81c915b6065c3a8882b0f9626bc3a085f7198a21620e4c2d905b602740848e05031e0dc41b980630f0e1e2418185f30bee07242d78d2f0e8e18c23a8c06b060a010c1cb897f0bd2235c3b4809d15b6065c41590510ea2370429785851a5e33142fb497f872e010c03582db013a019c0c5824d099e161469787430e921d1c2f985b50a7614843158b750f96413246bc39700862ad418284fd00d6235c4e1898115b620ac4bf87cb135d270e04e87410bea17dc663800e935f1bb43a487471ac526062f482db156a0274702818f13020dc43b68063190525fe46b806b060a010c55a84fd072e17a416d809d20a21b644bf8e05031e26043b685831f2a17d429c86ed0e9218ac6178964930315341b983310bee01941868715084a07f24bfc6d91b82324414a85850a72331431585f70e9224ba46bc06b060a010c55a84fd072e17a4008810915b6065c41588d712fe0c3c1b7497f80d60f5c1e8813d026e0dec565895720a221ac36c8805052a2b5c3c6876c92af1f0481a48d7860a01ac4158043006e216671287518db23df21cbc043156a0c1427e806b0246056c0c281891056342a182c043013a1c6c26783051bee06040c48751072e17bc2c18f5b0e36133c04e876d06e600dc648887f0db21d3c51d4397860a06046fb85e116b61d441828189030237dc021871b099e0e5c04e89570b6a00dc1b9475180862ad4182815b031206040aa8df70e36133c1cb82db013a23b44ab81fb0e3616e414a85e10eda366446b865f0ea2348c42c41fb88ce07ea4abc71b00d61aac43f86d90e9e202451d893f0eda24342c18b4b0bdd23b63b38f60860b010c38d874105b2133c1cb82db013a353c2fa8583198a0c140848e05031e16bc2a680630a961db43028371087e0db242cc987165e301a21fc43f0f0e07243188aef1daa12b2182c0430e361d0404e85f50b06353c66282d9099e0b6c0cb8859001e255c47683050eda15246cc48ed91da154c32c8f7d0db21d3c26549578e361d040078197013a17d42c18d4f198a0d8c01c8441039623763018d9890b3010c38d84cf032e1d0404e85f50b06353c66288418a961e7643f8f7c8e8302740a78e2e899f02740c28e2f04990e5e207810f00861c6c16d809d15b617a46fb814f05fe0dcc2678abd07860e5c51444cf88f201ac3e5868111ee22b426745e38d3e24fa267c2ff0786133c597898084bf01ac43988710eee209c7058a11143237b454c404380d6097c021867d0bc6043c207874105be1e7456d85e91bee0bfc39e86f90de60dcc23c873f0fce2aec3e588730eee184481c88708fcf1274116479d813a061412685851ed617d23a0c09d199a2f7c333c5850499178e021867d04be01ac04e85e305be05643a087cb19ca199a3a0c7311566199a398c4970a6e2d3c35e86b11e8618fc47b4667899a260c44e889b0a1a25fa2f1c5e300d6010c12f809d0596199c439850180d619f43e5873d0e7e1be437987310d761402398d049099a227444d8605130637ac49289270eda10ac2a4832e8ccf010c366810d00d6027440482ab150229bc14a8cc50bee37dc29885330c0a23743b645f1913613322f6c10d013a17b22f1c04304be02742f182df021a2b6c2f6ca6f0499178e204809d199a1c9c28a858514e209347028ada8087097c035809d11d20b3c16a804304c62b6c2048e051c060ca46218afa84c72bc46f383e90e7e1cec33786f304c50fa66f386bd0d62098e15a8a2b1bd221c443988051c15010e16788e900d6043c45b840f0bd237dc17f82630e7a1be41b98479094e08843e580390a4215c42b388f711f221c443980431f5e1e743bb882114322b5a131c2ff0cf6396a12fc06b04be0b3c37f8d6b0789097e04e806b0d9a097c2fa85f70b0a09342f4826315b610241f480631c09098e4158d110dfe1bc437b82cb10ca21c442083de84bf05640c6c6ff1a210276035809d0f4e37643e7826304be0634474824d0cfa3dac2f8418d84be01ac6ec87cf0bd2098c035809d10b237643e5818d10ba0f1433e873d0dfe1bc437b82cb108214066f383df9bd20ad21e2c609059d097e0c68263013a21640ac8731078906362f183df0bc601ac6ec87cf1036) (ReplayFast.packedGroup 6 0x98c11d8291101220047058fc500e62b2a148c23b047e08f44a0893f1d32222c33b84930669098e0ad806b00861f3c031818b024605646fb81fd045620ac151826f04c6250449f86190d3e3d02131c15900d6062c0ad827103fa09bc09182a300861f3c0318df7045620ac0e480111012200470589b9147203d438780a90d3e0f3c25e893d08723572115c06b0392004443583d507ae200418a8a091b322b5c11d80a90c663d9a0e4c8210fea21aa0c5c6d900c601ac02187cf013a062c249808703921d7c14a85b919221a042c28cc50bee34bc29789f68393062c0318043010e1b643af82950b72324434085e10391062e36c80630316053c1e585b883170b6c36c806303150726021849500d61f3c04e8a0f1bed063e16d818b832a02245f5406380d6010c3e7809d019e0424702810f1bee018c0c582db031e124c04381c904561a046359045034a06847cd8ce9157214ec44b8e7f0ad908ae035809d00861f3c067810f021237dc03182db031e021c0e486d909262ad4702803b01fa2bbc4c88acf0ea613f43768d2f0c0e226c7cd835706aa0b9c174830f1bf608ac4158f2d062a04dc14889650c72246a115ccfd1512167a0e4c49310120ebc1aa886b06ea0c3c1e4859e80c7043c021806b1c0a00ec0848df701fa033c3e7809d0392018c5178ddf09fa26448288809104620747cd83af07622b5c1748acb04760e8c056829d1fbe079632082a280c7027470281091bee03f40e4810f008601ac01d80cf0f9e12543eb8f9b00c603cc27e8dc3183220ac411881d15ae1d944ec8a2b13661c1411f87eb0542258c22f81e50456021c1aa40f38e36072a031c06300d6033c021810f013a38140848df701fa072424a87d70f9e202463f886b075e0ec43ee82e501e61c6c6a785f51386152c66285af0c0a27543aa40f380d6265c45186611bb9018e03580cf0086043c04e8e05021237dc07e81c9092a1f5c3e787d30ed2160c4e185f31a5e1c6c02b80610da6018c63f8997197a228a031c7d300d63e6c3eb8c191f2a208c30f862d185208bc52e8681010e31ac44b8ab88097299c54c84590c2a0ad2021c04b008623a412686cd0e81010e07980630096010c163809d00d607741318159032a381407e83050d9a06260c485f6860b129c63d40f380c6010c163804b013a04346e784090bda06545eb814f02aa03cc25382ab9c023c4a079c06b031a1404079880915020a542dc8b01074241244c1876d0bc21274197869081e721cc0354063809619ec03587cb00860b1c438887320221cf43768741049a077441588271c162864031826302b23cd4398819503d23812031c67b00d61f2c08682ab17ae14845d58a988097010c163806b00c61c6c51787410f9609340e581dd1012012c08686db1d721d54008866103ee0c1455d888311ee21ac3cb882101e61d941bc89ef06370be41d640f380d620844138e0b0eca26e44f780f305f20ec2182c49714fd07de24588871575012e02180630e361d0412681dd058e012c0fb42c7821e103c6e741f7813a05640e48e05032907760ad84090335012e031871b0e82093402181cb00d60b1c0fb8809145e3a144108827060a048c6fb801106360cb40ee847f09160cc4025837718262e9c6148a7b11063c8c49d86991245012e40483af079e012c152829d0d4209a45c64331879a3ac41e741dd904e20844048e8512be07745ee432d9d06198433487550d5624fc5c68e990d3e0a8a0eec8271042202474187cb157623dc4af88870eca30a44f782f9075a0ddc6098b9103ba3dcc11f829c86371a0424b895f1c162b2c03881d104290c1603581f7104e1c6c0e58809145e02740ca85f5019e38142d78c7f00761d5440a866114fe125c74342c780c61c6c3a0824d008602740fe81950336381420484f9039107f60ac84f902b507de035871b0396202451787cb10d5072e4c386d90eb1018e021809d00d6018c06781091c0a03f4087810d1bee381c204882b09f607240e585f70dda34bc4b286070fd607f46ef81fb1321072e031810d021e01ac70280431c0e102404e80fd021237dc0e484fb1056033c29d854b0c0a181c0e586ed12ca1fac0fb8ddd03f626440fecdf9040d07ee4158e2483ef102427d806b105629fc5778bcd03ed072e0318e050a9621fc29d810d021e01ac0218e070eaa198453f8aef0f96125c6af81f68393351458d818980c23cd2031c0430312065403181588313010c6e7809d030e093408cc5851b81018e0218dcf081213ec035882b013a065475c8123002204640c48cb500c50466091840909f601ac415840f008615cc2f281190eaa198453f8aef0f96125c6cd83d707aa23dc6fc845506f20dec3cf87651d6201340fb845300961e8208cc40909f601ac415840f0d5621fc36c86db0c66202482883a30232205c3e087b5128224fc6f4895707ae3164565888f0636304a0c4c87d1b7e17ba031c043032a3ae46e7806b081e17842f5806303121aac43f86d90cb219344048ddd132e30ec48341898b6a00dc1b7406383121b6c3aa806314fd06262dc84e70db1018e3aa85b50eb2193430f869311fd010e04e806b00862ad416d82d9060a13f40e48063024637dc0ad8155030206140c488ed105607ec70683d707aa0c3c0e585e1058e16da0e5c1cb0eda160c43e87430bdd072e18784790396)) (q (ReplayFast.packedGroup 6 0xb1e474840f058e129c4da4331960608d434681cc865f22045ba42c7881e23a40cb832f081e23a42538371061e0b1c09181511bee13e4653432f894e23a42078e58865b0f1416d42c7894e23a42078e59081e23a425382c705b60f146b28867001e03ec1c8832d15f62fa4570830107850cb617e84a711d2103c1b942c7894e23a420782c70326396443342c7894e103c07d81071ace003a059c27304e202cc57c42a99006327a0f8c81b105235a42cf418b90563cb208ccdff1306301c54884e0821337fc6038ac315fa249449385170eda181423682c6813b2334302406390161b041a5404380c6046408680fd008601ac08781091bee1f3c154809d0cf6062c4e182632091062e37687210c0a39a42f8409d80c604640358043013a1f3c0848df703160d040c7418b8232043c086806b0086018c07e82a9021237dc06787cf1c3a3e6c43988710e7e1cf440487f90d7a1bb47b989c311ee41220c4c49303fa14a207ec119021237dc0318043013a01ac0c580fd010e07c207ec18b0232043403181091bee03f4702809d059e3dac0c4418b8232043c086806300d6010c0848df701fa381406786610cf619f413382cf1b6207a47368419045e3b5c0cf81c517e6101c11c826a823301ac0318043013a04640c581591f5208ac33e81f08457023c5da41f18f9e063e39e86ed1d81062e035806300861f3c0f8822b1a7e08ac0c7818b00c601ac021811900121f3c0478ec902b61cf47dc88710e7e401437c8e0b0d7628aa115c18b00c601ac021811900121f3c337867b0cfa023c7dc887304560f8476441f18316018c02181190022121c249847b03e21b0c0c79005175e19bc5158a07047a29320f8c0430926125403581f100c5063e0c58ab300c5062e021818f092a062a0c7c119013a018c035804305520cb419786f90f9e21cc438873f0faa1aac0c5818f11ee2aec50b87970eee289a197c06b00c60274154832d0e79062e0358063055202744c184cd0be2062c302432d8cc219ec33e89830be2412414886050e4223346f58c0715fa249449385170eda07cc163c5490cbd0aa637f873d0cf619f43044291913a13320f2c7210931063e64882950a4214cc728876c8317251c6f54119831637dc04e818f001a07944e185f702321dbc3b4854b198a1814303822b0dbe3242115c06b00c6010c3e786c30e7e309c3318bb5200a28ac11588b704c72024439422b9c1621c20f2c18f001a01ac031818b1bee1bb439e8e690cf619f41338195078a071e3908e570999063e6fb809d001e16143a085f30ca6154c3b385b70a7218942dc418b831e0b5403580430f9e018c33e818a831f02745378eb900d6018c02182670cfa1f3c0c5c4931a7d04666fb809d0e82063a031c09d00c6043416c81190e361d040c581e4831f063c007418b8086018c36d82d902321c6c3aa8f9f0cc2062c0cf8aad0375062e08c806305b21b6c38d8741021a062c7a380630db60b6408c871b0eaa02740ac85f70c9a18120c5c063021a237208cc0630db60b640868119031634bc58d822b0016071c7a3422b80c6043404e8a6f00c60b640868eb900ce04640c58b1b05521b6c1338e811e8d062e03182d9021a02743a0818b03cb37dc0078eb9031f015c2fb418b83161d0403182d9021a010c03581e502b6063c0ce84191809063e36d818e83cb1d0403186db05b204340ca818f80523d1a0c5c0630db6043404e81591c9a2f5a08cc0630db60b64035811916361d643aa899715dd046603186db05b204646fb814f021a3d1c01ac0351921046603186db05b2043404e819502321d042fb8f4700ae00a4007411980c60b6408686db1a5e046467a8f468233018c086809d14dd018e04e806303ca062c16d81950232099a0c5c18f013a07940c5806b00c6010c3e78493010e0c1411586d310fe34bc3a085f50bee15cc2c185ab0a9619642a4865b001e1db4008876f04c60a44265898b0d021882148c49306ae0b941aa8fcd0d52180451589ef058e2b5c828831505f610142168d0884c72ad479a422b8086124c043806b03160c143e7835506ae063c115829109fa3f341318c7f1c1a006c05280470af9098e0c5806b00861f3c1488fcd0456124c0438305031e0794031819104c50c1633b81a5042d098e03580430f9e3f3427e808709260d5404e8a2b04c61bb4163896708ba1e7c6fe42c789260d5418783571056208c56b88011ba60bac3bf8405127632542cf8fa1071e114428d4263813a1d042fa82630bed0a4604e81e500c61c6c6a787410bea098e2c184168457010c043849303ca2ad458d87410eaa3cd43308b72831f079403180430c6621fc0c78ab516363ea40ca87410eaa099c79a86611f3e2dca0c7c63310fe07940318043031e07f624980870cd6075410a41e5831601ac03180430f9e048c0ac8df702b607f400881c9045620ac41382630bfe0b1c0f2823d04760a444d88a7b0eca248c400893e83cb079414e4291847a08ec13489b115961d944008f9b05210b1e039831303be150c027429194f227ec4918ffb12762234503426380d6056c02187cf00c6062c09181591bee07f411588271056072400882630d6e1b247ef8f4114f22b5c15285b10546248c400823b12760ff444182db1529098e035815b00861f3c031818b024605646fb81fd0456209c41581c90022) (q (ReplayFast.packedGroup 6 0x3dfa3ddc237046a06f43d5c1eb08551e863478757030e31123cece0118891c9658181bf037618140a887251a791e364748373160608d4019c62300651da644b88ee8ea3311411a8d19037e06f4007860508561ff46784747833e09ca3a0c87f1e611cc61bd89228e2b35741aa470f8cca19c451546cd8aea15e456346c9903620ac619425d9026202403541c58c0a29fc0e241c38856097460781c28d6f160417c89e91439030616082c501820982350c74504e209cc11f8844807f084c10b803f03cd06c6515863b14d20b9c0d888c88d3322645ba4693862a1eec1aa46918ffe15dc2d3468d98c21c243818a2a8caf195c768468780d61fbc39f465785de195c03580e515d205f232bc65705de36e46f88ae68caf34dc32b8c048ccf1bbc39d465785de01ac329c6bf184d0bbe6dc84451c020bbc32986571a6d132646684c88caf0b5c0208d7f1a29194e1778db915ce3804222806b01ca32b42818f5885df111457380851b7201ac0be80e5180a1c8c71b808502f6049c4d88d8b0d7e1cfc39d86630cde0ad434f893f0ff6355c3de82ee8c8f19bc6c582b485df121c0be80e101aa0d541ab82ef141118de8008d350ead18a641d8bc88c4b2e84215451f893a2522090c2cd15de1d5a08ec11d0016048228ec51d0852147a197c139065d18863838c228bdf003477b45ed9f1a2c220c7c2d7031d17ae3e78d3e8bcb1044755433d867a264a012c07f004917867f786dc840726441014221844226aa2eec2cb17a90ed61da8f0885db0b2417645b3882a3a4a2d7c2d71fc916b63e58cc88b570b24431457d81ce398a2b6c0e51df10fee07583fa8a0b1c1c1a640758a0a01d22a6c6fb129512be16584ae8a971f343394549826a2b7a2a1c17115c914be4c58c368a0305a480b402f914a00ba25ec4091c6100ce0198df288ab14943e48570888b017c22a4395903620b41afc39117d10cb64398871100e20b402142ed83d6095c2034229888a0f0a0f8c82b03e107ce37687570e1a262a0c7cc45051a08b40f99000830f06fc69a40fd857e06fc76b405f80be061c16a80fd04ce03ec24c833500be061c02184191809061e02f8229030e0b6c167832d06be0fca0c3c0fd00be08a413380fb00ce12641ca84bd030e0bb40c743f393060fca220c4411831063e3e78c1910e6206c416882b0882010c0c788070cc20b764c182dc85db03f413380fb0932017c3e780a300ce150c176852f047a3064439882d1042209c02188031f8a30a4075852704e20fec2b585710d6a18dc15a42ed8f9e121c438882d00860d541ab850106260bb44d8454388f63672297c0fd04ce03ec24c805f174e0cd402185018f9e306443982c7104e3fb2270c3131f6d133e347875a897b03ec24c83351a990e5607e8267096603ec24c805f072a11ec2438c13097a1352220c68f105a20ac22044bd8f9e07247dc8c19104e30a21cac0fd04ce03ec24c805f00ce0e5224cc4051ae90e5605184b309321352114c0fd0452104c02f8267011e022418f849f072a1354256c3350832010a114c05f01fa023c1338089063e127c1ca84b308f2028c03384d50932017c07e808f04ce022418f849f072a08a410e8b2f098611646a6814309f208b426a84b3014601ac66f8c97107638341c38de11e5a0f5c32390211e2229aa24cc7cf1f7230640e4835706aa209c6ae82ed1f8911660a88406872b0e542028867165e046c65b8be881fb03f422ac4131da236f4083ce43132503f607e8043020e201c591805e8883262c7ac43c7905233b207ec0fd1052306402f40fd820e03f416d83c707c110664038b2287c3101416d8ea7184a066a1e3c82d19da28ba083c9d3020d0cbe06c85790bb2175c2d18703189503f6083831f01fa1352163c7f71bc903f6083831f09a6041c02f831f09661b0c734835f058e201c07e810f066a3372163c1951f7221cc437893f0f6e256c34f8923185229da0cac7f51c7221ba083c05f058e041c0ca83e1078e0cbc4c1835f8f9e11541af8872865f06541f082c7020e1064220832f0d862504403804308ab1bf4734443f8f6e10fa220c6c31b2110fe412887088330b1c08383e1032a0f1c1f9441790362b0a1f0c195020e390c76843cb909e212c470438789f2050c1524195858e1a3c16d8b15046e06541a386291a35065616d868f046e067c58a81cf020e0b1c02f86570f9e06546dd8387145d065627e8195019e3fd40874195832a06740918405054a20ac386886b06bf201c0214107859e041c3478b1503d234041af83c9882606721afc1070d1e2c541af805f0f9e07a46808fab19b90d7e083868f059e0cc64c5871f0eb508ae41487cf100e21a20e2c1c5046d041e08382cf0456111c100422b82a20b3c163833103d2003c07d8194820f041c1af822a878b20ac60c43638e4e14346d3850d0856130c161435f820e0d7c66e833500bd0d7e0838cdd059e0b1c03584131a9a1b04670800b06be28a43b48c4e86bf0c24627433d80d61b0419e4335905a3062163c22d05aa2e7c6838c668403380411b405f881e23a425382c706e20dcc17f830105fa080408582d5173e064c0a8805f18cd080620788e9094e0b1c749837305fa0bfc19a82cf02a2064c19880fb1db1017e02f847104021974343890716d222ac4c7433591d2129c16383350dfa388a19ac40f1d55) (ReplayFast.packedGroup 6 0x109c2018cd498cf1014126839115520d742cf4c4f863e0b72620c9c71da5071e42588708233071c82481189877200c40582fa96ff10d400f8b7e97af0c4c037835497ab0b0426880c094df382c410888b024e04b442540778d8606545378fb915ae05e40be8127025a01da59ac56f10e2172c39e46178926185c2ff85288c2f021c3e78493208a08541c185710ade007c30b852d0c8a3b2a3b3c76708060c041b9836b1256015408a4b2584d60ec40d082f888871f3c43641098e36260c5458753156a2c3c36a88cd16f22da4221889902112b4e5778ace95931b2c56949e984ba03bc365827304e20ec47fb89410d4e186478e8b25177d250e47389ad161e35c22e4c3d10b920f3a314c4b701622cd2239c00305d22b2459a443389f618a2217c20b16810f1e20889e9078e2da41b5808d08e50f1e20889e906e50d2e3918afd03e305e40be81270679057e219842f0912122c0af81f10d7e0d2c5eb83c700822504403899505dd0f1e243842f03e20d2c5eb815f0d7e122c4a183c695e7100c6b38ef0928707c435f880712850f1e2018b6519bd0d2e0f886bf09161224222825d128507c60af84870916122423c868f188207c44748445078e262c5b488cd0b5e201c365834a878f111416d88e9100e0f1a3edc867206110c6415840915e50f1e4378b15105607720f8cc41100e122c244868f02be121c2178433086211e41e38c3b05ae1f6c4c5804110de2f542018d671e26002c1c88adb03e11f6e16b88070d1e313c23a8067181e05ec0be80a30256038449d886f10e62b2c3ed8956989f1c6c617c7571f2240021e3c3c7131630bc625c2d7051d3106243848b091210bc4c985b317ae0bba61dc431185f03947fa4a2393262b9a0afc48709161224218815f1446264c61b82ef185e3fd261bc9931a6d30be06780e701de3cca511ca23100e057c38f89b71635288e40384890916057c219842d144621ba612c08d03d208d2235c16308d5288e403894105a21a3c35586cb0eae262c414882b1785057e21986bf1446057a235c15d1e25057e35f848b091210cc0af844504ba25020afc48b090e1afc244842f08f22f5c1778411132a3094670873b0dda21e420888490b1a17941808067181e02341b58c8902be095c2354c25891612242178bd705de2654243842d13aa2faa611c2ff001d2fae0b488511da52f7e12e83b097af09745eac0e707612f0e0b48b1b0b551e0e2928782975f15042b5492d8cee24b23cac68f068d18d63de879506a500960768024807b09c42d186a504a9005e35f825d01ce05e401e8f6f0b4e1c745f6860b002e18d40ff4b8d824605e40ad4b8780fa37d25bec0a915d12c2e068817887c723342758b0b07c51836551860c96ef2cbc4bc4b73936e01aa5b3c4d516b710ac55e8d4896a3263c7684b4b931e3b1a58ac82916f52c461b88b0989b613543124afd81c238ea498c93104592bc6244847d174d2ba641683d495bf207c7e94adb974208b23f4c2ff0602003c3b687e90199282e57d8bce87733404505832907720fda56ac2cb1a9526ee3b288251c9503d64dd80f500d226c24b5c2ff12d501a60348bc295a7201c49f4ac7904a207c6144abf808e0d5254aca9502f92ab603383910b3e0d7428783c2952b03946024a9182c2167a544c40302ce0ca41b8836d157a0c041c787290b3d2a0655e82dc94f7233c1164a718f6e0d543cd887094df1edc4138870949f136c7da48a79006229a3d7cbe90b3e17dc3d78f3e949b227444c850d02311a760768d8483ff02bc34e8ac68027010c0358dff00261ca20a5c00d029607fa2bfc5d30bb602bc2bf4a49904a207c56b4a3b8f6e3f5a507c05516a127de37786af0e7526d66c583d4891b12341ab89b506a9274e0948c210d662bda3d0cb2f05811a5e34b87b90a7e280c50e857f0b1e19542b54687825e05da32ac06d00f21b321a6c06b0b1e15e475686690ad2159c19e87b915ad0cf60368abe857715dc1a6825d15ee169215cc40b1326129c34787a113a62da43ab81ed03d60ae415d8655079632520c7c18f00d6039c65641218e3e04820c7c411031e0cf4339418f9eaa0b24253818f19f607a404682350cc21a1c34749e988220c04627418f882201ac0c78cdf13ab1bec38e418f894e0b2420889930d1e32e45b489d308ea303c046809504ae11cc0c7836b18820c0445549d38d1e3e4c8008f8a938703b406d8aca8e63107c173893f0e620eb23d6c727188d11ce23987ad067126f63db87c30ec906c60d8841d0c7513fe27f8ad4891b12346c949b98aea1c0c2ec49b585d635724d7c25d0d9603bc1d785a70d223fdc05a84b90aea248c46bc8d7071926ae3288da8930319d46bb497f8e12308a3efc7df0d4630f23b5c76b066d0f866ba83e101f6099a4a5c0b5071524a62928f7491db1f347d548dd8ce21ae439a414785420a9411d814691af27f453d48d19ada1002451c37b10420f5244fcbab0e761cfc3798f0a911704ac0928aca8da3280c36840c3992a030c1fc487d85d23b8a431c23514e607ac0e2842a90b314140978ac68f5708d480e87aa9097001c4d88acb137a1d9470588250291211603c80230ae121060688f1a8bc71abc2f187349027303c58140518f76003402848099a263112028c0510ea11fbe09182c4814309cc2d48e83128210e405047d79b1a)))) (q (q (ReplayFast.packedGroup 6 0x1d52011c06b004614c40219033066a152a305c9910cfd14c6011853100d61f3c5f083c50af70a4428681188a63008c298802300d6182c81989830be2412428a857a8c170b240b48b0109ae127c0f584df0b6f0bb470087508af73e1457083a1180d14c62a5806b206614c22a5c9830be2412426685151f0a2b844a38c328a6314c42bd854b01a233aa2bdc06b0f9e21c4035881d10460126000808500d61f3c0bd804700920d4c2b5856f0f02182c5d4454b810a05260bd817d029203743b145318a2a0462011c06b0f9e008c220c2630889030669e85ab094a2e7a028c0ad014a0eba011c06b0046110402840778d1e0302028c02300ee19e402840c193163e2a03bc0230d1e0b4403580772066262c38f85151f1621fc0f68bd5161901de34782d11636302c0b4887f03da3cd476280c080a31a3c16884d3045a0c7c3dd81eb09be2ffc72f8051001d008e03587cf00462f8403b826300d60f14158ce01056101de011808500d601dc36180d101ba06540bd872318323ee442542b1929e045c158820b1cbe06ec0f682af1b523bca158c2c909b20d8a011c06b0f9e098c011808500d61f3c59a80230a9601ac33082b1087f1b0c262843f15be3ee456b42b1929e0b2428a82b10dc236a47c281ed10110ac608b82c90a623e140df8ef305623112298c2c90a2a08b40f58808804701ac3e785b70a961c9c0b48515010a19840118dab02fa0b245a087ad0c5216ac69e80cf172e003c45085310c61008e042806b0f9e15ec361802302fa1edc06880dd13622afc0bd40238af61b0c33786630a96021403587cf090e39a44388fb9032a3d0c34f8b2b14ae297451289eb0f361e647dd8353004615aa2a5c06b0f9e13a403587cf0a9616de1318ab30af738042bd454b80d61f3c131866100d61f3c2a588810af61b0c438873b12b624f22bdc6290af5152e042806b0f9e183c355854b0b6e18a60b482c90dc214046d48ed7041212942d5460f8cc2021403587cf0a9615ec36185b782fa2c8c3db80d101ba20044f789b11f76011c0bd457b822e14047798b9717c60964007822d063e07ac72f454b8cc201ac4cd847916e9126673e8896889b14fc614433b960e249c582430981be222a183c0d3025205da01bc3111a3d00ae36c86d301020c24172887f0c661b6c355806b035e010c24c803709fa1c34307882906760c1c3a784bd0e8610140cc819d0056219a19dc74d15de12f424b8cca860f25944898f5d115a0b94183880112662de424b8c65179a22cc0d28c290876304a184c44d0f0e22aa183c57b203d00de35586db0db221fc3198081035e1264172806b0e2e18a43a7874d006e0c1c3c38c9f0d050c1e3a7887f0e2e1b64355806b15c224fc4868ac3193e233201bc25d080a00dc0cb833b06022b8463340378086219c1848307006e2b8457d85b718661fb454f433b85ca019c01583830676152c341c8cd16f118a624c806b097a18a4517825d0f9a10140ce806707051266021806b05b6126425e825d0e8618a232cc171201e325a2bdc9411d3a3a0c44182b5046225a42bd462980d612f452d8a2e8af71ecc43543f184ba2fcc28a842d0c5209c413983af1d3a10840588c9881031b6c36c84e70101030618f8bff14e5020636983f11a6a1b6c43f808105a207b42bd8bf30582130c060457b887a07b41688a7f088e311207ac4031a12040c21384a1181e1eaa040c57b0db21b4c1f88d350db621fc355887501ea02042018d09089210f4041840300d6065434180d102f6196440087c110e519660b4806b0cb21f2c4e3465990e2206c42585f7178a193432c8681120d0206035857b0db20fc436d86ab0102124c60e87cf182e06547dc80d110e20d54023884a8f6f06547dc8a710ec903d60358875032a1edc5898fb901a203d44dd47b78806342408183c3089210f41c98cb110ae1db41948edb0f151a0e6f7817c8c53097413883af127e1a9c314457b80d61b641f88ab502ae12f40cc84050887097459143f18db206bc1f886ab10fe1b6c221857b0cf30974591806a8af701ac36c804310fe10145548ea7078624241c987cd0b1616dc290857a888701ac021863309fa1c34414860f115a3d744b289110e8610146848ea7089210f4221880112661a0c631867915711a0e34189068887110c0354743905213f4386896512263d74307825d20a20e8c4a089bd0f6e1f0c8218c290c32223c609827308be03a4152813f13610fc603586d9035e010c25e83f1049a2aa412e8c9f136e105e3a1874f00d61b6443f86ab119a24fc437890d082d327e3e588728c1f13f4386882912cd0fc60d784bd08123a9c36c80430db61aac0cb812310ce0044780825d208e0fd41f8860f09fa1c341d189411d3a0a9481f8dfa8c1f1d3c36c887f0d56356419942e18726162a0d7c6db02e21b6443f86330d5609cc63f81af056a05e4529801502f906be36d86d90d5605c4139887f0c6606940d7860f05c204ac0bc460f8db201ac35586db02e209c4139861912821fd411d86d310fe2b94697817d00d60cf44ab8871171a183a64cc25d075e24fc4a087e10c323f641c64c9784e209cc63f8e7a990719f40be817b0422034c022814892d320744118c288e43232c46685528c5f129421387210c0a3804450862f12d2241a63dc44518f6303c42f8403155931ee42f8a0b05fa) (q (ReplayFast.packedGroup 6 0x6c25382c9003201ac01487270562106c0408c47181e2e7c69e816505550206253828b0a1a06f43688c5e8053129c16484fb10563eac3e087b50e4621bc12e87f5045a1d9422881eb136627f419183d707a2049c1c58e011ce6309478986ed013d0066035801b03f2020404180290f961a0464f8c5102fa006470d8bc502f621c43bc80a50c6100a60fc82cd12fa07e4357801b059a1b6c035812100522af4269871704432bbc307412183f21abc36d806b022e1c5c090402983f21b6c014812193160482014c1f90d5e006c04082cd0db601ac38b8403045a2e8426f80291dd2095c7df83b705fe36bc1fb4029845a2e8426c8277005207d42564029842200a404c421188060dc2040c081059a1b6c2508b2f0a52130c1108ee9022607a42564081859a1b6c0408113050e02346864081a046303c5f1815d088e06fc04041f980d6092c041821103f21f2c22041f98422092c33e81f9054e31542a542a793ee31b439f86bb066a0ad20fcc01b022e100c11684d91b5a2e8426f849d119e216c23b8a0b17ce0fe406182af03f20a9c00783b71b520a3401483688423092c035801b02d208443e5861309b22dac76942118496006c17685e30422152a176c11709b21a0a125c06b00360b2428487cb0cf60bb42578c5508f2187c125826316020c9c0f588db048e18140df8be31025187e116861f064e236c6d4461f8592045c116832703d6236c3028c91037e187c62242ed8592006c0b485010c5213745808bf3093607ac17688128c53006c284862900d61a563e582628c5305a4164822d09b20c9c26f83631da61ff43d288de8a130b2400d84a70c520a2c34a850909ba2c042a58bf3064e07ac46a85bc85170b241454509859201ac34a8509011a303c089825717c6111c10c8d5a8a13129c1648b9f0a1214547c280c08d2b129c164816302ba0aaa284c99b0df61422314c01b0a0218a434a86d1811a3d5c60746958036129c164850104122f021d4c083075213ec4158fab049e11f40bd817d0f6a0e9c096812701be3ac41e8425f8cfa020c03587cb0a6e125c6288be102fa006410a8abb0c82097a309c67d01061f2c64f88050ff205f406f80d3038f2f140e3817a842319f40418bbd02fa1cfc39e80df01a61a5437b82110c261b42108c67d0422320c02287628e2f09744db46af859a1b6c298caef0a61178e035867d0106098c357825d02fa037c39f873d0bc61aec7a186410c7a084410a877309123032357c67d10ca1cfc39e89570d7605ca0e4c67b0f9621c443981c916de1cf440089390d5e1aec370cf7311dd115e041817b025a049c33e817d01ee006439f873d0422085c35786bb08ae203a341c1691da61ca442e87b08cff0b3c79e411b82c60ca4201811b1acd19e6168868f0ead173e0bd85cf10e118d613a822e8c2f129c3478c24823712842948bf3023514a624d84a1085512b65f98163080d0ea633e808302fa1cf439f86f10dee085410b892d02f6011400c8a54866b2f2c7a6901a85c3013433d87cb0eee2dbc39e8e090c7e23ba026c821104e1d9200ec3d107ae02b43ec833d12ad006e03587cf003a125400d804d0752010c25786d909d2261c65e83bf010e327c240835706aa21c43bd833505c10ea6026801b003a125403587cf010a33ac1ad8357075221ca026c04d0086006c00e849500d61f3c25684af8cf623e447b887110e61cf45b787770c22207c3778f72895b2ad427481cb8e3e072a21fc1bf1f090136035801d009a2c4c3408f69019e327c3bc8617087d0136042801b003a01ac3e7804d08821b64256833b94fe0cea256c06b003a386402644418cf62cd2026c0850036007424a806b0f9e0c5c33d8ceb06ae0d542b7804d182d10fe00d86d900d600741a9cc910a42386a19dc9871f150c5e36c8f30809b1cf4422863d014a013200dc06b0f9e006c196833b00360c5c035801d0cf2043c202802b1d4e021c3408c910a42385219dc33b00d6006c256433b80360c5c55a806b003a055c64f825d021e10140cc43178036010c00e867b17f201ac00d8043087e1f3c196806b003a006c33d80430d3e0434021806b18aa12bc66e825d14b5006e00e801b00d50b863cd806b103e0c9456b80010a8228447e340478db629fc298401b810a12543e78ceb06ae0d5460b8a5b1f7229c400d8047014a3f0a040cd350b55008e5208818803b0074021806b066a020400e8043004601ac3e784e913064124266829115c2251c0248afb18660ccc395418985b62562040c01d00d61f3c1968080823314f429f88c681030074021802300d61f3c08c84e9145e0b6c043838310e60b9412e8aa9021e101404083c305c216e208cc7cf03121102024cafb06750076011808518ba0074011808500920a4457d8b270231012603587cf10e221cc3ea808502fa208c0bd835b009204944808ca4803b008c042801d02e205f200ec023010a3174011806b0f9e21cc3fa825d1f720c5c042817b02fa049409580f7003600741a9863506490c5e04287cf08f605f41ab8355182e21cc7dc8a7100360c5c0928fc280471a0c0218023010e124c03587cf1a1e21c42948829131619fa369c0cf0ebd1a7e04387cf0cfa2cd2341c023010e124c03587cf16260e0c1aa8c1710e221cc538801b008e02943ea877b17b918c63ea884a8c1f262c7c345319636) (ReplayFast.packedGroup 6 0x36b42f884cd0522260c7c2850d128e027459f403591961ea4603403380d6006402180350f962f8403580350f96006c00c88e9059e010c2048bd11c0a043419481e9095e11e45968c2500660da201ac0290032010c00d805f18aa380401a405f8132006c253801900d600a402f88e9059e010c3308663046a089401a83e919c100d616788e9094e08d40f686df044a309470282370be20a4401a81cc8053006400d806b00521f2c0688069065a1022068c06b00521f2c00c804301a2052624b84ae823701c46c040d1805219ec03587cb0032006c068832d17a10346559810c805301ac00c8043003600a441680d1156a38946a540d18032010c0358029105a389406840dd9c0211d2068c0190036111433e8ab315a900a600c801b081200a4034cab510ee2cec0458e048053006400d802900d2026433e8ab30a2a04341658bb9049a095c0a5842917f9026600d801908122f442538f8280d3055c087885b188100a60358019008636b438b8444803300a400c806b00d21f2c04c8fab01ba261c43888731042209c1cf80831c3636ac3bc8022813301ac03487cb00320264041868102fa03442e78bc50291026601480990db201ac0348317067603d63e584e8813301ac03487cb003202640418681193e314440087f502fa068406881c6813301ac03487cb04c6070c0be801b0052026407a811b00ce045400d840300d601a43e5801910e2048440d833d022608a4051844718860bf41c9800f0656071601c85330ed9070e014809901ea01ac03487cb003201ac0908bcb10810486438887315be20944008ad681eb145416881691dba1d0204cc06b00d200a44cb82d1135a21fc6b84069803600a400c806901c61b6404c808302f605f409a86d281332644253809881c701ac06ec0dd1fc6255c3fa8de481bb1c8c42081f080d3006407a8dab00d1026633c8bd91a6901a600d806909b62fcc090806b0a96086420184d5157a10ac5d08fbf05fe2d6c04c805302c6234a034c12101ea0064035801b01c601a406e850f10b5037628a840303f101a64148c1d01a2037456f887112ae01a45654121803603d428789c70d05038e00d8403003200a42538d67022a129c347840315e6271c0ae839117e60fdc071832b06ba24aa07ac029003601ac0338083150a0b44253823514e607ac43f8077181620a407a886f04ba26440e286050856226c1cb892e81eb006c041806700522a1400c821901c70b4430b8115094e08d40f588630422109c1c7832b038603d409083f50fd100a600c806b051600a43e580e317c205ec0968127049603740be424b8cf61f2c4d88a1b0ade21c439e87990c7a151a071c0e301a2049c0bc40e380da1f2c03c89b110e20b844394029851600a400c80e301060ac4638857a81c700641538dab00320a9c071828b005201ac1258cad0af50a9e00d84a7051600a400c82a705560ac60bd817d025a049c06e895113623ec437886f7056a38245ce42a78036129c145802900320a9c155c5f113060eea153c07900d613ec7d5882b0f821ed42b2886f19b61cfc39e80230d7a1bdc3ec89b505690a2e1458019054e038c0be801900d61f2c15588710cf61cf42e88efe855701ac00c82ab0cf62dbc39e86b10d7a3d0c31f863d003201ac03c8b6f0d7a00a480882af8cf601ac3e58aa111ee23bc296848b09310aae80c8fea854f00a4145806b054e0aac00d867b0f96136c2e7885f02d2282a155c01b0806136c75942a7803619ec0358c5502d23fac40d84db1da50a2e00c828b183a038c00d802909b60a2c33e854b019e3154341428b8052152c03580190432097e6d5824b84960a2c12f886512ad0a2e43888730ff220144118ad704bf1cfc35e85e6849701e403680e30cc619bc2b2886510e221cc402882312d21d9415a89b10d62090c13842198036100c10c8c0f02ba0e4408184d516ad086620184db16cd06562018d66805301ac00c8e3500521b0c0ca8723156608640bd817d024e037456589571fc5086603c856510e63f8c4388801067a29bc585402980520064035801b010233942018515094e1d9c57081f997ce048608a89c70227100c769896b1a1102066d582630aca2aca014c0190d8601ac71a80291f563d745598e6912ae19bc0b9402980323ce467284e70036129c3b3840302d21ca4769801d155a303a00ec2fd08060dca00cc019003a1b6c16680290106044c0408c7101e5044e0148083003a0b3436d801900d602045178c9f04ba045c1a9408180d63eac0bd87cb026a14c2023c71f059a126c0f5851314fe2022014c06b003a0b3400c80291fa2011a014c2cd0db6006c3478617094e044c789825717c6111c0df8d350cf2264401484e3097e0b040f682190b5d00a65f181bf04ae002c00d84a7045a07ac16082bf08de03142da89070f0a14e200ec019003601ac00e825f0052301426e8b010752143446785f1130613347c28947167d00a600e867d0032115c15385e2803b01ac00c801b003a1f2c7d581c909ba2c0424d81eb17c2143416483630e4e311c1058c0f1ddd007603580190036129c0148c051602114405284fb10563eac12787c10f6a1fe43b2872313660c8c00e83d1074e05f2014c01b094e01ac00c8029105a02040528e250459029616481eb0a263804622843f1011020609a8fab0df605ec2b2873c8053))) (q (ReplayFast.packedGroup 6 0x6403584fd10521c344b38965121e244408c857e802700640358013007204c403480a91dfe2ef403580191fd21f2c8088de717c221c470580f3104e286433d8bab0e7a30a4379804a80d30064035801300d2020c071835b02f901a600c803900d63fa40098d1d02e20d6c0e480690e363dea01cc06b00261f2c04c803901061a0424b8e1b0ade4044438887315761e643ea8615144a283475e852c8073026403580130f9600648088871007204cc5248f4d018500e603580130f9621cc43887d50132404400c8081007220fc3cc879701be05f403c810315423fcc15740df80d600640098099010200e40b880df01e60abc5b786111549040e36c8a1481e70b5c0794099807200641ad8c1d007200641ad801b00d6004c3e584db09aa10ac2948ba110e2206c201817d02f2019c091809906d103de2508ef4807301ac009801901c61a5401c40e38f96020c34084971c3615bc4388873157623dc4af86430f321fd40fb89391852314432c8e2a8073006401c854300d301ac0098c9f003204cc03580130f96006c40087f500d213d4277817b10e2048403c8825139a30a43b28c1313de221c24582f70876399c0da406980d61fd440080130f960064274813302f605e4036807901ee21c409080a7104a0a8c3818709130228aa01cc06901c61c6c42f8019003606bc7bb817102fa2e340338a0b1a9e17d425082fd14fe160c2c28a97001e331408a81c10071038e03580130032034e33d87cb10e221cc5b790050e7a20043fa86bb12721b82034c06b00261f2c00c899710e63f3440080d11caa088c0b8817d02f2049419e401d897e0992009c019002613e4098806b003a34740bd80df01a601b403489b11146255c4398871100a0132054c4f9026205ec0348fe31146255a00ec01900263f8400e8019002613e4098806b01c634740bd806d00f22df407b401d8032004c7f08019002604c45de8019002613e4098806b1fd2006c0718d1d02f60074036807901ee02a405383d5079e316c14e88270df2116c4f9401d931634c2009c01d002603762f89049099a0a444c18afb15c218144a38332818b222c0bd4013802601ac00c8081818a20143fc808101a32b5c4ab9012805319f45fc4013803200741ad8ae5003a00641ad8c1d0036136c2018019094e1d9c009802909aa10ac5d08fbf05fe0edc548800e80530234544401d803200740418b2700522bbc068401d805201ac00c801d04ba031434780d1003204cc347801b094e262c2a1817b0db60b5c0338757173e35f2068c02900d6006400e825d018a262c38d8ddd082e1d4a062c86510e6255c040c06902fa0c240bd406980f20cf44458eb6803b00640348083164e006403480290106006c040801d0ece05bc0bd817d024a04ac067817101ee00ac0088c910a7218b43158123052a324400c801b0ece004c5778cc50bee2dd43a48f4681330edc2cf4081957a05f40b884d280d301a404c8b730101026600c80690266006c253809915e6028c03587f512ae030e19e817a813301ac03484e9010301a400d84a70ece100c00c8ae101020234607811507222ab4114809881030064034801b094e1d9c201808101320bf40818369065205aa04ccae108062bec46c816b07220314061832b17421db43f9842a8103006c3b38ae101a101a600d84a70ece0064009840300d2007600d8403003a059c0b080dd022a3c1200ec01b0ece00640098403003a2f3c25f8b5a805301ac00c801b0052097404c8081010619f45fc82630f82070c43787dd075e037c0a48489042e10d41d641c38f6a1f0441f886e810301ac00c802904ba21cc0408b270aca2fe2040c06b0052097400d8019013221cc3da87c110de217c41f87dd075e037c0408067181e05840e2836103862bec200839909c507160b0885f04ba03340e1c42d029305ec44589ed0635033657d8be9192a0e643124081805201ac00c825d00360264439886f0f821ed441f87dd075e033c3e984a7010205240e381cb019a0f740e240cd8036052442f80cd0c5e07c42fc8585038507c621387210c39072e1ed81c4819b052442f84a715f603340e1c1c3001d071e12e886f0fba0ca40e2c36f05ca0eb20e1c1bb11a20cac1ac81c4819b2bec42f800b0b0a0334200836f07320c3467f87890856233c2da8bad1356241a0a5c01b094e006400781bb1e963b92066cba107b210ac12d80cc8293217c2538d6706e20dcc195876d06063d8c0b084a706e20cac6b38afb16b62fa41cc839b1ec61db208bc7e111ad026612e8c4d0cc619bc668886507be21ca014c0290cfa2acc00c80290cfa2fe400d809910be1f9c26c80dd1415034600e8a0a813319f462680188053006404c802901a204cc5c580990036045c20189c70139034600d84a70ece100c00c801300d2006c25380dd01a231ea06ec16702c2003c11682ff17423efa068c01b094e1d9c00c8013003a2f3c1168281189a11b433082328133006400d8e710a8600ca014c019005204cc5c5801b0806026404ec4d316b5026600d84a70806112c00c40298036129c3b384030032004c0148069981e05845564029803600a4019c4a718f605845794029803601ac4cd80dc8033006400d806b005200cc55a860b00d2072c3e58fab0811017e53f8c2480670064021806b0066017c3e5814880bf00cc01480190086) (q (ReplayFast.packedGroup 6 0x5be58d81690585057600980e702fd053616881151e26057412b8be3030e0b0a0a5c013005a03cc528840a829302ac1ee8738822b0b4436b8d351a7a29fc23540f3822a03cc0168149029614545f9825f09b9052e009802d022a202c5fb802d01e6043c08a81030292052c0a6816b84be0fca0a6c4dd1602135c5ad8ba10126170a0a5c013005a039c33d8b3d18ae0dc45d08b008293043c08a80f30243048408c802c82631a3c4c8889d16e90486168897c8233294400941038026040c016411581e6043c0898879109e214437d8db51ad6263a089c2d11285043e06b802c821b263c6da40f381e6004c016825d01ce043459e8f1906e50436009802d01ce3074081ca51094d03ce009802d04ba039c78c802d10f2213c55188510ede03cc1b98067020332bc00940f3805a03a600980e7183a129c07484b304ba05f403c83af07623d3419e89ed13f60be41c68887030503a660e852881af004c0418cae80d740045f1406588060bf417f806517e602ac77e402d805a100c26d84d508562e8426d842b1a0a01aa032cba117e6100c18082ff01563b4c1fb8ae10e520e441c9806510c101ae54a8012805b004c016880717ee01aa032c00f0f4e07d45ca836500c901ae20180d701d20bf4114806b09460e441c98cb106d611243b683291bae0372074c40317e63b4c5f380ab02260bfc1e1822d07ce12741b540d7802600b44038c9e805b00b420184db17e613542158ba119f22fac0748fa71b6a21e45518b9901ae0fbc2948467180a253417180dd0b7a180c06940e9805a100c26d8bf309aa10ac5d08cf90722239c56c8b9901ae0fbc2338095180a34d4295402d805a36e4201887915462e6418084a311fe23f46848930805b00b42018db5133238ca016c02d0123264c6dc402d88060244016809501a622a406e8cce81c7004c2bb8ce681bf1a044af40dd86021e2a069c535002500b620182fd04520e441c98db7089210f43b6878b076600b454640918122034c06bc40315460c0408083c281a72fcc2018ed317ce044c05582ff045a0dcc232836c81a32b1c4ff40cd915e4032065c93b110e0be2061c8b511ed0296414886a81330a1c1174091880601ae17e8c7280d3059c0208164808708b401cc49f014900ae38b8330803b17644bf87de803719842ac81f30bb5006633b85591456175c3f189568027006400d806b0026010c00e87cb007201a472486d901222f8401540919c921f2c2748987197a0efc24b8c9f100a3a1c08d8abb11ee21c4456881b14922b1c5658a5d052e0e8c132842d155501a6035801d0f96004c0218be1003a01a4009810f0036103c753868100721b64648852109b613542158ba100d61f2c2b880670bd2219c17f836c80d3004c00e80191c92010a01cc06b00721a5400e403980d600743e58013065a004c034801b007101a600e801901a601aa011c2ff03762d7a00ec0130036008c04880990be20a44034852f040600740f7406980260064021806b00d220b40a186fd0bb621c42ac873c8133004c00c804300d601a441684f90286008c3868fab0f822e6c4518ae917de269406886a7143e2fc2048c013008601ac034882d1c4a008a034c06901ba004c00c806900d6008c021801b09fa20a4386809103121b644c8802b09d21ed44b3896510ca24346f4895314ee299c44e8265096624842ff823f1cea231a048cdad0c1101a600d8013081201ac011825d00d202445178099019e38140c08329075e21bc1ba881b0b3d0266048801300d6008c12e8069145e0b6c00c852f0086006c04c84f509de2b7c437887312ae206c41280c30f82304c3b2842d034626cc19080cb0246219c008804f1596035c81e404f83a201c42a0804e819710240cb80cd0499030e035801b0032004c021802304ba01a4048852f145e0b6c04c84eb082e206c40f882518521dbc0618867029a01ac00d80190026010c011825d00d202442978a2f05b6026420b898b0b72162c3f683e31b31030e2048043019616e204cc25d15be21bc4398de912ae206c41287c114ee1d944fe89ef01321c0c38482b51fbe069449f826f015308f449140998132048c43382a3054a004411d81d11595026612e8409032e093405180cd085a026411f823d12460e3449f8269075d026659282a301d204fc56540918026010c00c80290026010c00c86fd1cd2043400d84a7002623a4204802300320b540c98153029a112c0a5406980262dcc021402b821a00aa025c7c11bd20e24609823d1e5d00e6087802b081e00e408784bd0056103c126818507222aa4114835d09ca12fc1fb402b85b212f2011c013008601ac015882d003213e40a1804b15d221c443787d90f821ed4011404b8026010c035802b105a006427c8143088a043c00d840f15d20cb456f802906ea1f043da83c314b20c0417f89f90096262c7e08c910b7214e42b98689077a1762025c70d17de39cc4a5402b80261114087801b081e010c035802b09b6135455e842b17423efc17f8867076e0fdc288846f1b5a1b644c88c9109d2383c2d6402b8026043c00d802b10b6271c505886701220bfc823832b125500e62f48f0310cd00ae035801300862b7c00c8445021e006c20784fd09d236b4414870d1bd2255c4e38a67143e12f4015803905b23424648896712ca30e445f89110c0e0ad201cc0130086) (ReplayFast.packedGroup 6 0x3c5c13e86e880d700ac0678c1d059a044467d81e900d62c6c090820b1d8a14a2035c02b019e2d72023c2cd0056102c035884f0a2a263438f8be7180e33ec06b80470306045405e87570156229434280311dd62392035c06b01ae034c5f984a101d2061406e40e997e61284205816910a22c6c09085f703d207b4655855281bb004c06984eb00d6097401580cf01d203741f681c70bf61c1c63241c78d0e07d206ec0dd037b22c4383896681bb00ac06780130d661b14300825d076205dc183812f13a626c42d282f50aee0372074c01300d6097401580cf106a03a43438d4081d320bc41a806b01ae034c5f981bd094210b4166802b019e071c33488b101d211fc0bb812f03c62b5c3e28eb483c727640f1850481d3004c01582cd00d6035c0698bf3085a12840de81c70d8a1acc417883504ba033c0748765069a27bc1d885a50a4e0be20e3c0130d8a1acc417883504ba28ac56b888301d211fc7d0893a81d3004c44187c50d8a1acc12e80cf1d22198460a8c450f06028c0e782f510b205da069c06b01ae034c03390230026034c03580d70a5212842598bc30982071c0ff83ed01d107fe009806b01ae2f0c20586b30d8a07fc29e87070bb6174c2a485771e2a0d320ffc0130d8a1acc03c806d0056033c366860108a626c41288129002602dc79b837f03f33ab42eb41c7802601ac06b84a1178601b412e802b019e20d46a0806b01ae12845e1882f00f201b412e802b019e070c00986690d8a1acc03580d709422f0c23c825d0056033c74887c50ac60d342d241c380261b14359882f106a1b340ae85a481a701ac06b840b0056034c0e1816910a202f20e1c40b01a601ac06b8d67038e0974166802b019e05dc1838123025e02f4551876f1ec602ec16184070dda34d40e78607038614140facc210025070e009802b019e1acc0e141c7859a00ac40d80bd14fe00ba05ecbe7059a2fa405e8a7f1e25034e009806b04ba035c205802b019e14a425082591786071c1f684c101a605dc5e182cd024616ac20386ed1a6a073c3038c6509ee14144d341c780d6035c2508bc30a52102c01580cf0982034c00980d70a52128426086c50d662f0c12c840b059a00ac0678177060e048c09785490b56101c55186ed039e1dbc0e1c2bb1d5a174c1a680dd8d2e30fa069c81b0a9205da035c02b022233ec055806b09b22fca035c32908162f9c1fb8aa3076a02540698e6101b900ae015806b024f004c0e1834b058e200c70581c680d701ac09381f380261b0407281f182fa05e4036807903e507be10b82151a5619142b441cb80722c02093c01303de072c25382c900d600ac39181f102fa05e4656806700f2048c0938b9f13623b5c69e81f30d5a1afc35c860109ba198c681850c83e7004c39f873b0cc619bc2b081ff0b4507c600984a701aa03840738951035e1cfc39d86610cc619bc15a86f1132a0f1a0e5c01303de0b24035802b0cf6072c03c8bed16de1cf435686b9035e039c0bc8cad0246362c15a86f709ba0d8a0f7c06b0056020c33e81cb802605f407381c9882238fa0d7c411061501ae0d7806b0056013600980e5002605e40e1817d024e04b440187f700f20cf44d8804d038f255c43841c5838a004a0d7c2cd035e25f4009806b0056071640381c380260d2c43982c712ad0706009882d19d906be035802b035e004c07287cb02fa05e403c887310e2200c53741af835e01ac3e581b503822c0424d81eb02410706009856d183906d66248012835f01ac3e58be10055065e19e8a068313035c57341878026039460e406b80d6239c57380d70225040e16686dd0eb101ae009802b00d6063c4c98ae7020632ba0b8c9930d1e3d62081c99301062a147ac406b80d6035c0b8898d020629fc7ac41038026035c01589e902050616033902283071c7c168852904b232ec1609001043e3e2a081c01301ae039c015818100ce01b403c80c308f229cc8008a7f1f15030e12e81030bfe19a440a87b90185060600980e716b905c6009806b01ae039c015810f13d22c6c1688171024214a42508ec504360b4a0b8c1ed2055043e00980e7026a20ec3108b5d00da01e4081c01304ba0ebc61083790d660df2035c41100d6043c0818013005632240bc8067026a326c10d416b87aa0f5c1c08fd482bb004c29285231879053600983231366355a0a4c0130b2a165c4d3412196360b4404f8c0f2045043e00980e5020701ac16884110056040c597810f00ce303c04a8d35183e31c404f410f9d860dc2081c2d109a614a40818135045a07ac53f8b8b0469040e29482d11636311c60785e480d7004c0158c1d01aa0384072810309d601aa081c0130106125c06f8681042a085c1a5872302f625444d8813513ae272c50d8ae71c5226340dc87d7083a0ab2079c98d15cd01ae00980e5059a1a0424b80831eaa2c6c10a817b039e1fba016cad7144a276452b81e7083a117c47a402b81e6102c0878103005a00ac035811902d604840a4814b89ba2fca0a4c2c91602135c0f585b68243004c205880b01ce3c640a4406b805603cc205810f024100ae009802d01ce00ac00b817c8057004c01680f30816043c081880b01ce00ac5f9842d029601ac36583f10bf61e3a035c2d10c2e1a3c0de8f13041201aa015c013021e0b4401680f30816040c0a5868f0c2e0534365815d0056))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc50587990f2e10b42b38ff30ed106d63e581b489c705e40928f6c89bf3d9401544cd8cf60cca261c89d16f112d626d8b1f085500f601e8219029912be0728c04895b02844378873103a05ec4458a3a8947039c07284d28943060c60242a5853e0a9425a823b071a0eba24ec6990c190876252821d1ab512660f68c268917264c23bc40b17b50d7e0b0835e88eb0584034800e808b0114227426d847609b2236c81f0406175a235c38106320ab2065c88b13da27ec1c68761121e032a232c0411e1d005e00b8100822f09740888c7f07461d141d7834d022e410222dc25f1e89115e164820b058a311c76c4455888e1cf447b88f30e7e1bd43e386110c75113e33e821487c7298430088b111ee0f8c479443f975610fc3388a2b043e2d1221fc73d0e7e1bcc21f444b887206e2217c727037610ba224d007038e0fec7059008887710ec39e4435888210d40e383fb14924022220c4470e1e1102223c21f0ccd110639e873f0dde1bd421fc25f145510f60b485aa88771cfc12f8172886b21cc43787bf1491109e2018b1088372eac37f8b65080210661d6821f1455100680a8400882f05e480a888b08030fec439886f0f7e400a1fdc1c7030a2b5a1fcc7c719190fd67d6821687a70de41d741a789fe26cc10b821503a2074c1918ba707a606ac0d3837907f90fc64288f0c87df039458943ed83da33821f4c8e71b690f9e2058ce287c71dc444b406588062c24032836c8797060c13883af021e12dc3528282857307b45b24099808e264c01582b9023a2b9a035c99305a2129c3478cb915e62da401780bb00d611bc5f98cb1089e0824470406b85a202645c183cb00d50ae60238c3685130b3415c84a720020a24104401393d2004a0afc15f00250f76329801287b7229c0094017802e004a1eccac900250f3e61d8012877b2bf400943bb9386004a01ec03d002500960128012876f1e0c00943b596f6004a1d6c8dd00250ea64948012874f2754009439f962a004a1cdc9af00250e664dc8012872f2e1c00943938d3a004a1c7ce4100250e2622a801285530aa4009422b8456004a163c2c700250e06366801286fb1a34009436f8d22004a08ec11d00250d9620c8012865f0cbc009436399da004a031c06300250d867f8801284db09b4009435b9e6e004a1acccef00250d4e6f08012869b3fdc00942938526004a1a5ce6f00250cee7278012866b3684009433397da004a193c57d00250c862b6801286373284009431787f6004a186cd8300250c2e38e80128613350c00943079aae004a013c02700250c0e616801285ef34b400942f59a82004a176cd6f00250b962c4801285c72a3c009411f823e004a170c77d00250aee375801285632a0c00942af8a9e004a156cc3f00250aae6308012854f30c4009429787da004a14acc8900250a462ce801281cb039400940e781ce004a145c59900250a1e2c7801285031654009427d8b36004a134c6c700250996362801284c7148c009425f8d72004a12dc5930025092e2c880128487165c00942358aea004a114c6b50025088e3598012843f1ab400940db81b6004a06cc0d9002508662bc801281ab035400942118a4a004a101c577002503b6076801281d703ac00940e181c2004a0ffc527002503be077801283f31afc00941ed8d82004a0f1c8110025071e4018012832f1fec00941898ffe004a0c2c7f70025060e405801283031684009414d8b46004a094c5a5002504562d4801282231b2c009410f8b4e004a074caf70025037654d80128193203400940a1900e004a023c0130056011c08e80a111ce2b9a061c7010d4e259204cc2d1174207ac04c88a5012a34d416240a1802600ac023811d0822030c07980130056033c60e811d09f60284644806704360bf425083728187032406180d3931a2eea064c013008e00ac08e8f0e8187011c061802b019e02840bc84f709e204a40648196818700ac0678047018602860098c1d0d9632240bc806d00f204a47b689b1014209c44f08d57106a22bc73c89610e02244c12a40c389ee13c401580cf018604bc09480c9140e004c4f186cb1596149c01e40c9802600ac4438129025e13c436580cf1fea09c40d6895113c231bc12a40c38056033c0ba409988220dc202fc01300f201b402f86cb07da3fd413880990c4230843fd8f530e020374064867519b1026600986cb106a20bc3b289b10af2090c2d185610ac63a42035c4111da62fa4250839115e5017e00986cb01061a0443a8ca302ea04bc0948eed1a81011e015804711ce3d9436e82cd00be1d5c342824680bf1c6412340478056033c023806b131a034c04c8067010601b403c805f19f6030c23c902280bf0b3402f81e91b8d034e0c48d3080bf0b340c1805e813300ac0678c1d030233ec04681e9013101ae166802b019e3074035806701a6086c53f8a8681a701ac02380130056033c069883b09f60fb407485fd1f4503a6009802b019e01b441d81350c42034c0fa83ed183a043c67d82cd01d211e402f40e980261fec27d883b026a188403683d701ba19d44428e6711e61ee4459814c81bb004c32a81f881a7004c27d883b026a1884362865501a6004c36286b3101a1fec49b8c6312c1034e41d80130b4a155c2eb4099859a29fc04c406b8056033c0238c1d00d6043c0bb812314fe02f658d82cd1816) (ReplayFast.packedGroup 6 0x314078800a818b001c04184a70016039c062899308162b945ed40c58106002c07380070102262c08b8c4a8107035c005404181aa108c50389f909c20ef2005c041010a2c9c003800b020e3e2404183670081020e00584648083002c0038411018a020c66f80411b720e9c4c7412988220dcc1808cce8107001c04184a70016264c3478129078e049a094c00b000e264c04184a70d1e2da445680c509fa1c34003899308222b6440d89668107020c59380c4824f001c4c98fa481cb044464b40c58016001c2088b81000e0314253800b082201044288af3072205841af859f174212fc28d40c5800e002c2088b81000e002c0c68a2280170314072800b001f0d94602400b818a12bc09382ed018a039400580070252003c0e28c04801f129c2018c7b02ce05840078c0f05fe2b6c1b44129818a12bc1ee8127818a03940058007131604a459980070016262c06280e5024e04a62538c4a824f020c62e80c501ca002c003885f0e36262c0938afb14f6301a093c0e509b1031667580c481e704a42e0856a818b34740058c1d15ca00ca04ec9251316214c38d897712910126347898b1972242c0244033800e00ca049ca59185227e4609838b03a608ec14e400b80161bfc1858b6503da3012005c00b010a33ac07084ad0641002e04984af000e024c4c88c1d0d1e002c36e82d70eb9002e0be8007183a024c0208067094e1a3c4c8840315e604c45ec8b5b06e22da400581cd08520cac470865d046501a600384a700d203ca049c0a1013a21cc00380c5094e0354049804108062bcc1c880f3164e0584093830105fa1ca42cf84a30c49049e2018adb06d503ce2018067067a0dcc1b8895706020cac73540c581c20284041887310de20740628956813b024c0208007183a1a3c16b8b3d150e100c04e40938142039408883d9052a243c488817900f2349c0874023980e23348008220800f008c00380f301262dbc01140f399d6001e07980070a1e00aa066ce7312ca31944b3890f03560332079c0f3000e020c042802b024e0474067812b004601e40bc8d8b16de097c10f82b50c66091a093c0850256008c33d8127039104b60f482c9184a2c0c13a86231dae0afa095c12b01ce33ac09580e702fa04cc093840b01e632a4095800700560474011867b010604b439e4133824e102c0798cd2825b1bb437d843c825704ac07280f3180904ae67581271632008c33d800701e632a45f58c5519a503ce266802280bf09741d88d3b05ce2cdc69487148047017c01180f1810a040202fc0f301ca301400380f301ca049c078805f004602146388125859a263438f8b55197e1d64800864f0c9a1b9c69140f399d6008a078c05f004612543e8808509f60a540788135107618841eb831506220c4c07980d501c226c44a88c05060e399c1868223056903ce0428b5c81e3001c011808500be0a54166812716360494070812b183e03c4079820b14fe302c72f827f0f4104ae24a87d1010a001c3408d79182e04b46c589d7042a370c0f34125824e001c011808500be0a541668c1d183e03c416980f396360b341628ec5057e14642318a7f0c0a2d1c13c8c0a81e31a2c0df8095045d034e166868b037e02547a8406d9a6a34f202fc023092a1f440428007024e01b44c68ceb02f6017c06a80e1157e3042036c023024e011c7d2805f892a1f440428ceb02f6038409783bd00d9011e58c8bda8047001c0938046800f001c2818007024e008c5b78d1d01ce06ba011c0070046039c68e4023824e001c02080f2800f017c0708023010a001c0bd8a53113e024e13e8e12800f024c0038023010a017c0728127164e032e4c68d308127008c24a87d1010a017c07380e1182e04ac445806d93ea27b41ab8fcb086e1cca011c12700be039c58c80e5000e008c11684d909362e841d98b3880473954003812700be039c0728c050046001c02f80d501c20394099870d00da13f450282a31cf2024c4a889b11df62784183841f0d36094a049c70d026615040ef81490ba901b627e842111660a8c5c88963122228c202fcceb024e017c4aa8e5500be049c036405f899a017a034c0a315e5017e003812700be01a44c68ae51a6101a65728007024e102c02f8851004609740be817900f2048c09283b1075e0dd40658be90b3e12cc5d0851a8047214416b840b045a126c5d083b30b3e11d403480930045017e20b8ceb024e017c036cae511ce11da02fc12701a603c427e813300be01b40ba405f80be05d2078c12708162144078406d88fe04440368079095503c60938878800f307407380e5000e0f746024007983a039c0728c05183a049c0738b190106001c4c68b2717b5001e27e84970d02020c003821702661c3407882a2800f125c07280e101aa1a04041821707fe08540e88951000e272c50b8793052209f45ac8d2a82c708a45154127836a0c84675812702c6086c0da81011809058e10d820d00561f2c033808301ba21c42018cfb10360ca40b180f71da5086e0be821b082f07b45b7421b810608340da82d104361c7c4c386e48437083408c81b501ea136c10d420d836a1f2c10684a110e508360be84ef0cd219d43e5807910e2206c20b811900da138c0bc8543171a0ad40928a0b045208fc216820d04dd13be03c84170f9621c440d8c9f030a071c08c81b50f96138c2a18b8d14ba)) (q (ReplayFast.packedGroup 6 0x104c6aa8d4b1b7a019c24a87d10d0231446bc82970d263eb40cb830c8093001c0178157080a044455a80491aaa066404a80cf1a0234d4029817f057d01260038405005e01246de402f871e00ba021c0071da100be00384fd00d2104c017810b05b20acc1e4812300ce010c72983e11a9a23a4051870d107612543e8862107ae0c54189835307320d5c73382f08087001c01782d900d2042c1e4841309fa125c34080430a3a016c386883b01be31941318265019a0faa02dc0070d02125c03382d91aa2093404b87d1045a016610a835511ee073c6454043800e1a0424b802f05b201a408583c900ce0acc09184fd00d612f4433870d0fa2004406f83ff11f620bc41a856f0a820a8c7338f28805f001c034841309fa010c16d83e11a9a20ec3868077010a032447d8479092a23a469c83c902da00bc680868b00b6016407b81cd1659021627e883b0e1a044414b8e8318c901de003806900860b6c20987d111d234e41e48d0100b60f041b64043800e01a420984fd092e01e43dc87d1008601dc43c881b109216344218d9b060201041e18a290982139400684250672215a041c7b90d02044414b8941061a08c447581d30e163a32021c0070d023a1c088829700861c3475283071d1e26c4489861a80f31a040888dc5002e23e447b89a7110e22bc0cb8307174e06443a281490d5101de003806910a239da034c0690f9601347d5806b800e0b640858405001d01a600380a100920b6c02e8d4d14b6103a02ec7cb009b028405240498f96044405084971eba3a740c8404384620c340ed85048083001c08880cf1a0200ec64b403380a63cd2015c007019e340401d82f4802f12146bc400f800e056c0cc400b800e056c69c40078082002c003800f00ba00e400b400f8066003c01580e7195a0e7c0788007021900ce03b800f805603c40038041094e002c02e82c90056039c0078039085e05f403382370cc20124580400f806600ac073800f0086097c10f804d0dee0ad40be817900f2362a026c00f0086087c12f80330056039c0be817900f2362c56082b4808700ac07381f1001d00ce005804100ba14040348017960200ac00b800e805700ac020800b000e00cc0268042806700ac0268c05006600ac042800f03f205f439d80e10dee1bc40bd8647009100ce01980410016001c021806b0056001c8198077131e36e203bc3a7001d01ae020800b00661404116806980160104164800703d6127c3ce4033809a00ae019800b0056033c65680070082129c005802b00ba33ec0468165025901760f9800e8067001c02084a7001600ac02e8515006617bc67d4033852a003c0f6805d0806001c0198cdf008201a44398871038e13145244033808200ca02ec0070082129c005802b00ba2bcc07f8077025101760038041094e002c015805d02d201ac67d808d025901ae020810700d601de033829480db196c812406b800e0104253842680bb001c02084a7001600ac02e819519f501761f6800e8083035c02040498666003a020c187180a0f74007402383f23012007c023010a04040074023800e008c347800b05a2003c01584a7023a00bc020871f00ee2d04104900080830264020800b00460b4400384a70d1e003c015811d0c2e3c4c09581c11636048462381eb14c90106007800b00460b44003868f0056129c017811d05120e7c05e402381ae003e00580070092003c4c98023015605c409780d3180a34d433c86ab00ba0bbc035806d01c2035441d84fb026a30241eb804113620c544898307127d01b60978451045901ae055800b025e008c60f806b00910176005800701561a3c168812f001e264c0698637183e020c0b8850d09922bd4036884700ba1542055c007001e002c0998c368047001c007800b00460b44347812f183e034c0418d3517e616ac16080ab04b23752097c04d0091026e4f1803d008f07fc1318b62804704cc602800f0266008c0038993008e012404d81608047002c166800713261c7c42785150045026e07080d509260214003865702f604bc1de89b112a227b44e5809b024e04c41c182fb054e2132098c7bd0f9204c4732876482c32c4c024413387de0122098c7bd0f920cd2093c2650446180204dc66b03dd003e024800b000e003c168868f024e013460f8083078a04c2035c00700160b443478083010a2d740bb8b1b013e048c0358ec50a1a0c7c28c87ab1cbe3114237809b037e015c67b41318072134c215412b800e002c1688f3a824f001c007868f00160b44024804d183e020c5f9806b0156253c72f4083894a3492035c0070d1e002c168806d080e06fc12c8adc809b021414a400f8092061c00740498016001c015808305a2129c30b8cfb0092264c0b8804d031e321443d404d8016020c0038049005601ac0934049801600ac041800705a2185c67d804d0092041e050887300d20a5204cc00b0131020e00584de8093002c168800712f9002e00580e71a3a002c07880488103213c4bc89271c02313a024c0490016039c040825d03f20bb41d7810f127e1a8c25c82828103001c086800b01e2020c00384a70102041c00383f2820f0204024800b030607e417680dd10de1f043da8e39107d012600580e71a3a002c0788048818b060c5914049800e020c34780c5094e041c02480818102002a083c9910939031600580e71a3a) (q (ReplayFast.packedGroup 6 0x192203cc0db07a5014609c85d8808b0e4c028806d00de0112036ca47137e0212029c06d002209740a481f9015e121c23d893f00a6198c3378fa080a701b4057848708f6004412e814903f201e405a8c2716ca06541a08253127e244c5d38a61128203841c480530ae1094e008825d0f7a1f24767893e815f01e405a806d029207e40088c2716ca06540a7825d19a224fc48780af03f6066437b8b5283f709741c9805f01b63caa0ccc06700e60c9c1d7811506f203a2057c01104ba05240fc893f121e3344036839300f202d46138b65032a13ec3de87c915ae02bc39a86631bc502be3e487bd15ae287c37b895b02ba330c0c080af0b01038600881f904ba12544a0888301c1065606b80d302ce065403e812e829301e40368011029202d402680bf09f612543e88e671b860ea40708223134228ac51a87110fad055602b82ae829301e4099806d002213f405a804d017e12543e883a91cce370c07086ab044628ac3eb86ed0eaa198447b8e9111662cdc0a4881681c31f446e18e670022097449f8941134e243c4888c59153a0c447c78a93106e156c3d140bf8266264c699404d8266034c0528851009a003c03e812900aa015c2cf8cfd0fe217ca05ac011088601b2041c3af021e02d480540798022044405f8083033201e205fc01104ba03bc08880e10106053c09a8b1b017e34a41388e85166e043c74e8e20817f034c428800f00b617d405f80268107044400880ef00da097427e8ab718fe01e41d1827307262cdc08a810f12820b8430c858113ba287450f870b139228fc3eb8d21036d01e6088801101de09741d7810f1d3a0d34489828280db01b403c80d50106041e07b8106810700440fd806d00f20354041406d80da07e4008807902aa0666613801282ab06641f34079871e01b6008825d00f204d4036824d020e093c07b4107829e0134045819a80db01e40a78b1b026a004407080f7020e016c013808b017602fc68b82bf00da2ca2070c01104ba093c0cc407980f204cc12980f7009a022c07d812901c203c2026c04d00b605540944253802201e40fd824d8266020e07c800f03ba022c094407980220974077811118fe01e413983a317be2cdc087894116b21dfc00f86b680f30664245807902a203fc0ee40798022097424b808300f106660888011012303bc1e5402b82160662008c01103e60f7401580111326010a017c12d02da03ec026402b805e00440158090800f001c5dc4247800e19fa084c007021108ce0038b508463001c5a5422b800e0ee2110c00707c1086e0038430828f001c0a3420d800e1f6a0eec00703b9082e00385b28413001c68041f3800e11120f8c0070f1907be003832c83bf001c22c41cf800e1c920e6c0071351072600388b6838b001c70b41c1800e18220d7c0071e6506760038ecc8337001c7af4199800e3aa20cbc0071d9106560038bfa8327001c2ee4191800e1d2a0c7c0071425061e0038ac482ff001c722417d800e0efa0bdc007145905e60038df682ef001c25e4175800e3a6a0b8c0071d4d05b60038d5082d3001c6a64167800e35d20b2c0071aa905860038dbc82b7001c69c4159800e352a0aac00702a9054e003815282af001c5da4151800e0b6a0a7c00702b105160038150826b001c55a4133800e0b62044c007011104160038104825f001c133410b800e042a096c007081d04ae00384048117001c0454129800e31a2090c007197904760038b16821b001c1674107800e2cea080c00717a103fe00388e881f7001c12640f9800e102207bc007082903c6003819881cf001c43340e1800e053a06bc00705a9035600382ca81a7001c20640cd800e2d0a064c007082502f600388e28157001c55340a5800e056a04cc00702ad023e0038bb6811b001c5f24085800e051203ec00701f101de0038aea80e3001c0474069800e064a02dc00703350136003819c8083001c554402b8056028400880410456001c0158ab51a95012e003824d072210141fb835d155101060038ab5080a003c59180488057001c01582d900d620a460c800710521c34008844509fa0284020824d0146259c7c0896510d2255c6f4891112261ed44f18a6704a60a840e98fb28083001c08584050326219c17f8adb208d00ae00380a1164600ac4148041009a012c02d80a30499017603e80711595016e003847901422c8c202804b06e20dcc05183291845010600388290e1a0444008844509fa02847ae89411d4a21a46f487b50f8229743b28d2104e603ac4d880711d5d00ae003802b01422c8c45b8067049a028c020800700221114244811101423a747ae893f1282244c5788a2114c216040c0821100a7098c44a404b800e1f043da8011088a122423e811109fa0284025870b00a62bc4489893e80a729ac3b288c71ff9012e3da84fd1e9e012a020c0070222004422280a11d3a3d7449f8305122635ec33589dd056a06046f4821112d221a2015c01101422c8c0248829000e1c3408884fd00221114020802b1176259a024c0071a0203ec1268a8880231334008402f8142093a008c007005e2ad4024810b00a613ec0da841305660f246a58dbd024605440ac8067092a1f4434080111076037c1eb862106220c4c1ab8ee11cce0bec18489e70e022622029c007009200bc0ab806b00ba0aca024c007009204440178ab51fce) (ReplayFast.packedGroup 6 0x51c067820504e500ee5198002804f03c402d8c03004d000e0088053022a000c008805301ee037c27d80e302be3014083883b0df636b407f867b037a10cc73c89a50e6a0eb40b488b3043e27d453c812712421d841a9803b040d049e41d812682d3106439a410781aa041a0afc41701c5056e0f68b4e81c7004402980e282a704d4008897c8293126c580412786ee2b441e881410645014e001882b00a6049c098c3b503e5049e001882b076a0044602801101be014c24c808481bf004406f8127022b263c08a412781be03dc00886731caa239a08ac0f70ce5038e07b8e9481bf000c41583b500a2000c41583b501bd03860a8816881bf037c02981f281bf000c06f870b0e0a3eac07082c70f821ed44ab876514562bc413481a5047a09ba070cfab058e255c515830500ba036413640df8932004402989910006037c23c818b115a2c8206fc0031056141c0058f2d01223eac00180530f221f0412782c707f630a4533805d15960684743820f0cd6074c4634091826e3a8a029cfe70005002e09e8fdc800b001430d4003802203e4001800b00a632a406f809917e6038407f808f021a02441128407146e18d2070c0031b5a014a06fc09101be035c03e40df800600a402940b590363302048c00307da014e1f3800b8016014c06a807c80d300445d383e280a7000c37f841b1a220702005c00b073e000c0f68091001500763a38236801700446028011003a000c00581f305be056c0bb81530411002e005805180223012005c417000700441f4800b073e000a025c21900a1000e0058011030603e4052824d01de0ec41d7886501ba21bc3ba83751036208c10d859f1742012c4c880850eca27bc12680ef03060ebc1d8851b0966402c041800304761aac17c826b034605f2025c119001700441f480110016007626d804a8017002c0088069105207cc029870d09d2259c4b28c05003a11f424487b50f8202d44638a631402247451340b58f6a1f04414870d03aa019411e82a080cb14f46098c290406174a00ec70d1052259c4b2870d10523a9400e886900ca02d429f85d30bb608d4121825b027e2be413940b5830a071c414870d1d4a0fec513805d14c60c144638a2b083a108405a40659a1e22ec02e83fa803b1c3441487c10f6a0194182801d027e01dc743821503aa246a03bc6390ab21f7c2e94069932203e40528049039203ec26a894907222af45d0859f07ee1ca42378ae28017004426d8011180a002c008804b0e1a014c07c8ea501be054407f870d10523a9406f87cb002206f45e6896712ca21a445981c7030a29646148a7500d2248415a841f047a09a418b899f04dd01a611f87eb00ee033c03440df8f9620a424b868111ee22bc743811b10d22b2c1fd400b81f2093400580af026a125c80a87cb0d02327c6e2818507f6286454c8291051631dc0ae40bb8376083205ac235047e1c341508bb10a7e174a032c55d00ba174c1018956809702645f9804b00c902be0a8822080a7004402983e8810b04d44be405380a613ac27e839f026a03e4007816f03ba02ec07d405389d603e40c384fd026a012c11580068023014c1d380108077048c1714011815e0214111811104ca004401d84fb00a620ec12e839300f230241278951056a1c1c29e81bd0bb6050c61b40af810a088c0888265002200ec27d805310760974127820b037a0ad405780b5110e24ec48780df17be033c1408bef035d037e17982270f7230a205ac1270446099401d84fb00a620ec008825d1f422e9c49d896106ee038c54e40af82221aac01d84fb00a620ec23f88b312c2259c49a8a7d0cc223ca042c011007613ec029883b04ba0214057839300f224fc4a0890f1226302419d89b11e4e057c446813114120d42057c08500a6004401d84fb1076097420e847b06220e4c03c893f12823024615890f1222254456589b10246297409881d906a2021c0cc82eb0bf606f444a408580a600ec27d801104ba02d40578084816b004412e893f12222504029803b09f620ec20e80b5019e03bc127820b035e3c8c442870d18c902d6008825d007601e4029883b07620c6c08a81ff04c60be44f389891926050431040af934e0c343838e78810b093c105404f821a04bc038825703be2db4161403b80a60e9c02980b501a600ec0a88171010a04a4088804f13261a3c3ca875b05763c1c313809900b604bc05d821d16e902160a98174809f02bc3e88495016a034c01d8171019e0544008805304ba34ec027809902ea016c094806707620ba40878e8306aa370c235404f80a6004412e84fd0e1a043c73c8e671b860ab201dc0b5015e014c2498085010e04cc01d8c3709fa1c340fe8f81009e1aac1328223068e28ac3308aaf07122dfc7908ad6809f004412e84fd072607f4029870d127e2444489804f019e036c5d98c80809f07d4158813f0632013a01dc0af010a04cc0438493016a034c008805304ba1a043e880df013203c40cd80cf0076361468781f50446049c0e189b11d220dfc07140df80a6124c06f87d10d02004412e84fd0e1a23ec6bc882f106a3a44111830c816b004422180af8022139c099807d81f205dc03e812901f6054c02d408582220044077805304ba36cc55b827104e62f7c1d78e9d128212dc058861905d639941c689f9147e15142118a031b920d2c38381db0cda)))) (q (q (ReplayFast.packedGroup 6 0x1fe0f18d3a80db11ec2438d1100da07ca03bc1e307762b5a036c7c90f7a0d0c71383d080d7013c00880170006011400086fb0096344426e802703e62f244b28c0900da01ac03b807f0f3e0f441eb835106ee02b4793407f918e298c53483bb0086045451340778a7a198c2e98567050e1cd2035c7c90f7a01dc39a825f043e37f429e85d300d6096c1c9406d8002012c001804f0022005c02286fb1a2213740138c09179207cc14c845d117a04ec1e8837b00da21f41a8406d8f9201b456b8f25069d013e02283ed0001009e02280010df63444008803b044a009c0698bf3009d01de337807680db1ef43e4807300fe1574035c5db0ba604ec1018bdc80d31f243de8bdc80af14f4331856e8097012c27d8001002e00441cf82308097000402286fb002e34440f940458076005c0a9403b8002005c008803b008a0714025883b0461012e02b803b00021c3427e8069009625942238c4d0cde18042298e5d00d2000401d8447189a19bc30089db09fa2f24022870d18360a8409f902880d300ec636800080af0ae401d4045831a00ee000870d09fa005c0018011132200ec0f98151004e1e5407186ab0dba2c3c41d814301de18cc2d883d504e202c41bd823f04e630244b28da31d3d00ee00880171322000438684fd0006009c0718143173620ec1c383d507ae259c4b280c3097607543f09021124228f45314027800640cc000c03b002e009c0f98001002201140a7810d00a61cec39f86ed0dee1bc4330866f140626244ef89c500aa0894762809f063e04bc3dd405581de09cc1388bbf07560ddc1bc825480a704340a786ab03da0894700805904ee03f2022c03b09f6005c01381f30002000c00886ff008a20c441b8c4d0e76198c337821f056a280c4c489a102ba30a453a8a5714c6078c3e482eb1b963aec44980531661011600086ff007613ec0018017004e07cc0088b6504be087c4b38965189a198c5158a7914d240841e8837719e500ee0018017004e07cc00880c500a9009e00080170006004424980870cfa009c27d818d0bd61cf411986f70de2085c1c4873f04be07b40b98b7f06ae1ef47fc8044804f005c00880270076015606988511981009e0088026808b19f4249804506220c4c1a2833f089e085c63e81a90e5a06ac1e680db075501161e883d706f201141d2834f00f601bc036403b8002060c001867d08763ffa013cc050932000600b80030022264404284fd0002009c2498087018a02fc118830501de07f4021803b006e07640b186a0807703bc02180030f921ef401d8ad70e0a28aa021c37b03120eba01dc0030122002c01d8b8512c900ee3de87c901de1fac48d8af90049009e4c881510d1e2a2a000c011002e02144c88003008607cc3e78493010e21c47d5881b103a208c052806b02560d5c1aa83db061e1d9464a859f13de131c28d8451064a00040e88fcf05f5005e0018495002e015c27d80270df620ec33d87d111ee22cc45788b1007623e460483ad0e6a087c03482b5091e222403f82ab00a304ec4a8403b80760142013c0270076035402b8011029e025411280550dda027c1628ec5057e04bc28c815708c63e5a02ac055004e00ec06a809502fe000c3e880170cf6053c24a809701e223e41d68735043e01a4173848f1112019c549832703120ec2078c0030fa212546e1409780061f4400b867b092a35e204ac0030fa2005c33d803b092a021c5a78c510e7a097c10f86f716fe0d5a034c00300ae125400880690c760ddc0f1903a80af009c00b801100aa034c02b803b044a065403ac14b009f043404c8407146e013c31a808e80af005c643803b004e035400b805501a619ec04c885100b6066c02b854d0e790156001803b06c22c8a01dc417002d009e72a801780061254008801702661b74013803b11ce250c0818cbf024230143e880870dda34d458d8d0f0c0e188c02a84fb107623dc4578c09134a0fe41cb891b0276330a02ac09901a603c402d819b020a01540a5808d031d0166117808d025d013608c806a804f004400b86dd02660134473875d0eb2192c3978011002e013447380270a3a000c69880591601013600188ed004f004400b86dd0266009c01d88e71ae6013201dc003004e00ce3e880dc804f0044602801780061254008803b0fa2005c08980870d02009c6288d79034a068c10a8bd70706370c47c81e70efe2742013c113026a0264069805b01e2009c04a8c03041234d4019401780061f4401d84950022005c04b80ef01ea045403a814710761c34093414782a2239c6cf407580061f440778115092a03d46e18011010e1a0403a86a118d623e4114863a812f004401d88e7008501663e88495012e021c3408058802f000c3e880110076239c24a80d3002e03bc1f8870d01ea045476f812781de13f44bd411583c60bac56683b681eb19d413485df11f1005e01d80d309fa000c3e8801111ce12540578ad917b6021c340881b0e1a0ffc00b8ea512ca085c75f891e80eb074c03a40e381a619ca01dc03b1fce03d408c800f8256026409a8b1b02da003c0b28155041100ee00187cd1fce21c452d8829030604ac05786810075037e0d1889680a7107c490403b80061f3424a88f70076257455c84fd002210041ed89c112d22974067806f00a6051c11482691561033e5218491112d014e033806f0392) (q (ReplayFast.packedGroup 6 0x2a2005c0010006207c08880a113162bbc00886ed1afa181c0058025009621ca012c23b0272017c102829e8017209408880a10016250449f88730f1e223420f802c8017207c41680a1103611e4244847d001621ca008c00115de000c416898b1036000408880a1128224fc440890d16ea30cc2858abc801700040508de918f22dd460988cf16c1000e000800b0006001609a8aef0661000e000800b1316004438d800302a2133a001c0010016009400881d70e36015c00d80ef000a262c021804100062bbc3a986ab161e18cc350404181de124c27c804304ba044463f8bdf060634a41c98e8504e60bac50481a519860ff409e80e515960cec56b88c108c10046000800b004a015c00d80ef000a262c00881510d1e1e54034875b0d5609746be8607008213e4138823b04e60e4c1818c091725010600080250016262c7ce40118002002c0128057003603bc002898b0926038c04381430022010c02084ff0f92123200dc0011316006a035c00100cb034c66f40578002032466f402580160094098404f800204ac052885f0b3e015c2fa404189f2354a012c3b5000201041b1800b1316013c577897512e225cc5bb8024809f0004020800506c6002c4c5804f004a2c7423184b5095225b4261402580020092027c00b15dd010600283630016010458e800115de262c0278d7d1136293c5bc404f80022bbc4c584b5124a013c0008c0716f2226444e889b0eda10ac30287a708ce197a027c0010bd90106005800115de009626a82dc800b0004002871f026a002c4c58aec800b0004005800501ee337a00dc1331b761b5c8008d7d191d0016000800b131600140998025003634ca012c0010266262c25380648037001402084f9004a389436e800b0266013c0a1818300f2228c1cc886d12ae1ed43e0801b00ba069c3b2404f80020014099800b131611e402780658d1e03fc5cf8d7d185d013e0128041028613fc0c184f9091211f40a18c13114637a461a4025800a0d8c6024005876a002c020836300320094002401980020192002c1f3028600640e38185000a107c0354005803207cc0a184f907aa0f5c1cc897f000a14fc18e85d704b6090c0594005830a071c1fd8093144e28ac20e89f10cee00141914019828607cc27c804f0842107c11e829d07aa0e644bf886d03a200643da8e8702d5013e61a81f309f21f040a183d5073225fc00c80051d0e01d47ed804f04d20cba03ac14308da0e142ae8d7a804b00041b1800b004a01965778108804b002c0f9847d091201041b18025038e061403a8c131bd2019203ac143091201ae035853f0bae096c121874480d7050c6148a5d11222b5c1cc897f06fa057433b8269017101960f9848909f22bc45308765112214fc032822904d201aa032c48908fa281c0a1839912fe175c515824b0cee02e2012c041186a0004020800b03e60d8c03287c10f6a01d41148269004901d63e087b515e21d94101848908fa281c0a1818104c60df2036c6ab15a501ae23e848915e2281c30087091a1e3a9402e406589662bbc540402588fa122457880250c0101060058363076a009e28f802701f2010407d837280bf0364139404b80ba255a016c111060a00b46bd8215000a03640ea8c96805b19ac2af87df0301009e00082ff06020bf40738ae11415009638480648017000403a8025130e025c24a87d1001604d438f809f0192034c0898a4502063624043863301de0454021806d060a2f5c349802c8017000404b87d1092a00944c38075013e032406980690d02021c00581330dba1d6423486ed0e36181c0a185db0a7e01aa005c08709f2002a012c00100ea009c09a871f012a021424a87d1004a263406480d3024a32fc3ac89e504ba1aac8008941010e18cc328864f1106221402584eb00be07ec06d80ed04060dec3f2891507a1009e0008075004e021424a80250192034c12e84f907520e4c03c8cc30286032c34080870d262672012c0250109009e01380f9003e04b204fca33012f01d407b83b50259009e01280c901a609740134095810a01d401284e70191021603a812d1c4a03da03ac00100ea26341b1898680eb3fac33940078002026428a80fb000e04a4085832917ce0fdc42a839c80db12543408ba480d70fe4155400b81de002c0088115042a0a6c6614069800205f436a8d7d0321015e1c882e4809f0e644bf8ead0702175a025c0010e3e04d41608259169901163408111148600dc07580d9127e35ec48c8c9c8077250449f88851d2d007e000825d022203bc694827318fe2cdc5ef834d1e462d6400f82f9124629b44f34037892e1a043a28005006e23da00bc001002d00de17a88b503e9009e00084f900f20e4c08880ef069a3c8c69487eb166e330c491813d18e9009605081b2802f03bc08b400b892603bc0088043010e024400580691e5500460d080248007021c24981d3090200dc14c820f0cd61ef409b813d03420d62000c011000200ec02286fb000620ec41480d31a22013c11280748007012c00080030022013c26e80271812000c00b8001008a1bec0258011009e344426e802700d607cc5e4806d068211ec24380570f3e23c202bc003002e000402286fb0096004402784dd004e01ac036834100ae012c00080450df6000c00b8d1103e601ac4b28bc908f6121c4638a6314d228041dd891d144e) (ReplayFast.packedGroup 6 0x8e0f680228017000c21a800a807f0014008808d025e035c1128149160500de29482590581004600281bf002100ce0008e2c805f1cfc001402d8002001406b851501320302005c005001603140f94029800600140fc86ab01ae08947008059002200140df860301ae08943718058804b3744001400f80063afc39a86ef0dea003c0fa80db01d1005600280d701f202ec6b381288017001400580d703e6060c600807c8023001400081bb1f0a05145a0400f8ace16fc0c0400b800a07cc0628003000a07cc031800b000a00bc0f9400b800a03fc086809901f2016a002c001004a00147738015001e00cc00780370052000c00081f913060044012872700162d541d0896e8053031400a40258006002c00a84930cfa00a429b8c27000a1bbc37a825f0c02273c012841d08aa117c71e844e804b00040018015001e00a40028025130a14dc37786f5184e097c071860108a6273c4ed8493056a002c008867d007e00b403d806f03720e044a8841f06f204ec06d8251016d00b6001800b0cfa004400a84930c02276c01f8b7f042a0d3c1898c7c80530004001800f0022002c06a8025132a00dc0fc83a100520054043821f04be124c33e904518da2dfc300834f13b60854189831103cd00a600080110a2a026442780d317d2325457f86cf080e11c415e402580061a7c00a40198002261406640158002000c0148019092e004433e802d004a041c29b84490e7e116c4e68a39043e1c4c320863f089e084c4798015089500b600180010032125c008867d005a14dc37786f5001611041ee873f08b6297c534860113b6273c58084511f3200fc21c8aab159a03b40dc40258006056c00c401b8bb60d4c22640198002006c0088727004a00ac0028a4d001603740008983003100de61380028057000407b8b80804b006c005812d0022053c015401b804a1bb40168029005e002c002800101ee00444ca8ca90742143400d8b3f124e2af2017c183180100b6008800b01aa0562014c003002200943768499000f000407c80990a2a0354161825704b2001a00bc73d0005004600180171c8600440008f88804f01e41c989508037000407b89951bb6240a00bc01b0f96005c00d40259a22000a00dc0dd001d006626b83a10b59005e00187b50f820044002800f00c619f439f873d04be087c37686f9056a30a4163800110be2e3a008c0290005003e0028c0500171264001400587ba000e0008005000626345c24005801e002c00b81b50009003e0058003001e20b400c80170232004200cc0010e3605444c584ce802f000400b40118142002c001800f105a0384591812c801f003c08c801b002204640074017930e01a2008c0010016262c007801700d1003e005812b015d002e000800b0006003c41680051036053c6a78135023214ec0ac87cd0d02021c2b7400580020012007c00b0022003c08c80010e3e026409a8515058a000c40d812b192a11c4116400f8016004408c800100161c7c09a851501320b0c001881b001e04ac1ca8f4917d10046000871f026a145404c82c50586000c40d898b0b76301c26888cd17a62bbc302800d0c1e098436b400b8032031400c800b0022000c41084970f9a1a04043838907e90046012800b00220132012c0010006209400c800b0f9a125c1ed8ac714ce1a0404384811c2100660018019105a0044099800b0232042c0174019801604640058011049a000c412801907f6327a00cc0110216002c34087cb049a000c412881f092e04cc08d839711ee2b2c09c8219004a006411c80a704921784602828d1cce257c0cf8ab1042500960018c0512be07dc0684019853a0a8c0ea87030b9605742b340118002004438d80190002002c27c80031042209c24b881b0f961a0422481ef10e62aec47b8987038e22b45138a25180e2b0c5318a57124e033c28b805d08a2024431f88c88033002c00880010006047429d80010d021f2c24b856711ee08443cb883f030a327a008c00b0d021f2c00884970006209400c81c707f62b1c52e8e8702362aec56580d9047603d406f826a8033327c00540118016000c08880a1092e1f2c4a088831492011401b80d900b9002e00d800b0032004457780011316000c40d8acf161e23340f28deb124e251428b846312090046000800b00321c6c008898b0006206c05285f50ae6009c0368024804f0004052871b1316000c40d809d15de04ac5678b0f009e079405583e50f5d00660088003003208a424987cf010e0c14412881f004e0fec0fe8a2a804f124c0438305010e0d5c687802d01b2009a00cc825103e0062013c15d175e0bc200cc0870f9e124c0fe830506ae2c8c1ed83fb0eca28ac4f7823f04e209bc07581a3079d00460058011003100960778183021d00460058003105a207c4128027004a0042016cd0f02ba03ca012c18310e600040778183075e09a411487c11bd21d947568a67056a27f433581d50e12192415288c30272108480540118016000c4168027104a207c07781830e8a0aa4041400b81422c8c000898b0006206c005871b02220284008882107b2243436489771282145c259800110e61f046f48a7714ba248c6908fbc8023005c000871b0006206c05285f5023a262c02481c9011603ec39085870995002e001800b0002207c08880a1128224fc1ed8ac714ee2974690826f047e))) (q (ReplayFast.packedGroup 6 0x7c0068037000e00ec01e800f00e6013a003c03f0082017c01a805d00c2015c01c4005800e0062001c003000a001c02940018002001c7734075887e000a039c0010e4101c600281f280df00040d8406d800a0892035c00500020a3a034c007039901965d5800280c7001c0008f4280bf00040028b4080bb00140cb4059800a064a02bc0051c010156003817880a300140b3404f8002132a026cb6f0005012e0008982809300044ca4047800e00045aa4045800a2c0a021c005094d010600080070e4d00fe003814e807b0014044403b800a04ba01cc005045d00de003800119ad00d6002810c8067001407f4031800a035a016c001017900ae00380a4805319ec00140278cde000a012c25f0005008e10f80028043198c001401d83f2000a00dc1ed00050056002807080271cec001400f800e161a006c0070be9002e0028009021a07cc07f84a7001603bc01786610039002e00284a701fe04340088200801300140038001001207cc00580c50509002e0018007000a00bc0f9802b058e037439d86f30df2000c33783de8013001c000800503e60294004810d0a2a1c9c1618239001603bc138400b8002001c00287270a2a115c038802c80130014017866103e60024062806a8013001c001800503e603fc253802b00c6035c00a8236800f0024001800b043e097c00680070fa2008c33d818903c60a2c75685668013000c005821f04be002400680070fa21254011867b072601e475f88f712a20ad429e88b51172159c13e84b08017000c00080130dea1bbc004800d000e1f4424a80230cf6002c007818903c623dc47c81b104c6159c29f85cb0b9a0a64019400f8006003400387d10cf6003c011400b8006003400387d1004619ec12e800e8013000c0008005000e003433d800901ae002c06980210a2a0264008801b0dda1cd435581f9011a0894097840704f6023a010c0031c92003200dc001000a0264005884f01a6145464a8be90012035c01185ab05860b1421286cf03d21daa003c003001a19ec5fc8005000e12cc294800b01ee03fc00480d700222c0c0f58c5f0855001e001800d0cf6002400386ab03f22fe401f40078002001c0108023001603dc00d825d19a5006e0018483003500860008005001603dc07f800901ae048c0a18247002204a408281e918a62c0c286852904b2077a00dc0030002001400580f701fe002406b80130dda1bf400d8ca9044a143401b81ce8037000c00986ef000e003400d80010075006e011800d10660dec00d89a31281006e27983d48027000c5b8800c800f000c006867b000e1cd400180050002002c42780f700121aac0fc803f19522bec5808ba1167205ec063819c800f000c00486ed0dfa001a006c0410012004c014801b001a007e002800103950036001802304ba003437786f500f2007c0a085c701d2060200fc0030046003437786f504ba2504010893f003e13b41bb891707aa20e42e2815d03010086000825d0e62223c78f401f80060004011825d127e003437784c514f2281c82084f31b2d006e00080050012004401c80410016265406b80ff094e03dc5cf8b0306e23e140f48339006a04a415b82468027000c02080230dfa00340098143003e097c10f83871736006c29e897f03c2175441c825b050212c200dc00309f2050c37e802300120ad45d1801b1712078c013401f8006001402080230dfa003400984f90286002424187370cde0e1c5cd8353003e08d417b8421083e365200fc0230baa15542a0853f029a01dc0c040138002001400580091079003618580028013000c002802303da002400680130526116c39f84470cca18044e7845300a9004e0008005004600340058009017a007c009400d8002008c005839b130a038a004c003000a008c07781ed04e609c40048045001600940068031008e0084210841f09da0ddc122824108e628242e4848316920532010c003008e008c07781ed04e60024022800b004a0034018804300420b9c0d683ab06f228241a8834f0f7a01cc5ee40218006001401180ef03da09cc0048025004213cc04d8a068043000c0048045008e008461488390016009400680310f7a3574021802303da120c02483510532302417480508043000c002802301de07b413980251396278401e8263004206da024c001182628046ae8c2914c61ef441c853f118a1e8a023c00b004a00240068031004603bc03f40458006008c07781ed06dd00c600284a70061010e00280030046009408680ef03da11e40218273033e0802021c0050006002c0128009001a11e40188487004603bc0f68067025e028c021837704e209cc1d5824505d20d2402284831b49011600180050cde2f1a021c003000a002c0128009001a11e4018848708f6008c07781ed140e278c01e804704e500c60008005021a265407f80f7195232141b881f10a1a3e1401a81e903d60ce2006c0050046002401280128013000400280250016265401180d3109e145404c8c950062010c04088cf1196283c19b808f0012003408f4031800a129c018404380020e6c01140318002001428a884f01a602645f480ff02022f9c1b980311965009600180050046002c0128041028613e414980ff094e03dc1b8830f016a0f5a020c00100160192012c2ed0005008e0018023000a002c01280c902c1006e1a98a4b0035) (q (ReplayFast.packedGroup 3 0x1c4002c00f0032004c004803b000a010412b8058800b004c0048033000a0d8452d4005800e002401987d10052005402a8067000a09f42b840098032004c00f8009007e0104008806d058a2cbc02240098002002c00081190026007c08580688003006400040058026006c00c801d001200b424a8005008e00a43e88065002e23e447b86ed00de00342b9835a803f004c018401d804a001a00dc023000d006600e80068027006c003400f8d56001a004c0d3005600c402d800900a1001e0268006801701d42244009807a04a2003c009001601c4062802f004e0084038800701de004c5fa8062800f00fc02080470092) (ReplayFast.packedGroup 1 0x6002406280008007000c0038005003e010c0354007800a00640254003800a001c00c80028013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700584 : (runProg 6 (evenMask 217) (s700584,get4 s700584 0) p700584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h32 h36 h40 h64 h94 h104 h109 h116 h118 h160
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u41 := Z2083
  have u105 := Z2084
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
  have u173 := (R Z3741 u216 216)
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
  have good : Claims4 f s700584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z564 u73 73),Z3555,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1200,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z158,Z2946,Z158,Z158⟩,⟨(R u94 Z709 94),Z3897,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1402,(R u36 Z2243 36)⟩,⟨⟨Z282,(R Z3099 u116 116),Z282,Z282⟩,Z922,Z1568,Z2396⟩,⟨⟨Z381,Z3263,Z381,Z381⟩,Z1056,(R Z1897 u33 33),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2791,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z603,Z3670,Z603,Z603⟩,(R u25 Z1261 25),(R u105 Z2146 105)⟩,⟨⟨(R Z193 u100 100),Z2988,(R Z193 u100 100),(R Z193 u100 100)⟩,(R (R Z747 u16 16) u143 143),Z1434,(R u41 Z2289 41)⟩,⟨⟨Z299,(R Z3130 u57 57),Z299,Z299⟩,(R Z958 u17 17),Z1712,Z2425⟩,⟨⟨Z470,Z3319,Z470,Z470⟩,Z1095,(R (R Z1945 u40 40) u166 166),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2815,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z626,Z3769,Z626,Z626⟩,(R u89 Z1317 89),(R u41 Z2183 41)⟩,⟨⟨(R u65 Z231 65),Z3019,(R u65 Z231 65),(R u65 Z231 65)⟩,Z773,(R u94 (R u89 Z1478 89) 94),Z2344⟩,⟨⟨Z319,(R (R (R Z3184 u30 30) u64 64) u190 190),Z319,Z319⟩,Z997,(R u36 Z1772 36),Z2464⟩,⟨⟨Z499,Z3388,Z499,Z499⟩,(R u94 Z1138 94),Z1989,(R u36 Z2640 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2834,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3849,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R Z1366 u155 155),Z2223⟩,⟨⟨Z260,(R Z3047 u121 121),Z260,Z260⟩,(R Z828 u96 96),(R (R u94 Z1547 94) u96 96),Z2373⟩,⟨⟨Z342,(R (R Z3233 u64 64) u191 191),Z342,Z342⟩,Z1021,(R u36 Z1833 36),(R u49 Z2491 49)⟩,⟨⟨Z531,Z3446,Z531,Z531⟩,Z1182,Z2016,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2749,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z569,Z3561,Z569,Z569⟩,Z1233,(R u41 Z2118 41)⟩,⟨⟨Z172,Z2961,Z172,Z172⟩,⟨Z715,Z3903,Z715,Z715⟩,(R u32 Z1406 32),Z2261⟩,⟨⟨Z286,(R Z3103 u116 116),Z286,Z286⟩,Z928,Z1593,Z2400⟩,⟨⟨Z387,Z3295,Z387,Z387⟩,(R Z1065 u17 17),(R (R Z1922 u97 97) u109 109),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z608,Z3703,Z608,Z608⟩,(R u89 Z1277 89),(R u105 Z2150 105)⟩,⟨⟨(R u1 Z200 1),(R Z2995 u121 121),(R u1 Z200 1),(R u1 Z200 1)⟩,Z756,(R Z1441 u96 96),(R Z2300 u173 173)⟩,⟨⟨Z304,Z3140,Z304,Z304⟩,Z968,(R u36 Z1727 36),(R Z2429 u109 109)⟩,⟨⟨Z474,Z3323,Z474,Z474⟩,Z1114,(R (R Z1950 u40 40) u166 166),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2819,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z633,Z3810,Z633,Z633⟩,(R u94 (R u89 Z1321 89) 94),(R Z2195 u171 171)⟩,⟨⟨(R u65 Z238 65),(R Z3025 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,Z804,(R u89 Z1485 89),Z2348⟩,⟨⟨Z326,(R u94 Z3194 94),Z326,Z326⟩,Z1004,Z1808,Z2471⟩,⟨⟨(R Z506 u73 73),Z3415,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1161,Z1993,(R u36 Z2644 36)⟩⟩,⟨⟨⟨Z146,(R (R (R Z2861 u40 40) u64 64) u184 184),Z146,Z146⟩,⟨Z680,Z3856,Z680,Z680⟩,(R u89 Z1371 89),(R u36 Z2231 36)⟩,⟨⟨Z264,Z3052,Z264,Z264⟩,Z895,(R (R u94 Z1552 94) u96 96),(R Z2378 u109 109)⟩,⟨⟨Z346,Z3243,Z346,Z346⟩,Z1036,(R (R (R u36 Z1840 36) u40 40) u164 164),(R u113 Z2507 113)⟩,⟨⟨Z543,Z3491,Z543,Z543⟩,Z1187,Z2020,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨(R (R Z587 u16 16) u140 140),Z3639,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,Z1240,(R u41 Z2123 41)⟩,⟨⟨Z179,(R Z2968 u57 57),Z179,Z179⟩,⟨Z735,Z3911,Z735,Z735⟩,Z1410,(R Z2271 u100 100)⟩,⟨⟨Z290,Z3108,Z290,Z290⟩,Z941,Z1597,Z2404⟩,⟨⟨Z396,Z3302,Z396,Z396⟩,Z1071,Z1930,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2802,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z614,Z3745,Z614,Z614⟩,(R u25 Z1291 25),Z2169⟩,⟨⟨(R u1 Z211 1),Z3005,(R u1 Z211 1),(R u1 Z211 1)⟩,Z763,(R Z1446 u96 96),Z2333⟩,⟨⟨Z308,Z3158,Z308,Z308⟩,Z972,Z1756,Z2435⟩,⟨⟨Z478,Z3327,Z478,Z478⟩,(R (R (R Z1121 u24 24) u30 30) u150 150),Z1968,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z641 u9 9),Z3822,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1341,(R u105 Z2200 105)⟩,⟨⟨Z249,Z3033,Z249,Z249⟩,Z810,(R u89 Z1492 89),Z2354⟩,⟨⟨Z331,(R u94 Z3203 94),Z331,Z331⟩,(R (R Z1011 u24 24) u148 148),(R (R Z1814 u97 97) u100 100),Z2480⟩,⟨⟨Z517,Z3422,Z517,Z517⟩,(R (R Z1170 u24 24) u151 151),Z1997,(R u36 Z2648 36)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R (R (R Z2865 u24 24) u40 40) u64 64) u184 184),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z3867,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,(R u89 Z1381 89),Z2235⟩,⟨⟨Z268,(R (R Z3074 u64 64) u188 188),Z268,Z268⟩,Z899,(R u32 Z1557 32),Z2385⟩,⟨⟨Z354,Z3253,Z354,Z354⟩,(R Z1040 u116 116),(R (R (R u36 Z1844 36) u40 40) u164 164),(R u49 Z2524 49)⟩,⟨⟨Z547,Z3500,Z547,Z547⟩,Z1191,(R Z2025 u104 104),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z593,Z3649,Z593,Z593⟩,(R Z1249 u96 96),(R u41 Z2127 41)⟩,⟨⟨(R Z189 u100 100),Z2983,(R Z189 u100 100),(R Z189 u100 100)⟩,Z739,Z1414,(R u41 Z2282 41)⟩,⟨⟨Z294,Z3115,Z294,Z294⟩,Z946,(R Z1601 u96 96),Z2415⟩,⟨⟨(R Z403 u104 104),(R Z3313 u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1082,Z1941,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z87,Z2806,Z87,Z87⟩,⟨Z618,Z3755,Z618,Z618⟩,(R u25 Z1298 25),(R u41 Z2173 41)⟩,⟨⟨(R u65 Z221 65),Z3009,(R u65 Z221 65),(R u65 Z221 65)⟩,Z768,(R u25 Z1465 25),Z2340⟩,⟨⟨Z315,Z3175,Z315,Z315⟩,(R Z988 u81 81),(R (R Z1762 u97 97) u100 100),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩,⟨⟨(R Z484 u9 9),Z3378,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1127,(R (R Z1974 u104 104) u118 118),(R u36 Z2636 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z647,Z3843,Z647,Z647⟩,(R u25 Z1345 25),(R u105 Z2210 105)⟩,⟨⟨Z256,Z3043,Z256,Z256⟩,Z818,(R u94 Z1543 94),Z2369⟩,⟨⟨Z335,Z3223,Z335,Z335⟩,Z1016,(R u36 Z1826 36),(R Z2485 u104 104)⟩,⟨⟨Z521,Z3428,Z521,Z521⟩,Z1175,(R (R Z2001 u40 40) u167 167),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z704,Z3871,Z704,Z704⟩,Z1394,Z2239⟩,⟨⟨Z275,(R (R Z3078 u64 64) u188 188),Z275,Z275⟩,(R Z907 u17 17),(R u32 Z1561 32),Z2389⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),Z3259,(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,Z1045,Z1875,(R u49 Z2528 49)⟩,⟨⟨Z557,Z3521,Z557,Z557⟩,Z1196,Z2029,Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2746,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z565,Z3557,Z565,Z565⟩,Z1228,(R u105 Z2101 105)⟩,⟨⟨(R u36 Z159 36),Z2957,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u94 Z711 94),Z3898,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1403,Z2255⟩,⟨⟨Z283,(R Z3100 u116 116),Z283,Z283⟩,Z924,Z1570,Z2397⟩,⟨⟨Z382,Z3291,Z382,Z382⟩,Z1057,Z1900,(R Z2548 u178 178)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z605,Z3697,Z605,Z605⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u105 Z2147 105)⟩,⟨⟨Z194,Z2989,Z194,Z194⟩,(R (R Z748 u16 16) u143 143),Z1435,(R u41 Z2293 41)⟩,⟨⟨Z300,(R Z3131 u57 57),Z300,Z300⟩,(R Z960 u17 17),(R u36 Z1723 36),Z2426⟩,⟨⟨Z471,Z3320,Z471,Z471⟩,Z1101,(R (R Z1946 u40 40) u166 166),(R Z2600 u179 179)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z627,Z3771,Z627,Z627⟩,(R u89 Z1318 89),(R u41 Z2184 41)⟩,⟨⟨(R u65 Z232 65),(R Z3021 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,Z774,(R u94 (R u89 Z1479 89) 94),Z2345⟩,⟨⟨Z320,(R u94 Z3188 94),Z320,Z320⟩,Z998,(R u36 Z1774 36),Z2465⟩,⟨⟨Z500,Z3390,Z500,Z500⟩,(R Z1144 u118 118),Z1990,Z2641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3852,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u89 Z1368 89),(R u36 Z2228 36)⟩,⟨⟨Z261,(R Z3048 u121 121),Z261,Z261⟩,(R Z829 u96 96),(R (R u94 Z1548 94) u96 96),Z2374⟩,⟨⟨Z343,(R (R Z3234 u64 64) u191 191),Z343,Z343⟩,Z1026,(R u36 Z1834 36),(R u49 Z2495 49)⟩,⟨⟨(R Z533 u9 9),Z3447,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1184,Z2017,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z3613,Z579,Z579⟩,Z1234,(R u41 Z2119 41)⟩,⟨⟨Z173,Z2963,Z173,Z173⟩,⟨(R u94 Z716 94),Z3908,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u32 Z1407 32),Z2262⟩,⟨⟨Z287,(R Z3104 u116 116),Z287,Z287⟩,(R Z933 u81 81),Z1594,Z2401⟩,⟨⟨Z390,Z3296,Z390,Z390⟩,(R Z1067 u17 17),(R (R Z1923 u97 97) u109 109),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z610,Z3704,Z610,Z610⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u105 Z2151 105)⟩,⟨⟨(R u1 Z205 1),(R Z2997 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,Z757,(R Z1442 u96 96),Z2329⟩,⟨⟨Z305,Z3146,Z305,Z305⟩,Z969,(R u36 Z1728 36),(R Z2430 u109 109)⟩,⟨⟨Z475,Z3324,Z475,Z475⟩,(R (R (R Z1116 u24 24) u30 30) u150 150),Z1955,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2820,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z634,Z3813,Z634,Z634⟩,(R u89 Z1322 89),(R u105 Z2197 105)⟩,⟨⟨(R u65 Z239 65),Z3030,(R u65 Z239 65),(R u65 Z239 65)⟩,Z805,(R u89 Z1486 89),Z2349⟩,⟨⟨Z328,Z3196,Z328,Z328⟩,Z1005,Z1809,Z2473⟩,⟨⟨(R Z508 u73 73),Z3417,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1164,Z1994,(R u36 Z2645 36)⟩⟩,⟨⟨⟨Z147,(R (R (R Z2862 u24 24) u64 64) u184 184),Z147,Z147⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z3857,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,(R u89 Z1378 89),(R u36 Z2232 36)⟩,⟨⟨Z265,Z3054,Z265,Z265⟩,Z896,Z1553,(R Z2380 u109 109)⟩,⟨⟨Z348,Z3248,Z348,Z348⟩,(R Z1037 u116 116),(R (R (R u36 Z1841 36) u40 40) u164 164),(R u113 Z2511 113)⟩,⟨⟨Z544,Z3493,Z544,Z544⟩,Z1188,Z2021,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z588 u16 16) u140 140),Z3641,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,Z1243,(R u41 Z2124 41)⟩,⟨⟨Z181,(R Z2969 u57 57),Z181,Z181⟩,⟨Z736,Z3914,Z736,Z736⟩,(R u32 Z1411 32),(R Z2273 u100 100)⟩,⟨⟨Z291,Z3109,Z291,Z291⟩,Z942,Z1598,Z2408⟩,⟨⟨Z400,Z3304,Z400,Z400⟩,Z1072,Z1932,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z615,Z3746,Z615,Z615⟩,(R u25 Z1292 25),Z2170⟩,⟨⟨(R u1 Z212 1),Z3006,(R u1 Z212 1),(R u1 Z212 1)⟩,Z764,Z1447,Z2337⟩,⟨⟨Z309,Z3163,Z309,Z309⟩,(R Z983 u81 81),Z1757,Z2436⟩,⟨⟨(R Z480 u9 9),Z3328,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u94 Z1123 94),(R (R Z1971 u104 104) u118 118),Z2633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z643 u9 9),Z3823,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1342 25),(R u105 Z2207 105)⟩,⟨⟨Z250,Z3034,Z250,Z250⟩,Z812,(R u94 Z1534 94),Z2366⟩,⟨⟨Z332,(R Z3205 u118 118),Z332,Z332⟩,(R (R Z1012 u24 24) u148 148),(R (R Z1815 u97 97) u100 100),(R Z2482 u104 104)⟩,⟨⟨Z518,Z3424,Z518,Z518⟩,(R (R Z1171 u24 24) u151 151),(R (R Z1998 u40 40) u167 167),Z2681⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R (R (R Z2866 u24 24) u40 40) u64 64) u184 184),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z3868,(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,(R u89 Z1382 89),Z2236⟩,⟨⟨Z269,(R (R Z3075 u64 64) u188 188),Z269,Z269⟩,Z901,(R u32 Z1558 32),Z2386⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z3256,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,(R Z1041 u116 116),Z1871,(R u49 Z2525 49)⟩,⟨⟨Z548,Z3503,Z548,Z548⟩,Z1192,(R Z2026 u104 104),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z594,Z3651,Z594,Z594⟩,(R Z1251 u96 96),(R Z2143 u170 170)⟩,⟨⟨(R Z190 u100 100),Z2984,(R Z190 u100 100),(R Z190 u100 100)⟩,Z742,Z1428,(R u41 Z2283 41)⟩,⟨⟨Z295,Z3119,Z295,Z295⟩,Z953,(R Z1602 u96 96),Z2416⟩,⟨⟨(R Z404 u104 104),(R Z3314 u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1083,Z1942,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z88,Z2807,Z88,Z88⟩,⟨Z620,Z3756,Z620,Z620⟩,(R (R Z1314 u30 30) u154 154),(R u41 Z2174 41)⟩,⟨⟨(R u65 Z225 65),Z3016,(R u65 Z225 65),(R u65 Z225 65)⟩,Z769,(R u25 Z1466 25),Z2341⟩,⟨⟨Z316,(R (R (R Z3180 u30 30) u64 64) u190 190),Z316,Z316⟩,Z989,Z1765,(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z496,Z3380,Z496,Z496⟩,(R u94 Z1129 94),(R (R Z1976 u104 104) u118 118),Z2637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z652,Z3845,Z652,Z652⟩,(R u25 Z1355 25),(R u105 Z2211 105)⟩,⟨⟨Z257,Z3044,Z257,Z257⟩,Z821,(R u94 Z1544 94),Z2370⟩,⟨⟨Z336,Z3225,Z336,Z336⟩,Z1017,(R u36 Z1827 36),(R Z2486 u104 104)⟩,⟨⟨Z522,Z3430,Z522,Z522⟩,Z1179,(R (R Z2002 u40 40) u167 167),(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z155,(R (R Z2890 u104 104) u118 118),Z155,Z155⟩,⟨(R u94 Z705 94),Z3872,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u32 Z1399 32),(R u36 Z2240 36)⟩,⟨⟨Z276,Z3085,Z276,Z276⟩,(R Z908 u17 17),(R u32 Z1562 32),Z2390⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),Z3260,(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,Z1046,(R Z1893 u33 33),(R u49 Z2529 49)⟩,⟨⟨(R Z559 u73 73),Z3524,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1197,(R u41 Z2085 41),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2747,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z567,Z3559,Z567,Z567⟩,Z1230,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u36 Z160 36),Z2958,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u94 Z713 94),Z3901,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1404,Z2256⟩,⟨⟨Z284,Z3101,Z284,Z284⟩,Z925,Z1571,Z2398⟩,⟨⟨Z384,Z3292,Z384,Z384⟩,Z1058,Z1901,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z2793,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨Z606,Z3699,Z606,Z606⟩,(R u89 Z1272 89),(R u105 Z2148 105)⟩,⟨⟨(R u1 Z195 1),Z2992,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z749 u16 16) u143 143),Z1436,(R u41 Z2294 41)⟩,⟨⟨Z302,Z3133,Z302,Z302⟩,(R Z962 u17 17),(R u36 Z1724 36),Z2427⟩,⟨⟨Z472,Z3321,Z472,Z472⟩,Z1102,(R (R Z1947 u40 40) u166 166),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z628,Z3773,Z628,Z628⟩,(R u94 (R u89 Z1319 89) 94),(R u41 Z2185 41)⟩,⟨⟨(R u65 Z233 65),(R Z3022 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,Z775,(R u94 (R u89 Z1480 89) 94),Z2346⟩,⟨⟨Z322,Z3190,Z322,Z322⟩,Z999,Z1784,Z2467⟩,⟨⟨Z501,Z3412,Z501,Z501⟩,Z1148,Z1991,(R u36 Z2642 36)⟩⟩,⟨⟨⟨Z139,Z2839,Z139,Z139⟩,⟨Z671,Z3854,Z671,Z671⟩,(R u89 Z1369 89),Z2229⟩,⟨⟨Z262,(R Z3049 u121 121),Z262,Z262⟩,Z883,(R (R u94 Z1549 94) u96 96),Z2375⟩,⟨⟨Z344,(R (R Z3235 u64 64) u191 191),Z344,Z344⟩,Z1029,(R u36 Z1838 36),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z536 u9 9),Z3449,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1185,Z2018,(R Z2705 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z580,Z3632,Z580,Z580⟩,Z1237,(R u41 Z2121 41)⟩,⟨⟨Z175,Z2964,Z175,Z175⟩,⟨Z719,Z3909,Z719,Z719⟩,Z1408,Z2265⟩,⟨⟨Z288,Z3105,Z288,Z288⟩,(R Z934 u81 81),Z1595,Z2402⟩,⟨⟨Z391,Z3298,Z391,Z391⟩,(R Z1068 u17 17),Z1924,Z2575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z612,Z3706,Z612,Z612⟩,Z1288,(R u105 Z2152 105)⟩,⟨⟨(R u1 Z206 1),Z2999,(R u1 Z206 1),(R u1 Z206 1)⟩,Z758,(R Z1443 u96 96),Z2331⟩,⟨⟨Z306,(R (R Z3156 u109 109) u121 121),Z306,Z306⟩,Z970,(R Z1737 u33 33),(R Z2431 u109 109)⟩,⟨⟨Z476,Z3325,Z476,Z476⟩,(R (R (R Z1117 u24 24) u30 30) u150 150),Z1957,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z639 u9 9),Z3816,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1323 89),(R u105 Z2198 105)⟩,⟨⟨Z244,Z3031,Z244,Z244⟩,Z807,(R u89 Z1490 89),Z2350⟩,⟨⟨Z329,(R u94 Z3197 94),Z329,Z329⟩,Z1009,Z1810,Z2474⟩,⟨⟨(R Z510 u73 73),Z3418,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1167,Z1995,Z2646⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R (R Z2863 u24 24) u40 40) u184 184),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z693 u16 16) u142 142),Z3865,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u89 Z1379 89),Z2233⟩,⟨⟨Z266,Z3055,Z266,Z266⟩,Z897,(R u32 Z1555 32),Z2382⟩,⟨⟨Z352,Z3250,Z352,Z352⟩,(R Z1038 u116 116),(R (R u36 Z1842 36) u164 164),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z545,Z3495,Z545,Z545⟩,Z1189,Z2023,(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2755,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z590 u16 16) u140 140),Z3642,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,Z1246,(R u41 Z2125 41)⟩,⟨⟨Z184,(R Z2970 u57 57),Z184,Z184⟩,⟨Z737,Z3915,Z737,Z737⟩,(R u32 Z1412 32),(R u41 Z2277 41)⟩,⟨⟨Z292,Z3113,Z292,Z292⟩,Z943,Z1599,Z2413⟩,⟨⟨(R Z401 u104 104),Z3307,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1076,Z1933,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z616,Z3752,Z616,Z616⟩,(R u25 Z1296 25),(R u41 Z2171 41)⟩,⟨⟨(R u1 Z213 1),Z3007,(R u1 Z213 1),(R u1 Z213 1)⟩,Z765,(R u25 Z1459 25),Z2338⟩,⟨⟨Z310,Z3164,Z310,Z310⟩,(R Z984 u81 81),(R (R Z1760 u97 97) u100 100),(R (R (R Z2456 u40 40) u64 64) u176 176)⟩,⟨⟨(R Z481 u9 9),Z3372,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1124,(R Z1972 u104 104),(R u36 Z2634 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z644 u9 9),Z3824,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1343 25),(R u105 Z2208 105)⟩,⟨⟨Z251,Z3035,Z251,Z251⟩,Z814,(R u94 Z1535 94),Z2367⟩,⟨⟨Z333,Z3211,Z333,Z333⟩,(R (R Z1014 u24 24) u148 148),(R u36 Z1820 36),(R Z2483 u104 104)⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,(R (R Z1172 u24 24) u151 151),(R (R Z1999 u40 40) u167 167),(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z152,Z2875,Z152,Z152⟩,⟨Z702,Z3869,Z702,Z702⟩,(R u89 Z1383 89),(R u36 Z2237 36)⟩,⟨⟨Z270,(R Z3076 u188 188),Z270,Z270⟩,Z902,(R u32 Z1559 32),Z2387⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z3257,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,Z1042,Z1873,(R u49 Z2526 49)⟩,⟨⟨Z555,Z3505,Z555,Z555⟩,Z1193,(R Z2027 u104 104),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z599,Z3665,Z599,Z599⟩,(R u25 Z1256 25),(R u105 Z2144 105)⟩,⟨⟨(R Z191 u100 100),Z2985,(R Z191 u100 100),(R Z191 u100 100)⟩,(R (R Z745 u16 16) u143 143),Z1429,(R u41 Z2287 41)⟩,⟨⟨Z297,Z3120,Z297,Z297⟩,Z955,(R Z1603 u96 96),Z2417⟩,⟨⟨(R Z405 u104 104),Z3317,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1093 u81 81),Z1943,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2808,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z621,Z3765,Z621,Z621⟩,(R u94 (R u89 Z1315 89) 94),(R u41 Z2181 41)⟩,⟨⟨(R u65 Z226 65),Z3017,(R u65 Z226 65),(R u65 Z226 65)⟩,Z771,(R (R Z1471 u30 30) u157 157),Z2342⟩,⟨⟨Z317,(R (R (R Z3181 u30 30) u64 64) u190 190),Z317,Z317⟩,Z992,(R u36 Z1770 36),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z497,Z3384,Z497,Z497⟩,(R u94 Z1132 94),Z1977,(R u36 Z2638 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z658,Z3847,Z658,Z658⟩,(R u25 Z1356 25),(R u105 Z2212 105)⟩,⟨⟨Z258,Z3045,Z258,Z258⟩,(R Z824 u96 96),(R u94 Z1545 94),Z2371⟩,⟨⟨Z340,Z3228,Z340,Z340⟩,Z1018,(R u36 Z1828 36),(R Z2487 u104 104)⟩,⟨⟨Z529,Z3441,Z529,Z529⟩,Z1180,Z2014,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z2891 u104 104) u116 116),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z706,Z3893,Z706,Z706⟩,(R u32 Z1400 32),(R u36 Z2241 36)⟩,⟨⟨Z277,Z3091,Z277,Z277⟩,Z920,(R u32 Z1563 32),Z2391⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),Z3261,(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,Z1050,(R Z1894 u33 33),(R u49 Z2530 49)⟩,⟨⟨(R Z561 u73 73),Z3525,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1198,(R u41 Z2086 41),Z2743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2748,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z568,Z3560,Z568,Z568⟩,Z1231,Z2117⟩,⟨⟨(R u36 Z161 36),Z2959,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u94 Z714 94),Z3902,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u32 Z1405 32),Z2259⟩,⟨⟨Z285,(R Z3102 u116 116),Z285,Z285⟩,Z926,Z1573,Z2399⟩,⟨⟨Z385,Z3293,Z385,Z385⟩,(R Z1063 u17 17),Z1913,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z607,Z3701,Z607,Z607⟩,(R u89 Z1273 89),(R u105 Z2149 105)⟩,⟨⟨(R u1 Z199 1),(R Z2994 u121 121),(R u1 Z199 1),(R u1 Z199 1)⟩,Z755,Z1440,(R u41 Z2295 41)⟩,⟨⟨Z303,Z3135,Z303,Z303⟩,Z967,(R u36 Z1725 36),Z2428⟩,⟨⟨Z473,Z3322,Z473,Z473⟩,Z1105,(R (R Z1948 u40 40) u166 166),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z632,Z3774,Z632,Z632⟩,(R u94 (R u89 Z1320 89) 94),(R u41 Z2186 41)⟩,⟨⟨(R u65 Z237 65),(R Z3023 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,Z776,(R u89 Z1484 89),Z2347⟩,⟨⟨Z323,(R u94 Z3191 94),Z323,Z323⟩,Z1003,(R Z1791 u33 33),Z2468⟩,⟨⟨Z503,Z3413,Z503,Z503⟩,Z1160,Z1992,Z2643⟩⟩,⟨⟨⟨Z141,Z2840,Z141,Z141⟩,⟨Z676,Z3855,Z676,Z676⟩,(R u89 Z1370 89),Z2230⟩,⟨⟨Z263,(R Z3051 u121 121),Z263,Z263⟩,Z894,(R (R u94 Z1550 94) u96 96),(R Z2376 u109 109)⟩,⟨⟨Z345,(R (R Z3236 u64 64) u191 191),Z345,Z345⟩,Z1032,(R (R (R u36 Z1839 36) u40 40) u164 164),(R u113 Z2506 113)⟩,⟨⟨(R Z538 u9 9),Z3488,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1186,Z2019,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2752,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z586 u16 16) u140 140),Z3637,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,Z1239,(R u41 Z2122 41)⟩,⟨⟨Z178,Z2965,Z178,Z178⟩,⟨Z724,Z3910,Z724,Z724⟩,Z1409,Z2268⟩,⟨⟨Z289,Z3107,Z289,Z289⟩,Z936,Z1596,Z2403⟩,⟨⟨Z393,Z3301,Z393,Z393⟩,Z1070,Z1929,(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z613,Z3742,Z613,Z613⟩,(R u25 Z1290 25),(R u105 Z2153 105)⟩,⟨⟨(R u1 Z207 1),Z3004,(R u1 Z207 1),(R u1 Z207 1)⟩,Z761,(R Z1445 u96 96),Z2332⟩,⟨⟨Z307,(R (R Z3157 u109 109) u121 121),Z307,Z307⟩,Z971,Z1755,(R Z2434 u109 109)⟩,⟨⟨Z477,Z3326,Z477,Z477⟩,(R (R (R Z1119 u24 24) u30 30) u150 150),Z1959,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z2822,(R Z113 u131 131),(R Z113 u131 131)⟩,⟨(R Z640 u9 9),Z3821,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1324 89),(R u105 Z2199 105)⟩,⟨⟨Z247,Z3032,Z247,Z247⟩,Z808,(R u89 Z1491 89),Z2351⟩,⟨⟨Z330,(R u94 Z3200 94),Z330,Z330⟩,(R (R Z1010 u24 24) u148 148),(R (R Z1813 u97 97) u100 100),Z2477⟩,⟨⟨Z512,Z3420,Z512,Z512⟩,(R (R Z1169 u24 24) u151 151),Z1996,(R u36 Z2647 36)⟩⟩,⟨⟨⟨Z149,(R (R (R (R Z2864 u24 24) u40 40) u64 64) u184 184),Z149,Z149⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z3866,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,(R u89 Z1380 89),(R u36 Z2234 36)⟩,⟨⟨Z267,(R (R Z3073 u64 64) u188 188),Z267,Z267⟩,Z898,(R u32 Z1556 32),Z2384⟩,⟨⟨Z353,Z3251,Z353,Z353⟩,(R Z1039 u116 116),(R (R (R u36 Z1843 36) u40 40) u164 164),Z2522⟩,⟨⟨Z546,Z3496,Z546,Z546⟩,Z1190,(R Z2024 u104 104),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z591 u16 16) u140 140),Z3644,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,(R Z1248 u96 96),(R u41 Z2126 41)⟩,⟨⟨Z188,(R Z2971 u57 57),Z188,Z188⟩,⟨Z738,Z3916,Z738,Z738⟩,(R u32 Z1413 32),(R u41 Z2281 41)⟩,⟨⟨Z293,Z3114,Z293,Z293⟩,Z944,(R Z1600 u96 96),Z2414⟩,⟨⟨(R Z402 u104 104),(R Z3312 u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1077,Z1934,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z617,Z3753,Z617,Z617⟩,(R u25 Z1297 25),(R u41 Z2172 41)⟩,⟨⟨(R Z218 u133 133),Z3008,(R Z218 u133 133),(R Z218 u133 133)⟩,Z767,(R u25 Z1464 25),Z2339⟩,⟨⟨Z314,Z3166,Z314,Z314⟩,(R Z986 u81 81),(R (R Z1761 u97 97) u100 100),(R (R (R Z2457 u16 16) u40 40) u176 176)⟩,⟨⟨(R Z483 u9 9),Z3375,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u94 Z1126 94),(R (R Z1973 u104 104) u118 118),Z2635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z646,Z3842,Z646,Z646⟩,(R u25 Z1344 25),(R u105 Z2209 105)⟩,⟨⟨Z255,Z3042,Z255,Z255⟩,Z816,(R u94 Z1536 94),Z2368⟩,⟨⟨Z334,Z3222,Z334,Z334⟩,(R (R Z1015 u24 24) u148 148),(R u36 Z1822 36),Z2484⟩,⟨⟨Z520,Z3427,Z520,Z520⟩,(R (R Z1173 u24 24) u151 151),(R (R Z2000 u40 40) u167 167),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z153,(R (R (R Z2887 u104 104) u116 116) u118 118),Z153,Z153⟩,⟨(R u94 Z703 94),Z3870,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1392,(R u36 Z2238 36)⟩,⟨⟨Z272,(R (R Z3077 u64 64) u188 188),Z272,Z272⟩,(R Z906 u17 17),(R u32 Z1560 32),Z2388⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),Z3258,(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,Z1044,Z1874,(R u49 Z2527 49)⟩,⟨⟨Z556,Z3506,Z556,Z556⟩,Z1195,(R Z2028 u104 104),Z2737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2790,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z601,Z3668,Z601,Z601⟩,(R u25 Z1257 25),(R u105 Z2145 105)⟩,⟨⟨(R Z192 u100 100),Z2986,(R Z192 u100 100),(R Z192 u100 100)⟩,(R (R Z746 u16 16) u143 143),Z1430,(R u41 Z2288 41)⟩,⟨⟨Z298,Z3121,Z298,Z298⟩,(R Z957 u17 17),(R Z1604 u96 96),Z2418⟩,⟨⟨Z459,Z3318,Z459,Z459⟩,(R Z1094 u81 81),Z1944,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z622,Z3767,Z622,Z622⟩,(R u89 Z1316 89),(R u41 Z2182 41)⟩,⟨⟨(R u65 Z227 65),Z3018,(R u65 Z227 65),(R u65 Z227 65)⟩,Z772,(R u94 (R u89 Z1474 89) 94),Z2343⟩,⟨⟨Z318,(R (R (R Z3182 u30 30) u64 64) u190 190),Z318,Z318⟩,Z993,(R u36 Z1771 36),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z498,Z3385,Z498,Z498⟩,(R u94 Z1135 94),Z1988,Z2639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2833,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3848,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1357 25),Z2221⟩,⟨⟨Z259,(R Z3046 u121 121),Z259,Z259⟩,(R Z826 u96 96),(R u94 Z1546 94),Z2372⟩,⟨⟨Z341,(R (R Z3232 u64 64) u191 191),Z341,Z341⟩,Z1020,(R u36 Z1832 36),(R u49 Z2490 49)⟩,⟨⟨Z530,Z3445,Z530,Z530⟩,Z1181,Z2015,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u94 Z707 94),Z3896,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u32 Z1401 32),Z2242⟩,⟨⟨Z281,Z3097,Z281,Z281⟩,Z921,Z1567,Z2392⟩,⟨⟨Z380,Z3262,Z380,Z380⟩,Z1052,(R Z1896 u33 33),(R u49 Z2531 49)⟩,⟨⟨(R Z562 u73 73),Z3553,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1199,(R u41 Z2090 41),Z2744⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700584 ok700584)

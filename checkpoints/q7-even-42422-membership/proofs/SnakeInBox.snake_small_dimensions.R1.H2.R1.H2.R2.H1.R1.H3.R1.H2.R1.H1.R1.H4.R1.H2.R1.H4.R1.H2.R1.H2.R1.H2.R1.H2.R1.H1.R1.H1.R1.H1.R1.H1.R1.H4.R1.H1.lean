import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s649810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6241869851) (lf 57349) (lf 57349)) (node (lf 819742003801809030) (lf 9445854497302812229816) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015240155279) (lf 125908377247941)) (node (node (lf 40134925950981) (lf 6510338135) (lf 40134925950981) (lf 40134925950981)) (node (lf 414347110381682700) (lf 3285391) (lf 414347110381682700) (lf 414347110381682700)) (lf 3825655831) (lf 58829040082955)) (node (node (lf 42333143932933) (lf 2007269) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413531813) (lf 3350935) (lf 99517413531813) (lf 99517413531813)) (lf 4228341787) (lf 131405532717255)) (node (node (lf 7600770206283894702214) (lf 131407344877774) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 25841543503883) (lf 1376296) (lf 25841543503883) (lf 25841543503883)) (lf 4362592303) (lf 7986683991))) (node (node (node (lf 2483200005) (lf 14698504347) (lf 2483200005) (lf 2483200005)) (node (lf 396347555212083208) (lf 139105067032763) (lf 396347555212083208) (lf 396347555212083208)) (lf 106114751783085) (lf 47834057990151)) (node (node (lf 110510650499205) (lf 123710025162911) (lf 110510650499205) (lf 110510650499205)) (node (lf 990895282651873428) (lf 3293455) (lf 990895282651873428) (lf 990895282651873428)) (lf 12282290327) (lf 1053955576194228362)) (node (node (lf 112710479126669) (lf 16040911015) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239321546759) (lf 3260747) (lf 30239321546759) (lf 30239321546759)) (lf 9224227824150619963546) (lf 123709085573325)) (node (node (lf 97316510998665) (lf 139104933028069) (lf 97316510998665) (lf 97316510998665)) (lf 129205167038635) (lf 105015642808479) (lf 16577650887))) (node (node (node (lf 1543577607) (lf 68725718556749) (lf 1543577607) (lf 1543577607)) (node (lf 972878684850651272) (lf 17249050869) (lf 972878684850651272) (lf 972878684850651272)) (lf 483383) (lf 963883583378350214)) (node (node (lf 5033271307) (lf 6510313560) (lf 5033271307) (lf 5033271307)) (node (lf 423372451913875478) (lf 3326235) (lf 423372451913875478) (lf 423372451913875478)) (lf 66524279119897) (lf 114912724082829)) (node (node (lf 17043571204103) (lf 57731139051561) (lf 17043571204103) (lf 17043571204103)) (node (lf 127005875364007) (lf 3342685) (lf 127005875364007) (lf 127005875364007)) (lf 68723570810909) (lf 745559)) (node (node (lf 10182836931263069331460) (lf 8121147447) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 32988369076236) (lf 106115691389105) (lf 66526426865689))) (node (node (node (lf 11208417415) (lf 139103322218653) (lf 11208417415) (lf 11208417415)) (node (lf 102815008776331) (lf 7919616062) (lf 102815008776331) (lf 102815008776331)) (lf 7852171285) (lf 119310502125705)) (node (node (lf 13624500363) (lf 843877) (lf 13624500363) (lf 13624500363)) (node (lf 999903581552459918) (lf 3162419) (lf 999903581552459918) (lf 999903581552459918)) (lf 101716973658265) (lf 1695823)) (node (node (lf 87420906365067) (lf 16040943787) (lf 87420906365067) (lf 87420906365067)) (node (lf 468405150323867656) (lf 3211639) (lf 468405150323867656) (lf 468405150323867656)) (lf 139101174472861) (lf 7852433429)) (node (node (lf 1237015) (lf 66528305946681) (lf 1237015) (lf 1237015)) (lf 34637770743847) (lf 42336097181701) (lf 123709622493337)))) (node (node (node (node (lf 1106053) (lf 8255135819) (lf 1106053) (lf 1106053)) (node (lf 13745439023113) (lf 2056315) (lf 13745439023113) (lf 13745439023113)) (lf 96218744414351) (lf 1026937276964864197)) (node (node (lf 40134926082057) (lf 6510338079) (lf 40134926082057) (lf 40134926082057)) (node (lf 414364153013239820) (lf 3350935) (lf 414364153013239820) (lf 414364153013239820)) (lf 7986470967) (lf 12175256455500821782538)) (node (node (lf 81000833945388945089052676) (lf 16443547813) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229469349) (lf 3260741) (lf 125906229469349) (lf 125906229469349)) (lf 8254873627) (lf 131405532717199)) (node (node (lf 9346855575561) (lf 2007157) (lf 9346855575561) (lf 9346855575561)) (node (lf 58826892337163) (lf 1638472) (lf 58826892337163) (lf 58826892337163)) (lf 4228341791) (lf 6376054807))) (node (node (node (lf 10000343173) (lf 53332555817037) (lf 10000343173) (lf 10000343173)) (node (lf 119307280507029) (lf 2072701) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783057) (lf 12027736546106405347334)) (node (node (lf 92919001391241) (lf 1008928926708973774) (lf 92919001391241) (lf 92919001391241)) (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 51132458688581)) (node (node (lf 112711552835717) (lf 1108016365720617126) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 3195219) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311931) (lf 123709085573265)) (node (node (lf 792713258540826760) (lf 136905641205941) (lf 792713258540826760) (lf 792713258540826760)) (lf 1053944579064430763) (lf 864796144030826654) (lf 1777753))) (node (node (node (lf 2617368583) (lf 105181121517887267174711324) (lf 2617368583) (lf 2617368583)) (node (lf 50029859676187) (lf 16980549821) (lf 50029859676187) (lf 50029859676187)) (lf 1532087) (lf 57729259987013)) (node (node (lf 2885902347) (lf 141302345490649) (lf 2885902347) (lf 2885902347)) (node (lf 87421577519247) (lf 3309861) (lf 87421577519247) (lf 87421577519247)) (lf 66524279021593) (lf 14832738507)) (node (node (lf 43432789811215) (lf 66527500509225) (lf 43432789811215) (lf 43432789811215)) (node (lf 1035927981128999046) (lf 3162467) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 95509714816837451367415836) (lf 1794263)) (node (node (lf 99516339658901) (lf 13798705064517816729654) (lf 99516339658901) (lf 99516339658901)) (lf 95119232770189) (lf 141300197728441) (lf 66526426767385))) (node (node (node (lf 1122313) (lf 139103053652125) (lf 1122313) (lf 1122313)) (node (lf 981886983818403978) (lf 141304224555201) (lf 981886983818403978) (lf 981886983818403978)) (lf 12416622741) (lf 972891882211819716)) (node (node (lf 24740152582155) (lf 1892581) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140078370853) (lf 3309875) (lf 29140078370853) (lf 29140078370853)) (lf 136902151184553) (lf 51682348712006)) (node (node (lf 96216999387271) (lf 15772262573) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 3342711) (lf 97318121824393) (lf 97318121824393)) (lf 139100905906333) (lf 16443449557)) (node (node (lf 10256632915856673923078) (lf 545000433077911608) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 279249018239107086) (lf 55531042086981) (lf 136904298930377)))) (node (node (node (node (lf 1089541) (lf 14967087323) (lf 1089541) (lf 1089541)) (node (lf 48932092846103) (lf 68727732002907) (lf 48932092846103) (lf 48932092846103)) (lf 131404458746023) (lf 1630279)) (node (node (lf 84122371432583) (lf 6376054863) (lf 84122371432583) (lf 84122371432583)) (node (lf 103914386186381) (lf 3293449) (lf 103914386186381) (lf 103914386186381)) (lf 4353710855362368028694) (lf 120410416455883)) (node (node (lf 112709673787531) (lf 7047274567) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682631073957) (lf 3211591) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12685107355) (lf 131406606491791)) (node (node (lf 1140965388) (lf 66528306045013) (lf 1140965388) (lf 1140965388)) (node (lf 10994520702001000833034) (lf 2031736) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 4228243487) (lf 4353854988144777674774))) (node (node (node (lf 11074117765) (lf 51133398229021) (lf 11074117765) (lf 11074117765)) (node (lf 101715094446217) (lf 68727329235005) (lf 101715094446217) (lf 101715094446217)) (lf 106114751733905) (lf 127007486189767)) (node (node (lf 6198790635083801870468) (lf 1004422578034032798) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52228882915343) (lf 3227927) (lf 52228882915343) (lf 52228882915343)) (lf 31339772715033) (lf 50582702866500)) (node (node (lf 7527046280383705464964) (lf 66527500755017) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 3342675) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738221977645) (lf 123709085524113)) (node (node (lf 936845489248256136) (lf 139104664330421) (lf 936845489248256136) (lf 936845489248256136)) (lf 1417261) (lf 35738289143864) (lf 66526426882121))) (node (node (node (lf 4765048839) (lf 139103053766861) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426366930954) (lf 8255365215) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3825639461) (lf 468422744657674308)) (node (node (lf 10403029131) (lf 141302345474257) (lf 10403029131) (lf 10403029131)) (node (lf 122606218076303) (lf 3227943) (lf 122606218076303) (lf 122606218076303)) (lf 106115288719513) (lf 14832771277)) (node (node (lf 43433863536651) (lf 7181262891) (lf 43433863536651) (lf 43433863536651)) (node (lf 22542605918217) (lf 3309923) (lf 22542605918217) (lf 22542605918217)) (lf 103916399599773) (lf 5973385285)) (node (node (lf 117110136316053) (lf 136356019618006) (lf 117110136316053) (lf 117110136316053)) (lf 97318390243469) (lf 9445602264933595545776) (lf 123709622509769))) (node (node (node (lf 22541666164743) (lf 9298167940976811278492) (lf 22541666164743) (lf 22541666164743)) (node (lf 33537051025421) (lf 141304157438144) (lf 33537051025421) (lf 33537051025421)) (lf 16443220149) (lf 972891882211819656)) (node (node (lf 42334217674763) (lf 1876069) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528894308389) (lf 3277113) (lf 55528894308389) (lf 55528894308389)) (lf 9150449853405433594024) (lf 51682348679182)) (node (node (lf 113811198713999) (lf 16980222125) (lf 113811198713999) (lf 113811198713999)) (node (lf 6789194545579406164104) (lf 3244411) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564735) (lf 14832803989)) (node (node (lf 100615985504407) (lf 141303956299993) (lf 100615985504407) (lf 100615985504407)) (lf 34088014888974) (lf 11953940565910847266820) (lf 9150593986187843240136)))) (node (node (node (node (lf 4630585349) (lf 14967070923) (lf 4630585349) (lf 4630585349)) (node (lf 252215324504653832) (lf 8255135803) (lf 252215324504653832) (lf 252215324504653832)) (lf 8781505959783715651726) (lf 56630687899719)) (node (node (lf 110511187370119) (lf 105784551419033653416149022) (lf 110511187370119) (lf 110511187370119)) (node (lf 121506572181645) (lf 3326221) (lf 121506572181645) (lf 121506572181645)) (lf 16577405111) (lf 129207314800843)) (node (node (lf 86321394720901) (lf 6912794663) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (lf 16845889723) (lf 8781650092566125297806)) (node (node (lf 114908697059469) (lf 68727329169461) (lf 114908697059469) (lf 114908697059469)) (lf 102816082665643) (lf 106115691372719) (lf 14564384919))) (node (node (node (lf 13221798021) (lf 53332555767837) (lf 13221798021) (lf 13221798021)) (node (lf 972861642219094152) (lf 68727664771132) (lf 972861642219094152) (lf 972861642219094152)) (lf 864788446912512144) (lf 127007083520135)) (node (node (lf 1138699) (lf 53332622934104) (lf 1138699) (lf 1138699)) (node (lf 52231030431767) (lf 3162395) (lf 52231030431767) (lf 52231030431767)) (lf 35737953542169) (lf 414373501882368012)) (node (node (lf 1171471) (lf 7047258185) (lf 1171471) (lf 1171471)) (node (lf 100616656707719) (lf 3293529) (lf 100616656707719) (lf 100616656707719)) (lf 68723839311917) (lf 1008921229322158224)) (node (node (lf 29139004497941) (lf 1135041811574325428) (lf 29139004497941) (lf 29139004497941)) (lf 33538124849165) (lf 4362584120) (lf 66526963769429))) (node (node (node (lf 13355786375) (lf 139103322218709) (lf 13355786375) (lf 13355786375)) (node (lf 120407194837147) (lf 8188248158) (lf 120407194837147) (lf 120407194837147)) (lf 4094074901) (lf 468422744657657864)) (node (node (lf 11476787339) (lf 1153045214564942040) (lf 11476787339) (lf 11476787339)) (node (lf 122608365592727) (lf 3244331) (lf 122608365592727) (lf 122608365592727)) (lf 136901614297241) (lf 121509793800333)) (node (node (lf 43433863667727) (lf 1925323) (lf 43433863667727) (lf 43433863667727)) (node (lf 252224121671548936) (lf 3228021) (lf 252224121671548936) (lf 252224121671548936)) (lf 106115557138589) (lf 7852499029)) (node (node (lf 117110136283269) (lf 66528440393785) (lf 117110136283269) (lf 117110136283269)) (lf 12684992677) (lf 1153027620096901296) (lf 119311441666201))) (node (node (node (lf 22541129293829) (lf 53332690034767) (lf 22541129293829) (lf 22541129293829)) (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (lf 9002857885867424645268) (lf 58829174317131)) (node (node (lf 24740957921293) (lf 7852564549) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528357404677) (lf 3244349) (lf 55528357404677) (lf 55528357404677)) (lf 4094124075) (lf 131406606508239)) (node (node (lf 96217938911367) (lf 138554170245292) (lf 96217938911367) (lf 96217938911367)) (node (lf 828759099802173576) (lf 1179664) (lf 828759099802173576) (lf 828759099802173576)) (lf 35738356211759) (lf 9003002018649834291348)) (node (node (lf 118209782161559) (lf 136905641107641) (lf 118209782161559) (lf 118209782161559)) (lf 131403519221931) (lf 112713432342661) (lf 1794139))))) (node (node (node (node (node (lf 90117) (lf 6376087627) (lf 90117) (lf 90117)) (node (lf 963870386017198214) (lf 1121531563521802424) (lf 963870386017198214) (lf 963870386017198214)) (lf 131404458762415) (lf 117111747289221)) (node (node (lf 22541666230281) (lf 53332690001951) (lf 22541666230281) (lf 22541666230281)) (node (lf 414364153013288980) (lf 3293443) (lf 414364153013288980) (lf 414364153013288980)) (lf 7986421815) (lf 58829979639883)) (node (node (lf 42334217674757) (lf 1876165) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119098552453) (lf 3178821) (lf 95119098552453) (lf 95119098552453)) (lf 8254906427) (lf 113813078204559)) (node (node (lf 7600842263877932630150) (lf 131407344877742) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 58827026571307) (lf 1409068) (lf 58827026571307) (lf 58827026571307)) (lf 4362592287) (lf 5973401623))) (node (node (node (lf 4630683653) (lf 16846119067) (lf 4630683653) (lf 4630683653)) (node (lf 396347555212066824) (lf 138555311341786) (lf 396347555212066824) (lf 396347555212066824)) (lf 97318524526737) (lf 56630151012359)) (node (node (lf 92919001325701) (lf 123710025097375) (lf 92919001325701) (lf 92919001325701)) (node (lf 990895282651873420) (lf 3326223) (lf 990895282651873420) (lf 990895282651873420)) (lf 16577388711) (lf 1053962173263995018)) (node (node (lf 112711552868493) (lf 16577781959) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540153895) (lf 3293515) (lf 56628540153895) (lf 56628540153895)) (lf 1548349) (lf 114912858316945)) (node (node (lf 114908697043081) (lf 139104933028053) (lf 114908697043081) (lf 114908697043081)) (lf 129204227498123) (lf 864796144299327662) (lf 14430036119))) (node (node (node (lf 2617319431) (lf 51132995575837) (lf 2617319431) (lf 2617319431)) (node (lf 1269787) (lf 17249050845) (lf 1269787) (lf 1269787)) (lf 168229171806260) (lf 1035945575462789254)) (node (node (lf 1812062219) (lf 123710025212113) (lf 1812062219) (lf 1812062219)) (node (lf 423372451913875470) (lf 3178789) (lf 423372451913875470) (lf 423372451913875470)) (lf 35737953443865) (lf 121509793849541)) (node (node (lf 25839664226311) (lf 8121032777) (lf 25839664226311) (lf 25839664226311)) (node (lf 127005338427527) (lf 3244383) (lf 127005338427527) (lf 127005338427527)) (lf 68723570745373) (lf 185823505596500)) (node (node (lf 10182981059645284720644) (lf 7986798679) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 32988369027084) (lf 141300197744825) (lf 66526963769417))) (node (node (node (lf 13355901063) (lf 139103053717709) (lf 13355901063) (lf 13355901063)) (node (lf 120407194820747) (lf 67078128910398) (lf 120407194820747) (lf 120407194820747)) (lf 4279914871868140847124) (lf 114912455598217)) (node (node (lf 7453250302387237781643) (lf 876645) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 999903581552427150) (lf 3195187) (lf 999903581552427150) (lf 999903581552427150)) (lf 136901614280873) (lf 43435743043599)) (node (node (lf 96216999387275) (lf 16846250155) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716168335525) (lf 3252619) (lf 101716168335525) (lf 101716168335525)) (lf 103915996946589) (lf 4280059004650550493204)) (node (node (lf 17044108140551) (lf 545000433883349080) (lf 17044108140551) (lf 17044108140551)) (lf 25841409253391) (lf 55531042054213) (lf 136903762026697)))) (node (node (node (node (lf 1138821) (lf 6107521051) (lf 1138821) (lf 1138821)) (node (lf 48929945346069) (lf 8389615723) (lf 48929945346069) (lf 48929945346069)) (lf 131403384971431) (lf 1026932878649892996)) (node (node (lf 79790579942186610048679940) (lf 6376087631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 86322065875085) (lf 3178761) (lf 86322065875085) (lf 86322065875085)) (lf 3691307031) (lf 12175328513094859710474)) (node (node (lf 81000834017453136196747268) (lf 15369543845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125905424130181) (lf 3293509) (lf 125905424130181) (lf 125905424130181)) (lf 4501284810151336165402) (lf 131406606491847)) (node (node (lf 9346788458504) (lf 68727597867109) (lf 9346788458504) (lf 9346788458504)) (node (lf 32438747488267) (lf 1671244) (lf 32438747488267) (lf 32438747488267)) (lf 34638307647519) (lf 7986667591))) (node (node (node (lf 11074084997) (lf 68725987057755) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462601) (lf 68727732084829) (lf 101715094462601) (lf 101715094462601)) (lf 106114751766697) (lf 12027736550504451858438)) (node (node (lf 110511187435657) (lf 1008928926708973726) (lf 110511187435657) (lf 110511187435657)) (node (lf 17044242358287) (lf 3293461) (lf 17044242358287) (lf 17044242358287)) (lf 35737953558569) (lf 42336231399437)) (node (node (lf 112711552966797) (lf 8121032807) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628003266567) (lf 3227987) (lf 56628003266567) (lf 56628003266567)) (lf 33539064438813) (lf 123709085556937)) (node (node (lf 936828446616682632) (lf 136905641074869) (lf 936828446616682632) (lf 936828446616682632)) (lf 1053937981860438154) (lf 860289795624386718) (lf 53332287348809))) (node (node (node (lf 4764852231) (lf 123709890977997) (lf 4764852231) (lf 4764852231)) (node (lf 50031738707979) (lf 139104664395965) (lf 50031738707979) (lf 50031738707979)) (lf 12483739828) (lf 40136939708425)) (node (node (lf 5033385995) (lf 141302345490641) (lf 5033385995) (lf 5033385995)) (node (lf 105014032031895) (lf 3326245) (lf 105014032031895) (lf 105014032031895)) (lf 94300641436780481776877592) (lf 121509793849485)) (node (node (lf 43433863553039) (lf 1925227) (lf 43433863553039) (lf 43433863553039)) (node (lf 1035927981531652230) (lf 3195235) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115557187757) (lf 14631485652)) (node (node (lf 117108525703317) (lf 136905775440087) (lf 117108525703317) (lf 117108525703317)) (lf 11611234469) (lf 141300197728433) (lf 103971162662587912732344344))) (node (node (node (lf 13745036271623) (lf 9298167940976811344076) (lf 13745036271623) (lf 13745036271623)) (node (lf 981886983952621706) (lf 141303956119745) (lf 981886983952621706) (lf 981886983952621706)) (lf 16443187381) (lf 7969930299079227113608)) (node (node (lf 42332338626571) (lf 1925349) (lf 42332338626571) (lf 42332338626571)) (node (lf 24741763391493) (lf 3326259) (lf 24741763391493) (lf 24741763391493)) (lf 136902151184537) (lf 423381800648753166)) (node (node (lf 113809185431687) (lf 16980418765) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 9298023808194401697964) (lf 14564368533)) (node (node (lf 10256777044238889312262) (lf 544999333566283832) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 34088014921766) (lf 46734412128261) (lf 123709622395033)))) (node (node (node (node (lf 872488965) (lf 14832853195) (lf 872488965) (lf 872488965)) (node (lf 31337759285257) (lf 68727732002875) (lf 31337759285257) (lf 31337759285257)) (lf 7010555477762724118670) (lf 47834058006599)) (node (node (lf 92918464454791) (lf 52232641437727) (lf 92918464454791) (lf 92918464454791)) (node (lf 121506572230797) (lf 3178765) (lf 121506572230797) (lf 121506572230797)) (lf 12819308727) (lf 129206509478091)) (node (node (lf 95118293049483) (lf 7047274535) (lf 95118293049483) (lf 95118293049483)) (node (lf 1026915284316102788) (lf 3227975) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 16845873339) (lf 8781650092566125297862)) (node (node (lf 1140965384) (lf 66528306044981) (lf 1140965384) (lf 1140965384)) (node (lf 10994736874783114616842) (lf 2064508) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 96111964126363120197550110) (lf 14967054551))) (node (node (node (lf 13221601413) (lf 68725718605853) (lf 13221601413) (lf 13221601413)) (node (lf 119307280490633) (lf 68727664967772) (lf 119307280490633) (lf 119307280490633)) (lf 864788446912544936) (lf 113812943986823)) (node (node (lf 7379382255801213173892) (lf 1843297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 52231030431771) (lf 3277079) (lf 52231030431771) (lf 52231030431771)) (lf 66524279136297) (lf 414373501882368012)) (node (node (lf 7527046286980976582794) (lf 66527500754985) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617059377319) (lf 3178841) (lf 100617059377319) (lf 100617059377319)) (lf 35738221977629) (lf 1008921229322191048)) (node (node (lf 936845489248239752) (lf 1135043461982748884) (lf 936845489248239752) (lf 936845489248239752)) (lf 33538124898341) (lf 35738289143864) (lf 48934106505241))) (node (node (node (lf 9597689991) (lf 121510733389981) (lf 9597689991) (lf 9597689991)) (node (lf 10404369013426501148682) (lf 8255365183) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825639445) (lf 396356904081195016)) (node (node (lf 11476770955) (lf 141302345441489) (lf 11476770955) (lf 11476770955)) (node (lf 122608365592731) (lf 3260711) (lf 122608365592731) (lf 122608365592731)) (lf 136902151184567) (lf 121510062301325)) (node (node (lf 25840603750407) (lf 67077390549034) (lf 25840603750407) (lf 25840603750407)) (node (lf 31338833174537) (lf 3342691) (lf 31338833174537) (lf 31338833174537)) (lf 139100906021037) (lf 7852466261)) (node (node (lf 99516339626117) (lf 136356019486902) (lf 99516339626117) (lf 99516339626117)) (lf 11879686309) (lf 1153027620231151800) (lf 136904298930391))) (node (node (node (lf 40133852209159) (lf 9298154428528259072156) (lf 40133852209159) (lf 40133852209159)) (node (lf 51129237069837) (lf 3162371) (lf 51129237069837) (lf 51129237069837)) (lf 12148056213) (lf 972891882211803272)) (node (node (lf 15944059559941) (lf 7852597349) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528088969221) (lf 3309881) (lf 55528088969221) (lf 55528088969221)) (lf 9150418326558640242840) (lf 423381800648753166)) (node (node (lf 96217938911371) (lf 138554170441932) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802173604) (lf 3277179) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738356244527) (lf 16443416773)) (node (node (lf 118208171548823) (lf 141303956299961) (lf 118208171548823) (lf 118208171548823)) (lf 279249018239107086) (lf 11953940565911115702276) (lf 8265118743802991411352)))) (node (node (node (node (lf 1409392645) (lf 16846151899) (lf 1409392645) (lf 1409392645)) (node (lf 396330512580509704) (lf 13946297033705294348346) (lf 396330512580509704) (lf 396330512580509704)) (lf 8781505959783715618958) (lf 47833655336967)) (node (node (lf 110512261111943) (lf 123710025195727) (lf 110512261111943) (lf 110512261111943)) (node (lf 121508719730837) (lf 3211535) (lf 121508719730837) (lf 121508719730837)) (lf 12819292327) (lf 120410416439435)) (node (node (lf 95117487743109) (lf 531481937547149350) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724216359) (lf 3162443) (lf 30239724216359) (lf 30239724216359)) (lf 12550758555) (lf 8781650092566125265038)) (node (node (lf 97316511015049) (lf 13724936103172250566708) (lf 97316511015049) (lf 97316511015049)) (lf 96218878664843) (lf 106115691372703) (lf 14967038151))) (node (node (node (lf 7231862348606289805445) (lf 68725987057741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972878684850667668) (lf 68727262117948) (lf 972878684850667668) (lf 972878684850667668)) (lf 864788446778294416) (lf 127008023109831)) (node (node (lf 1006739467) (lf 53332622934104) (lf 1006739467) (lf 1006739467)) (node (lf 52231030431759) (lf 3244315) (lf 52231030431759) (lf 52231030431759)) (lf 66524816023605) (lf 50582702817292)) (node (node (lf 17043571204107) (lf 7047258153) (lf 17043571204107) (lf 17043571204107)) (node (lf 127005875314855) (lf 3342681) (lf 127005875314855) (lf 127005875314855)) (lf 68723839311901) (lf 1008921229187940496)) (node (node (lf 46731190542357) (lf 2023543) (lf 46731190542357) (lf 46731190542357)) (lf 270240719472721932) (lf 4362567736) (lf 53332287332377))) (node (node (node (lf 10134610055) (lf 123709890928797) (lf 10134610055) (lf 10134610055)) (node (lf 102814874558603) (lf 8188248126) (lf 102814874558603) (lf 102814874558603)) (lf 7852236853) (lf 119310502125765)) (node (node (lf 13624270987) (lf 1153045214564942032) (lf 13624270987) (lf 13624270987)) (node (lf 855771350710796430) (lf 3260715) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115288703145) (lf 13758931085)) (node (node (lf 81604190059559036492267526) (lf 1925291) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 468405150323884068) (lf 3277173) (lf 468405150323884068) (lf 468405150323884068)) (lf 139101174472885) (lf 6241820693)) (node (node (lf 954848893111279748) (lf 66528440164409) (lf 954848893111279748) (lf 954848893111279748)) (lf 11611185293) (lf 1613893) (lf 136903762043033))) (node (node (node (lf 40133315338245) (lf 6510338139) (lf 40133315338245) (lf 40133315338245)) (node (lf 51131384569877) (lf 3227907) (lf 51131384569877) (lf 51131384569877)) (lf 1499191) (lf 43435877294091)) (node (node (lf 42333143965709) (lf 7852564517) (lf 42333143965709) (lf 42333143965709)) (node (lf 10773348923201055662084) (lf 3309885) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4094124059) (lf 122609573945487)) (node (node (lf 113810124955783) (lf 138553767592108) (lf 113810124955783) (lf 113810124955783)) (node (lf 828759099802157192) (lf 1245208) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356211743) (lf 1761367)) (node (node (lf 100615985488007) (lf 141303956054201) (lf 100615985488007) (lf 100615985488007)) (lf 105015240155303) (lf 125908377215173) (lf 6376104027))))) (node (node (node (node (node (lf 90119) (lf 8255168603) (lf 90119) (lf 90119)) (node (lf 963870386419851398) (lf 1153058410315055288) (lf 963870386419851398) (lf 963870386419851398)) (lf 131403519221903) (lf 125907840311429)) (node (node (lf 40133852274697) (lf 6510338127) (lf 40133852274697) (lf 40133852274697)) (node (lf 414364153013288972) (lf 3318163) (lf 414364153013288972) (lf 414364153013288972)) (lf 4228309031) (lf 58829174300683)) (node (node (lf 42334217805837) (lf 1876133) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692598437) (lf 3195205) (lf 125905692598437) (lf 125905692598437)) (lf 3959775259) (lf 131406606491851)) (node (node (lf 7600842271574514024582) (lf 131407344681134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 32438613270539) (lf 1425454) (lf 32438613270539) (lf 32438613270539)) (lf 34638576082975) (lf 6376054855))) (node (node (node (lf 4630814725) (lf 9224371956933029609626) (lf 4630814725) (lf 4630814725)) (node (lf 84122774184073) (lf 138555311341754) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783081) (lf 56630687883271)) (node (node (lf 110511187370117) (lf 122610245034143) (lf 110511187370117) (lf 110511187370117)) (node (lf 8117414155484147122316) (lf 3178773) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16577388695) (lf 1053962173398212746)) (node (node (lf 95118293049477) (lf 16577781927) (lf 95118293049477) (lf 95118293049477)) (node (lf 56627600613383) (lf 3342667) (lf 56627600613383) (lf 56627600613383)) (lf 35738222026797) (lf 123709085573321)) (node (node (lf 114910844559501) (lf 139104933028021) (lf 114910844559501) (lf 114910844559501)) (lf 102816082649227) (lf 864796144299327646) (lf 16577650839))) (node (node (node (lf 4764803079) (lf 68725718556701) (lf 4764803079) (lf 4764803079)) (node (lf 17044376608779) (lf 17249050813) (lf 17044376608779) (lf 17044376608779)) (lf 1499317) (lf 1035945575865442438)) (node (node (lf 2885804043) (lf 141302345490653) (lf 2885804043) (lf 2885804043)) (node (lf 423372451913842702) (lf 3227941) (lf 423372451913842702) (lf 423372451913842702)) (lf 66524816023593) (lf 13758980293)) (node (node (lf 43431850270727) (lf 8121032745) (lf 43431850270727) (lf 43431850270727)) (node (lf 819750800968704134) (lf 3318163) (lf 819750800968704134) (lf 819750800968704134)) (lf 95507501207548606221221916) (lf 1761493)) (node (node (lf 10182981059645553156100) (lf 7986798647) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 11879686315) (lf 141300197744817) (lf 53332287234073))) (node (node (node (lf 13356032135) (lf 121510330736797) (lf 13356032135) (lf 13356032135)) (node (lf 120409073901723) (lf 141304224751841) (lf 120409073901723) (lf 120409073901723)) (lf 12685090997) (lf 119310502109321)) (node (node (lf 1155085) (lf 876647) (lf 1155085) (lf 1155085)) (node (lf 8191210140077751713934) (lf 3227955) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614280857) (lf 52232104534031)) (node (node (lf 113809185431691) (lf 16980467917) (lf 113809185431691) (lf 113809185431691)) (node (lf 92919941079177) (lf 3277175) (lf 92919941079177) (lf 92919941079177)) (lf 139100905971885) (lf 14832836821)) (node (node (lf 30238650343447) (lf 545000433883349048) (lf 30238650343447) (lf 30238650343447)) (lf 34637770743823) (lf 46734143692805) (lf 119311307448473)))) (node (node (node (node (lf 1138823) (lf 8255135771) (lf 1138823) (lf 1138823)) (node (lf 31337759301641) (lf 8389615707) (lf 31337759301641) (lf 31337759301641)) (lf 131404458746027) (lf 1026937276696404100)) (node (node (lf 79791760533807327459983364) (lf 52232909873183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103914386186389) (lf 3211529) (lf 103914386186389) (lf 103914386186389)) (lf 7986405415) (lf 12175328519691929477130)) (node (node (lf 86321394720907) (lf 1892455) (lf 86321394720907) (lf 86321394720907)) (node (lf 125906229502117) (lf 3342661) (lf 125906229502117) (lf 125906229502117)) (lf 12819341499) (lf 122609439662223)) (node (node (lf 9346788458504) (lf 68727597867093) (lf 9346788458504) (lf 9346788458504)) (node (lf 58827831894059) (lf 1687630) (lf 58827831894059) (lf 58827831894059)) (lf 4228309039) (lf 5839052823))) (node (node (node (lf 13221568645) (lf 53332555816989) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507017) (lf 68727732084797) (lf 119307280507017) (lf 119307280507017)) (lf 97318390276241) (lf 12027736550504854511622)) (node (node (lf 110512261177481) (lf 1008928926708908190) (lf 110512261177481) (lf 110512261177481)) (node (lf 34636696870935) (lf 3326229) (lf 34636696870935) (lf 34636696870935)) (lf 35737953558553) (lf 51132458688525)) (node (node (lf 6346382602072256233604) (lf 7047274569) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540137479) (lf 3277139) (lf 56628540137479) (lf 56628540137479)) (lf 68723570860077) (lf 114912724066449)) (node (node (lf 7674638247921714299016) (lf 139104664461525) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1053944578930204810) (lf 1581121) (lf 66526963769431))) (node (node (node (lf 2617434119) (lf 139103322218715) (lf 2617434119) (lf 2617434119)) (node (lf 10404224882845128286218) (lf 16980353213) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1482805) (lf 48933166964745)) (node (node (lf 5033517067) (lf 123709890961617) (lf 5033517067) (lf 5033517067)) (node (lf 122606218076311) (lf 3162407) (lf 122606218076311) (lf 122606218076311)) (lf 94300641405253634983526424) (lf 13758980237)) (node (node (lf 25840603750411) (lf 8255266891) (lf 25840603750411) (lf 25840603750411)) (node (lf 1384489) (lf 3228003) (lf 1384489) (lf 1384489)) (lf 106115557187741) (lf 1744981)) (node (node (lf 99516071190661) (lf 136905775440055) (lf 99516071190661) (lf 99516071190661)) (lf 12684992683) (lf 141300197695665) (lf 103972048137830297584173080))) (node (node (node (lf 22541129293831) (lf 8265136760400524181660) (lf 22541129293831) (lf 22541129293831)) (node (lf 1286173) (lf 141304157634784) (lf 1286173) (lf 1286173)) (lf 12685058213) (lf 936859236700815496)) (node (node (lf 24740957888523) (lf 1925351) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528357437477) (lf 3178809) (lf 55528357437477) (lf 55528357437477)) (lf 136901614182553) (lf 43435675926542)) (node (node (lf 96217938927759) (lf 16980418733) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121808009) (lf 3195259) (lf 97318121808009) (lf 97318121808009)) (lf 9298023808194401697948) (lf 14832804037)) (node (node (lf 10256777044239291965446) (lf 136905775554777) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 25841342136334) (lf 55530505150469) (lf 136904298930329)))) (node (node (node (node (lf 1409359877) (lf 16846135515) (lf 1409359877) (lf 1409359877)) (node (lf 48929945329673) (lf 8255266907) (lf 48929945329673) (lf 48929945329673)) (lf 8781505959783715651750) (lf 56630151028807)) (node (node (lf 110510650499207) (lf 6376054815) (lf 110510650499207) (lf 110510650499207)) (node (lf 121508719730843) (lf 3244301) (lf 121508719730843) (lf 121508719730843)) (lf 12416639143) (lf 113813212455051)) (node (node (lf 112710479093899) (lf 7986798663) (lf 112710479093899) (lf 112710479093899)) (node (lf 1026919682362613892) (lf 3260743) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12819325099) (lf 8191291231262545068174)) (node (node (lf 1140949000) (lf 68727329300565) (lf 1140949000) (lf 1140949000)) (lf 10994736881380184383498) (lf 106115691405487) (lf 14564384967))) (node (node (node (lf 11074183301) (lf 53332555767885) (lf 11074183301) (lf 11074183301)) (node (lf 119309428007061) (lf 68727664967740) (lf 119309428007061) (lf 119309428007061)) (lf 797232803100295312) (lf 127008023060679)) (node (node (lf 7379454313395251101828) (lf 53332690051161) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34636696838159) (lf 3293463) (lf 34636696838159) (lf 34636696838159)) (lf 66524279136281) (lf 42336164282380)) (node (node (lf 7527046286980775231620) (lf 57731273269289) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218610196615) (lf 3211609) (lf 96218610196615) (lf 96218610196615)) (lf 68723839311925) (lf 941365585509941392)) (node (node (lf 1220629) (lf 1135043461982748852) (lf 1220629) (lf 1220629)) (lf 24741897609229) (lf 35738289143864) (lf 66526426882073))) (node (node (node (lf 10134560903) (lf 139103053766813) (lf 10134560903) (lf 10134560903)) (node (lf 87421711769739) (lf 8255168575) (lf 87421711769739) (lf 87421711769739)) (lf 7852204085) (lf 468414498119122952)) (node (node (lf 13624254603) (lf 9445746397716005191888) (lf 13624254603) (lf 13624254603)) (node (lf 105014031999119) (lf 3309863) (lf 105014031999119) (lf 105014031999119)) (lf 101717107875993) (lf 14027432077)) (node (node (lf 43432789794823) (lf 1958123) (lf 43432789794823) (lf 43432789794823)) (node (lf 31338833158153) (lf 3285391) (lf 31338833158153) (lf 31338833158153)) (lf 139100906021021) (lf 5973385237)) (node (node (lf 117108525670533) (lf 135805122822326) (lf 117108525670533) (lf 117108525670533)) (lf 12685025453) (lf 1153027620231151792) (lf 123709622509721))) (node (node (node (lf 40134925950983) (lf 9298167940976408625308) (lf 40134925950983) (lf 40134925950983)) (node (lf 51131384569883) (lf 3187075) (lf 51131384569883) (lf 51131384569883)) (lf 16443154597) (lf 1663051)) (node (node (lf 24740152582149) (lf 7047258181) (lf 24740152582149) (lf 24740152582149)) (node (lf 29140078338053) (lf 3326265) (lf 29140078338053) (lf 29140078338053)) (lf 1531963) (lf 131405666967755)) (node (node (lf 113810124955787) (lf 138554170441900) (lf 113810124955787) (lf 113810124955787)) (node (lf 792726454291169416) (lf 3309947) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356244511) (lf 14295802005)) (node (node (lf 100615582834823) (lf 141303956283609) (lf 100615582834823) (lf 100615582834823)) (lf 97318524510375) (lf 117111747322053) (lf 9150593986187843240088)))) (node (node (node (node (lf 2483134469) (lf 14967070875) (lf 2483134469) (lf 2483134469)) (node (lf 396347555212083220) (lf 139105067163867) (lf 396347555212083220) (lf 396347555212083220)) (lf 8781505959233624260750) (lf 56629748359175)) (node (node (lf 84122371432581) (lf 123710025195679) (lf 84122371432581) (lf 84122371432581)) (node (lf 846763051944411276) (lf 3244303) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819292311) (lf 129206509461643)) (node (node (lf 112709673787525) (lf 16577847527) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841275035655) (lf 3195211) (lf 25841275035655) (lf 25841275035655)) (lf 16845856939) (lf 8781650092016033906830)) (node (node (lf 114908697059465) (lf 13724918087123332661300) (lf 114908697059465) (lf 114908697059465)) (lf 129204361732267) (lf 106115691307167) (lf 16577716439))) (node (node (node (lf 1105927) (lf 53332555702301) (lf 1105927) (lf 1105927)) (node (lf 7969822186296669536392) (lf 17249050875) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 450613) (lf 118211393151111)) (node (node (lf 1812045835) (lf 6510329948) (lf 1812045835) (lf 1812045835)) (node (lf 279240221072211982) (lf 3277083) (lf 279240221072211982) (lf 279240221072211982)) (lf 31339638497305) (lf 114912724082885)) (node (node (lf 25839664226315) (lf 66527500738633) (lf 25839664226315) (lf 25839664226315)) (node (lf 127004935774343) (lf 3244381) (lf 127004935774343) (lf 127004935774343)) (lf 33538661785629) (lf 712789)) (node (node (lf 46730922074117) (lf 8121147495) (lf 46730922074117) (lf 46730922074117)) (lf 32988369076260) (lf 106115691421873) (lf 66526426865737))) (node (node (node (lf 11208351879) (lf 139103322218701) (lf 11208351879) (lf 11208351879)) (node (lf 120407060603019) (lf 67078128910398) (lf 120407060603019) (lf 120407060603019)) (lf 3557072917) (lf 110514274869385)) (node (node (lf 11476885643) (lf 1153045214564909264) (lf 11476885643) (lf 11476885643)) (node (lf 999886538786652302) (lf 3309867) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288703129) (lf 14832738445)) (node (node (lf 81605370651179753903570950) (lf 16846282987) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 468396903785332744) (lf 3309941) (lf 468396903785332744) (lf 468396903785332744)) (lf 106115557073053) (lf 7852433477)) (node (node (lf 954862087250813060) (lf 66528306077785) (lf 954862087250813060) (lf 954862087250813060)) (lf 6936768500368374268044) (lf 46734412161093) (lf 123709622493385))) (node (node (node (lf 22541666164741) (lf 53332690034719) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569869) (lf 3252619) (lf 51131384569869) (lf 51131384569869)) (lf 4228325431) (lf 58829979623499)) (node (node (lf 42334217707533) (lf 6778560549) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348927599102173188) (lf 3211583) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254890043) (lf 131405666967695)) (node (node (lf 113811198697607) (lf 131407411798191) (lf 113811198697607) (lf 113811198697607)) (node (lf 1400875) (lf 1277980) (lf 1400875) (lf 1400875)) (lf 4362592311) (lf 6376071255)) (node (node (lf 118208171532423) (lf 1153058410315284696) (lf 118208171532423) (lf 118208171532423)) (lf 97318524477583) (lf 117111478853765) (lf 6241869899))))) (node (node (node (node (node (lf 141837671120900) (lf 6376087579) (lf 141837671120900) (lf 141837671120900)) (node (lf 1253401) (lf 1153058410180837560) (lf 1253401) (lf 1253401)) (lf 105015105904807) (lf 125908377182341)) (node (node (lf 40134926016521) (lf 53332689936415) (lf 40134926016521) (lf 40134926016521)) (node (lf 3394471141484863324172) (lf 3326211) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 4228309015) (lf 58829979607051)) (node (node (lf 80999653353768227677749252) (lf 16443547845) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517145063557) (lf 3227973) (lf 99517145063557) (lf 99517145063557)) (lf 8254873643) (lf 122609439694991)) (node (node (lf 1187857) (lf 131407076245678) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 1572928) (lf 58827831877675) (lf 58827831877675)) (lf 4228341807) (lf 7986733143))) (node (node (node (lf 9463472261) (lf 1810525) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462613) (lf 138004414546106) (lf 101715094462613) (lf 101715094462613)) (lf 97318524493969) (lf 12027664488512367419398)) (node (node (lf 110512261111941) (lf 122609976598687) (lf 110512261111941) (lf 110512261111941)) (node (lf 990895282651824268) (lf 3227925) (lf 990895282651824268) (lf 990895282651824268)) (lf 9076653869361651826838) (lf 1679437)) (node (node (lf 112710479093893) (lf 15503777959) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239724199943) (lf 3162451) (lf 30239724199943) (lf 30239724199943)) (lf 35738222026781) (lf 114912858284177)) (node (node (lf 114910844559497) (lf 136905641205973) (lf 114910844559497) (lf 114910844559497)) (lf 129205167055019) (lf 864796144299262110) (lf 9076798002144061472918))) (node (node (node (lf 1543626759) (lf 68725718491165) (lf 1543626759) (lf 1543626759)) (node (lf 32437673631771) (lf 141304224522429) (lf 32437673631771) (lf 32437673631771)) (lf 1532085) (lf 1646665)) (node (node (lf 5033287691) (lf 123710025179345) (lf 5033287691) (lf 5033287691)) (node (lf 3468267126078467915790) (lf 3260709) (lf 3468267126078467915790) (lf 3468267126078467915790)) (lf 66524816023577) (lf 112713566560397)) (node (node (lf 25840603766799) (lf 7047028777) (lf 25840603766799) (lf 25840603766799)) (node (lf 1035923583082487942) (lf 3342687) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 95509714830349899919687708) (lf 1794261)) (node (node (lf 86321931657349) (lf 7986667575) (lf 86321931657349) (lf 86321931657349)) (lf 103915460059301) (lf 106115557171377) (lf 66526963769369))) (node (node (node (lf 7305658333200028598407) (lf 139103053717661) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 981871590655615114) (lf 141304224751809) (lf 981871590655615114) (lf 981871590655615114)) (lf 12416622757) (lf 119311039013001)) (node (node (lf 15944059559947) (lf 194620672491620) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351717) (lf 3277107) (lf 1351717) (lf 1351717)) (lf 106115288604825) (lf 52232104501263)) (node (node (lf 87420906365063) (lf 16980467885) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222823) (lf 3309943) (lf 101716705222823) (lf 101716705222823)) (lf 139100905971869) (lf 14564368581)) (node (node (lf 47830836387863) (lf 545000433883217976) (lf 47830836387863) (lf 47830836387863)) (lf 34637770711055) (lf 55530236715013) (lf 136903762026649)))) (node (node (node (node (lf 9262121092) (lf 4501428942933745811482) (lf 9262121092) (lf 9262121092)) (node (lf 48929945346057) (lf 8389615675) (lf 48929945346057) (lf 48929945346057)) (lf 131403384971407) (lf 1026937276964839556)) (node (node (lf 79791760605869319544422404) (lf 6376087583) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121506572230805) (lf 3260681) (lf 121506572230805) (lf 121506572230805)) (lf 7986405399) (lf 12175328519692063694858)) (node (node (lf 95117487743115) (lf 7986815079) (lf 95117487743115) (lf 95117487743115)) (node (lf 125905692565637) (lf 3162439) (lf 125905692565637) (lf 125905692565637)) (lf 12685107371) (lf 131405532684431)) (node (node (lf 9346788458504) (lf 68727597867061) (lf 9346788458504) (lf 9346788458504)) (node (lf 58827026554891) (lf 1835104) (lf 58827026554891) (lf 58827026554891)) (lf 4228309023) (lf 7986667543))) (node (node (node (lf 10000375941) (lf 68725718605901) (lf 10000375941) (lf 10000375941)) (node (lf 119309428007063) (lf 68727731888189) (lf 119309428007063) (lf 119309428007063)) (lf 106114751766673) (lf 118211393167559)) (node (node (lf 110512261243017) (lf 1008928926440472734) (lf 110512261243017) (lf 110512261243017)) (node (lf 34636696870927) (lf 3211543) (lf 34636696870927) (lf 34636696870927)) (lf 66524816023607) (lf 51132458639373)) (node (node (lf 7526974222789667537028) (lf 7047274537) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912192706764806) (lf 3293523) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723570860061) (lf 123709085556881)) (node (node (lf 936845489248256140) (lf 139104664461493) (lf 936845489248256140) (lf 936845489248256140)) (lf 1053944579064422538) (lf 35738356260921) (lf 53332287348761))) (node (node (node (lf 4764917767) (lf 123709890977949) (lf 4764917767) (lf 4764917767)) (node (lf 10404368998033204142090) (lf 9445872513900345000124) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 4094107701) (lf 48933166948361)) (node (node (lf 9597722763) (lf 141302345474265) (lf 9597722763) (lf 9597722763)) (node (lf 105014032031887) (lf 3211559) (lf 105014032031887) (lf 105014032031887)) (lf 106115288719529) (lf 121510062301381)) (node (node (lf 43432789794827) (lf 8255266859) (lf 43432789794827) (lf 43432789794827)) (node (lf 31338833174565) (lf 3260771) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472891) (lf 6241853525)) (node (node (lf 117108257235077) (lf 136905775308983) (lf 117108257235077) (lf 117108257235077)) (lf 11611234445) (lf 869299194305118384) (lf 103972048106303450790821912))) (node (node (node (lf 40133315338247) (lf 9298167940976811344028) (lf 40133315338247) (lf 40133315338247)) (node (lf 15944730714125) (lf 141304157634752) (lf 15944730714125) (lf 15944730714125)) (lf 12685058197) (lf 972888033719779464)) (node (node (lf 42333143932939) (lf 15705358564) (lf 42333143932939) (lf 42333143932939)) (node (lf 29139809902597) (lf 3211577) (lf 29139809902597) (lf 29139809902597)) (lf 7084382990303170461848) (lf 51682348711950)) (node (node (lf 113810124972175) (lf 15369609389) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716168319113) (lf 3219847) (lf 101716168319113) (lf 101716168319113)) (lf 9298010295745849426076) (lf 16443482325)) (node (node (lf 87421443301511) (lf 136905775554745) (lf 87421443301511) (lf 87421443301511)) (lf 34088014921742) (lf 55531042021381) (lf 136903761928345)))) (node (node (node (node (lf 2483101701) (lf 14832853147) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846089) (lf 8255266875) (lf 48932092846089) (lf 48932092846089)) (lf 8781442908838841073806) (lf 43435608825863)) (node (node (lf 92919001325703) (lf 6375989279) (lf 92919001325703) (lf 92919001325703)) (node (lf 103914386137229) (lf 3260685) (lf 103914386137229) (lf 103914386137229)) (lf 12416639127) (lf 120410282221707)) (node (node (lf 112711552835723) (lf 7986798631) (lf 112711552835723) (lf 112711552835723)) (node (lf 1026919682631049348) (lf 3293511) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12819325083) (lf 8781587041621250719886)) (node (node (lf 97316511015053) (lf 68727329300533) (lf 97316511015053) (lf 97316511015053)) (lf 10994736881380318601226) (lf 106115691405471) (lf 16577667287))) (node (node (node (lf 13221666949) (lf 68725987057749) (lf 13221666949) (lf 13221666949)) (node (lf 828746454143238280) (lf 563017031415988284) (lf 828746454143238280) (lf 828746454143238280)) (lf 864788446912544912) (lf 118210990497927)) (node (node (lf 7379454317793297612932) (lf 53332622934104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52228882882575) (lf 3326231) (lf 52228882882575) (lf 52228882882575)) (lf 35737953542185) (lf 50582702866444)) (node (node (lf 7527046286980976582788) (lf 8121032805) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127005338443943) (lf 3277145) (lf 127005338443943) (lf 127005338443943)) (lf 35738221912093) (lf 1008921229322190992)) (node (node (lf 15944596496389) (lf 1117027413064843444) (lf 15944596496389) (lf 15944596496389)) (lf 33538124898317) (lf 4362584124) (lf 53332287332425))) (node (node (node (lf 11208302727) (lf 123709890928845) (lf 11208302727) (lf 11208302727)) (node (lf 102815008792731) (lf 7986733119) (lf 102815008792731) (lf 102815008792731)) (lf 4094074917) (lf 468422744657674248)) (node (node (lf 10403045515) (lf 1013431976714764496) (lf 10403045515) (lf 10403045515)) (node (lf 122606218043535) (lf 3326247) (lf 122606218043535) (lf 122606218043535)) (lf 136901614297257) (lf 14832738501)) (node (node (lf 43433863536647) (lf 2056427) (lf 43433863536647) (lf 43433863536647)) (node (lf 57728185999369) (lf 3178869) (lf 57728185999369) (lf 57728185999369)) (lf 106115557138605) (lf 6241820741)) (node (node (lf 117110136348821) (lf 2039929) (lf 117110136348821) (lf 117110136348821)) (lf 11879686285) (lf 1153027620231119024) (lf 136903762043081))) (node (node (node (lf 13745036271621) (lf 1826911) (lf 13745036271621) (lf 13745036271621)) (node (lf 33537050976269) (lf 3195139) (lf 33537050976269) (lf 33537050976269)) (lf 16443154581) (lf 50033081294923)) (node (node (lf 42332338626565) (lf 7047258149) (lf 42332338626565) (lf 42332338626565)) (node (lf 55528894341157) (lf 3178813) (lf 55528894341157) (lf 55528894341157)) (lf 4228358203) (lf 114912858267791)) (node (node (lf 113811198697611) (lf 128658162942124) (lf 113811198697611) (lf 113811198697611)) (node (lf 828755251310133384) (lf 3342715) (lf 828755251310133384) (lf 828755251310133384)) (lf 4362592315) (lf 16443416725)) (node (node (lf 118207768879239) (lf 141303956283577) (lf 118207768879239) (lf 118207768879239)) (lf 97318524510351) (lf 125907840344261) (lf 9150562459341049888920)))) (node (node (node (node (lf 4630618117) (lf 16846119115) (lf 4630618117) (lf 4630618117)) (node (lf 3246879172297385738248) (lf 139105067163835) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318524526761) (lf 56630687948871)) (node (node (lf 92918464454789) (lf 123710025162959) (lf 92918464454789) (lf 92918464454789)) (node (lf 990878240020267148) (lf 3260687) (lf 990878240020267148) (lf 990878240020267148)) (lf 16577454263) (lf 1053962173398221003)) (node (node (lf 95118293082253) (lf 16040911047) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003282983) (lf 3244363) (lf 56628003282983) (lf 56628003282983)) (lf 16845856923) (lf 114912858317001)) (node (node (lf 114910844559503) (lf 13724936101521842143284) (lf 114910844559503) (lf 114910844559503)) (lf 102815948431499) (lf 105015911243935) (lf 14967038103))) (node (node (node (lf 1006706695) (lf 68725987057693) (lf 1006706695) (lf 1006706695)) (node (lf 972878684850667656) (lf 16980599029) (lf 972878684850667656) (lf 972878684850667656)) (lf 483381) (lf 127007486173319)) (node (node (lf 2885787659) (lf 6510329944) (lf 2885787659) (lf 2885787659)) (node (lf 423355409148067854) (lf 3293467) (lf 423355409148067854) (lf 423355409148067854)) (lf 66524279119913) (lf 14027432139)) (node (node (lf 43431850270731) (lf 66527500738601) (lf 43431850270731) (lf 43431850270731)) (node (lf 100617059360903) (lf 3277149) (lf 100617059360903) (lf 100617059360903)) (lf 68723570810925) (lf 745557)) (node (node (lf 46732801122309) (lf 8121147479) (lf 46732801122309) (lf 46732801122309)) (lf 24741830492172) (lf 141300197744829) (lf 48933972287513))) (node (node (node (lf 13355835527) (lf 123709890863261) (lf 13355835527) (lf 13355835527)) (node (lf 120409073885339) (lf 8188051518) (lf 120409073885339) (lf 120409073885339)) (lf 7852171301) (lf 114912455614601)) (node (node (lf 13624369291) (lf 1153045214430691536) (lf 13624369291) (lf 13624369291)) (node (lf 999903581552459926) (lf 3326251) (lf 999903581552459926) (lf 999903581552459926)) (lf 136902151184565) (lf 8117504253868195217548)) (node (node (lf 81605370723245044522893318) (lf 16040943819) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 468405150323884040) (lf 3342709) (lf 468405150323884040) (lf 468405150323884040)) (lf 139101174472877) (lf 5704818709)) (node (node (lf 954862087519248516) (lf 66528306077753) (lf 954862087519248516) (lf 954862087519248516)) (lf 1433647) (lf 55530505183301) (lf 136904298930389))) (node (node (node (lf 40133852209157) (lf 53332690001999) (lf 40133852209157) (lf 40133852209157)) (node (lf 270231922305826828) (lf 3260675) (lf 270231922305826828) (lf 270231922305826828)) (lf 3825655847) (lf 50032947060747)) (node (node (lf 24740957888517) (lf 522474738158174244) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348927599370608644) (lf 3244351) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4228341803) (lf 122609439695047)) (node (node (lf 113811198828687) (lf 131407143362735) (lf 113811198828687) (lf 113811198828687)) (node (lf 32438747504683) (lf 1294366) (lf 32438747504683) (lf 32438747504683)) (lf 35738356146207) (lf 5973401671)) (node (node (lf 118209782210711) (lf 1153058410315284664) (lf 118209782210711) (lf 118209782210711)) (lf 131403519221927) (lf 125907571875973) (lf 8255152219))))))
set_option maxRecDepth 524288 in
private def p649810 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c4384c83964e070a640c04506b931fe0038a9318fb2dac5394c7b8f1207aa63cc57f1709281611d8c31094a2812633cc67012206ca63bc39d170931d64c48a3a98e71c545c64c1b8122306a635cc6b186131a66348b7a98e30c641f84c6f82ce003a619c093186531b61be80e298d71d943a54c698fb607cc11d4c67835e06cc0b08c1a98cb1d943b78a0698c72f942698c2a948b29145c94c37986e2e0a630c919065d2afe5a28abe980b05240c9426f8a1a112a0e0c26f16fa07040da80e504860a7c4308b93180a0a7262fc5830b6d31763d487c911ba1cc45c44c0988ca14346044c5b96c22722625c25118961d0a62cc4a714f72e041998b84922329ec00346538cb2194c488862c9893001c1288c4914f5315e2a6855908952b065448ac098ab2bdc2a44c53967a2122628cb631655313e1e38372989b160c2da4c4b965631265b18aba987b2a4c0844a7594ea13d4570cae1088507060e0826f16fa06d40728243053e0a7461e8b93180b148c41380bd00363012623caa9188b2edc0034b278e862a945b58b26988708e424b824098832dac5704ab996d62ae2057c0af170130f62b48869170603f45c54c3b83c20882614c7a50f3a0b7a60bc9ff0f2e281a605c4a90b752a9e3d488c094fb01c41104a4b940a2e42523c7c71181093653a8b270e850706072826f038202f400d8c2883832de40da80e504de2df4121829d0a460a7c5c78b8703821114224847b049a2e4c4338a4710aa292c3a58a7d0b0606d45be8243053a148c5c38aa7181612a42da49fd93fa2e42607ca071721302e2da84c71722273c4ff4aa7836a2dec0fc8c17172230642da4a95911222ea53ec24316fe07fc2db857105b605b4605424d970e06d4072826f16fa090c14e8523053e209c05e801b145215ac1d8810715262a541268a7514fa2b845538c0e9867027c0074c0f981e0acc45e4c0f9866110c0e285090ec228da0e0cb87036a03941378b7d04860a745f78c37038211942b5850d181e06d4072826f16fa090c14e8bef186e11942b584f509522e4c5c38523053e209c05e85b50af628e451d880d08c209442218c2f957630565b18ae4981f06d4072826f16fa090c14e8bef17262de414f80bd003609340848c150d4e081c607824f8e8a1d2443541c1970e06d4072826f16fa090c14e8bef1726148c14f8827017a006c61781c10e8a1d2443586a702122a4c53a8ab915c2093412785010af60944221880d08c228da127c26f16fa06d40728c3a849b2a5453e8aa7152629d455c824d049e10fc39f81c4838309bc5be81b501ca090c14e8b8f16f20a7c05e801b0382081c6078c3d056630fe41388bc987b06d45be8c3b84860a7461cc5230b6d303e5be8bef1726148c413824316fe30d4408874b0e9a303c280824d157229d45528c13038930de2b18551089530d616f82e102ce080a607c5231866303a0e0cb8f036a03941378b7d04860a745f78b930a460a7c41380bd00362dec60a82a918621ea43b2874b0ff2070415988ba83830704619c4530b6930c611d824100aa0812617c26f036a03945be8243053a148c5c38c0d8ae216da0e0c1c1154a29d455c8c0d04a1303e3a681c5154a29d46074c2d97ca30ae4e78a04985306d45be8243053a0a7c2b08b930a46209c6024c2789a207e43ea823a814302845c44c2590ee22da611c877110a0b840b78b8c9843166c0f884d105be08ec60fc8110eca30763c9874a983702740074c19895213146038236982f273c26c87db140130560da80e504de2df4121829d0a460a7c41380bd0036303c53a8aa50382304e2308a3a982316042d94c0f8a46209c55c824d181b142451c4c0b8b022e12604c4930895301e0548b80952f2a0454b4c05947228ec5078a0d08c21d8412881c515722dac5524c038ae2160c5bf816d05c530062fc867297ff14ec2db4bfd97ca2812277c447089213ba5fdc5d50bb2165c2cd84df08952fe65fc88dd11b621345f24bf9913a22845f28bf711bd0f76291853704170f745c142098412082c32c4bf790b221343a54bf58e6221845cf4bf38e621fa4338496d92da2e0a5f8c53717c60bfc5708b6b15852fbe2b3855508952fb611b8b7a97cb1f4c5f24beb836e06ec5dc4be984ba0a7a5f3c5e10bba2ee60038bb90e852f963ef874a97c714cc293844297c305a40b1800e97bb110c5718ae514f229f45678ad917ba0fac1f7832f056e2f7e48b8a6097bb0e54472894f065e297c15b83f097b70e2c0a683ee97b3005c1e14bd7931627aa5eac6730ce217dc2fc88ef0c72003a5e9c72b174e19cc33888d50bea1e6c3a54bd192aa19cc3388903123e23ba5e7c17103592f3617683be97970df41e04bc996a2239a5e3c37f07dd2e9641f8ba517422c9c5b58b56978b212c3a54bc391f60f0a5e0cac9177f001c5428a82977b22fc4608887107a2e343918b8a97772e940038bb9965a2ede5aa8a7e976b20f441f8965971625945c94bb392aa0dec1bc8905124223ba5d8c4cf09b6112a5d7ca07140a26944e6844a975b138c26b844a9757250c4f54ba9928a27aa5d3c7d10fba1d2a5d2c82d10721d0a5d1c83f11812e863ac899e973f1fa453288de973b1ddc23b89b6866f2e0419b8b8497371c7c2fc87130d2a003a1bbc37717012e664a187c30ca12e5e06d86a4972b196432880450c59) (ReplayFast.packedGroup 6 0x217e5c58b7d10be2e3a435ca2911661a9c4354871945209b445986a710e1227e5c6889f171d230e4618b8e918f231c5c748ad8dc222cc15488ac915322cc37088a8915722cc15488aa914b2dfc4528b8c914f2dfc4538b8c85af0b5c5bf4cd7971e335c5bf48a196fe22845c7489d96fe22745c748df91be2e3a46bc8d7171d235646a8b8e91bb23745c74873945209b435388728ad716b451483b10ad529c651488b30b5a29c2537ca2913ae16b45374bf996fe2e445c98bf9171d10962128b8688532e1c5bc8429170929ae5c38b9114d62e3a4bec97d12fe23ba16dc2e305b620744544dc79206182a08fcb79023e2e0a434cb9310d22e2a6e2c889117d0b7e16f823f05c6035c6624dc3832a0644041814b084b2e042128b849b831f843ea874a9b7f021c0418b890fd71fac5bd4dbd810a06526ddc7250fd223726dcc7250fd636de46e88df113e2fda6dac45d038536ce3f487ed171202145bd4db1829206426d7c14b19d136b626f84d3089534564df89bd0c561d0c68a8b10866707c419984d5094d36ae27081c9048136a64c6898b1a111c5609c8149171a1a4438a4da783761f041114da5863e0c745414da38d2a1c526d0cceb1b21367e36c811d0222003c04a86370cd525a64b48b829b3b160c6cdc149112e0b126ccc6930e29365e3178714847308e45bd4d95850a0a0c07980e7037232ea6c9cd8d13ca278c26087c115d5364651c8a3b1b1f283c5068d8d931a263c5754cff819e33fa5e2c8571789362e39588db11ba212c5d34d899b0a018416d4d878366047463781b0949f293c4b589b695d72bac2214d8585b60b843cf82029b0720ec45e4d818732165420a4d7f8666111464c84151afb014c06c800e9af701a41bc4d7986f20dcc0158316915f1f1c45f48ad915a1d244574d7787820f0c1bf838305d20bb46584d758bea17dc3a588ef0f3a24a26b9c4c50b71334e2688cd298cf319c5bf4d718ae215fc6b7c2db16fd31966328b909adb0c0423c4d6b82e609842cf82e09a0b34145c24c679836043c6334d478bb2351c2eb4d6989a6338a6b3c91d13a9359612382451975358e0f38a7e965b2cb43a14d6188ce0c5216ec2dd16fd357e16f8b7e9147228c5bf8d5d8b062ffa057c0af16f5356e0f387b5044135666a78a389aaf319c5bf439d80ae01641ce4d5581f6062a6a9c83304920a126a8c139031535060058d409a9f282c5068cae93bf277c4f08658985f110c61782529a97333c6a54d4d8b02297a6a5cce319b535263a18d15159d333e2678cce9a8f166c67149a7934e2e426a2c6151262195a6a1c5df0d75350600680b294ff1d0c5968b5503c629fc0034d3f8c2a341a69ec249048a2f9a683c6ef1a0e1bc220dc2d705b2106a69dc67b0cee184c5dc4d39949e2e4a458c2a9116134de35b8cf50d7534d602981809a6713142dd4d3181f60652697c91f0cd134b620d8b8494e729cc0034d2b8016003405b4d298016003405a4d2780d20652659cb850b3e32ca2eac5d5170d105e26c84e508950e7620b8717073a1a8a2d0c5a117093496053809b001d348e02c86409a43105c5c2495f8e2a1c6c4af86a29a3f1f24111441d883a2e125e0cbc105fd347618c8d1b9376129a5a7c98b14752a065408b4e9a3307b468bc743155e34565b78b289507239c54180069a2721dc46b4d118296064a56bc47506292a265448ad69a1f110c0f68d0d95c62dbc5574d0b94be29845058a0d1a1326fc4de8cae9a0f184c67b4d058732104a681c443072a2b945b18ad89a030cc42218acf16de2b8a11dc23b0482015467fc027001d33f604b80a3001d33ee11d8b7a99f3228c46b4cf78cee19e4657c74311ce32bc5964cf58bb61aa4679cc750ef133c629d85ba99df2464489865699db14fc1e14ceb863616341f84ce986fe161c1f74ce7911619dc3774ce587020fba671c54b0aae112a670c6770cf6337e5f386ba99bb336c2ad854f08962ec46674cdb8bb217542cb8bb0969f2d3c4734cd98b36134c2eb4b4d969a239a66bc8a31719335630986f099a713742254cd18b2e095c16f4ccf8b36175a666c3191251332e2a785970ba533260d781b302c230ca663c86310a21d2a662c099014a003a542ca851555330e316800716222dbc53b4cc1810e064a575caeb0e862a245984ae795ce110a65fc00702be29dc5b78a9a997b251c32c4cbb976e110a5e7c427179d32e64d283010aca11e2655ccab0d2a1a4c3eb8bd49917001c64581c4996f09842904c6f82c231ba65ac97d17092a1e0038a89150d29e653c8b1099130d941808c88996716842254cb18886239c5738caf96aa2d3a656c16f114a1c62655c6950d261a445ea87e30e9532a663f810898f3109c63c8bfe976f001c5db8ae6883310645c24ca7894a080a652c255053d02a60548ca3884e32725a8c723193d2a0e5418b4516a132863f389a30ef1281e3f389a3140d327e0b781aa993b05b40d44c9b8ece00ea11bc51104aa096460d8241046e07bc0f981f1001e1d2c225876708da00ea64cc41f0836106419983990895325e0038c7d160532563e188c0992701bc648c1450325323e4428a6098831334576c44318822bb2646c06f0cae012c0c9497192e22e0a623cc470385322e63e8aa49913112c2d08412990f110c5448aea990b16042db48758eaa1eb4641487190ea)) (q (ReplayFast.packedGroup 6 0x1fda136c3b1062d04de1d8826d030e1a9c09b412f84da1a9c0c3812e930f2e145f08b7888770ec41a681870b5a10ea099c26d07621a9c0c3813293031b844c046438c8e190a322c6e10c890f7e1ef86e1130d260e1ef898292f70ec451486a712f525ce51486a712e525d651483b112e926e651489b886230d341d883108c171a9c323860a936f275c4db47178e2e2e3220ac41517090a9e1538b7c97ab2e245ea8b8a92ef0ec43538976944728a45114b978dc22e5a4c2c3df0dc22612512ca29144925e651486a7076225e2134c26d04d115b6514826d0b5a15b2133c2a904da099a152c2a516f90a861508b7c853b0a745be429f853e2df2151c2a316f90e9e1d38b84875b0ec41d643a987be0ec41d443a187422e0a63bcc771705103e2078b8487f30fe45c243c5878a2e0a206c40d17090fde1fb8b8487470e8c5c1439b97060e6c5c243a5874a2e121cfc39f17050eae1ef83b107550ebe1ef83ae882310445c2440988122e12205c40b1709101e2038b8486c70d8c5c0436586ca2e021b5c36b17010fd61fa8b84866b2e1419a8b8086930d341a443fd87fa2e121a1c34317090ffe1ff8b84867b0cf45c043fb87f62e121a5c3df06950d061a08b8486770cec5c0433986722e0219fc33f17090d1e1ef834d068d0da61b48b8086cf0d9c5c045ab87be0aa42d5434587be0d341a2420585520812101c2070405080610382a9040115be1368a29076215ba279c9d7069a081c27944f193ae0d342d684f08aa72e4c2a98b828a972e0c2a58b8687332e141cc8b828a9f2e4c2a78b86944328845c9425f84be2df2132c26516fd0b4e1698b7e8b8317045c345bd8b7a2e1a2d2c5ad05521692200c401170916565c28595170d16665c385991709169e1ef82a90b5a169a16cc2d916fd0b5616a8b7e859f0b3c5bf45c58b8a2e1a2e1c5c3170d16a61ef82a90b5a16a22d1c3df0b5a168a2d0c5a116fd167e5bf859f170916765c38b7f0b3a2e122cdcb870b362dfa2cbcb870b2e2dfa389c71317191c6e38d8b8c8e3b1c745c646058c0a2e2a2fbcb8b0bee2e2236dc6db17152e6e5c58b8d17362e22300c601171517d65c585f51711180e3018b8a8c13191c35386088bfb17f45c445f9971617e45c445fb8bf62e222ffc5ff1711198e3318b8894db28a44eb88b314d90dee1bd8b80940328045c8424184822dea11ec23d16f508fe11f8b7a8b9f173c5c345d78bae2e1a501ca03172127fe4ff8b908cdf19bc5c44baf97222ebc5c9466d8cda2e22339c673171119c63388b8897e72e445c48b7917e62e3a334c669171125b64b68b928bb317645c345d38ba62e1a2e8c5d1170d02de1038647069a02da39ac6e10c8e1a9c0c387348e6722cc37086a70c8e1cca39cc8b3030e1b8432387388e7722cc32386a7030e1cea32ec65d1711026e5c4809b170102b65c48b79015a2e020d1c1a316f106760ce8b7886df0dbc5c040a5971202945bd423184622dea116c22d16f502ae5c48b7901562dea050c0a116f102765bc809d16f5029e5c480a71701028e5c080a316f506860d08b7886db0db45c040af815e2e2204fcb81013e2de2049cb7901262e020d3c1a716f102c61a68207030e02c2059c187040e191c059443587be061c1a683b1086910ce1a685ad07be0ec42194315869a0c52189c34d07620c4a361c6c317151b1e3638b8a8d831b045c5469d8d3a2e32350c6e10d4e1a82351c6a70d451a9637086a48d2f1a5c5c546c58d8a2e2a34dc69b17191b363668b8a8d3f1b84353869e8d2b2e2c34a8b8c8d7b1af45c546bf8d7e2e2a05ac1870c8e0d3405a4135876209b43538134825b09b41d88187025904c61d886a7030e04c20c0c6e1030e0aa40c0418387be1b840c38182835306a45bc42e185c22dfa172c2e516fd0b8e1718b7e835706ac5bc41b183622de238cc7191719183e353860e83bf09b40ef41dd840e07720edc26d040e076a306c6470c191f5e5c487d717211f4e5c787d3172107f60fe8b7e83ff07fc5bf41f396fe07cc5bd4971971625c45c943d187a22e0a1e6c3cd170515765c38b830aba2df22b1cb7d0ac62e0a2b4cb7d170615a45c9455f97262e1c2af8b82824b2e0c0928b7c823f047c5be412397162de40918b82885b2e0c5c0842d16f1107e5c28b83083e2e02217cb8716f210bc5c1442197062e1c2108b8482532e0c0948b8a82372de408d8b8288472e0c5bc8423170922c637088b0830b0f7c37082a9030910de1ef85ad030e0ec421b443987be0d340c385ad087106be0d78b78835b06b45bc41b383662de25fdcb9116fe2fec5c346d18da22e2a093cb8b024e2df2391cb8b16f21c8c5c6472197162e3c3908b8c8dab1b545c541179716045c5c14111971604445bc411d971604745bc472d97122de43968b8a8e5f2e2c5c7872f16f12f965c88be5171d1b3e3678b8a8dbb1b745c5486990d22df2364c6c917151b2e3658b8a8db31b645c546d78dae2e2a42ccb8f10b22e4a433cb9310ce2df2430cb7d172621845c74bf797262fdc5c748cd919a2e3a428cb8b10a22e4a425cb8b10962e3a432cb8b10ca2df2431cb8b10c62e4a42bcb8b10ae2e3a462c8c5171d290e5218b9291a323445c746d38da62e2a42ecb8b171e21745c9486d84da1a9c459886c90df22cc514826d10dd21565c9885516f9214e5c5885316f9) (ReplayFast.packedGroup 6 0x2e345bc8b5116fd28165c882a9140a2dea634cb9118d22dfa62ecb81170a2e0c6448b7e98af2e2c6638b92989f2de46378b7e98632dec1548c3098432dfc5bd8c21170d310e5c18c4f170130065c58c01171130de5be8c57170d30a66148b7e986b2de462e8b8e9857310c5bd4c2798562e42611cb7b170e309c5c74bfd97222ff45c74c19986e2df260bcc17172116b65bc8207186a2dfa277c34d040e16b42774c03970a300c5bc4a2996f2308c5bf424f91661a9c514824e980f2dec60c8b7892ff2e344bf8b8497eb32d45c64a1d943a2e4a50fca1f17250a361468b7c85370a6c5be428f851e2df20e9c1d316f9075e0eb8b7c83ab07545be49cb93962e424e6c9cd1721095e5be825716fd09665be825916fd26b64d68b9293db27b45c849ef93de2e424d4c9a9172126be4d78b9293432e444d08b9285930b245bf42cd859a2dfa165c2cb16fd104e2098b84939f273c5c841fb83f62dfa2b3cb7d0ace2e4a4d2cb91134a2e4a4d8c9b1172526ae4d58b908ab32e1c2ac8b7c84d70aa413541cf839e2dea0e3cb7b038e2df20e5cb7b03962df20e4cb7d03922dea0e8c1d116f507360e68b7a83f307e45bd41ef96f607bc5bf4225844a2dea0f8cb7b03e22dfa26acb8109aa2dea387c70f17191c2e3858b8c8c6b18d45c44631971218c45c6463b8c762e324fcc9f9172113465c384d116f5139e5bd8b8709ce2e0226bcb9109ae2e0226ccb9109b22dea271cb9109c62e0226ecb7b09ba2e1a270cb7b09c22e02272cb9109ca2dea276cb91170213b45bd422b84562dea26fcb9109be2e1a269cb9109a62e1a113c22716f508be1178b7a89d72e445bd84eb170d15965c985651705155e5c18557170d156e5c9855b170d2fbe5be8bef172515865c98b7d0ac22e1a14ac29516f9171e2e38b868aa32df42a88b828aab2e4c2aa8b7c8a9b2df42a68b8697d32e445c48b9316fa2de45fa8b8e8fdf2e245c887ef16f50c3e1878b82860b2e0c1828b8086170c2c5c0430d861a2e0a184c30917010f1e1e38b828cd719ac5c4437386e62e021bac37517010dc61b88b8086032e041808b8286072e0c1818b8086f30de45c04307860e2e0226dcb8109b62e1a267cb87099e2e025d8cb8117622e1a5d6cb91175a2e025f0cb7b180e2de2274cb91170213a45c341f583ea2dea31bc637171107de0fb8b7a8c7318e45c4463f8c7e2e3204acb89012a2de204ccb8901322dea04bcb7b012e2e02048cb7b01222de212dc25b16f909861308b7e84c7098c5bf425596fa09545bf4405880a2e12381c70317190b461688b7e8e1b1c345c647118e222e320b1cb8502c62de20b4cb8502d22de20b5cb8d02d62de20b2cb8d02ca2de237ec6fd171905f65c6817d170905de5c28177171905865bc816116fd05ce5c2817316fd05e65c2817916fd059e5bc816716fd05ee5c6817b16fd05d65bf8175171905b65bf8b8502da2de242dcb8f10b62df24d1cb9113462e4a3f2cb890fca2dea3f3cb910fce2dea3f0cb7b0fc22e3a320c6e10c8e19024e9c9d713a518be5c6862f17111a6634c8b8c8d272e343498b8a8e031c045c646ff8dfe2e32382c70517191c1e3838b8c8e131c245c646f58dea2e32319cb890c662e3231ec63d171905c65c68b8502e22de20bfcb8d170a05fc5bf416f971a2de40b78b7e833f067c5bc440388062e120cdc19b16f1109e5c28b81084e2de2215cb83170e10ac5c04431970e2de42188b808b9b17345c345cb8b962e1a427cb8f109e2df2348cb8b0d222e3244dcb8d11362e3a12ec25d16f92f4e5f48b7c8dbf1b7c5c54bd197162e3c5e98b88973f2e3c5c88b89173e2e4a46cc8d9171d236e46d8b8e846b08d45bd423384662dea3f5cb890fd62e3a114c22916f51f665bd87d917111f6e5bd87db17211f565c787d516f51f465c787d117112e9e5c48ba7171d199e3338b888ccb19945c446618cc22e223f6cb91171e1fb45bd47e397221f8c5c447df971e1f7c5c8465b8cb62e223eecb8f0fba2e223f4cb89171e1fa45c847f39166081c32387f28feb081c45989d70fe91fc6459864713ae1fc24fac9f5172127c64f88b9093f727ec5c8496b971625ac5c9496f970625bc5c5496992d22e2a5decbd117110f561ea8b82949b29345c94a4994922e4a51fca3f1725259e5c1896717252ece5d98b8087970f2c5c143d987b22e0a1e9c3d3170504ae5be8b8b02562e0a090cb7d171604845bc419983322de21e7c3cf17050f261e48b82852f0a5c5be429185222df21edc3db17050f5e1eb8b8282272e0c0898b7c821f2e0c0878b7885330a645be429385262df20d2c1a516f10a2e1458b7c82332df408c8b78832f065c5bc410d96fa04345bc4115971604545be484d972621345c746f78dee2e32393cb8916f21c9c5c64725971e2e343928b888cbf197c5c446f98df22e3237dc6fb17191c7e5c58b890e3e2e32395cb8b171e1cac5c44731971e2e243988b78973b2ef45bc4729971e2e343948b788e6f22cc0c386a70dc21cda464c8c9171d28f651e8b928b7f16fc5c348cb91962e3a469c8d3171d233e4678b8e8b9317245c34a6597222e4c5328b8e948329045c94a6797222e4c5338b8693ef27dc5c849f393e62e42534cb87172629a45c749b59452275c4da49d193ae2e724d9c9d713a11fde51489d713650c5e4eb8647040e))) (q (q (ReplayFast.packedGroup 6 0x3afe26f89b89d7b03f40ca4ebb8a2e16ac12c4eb98cda33fc36f4eb78e96214c12f8eb585460a8401781dc9d67097c1514d3f9a7e1bc2758c56f0ba13abe258835e95c32dac5704ead82ae29ce5b58a729d5719d44124ea998ea303a753c8a7114a2dec3a58ea58bea19a2751c6c50d223a865bd866898a31d0c6288b1e9d3f051c0c84e9d87061a3a706c3f10706383274dccfb1d33077c74bc23f005233ea74ac1750e313a4e3f688de9d2320745f24e8f91361d2a742c5971d093a362a38c158886305457c4e8b8ac21762744c24310493a1e2ec8cd91996156c2254dd99a72305c6328dd89d0b166c2254e838cd23a0c33848f591ea0d82741c02d0c1d27e64fc8be5109a288469c4e8185d20f0a73fc083031939f615182a1005e25f24b1c9630a3a0ea273dc4a906f139e63388673123e242c4774e779216183273ac1390e3239ce43b8a5e9ce301a404284d506f139be3d68e6d910222fa735c83b107e04aa734c3cb07323962733c8190e2d399619a8399081a2ec41b98301060a112c72488ee9cc711d4484826c9cc3165473046a38e361c5c40c86a29cc316642254e5f9a4234b428a83ac9cbb258c28e83ae9cb7208c1354e5997620dca72bc0291ad939560898125001d394e1cc83c917620dc2728c2e31b0e35ba67fc05319fd393e1d8890906e5393611f8bed0ed6077a1a6c9090699345e68b81ea9c97296451589e69afb10546be8d2c9c9324741bc8e4780aa129a722c9b91405390e1b98e419af20c041e5844b0b32105271fc1490ddd38f604380831c771fbc11f4e398fde19c200ac0150eaa311a71bc921069138d604181949c67137c4d28a67181d38c629b85ba9c5f130c2dd4e2d968a2b22715c633194619c463988a516f538a64528c729c4f18cc3384e2591f228ea711c87b1175388631987169c3f19b433887670c1d387633a86b69c371b1c3364e19941a28e270bc2e707853856044894706c1384e3498e118c7e23ba707c96511dd38361c08da49c171dd40ed4e099046289a703c7a90f8619ca702c89d171d380e3cf8bf69c0320743a54dff83e6357a6fec7ed181d37ee12a829c9bf3176c35d4df78392379a6facd0d044137ce12182c29be3049c0074def8d261c4a6f6c139032537ae3e187c7015d37a615380d10541379e12a82a09bcb01841a54de3854209645c74de1829606426efc057069537760f98ddb90ce376642a874a9baf11ac23a83729bab21dc44b8c4f05c5374e2b885810b0605b46964dd190ee2214444816f0e31373e3d487c30ce1373634987169b9721dc442871a9b93043408c800e9b8f119423683709b8711b41bd4dc18afe16da6dfc885117d36ee2708db983922fb26dbc47306f536ce12a82e09b5b131c2da4dab86ea119c1bc4da388d211cc1b94d9f8236261a6ccc39b021e082a6cbc6330e35362e4de8a6098fb267c0038c7d16ad2f8e30986e897131aec2ee8b88976f2edc5f14d8991a206c26c3c81d04d1361608d8c331b03003c19a8374926324c44f44d7581ca06a2686c5770afa160c6874ae396de2b8c2214b8d9a1a110a5c4c6bb0d6e177c67b4b8586022dfe19b837296f71f5c3f1874a92fb11dc3bb81dc9167039407e80f910d20a8a370c5d50bb216545d846a7971a25f45c242db8dc222cc16d8b7e8c8f1a9c3238dc685bf2e245bd82df16fd2e1e6e18b86971f2dec6e08b8e9ad336fc5c74b91971e2e445c68dbb17112e4e5bd8b9317122e3c6dc8b8c9ac32e345c98db7171d2e2e5c88db3171d2e065c88dad170d0cce5bd8b81170a0ccc5bf4b7d96fa2dec6d58b808e2b1c545c54b799716368c5c64ad796f22e2c6cf8b88869b0d3456b4d41869a35825c1cb87170635a45c8441796f6105c5c84cd997222dfc66c8b869a4b2e246928b8099bb2e1c5c08b9319ba2dfa689cd13171d33465be8b8719a22dfa691cb8d1b2e2e22527cb8b1aea2e224afcb8d0d4e257a103c6e10c8e348a0c3c207030e191c6a049d79716275c5278b92847708ec5bd4d7f840e36145bf4d7b840e36245bf4cb399662dfa6b6cb811ada2e0a65bccb716fd35e65c28b871b022e0a682cd05170535ae5c08b851afe2e0a671cb8719c62e0a6abcd7b1701319e5bc8b7b18ce2e0a6a5cb83170e2dfc6a58b80873b2e0c5c28b8d0d4e0e7220dcb7f08362e126a3cb851ad62dfa69acb83170e351c5bf4ccf970e2dfc6678b8099b72e1c5bf8cdb170133165c48cc516f50ec61d88d791701332e5c38b9319962dfa697cb7f1716361c5bc4cd396f6334c5c34cfd96f633f45c04cf9971e2dfc67c8b8c9a572e2c6cc8b8c9a5334bc5c448a3971a228c5c74bc597162f145c74cc9869a191c1038d2a998f0d3432381871a510aa60c382a90dc234d265ccb8b171e362c5c4423796f62dfc5bc823716f931ae5bd82a918d530b65c88c2d171d318e5c88b8f18c62e1a650cb9116f632845c94c9997062e1464c8b80996b2e045c88b9319722e0a619cb7918662e0260dcb7918362dea652cb7f194a2df2656cb79170233245bf4c7996f231e45c04cab96f22dfc6568b8c940f2e445c98a0716f5329e5bd8d5716f1328e5c88b8b171232ac5c64c9f840e329a5e7cb8d17022de45e78b8481532dec5c28b8116f202a45bf4c9d96f22dfc64f8b8c99132e045c28b7919462dfa637cb79170a32745bf4b519716) (ReplayFast.packedGroup 6 0x2c4e5b18b12960f2d8c5834ac596c62b12568cb6315a12cae5b78b2a94ef2dbc53b400796de001a598cb6f16d92c765b78b1c960b2dbc5824b2996d62ca2587cb6b161d2b365b58acc91cf2d4c4734b2b9696239a594cb4911cd1d0e598874295cb2cac3a14a7796521d0a221cae50885001e53b800697bb16445ee4e7587ce39d21cec00d07393de62638d1e830306043184e6592c23992715c17b1c5530b63a48c2c98c71d246314c5d883e317275bc885117139a62238eb69c930f14734433b86763922720c41f1c8136162138d849ad7107c6b54237851a08da7b6c6d51fb9199e3338f789e973db47de4ecf818e3b3a7a4cf4b1e893c6e2178f489d0f107c78d4b85883e2e12738ca671d0d27e653289f89aeb021c7384ca38e3e328a56bc0fd1ae928a64448a288da71b4c56b4e4f9bae393a601c5811805402e4428d1290eb1f1c43a4c358f8e30d2603c4c7180d2f6e2c28bda97e3115c5f84ba9898a2ea27e5ca691f953f1e3908fc69dc71c947714fb3884a3eca370c4250dc13d1e2168f469e6b10b479a4f0f88423c3a788c4211e213c362108f0c9df710a477d500994d63bea00ac21500292fe65328bf8972729a45c943338b420cca6a5c42b1a95401e0908b509af310846bc4d998846366265ac4e3196940160868ca49b6b00846da4e0b806e382a64fc7a5193d400e2ce8418a0031c5c38c88a70c853ffe653811118353fbe268859b1fdd3ff67fa8c3709a2166c2eb4ff58baa17642cb8cd28c6b18d47fa4ffb998a2f527fcc5c90b7e3fbc61b4ff782f2003a7fac7d90cd13fce0bd800e9be304546f84ff183961d2a7f7c1f1094d3fb643288530e953fae31f87169fd3071c14f4fe79b1a27aa7f2c59d02fe34b27f1c2a70546071c12a800e9fc307241534fdf82ea003a7eec6cd19fe1c5a7edca2b14b93f6634a87169faf1d1c12c86911de93f562918c3708f636427e9c98f14693f463a58fcf83aa0a9a7e6c8110e953f2e7d58d61109a2e3a7e4c31b06bd18e66b486390ce53f1e7d58bc50faa227c46e4fc5963e1a32771cedf1dc62e9a7e1c2eb077d29fe6ad8a7f04413b4e2958ed29f830ba41b04fbf83ce220c1624fbd8baa175c2a78cd29f7709b41ba4fb98cae27a41108611137607843d34fb789260a8c153851708d2112a7dac7c71b893ece78386e1099e30da7d8c7950cd93ebe2ad854f08953eb668489e89f57237c46d889b171d3ea63d487c31ac13e9e69c89d105413e963f588de9f471ea43e388de9f430bac1e14f9f8542396c69c4f9d836e0a227cdc6170cad3e6644388ae9f2f1dac0ee4f958c5a195a7c9c221044607940f181b9036e32ea670cce10d6d3e462ee86589f1f28e451d8a0d14163e366d489e89f1727044f44f898bb22fb423781de9f0f24a47c2c9bb14c13e0e7bf811d0222261c7c0cc1b03613dfe0d981af02c6306a7becbc50dbd3dee36d866c9ef302540508665001e044436f4f77937618443d34f7591b6237c3c983171ee71d1c4584f719b1a28d26e3c24117da371c3cc833504093dbe7838cd30b2a15342ea4f6d8b321654669844b0ab61762558cb63156118e636b88de8303249c31c8d2d082a03640c04b1b96d62c6a7b5c50f07593da676f8ee3171d3d9e42788da9ecb05dc0074f63812e0cd41bc4f618e8e1fc27afca0b14bd3d7634a8cc49eb717e43364f5989920d7a53cc8e70c5629e45a54f578c560cbc58b8b4515a93d5618f831b19613c1e2ec8f070bad3d4e41d88c096132d545844f51992e17c2767c14902823b3c3474ccd937633327a7c7930fe93d362a6826a98cf319c7a24ee5913a3b927a2c1b11e8a06ca7a5c0950142313c007810f035d3d262ae811f036606bc0b68c4f005600a41058f210a360a727a3ccad1e6a3d1608d8c4e9e733d0460d81b11e7206ca7a1c11b001d3d060878165035d2cbe59787429e7f150479ec98f14753cee0878f39823605ac0074f379412297a79ac1b1035e043c6194f3383ca0882798cd3519a6152c2cb85d49e5f3a142e74f2d838e0a72795cb8f046a213c1504f0f9e1a334c2a58f0e9e5326342f84f2789ce0de2792c55d0ba93c8e66b817b0e353c86105829d04aa0eba78fc2571761038607087169c5b24fc5eb4aab85fe38b45554d578106355a78ec30106f5322e3af8c8a9e372ec419b8d7895071adc35d86790cf6177c2f08a829e3334d45c18bfa91eb23f447a4f178aba176278ac68f1e27282c5194f119e1a2e045c18f0f8b2a1752786c5d90bae16646714f0b88e2303a784c59d0bad3ac622484450b323ac2783c599186d3c1644388be9e0733ec6188f018f4a280277fc5dd0d753bf644a82c49df73b6c2ca8599170230dc2ec4ef985da0f0a77bc7e90fbe2f9442588db113a20640c286df0016183277ac6df053e3bce01b860c9de314342b784450b553bbe18f835e9ddb014c0c24e0d9c1a0fba775cee717ca213c774c89d11b53b9e46f88dd10b6213c772c8a10e953b8e4278ee19136236a76fc8df11ba216c427889f0e953b7626f85d89db7175c2ea84d3186d3b663f486729daf1d7c01181c49dab14b4769c37f078133b61748cec95d32ba42214ed18cd219cc02c86449d9f2a1c5924ecd8bb2336461b4e3d80d238f2765c2591abd3b26408881d05413b1e0e48cfa9d8b24044dc4ec3893e292a760c62f0cd1)) (q (ReplayFast.packedGroup 6 0x45ee30a861717920bb41b0835d08fe0cc28bcc2ed06b945de55781eaa14b12f4852517595822c928b9cc691fd945c66598173083145be3d48c0ea2cf15dc8b3516d83920a728b5ccfd001e071c12051699fda3f8a8b3c4b915d1459643d88bca22322fc88888c0a2c7221c3788bbb0c9a22e28b0c59107e1457e24d849f1c9e27fa628cc510d1945761e48374a2b70e6c67e51599a0a112a8abc4af0af216e28aac30106e131fe63f810aa2a715c45305151801e33f48a7c30306f544762ae8f25223a173a8a6c4af229715ec2dc51498b7616dc25d84af228f15d457351458e9a1d2a8a1c24117da1e64102514196162b5289fc5cf053a095c6695139931e44e284ec6130c2e427289ec5bf1fc23a1289dc9c115d144b62ce81ef225944e625f89ea97771bc41f6861307022eea89bc383150144d61348d6ea26707cc45382e28c0b1814007513183de003a897c8a5114e1d2a896c1791ade095c148912b99a6173a894c3e3077d449e58185f2a24b3ef47fa859b1f5d448e0ef80090305448603480851e4d447e4c78a0f141632c288ec4a90b922ec41118257036a0a7288dc56f0b9d44666dd844aa22f095467e5115906e20ac3a151138ed61fc2883d10717d9444641b882b11021d0a887c8f9209d44365848b2ca2170d841dc85baa21343ec0c8813d177d441e14582dca20b0cd40bc8d2ca207095c225510185c643fe28b82dca1fb2b9c56382fca1f716dc2dd847d0ae612ec57450f9800e29cc5888b030c5a23844de904f13c543de0038acea1eb38b44f58bc91616413a879c1c9089543c63098caea1df253451c48ab902222aa876cf63001d43ae09d90e981d20642873c6950e3143963a28644a19b297c8668a60a1c734bc04a80a120c2313c0d750e1a1c22f143e988a111b9438646f88db113a2f9286fc1ed06622b4c55950dd837630bc1414f9d81fe3e7286dc51b07593ffe7ff8d2e9c4720b471150d9966a1f3a70cc82b1c31435e6008986a1ab122c0f550d38c221bc2868c589219f283c52f50cd9a12432e4a783c0a19306cc0d790c78142261a847d08f047d2af6128862b162a2af2862c14f2187091416150c190be3b7c46d90bf91362f9285ec8db0d9631ca7bcc1b51ef142ee4198e18a17340d436f50b7812206c2498cb2f1a1224c45e44f8d9f1a27aa85ac1b700fe088a859c38101da0f02858c98d108a28ea857c99f0be62c2c5ae50ad911242ae41f88bca15336d41e150a7898242960dc8222a147130c2dc50a18012002c0c2509f983606ca84ecc45106e20ac5964fbb9b563eea7f5c6cd023a418482a8fea999b0d7c66689e8a13715fc6b950998a7214dc43450978f8e02ac7035095836606bc0b18c32a12714dc6e0509185d60d82847c23909ba077a846c7490fe1422e3ea88dca113021c0ca50878e8a1d1c3b388b111ad42165918adca10716546825081950e2c94346507f9696188c488507d9e1a1b842678ce2a0f71ea43e2907989d6303a83bc7a90cd541d604287c920dd41ce46f88db10322f92838c05d00b6129a723c0571c8d41be4a18658a0db0214338503580a640d2835c413083224844c04cbd80d2025404987c5197941a63178d230f2619aa833ca7b1f5e1742832c839105a1d0a809c17d01321c7c3199012825b0024006812ca0c70024006812d0e4605ac04981b0a0c30474088800ea0bf2cbc5b389c8a0bb0efc1de80ed0a5632ea82dc2c3058a091412381e51975416603481b2a0af0bb447f505582d605940075053977e2a1c5e48a150e850ade04182b6a0a3222445e504f8eba17ca5cdc71f0e261c6c34a8d251735413649c892d1501412e2748a67149638cc607903d1342128c492834b1bbe0024136837aa093021c3e19047192a22fc41b882b11062cb230ecb290c3a29ca823c195032603a407a8141188941160fb81f50e96410e61b8eb30895410661b82a70546072481fc25b08953d361538f4d053d40f67278c0ea07729ac5f29036a073226c3488c72a06f237c80a88dca06b00b40075033902231ca818c1af036605ac0b2902f8142003a816c1af03660594619502b828e064a814c7e914d62352813c98b11fd40963618ea0a047003c47787991242019a810ca6b17ca237280fc4e906f54076173803506c212a4120501b8f6a40664df89e8a02f2cbc5968bc905e6311280ac89f17891b1e34886c7201a19ca809c71720231a44363900fa01a19aa73bc1170252003a732c0391ced2e6e38187071cca2e6c336500d8fca1f643a54e6580ba18cc7328fdd8bee19b2732c6910d2623bc338866d125217d4715c7970e9536162fa87e50cd521be408886e970720fc5b7c7c511812db632e871696d7175c5c185d496c730cc007894701412d6607c819496ab0c244d4847896a71f8c75242b78f8e13241108193056e22fa1cec0530739060648f8180969b10847324b458e3e38aa580c10f1b0908de148823695eb2c0457a4aa396022a8a54ccb0115312ab65808aac95972c045654adf96022b7a55bcb01156d2cbe5a28b2e96732d1459c4b23968a2c8a58bcb45162d2c2e5a28b0a95432d145504a91968a2a4255acb4515692c865aa8b20962b2d5458a4ac796aa2b1a54fcb55153d2a3e5aa8a8e95b72d5456d4ad396aa2b4a5a5cb6316992b965b18ae488872d8c221491196c624425a4cb6316b1) (ReplayFast.packedGroup 6 0x2294897870b201a17ee2fd8668a66f1eb499b5339859633ea99bc9bf11021e4299ac4c306c14cce3f488dea6631fa42fa8ee511a942fe46d90bf11bd2ff63e988dd0f3a2ff2997c47714014cb644b86eea65703b41228284a653222c3a153279dce236c3ee8ee4a64b28246a6532380b6003a990c259174d461e5df857d230d4c7e4938376a4272e3c46b889f24261d2a98ed24b20324c6e98a8b2ca63301a436b8fb0a117228484542e58f4a0b9298bd31705fd3f7e0bd8fde8803357c20082dca457233c42f8c0124554c5e55a8ac8a62b20cc959c88f25654c4e1af8361063e0bb45e453118ec21184641530f8046311a986c1b718894c2e0518376a61321e441688b8a60f15e418d83f0a60b14c4573530383e23eba980c31b07d54bfe43f887925e94bf620b8cfaa5f7144c96652f984ae2e0297bc0e9150d4bd63db8b2ea5e707bc6af52f18f461e6433452d983e64b62977c0ab0fde19ca7d8cfb10ce54bb662792eb815606aa974c0e7150e419445e88c110f21ee43a152e78bea19ca972d19515cd4b8e25584b714be15dc57352e181ea2efa96fc257082d4b760ab92db863a0fc296cc19b256a313a96bc2ed06b54b562928ae8a5a707242ac82a6a5a326e460752cf84ae1482966c25705454b2e8038c1b0d2a095465281cb1de94b2654392c780de050c0c950ff914e05bc20b81f321fe44ca962c2ed06c14b0e0f98c1b2583095416e502f812a40ba708c5170b4518163188713183e19a20dec1ed1a322abc0de80068c0318143a586030c02384400752bfa25e1c6295ec17d001d4aee0e38c4ea57318dc04a8670a56f078411c52b5838e08e2959ca0d0492203a958c87b0e854abe0f7829f19f60a9c2888416a55b306414e4dcf8f8e33146e74fd982ee3f62955c06916a14aa607c81908c0b18ec31e860511dd4a9e62781ef05b94a963e380ab1b9d4a8e897817b03fa0b8a950c63111dd46b60a591aca53f161c1bf852d0a154a765078a0d15d548fe4c5923ea19f161c867529b86c20d7c18e91aea53340347fd52978c261ecc32b5295848e161416152938c2a1bc2948c9bd13820cc2947d03717ca3b845e286cb113e1e54389528d85ce0dda945c9a31dc94a2603d8bbea50f0ba425f8360a50b050c941c13d188942f681b88db217a1e545e2528196f62f5293fc31f20bd49f60fe8066a4f7184432a51bb8f5646ea93cd115117949de4c489eaa4eb1f0c45f4a37946e27944de8d4ea4e71f9c3a55271812e49be0f78beca0b70b140f1905a9f9312cc7e4526d9d0a112c0f882daa4d7281c60b87db03e631a44d28e98a4d3469c0f892679f5e174a932ce850ba5498e3f387db225e1d2c930c25905b9497e765805b05c1497618f86ef07da0334346525b847230ac1025259819e060a92bc0270161495692882db201a32cc12c81c90541494e45f87ad20c9494611c82db039232ca927c5391a6549366a9813b177140663d89018a49726343de89eaa49332cc6b75247a44a19ca917d22f15d13eb649e8faca48b1b2c90f5243965e2dd450d524183de08e291fc93f20ad48f616d879305c5472638c82dd05c61a448e4523b80f6311291cc881165948de03182e2a46b15c4171523387060f02918cfdb13c53a568978e94a45f0e045df522d8fd602bc33852138eea484a8f4d1e9054d0c86570832114e548ae42b88cf047208fc23481dea44323249105229827e32ea913c00707162b8a912c7eb0bea47fa90fd21f19f1488e42f8b8f244609640b98179001e37c47f4522390be23245c7825905ba08a40f78df1053d488638c921f8d222e3a774cee9171d48766678c3719b52f5e66b88da927b24f45eb521b870648665058952a41f0b741718517241d485e1ba837b092a0d2a90ac6df0e26180c7475213854e47a414f5211941628e2907c2dd16f209a2906d1ff0bea072c339920b81323314904cdf11949481e4df87caa40b199434b86dea4071844376520180d20dd28ffcee511ad43de87b832ea3fb17d436287131d1f227c74751fb8cd21b7c8fcc691174d18e60348638a3ef1e6c84785f90cd547d665c88a1113a2f145d388dea3e746a443f91efa22a479c8f751eda3e247b40368079150d47c6074813f032147be8d488790e8547b60ca819301d203d48f5c145150d47a6288826aa3cf1ee446051e5a02639da8f1c0f51975478620c805d0829477e005800d016147760be8f64a3b72efc8c451d98ab213740e48478a3af15c42e191d5858a078411f51d38c2219aa8e8ca0d14b1473e68489e4a39b21dc444817f0e31472e16e82e32393145c134518d8c4226fc8c69080a38f161c285ca0f0a1547160578f26a387095c41382a2a38312fc1aa8ae707760e0462251bf87020fb28dec59114c146ee6439114a3730d841af91b785da36928dac3bb06a20fa28d9cae1154a070a8d8c7b9165946be17582e9197546b609c8147225e1c6a8d5c255054546a645e88bf0f5a44528d3c22f045619ca8d2c8371175468e4538d22a34306dc10d519f8d2a34928cec5730b6d466e27485d0a33332cc64c5197a2fe14d42948ae9232b12ac8c9c57d0b7145ce8b982a6a32303cc5df518f939246365058a58a31737c47f151898b7616dc25b84ab230f15dc5745185895227fa8c1ce1922fe1d0a8c0c99d146945fe2db85bb0afa15dc8bec4b7190d)))) (q (q (q (ReplayFast.packedGroup 6 0x4e649cb8a670b3a11249c08a210a3a147c20e8d6705c21e7c6b742e58f3a0b926b3c74b1ace4e4a9c0d39714ce103c2148425068616749c085d309d627bc0418d3927363af462b539b8f3a1e9417147e38fc64e564d18c0ea703299c9c993970b3a4e0489782e104ca146c5bd841d13fa26843535381881e299c2ce85d309d611249cb939b110a4e042908d7f1ade0e9c1fc8063117e1ea49ca538194ce16742e984eb081e10a4224834327022e1a9cdc40f0852299c2ce85d309d60d0c5fc872b01fa2e1a9cbca67081e10a41a1859d02fe4e6c9cb82570ba603e45c384eaa737299c2ce93999702174a9cbc40f02fe0fdc20281790272299c1a1859d0892148450f8a2116f6174c27593971abe21dc3788611272a1e744ea88a911d22fe44bb872aa72f327c10187a3272b27f449489a111dd4e4e3f189a313f94e462248447001a05cc1d291711c6e104a9c7c191032a00fc0af8077271b244454e41d99362076423c538b92d61a9a929c06b00ee2efa83bc6450cdd17fe41388c0881f0d0c20d859d0b9e17fc83b9253081e0b8c24b93811c6a334c0f7851b2713104c71b9002a703039407c80fd04ae21a42258469054d103e92990770bfe16742ea8a670b9e103c9bd537f836a088a207c81d059a21dc2ce88af19a6134428d8413200638dc93a800900ae0194806840f0ce21d1416d86f8a4a741dc2ce85d514ce4dec170887724a622bc89552538b3a41dc1708d6f0f3e173c24b841b068622cc2ff85d514ce4dec22384f3045e089c929912f26fe219c150537fa25e21dc45e9089104e20f42fa8a410ef1494e43b88a91d9244fe8f69253117941de2ce85d514ce17fc1a1841b26f604e40bf817902e6221400788af26fe1bc430892a904ae071c89f8df1054222cc67f80330e6e209c0c788b7010e41da2ffc59d0baa299c2e7937b09ce1f1c2ff8dbf02fd17fe2ce85d514ce4dec2e784e70f8e106c1a193810bfe2d3417045ff89ce133c5d8859d0a36098412b8413200603e419a836b1b7a080c00787990f4619c433785f90bfe1cdc353538189ce1f1c2ce8e5385c62d3643b88be883716749bd834302da173c5a68bb1083635bc171851b04c2104c8018c33066a06a40d8800f023a00cc37c82db247a1ccc3cd866e8837133c2738bb102da167420d851b04c2095c2098c33066a06a4101800f023a00cc3cc87a3107a2dbc337441b82da0b846bf8d7b0836002402a841312c206c437c898111d23eea5a6c59d0baa299c2e7816d26f60d0c5a68e531a5a258486d82e11ade125c9c083ad225600346bf5381892e16740b68d2d12c2111c1d284f31f02306c0f7822f0df206a40078981023a00cc48f87330cdd394e5a6859d0baa299c1a185cf02da4dec24a8e53069223b449390db1afe35bc5148cd3045e08ac1d281a9001e046408e8033107a19bc3e188b6a1b7037486d4e53801a01846b7851b1adb256c1d64b4d8b3a173c0b68413200612544908e52881f111c12b84f3211d0d0e2ce855f0842103c5a683430826400c4908d6d0b9e1254729c34900c2015c17181b10df225548354d6d969a10842ce840f0686104c80189210632157c7298a67128a4e046b6912aa703103c2108343200616745a684131242157c223844906920024006937901ca38d49c0912c9ca70c642af85d11e4a12541a48009001a394c2239379270304bc4b85379841625b418a4e538abe4e021a1cb4d081e10842af859d073244ac729834326f217529c3c0fb12e14de6041855f08424de4264894514d21f1c9c38d2d124e33329c3c97f270b221445743439ca6157c2ce8421073244ac1cd840f0b9e175453483431a5a25fc9c3800f079e06bc0d4938501294e1e08d81af035202849c2c73312e10d0e1a18341001e112c6bd811b08d206bc0d4897114860284153873304d21d24452820305c5394e63b8e52a7034de489589451ad93a1e43b88ae9adb1324041835e96ff12a4669808306c12d3620784210b3a2dfc6b6839b001e2d348824d6d884216742099003066e3a1a5bfc42106062dfc01393831ada400c743c9551ca725b44774d6d8b3a0c0c5bf80271ca629ec9c1802f0abe0e6463b840b089623bc4d78d6c9ca71084729841296ff10842af820b12da259c1cc88ef17622dfa207c4210abe16740bc8173001e4e04181896d12ce23bc9c18cff0b9e082c2078e86a7070cdc2108374a70305b409c84210abe16749bf816d02e605e4007817f027210842ce8449088e00442af85cf0baa299c53484f3110a4e040c98191117e01b43d692e8a70339540e3913ea6ff44ac9bec08303254dee53485d4a6f32e0453385d09adb46645d88d6ca6ef160c6b953758b0616e29b9c81111514dc625484e7129227a2941d2c701f6149c9418194a6df4b1c07e8ebd0a4a4a0e0c8807b25062b9a9b6c949010e19629b5c55d1abe4bcc1139342a6d321ec4408b2e9bbf377c1b953678eca1fc29b2c1f325694d8e3dc8bb8a6c305cc7fb52c182ea4b029afc4c70b714d76067925926b700240984c21986e0a6c610535983de019a9abc55d0b9e3a140e4829d022608ea9aac079031d4d4e18d835aa6a33f2494d534f94a228ca248c31b09214d361a883eca69718cc04d8670a693176c33953478eca1fd29a2c2292687395414e5341986e173a99fc4b306364cf64e08490a677) (ReplayFast.packedGroup 6 0x10a46b785d704d2125406e8412970f10044508bf714d2237c8bd8cd71dca1d3444e887706860c447d78a1f08f615842a785230b3a03e49e08b871c6a334a5c3c0f90bae2e1c11f8cfb00d206d40c78139028a04fc6b7824304d20a1c663872b10620f041e182ed235e13fc86653c1862210045348ee50a9e2e049ca517b86223ebc5348a1f0ac20d0c2ce917aa75b268c500440186860c447d78a69143e15842ce840122f7125c0f885d71acf4e942144ccfa52e2cbc5bfcad522f510061888faf14d2287c2b0854f0b3a0b8c6af817304d2213420088d8943f10946674401862215841a1816d01f204e46b4818e8623167418893ad08024d8417144018622103c214834316fe03e4200859d14d2174c25484251ace251443b88a11dca335c5fb874d170e334c3f084f511be4efc034808704721cac3bb8d391412147c50f8a591ade25dc4de89bf027223c467b86eea77f063c1b0835f009204fc8d784852767270453053ad8622103c214834316fe03e4200859d14d2174c25484251ace251400893ad1dca335c3a68b8719a6073c3f084f5047201a4052818f06c20d7c80c8049027e0bb48d78323090a27048298a5aa75b0c44207842906862dfc07c859d08d74ec41714311881e10a41a18b7f01f210042ce8a690ba610946b3849708d60024005831115fa13cc10184470e9209a457fd3b105c12bf60f9822f0b272fdc46c43118012125c07c84a914d225144508ee519ae2fdc10181cf19a61374117822b09ea237c18880870e6a063c1b0835f0c06012409f91af0ef227044c489e48623002c39585fd02661de401d89ad062111ae207842906862dfc07c84010b3a29a42e984a9084a359c4a2846b10ee335c1668b8719a607bc27a800f074a14845048a5914be27042c98afd15fe2b8c56882e906c20d6c036929088d710042ce8a690ba6125c5bf840f084a359c214834308d600346a38cd30106080c3cc88d91d7a2172235c497001e05e40f781fd05c213cc5fb844708d609a49adc8231a712dfe200859d14d2174c6b3840f085210941a18861275a4ecc12a93bf054e2dfc24b82cd11b2236c3cc820326b61b525bfc40110c2167420784250852359c53485d3275a4efc15380e52766095412b8083095225141a193c1001e00f40bc82e31dca335c3a6818f16fe0d7c09f82e905d64f0a9e0c40110c2167420784250852359c53485d3275a4efc15380e52766096412b8083095225141a18011024e4f047728cd70e9a063c5bf835f009204fc17493c385da2efc56a8b5d2522267c4f253c185c6236446d817f0e6a2e9a9dfd3b304b2095c430846909e6125c9df81d51dca1d2c17188d911b605fc3e8873513ae259451353bf92fa4ee669c8957144d4ece4308e7d05460a8469c8469005e255c27981dd08921d1c51353ad8b3a334c934c257054244fe0e3822726c235ba200c343081e10942148d67275a167420085d319a64ecc89f825727720a841139268a773095c43388550e9607cc934d3b11add44fe1a1840f084a10a46b393ad0b3a10042e984dd19a64ecc9dc8827107a4ec489f9133277e147c5108d6f05c21d2c43b92750e3e17d493453bfa27e34e44eb890112ca23bc6938195010e1c7c3188d84a7730d0c20784250852359c89f93b8a77b101417153b98686103c21284291ace4eb42ce84010ba6334c9d9817f117a21dc17182e11a8e07bc121800f00224f02200c343081e10a42128d67275a4ecc2ce85cd08024ec489f93b905c221dc89788bd24ea44fc41e871f032a17d43f280690ce544fe442913ea7734ee40f882cd048625149d88195211201a403c93bf278220b441c93c304fe14ac29e93c50f524e2c9de53c5917e4da457489c1096627a29e1c1b504821ea480688bf04ca2204225844d19054f0614088bd050a230443d93c0a77f20f49df88bd050a1adc4608803278314f443a4aa7836a2a9c12053bf907a0a029dec71f0e321b1433953bb81a200bc00753b9a7620b8c9dd8877225e49d43f293b8a77748f49dcc195276b01a411f53b182720642200c40f0b9a0d0c21484251ace4eb49d9859d2762219c42a874b03e610041478cfb17da1e4c0348d5105c510060f984011ade1e4c0bc81731d2e003a9d8c59d27624ed49dc82a1005e072c0e4813102e6034c1708d6f0f3e44bc3a5926d103614829dcc25704aa09641458131004e00c45f681f303e21d2c0ec844aa76b4ec42ce81151be2049c0bc81ef05c635bc12b828b17da08ec90580570f261fc43b493b51fde112c23c93b7920a0c4a9dac9b3123a23b486d841ca76316749d882a2a767167407280f901fa22cc43493b184ae09647f182a725a605e40f781cb08960b8c3a5833f0f3a3fba9d6c083099238d407c93aca75f1d6c11153ad8f8e039407e886927574dfc15353a98b3a22bc43b93a7910a4b3e0bf82e29acf103c2ce8a671ace0ff496793810ba62e04269851f1af54b3e2078d6707ea1094214859d14ce4e041a192cf274b03e471a53a190721eec46052cf8ba64b3c5c05399894624943ce89d49acf299c2ce9399081e359c214859d14ce4e041a193a104ae4e8e07c8dbca743103c21284290b3a299c9c08343116638d29cfccd705c14e7639a939799ae2362945d28b11b1343e245804d1a1d34061108cef09160134680538189d6174a6b3ca670b3a)) (q (ReplayFast.packedGroup 6 0x3c13381eea7af022403487ed048206d4043823f00ea02049eb8477039a4f9c9f4540783e61d2a9ffca010f4a1d2c40b881d11b14fa65328dfca7cf1fb49f3872f1aba3bd29f3c53b108e4fa451c81ef001e02e45df8a0f15d14f5e04480690fda09040ef802f036a021c11f807501024f9c9ff8729280e4f5c423853b27d14f5e6b287ed28122efc9eb8ae8a8130784077814f281221dc15f540994ca23644138280a80f1fb477281f303e2112c27a8ae9177e03bc33d94050b2729942c95405908e1ada9ffd3e7035604e470188470a764fa40b68b5107e14fa66b282829c071fb45328e931c0623729f3c1e10fda1cbc0d5813916a23bd46b282bc9deb47fc0f98bc496a3160c2c0816c87d3299442e8e928717022404384a9002a01a426287ed047e09040e481c7010201d425584b727ba4fac3a58d1707160d545a883e89a2f097412f93e696a307840728dc9023e07d422584f507860efc57485af27ca2efc06282bc87d31fb45a8884f05461fe41f44b51909e1cbc46b88190a031b7c4818ef487d3148c3f683e927c630640fa800f01722efc6228ae90aea283c51c8841165a225452f43e98a460f0c0788bbf15d213d4225856b094a29945254015896e13142558355010e01d4040808900d212a468b801527ba4fac3a582590a022d445f681f103de372414e829f0a462fbc60c882707860ef451c80f107d12d460348089010201d49ee93eb0e96096404381c9038e0e2c627823f1ade498c6598733035606c4219811e8a0312a40348089010201d425584b7002a13149ee93eb0e961fe49f48d17010e36fc80343e98a0e32ea1c5c1f103de4f4a00acd17096e12ac1a98355010e01d4040808900d2005441e8839105a0fa4280812328022d449379065150e321c1c5815107d9140629b8501280a4ffc5748a85038609fa9ffc53727fd501629b80ed177e2ba49ffc4ff0b6d140628080e501da2d446228b2d24df1eac43f88be8a0314dc1dd43e9905a20f413a827327ca0eec091940107d60fb428080c3185d00560408075095612dc00a93e50486345c1a98355010e022403484a927fe49bc29385af15d22efc05c83e90236003c953940390ee22f21f4c08100ea2efc061808700d20fa4a00c42318dd49be9378aa7954e0a22937c0bd24dd4ffe9f28537077603b4937cbbf15d214042db4015896e01d49378537050a0a0c0768015118149be68b84b70956021c03a8081011201a425493ff0a4e2ba45428bbf25fe02e4a0080e502360a0400781b524dd50065a880ef05024f7c0e153ff89522a9c1414f43821e3d0a9fec1ef0592003c08d81a8a5ff22f497f88c0a7f705b46378d6f021e046c89853f982de0b829fbcbed047e1dac3ed874aa7eb221445e53f3853a07c460c53f1a45e0faa9f7d3ed053e0a8c0e38bef189e07c416e53ed9b920464953522f86fe48ba68bc4a900d202240408075095612dc2628d1727ba4fac3a587f91b8a4fa63d593e8a7d7072c3f38240a7d31ea43db823f04821d0c0e481c7150e321c05c84f527cf003c0fa844aa7cb14140648cbaa7c7047c2b482a2a7c315fc0ac82c2a7bb1f6c11f824127b307dc0fc93d29173220c3d588b89a2f35949ec93dd27be345c2d782829a2f3594141852715d22efc14080bb05860af443e88831a2d4f7e3db88c0a7bb4f649edc8c1117a1df43db887d19054f66416883927b615d49ec53db905a20e42db852727b32ba459788830f5622fa9ebc52727ab15d42db53d38392071c9e8c44b001e13d405c8cbaa79f209c45b53cd8ff61d5c3a153cb92a21a3c8428396a79322246e287ad117a4ea641487429acf379c11d4a1f81ca2fbc14b8a1f1ace349c6154d678a462fbc2aa8291052e15842b48a1f1ace03943d493a903e237143f687eb278f06540c8914900de01ec9dec13b18894ea60728d2717d945ee70282dca1b703940ca4d6781ca12a424a849709aa124c9d88d6f1ace35c42d84d6781ca359c86d80d3001e009c11c87a9211237143f550db8876104a6b3c00d0876104c69689610759287e5f78561052e148c0868dc9183607d46058bec880325a44b788ee87eb04e41a1c0fb03210c461888a45062215847d7854f06860fd42008cd303e208fc9e1840580d22d62200c3110ac20d0c2008d670849100620083111f5e16742eb8cd9092e4ea21fcc96121b50fd620083111f5e287c3a4874707ea10a47a587f519b10fd61888faf0802287c3a387490ac2156c2a7834307ea0fe49de8cd31e1245ec202926d11494ef62ce87f50fe64e945c0842514f6104c1bc81731a4945ee2ce8cd303e24ef478443f9862215841a180f9143e3ebc1fc93b122f50fe61a187470e92100418885610ab63ebc2a7859d14f6128424a93a51e120ff4936912f05c50fd61a183110ac23ebc1fc8a7b07ea4e947a543f9a78e287c18885611f5e0d0c1fc917aa78f0c442b08343278b03e49d8517b8b3a34b421293c5103a45ec17153c59ade45ee9d281f087f310041888561068603e450f87470e92153c1fc8f4b032a01a43fa8e3517020de250fc3110ac23ebc1a1917b092e07c49e193a5143d4f0e2ce93c18852175a8bdc3110ac2153c2ce917b05c6357c0b98268a2f710045c3c7a91699100618885611f5e153c1a18a6908023b9444e917b278203e45c38b8f1b7a1f729e0c59d02da) (ReplayFast.packedGroup 6 0x204a0f85d908520f0c1df853d0702508435d85dd188d507e082941ea81b12a4a088105281a507e29183c2a81b1eac25485d30bb2503c214511b87160224043801506a601d4040806909522fb411f87a9223610a4217940d283e174aa10c2811a7a1aea45cc2810d7622e469e541f8ae2503c0e48e8511120fc41f588b714be03140ac837f07061ffc5df872316ea20ec50d540fa81e11342b88b9d07e20fac062922f000e120c54d8a61110a0572a07cb9d1d09503604384a900d202241a980150716446c0cf823f0f522fb42de846f281a30dc2258511173a35baa06c06909520224043801506a6446c2de819f085e10a423d84490112021c00a84a900d208fc3d48bed0ed60e2c1aa8075010250349188722a81b11bca0681df173a002c728540d8a4615841468d6f077a221c0ac83810de24fc684e88b6a463148c1e183bd020a48bc2b0845522c320ec51d41098a4615841e18a3b1076042288dcbed0bb2175c7b3846f0ae214340d4844b02720fc42cc505d907622da7c4c089010e175c2ec806920b206c47b39419093a0b5402d846f22853d9e5f6823f0ed611bc01781df052d0e2e044801506a60d5403484a9071608fc3f684b3097e01a4044808717da08fc8b0876b20ba10bc7868d351e2e3d9c7c48729005e42840d4505d811201a40438bed047e45845c780750102446c463940d278648bc9f8905d0ae23b2a88dc08922c22e3c04380750102446c214922f24620fb41f5940f027215c470282e2a2c302245c7808700ea020446988c91ece446c21485c5245e41741f585911d95446e7b3808700ea02040349059036200bc4c39055281e313a7b3c089010e01a421790590362319c08d813922c2261a1c5c089010e00541a9835500d212a41c587d50fda2e3c11484b3097e3d9c46788d314d2446c21790590362046c0879322a237021c03a8081283e446c214922f0b220faa88dc08700d241640d8805b040a37242248445093a446aa0fc08700d2507c0b684290361507e03a8081245e507482e852304b20a827b3c08904522e3c3f687d5010e50447b381f12786020403a922f011238145c7941f11b64174427541fa45e233482e8259186e0a827b3c087282207847b3541b88523d2a7b3c089010e01d4040940d2462225ca048f67178a236ca0d8523283b021c03a808107860ef4072922f085241627b3cf6717ee236ca0d8523236a1582a0dcec90bb2417491784289ecf1fe4a0d85230a863b247b3541b878636440788841177148c67d58fcb1f8e48c44275411885e17642ab9418a81b1cbca0d84291e9648c4783438b8112021c00a835500ea020403484a904820e2c0e381cd039e5034a0c8429085e3f34397810507860efc291853d0ba648bca088e849f9b237c7e688dca8371644a098728a83317642eb850d282f1274225540d8112021c00a8069095209041c5802f039e07340e381e106a60d5403a808114d612cc25f9417281a35940d4905902721ca444b82bea82f07cc0f88e851dca1d2c225826509ea0b84574813902da2efc1f68381085e2bce67185ce87170224043801500d212a4120835500ea02041c581f303de313c00780b9177e2bcc22681c903a211bc772874b04c60b84a0b8a6b0b8a12cc0d48ae901ca043c29583c2a82f176446c842f17ee2f14918c54323692bce0f7800f03e212a4742844b04c20b84772877715e629ac6fe4af3896612fc9e8438b8112021c00a8069095209041a9835507162bcc226844f097e29ac91888df11ba1dc47e6c79f1f9948c653587290e5e48c42b8849d08961654a09c15907e148c62e985d7085e0f0c0828c37094a292a1c5c089010e005403484a9048211ec2598a6b2462112ca09854d0716077aa09c5d908520e2c0ef941111be237476f884f0f3e22c2a08c72902b233aa1c5c7450e8e1dc41c5523194d6111c23793d8a36b04141e14af38112021c00a8069095209041a9835500ea02049188447088a07240e8846f08ee46d43a5877b03ee1e7c00780b9177e2bcc57484cb282629a4297941111ae1cbca0ac8471b2150460408075010e503403488d12822033c82c541391ba17643948429085e503e0ac922f07d946d60f0808700ea02040348749040a016ca07884d10962044a0888dd0bb2174c3948429085e15c40ac922f0a8604148da5411a81a3622a07d3d327b229aca0681b103521ca439780e5112e211ca048ce0a81b10a4217940ba45e41729ecc5d90ba64f5e2d58428a7a729a446c881b1a7148c60448087002a01a4254824103c20d5403a808127ae072c9ec874b109e345c918856114d20a8c46f81a51d1548c60448069010201d4043835506ae00540f093d7095209040e593d90e96345c42787f927a607d46e4800f054602e42918bbf150e2bcc57484cb141e162451a8a3913c227644c69231112a1d0a9e9cc3727a6112c151806100b613d4072811f15d22efc1df837d070210a42ca8412a7af12a412081df0e8a1d1c3a6877127ae502c46b88b120aa06ac0d880e5085210bc91785430775502e394872f112e22c442388d914d6502494e8a3313b22962a04c7b10c264fa64df8790a7af29a41c5c8df11b222c4394401586a601d4040808900d212a425584c5096e00543f6823f04820e2c9eb81cf03a24f446ae8a65140d4f9e07281aaa7a307c40f793d084cf))) (q (q (ReplayFast.packedGroup 6 0x2ec65d48b9a45e0e04a118a73107e20ec61e42b3977604241c58087002a0d4c0408069117206a409c83f107da0acc533859102de221437786f1019a19349f842b397760d4c0348087002a22e40d4813907160fb41f8847d09524704159807501021f0c25f922f1739470609c857107e12e762e7855f0aba20fc5ce909d916e337e442816e91732eec1c58089010e00541a9835500ea01a425480e5213a4704091811f0236043c41e800f19be1ea411f824103de06d445c4cdf907a173c2b888b7110221ec1f883eb018a337a8e0c0e517760e2c1a98355010e01d4040912d86ae0efc1e1844f245d4276072852307863c1e8968ce297770acc084838b0112021c00a835500ea020403484a908522eec78394010b3a043c9fd85cf27fa3d9a783c4a900d202240438015010201d41aa838b02120acc5dd8f07085242742e7855f19c620fc89681a902e2458e44388bca25b046c0878f6703ea003a84ec4a900d202240438015010201d41aa838b02120acc5dd8f07085216642ca844b1f1206a40919059907a41427c4c98702d2458a783c4290aba047c2e781a918de16644c381691e0d2eee214806909522eec654873302e206a40728dc9077e44b41e1837d0a46173c2b885990b2a22242258db9039201841208d210f521a9c45b8a5f14c223c441d88351052253c6848a66995310a40908723035231bc09c898702d2221c0e3824117da450c3d4849d0b9e148c2b086f10dde0f0c45b80c121392eee5dd87232842299c18887c317392eee214883d020a1aec1e1864f0a46150c5ce841a85670e2c0448087002a01a415984291f0641640d8817102da261c4438a6302310ace1c58089010e0054159842f1e72319c82c88870246047c531c83d11790ace084838b010e00541a98075010201a4159835714c6299c25f922f07d60fb42c38139088606ac57c80e50a8e4702531c08100ea021c1a9838b02120d5c159835514da298c2279423077a0f0c41d8ca894c700541aa808909965074577852d15c50d5e23e848319d60fac647942714c10ace1c58109002a0d4c1aa808700ea0204044835700d220fc2a19421147242cc1de850705650d5e53384b3097e502a084c38b010e00541a9835500ea020403484a917763e24214842f02120d5c41c882d14c60e046228b2d0f5639b28b1c1cd22850d5e1ab8109010e00542548bbb1f1210bc214838b01120d4c1aa8075010201a4531838106fe0ace0038a9b177e0acc574847d07e204e40ae81ab01ca22f49ed82b105010ace229844f22c604e40b783f1117a0acc1415163835603941444a6387d60fb42b881390ba606ac29180e507751a662e9930305c50d5e0848087002a12a45dd8f89085e10a41c5835706a60d5403a80810d3220f408291b50a7a0efc541922f0c2a120c48d46998d3215c400a808709522eec7c4842906a6298c09c83f094c700542548bbb1f121a642de8571010e10a4040807506aa0e2c21781092842022403481ab023a41848b18bed047e1dac0ef844d08ee039436e8d3914120efc9178483110a298a8b1c1e103de221c88dc15905893936222849d1c991a66040807506aa0e2c043801509522eec7c4842f0212508404480690ba6148c7d791b50d3206ac7b381f520c11a6609c808100ea0d541c58087002a12a45dd8f89085e0424a1085d31f5e11ec00a808709522eec7c48429021210bc1c5808906a601d4040806907da0e041c1922f097e458c0f8888527ee1bbc3fc90808213021c00a84a917763e24217842907160d4c1aa8075010201a434c8121035604e41f883ed0ae211f41c0922f0ba629cc22a8a9302111a66043801509522eec7c4842f085202241a980692462174c88d94250d31446e2b883f1027205640d58e851f3f37240f78db88d3300542548089010e2eec7c4842f085248c42e9857107160d5403a808100d21a645f68db9038e3a1482a8889035603941e183bf14c2113c241922e8d33127488d8197021a37240f7806303ee376c34c82410542145c135844b1f3e1d1c3f889a48d33376c0e581c90e96112c28c8d39120225dc34c89550e2d446e0d58c9d00b64154783c1c722852eee043801509522eec88d84291e0d446e5dd84a9010e0054044911b28220e2c1a9835500ea0204034940d0e4648c42e985d9093a06940cf942528523a1422588890a2e1454151829d104e376c9e781c703ee193c00786b1285719d4071542983924b4c12087991bb550962b8838b010e0d4c1aa8075010220eca119425090633ac53083eb284f0314444800715360572a12d22f077a0efc29680f11975508e22a844f147548c61c5801506aa01d40408c3708f648c2a06d4110e660484a0685d30a460f0c1de8ca9870232a2a06c571093a0fc461b815903e607bc8b44bbb8952021c00a8089223650441c5835306aa01d4040940d0e4650845dd941aa83f20e45964bbb895250445dd81f11f5e174c2b8941f28452eee4438159177622f2a11c3eb07e248bc0ac844d03e2332c2255421907e150c1e183bd147628e407684550a0e2efc574847d283f120c647540d8952021c00a911b28220d54082940d281f150c1e1540d8952021c00a808922365044082838b107a0d4c1aa807501025034a0f81f127863ebc2e9940f0c9e1aeaa0fc4a9010e00540449411020a0e2c41e835500ea) (ReplayFast.packedGroup 6 0x3cc07c80e714d640940438c051f8e1c841558bc5128e021c6028721198240ac0a093bd14e6001c5618acf0e2a21dc44d874b0e9a4acc47288e31416534c52f858f06614ace4888b1f15b22efc1c9868b25661ecc98d52b3996242945738d6517d70d5c285471591aa1ea45f286570c221c52155c7d30ef640940438a6b1f8e227c46a8827198205049de8911163e484434592b3165a2fac3df82830556086a812ca6b0e561fa431c8bfd29e240a45e2884b180a18bc81286690ce2477c81a5025a04a31caa78d4f1180a227aa78c72b29e153ce3f4872b14d653bca78cc0511361d2c200863116a553be3ce8a4a97fb1fa43958a6b09d6237c5e2884b17f953b62108399041553ae5948da51586534aa73c9451b1a27929c1c96f0d4d122e24580e501f603e4a6a938300d605040c954e38c622e6a9c1c52329c610aca7394e5041610041cd9382a9cf10ac27385cf007a53a439594e6a9d301bc81554e78fd602bc11f849d040a1e7c3d188d70dae19aaa71c1412991122e138852301f603cc07c80e701ca29cc5df8ac31666538c4b8854129c2539ca7484211e1e082c17383570916539621084e7060239842e7448ba9aa29ac4e080f301f212cca72894509160b044f489e5112a53aa245c4b309160d6aa75c98d0f9553a60a3858b07e2122c15e54e781ce03cc5df80fb01f225c4a70827103ca53a4a734d5780d202146ab8631095241b43d4821ca987051c71f94c307dd539e07380f3177e039407d80f90a46538c4b894e103ca1504210820b12de1004a7383371c821a9c1ab8d9aa9cf03e407d80e701e62efc4b894e103ca09dca7754e381f603e4a6a80e701e62efca718a73158609dc13889710a82538420094e703ca53ac1cc844b29da53be2588083043153b65d88b84a9d70794a74c1470b160af2a73c37d29ce051c2c583eea9cf0f2c200896907363c3c53589c1270612cca72872b0fd63feaa72c08714d6250c1b089e511f60bfa9c1ccfd2705538e23d897129c314bc2a08ae8a9bf149c2998ae8a0ff39846be4fc5a0fe3f12a6ec3370801536e1618487057d536634886950d264a62a6bcb850801535644490ab2989534e1af835d08a20bfaa68c4b70b75533e45f88bd0f56419295ec7171fb24af2a66c0f912e1532e2a9844aa99301b40c954c7934227f2a62c0f9270d530e4a88394998724640288cc2a98303e4a5d54bf8e3a1afc38d54bd8a7625c2a5dc83f12e152e638f871327cb18c4200500f8e3e25a44b788ef0c621c4c34886c5201d45de1f883ef06360c749f2922722ee0af2a5bc8970de152d63af8023190552ce53b8b350f9943c630a90f0a96301a432b902ea80f0b841718259280d52be3d688b6a95b0b2c6ed82a0a69f4d3c4f154ab8c5e1d2aa54d12f294f0b640e88cfaa94b1c6ca51d49d225d1a8e00686330d4552863188348a93f08946b3549d8ce21d9c336549b81560422a4cc00f292f33147134db382ea36ca9f9c22527e5525644d884f11ad524e66b88dca92326fc3c48a60a91f21ec596548d8606485aa45c2c92559521e385870f290d52260048e551bb615a415182a704b207543a552d58a624b52a43c2dd093a0b82a42c0090142372464e548385920a72a40cb2f16e951fe8598ed304a551465ae9450a8ef51dc46b884f0e9551f666287eb0ce551ee4fe8c0f28f312644ea547790b6235a8bad1750d1d51d6427947384b20a7aa38c253160f17c45838aba9ccf399c38d546f8ad20a9aa36c83d104e3aac153546b8ce200b433454698a6e16daa33c4b70a6616d297ad2f515d13fa60048dc91fd151964148b2ca8c706440c980eb28c301b4622545f838e002c0048c1b1b92450c153829d0892205c135545d9b9206aaa2dc1e503ce316e5718c5aa8b31edc3d5929d1471515e03a8f9aa8ab1ba4377804b0c55514e82a81aaa8a333b45e1899ca89f2ba48d78bbf02060f0a854cae9150a42a2a26c53515d1512e29a8cbaa89303ac5df544780f203dc0ca5445931e27aaa21cd430d761774685544180d202142738f6306f229ec61b91430b9e0724730543f94f60de2a1ec5990b9d3cce041902a8a2b17542ec84930a2932c62588f3291ef0d7c1ac88f705d232c2625c0c90a0a312a1abc58f06ad4ef60a093bca1b329dc86c4e818a7a3a02a1dc2850502116462345158a2a16aaa1cc7c326d950de2f08658a86b0504a19c06f031950c623981dea85f00e4485860ea85b249c0328644a85301a41bd542580060014a1253cb819a4f2aa13c62d0bbe1952a12caad150e091414282810a7a070a45cc247117150862298c82a83b0924597541180e63e4aa06c94925354fc62a18f009777090c5dd53db83624c8e120823f019e00bc991530393823632918c1b1035e02546e451c1a062372404a816b036144b60d7810d1f01447e0b290550232427a780cb4f1472447c51d4eab907620f42b04bbb94123aaa5cec4eb0bb233ec12080552832127410284711e0122e629582848dd713ac2eb438b81d606321abc58915d10d4e3f68a4a81872b845738aa5188a19ec07786b30bba192c0e186eb01860a1a159d0cf15ce31140a8867b0ddd04260b781b0802b04241c5801506a60d54043807501022eec159842f06ae22e425f922f07d60fb42c38ae7188a02ec1df48b986ae299c89688b9077a0fac1f6844f09ee)) (q (ReplayFast.packedGroup 6 0x51e63189478aa3717d42fc85f70d8a546c74789750ce22ef44ab86330c5e1c64007874b01ae2092a8dc5f50bee1b1432e8e8f12ea255438954ef9d8a280a631c14718c60aac0c853dd8eee303a83bc44503a230c2631d5192a2216440a390772a5253bc427874b07e24f74535951b18c630da9eec1930b6e16e403480430a6a12a423f93dcaa3716440a3951129de217c1f79529109e1d2c41387ed2a3229ac2758c631496174c2d589bb0f4a13d45308a5b047e223c44b894f00d23b8c0c780fd01d6546c195952b8bbe1ac2a77d5110fda1644a9594ef2a561644a8890772a521fb4a8c81c92a5a29ac27588d91496174c3ce849f13aa23a44dc8dfcaa5b051c1f783f1032240ac2dc85b7017e010c227847f0a5232eaa95d5110b22148c2db87ed14d613ac46c8a4b1f0b21dc7c255298fda051c42d81cb1d3e0394153829f0486144420b8cfb03c20af2a77c2a70542034411d84a90b7213aa83bd5110fda21845328e9311b241dc390889b113e1d2c0e58e9f28df039407e946ea0ef544443087ed14ca23642c88f7320ee1d2ca77879f205601a411f93d3895216e283bd51110c21fb453288d91ee620749e9856120ee3b2401782a2a7a75444430814727a60a8ca93c5231b814f4e0728190a0ef21843f68a6511b220743a48e9309d615842ec93d30546268436a83d702621cd43078977086a003447680af20ed53be27587ed29de1d2a7b9c7451ee5549644d889f2a47281c3a55521911e0942a8fc96512d64a82689c8d71d1e1d343ee8d131a155476124888f0585546e4a88395210a1a3aa8bc78f03d55446a8b95112a33051c0c880132055545e2c8814707de545605f8190aa23051c2c888892a26543ca88831d000e2abc45f8f33058a1e0e3c181eaaa2716440a383f0aa2322242c88bdf2a1e43dc021902aaa1f1234530550d8a360374135550783ba1d2c5c79506aa17331411f5509898e021468f550783f208faa82c067001d540e410826aa9af138ca6b55018fd247f6395896f08021a9c31891fd0cd10aae07d82ab01f252f462f515b827205240a3897f083e0cdc690915b06f153d607d94f381f21002721ca210e9538fe1bc83d306ed36565398a8b011d355e9f28670984715d42bd8ae6908b225c71f42fba77a064a156c57f17fd0aae07d80e501f225c415582fb055a308ca6e83d91089308e27394dd1b292116273842b29ca082c8ad83708c43215c31048338faa308a310cbc5119e308a245c833108a2cba156cd5701f603e44b882ab05f603cc07382ad137e22543da81e709162efc03594dd08561e441108621095225bc3538e4289170ab40f38d570f6a2254245827304f20afc16081890b1253e4111448b855a079c6ab87b5112a54040e0824729f20872156c0fb01f225c46ab848b21620ab28cdc98d14750ab607980e72336223c12482ad177e05040f182be855b03ec07c89712336092444794f5091603cc073950103ca53cc16185890559540624582c106ae53fe0dc8282a337355c07980e71ac62cbc59693bd188a01aca7f8b2f1ac6466ca7c8218a9ff07040dc8357057953e625a84c115d153d607d80f912e2355c07980e7106609e46b18b2f165a4ef462294f900d60d5c2608218a9e705240a093bd17d62cb44199210a9b7078c162439391ce2b7c1c954d58c2e1bc28cdc589048e0af2890c98d221a413a6cac42b06e5224e4498cd49aaf0bec07c94d501f625c41558d56855b0ab40f18d63106636526cdca6b18c62f126abca6b09d253742158373060239841ec919a85f703ec07c94d512e20aac8908d9b05f613a43f48a4b181e355ca61c9250801355e274872b085625c41b983791bae0c1403489b929e6215c814432b87de0fc41ca8ad916960cac48842fb81f6039c07c80f329aa122c4b882ab0b22448439581470856100485d90b107e20c648e282fb29ea358c6ab42fb828e40ac0358911188a2b6458f90b105f60924419888d29b64a546ca42fb828e2cb444992951c7e530c346858b11c640ac0358a73177e2b0c57482fb131e13040dc8462a9fb26fc44a8a60a9f701ac62254f9906609cc4228d63057935668588d58a8c302bc8e287eb094208fa6cdc0fb01f253544b882ab01ce03cc24591210b22051c1f8831928c229ac395842b080242c485d94f51ac6366c6abc2bd0382355aa7ad0b12176358c15e94f5038212d410c54f5857a0b1413988951b21518621591c4a243051c215859107e20c64890902aa63b3f4c574531b86320dc2812c5f90dbd3bf634886de8d17021c60242ab8556251424580f301f2039c34588e3141642c485d8a35131e40944df89d9165a518477e502594b2296c44a92b29dfb0d7c1b082ff15860c84539824d0b1205040268efc8d1703ec155848b29aa03cc07c80e729f21a2a5f5c911150e2c7c98d87428d1730144a28193205604e40a093bd12222efc56c8b1f07261a2c98a94f5204a4c7425984bf1aca2fac5745025a9f633149c19024a9eb13246d394f4a9f71c849f294f720722e9aa7cc0fb0916535407980f901ce01a4043818900da35a4a7c88970dde42ec84054f9a7ca53de3958670a9eb356c59654f186be4a444f24e998bf202943354c2399c6155c2e48c2303f23a6298dc68b26294ace5978356a04b1c849f28fd88e2b195432b87510be50aae07d848b29aa) (q (ReplayFast.packedGroup 6 0x3d2c8288dc5106e1ebc59695a78322065403b93bcab4b1c7c0bb8703204a003a6b6cd2d01b235b2ad1d5a31f6a13a2ad1cfb51b8a1ea483355a1877e0f0422b82fcab2325b44b39590ab3f20f44b84c998d4e3262acec42b06f5566e47395999382321aacbc39715be239aacac52106fa0ddc17383beab2700bc0ef412f80120034097506794ce1094719903d1cc2419aac8cb8511dd56364aa8c98a9cb04e420952738fb649ca735c10b1cd528163f687711409510e3ba866ea8531eb444188be9e9720ac43e88bc9e1b37ac1bd4e6b884a50a4786944319fa0e6cac68f4b2b1e53941058e6b20a1563e856855cab1b510c0578f0d2b131f0c6e24f0d9e1a510ea149442ab071664ac18e60a887139c2128f2714f6338ca72837a9e4f10947934f0d89ce50a478684252b1201a467e839b2886173c6718a7b1aa2104aa21ccfd073602e4057806914d210942b88e610b7e0c0410581132886045aac5c943162e2efc2f0865520de1ec43165443908e1aec2f085dd031a0504a1d82b12885371e222846f1b8d562653587ed0bb2175c5ce846f1cc13d2e5338f4aab0b0b9c1bd542989ce561421285cf0a460f0c1739429186e29ec1b95429a8522d62ac1cf632b05561e6f588beab0b39842cc842509ce3d8c693958386f611cc8a15581884a173c9a0852314f655fe1e182e706e155f642f87212afa1ea45c7906f0d22176c36f557da5a63984a4a88d71d1e072c7a6829f01ba05dc209557b9d1e55e639088d6aaef05240c7557584d60a723fbc4210aba139ca7285cf1cc2476448087f6aae310842ae9570aae710842ae885f025655c696982a71cc2071c2e784e719a653b44828d40a8c31fac21284e716fa3984a309340aadf001c5df8b11179218ac4c589bf0efe278aab6c0f726a955ae44b89bd0c3e29842b8858f0b12558c25494e6aad303f40c78ced00f201b40038bbf16220d5ca7e8a61137a18aaa9bc7eb292f1c94a9b9567292e3122ab3c7252acd54de39287eb2a6d559e3178670aacb24640288a78a87b039407e90410aba1084268943caac7157421085cea9d31c94a7455618e4a5252a9cc0e501fa54e2aafc84f10b61d2aaaec6331891555eaab80fd0322511c75e8e35027204ec0a08087150e5574aad9069810e01a407e8d690e4a557c35d86b70bb619d433590690c66496c62481b50a860a22aafc827108e235ca4a889f1d1e31240e58009001a04c47a6555d9726299c82888352791556e4448d82aab31ad435b87570be1555e07e858318be14c429285b909562b9c0c89447277955565058a5aaaa717847065551897a0bc41b05427977e2a1c5e48b191282509aa06c4a9281a13aaaa7c84303760a02aa6d4b50d753bfe59788431dfd473e2ef86b485ef0bdc22f91ceaa370af4282951aaa97203452f49139226246432a5549806a0dc2aa3cbbf15b955164238a38a7e3211c9f85543908e0a22aa0c75d0ea2278aa9fcb77143554f63cd8670aa6f19c40069536aa771fac057922d0c6654de3178c48aa5b209c35b885eaa4308fc12081cb038e1d2c0fb800e828f270423f89e8821716440a3810b07dd544e0e582a6aa23217c39587eb1b0a53a674788d6a2ef29a477150d58782150c4b2896b11dd3126a4a8a939fe2496a0e0c04307e1042e624820f2a32051c86a837f038253a45398a9303220aac08541c1a1aa141421f81c1189254642c881472a221644161889522ed54460a3902b1b2a010415e50d58b22051c1f881c11892318ca8c8591028e40ac0218911000e2aec55781910556546ca4890d4aa1f072c1204327863a0c6c5df8c4515ce2b7425f91b9072907066248c632a3254441bf83832a260704a878083099246e20e0c1470b22318ca8c892b126e54dc5e488e7177e01ac1938c8709820702a8dc2bd2a420b12a87d5132a220dfc6248c630b22051ca87806b009a546c55f818b057a0b141559520aa3753e40e0c1c10315543ea89951106fe16446318c492a322efca7c951b150e53f487b89c12a1e223c3a187c113d1546ea89951107060dfc63188e1122e54545ba8591237a296c4478a1aaa233124a8c951b2a22083c0a3859107e254b40c855398aba0a8aa96c0e50556217c2ae8c7f0546013412182bcaa3716449af8c6283830af40e0821899731cac65c903711362e9aa8ad4f917920ca448b8ae9131e2792624c1472a29083e0a381912a3216440a382ab01d603f4107902b07e2010c5df8911000e2b7455d8aaf07de312422085070a0a296c52f82bd0f0e07aa624c395129e296c52f8787091a223c0f582510579083e2c8814707de03ac63195190b22051c10782bd058a1414624420f81d607940f181471e6640ac106820f07e243dc489891713d1318ea8c8591028e318c1f783f1063254e40f181e52a360644799902b01d603f487b8069041a2384472832b09ea13e45d685b108560de2a8dcc632a7207940f181470b220fc41f795192a22064415580bf18fe217c799902b21ee01a40428b8b12321caca5b86732a3654b2a9cc1470b220fbc6319519057a0b1428280c91893223c0a3819120560aac0358c48aa6f244c0f181e5177e43dc49d8bc8aa6b21dc44b872111b554ce274842b0bb154c60dd81b915d554be677865716562c44316552d90ba299439587e92a53235444f889b1d1e17d475087e32726) (ReplayFast.packedGroup 6 0x964a874aff8dea090c29d8f2b15fe1c82795c53b00d2021437a8607239e335c7958bc511b633e453787ec9e57090c57fc0fb108e0a12303c60706111bd666b8085010e3cac37a84a909ce2bfc09c82e1221315c42dc4aff810a021c27684e7061201bc03d91088deb1bd4042806915fe090237acf2b06121bd466b8085010e01bc03d80690faa1fb45c795cf03e207bc117844b25060b8409c91092b96574c46994050e26190c493837906ee10ac17380f9281d501633a869101f65012ae9c309010a021c037807b1f8e352c07d88470a8642cc5a78a3b07862efc22f8ac905f944262c09108a507335c2b88e850a322ffc2db915717ee14cc41292830d21573e6af82dd0ae23a1409c9109832216dc8ab80e7176d3cae1848cd7010a021c03495cf2abe44245c795d31abe3fcc26a826f1e55574e0f881ef045e08a422582a1053e57342a68c19001e10dc018837aa21301a404295cf2abe335c04388d9221207c422595d305c214344d6822715fd574e0f781f102ea3f7c8b581c709ce13b41508a6f17dd573e66b81f30faa442616e8efda56a3f7a57fccd7010a01a48e78aff2abe543c7f981c703e207bc0078de3ab9a112a57fc069010a473c1848cd700de01ec57f8bf71716378c39080fb1dfa23645348385095e12ec94191089dfb021466b8b8b061208a46af95bf1d09378eadf8fca95ff01a404291cf19ae2bfc5c787e10452077c16e8037005e04e40c880fb0e422f1477e4aff80d202148e786f519ae021c11f81f103de112c6f1874b03be00d457f88d710261c4c98f864295ff335c39080fb2ba62bfaae2c5430856173a6f1ccd7039e3f7caec46f599ae021404380691bc6473cae295cf0dea2e3c3a5823f0482073c0f881ef1fbe112c00782612bb3574c17046f580d202140438de32b9e0c243a386f504ca112c0f88bed03be00d4ae895d792aa260a37ec7210dbd1bd60348085010e378cae795c5239e335c37a823f1abe0b743f68e8502721bf4537819111b603ec5e246f58e8e01a404280871bc6573c37a824103be021c0428069048200d40f781f106125744aeac34b06ed574e2b88bff0b2d574649083768deb01a40428de3239e07bcae481f10896021cae795c50612335c37a8bc51026205446680fb18e63f7c16a95d10696021c034898312c214841bb852305ce0f0c18155d181f6021c034892106ee0b9ca078302ab93247c32146f5810a1fb40f8844b00d2021c6f195cf2b8a335cae488250dea1c2446d82e114de165aae4c08519ae57243f68309010e01a44ae851905c21bf446d8a6f0b9e260c215892101f2150c70b8376ab9b05d434d95cd05c1573e8e78cd72abe543c12c8ff303e207bc22595c9135a08a412c8cd719f245ac37a8db32b9b14644124ff397da4b0416e81c71fe5543e5c7950f0e955726289850d104a1c2417055c580d202146f191cf19ae2fdcae281f103de112c5c595cb2b922fbc7f18257135a00bc0e5800f0e9603545108824ab9729a46654b8b9716299446c55c9ab7e0c22ae2c08500d2378c1848bed047e1fb4ae295c91fbe56fc0e355c9810a57140348de3047e2e3c3f68cd706120b74adf8258ab8b335c7428fcb0dfa0b8aae0c533250556fe8ab83850b0212ec2db9469250625c28e7c1f30faa08fa6f1c309010a021c30384e6935b557c150460789520e162c085b88613335c042808700d205fc1848cb3220644cc17182e103e207bc2258d470a3609940078b8f0e96073c12084a909ce0e14353860719e22fdc4d68778870b10641b3841c861305fc66b8085010e01a4270830917da36e416e82e3047e06d4237847304861674ae287d5171e208440b882304c61c64ae08721108e14ec141430999ae05fc0428069010e07cc0f78385239e1f842708309001e0c1cae394072b7e31cc390871d0d4e08a46f18133120600ea184c08500d2021c66b81f303de0e148e78229171e13840bf806f00f602e4131800705c22a6c0af95c7060211b418486a70e32233495482a0ab8f56fcae2871ca39f13840bf82412b8611cc0e895bf0e961c7413195c505c10e1604281f3010e138403483850482570c0e8869b0e950e1633a808503de021c270844d02fe335c03487ed171e08a434d86911042003c17083070ae216741c28de3883e0dea1c2c17f010e01bc042807b00d203f435a91cf0bb600ec0998de30a7216cc1e083c3095e0bf45618a73070a2b82ae2c41108060dc2ae1c241047e073489855c189c205fc66b95c1039a08a42398477001e0b8c69c833511a60dc42018718ab8313840bf8bed03de003c1838479135e1a9c38e95bf8c860cdc1bb4de399ae2184adc910316fa159c6f1510399660b8c17081f1220556f62579192ab7748ec07a8c44a47706440ca803f247556e60e481cb196656de8979406ab6b05040c980410589568e3ff8a5ca8cb0654ad18079032237148289429277a1ee4a3255a39f6a222408595a30b06042c0c8914d0b6e00fc09d85250a623654573801715b60efc1cb894f14bd56ce5cd87190c6637c4ad255b18ffa202c14055af92aa25caad6ca59137a26fc3154685988a1a1454055ab828201ac0c655a9937a27044df862d16222c5c0038ae30bce2f2450b8a5ea3c310948f08415001e0cdc53d80d711de338c22589570a41326618083051cc23262ad1ce6b2b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d437581e1085210c44448591157a1c9ca4c41f58dd610a450293d72aa649cc3d48a0515322a54413883f10760484821883b24e61fe43d481f5046608a423d86eb085210bc2758837107e071c0909453110e056457f86ef0de22cb430a8b2120be579c8a995f707d9579e4a883810d19514e391945283eb1bac27588c1107e20ec413812108522f4c14f8c1b04862fb4444859103c207d4163813902b21c8ca2e55538dd6281421484eb27b3292c9ebc9bb223f22248de4a0595321bac27587ed140a3f3452587a50f3a41ee11f81a711b93f363f686eb09d6557c46f81a7034a08fc9f58a4b208a12941024a058fda2a6437584eb1f9a28145258e9b094a3c0e74d8f0303be00241024a0589d62a643f68fcd0dd610bc2a1843108521d3450288d911be21dc394872f02b246d41768d3e9f9b1d1452587a51d353c0e1208cfb1862069c3a28fcc95331bac21784eb088a41ec2e9847108de15648688a990fda3c0a868c4eb0fde02ac120507b888a111c9eb86ea9533150c41f8a989a3b19d46394b9d8e4606aa54cca3b1182262483d46eb89d62a649ec86eb173a2a642758a6b111234742e7846f1e0f090475dc7a9117d34765ce8a99088a13ac22385ab1f1206a4535888927b242ac5358889173a2a649ec84eb03920484af9824098d71ea445b4b9d95324f642268445088e13ac0348be10156306c4a38b9d14d622248559341186e072408690410ae216ac14e882704ba22dc63587ab0f6e093caf58c8f14be4a742468ca989060d7a5cec4eb15324f64375c6eb0bb211bc2ac8b9d0f522f7e5d187ec953313ac54c85cf0a46579c5338a6b223e43445ef8ca903663c1c7b393232aa6016c3ed856f08920812654d5e714d6299c2758a990b9e148c88f90d117be04e44448ca91d761ccc37790ab0cea4d049f58d1d287d3aeeaf38a6b14ce13ac54c85cf0a46447c8688bdf0fde08fc12091c506f6128401a8ebb130d32a6af38a6b14ce13ac54c85cf0a46447c8688bdf027222b44448e19296e1bbc8558675268215749f58ca90fde1cb411f8241107607e4146829b14721d2c5048824995319d444490ab02721ccc30a86130c2e34744c38011038e32a461582ed0f521a1445b8e89906e2cb268ec8ad1112164468e8a5f03c207e450482c71fda3a243a54bdf8272222404e8be10156306c4c380b90b220fc418f831b17be38641f786ef15fe323c4a889c90d1a4f6e5918b66a1a3579c88f8a6b09d62a642e785231112299c9ed8e1921564d042ae912d08f657c40d480690156306c4a387332bea3474afc831906ba0d7c17484cb15de434457155f9894e34b420989cd12c2260268ec59102b2323c68e83f0abef0c6425355f588f608940fc84a11fda0a7c5e980dd0e96104c3a6859124fe323aaf8c5cf034657d29edc5cf17c257c288fc4eb1532173caf38a6b1112299c9ed8be12156447c0d495f5aaa63d9a88fc16b02ca447c8b587232be71ea482e55f183523d9c8559553a68207d46e453dbabce29ac9ed84eb1532173c291888914ce554caf5883b2b1e38649088a39215622dc50793410f561edc23d8b2f253a2b741748ced077a02fc1cb55eb8e463e0aaa9d5e714d64f6c2758a990b9e148c4448a670b2242ac9a0855d08f6554caf58bdf9112298470c8947107622dc51d94590f561edc22f845520be2f7c1ad5553911203940908ced1076516445b53db89d61fbc05593da9533579c5338a6b09d615c47308a990fde02ac11f81e1093a112c27a8ebb2aa64f6e39393db2061554e44490ab15793aee3f784eb2bde471255ec159058e0fc496e94b70dde2984065880b063e1e2c55e4a99abce39842df857114d6222453384eb1d76298452f8a0d15320564675927f0f6e469254cc8892156517c52f8a0b141a2984af89055183644b405c8723107622dc3d587b70e862b9454c8b1f0d1e1adc358801f0bbe2f9c08381532aa557c6af8888928be415489681a90e46039441d88b719da350c3d587b7253a27146a755f191123ce46c187229d77579c7308ebb14ce13ac5f0823f093a0de4af7c0610696081447489250e8a3912af6c06106f13aee53588890f5222dc93987f914d616fc2b8888914ce13ac4138837107e20ecaee945f0242306c84f800f054606a43918ebb00ba11ec1bc927f14c1579eaf387a91b8a1fb2af5c723223e06ba93fc15915fe49fc1f855e982b21bbaaf3c6eb1cc213ac2ec850d1d8616aa9ecc445088e13ac7d78a6727b143f64cf8b2f16b91a7e1dc835a88bb21a442a869e8047008c22e88fd21f957963a18c8705d246d2af1c93b125e33daaf0c8290cee1adaaefc6790ddd577612e810d0545576e4e587db149557661f286eeaba7177487855cf863a0fb2ae2c4ab2b7f15e42d8559d8e4e1c6409c8e0c870f2ca41c38ae0a81f12b45735405907a23025c5c7c5117d2bfe309887f0de11fce07483be8deb1d243a387f28c0f0c04ace430986120214043806f00f601a437a82430c0e139c7428f2b25061d1c13288171042112c23d81f1047e2fb43f681b503be00dc01789430dfa03ec57f8847050e148cae24aff8ff229a46a585d30a460a1c1e083c310860e0c91782f788a20bda303c6f50612335c04280690c0e473c7958aff17ee56fc5c552839e56473c5c7874b048208fc0e781f104ce09842254f2ba39e) (ReplayFast.packedGroup 6 0x19a42fb86a70b224ae48308671015a01a4a358e8f0f3a4bac43b8983121a3df4413902300422034160886f254a22ea437c2431d1e4bac10c84a90986292c5018a6712fa21bc8d2480d904e44bc45587230f2619a42fb86a70b2219c481780b9015a4ae4830946b1d1e1e743bd92eb10ee07940f191bd14be22ec95282111392417c2dc8b61141a203400388691c66299c1408315149603fc7a78b8080434bac4558a950e4631cc43b8e8f225e1dec3c986690ce201a4056902f257241842fb86a7130624347be90230b2202e46368020a34b1c8c4349031053a587c2ac89b88043164452f91bd0042417c506880d143221a416081b928b5408e41387bb11753df64558723152a31cc3c986690bee1a9c4c1890d225e1644338902f017202b495c906100d2176ca358e8f0f3a1dec6a0d2eb10ee008421f8f7d0b721eec81184df170235040ee8f4f12ea299c2a789fd054e26240dd88390ec5408e3dd8a4b1406299c4c4897d1d8a25d441b87630aae06ec1534f7d8f7612a42618a4b234a299a21fc8ab0d4e164405c92eb087e297a636c1e506360b041f5824318d93d3e224842f19c60e7c105443f930624347be8591087e079418d835906be24ec6a7897105d63d3c0a982c4887f408c21f8d4f1276554221fd023087e25c494d893b28f628545958b61139246f2a3dd05f2379408e94e89712046285c50c8b2d165e2a0449d9312a0474a6c5748ae712762cbc50a8a809efb12a426184bd0962292c94e8a669e9f414c5df8a8711c624ec3a19313141a25c2010c591254a25142648a7d04460d8452f89eb00421d8447d9052952b22ac39186910d261c2434a8701205e19b45ea949d0bf217dc811874a91574bac3918f7d152a22ac349869528f653fc817871b17aa52747a748ab91562a5439187170c6618bc83086df0bf217dcb03c5f52c0a1d2aa7fc63320c218c431787230d221a4c34a874b11de1804817800f120a19cc3b5803aa8f71a548178ca291572a547be92eb0e46585c43b88112c0e5864334862f0c62315c3a5876f2c3a22ac538947a91573df4b0a961710ee1c8c54a88112c0e4bacb0c86730cd218bc62b8631080222ac7f6961d104e150c3a5876f0e9a025481888bb0f5e587c64f89d5093e35bc23d8243147253fc94e561f940617344fe561d904e1c8c84b88ba91571c8c54a96171022581c9758f7d2c3219a431788aaac370d2420e561990221e4c9a38b7aac2f2a54391871b0e3218bc34886930d2a1d2c817876517a92a567be872302de4154050811d0bf2300433687a90e061b7c4138a949efb1c8cb0b961b2c32415408e85f91f623df2b0cc7232c2e586c38b86330c5e41845e29618ac371a443628ba70ce5586638c86df0bea3a3ab0bc72301420254817905520c21a5438b862f0cba3df2b0ac723023a418436590551c4129f60f18a7cac2703fc7d056118c5e19aa5edcbdb1b1a25c41c0960f8b220fbab06c5910585582e6438b76ac132b944e18b4aac0b399c38c86330c62207400788ef12b6038a975c7232c125814975560981561c8c83086331ef5581e2fa86c30e9618bc38b560581561c8c82a85f90cda18bc82a811d0bf21c8c38186df178a05bc7f681710e1a02ac387900f104e059484f80ab2c0a424c2185605886607d47038a94ac07536438b560197da450c2508370abff108c0b881a8a08716e482185b6abfb046404e81c71fd20a9c1218511082e2fb40f082bea7af22242c185b70b72323c52f9051117e113c25593d6abf722242c188bf0b6e16e46478a5f20a2113c24193d78f021ffc27e93d6abeb13f452f55f3884e57c65f081a8abd70dec1bc8305066e554e4b388eea1db043c08d90ecaa2f10b40d65443957a2f84276888903ea160c75d823f03c2371416085b70b722984828880109f6113c3c0848327af1d3c57552db9d7649fa968c42d036549fe27693eb16fa08fc52587a5094a275447492d09e0745fc2dc94670a4e3c0a921c31f06362722821c5290a6a3c0a7e6ca2f14bd2af644481f50b062af48bf85b914be113c27e8f038956321a560c4f907d52af60fa85831676222452f9051117e2a64530874f0f021f3a54cc8bd117e1d3c3ff87ab0e8507d627586eb085e10c421481f514d6299c2e588890b222a64a2f8abd128e433c5308a5f141a2ff45608af50e7a1eac4e3878b24fe22dc32b883b00d20484a294af5a22a1d0c3db88b695832bd4560814d150e0bac040835d06c20c6c1f184cb0a7e0ef2560cac1156e164467583ef07020944a8b82c697fb054c96d4abd8dd607d42e584eb1532517c2178a6b085210c43f780ab047e078455e872720aa06ac0869498957b1644444815919d22af254cc1f514ce42b45354a0589d6281c7198c0103bd07d650287a91b8a07d2220c441138e490a502c6eb09d607d49ec842886a71e9452541f583ea1bac21484eb0fda28140d381a50e5208fc1a987a5094a2fdc7d7820511b2174c2d58f73088e3c0c822435389d60d4a502c7ed09d6380c46f88dd10c221645fb879d1d36269450041f589d62a640fa87ef1496281427587ef015608fc52587a5094a081402d800d00121bac2178fcd0e622ff409a81aa940b07d486884eb0fde02ac11f8a990f4a1294102800900c62814a2181de940b13ac0fa87ef015608fc3d284a5040a00340048a990896)) (q (ReplayFast.packedGroup 6 0x25c21ffc0b712fe05bc2c8870920aa04e41ff812304f61c8c2178971036640b40168cb10dfa209c4258bc5207632f43bd8d910a5e54747f34a958b022ffa1ffc123016e2484010872300d202242168375035a0c0c82a42b9885e06ba13dc0210f8a2304a5d80210f8a02dc45f8881121a21ec9d08b2d162a2e54584891f10ee1c8c444816f18e61a445bc88c112fe07f490781e104f606ac8d29061011200f47ca427b80d230cc10d81b704f609e477c85f283fb14dc64240b7816e0ae48038f5b03fa05bc54a87231a5e06ac8308111024614dc1ff81ef00c648dc69589831c5e109a91bcf7d00410ffe29b816f23961c2c0338c8507fd07f605b82b9200e05bc54a872319ae06ac08891cb1eb602dc15c90070e4605bc0d581230a6e418466b8a9503de07f45e288d717ca42f626385ba9eb70ae40b780b70e4634bc0d5842920c23d6c66b90bd1306171491b8d2a9eb71c8c05b82b902de06ac8308a95004243547ad513789d64fda86ac7c30f8a13ac0f793f69eb702dc15c90070e4634bc21488c1107e25944c142b9a1aa0084ac482b890df0fc41f7831f226d0ae605b886f0572469486a87231eb606cc0d5842f085204e438488ab104e2f1442e877b0a8636827adc0b710de1c8c08e90551eb606c25f5c2eb17d546963918431036641848318122a1ab21bc54a8723207621bc0fa802120671f146e2486f90de40cc01090b791122e2ca215033804256244374f7b8a6e317a437c86f2bae4e2a437cd5d05710e1e0b8842303590ae605b87230242217c0d58709115502de05b82b919ae3dea05bc0b701260ae454a8091197a4dd439180b700a60e1c02c8d2b173a1b348194387a16e21bc39180b701260ae454a8091197a00844a380690e0a3a3c3a68857115603940918121214a4dd481d86671962356c1b089e913d60bb448b83871a16150c6a992b2870f03944cf8b57070e435285bc723016e0ae40108091152a1ea43e490b70e0a3a3c42b88ab024240dc81d88a314c942de05b87a90e460ae485b8b9c90df21dc4378f7aa16f1b2446b4f7b8e4602dc02c80531a56015454a920f05c604840d78983080521be05b809305722a54048886f197a4dd2437c723016e014c43b8b9d10de1b340d7486f8e4602dc029887700b234ac4374cbd8e46130c264903a85730ae444480b701222e2c01042b9804202dc15c80910f8a016402a80530e462d34243cd2b05c6260c2ce42b981221f140498947007a003403484c3117e16e41108223197a52c4460878d0572121c3af87fb1a3102de05b86930e1241843918f7b206721bc0d74f7b816e1a546198c1b0d2623bc200896b0a7238ba05bd06100d22a5439188ab104e3dec05b8be120662f1442e885f035e1dec85b91a50806357489951a58866100285bc021128e1c8c21784292076150c7e48d90a06700844a3872320c222ac41381af20661ea43e190b7280631ca85bc6430f422554477896b1202587c53889fc816f02dc01087c50e4641842ff88aaa067195c45b86111eb321dc63940b79ef61c8c83088ab104e01a454a802110ae2f1442e885f1d1e1dec63987a3035e02dc2178431085240ec2a18d910636199a05bd061035e14ec81980b7084e3d6479a50339c5e027a7bdd5d702e12e76029805918e52a565ce8a950d2200843918f7b00a6016481c8c731efb1f145a64f7b973a1a443a480210e464184455882716de2f125ceca950d221d240108723013a306c04890550222572481988aa952b1d1c3918a95023a4184091812120aa2e747bd90b720723a3c0318f5b0a6e3df27bdcb9d0e8e00847bd912f204737143e194429ef72a5409081230e461a4408e9061022241545ce8f7b0a6e31cc0318f7d980616da7bdcf811eb7575c2144f598a6e16dc8499234973b2a540918b9d1eb64184391811d20aa40e4032812101ca3d627adc749178a1d1c747811d20aa008439188d7062e29ac85e4f598a6e16dc7178c85078215c4213837d08252e7654a81210042575c5ce86a69ddf109c1ba4b9d970625aa54ac6910e92008439188ab104e315c5e28fed173a05bc0b88a950f8a35062ff8bc4952b325415681f491571b7c4aa890311dd1c3e481860c8043008439188ab0c66418454a870f035525862fc85f7001e23bc4b080e298db078410e4a95a5d60084318863320c21c8c54a865d080218bc36f8fed18ae150c0568e2f004218cc83087230c6222ac4aa903110df260c2144667928a3d6221fcb2f16ba2cb456d8a0f14160e5c1de8a3b08be2672010ca950e4610fc82a8021293a3a943b28666887f02847ad40218e460084056866d0db606aa010c7230042418404a8f7a80432a543918c7300421d2c408843f0cce06aa21fca950e4631cc010874b225e22ac40886df0bee1a9c2c8843f1d1e207497588770ce201a443781e729fa22ac54a87230dbe17dc3538955130624742fc92eb1a8212a42618a4b18da299c45dc83f1175350611092ea98db40c414f897d2c3d21be3918671205e02e403488ab152a31cc010874b10221b7c2fb86a712aa260c48e890d225e16442fc85db1a823a3a21fca950e4631cc010874b103a44bc747887711564bac3d492a50f761ebc33486710bee01a404a902f0d4e4184071895b1306247421f402191562554010480d925e3bba010ca950e4631cc89788ab0f26) (ReplayFast.packedGroup 6 0x1c0e3918703086240b480a8f5b20c64182816c7030e4604847ad502391da485a381c0210e06413c81690230e06405405b80210e463f5c849816f0356418408890b71efa31e663c871aa16f13b40f791c9114a4fda816d0230e06008481690b7200d40b6381904f0041408e3818021202a408c291853721320484153902d209f2f846198f7d04f540b609087230356514c727935f038d408e39185b70b76131c5f085811fad40563918123085a40b27ebc171084e06c2727c16f0afe05c2381c7030242048c8309063084e1c8c05b8111023a41548498d599e46335c63cc06323911c0e3918c7903561c0c0b74c798e4640b421680b70042066c61980930d2a09ec38b8e8f113e215c32186df11da23a43ba876712ea40dc5228d591bd11c0e391902d084e160405b81ab28a604e463c89fb18e21c0a709c95b075531e621385810e461a443838c7911ae2e3c9af8be493f7485480a87128e071c8c0d59453205a109c21680210e061c344fd8e1318f3217463c885e9c271b7c01c837693f7424c42f88d713f62e3c7f484e109aa097c22549fb91ae1b7c46d87950ece0c5c4fd4dd78f923e326acc42d03fa109a54cc69111361c62493c0b70e4609ec38c871b1c26003a490c31906ed1c4624d83788e13249c1ba427b816e1c8c0b290e6840313a41bc40b78402008413d894712861c8c6ac8dd7016e41543848711023a027c36f87c5006e13b412040b79ab20804010827b128e250c05b891d12421c8c79a8e4f1fae06ac54c87c517c13f5e05b897f03fa04826ebcd59004209ec4a38943016e2474490897f0e463f5c79a8dd71c9f10c42748e4f14053f5e010827b128e02dc4bf872320aa04747ad902d085a375e84c8c849ab31ea4010827b128e02dc4bf87230e223cd454c90610242024c0fe91a4953302dc391802104f6251c3888201123e06ac6198b4d16f11c461008dc502dd0806010827b128e250c05b891f11d223b43918a9904022f9481c9055023a35648164201804209ec4a38943016e247c48e8723206e375c50184d709da1c445e288c50f4e3f5c0b7816b04013f5e010827b128e02dc48f872316f231cc61986cb03551c46010827b128e02dc54c88e911da1c8c3884dd78e4640dc54c802104f6251c05b88e911da375c388c8d70e2225d479a4dd7804209ec4a189f71532251c05b891f124223a43918857118a26e423a8dd72ba2066c5bc8c329bb3048ca8b4d5992ea10b254cc02104f6250c391885d14ca42fa13dc0b7123e25fc486827b1532408c7eb8dd9104e2f1442e885f0ef6150c84981f5169e35626ecd1c7016e247c13d90231fae2a644bf88e911da1c8c7d58975209e291415381c703964154a298e8f1bb1471e05b897f123e09ec8118fd7153223a447687230242413e4ba90931f953f5e391816f19ae3f5c9228c72a04709ec05b891f12421c8c811816f1ffe413c83081a126b1413e13d872320463ffc0b780b712fe008454c891f123a32740348be1183610cc34a8b79225e413c36f85db0ece1dcc32c87c32c3d413e47488ed12ea218a811c27b204600827adc43120592a6613d87231e7209ec3918705024602dc4bf891f085a2a6482781ab02ca1c247ad81231fae1c8c42f947b24261b7a827c0b7123e09ec091842d15323f5c39187050336306c34a8b791d1e215c36f897107aa1dd46ae82a69faf1c8c0b78cd7193a37665bc8c1a953302dc4bf827b0e461c142c08123123e37640b78c9d18362de443b8a5f016e25fc39187051bb205bc48f8123193a306c5bc88770b0223a401088bd1532209c78192ca9bb3426ca214705885e3ce213dc0b711da0084391827b0e0a471c3e28dc51e36413c13d8705024202dc47488ed00421c8c803897510d215845338fd705460a9c12b8029144e2e044be8dd8a09f008413d8705238e048405b897f11da1c8c7da816f200e3c6c0d780690862132480d87c90cb223d44f58361004a413c581875d049a4a1c7e486570cce0c74a9790f9245e1a1c50a8952a38f048405b88e911da1c8c42f8edf12ea157421782b9054e06cc01490549dbf217c090872314d215849598edf054e1dac7474705816e25fc2c0935f0e09430653789708e0b02dc4bf858104f6008439190c10e0a1f1445f888902de428c79a4705824202dc48f872310be51ec5f288d70e0a1c4474786fd035e1dd48e3547b90be0484391869120721bf482a802d006e06cc8e3c3d5054d430605b88e911da43044ba8faca183048405b891f12fe008439187c5117e21dc444816f200e06bc5bc843318653eb63918a6521810ffe29c85b684f702dc4bf83ff03fa0ffc13d80b712fe243401087231f5a164481d91c710ba29a49599535206e1c1474787690ece1bf4072906114c2297c4e08a091a72148c6bb843120c5471e2a190b3238d4bae3a487471136212c18b88d6a07740ec535889b1096236a8e3d1c70a8642ec2c887c929fa42c45968b2f164253e4344921b1f19471e2a1824706fe471a7d6c27b07fe02dc48f897f00421c8c0b78cd720722de4639903b0cea1f249598543243642ec8588fad099230cc8d252b390ba29a446d43ff84f602dc4bf80210e460ffc3d487c912e22a54535903687ff048c05b897f0e460ffc7ad82b8a46f3e54316920f8f0a1e2c5304f9580a2012c1f843ff816e25fc1ff8f5b952a))) (q (q (ReplayFast.packedGroup 6 0x1bac738500794ca1fb45008241134a268c0ef50018bba1efc0dd87629f5b25b4aa94f7d94ce1ca47bcd0bf1ac221345f24cbd804232f47bc8c1794ce27fc60b849f13aa23b447489769ef3299c5c08c090a32165c69c8edf904e4142759cd3912ae25da65eca67134a26844d18cbc93df268c4d08a6713de32f67308e85223e26ec63c49ef93de268c5338021197a05bc9fc82e31d66292c2e987a91d562302759c16f00422e04275826504ae09843a5883d11821e8c3e2872712bd32f64f789a31342299c63cc889004222fc3d4827b14961c9c7419051170218bc31988271d5620f43a58dc91d6527be4d08a6713de499c4dd84a5094631e488f816f05c531e60b886a7085234b25a6d1af2815249e6ed8bef1a711d9e7ce8ef90be11c8e29e81b9051112462c584b103ca1242381c8f50be107566438ae70e8656c433f930c816f09ec45f402182ca02dc3218020816f1c0c0ea8123024202dc29b81650222418401087a90f8a306c0f78c0b047d02de0ea811d20aa0484088906102ca02dc010872318f2229438187c518364352381c1650e4602dc0ea90610222048408e9055169a31e20eac02102ca1c0c4a380b70e460754493816f2556284c3e287669427027464e4767917e21dc3b3492780420594321c889117e1f0c3e294428c7b371413dc7c30f8a07d20eac165004209ec3e186430c7a20fca298c2503a909ee32181650c7a20fc13d9055004202dc391892728a606bc0ea842f114a150c5c18c1b012249cc34a8a3b0e2e40044c489232c3d249e32181650c7a20fc13d802116de07d231ec27b20aa00840b2896b124e21dc31e8a13171607d2509c27b0c7a299c0b2802112d641544938877114a44bc4d18b8b24e641e231ec16500421f0c4b59055169a249a13dc64320aa02dc391827b1426249c38c871b03aa23c4348863d0e961d344b581650e060084391883f0a76325446087ab193a3d2c5978b5d147616ec25b899c942709ec006816520aa00843918877117e1f1460d81aa84f70594321870320aa00844a380b70e46003c05c869504f61c5c43b861113f6176c32a808100ea2a1ca6749fb987e1b7a3b3c71b0d13184432b4643a0aa00843818947016e1c8ca29806903aa190c34a87170c221e6c7f686df0bb61952321d45303aa00840b28f7d183515ae261937483ab415405b872304f61d9c00741658d12217c09081650c863a3c66b856b0016075430189fa8ad705943218e8f0d12217c090870300421c8ca298a1319923da40e5856a94271a24090945300d241540b28edf0c86335c7478fad10be02dc01087231836284c7bc8bea8c871a2409080b70e4609ec3219055001e514c3b3c0590e35190e321827b0d123b7c09087030e461d9c0b88cbd202a06ca65ec85f206a00a44fdcbeb0df91d9e13d868910be048405b872303561c640148bea8c871c8c344885f11ae236c13d8fad024202dc010816f200e1c6c91080590f2a0c5c00781d50ad7291415341658d12217c09080b70e4605940b78cd7200e2a640d7827b0e36236c46b805917ca003c53780290b960a9a0b2c689024202dc391856b20aa0594386870713f505962b5816b02ca4154344885f024202dc010872311ae32f438986fd0f2a240c81a80370c8606cc3b382a6997b1c8c344885f11ae236c2b581710b22415400881650272048438186910d262fac5f2802914de06cc217897511e238322b5c68910be048405b8723035615ac13d87190e362fac02c88a38052003a2b5c7230d1204840d581af016e2a6442f8703004221dc74788a3183632f4509869317d607543b581d7001e40dc02b89470ad60a8ca81950d0a2e10742c88a5f141628346eb85b914d515ae1ea85cb1ed615ac219850d08392fae153829f0a22540a509c7170dfa0164301800e9147227c74787230d1204840d581af10be1c0c05b8021001a332434a81cb0e2e1bf4153864312061d9e5ed83d48d131c8c5f587670d12284c81681ab1836228c13d502d8d121c0c3b38d598a7638ba666c7bf0376088a5edc8ed12e9284e3b3868902de0ab40b846898ece2fac05b80210e461a243828a130356306c048869504f61c5c44f864314ff23b4474897494271c8c81d87670d121c142a190b121761c0c09c816f20aa05c4008859121660fc4a7e831d17711a26391903b00421f2438184c901121d9c5f5894706c20d7c4f4848d122e29fc15c81af0a860bac21490b31aee0c748d78a8723720ed45098b2512a628e43fe868894ff1c8c81d87030992008404489470ece0d7c3e489e9091a44e492589eb027205bc82a817114fa00446b28d5b2c1a223c5ed8a7e8ecf2fac0108703128e02dc391885d1ab24acc7e58a6920764bac7478089197a40dc7d487670dfa259437f896b199a23ba80ac43312e135666ac8f6d8a6e25c26accd5912e1393e4cf82ff15962d7a6acc70317d61c8c6ac905502e2393c2198f6d1fd7130c2d84f6d813a06ca6acc85d016e1c8c54c8d59171e3dec67c4d599c5e1c0a5f5cbeb20c2047482a8111016e1c8c6ac8f6d251e160c5ff8a649edb2fac09185371a661c0a5f5c723016e047482a811120c240ec6ac8f6d17d625947f54beb88521644381812320c200f40728543216648cc1e190b129fa2faa7f5c723016e25ac7f588ee9edb1c8c05b9061023a41540d880591ed9) (ReplayFast.packedGroup 6 0x4854627857f07de0df4965c20b255b241418a5215a1424d92187c551023e108c1cc911b0352082c398898705ce0c3c01a894706b656bc14e83190a2e10528eac28309d6182c29d8c0aa237108c7bf8d9f9b3e06c2701c0ef0cf61bbc37686b3111a574a305d0070fda299430588dd11b2164c8ea8283082e154c27584a926ea50040f982391c06313c8804e0390c21d2400591cb0272067c01a820b06fa16041f7460ba3aa0a0c20b8553200e29943f684eb09b221dc30580091c0608e43cf8bf7040a500477289a3264a34e2701c60b200e0a0c27584a9039e4ab2305c283082e154c8038a650c16089c70181cb1346216490a8d39189e446a701c2830c16089c8ea84170aa6401c5328f1d09d6139477281df1d1e21841518e9304b6097c28d800f0e964de43cd85830846067c033815918e1182e14190070fda13ac25482390f3e380c5fb87310e5e25b43058ca1255b4dd477251d58506401c3f684eb09ca12a408f811b1e864a3c2c9910923a94a3e3a281f703be08e28eac28309d6047c20b90070aa6046c7a191d50fda21dc90a823903c2018402d8e030e5206947818d04a42b299427281df0ee23a4c7b98728a3ab29943f68bf9189e07bc880823911863b943bb8d392237147c28c8d6ea00f0a0c20b90070246047c08d8f43107a510c62781ef28064402803c28309d612a4a21838528013e163938c9c9e0f282428f85191452297a1a9c57f0b710a0e141944306a53c0e2bf911a86a71fb411f828303ea0d4c7818d5d1c053c0e78e828303ea1fb411f81e106a61cc439787290b06225c78388e50cf216e478186e914c212ac5b4861313913c1e2c1889705822ffc7818a5f0492091ca9f428385061fb48e7823f048207c478388eb11da27545018a4b0eee11dc4dc8a649e0f0a0c3f68241047e07bc7a1921506a6473ca0091d511d2243478e8f070e5e1ca49478c4f035210bc2c08cbb200e3e142c94cbb8b024b74423853b150628e40808a0f19754a3e3f681cf1dca25cc2c94cbb8b024b742c0853b108e37f42d98a3b1506265c25580ef19753c1e78e81ef1e8650040f887ed18ce32745fc81ab085e14ec09c8c4f05ae2d441f88011039e073446b831b063a3c1c22588271bfa13d41f78a3b1506265c57380bf1889485639892ed006e4bba8eac1f10fda23bc4ea8a4b14d6299429d8a031312269c78391a5908e28ea783c72f1de937f629d8581108e484451c85b3141e12ac25b8ae71eaa2b6c1f883eb018a0e52509ca3b131237f2141c3530506313c78391a503de003c08781a9085e4754a008c850a76284c4b84f07a3aa22147838445088e47541418c4f06a64ab411f95c303e6043c93381a9242a098c1708819251d4ab644287a90fb608a416d921502464aae41e88b6a51f0f140715267a4e649163a5922183a209028eac353004220f41418c4f1e3a47548d281ef03e607c4007844b021e09841cf94010352038c217869b0b021d2c45e874d10f622047818742a3ab0d4c010883d0506313c223844523aa003cae181ef24e62fb445281b5254e0b8c121921501ca0a0290ad4010352168c21751d5888a111c1418353004220f4627810f280206a421791b90b4622f4120913314520744131874a8b53168c1704283a3aa046c1418353035205bc2d4902d19c620fc0f88885242731ac11f46a192b21a8272ec83f2b3d0a0e08d91d503520a0c2e78e8505aa0e860e68bec8507046ca0091d5035205bc0d98f1d001600241a991b9048208fcae181cf006e00d40f981f127fa0b5c225820b0e9639741d082830e5a19bc3508645124620945258a951485475621785a986a6046ca008f1d2372090411f81cf006e07cc3a582830b52284c39692ee9427221453145a98e4e284a141c7f90b521eac3db91c90e8502f61448283017a094a8e4c5811e0516a65d185a8a3731ea45d190638f5216a6acf88c086a7047c831842f08460d4c0e3824117da49cc2d481f104b24ab22d4d52728bd0d4e83183d5023e16a40d58353288646e47f182a303de471e12c93f6a3734fac83c92730fde307c40b88530e663fcc114829ca0f3090411f81c9051e07bc0f981f1001e1d2c2258813073e038a1a9d3eb0fda08fc81f82a32abe23441a9503f8482072468b95212a0e40fa2d4d063084610bc08f8139189e41542bf90790b52221c45f87a923a916a682a8c4f27d61fb411f824100b607240c280d901ae0a8c42795070896225c2d493250a4141e61ea9063823e06a483c8c4f20aa418c02d823f0f523c143f65063a0f2047c0d4800f20c6035c0e48563053941e608f81b3035204e40e3824117da1ea43ed87ed0fde41e42b48c1903e246e47a98020a3731ccc4438fed2bf941e60e3945f2905418e08f81a9001e036408f81a9189e261c82a81b327d6418ca2187ed14ca3b1444b91bd1376280a831cf1d03ea047c8318315041615a44dc93d71bf9418e4748901080237f460787330fdd3c76831811f20f2043c00784ed17c210b478e95ed234b2fb411f87e703bd3c762768f1ca1db0fc4873c5b90b6e113c23f8527188142de2bf9412a0c741e483184ed17c210b40d48c4f28861fb411f805b06f20dec250830106960814af78a652bb541e62768be1085a453a831c4ed17c210b483181a9229e261a831c4ed085a43b2827c1f119c6173c78e8e84a05b)) (q (ReplayFast.packedGroup 6 0x49cc11990631d91312660d810f015628a46b793f32392533a22ec3dd020e05943058f1d18362af406e839f033a112c0f88d6f093e280a1d1c107183603741cf8f1d02ca182c1ee819d1892112c22e83a31402127c2528abd1add0e8e22e810718360e7c1d1860b13422ebc477445d820e306c0b281a70c1640b41cd845d1977148c642445d820e08cc60d80dd07ba043c22e4c49820e306c06e83dd0c16043c2b28995046611768dc829c87bb041c0b2819d034e182c60d810f013a3c743f683dd25b2117453285a7073e03744ca844b03e235bc74d849f2759169e4ca85a7181d26564d28c0e88bb041c30587ed07ba4b640b2872f0e5206740d380ab1e3a251c0488c1b00d2211c22e8a6b119614ec51c8a3b2422283c624839b18b615c465985b3089a12ac6438b5f132a238430a899d0bba19524caccb3089a283c2b885b30956321c5b48ae7132a2a044e485df0c26195262dc2e30832104c0f88e36932b283c2b88cb30b66298422684ab11222b9c94e8995150131266fe88e1197511760b2872f020e182c3f683dd25b2211c0d38d350a763aa21eec1650e521fb4083819d034e02ac78e860b1836043c04e81f507ba11722d3ca4925950f762c18897185a2ffc2db8a6114ca0f744dd834d140111763f6845d24f607242d38523183215a423d8c2d0b06225c07186750b6612dc37486150c26297c5308a0f18b530b61be839b0afe05641f745a785464b2c468955f073e30b4225445d81ba11740e4828d2595117606e82430fda33ec0f0889708ba37a460c849d0942104c0ac857f058d1176468885b052a4ffc1a6820a82cb041c3058c1b021e401c0b28c4908ba1fb496c857f1a36090c12d825d01be035c0d785a719f6078468e955f0f3e1e8c6398159112e0b1a68ec3d51bd1169e2bf87ed0392072c147822508961d2c46b889f0f3a169c0ac95f707e1346e80381071836043c78e81651892182c22e87ed25b215fc055809d24f607241128d1d0272066c82a80d925960fc460c855105360c6480585a71a36298293dccfb053a0a7c60c81f92abd34763f68947017201a40e5822525d6237446b8a65104e557c42f877b17fa3ddc93d888f17ce195435886111a3949ee3bd91bd14be26ec50687a717ce49ea7bbc159112e52dc7bb91bca5d721dc747815907de1bbc1be942aa5b3306c087809d189e09549f98cfb05ba48560e58ee488bb059430581071836043c04e9215189e095422e93f324c633ec16e81cb225d117644281070156401c78e81651836043c624921504aa0274627860b01224b6445b87a90f561edc97592ef053a08946b88c8f1a9a26ec986886908ba0c6c992445d87d60df4071896708b94c9618f924320be2d8433b8a152a562caa986ca7114954bbe60c829b03e233ea975c1071836095404e8c4f021e02440558f1d1fc632949f185231832089423d8d710b6612dca2c52d998ce209c1ea8fe2a42b041c32180aa82cb401c08380ab1e3a306c0878c4925b205942c085b7255a537c90a85330042321c41e94cf11821edc9b45215a4de519c643906525fd1b96ae48c7282cb3c7408380690156306c803810f1892485496c80b917f214ec2c085b3095612dc6438ae715d22c945a38b6915b605943728a0d14160e54347868d07d60c7c65d46e594be296c40187872486226437283f0a5b3149c8ce5215a00e041c60d810f18923c742bf92ad25b2485429385b6a5b315fca3352ad895616e290ad007020e306c0878c490afe02ac78e8947017201a45738ae915b6485401082ad17fa2ad462281010bc2195432c877f0f523bfc0f58b8d10fa092416052158afe05641f7839512a24cb2803c42f0dd6319a179c53b107e2e8c3db87ab0e8628e440294ce82cb14ec4a38581200e059496e8c4505e6485437486551122179499452158c2a184c473848b24210bce4a385e705e6195432c90bb11fe184c3a98742a00f211ca958dfc9893108c7bf4b8d94ca3582305c4eb020e2e3478e8c1b04560274048841709ca1364305819b09524dd41308d710b712e362758f1d020e027460d8091082e139426c860b073e08ac254810f2596148c6048511116215fc2d848b1989e35ba305c39f0846261c1878c09255a3662187cd05050738dc20c41078506401c30581070e52446c8ea9007020e1ca488d860b00420a0c27587ed1e3a105c27a84a9023e154464e81ab0b0604e482a816b0022071c6248239053a0a9c3bd81e10f46090c413946b17fa0fc418d82c707de16cc4478535190e2b9c3a18c450bba02fc06686b2820f0a0c275860b200e1fb478e841709ea12a4083830f02461cbc46b911b035621dc2c0813923aa154415382a3038e090c12b825b04be22c4007877b007a0fc418d82c70b6607ac29a8b8ca3ab13ac2c084a9152f14ec2d9430fa3aa041c14184eb0c16401c78e841709ea12a408f8551054e0a8c0e5825704be1d2c3bd8583112e0c3c2d98a6102b214d498383f1190e2da49214107a00e475442f860b2abe1dec08f8827050613ac3f68f1d082e13d427284a9061e2a5c0d581b302724b64983857f020e16cc96e83f10a6a0c7c6438b190c5652da54bd55f0ef6217c2a8882709ea1cc44619215020e07cc88041078afe05642d992dd07de4c1c29a8ce115ce02fc56d8a97020e0e542f086790d61485608f8139033e) (ReplayFast.packedGroup 6 0x2344a37814b09ce08fc82791cf04821dc43a588170ff23b945e28bf72abe150c41381b503de0a1ca3e90b30d76063ca3f88fd1b2a2aec0218ac507e20bf42b8844d05c2077ca42c00b030551c627391cf04821dc43a587f91dca08fc8278bc517ee557c2a18827036a2374535828728fa0f0435d86b721622d3c0658505004a51c2a41c5710b8a3a142ce847318e20dc2827c4e70856413aa3ec4e7047e07bc8e783c30a46150ca87955f16fa3cac7f1889d28f73a1481c82e0a8df167421284e70bad42464a29090a863335c2a78a690b2e17547728859113a0c440a5843512e20f5c1a19430a8cf1cd433b94638f96093459954539dca21642a78a691a72147c4ab85970baa332c2248447114210c42179453118e1cbc0cf89771ade23a448189d50ef227f42798226a8a73b9442c8bf911be13cc702544193623a12a18c2a3054e095c3bb93b8a72b3b944639394a82715842e9540d8b3611240f88d5f102e502e6af82e301ae09a2a04c8b9050a0a241249530a7ff41ac4aa8418a7cf3a3c9ebc72511a94eb6085897e88bb0a846f4845c843b0874111804103d94e461da86baa6f30dfc2b983eea6df07cc0f881ef1bb62fbc6e48fe2a6cb26846074933863e24cc1af53598cf21ada9abc53d29a14cfe43c88bc984f229c0f991010896105c61353399182064c3db9331a50a2cb2996d55f26533b9446c53258aa2095c0e58239053a4c8e0f78e54a5eb2364170825917c926161cc83cb12f72eb41b94137aafa4022099c133001604da1efc3df11da26124bcc97b11d625e2701c14f1c054976472925ca5df5604ab1524d8556493288ec42b22394baea0684e6a5b314c49b752a78e3e56ca952c72528f94a8e532952499ab224466a501d80564072187c449061d4a3eab69462a4db1094a20522b8e5648aa8fdc72123f54896004928ea43f017cad248338e8a20ca890c8f9224148063959330a2bf124c8af46398e5618e2751c71f1d4541169699044a04f24dc81350878eda421a363c6c10d8d40064219000a3eb150caa251cd829252da83bc74520ed472607e93e6a38303eca3751b9911254d28bec891281145c62c6933e883710a420d516f810648026e7c7c31b9d44ae3e192a49c9b124c72650e3910a4732870c72b2449425e390921ea0db01a483650958f86425a841c2ab1b613d3e0878f4ea0c705fcadc4a998e422a6281dc54b29d940e667f9322a06f1c9c8e050318e4e5212816c7272935401e2cf93909f6f1cbc8704fab8e623e9278ec009254d3aa63a292a29cb71ca47d54c21852a3082704c72b23e92d562718b549bfb1c8481b4d1d8842420a68dc72120713126390903a985b109c84a4c138e4e40c25f1c72d21c52af66048fb69283147c704460b806a50c222ec51f1cb50e8e29a8c12873f177c4a0865885e709549f98d6e820f0f741d1810702ca06740d380ab1e3a251c60d8069073e0bcc0fa8887117e1eac3db8c2d117a3d2c88a8b2f208615c42bd857f0aea104c5748319096e0d7a179c165020e02ac1ee839f0e660bcc1d1819d034e3c743058c1b021e02e40348a7108b91bae1cd841888bb251c22e855d0a96155c67185bf24da07c491e87451d35117644285cf0ae23a142ce8a5f089a433c5e98a0d14160c6c5748c8716462bd43468be2873f0bcc1d183dd020e05940ce81a70156182c60d810f013a3c74010839f14e211742ae8255053a08cc9ab445d94e220ec4a380b900d211742b685cf0ae23a142ce86eb05ba089455e8bd3063e0c7418d94e1162e2efc91b85e10ca92f4e1ae83eb05ce2bb61be820a957b113451c8a3b141e262423c82e706ba0d8418d8aed09951bae4529273295115b667185bf03e235ba22ec83b0172090c06e826104c649cc22e85230aae338c2df8a39147611ec0f882e31c3233ec74d88770df206d43a688b722e20a1c3d5810115ea2cb494e8c451596265c18e94d288bb4b2c105912b08e64ce21cfc3dd2ab60e8a179c3dd0746041c0b281a718361174179839f2ab630b4010439f820e0e8c1ee8c1b02ca069c22e82f3073603741cf819d021e15b437588772156041c0b281a708ba06743058c1b021e4fcc14e8d6f0466292c24f85a28dd70b7417093f30b4f15c45ff456d820e306c0b281a708ba0bcc06e839f07ba0e8c0ce860b021e169c2b68ba308e245ba2d3cc1927e6191c16e849f149649cc1198c1f17a511763758f3085e73c74083860b02ca0f741d1845d0a4606740558c1b021e169c1798c1908f62af4aad8021110e22f42db926f222a15d48be85ba957b07c412a864705ba038c24f881924e6292a323c1f104aa35ba179c3dd0746041c0b2819d034e02ac0488f1d0ada112427a850d061e0e1425584b7190e0bca2d3c4710ac620fc8b788c088bb069c05589471836043c04e80692596082c2ec844d05ce11cc1b084ab08ba20fc29d8bff215628e44608503100a1df497a445d9836043c14e82a704aa556c36843a388ba0e8c1ee810702ca069c3058f1d033a306c087809d0b4e49cc116944304c6038c40c82dc88bb0e8c1ee810702ca069c3058f1d0156306c087809d28862914965820b12e2191c51e8a4308e61ccc6508c690e9644bc131869b10490e8e1ee810702ca069c305902d1e3a067460d839b073e03741d18abd0b0230e462485a3088a07c416e8a4108ba)))) (q (q (q (ReplayFast.packedGroup 6 0x152c1e285cf136a4dac43b84eb09ce175420784f502722ccc290837d07da0c7472e8a430545397609c80e51caa04ac0c7817b2ada021c37886ef2bbe19dc33d8911000e2dc45888a1b2b592cce2cb854b078a28f42ea43c5936a165c1e28e5d05c2357c97981f316664b2472a8ddb25f54b2609c9387032143565339380966726d41e285971cba357c97990d505c204e45048421085613d4855883f147228cc0c98cc1032223042a0875300da01e4073877d14e631145618b3315ce1f3c18d84b3128a262c17f835aa1ab152c6f18e55053a4bec0e5881510d5378e0f98fed1bc53976a0190d5259211244138e5d2877395482052e992ae288a86ad0d525d14d4e72a8f2ca5d34b241e292e91caa4bea974d2c9001e0f1440d8597136a4ba40f9874b039e152c9a9900d0bfa1de4a01883f147d4d4e43b85972a8e49d49c052e9801e21dc2108d6f0272060c89781cf25d201a40c952e99d7608e2964c3c5103621dc21589b50b2e00f40f78d6f0272014c0bd91370de21bbc86a92c9117e06443d680f325d14b2643b8a0925f60394095818f2ada19ec0438a87163256b286ac877187d0f162a589b50b2e0f1429046f78ce61bdc33749b589ea111c121825704c2099486a89b527be12a427384eb128a50ec2108e5d25924d4c07380f3117a23043dc87ad10f653265969285299231129a9d00d198a090c1408285036a116411c81f303de099c3a58e77002217f43a691b300760b9c9a952c981f60654460806d00f21ee4964543b888e095c130826521aa4f7c27389b5287620fcaa2543b84ae03e4121826104ca43544da844727be139cac09544a7bf403466295352a5608fc3a581cf04cd26d6223859704ae099428d851121aa098466285cf09ce13ac4da824327be39bca1d55818a860a12a1dc195117a01e443d888105020a1446087550a7a320a737c83f107220b4207819500f206449428e6f16594f7e12b8e5d1182165c28885cf09d61eb43dc844704ae099428d90d504c233142ea84e7136a29b42078195117a01e443d93dea59350ec35b80c7032126d680680e501f203ec965820b12e225bc2fc8035107e26d411c88c103e61d2c3bc86d11c0d435612b85110b2e43542e784e72b0213aa86ac2570a22099413085970892111cacf85cd259233f4a67842521aa03e44608839105a065445f807b11024f7e5969285032145168999144a593165c12b85112b3e0994130808716b24f7c964559f8ba64e042739581810e325441f883d2a7f2d644b852c98856108412b826504c2111c2e690d51182422445f80e701e622049649064a1ab1ea486a952b0482003c0e7874aa7bf01a46628cfd16b2551cabe953f1cba4f7aabeccfd198a099caa9c0b500a60b8aaa3c877280620fc93a8a66aa7f01a40088d312a7d551621a8310aa7f108472e897111821eac660948fa1564a14a475535998a4034120553180a6060aa95c74503e63a6aa92cf311e1e236441388dd0b825494a9580fb0da154ae669825726d55496275894519a613d425495170e4a3f1c0439019031e3f2449983611b2204f40a1958b08ae2ba2a8bc4eb128a334c27a84a90296063c675806d00f2021c31c86b70d7619dc33d8679150e2efc7c68b3b15d21d443e5898f137e2792907d43114d2174c2b895170f522e3c3f687eb1ad21fe44a2818f0cb2195c0a5813d02863f1c9078be6aa2f29a446c8bf710c221340f991cf1d2e545c5c98fdf198e472aa8bc06929fd541e3f0885911b150c65348ee5113a2164a188cd328834ee4a2085d2aa07283c505839699e701a4a76806919e635446b7546f80d2063a679c1f303e208ac0f78225045a51bc2eb85d30a4630dc6718faf086a540c3958cc50cc6211c0b982e11dca230c679550380d21cd405a8bc5002200b446c8ee50ef2262451a83c1031e283c50580c5028a551c1cb546f80d253b4a3794ff8296063aa76c8cb1aa20b82a67c42b15e548863a58b8f244152ee225826104ca33f4941512389ce08fc5f687a91c0a2e3c3f687e111a651bca5885d31abe0b8c2378263224552c60a589430ae23a1422683f1031e0fbc0a3807b00de48baa3dd1cf2a1e3cac44e8de31abe36e47424de383e207bc61b918a958b139c11f81ef03e2473c66b8ac528f6543caaf8b7d1e56378c8b5547b89ce08fc8278721048206d40f8947b2962150c423828707821adc85d850522ea4f2aa3dc4e7047e413c3908241036a473c4138bf70ee22344439946f0ff245d62a18287246642cc35b917528fd2b1666b947109ce09040da823f209e473c7e588dd11ae51dc53588270ee22f142a189430e962d3c3fc828728fa1aec35b921121620bdc06580250d1e0bf45628b1ea8e3139c11f81ef03e209048e7947119ae1c9467c94770ee2182c916837706f618c41a58424a8e351c4a3d949b8e56491aa3dc4e7047e07c4a3894b1048206d482781ef239e526ca1588d914d62c1c3a58bbb16fa3cac61b947b1fc52eee2a1884723ea0a1c5dd86b6960f06d43a681d10396073c2258543108e003c6a3828721761aec5a78b0728fd50ae0f78ee5059a0b5c0e581cf0a8604cc423800f179650ac35b54b194d23ebc46c82d90ba5526e273823f209e51f400b8025031e1aec0a5884728c151c6273823f209e473c5fb947111a251bc0a5949b28fa005c0c7549ba8e2) (ReplayFast.packedGroup 6 0x143c1e293f903de21c40b684292006104c71b8f0890e311247d783c5107e338c28885230756165c27a8aa705c221dca288021225e21c46358cf4a8a3165c28884f50756148c2248ce31f5e0f1455382e110ee4fe40f9883f295e22dc9ae80ff07860b9c17584e708623c329aec7c3015620fc5a78a39216242cc43a8157188a2a1c5968b0d0ff220242f8874b0dd21ac4308872d1b092a9e41f8139189e05bc0088aa710eb20fc51d898f21621eb49ae887915ca21d455d80bca6bb20fc9ae53f9907e22c46af8d6f002221dc09c816d02de4d768598a3b14722d3c37786f1129a20247e29355820a0f0485890bb219a16341f28d8d27e2187c37843c589d611247d7883f0a1e338c28885230756165c1e293f9004244bc43887e719ea44bc0b785970852400c20986a72732269c5014cf5820a1aec35b90bb19ea311e0da9174878b11247d7883f0a220eac2cb83c50f522a9e51488b6936b0f0c740828705d6311a1e2c4eb088e54ac4da84491f5e20fc671850f0a22148c1d5859709ea28a485d8a3b1472484445b8989132e0b846b788a910322a9c1e285cb181d2a9e3a980ab18361eac0718b2f01ca51421e2d52b078a09024cbc753027205b462786ef0de233ac85980110efe4a74af289971f8926d62248faf09d620fc28883ab0b2e111c2188be1145222dc3d4952b047e09041e282e1189e00d41bd43c585ae22a40d487472b250eae1e283ab01f22a9cadc840f910a42aa1d5d35d154e103c1e289b50b2e112461b8de31ade0eac9aa8a6d09d64d04ad984352b2b071c9b053559bc635bc2e98ff5086a05e489f8df105390eae2cb8de31ade04e46af8877089230dc27a831110d222cc38382a3022a37c49aa803d031e33ac37880870756148450495ad16222b8c00382e907020efa9aec40f078a26d42cb844909ce4d7461b8de32682357c6b784252b66072caca88690546045481c87930e96288429083ab92ca0eaaacad35d136a139c2248c37081e378c2cb8d6f2b66072c5538d5f078a574c11f8c1f0f260a8c3a580e51be2206c02e9594aba721dc09c86f100d233f4057818f0172036457f86170c2a03d42908c4514122d9452c8a5f2ada12244e455b3853a33fc5f6535d89ce0f14ae98b592b6601a40da935d0481574e1e280f9154e56e66f08310ab6703e4ad2c543107e0a22383c5970e0d4d761e280f9154e1ea46f090d597460c42553c3c5081e26d42cb86fb01f24d742738aa70a9e4f1486a5489848219cc60085f503bd4f160c88195027201a41708877225e22fc3d487c30e3e4b9a553c0f90a8620fc5ac8069154d4d762cb89b5081e1bec1e2935d05c244bc5ac8069010e1c7c9b1c5f50fca19ca9aec3c50b2e26d420793c50df51c1e2a790d48df7378c6af8d6f114e44bc38386fb02f63f7c7f686030cfb37c436f440f878a26d42cb844926c630dc33e82e11abe4bcc0f9840f02fe36cc7ef81c7053a0a8467f803300624d74a44822f027203f40c780870ded522621a85cea6bb112461b84e722d61d943a588150a420eac47695d4881f26d42cb867d1abe07cc97982e108924d8c61b83c5081e139c2e7842526ba060c151829d01b2072c29088150e95103e4da85970cfa4bcc6af82e108924d8c61b83c5081e071c113800f0b9e10d40b9440f936a165c33e8d5f03e64bcc170844926c630dc14e82a124b2103c11787650b9e1d2c1fb88150a41103e9b189b5089230dc14e83c50b2e19f417080cf0262004409c840f01fa40e42759489031e20ec07e806d2b4a1eb459986b6ab4b221482e5489910a20ec721c7b9116d19f61e28597136a4d8c2248c37081e390c7f8936b1d920a8460f94890cfa29b47fe467d8b2e0f142249363186e103c4da8ff11c864dac1508c1f0cfa3b24a4484352ad9567e9428ae6a5d34ba429055818d7628cc4c585f0aadb139ca64ca6d0ba552262248c3705421d2c3b7859709d6173c11d80d30a42587c51188ed13a919f62249363186e26d42cb83c5081e3fc4721936b0542307c764948902fe35bc0f7867d09d6173c11d842501a6148451188ed12ba586a33ec3c510ee52242078597136a05fc6b781ef26c6112461b8e431fe24dac764874b0e9a0a8441d80fd09ea3c249e787ad0f8633b435d86b70cfa0d24a64837d0a4210745fa8a22a9930efc5e682eb0be22c0c570824d1382202452c467d921a23b4511852106fa0efc5e682eb0be22c0c126867d165152262249363186e26d42cb83c5081e3fc4721936b26e60a829b5c1cb038e1d2c098881b01a61482721cff103e61e4c453824f1ade0a849ae913f2071103e2cb89b5078a4d8c2248c3729124354188840f053a0a846ed81f3114e4d746b7440fa6d6522443b80fd0396071c897818f0de21bbc0228e430546209c6ed86bb116e1dec00c840e9c874d740988d6f01a607cc7218520a9130b846af81f31bb60a8415181c7019e04c29b5c13902960b84899912f1bb6072c1505363936a165c531887707ea0b82964ca0923e93c26273842514da3c227f8c2a3053a20441278ff0966719dc33d8bb8881f19dc33d9362878b165c2a583c50baa173c2758a6d0b2e152c1e285cf09d6139c4da840f1666397496482e09cbb21dca0188bf1cde20b441c87ad01ce03cca644b33936a165c2248b331ade07cc0f78ddb291250ec0074b338b2e)) (q (ReplayFast.packedGroup 6 0x165c6af81e125e604e41e284490b9a21c412088d700d2063c07c80fb299e1084390872b198e54c2438c5cd008229a45358139078a165c22484470f522e3c3f588d30ff2250c40a8871031e196407280f90bb6108436f86970306425a438cd6900de0c2403d94cf084a45f42a190b321622ee240ac84701f61adc35d818f0bc21774037830922fa2cca3c8c5d3045e236220dc3f70b2e357c0f9813900822f1420d862786860f1220dc04103e62f145fb882702720f142cb84f502da05840b78c1b0836173c2ea84e709d623446538c6701ca18962a18da11df228ec44893548837067c20d85d3045e237220dc5cd119e09021fbc5971abe07cc97983c50082111c1138229044a173cae5841b178a1dc43a581df102a002c01b852106fa0fdc312842f0a8604141e0462582720f1402080fb03062b140c780872549106e02085971abe089c2e995cb0b9e4bcc20d8747039e003c311c0d925d1106e02085971abe08a446b819f044e572c11281b503e64bcc1e284470e96077c005841b0e421cac0c18421084a03e404394ec8837067c09c83c5008203ec5dd818f209e108404381830e490f160208597089230dc12b835119a20b840f9955f135a0a8c113822920710d4677288a106a10eae0f48c4f11620b840f98ee506a3072c4d640418b2e11241d58041186e095c0f48c4f11620b840f7936f1b923fc46f141e982323cb2020c3c50756165c27a841b008213ac08387070b9e150c41f84312422386451c8a3b14120d440f48877116e1d4c1dd837d0a4232dc13282cd18364fda1ddd0b307820ef407f810508be0bb4010899d1eaa2d5c75683ec83d313ac2cb81e903e607bc1f0809d05c20994939874b039e09021a8c83f0a8605bc4428997116d07a62cb82e31abe066c13291368083106c2cb83ab09ea0eec218842f00821ea43dc87ad0f8602ac1a8862303d2189431382e3047204e4627816f006e2214869866a8c4f13d4055862303d207bc1f08c01107a041435d85db234d18963e180ab0f52090411f81ef07c200dc84a462389ea111c25484bf096654ac120823f15d207bc59787f90e96073c1f0cc4f001e0984170435187760eac21880410f5a1ee43d4842f09ea111c43b8351095212fc25989db2a562ba46438a59165e41943fc88091152008408286b686a30eac20d80410f8602ac1dd84310f5a1ee43d4842f09ea111c0f483510b9a090411f82d7035600bc0ef8775212907a639381e90e590d461d58041077610bc1a88021107a041435d85db21290d461d5841b06a201043e180ab077610c41e287ad0f721ea421784f5088e07a431188a914420f82311c74503e647da1f0c8a926e61d1c4eb41e9928a20f408286b72bc23a0435d867b165e09349a88ae91606006418d92d70be101061d583bb086210bc1a8841b0b2e0f1427a8041063622fc442816f004207a40828e8115d101064a284f507c212fc2598ae900820fb409c88bf03d328a4442936904ca4512020c4f5128a0f8425984bf190e2ddc5748b17156a0e0c1c088710d0a010431281e9235e0d7400a862320ca3adc31346238e82220450d8a5883d3188c640404183d2188c020835c8d0b26fc52b86848c4b278c48d88e713224da445b879120c9188e5af82ed11ce26f448d89e30c4618944cf8ba500421d749c8487187020df425484f5088e3c1c1f88521196e09949ef801506ba195c02591ae87c327a44f5835f06b6270400b887508be23ec70683eb007e48ba1ddc3510836165c1e283ab09ea111c2e784a909ce25141dd887113d627a44de89bf13820f841af835b002e21d422f83f115d2031401f8bbe87c30df42cb83c50b9e139c20d83ab09ea0c741f183e11e0e148465b8265183631ac0b78021205a44cc0d4883d0e96039445b874d1a8621dc9b48bc905c60e0c9fe4c6b89ce221445b86ef107a41940668be3150e25c404092ea90e31ee43e1902d17c62214438831d07c60f8437886ef191e19dc68a48718f8640b44a2835f06b6005c43892dd07e202340628c6a90e30f94aec86f1008a21c21ddc3bb07da0fac1af835b0b1a00fc00b88750f8640b4046815118d729cc545487593d627a422f89bf14ae321c342d065116d0eee18e831f06360eec5748c87162e1a144f489bf20ca22dc4429369004240b42ee8b948d0b2c5c3dc87ad0f864da4597862b205a2f8c33b86e887771a1443a89eb0f521f0c055902d035203946358f4305d214f41dd4c6b83de2a9e91282da90eb116c230845f06c201a40d480e50776046c7a1812303de20f44588243050d1a1609c8c4f02de004444286f10dde21c445b89eb13d220b441c89930f161a1459648718f721eb43e18b3317c50d4620d8597078a0eac27a83510272313c0b7801110e20ed641f842f0a8621d475b4351907e106c2cb83ab09ea2a9c217854306a20df428d83c105c235bc07f810510ee07cc01094af26ba22da1a8c83f0b2e0f141d58aa7085e150c51c8a091476263c8588b4f29920eac1e28597196e306c290842f083642cc218894509ea12a49a883b507820ef4072810506a206ac010872d0f86515c9b883eb091246ba1dad0b326a2090c1c18f5506b60ed417589b5050e01048b891b2954f165c1e2887194da175220dc597078a0eac214841b0b9e175453684ea878b0eac2cb84f50892148c2888ce31f5e) (ReplayFast.packedGroup 6 0x29ac46587071f0206c40d78fff18ce02e41308be101ca211c2a18d6f200e18940f091b502ae45c48d747078082106c66b86bd119629ac2898ee50e9a38141fb83c50b2e13d4218842f0b9a10a44a2854321761b0403480ab18363f249438261190e35bc3a181e122f91b062a190b3047e09040d581e103de06d4072906122e23a044238c2f050d1af628980410836381477283f7078a165c35e8d6f048609842888c1b1fea08e421781b50ee2150c46f872f108e041414346bd8a26010420d8e051dca0fdc1e285970d7a17542eb85230456089c0d881a911861cbc07288471a6d1af620d82cd03c2144c0208e051142335c772887707ee0f142cb84f5085e1af427593811f6e143c423810527ba1adc12086751836068407146bd885e150c214843122e21af446f8827178a28ec5a793548d7b1cc4397917d2829144e020841b1dca1d347028cd7078a13d453495cb0a9e1c1ca0d945310b23fd446f84a909ce26243bb8fab085e069c3978949020a08e40f0917d22e23a044f28c87137a1d0c4188b8888370fdc020859705c60b840f982650e96106c53495068837165c1fb82e1008209941308c1b171e0b8c0f98c970e9607bc00781cf0a220f1420d8ff511b22374217876d034a150c01d82e72369106e2cb83f705c20104132844704c2306c94184eb171e0f1431184e7128a12a417181f3192e1d2c0f7800f039e1d340f085cd27fa3e040d48d8915ae150c398872900661de477c898922fa28da1fbc3c5008204e41fb826104ca146c28882d105922e3c289816d189e306c20d8e97047244dc3a5860b09ce00bc3bd86bd14d21734360820a8d7b1af47fa46c18a86188c6d046bd833e2372311c827108e3202289c04107ee09945c782c905a209841218139078a165c223851314d629a435e84a90d82139c07c85430c463a041e190bb21620bac4cb88d7104e2f14143877b19051b062898597078a0fdc130826505a20b240208b8f0d7a17342548a6914d6144428d81390892111c31386230d8208e45dd908f2596215c072899711ad2eee094803504151b061688cff2afa00ac10546bd9d2e55f411f462789ce533a311c0fb171e063c0349283047212a44cb88d70ee221ca289c1390c4e0104289859707ee14442e984e704ca2e3c16888d92a4a2172289c59707ee14442e984e7008209945c782d111ba04e41e280f918d61cac043818e87ef04e41e280410b2e112422383f70a46338c7d785130c4638145c787ed0faa1fac9798d5f03c208b41148bbb01f232dc40a8bc5104a236c06d86c10d7a003c673ce17007532de3118bbb08920fdc67183c501f2165c0208e051abe08b411785230272172c1e1818f05ce35a41bd4bbb8082188c3ea8e0507ee144c2248faf19c604e40b6816f17762f143978fff0b96236a5ddc597008238146af822f0fda2e3c1e284f5108e041458385d70c4a10c2583c8cf1c3a2092311c0410b2e188c5dd8d5f03e62c1c64bcbc519031cbc46b4bbb9dca0b5c20d4b078c46058460d816f189e05b422483f71f5e338c09c83c50082165c6af81f3160e40e412081b5039e1d2c64085cb213e23440828bba990323740cf85d6960f112467183c5020a3ebc42384f509ce189427546238082188c7728b070b2e357c0f988d9178a31ae09c8626974b19ec35b4b4d80d251c45a685f0960f165c02086231dca357c0f0844907ee338c1e280f91f5e148c09c84470b96172453583c1078642c40c782e7002e01a412081b5160e211c40a9391050e1adc5a794710be2032c5a6c06d192d2c1e0348ef50e56021c1bd462388920fdc67183c501f23ebc29181390082111c3a686230b9229ac1e190bb031e005c034823f048207840f782d7039e1dc47ef800f11ae02e4583872b22fa01bc5dc4b0781f22054583462388920fdc67183c501f204e402084470c46524c39288718612063a311c44907ee338c1e280f90082165c31188710ee233ec12082d719e62372438c44907ee338c1e280f90082165c46c88df05ae33cc11f462388920fdc67184e7078a03e409c8041031e021c3138e0887ef04e4020859707ee3b9466b8e0505ae106c43885d309ce188c11c8069031e014c1e2804101f203ec7878e09198e060a311c04107ee3b9470282d70836165c43885d309ce50c445084492702274c2548ff519ae227409c83c5039e1dc446f8623001e017c02e817907be10d44cb80fb144724a4200487180820fdc66b8ee51c0a0b5c20d889d10ee0f142cb8a6b14d2232c4628871039e1dd45a6800f019e036c06c86df0a42211c07d8a091446252c35b8a3314b219dc6d44b4d8272014c02f823f0cd6139c043818f0dde039407d89d78cea1b7a438c139047233ec034805319fe12a427385cd128a063c1b080f913ad106e0b08c4f1836073c11c43f782720f14020859709ea357c0f083f708361e445358a6910e205b40b08c4f02de306c0088ba50f521fac11789430b9e10c4217854322e242cca2b913916992e9612088d70952139c398872f128a45f442391711b42492ca708ce7165d21c602085971abe106c3c88a6914d60fdc9798139078a21c42e784a909ce08bc4a288d7132e039407c80fb0e421cac043836113af0b9c105903b01b2060a4cbc945031e021c3958725108e1aec35b86770cf23e343a894670efe224437848718082))) (q (q (ReplayFast.packedGroup 6 0x269465e8d39110a3cda097c12f14d24492097ca69005a334c09793c3040e3b9428987290e5e1cc4218842f033e06940d38041239e15c474285bd17ee1d2c22692d311b21fe408287ed1da64b7420d81e122fa45c46708ae910862cba20dcbed05ba11dc9ad4207825e29a40168cd30e8e1f8442c88df28823ebc2cd81f11f7a069c11f412f94d200b4669812f1dca227442c94411f5e157c2cd8fbd2a8a00b4669812f1c0a29a4772889d10b251047d781f1047e01a42cd8fbd040e335ca7f8424840f216407294c50ac2544a097ca69005a334c0978d4b0836174c742820701ca03f4a62885d1fc1081e5348513040e00b4669841b0ba63a140978cdd084a352ca83854b0a1e1ea45c787ed119a52c47e386990c120b2c411881597da1e4623b8d388c132e3c34c87d5084a00b466982dd03de08a44d681330e0e003c183803b08f2241c30447078d36038c4b188248d3333f4116826305b9143e097854b14d200b4669841b0ba63a142268cdd084a15c46a588d9104e218442e8bf70ef6473c0348e331da61adc35d818f0bba17849428ae7165a2704401880914b9081e534802d19a6106c2e98e85025e0b3c103850f0a971fac05794708a1f04bc5348d4b19ba10940168cd30836174c74282cf040e143c0ba85130e6a217446c87a929621fb2289d08b17ee236a287c2d51d0a00b46698cfd2b862fb43d487ed0fd60734a588fde883729a40978cdd1a96541c0168cd31f5e15842ad8a4d0b7a07c4a628e9b11b601046af87eb0272035c67e912310e104be534812f1f5e157c2cd95451f790fde00481de825f04bc534802d19a6174c742859d059e081c90743c5839256ca103c0e5298a45b2097ca69005a334c0208e850b3a156c90780e5298a21849694041805a334c34c402d8b2e01041fb841b005a29a4ae5854f09ce50c457e82e2805b106c1e2804109ea111c097820714d61734287854b084200b40a58ceb0a2603ec0c980691ad2021c39594888a27063c0348d6900da021c03c91cf04ce2f1439590e111ae21dc2894267908e1adc33d8c45177e2b9ca708f3c805b0104103812f0a96108428785cd14d6106c1fb83c50b2e13d42238cd7273e44cc171826104ca4a0c0f0826700d20044013802d0c0603ec4239171031e4a1479f8ae68c072f1484b86fc8a970fdc02085970c060b84702854a8c07106c1e280f9025e010410385cd088e099469392828a970f142a1812f083603e402082070a1e0f041be85cd0b960fdc2cb844705c214844658195141201a404391f52911143e09782070b9a010420d83f7078a165c2248447299e1094a5d80f90a864e7c1708d6f029621dc70290b3078648cc85d818f0de21bbc0348017008a0904a159080840f106c1fb83c50082165c224820709d61fb49c0851119c64e7c17080f91dca4f741208cf318ca237a103c12f08360fdc1e280410b2e112422382070a461444671939f05c235bc07c88771c0a07842878425029642cc1e192332176063c37886ef00d2005c0229471102a4202287c0410b2e0fdc103851105c23b943a68e0508364e7c2248ce3078a03e429181951df2021c03c8e0907820f0c4239391174a2d32103c41b07ee0f14020859709ea174c25484e70a1e21dc66b8e050a9635bc12182071e1e03e42a18945277e01a404382391c1206d44238286840f01042878cd70836052c2cb85d309ce081c1e2454b883601042878cd70b2e174c27383c5059a152c0a58207840e3304704420789ce03ec103454b883601042878cd710ee165c2e984e709520f1427a8f0f01f2150c4a283c1277e0df4043852125923822287c5970ba6139c20d83f7078a010417182e10f2207cc115822f044e09841328bc52a4a099c3a580fb0266150c3b68ce6825f01042cb812f061f13ac0e7ca6b0bad04be20d83f7078a01042cb8449025e175479885d70a46144428780f909ce4e7c1708d6f10ee07bc9c481cf040f211ca8b41cf829638244a2808725263f246bb412f88360fdc1e280410b2e11242238207025e139ca6794bb01f20b84702958528f904be09781ef03e60784103804108360fdc1e2859709ea111c4a281cf19ae4e7c13082650a3614449418267171e1d2c62d84a9002245c418780f90a860f048598e8126a201b4917430f928a0c3c04387250bfa19ca187c011203a24cc10580e50252063c42392851e02150457341cf825e07bc0f982070082106c1fb83c50b2e073c07c80fb0a962f142e7822f293633040a58399061d073e0f781f3088e073c170826104ca146c94182670e96316c254814b031e265c04385fd234d073e43b8ee51c0a232c46281cf031e144c04385db21c2211c35d41cf8e9a25140a58145027e401c0078011039e31145df8241166e2b5425486bd13121de42fe86032032211c67046bda9e227944f58087240d04be103804108360fdc1e28597088e0b8c6b788771dca227466b8e051196090c130851b0a224a0c11c84e7036a073c3ba800f025e03e42a1827e825f4b2c072812f0a26052c4b4906a8a271bc40c78611010e19aa103c04108360fdc1e28597089201a428982e31ade335c45082610a3614444e98cc519fa173c4a4820709520d7c18c841302960f7c0c7892929e9144e034841b078a165c224822b0b9e2d64671441b87ee0f14020859709ea106c66b85130d7a) (ReplayFast.packedGroup 6 0x334c1c5881d10da551c806823f12c701a4a62819490db0e2c40e82d1005a334c2b082550b9e21b4438ccfb047e3a5c0e581c9001e1d2c225939b1c8d21b62b0802d19a6307c3c9874b0ed62fb41538cfd2a8a0f5a411c26d06ed0e2e6b7813910ee081e097802d19a6064c0348ebb047d0106097802d19a60e2ca0985d31f5e156c0f8886d0e8e3a6c3d48823107a30940168cd30716504c89282070ba6157c07c93b10081208e097886d0e9200b4669838b0ba6156ca098faf03e21d1c74d88230fe244941038a4d0abe0c44aa280af1ece2fb40ef8009001617e443880411abe060c41089238e3e1b7a438c81d114a060c6b7486d90464494103802d19a60e2ca0985d30abe3ebc0f8812f281621dcaa2958717da08fc3b58c1c90c733ec0da8288904700b4669838b2826174c7d781f10ab6208c9398a071d35208e0168cd30716504c8928207025e1fe441188518eca0c42411c38b005a334c2e986979f5e0f4e524896512d627fc4e688ee87170e2c89285bd1d0a0f4c23b88511a72206c4118a0912ae11cc0e6812f040e143c3fc87470b3a15c40168cd314be22147ef82dd03de0894007876512e225ac07c95450d2e23bc0c886d5263e57448d64765907a1d92428ce85025e449410385bd0716143c3fc859d104e21443b2c0fb0a271aec0ca8191118222f400c875111024cc21e9ce85224a16f41c5850f040e04bc1e98851005a334c37282410f5250121e9c38b0e8e1d248928207025e00b466985130596098c67d8bed198a1fc41e94513825e44941038e850b7a0e2c28787f90b3a00b46698513048201a41e987650f721eb440fcb2d102b065407992850325144e09791251d0a16f41c587470e9200b466987a90eca144c5f682d5102a1fc44d284791a72255c482881f11de22fc4ff8923110a247438e48158f5204bc8928e850b7a0e2c287859d102750146df871f0d22209438c8c73143a20523b2c12f224a081c74285bd0716143c0168cd300d20f4c3b280af2a8a1f669c3819487a716f474289a508f20db4aa283d28a1f09640e4885505410e2e89285bd1d0a00b4669850f0392106c67d838b2019106e0f994ac871700b4669812f1d0a44942de850f0f2201a42ce8571040e1ea4939841b104e376c434877b1286196432b88b70bc217747ca887b165a2f9c942838a804f009c098441b825e00b466991250b7a106c742850f0f2201a40e4820728820a9c6f3874b19fe33f43ca80e50b3a5514095873b29fe257a3c8c1c91b7209040f982cb24e640349b382a08a1f16748928207025e143c3d49273201a1d94043807b1a9603e445f887b110206444609285283d1d962ce8943117e0654442888101f203ec07380f31a964b1c9b690f90cad143e89282070b7a3a140168cd30a1e1d2c0e8944110c60904372c0fb1a4d143e0979125040e16f4742802d19a61d140f98cfb047e11dc03493b910da54fa20dc793183e51043a54207805a334c10385d31f5e07c423d855b0a46504c2178431278604bc20d87471d361ea43048041281a357c627816f033e065c0cd8821110a143a304c877103a20644088d6f1162067c0cb819b0a1f2fb401b92ab0dbd106ea05841b183a3a6a20dc7450e9a22a40b780211ade20f40828243050e3a0476990a88753307c67d87711d35081e2178431005a334c74285bd040e1d1c0e889b1288211e43b28241013a4eda103c02d19a64f0c0978e850ae210bc218850f040e209c20d8ddb0e96315c40b88111026041478e8ed30d760ea430483a185aa0e846274609885e4f0c35b86bb0ff23a14226857105ba078430486e512960e0c4a6935907de0fac73a881518e51b96217857108621b9465e8c7322e218445748c87266e2c8c3a1868f0bd617a40638e0c8dcb22146478a5f116e286c3c087512901182635d87f91a8617743048c8f0c1a4d6468489a48c131b9465543a98156306c0cd81a11a86178405c80e306fa0ea41f5894b1b49106e413874903e618240558c1b0336106c3068021114e21b4960460d910a323c45b89bb0f521f0c500441b815607cc3a4882708ee269467d87c3183e22dc961888510da0082103c50f005a334c9e1812f0b7a3a142b8842f0862081c3a4877b03e64ee423b89af19f62fb43c987d90f2a027460d819b03424b0c16e860d01be1b7c639883d020a4b7467042078a1e00b466993c3025e16f47428571085e1d2c103841b1836066c0d082630d2e0b6440d879119f51a5e383888514be282469c8825135e1a5c4ac89768837570c120800d02c211dc0d58d3920c203544ab8a091d6623a44c18dd114bd081e3a5850f005a334c9e1812f0b7a3a143d482070156144c20d81ef05aa0b2c9b781ab01ca418441e86b7116e19d44428dd1104a31cc4ae88158c62260a20dcbed08360734627451385b2206c40a450f9d0a00b4669812f034e21c428982d9047e1e4c2874871834e06940cf802d19a64f0c0978e85085e209c3048749102e204c43895c301c6256c1d44871885e1ea445b88850e4e1fc465e4609904e1d2c0f9823f1b721ea44368eb70041144e0d385bd1d0a00b466985130e964ee40f9847717d9144e0d381a5033e16f4742842f005a334c9e1812f0e92106c165850f2b86090423b8d39103e258c071450f834a4b4c3d482070e4e1cb444292aa840f16f42b8842f0fe2)) (q (ReplayFast.packedGroup 6 0x3a142e283a11b7207340d4883d026a0344342c8b710ee0b7230dc61b025e010418883d1060e081c533802d03e24dbc2258105107a113476986b70d0a17144d88a1d10da2dc45b98443164227046478a5b129a1a3a436c9b10fe221b489d8a5a943b031c67249b190f6202452f486d8fe2297c44288811dfe40b23f8c94d14351a161e88307040e4dbc082812f00820c4441e86bb0d6e3b4c01681f1089611347d781f303c2186c53387d919a6173c218917115d21a140b087f1048207443a5826314520b84436912e8fe320f43d488b7145221ec44082631dfe4032342c44d03c245c45738ae9128a19d40f787d9001e570c00887a9116e21dc514888526d20b242ee95410bd21c9cace89bd18e62a04318894b1305186e097804114ce0c44103830707a21f640168cd30ae2161c2c6861b0c1207c47d785cf086225143424609825e01045338311040e0c1c1e887d9005a334c11f86090f52173c3f88eab21391a160f8936f0896041441e8e812b861aec5748c870f521a1445b954126d118265f6823f0f521dac304874b0f260b8ca0592ba8c13205441e8609116e337c1714815838e0964458461b80820c442c685870ae204bc5338207060e0f443ec802d19a6002c0b087f10862186c40a81ab0e4e2214436936f12c70954458486d820a20f474095e10d7622dc64387510f5a1d0a40ac161001a03946e480d1107a3a046b78a290d76321c0f981f1116e1d4422587ad0e861fe44d747f1825e01045338311040e0c1c1e887d9005a334c2e781a91f5e07c47b3461b8082299c4a1812f0f8602e400683110b1a161c1e88307040e186c00a808100ea27a45438a570d0a15849e7810d1fc5186e3e192870cb2195c5748c870bc2177430d47d980d202ac60d8be1149a4a1c7e487c30172196432b839f0bc217743ec858715d2321c30dcbbf26d2186c9d488b68fb33e547068911245e2a741f5815d19de369430986e320a6254a1e8c307040e01041888a67025e00b4669842f18ce157c2e785711d0a1f649b7811f039236e4a3683d08fb315c4633883d07a20e840d48f43021e07bcae18bed0ed61f64393912f0fe21d248e547d98f523ada1e8c0690156306c5f08a4d03461f0c39980b917a6196432b88b70bc222046614307808204bc1038021110a299c93a812f040e0084442802d19a602ac39688bf0f5208fc0f7906118024bb2103c20703e600b40f8844b060e07443a581ef039a003c13181b5025e205402087d90b8a11340f0831114ce0f4431380f910a237849e243d181721fe4188954522e225c441e80fb05020a2427d8c2e860f081c40a87d903e23ebc016844b03de07cc66983d10e9626c423c8307048201a4015836d032a02d407d85f518ae1de2183c02d040e07c42258cd31f5e07cc1e8874b136211e4097881500821f642e2831114ce1ea450e900d2a8e22fc170888502723f7c660830687a30f440978207102a01040f9831114ce00b4669874712c609043f894c51bc221b44288c570d221c7c51e86df104a196c1648c7287a3081c02081f11f5e00b42258cd307a2290423c486d9bc222921e8c86d025e081c02087d90b8a00b40f78cd307a200c4aa2800f06da098c0678241170e0b82436c12f040e205402087d90b8a07c47d7802d089607bc0f98cd30e9626c423c83d100625514007836d01a2033c4d7954705c120560f88faf005a112c0f781f30392143c6ed874b1bce3f8c4d8800f102700c48ec47d9840e07c47d7802d0896334c2e787d90392106a3ecc0410622299c0978a37027a1f643e18c95117e388c41c8881165a48ec07992848fb3204c40a80690fb120564098041062204bc10381f11f5e00b46698a37027a050c22581f314ce413c4d787f9102a22fc460888120ca39bc0798a86902b1ee43d68b2d10da2052409c12f00820c4410381f11f5e00b466985cf146e0b2c16a82d9089607cc53380f9032a01a44288c57135e1fe440987ad10d926be806924490db01a43d487b904822cb4239928500f23c32428c83d22ca2142103c9af040e21b409c8a37a98a0642103c12f135e010410385bf0b8a3a141888a67005a334caa38e5d015e36dc5f6486d825e26bc02082070b7e1714742802d19a60b7451b8cfb047e06d4239806910da034406e8b59041529364a28943015d21b616e8243198a33f4844886d299928de121812f135e01041888a67005a334c3d48a1d0e921d1c13187f1198a2fb40da860b118221b44d78041040e16fc2e28a67025e00b4669897101f239bc1bd4a1d8f5209a480680b9117e21ec44092c7192a20e48328b2d150e03cc91d49af840e3a1422680410b7e15c41888a67025e00b466981c90a1e36e467d80690f5240344a186570cb23e541c5899705a6095467e873b10d244f4072812b031e52c409e89af2b5229824d7cf9510f6220487c82eb0bca0d7453b831f162248da39dc6110e7617842ee895f110a052c69d86ee932f0b7460f82a087170b3c1e2420780820c440168cd307160b8c6af80d7040e158476589971fbe071c5f68cff14860a9a4cbc1832a6236e45f6823f0896072c715907092473f7c0bd81271fc5081e1c582e31abe035c12181390082299c097802d19a6081c13488850e921d1c41088171fbe3a5c3f88cc517da06d40178037124621b641e80fb05010e2e020812f005a) (q (ReplayFast.packedGroup 6 0x424194802d19a653240cd8041021220ec194802d19a6148c18383ab086210a451c8a3b131a263c1da83d187a230da1dac523107604142b790b31da60f0c35b846f05d620245f6861903c245c21d5c02d19a60104194810914da175a183c041021200b4669842f14da34d2084c329005a334c1da83070bae173c0848c6719c6234c0f8823e821301040cd8329060e1824423802d19a6175c2e783b5239e04142b7846f244211b45f68241113a07bc46981b1021204e40b682c91daa2c1c312902314490c1e1da804103360ca40168cd3086210bc21483070b960eac42381050a8642cc76990b11d020f0c85d82eb0c3245c42c68ceb2922011c5dc4619985e46cc14343ab9e560eaa183c429085e10c40168cd3076a473c0cd83290ba61864795955f060e30da30cc02d19a6174c4a280410ade11bc5f6824103c22bf43f543b58082066c03480ab01222f8452683b503e608b440288bb085e10a40d08fc9136a186477349b58082172c30c8963aabe3f8a45dc805076a07c40f080ab013a313c5f08091183601040cd8329194e319c89680d301a2150c4239389273e45c48be8d90900b0ed40f080ab013a313c5f08091183601040cd8329005a334c0d387290bae173c30488cb0a46211c8be82e11b2203748b88c5a876b02746278329005a334c17183b5034e232c2eb43b5805a0274627832905c63b946698e0519f60744225847b17c202ac0cd8041183622c406886c1149a329c15c86190851066e194802d19a60ed43978fff100a027460d81a1033622ec45882e301be3b94702885719f61dd436f48bb876a1cbc7ff8431128a01040108429085e20140348fc9250e02ac0f081f31bc608b42a190b1192e42ec43b917d219e2baa402c3b50e5e3ffc2188041004210a42178329005a334c8e78bc528f6140c2a190b1035642ec09c8ce919d61f640f081f105ae112c46b844d0fd62ba48be8b2e8fb31cbc0d58c4f239e2f1411f8bed1c0a2e3c01b8d5f10421b7a1dac021065200b466983b51bc61b045f6823f038e313c91e46c1813a258c60d43b580420ca4020802d107e140c1da80ab0f863ada281c11120c207bc0b38e50876b0ed40d48c4f002204e45f187c3065200b466985cf0a4631bc020883f00422bfc45b887710f2140c67181f117da08fca05876b2119140e3e1883f216628ec8589121165a41bc5cc804518890ed6020883f00420ca4218842f085225142a190b314722d3c85886c1035604e46278011076a140c70646c18042067c39687c3116e515c43b880510fe0b845968243188a03fc4da432980821b0419481a70b7a06943ec80210e5e1cb444288bb15711f66194842f0d82167402081a50b7a069c2188e850ae200b466987d910762ae4082854321763be491983c3147642c468482e71312323c623847895733a140168cd303924b4c3c8881705391f66194842f0d8216740208431128a06940d38e850ae200b466987310e52473c96e87d92abe4b4a3ecc105108e1864670949122e10ca6360802d19a63a141d0844d0b3a15c402087d9035203947cf8ab9108e2d343988729239e48844a187f90d6e1aec6a186790bba342468590f114b622446a7929d0652246a5a6c041005a334c74287d9074206a47cf859d0d822ae44238a6d026a3cc255cc0210e5e2f8c44288bb8f8622ea3ecc6c11d0a11342ce8571008201a40558be1149a3f243ec80210e5e22146478a5f219e26fc5068c8715e91f665268be100d2167402080ab1f921b040d18e850fb22ae430c8ffd11a24b4a55ccbe10b3a15c402080ab0d821f6439492dd149a01a47e48c1b0172068c048859b1d0a00b46698d350aae232c46888d317a650ec311831f15063c040808a37977e53823ecc59d008229b43ec8f308d8300b46698e8507421b0451b81b08d832ae40168cd31d0a0e84226859d0ae20104218842f0d8200844428c8f14be433c4df89c1190e4a7488a8e428d83251441d87d90356472476a86b713623e7c2a190b10d823be491983c31a161ea47c682eb110a2204a109174957300b46698e85074216740208ab9239e48840d8889d0b8a10c421788db11ba2514aaf8bc5102e1fac16e81e115fb45c430c4ab98b3a010403480ab17c229347e48a370b8a10bc8458a412abe18645e24a419dd2237a51bca4d17c201a42ce804101563f240168cd31d0a0e847ff8c67225a18669f888470a8636444de831f0c32246a1d0c16118360e82436cbe106f62fb411f861b8ed6182a304c02d19a6173c9a083d1984208dc183c1f11fd222c209ac1050082150c0168cd3026a175c7fa85711d0a11bc238844d060e1f6412087a90d7642ec45b8885110252d48ba4307808200b4669820721a1070e08285432bc228ec4ce8b5716ba2ae4542825303860a1a103c1050a8648cc85986b70d76350c85d8a3b0c1a1774347899d16922c7a09ac1050082150c016813503e2112c226812f078648cc85986b70d7642ec51d88fd004a1d744ce8b5716ba2c6c539824d16161a3c0ab8aff0be104d6020802d19a604d42e7856f08de2fb467d809d183622c413181cd94da49ca09ac1050082150c0168cd31d0a16fc226812f07861aec85d8a3b05ce23f44c4875d08f226740da8b57050e2ae4a3f412f94da01060168cd3025e01045338311040e0c1c1e887d90c362fb411f86090f52) (ReplayFast.packedGroup 6 0x15c43d4883b116e1adc35d887b110228741b4436d868e0104097859d005a334c7428559071607242b887a9001a02e412a8de9053a209c60f80e51be21adc16e86bb03e626b445b89b1110a22041b4c36913121d748ec8ae505ce2c7c74e83be86d31ea45198a0b0d1e2c7c57285dd0bd21fbc5a5892b269d0d1e06e812f008200b466981c300d20d1c2b88e850b3a15640e48cfb03e6378c16580fd05420a744d68827004e02e435d86b7031e26c40a5814306d20b9c01291d9150e26245928f1486d301a41df838307c61a3c58f89110bc217b40578b4b125e0d721a3c02d19a6070c09780dd068e07cc0f881ef1bc608942258c3726820da41e8800b04aa37a41da829d0ede0b5c06991d906da10d4663831311d623a41a4841d13021be499d43d1825e0374013800f1fc600ac1e843b584aa0a7406782e086d31d2c12c8ec9053a501c0678026868f00b466981c300d203740978cfb1d2e07240e5844b076a3b9489783bb001e095432380cf0272036c1b48c21031e03f41a380af0a031ce42804347825e03740168cd319f607242258e970776003c32381390396070c1da8ee500d201048978173031e03d407e88770de21bbc0678369017210d47fe86090e961fe453683471376296450590811f8a0c7449d9178868f04bc06e84351ffa01040168cd3068d182609780dd005a334c74b83bb001e33ec0e4844b0c8e05cc21a8ffd03860ed4067836904aa072c7728041185229b41a3c3471ff10eee0e1800d0c110da60168cd30b9e072422581cb025e03747f1800f051e2044323874b02e630a421a83691fdd0ed667d82e31abe40e4029828d051e3f8a097c0dd005a334c2ae83b50b9e10ac09783c503860eec3068cfb1d2e072c77282dfaaa60b7a306c1f303de258a1e2ce05171e1f547658259045226b2097c55d005a334c1da85cf0856037409783c50fde49cc04382590c1a07bc9a2460d84b235bc7658139183e063c07282a2878b0ed40168cd303860f1400681ef0c13014c265c87104b235ba1e2c02d19a60ed41dd81c30aba04bc2e7842b2ac601047f184cb001e0954179829d27e6357c1e28fdf0396112c9b989cf1fde0d1e1a388e91c8904be2ae802d19a60ed409785d2899700b466983b5077615747f181c326a63a5c015825903e607c43a5844b07a31dbc8ec43bb8226395481c823b03de0a2c6b743b58aba00b46698e8503920e2c1d58cfb132e09649398b8f0b3a010406e855d1d0a07241d5802d19a633ec5f68a4d071607346a587a900d215c412c825505a64034a1c86571f2a1cec09592d3104e3fb445b877b10f622141da9121269d0ed601285e506ba2cb418f8b150c5907360168cd319f601044cb8259039a2e3a1d5c1ef05964d0a1c5c2d507150e860a19432865303f44238b4f21660f0c91986bb0d6e42c485d802505fa2b0c58d8a73049a1a3c0a18cd4860f0a2435d90b11476118498741c3848208fc0e4819b83e2112a09ac18f1f92567a084c7491ec10376084810701ba0eac19481350082066c2a1802d19a60e8405590d1216608fc0f981f10896113493395c308de1fe413181610ba60b8453588771032229441f8307219e28ec908875307760df407180e502220f0c35d8bc3004a070a1d5c329026a066c0848107008200b4669843117c2173c120846f0add0e86084810701ba066c020854321660ca409a802d19a60eac120823f03e607c4225926708de1fe42e98a6b07420c1c04080750f6e1eac5dc43ab8212041c19481350082066c0168cd300d20e842e98f0b0add0e864a38109020e0374020819b0a8629ac41f90bb242228ec18387b70f5629dc1268b2f15de2d5c9899423099611fc8bc899c861f120c53040dd865204d408481070082066c2a1802d19a605b4214830f0b9e20fc2b7846f088a434467d824103de306c5f080b927120df406e8a29077a42ec51c88b705da1edc3d5843e8653066c02081090f521fb441f88b7008200b40cd8109020e04d466987a90fda49cc3fc83070852173c2b7844508da05b42a18877110a0b8c01081ef045a04141bd8bcb27110c1e41f8543147622dc442888100420f4408284612a99081e1298286826b066c0208109020e00b466985711d0a167422683ab076a04d460787ef107e081c3068020826b066c02083ab107e042418381ef005a334c74283a10b3a041c2e2813500424184442832903510ed60cd8041075620fc08481070a8631d21d5c109060e0b640168cd3020e01040cd854314d61fb43118a12860f3a1418381d1021200b466983ab0b8a0ed43f68ee520f50ed60208109020e066c2a183070b3a42ec0da883f076a00841e8c10522e90ed60cd8041107e0eac2e281091d0a0c1c23b8571005a334c44283290c1a38ea1d5c109020e01042ce8e85060e11bc0cd802d19a63fd4535883f026a00844429213065316740cd8041107e3a1422685710212041c2a1806901562f844a38c8f116e516418d8ca8860f00b46698e8507420424020819b17da33ec60d87a90fda49cc41f82630d09066e0168cd303363a140e48559060e36e460d810d1bf50c1e0f782cb1b920a720cdc109005a334c0cd830703e607c40f7844b1b92072414e825904aa306c9334307821200b466986c117da205489b419b805a334c1e8410982120c1c05587c303363d4c02043078082))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x52a4280d3e516f10d1e043836884a704bc020883f019e03740168cd3025201a4662825306d21672129c0dd025e042407c819b19c600b466980cf025233140348041107e173c1b48420833700b466980cf025204bc222859b03e23a5c74d800f0e8e014c89a4129847e570c0cd410981ba065403480cf005a334c12081b5025e010441f828901ba028c03c806d00d2033c0168cd3047e07c422595c30172244455d808703e626bc3fc8241036a04bc020883f0a5e094c14040a3825e01040948d4b014629ac41f88c101ba0d1c03481950252352c0518a6b068e02bc3d587b701ba04bc0848069008203cca47819286d322f40ca887b110203cc99c40a3868e04bc02080a31bd62e8a051c0dd0252352c2158109019e04bc0168cd306d2039407d85010146152c2e794cf0c42155c0f88e9b19f61d1c3ba940b10ee232c4eb86ee8a9710ac2b88e850b7e0fbc1808aec81470d1c0518cfd02523f7c66b87210d2a2de438c891f08010da6084834719fa02e403480dd019e04bc020854b0742063c09c814b19ae0ed42808d4306d21adc35d85710bc215b45438b4686d304a40168cd306d20b8a2b6c5dd1286342c40188990efa189c32b450181ba04240a58cd702720d1c67e8129019e1c8446b8b79178a18ec20043b5904e211cabc43478252033c0168cd3209e08fa094c0dd0212033c0978041005a334c2a180f9025208fc12081e103e607c40da844b2b86074405c874b0ff20ed42a58ac5068e052c1e190b1031e0e8400b8a8722fa1d0a1dac0dd025e03e4ad28040868f00b466980cf0252090411f81f1089607440f980dd025e03e42a58ac51dca29ac46c88dd0e6a2f12094c0dd080a04ba084c0cf025e0374020802d19a6167421285cf021215bc237840504810426212859d019e00b466994cf03e229ec30c823e819f01043d4812f076a033c02080dd0f5204bc0438ba316b2033c06e8087068e1ea40978b8f0faa140409c8d55178a04240c18fdf0e421a4409486df0bb641ba084c0dd025e033c0438501027235545c78109005a334c2ce84211e1e05cc0bc85cf001e39dc67181f117da00dc2b645019c0a00b466985010b3a108417185cf03e2338a280cb8f0ff2033c06e8087068e251402087a9025e060c28080fb108e1aec6aa85e1028604f45438bbf164a1adc7e4868f29c243ba280c6891a35060e0a58cc08213033c06e8087068e251402087a9025e08b466381830a0204247028b8f0faa0b8c3fc85710b36274c32b86590c22189c68d814b07be0fc418c8a228c4f03ec4238d551a8617842ee92851a16180e3c28b2c821320fc0849403239514063d481392a6233fc81a8d5517461f543014183819e0374663822d00821ea4097802d19a616742108f0f0b9e060c09c8501206a15b45d18b8e8adb033c06e8087068e04bc0848e0511a6233c6af882107ef355436f41838b3a00b466984210b9e3c3c09782e31b0e15b2067c02d19a6033c0c1842507ee533c53d8f270c3333f4303c1730736104a1fbc0cf005a334c0c184250b9e01043d4812f0ade2e8c7028b8f1b8608b467e869901ae357a0c1c7a9025e01040c183b597461faa0c1c0410f5204bc5d1818286d307c4a674183868e250c067804101ba1ea4097802d19a638145c787e106d2060c2258627089a150c07c90b307860f041d0838b0651060e22281f11abe0b8c131953103060fdc5f643698fc204bc0168cd306d20ed4215904f17da182c1bd43b5971e1fe41a38943008203743d4812f0a8603e41e183c1216648cc85883a107160bdc194438b80f6009432c4329977e48bc56489c105fa23ec4f140cf80820d1c06e87a9025e3a142ce844d019e150c07c83c305ce2e8c3f594b106523f1c2e2802d19a60dec1b4cb8f1c0a33f40ba8698819f166c7428347008200b46698ce31a9610ac1808a6d1c0a2e3c3038cfd0d320364067820a868f1ea40978bdf008107360739190825f0374020802d19a604bc1a387a906d207341c5883b0c3249cc12c868503e208a42258c371d920a741da85d3026227d44094685984a3b2a30cca6d116e174c4408fd487170da41a383c50c1207c461b436d804a186217ac757233507361a383691bc618243d48e5306da308401681cd08960d1c1b48de30c1204bc06e804119a60e2c2eb82f50df605fc0ba828d086a189667e8bec85eb140409c8609110a1bbc33a82f504b20954146900d17da1ce485c42f58272182444286ef0cea14046af829f0f261dac17a450199fe3d9a17ac7a9116e20dc09c86ef0de2148c70c829f038e08cc17a85010fdd0bd623d82f5001e41c402e8179136610d4474882285eb04e405c8173086a33a417a8b1f2bce0ef41f682e712410bd62218ae5231a0bd430cc0f5078518267028ecb171d0e2e1b68c21005a07342258de306d20d1c06e804119a629b43f792730fce27c412c8ecb20e21bec40c8df10a010db601681cd0896378c1b4834701ba010466985cf0ba60f14536927313e209644298fef1ade1bec151805d24b20ff20e6cde306d20d1c020802d19a615640e48db90ba60f1453681cd19fe45ca1b4c12f01ba00b46698e850b3a15640e4838b06da0da46f18db9039a33f421a8ffc86d30d1c742855903920f4402087a9107622dc442836887a32e3c3ea825913590da609780dd01fa0d1c020859d1d0a) (ReplayFast.packedGroup 6 0x4c48288dc528521d3c131cae518a5066e9d68400826f01b497b4135917e230444188370e862cb4823807900da4ef48748a86819f033c3a480a3005a22246c1802d0146222408584eb0ac2299c09a85d2819f13ac3a4802d10a6033c2b08a670ba6042c2cc8e610392269422e8926819f00b405184eb0e92042c44480cf026b166473081c91d7630c2067c02d0146222427587471d76033c2e985591d8a303a067c4eb0e9200b40678445039230c2067c02d021613acab180a3019e214c09b85cb03360a8c153825d104220740e3800f1a2e38f411f813500b2014c602871c8337042c0728df1033606540c88069010e38f40a480630d4e1c7c2fb866a833737c4072810b032a06440438149202504de27580cf0e8e4d0409b84a329dd04de2e7819b0a464d04224802d0216558c051888910a61fe43a38137048208fc0e381e1208a003c05c8263026a01e4036891115760b7c0c482c5057e162412842df878206441be94e484c734b406c84148337045414b823a826f01a408581351ada105209ac8890ff222fc0c9904720a2052441b93ad0d222cb445587ab0e3d033e01680a310a613ac3fc8e6b01ca4b4c0858889084a3eccab88e612682033c06e8069015e22fc3db87ab0213411c59640cf94f627c462c822d06f1028e016810b019e00b40518e6b055603947d98135119e4b4c730926d021104d601680a31cd60aac7d98a69084a402407284e701ba01a467e81090b323984820907710be03f43fb4109805a028c73582ab084a033c07284e72682558c53d80fd0326052409b40dd884a139c5be8e61287e4d02067c02d014639ac15580af02165182051c0a3005a042c0678a6914d6251406e8149112e420c0c98191108a473403c806d0182001c58895ad14162024ab790812ad255aa06ec02d0146042c06787eb0e4a0374a9b80690132331405281770212555c0ca855d084239541cd943d04164b2c462955f061a18bc097c6a70e350426392885f1be21a54a7485f50dbd0376051802d019e29a453582ab128a042c3f5819500d201e4036819102764ef40038bbf166e2b3c06e94f727ca18bc31985431d02496c1e190b1249a0d5c0da83550d7a22544df8fdb051103765398b03177e211c18386bb29c212cc4e089e52a8228b4ac040cf805a028c0858f0f019e0aac06e8109172606541fa90688213420c01640dd805a033c15580a30c7255dc65c40cf8146033c395885f1f49033e01680a302163b8c0a48f0f01fa0642051c02d0216021c05180cf1d7a3c3a067c02d0216028c66081490272251c06780872aae065421080e52ae2233c06e84a90b86334c1af83191a090376067802d021655c442795631cc216540e4927b0482331c13540a3805a330409d81410292251c067810b010e55cc7e38c4914d2065407a8a73177e2c0c94380a309662ba42968a0f146a443c4ef40a3a0320d7c1b0924b19860bb405140cf805a0aac84440b59eaa0d72051c5f30ca901069d68fac805b042406e80a3019e04bc020802d19a6066c05a8069010e01e4036823f0482473c09481f1001602e42258a87177e113491081d1164a1fe444e826305be03ec42386b70d760d1c09c8fdf19d604d42c38ae8868f176c33a82e10ae204d4392868f0e32252c1a2cd29130504d6423814b0cf20fc46758da529c2389205ac1090146033c09780dd005a334c09a874903e6473c4508e97068a02d4663805323950d161a2802d021204d466991cf033603743958cc5032604e40a5869523450d160978d3101b904d60cd810901ba028c067812f068e04d40f881ef1a620d121d4cb250d1d0d161a28bc511b2235c535872b0e42274c0a583df0c8224a4a79818e85bf1cac77a4135819e03741a380a3005a334c74b823f05be033c0168cd319f6042406e8347033604bc2b88e85089a074423784730e960ea42e28135031e0fbc07280f915d904d6051810914d62514067802d19a633ec0da823f01ba04bc020813902960b741da824304c6205c66288d70e4203ec35d82870bc214bc09a43a991b22f1440b82dd027235521a3c109019e00b46698ee5068e529c742434781ba066c0848cd702963b9405180cf025e00b466983a919f63a5c11f83470eea1dc481c80532a62036c06b80b507ee382446f80fb19e50ea606e819b0212335c0a5850110ee0104051812f005a334c0f081f103de112c671844d0ba629ac4628d551cee45c40c786ef0de2433c07380f30cea2b9c1fb8c450c2e43821a3c0dd0336042466b814b1dca227405180cf025e00b46698cfb047e35bc1a383a90eea09a466380d101be0fdc70480fb28dd0fde46583f68337042405180cf025e00b4669859d0336155c0348cc5013214041cd817308423c3c12985cf18b6104c0f888331dca335c465834119f61dd47684557847e473c09481f102e6112c9108263113a0b820cdc59d01ba028c0168cd3010e066c28082528a9705145dc450181ba2d64097434799f60b8c0e88ee484a71084579419b8146033c06e802d19a607c40cd8cc7047d042605180cf025e0374020802d19a620fc08480f904a6152c2808cc7047e07c467185cf068e1082280c253025e037408480fb01f20104005840f0e3e3f7c85588770a01152e12980dd025e042407d80f9008220fc05180cf005a334c742859d068e103c005871f1fbe)) (q (ReplayFast.packedGroup 6 0x156c7d78e4d283242847b381a8816f02dc016425f9ec6418211ac283046902de444802d014602da11ac02d0146506c2148a691112097c53180a3046a2f8421481a1005a1584ac185ce846b00b4051941b14d2222421481a103ea08d42e785711cc2166422682830156097c7c481a9036203943939059023e07246dc810d1b920904a9a81e1007a1ea43fc88550542090c64794fd14be22dc16389c1106a053c3a18a87190e0bac27e83c28507028ca0d8a690c7a00b211ac02d0146506c53488890852158453180b704bd06860518cd309ce13440d0809d1836024411a84290b2a261c1d28283082508d605181a1183602e401681f509ce02ac4a4806919a613d4254935106c20b9c7a741a1846a334c27a802d034229a40f48f0f112e16440ac83ef0dde297c4a780cd10121fc41ca8adf16ed06860168889034208d4531897084bf1cb47c142358342139c01680a303ea08d412f856f111241445318839117e09ec3d6872d0ada3e0a12fc4e7005a028c0fa894519a6153c27a84a914d23eac72d941b112e05642c883ef296e297c1c08a0926a234e43269276846b06844138cd309ea139c01680a303ea41445348bf710ba506c3bd81050b223a040f48159296e4b7411a8897237908d64de89c115d22c5c5c4862a83d3028c3948fca834300b405181a110c2376c44493cf0f5207a46e4829903ee08e20f4c02d0342218405181f509ce07a444493cf0f7209ec3d48ddb0ef621a4669854f09ea12a411a84290b821644783825f0272056426ec7270355097e1f7837d0a42090c14792b7058d08d660981a9027252dc37786770cf229dc5728b1116e2286c52f8a592b5a163c4de804500a223da0f4c4e7005a028c0d08cd30a9e1374217811f035204e411a81e92596261c1be960e846b028c217851714863ef20d0ccd30a9e137427380a3005a097c2ab950d0342173411a811f04160a9c01a92ca846b00b40d08a6904be155c0518cd30a2e173427381f50a9e13d425482350b16048211ac0a3005a0a9c0d481c7039608d4113898720aa1d2c4568f768b1754344a28889048603946e48119051600f42c5898708260c64030835b04720ba417687a9201a22dc4f59019106a20a487e458b928a22242c8911f29fa270428f83ef058e0e040f081eb26a208e4557900d0102001a28fc14d235e44a41ad41a199a6155c28f85170a9e137427384a9005a028c0fa8fbd1a722624480894513a226dc15387691b9206940d089eb00c644ac46f455799a6153c01680a303ea162c2e185190aad162e0518cd30a9e0a8c1508235005a162c51e8fbd283606942c88f0711bd162e0518cd30a9e0a8c07293e309ea139c254802d03ea155c2908a6906fa25141df8bcd07820ba42a38af91692110c4e089e913ca1ee44cf425f99a6153c27a84e7005a028c0fa8a2104be0a8c9f180e50aae29a42e188890a420df41df83c105d2151c57c84430b1e4eca0d0c0a3054e068411c456f814600b40fa8431085210bc280827b0f721eb42b68105107a298c769916310fa2cbc5728743163e509474086b70d1e2ba41c1831b0b160faa2b6c021110e056445e882d15ca29dc37786f1163e2c4492e95e72b9e18aa2abcd3912023e9a280d4051e0a0082275ccff0cd511761c183ee87eb18c433841379cc21742067c191032a01e49de40a3805a028c06782ab1cd604dc0c88195028204ec03c8a8707ea50a483243f5805a033c15580a31cd606440ca8079277a04dc118d429117a230443e91b0826f04dc53384eb005a028c06782ab1cd6420c0ca90511b8a01a4043883d0f52090438f8a0483f3050409d8bbe826f028c067883f20a200b2067c02d0216033c09b927309d6028c01681f91f66109406e8a6700d202bc44482312ac6173c29188bf0f6e1eac70c810883f308c40fc813709d6033c01680a32ac60b7c07480f507ea1d2c3bd83f7a0a220dc88a882b150e2cb4036904687eb07e409b84eb2ac603f416f80e5019e49cc0168745039621949f58cfb18623d3414f84a1198e543406b85f5083a1de4480895512e90b7e2b08a670ba507e601682df019e04dc93984eb032a06440348e3d010e04e40a493eb2a4209043a581c90c5e07e43cf8e61186e174caab830d8e3e2de216fc13709d608c4ab1423b905222f209bc0a3005a033c085823b1b8a1ea409b8deb01b904de09b8dc50f861ea4828874f104e50a408582df061a1c7c1fa8e99068e4eb43388f5d11550fd638f862f0c661d2c54985f5198a0d5634a86de826f37143e18136868f1c7c7ec800f02fa580a186d1ed108a1ff43a142df9b8a1f0c3d480e528ca37c46d88099061908ee11d802d0216028cab184e720a23714413874f2ae2039472a812b032200f4a2393c902762a1a11dc02d021608c673081c90ab21374051802d20a2371441387a9026b4b4c6f4823a819f028c01687490216033c730859909ba072461887a91b89033e016810b0146033c3fc823119a6558c8288dc528521d3c3e1874315ca2cb459e813514da212409bc0fd28c904d6ab185d31f66158409a93bd032604dc0c84231805a028c444810b019e153412f82df14da3c3c8288d83104e0a8c150956d0ba641240728df1046208d46d8830d8c661c7c3384135826a1ee45968079208d0b7e12f810b0ff2215451082a305421484069802f0732) (ReplayFast.packedGroup 6 0x8d437486570caa19dc3d88be6846b055442386e30c264c545f386b0837f1bc437786170c2619dc5f38ce10cb204043de8b32826b3dfc88d810f1835013e046802d112e164452f802d014607d40468897006a46f44e089bd0b22282c507802f016e056437886ef026a00d4506802d014607d4505808d112e46f46d489bd0b2253f401780b717c2139c2178b1911ce1d0c49b804f0c56178cac288fe826b2a2456f80dd07e6014419740dd819a0e52027c02d011a05642c88897009e0b1205bc1590b22225c5fe83f1063e0c6c1f786f10dde433ca7e8a5f129a03341ca8ad91626110c4888b4b0c560bbc2f39026805f02340168897006a028c0fa802f0b2205648de8f5f137e26f44e083ef07e233a437886ef14be3e544048d8f01ba02dc1418ced0a7e1ab46d040dd86320e0401a802d014607d4273843117c20dc419790f705ce2b3c58e8b2b2bce17b4813402f811a00d401680a303ea10a406e81bf1efe039411a813509ce2f840d88169130e00c40179600846b028c2148f7f225a05a46e4413599da225c2a18847217642c477c83c30d76433414c82eb0be22c2c1ab40dd814610a401a808d005a225c0fa80dd026a12a466984f5046a29b48558f6e846b251444b87310e5e406492582351a160a642c7853f190e4a743a1882f0cee1bbc157880e826b023401a802d014607d406e842904de29b446988cb0e622344397823504f60a6429185cf1cc2072409a4299912e0a6453094fd1a1627041934299912e16242c782990e7a0c9e4208d908533251414c882f064e296451a89bf1b190c9e5158a5313ca278c25f87b125390a664a28a392422364450690f10f62406400a865684f708d444b85430c4604148fa90bb21621aec50790cd1a7e17842c7815504cd09be0468035005a028c0fa80dd0852225c7b785d70a8642ac2b890b10e621cbc11a8d0a81bb028c2148035005a139c5f080dd1f661b8475885d71b8e09ba06ec0a317c2139c01a808d005a07d453688d30e621cbc06e823f12860414423854303c245f45c48ce11b2218544de832d1235023601a802d014600840468be104f63f5caad872884f7028c0468be10862139c016859104f63d6c0d8813920aa0fc4018931a811b028c046827b0e09023601680a303ea00d4010827b05321644a7e8bfd011a0c9c413883b108220bc5968b15046a342c4378877029a235c5f38c450f52020432942358bbe48fa046c0210b2253f4055808d046a472444482c7223e33b452f89c125390c9e2c8894517fa53f4193888f071e28cc51d934f14a214fc3de89e509664a721c7c98b131a2cb4437814d17ce311408186ba864f16444a28bfd29fa46f48678a5f137a27046c8853f05062b9c94e814d162a31143de85e5172909ee0518021006a00b4393872904f6222482e4299814605c42148021006a3dfc89680e523ea150c4238a0f141a0f049e586b6811b00844a280ab0b2208d40d591c919da3b541418153029a02341f583bf063646ba046cced01560f8c14c8007245e2a340468fc885331fac175835d06b60f0c00c84a90a8648fc12082991a250a0e1f783f119d6117418e8f55245e17b491f4235928a04e482a83ef07e21174674801107020c741938007151a02320d0c945034106fe05184291f05068644b859102b24b748de90cf29fa297c7af83ef19d626f45068d8f070202dc3798d1514f255bc2f7923e816f0e048d795e721022c7c2218ae50a7e12fc0df8462806b00b405181f5046a00d405b842f034207a60ac88970b222ff41f8831f07de117467486ef29fa297c1c088090309068601a802d014607d405b8235085e164401081e9111246f45fe89bf137a297c0d082c7165a0a0c0a68ce485070a0c622894f02063f0a163c7b9106a22da141c18506fe13f41e083eb077a040c8db41a1814602dc11a802d03d200842b785610342517c82a88890b2220a44d888b70d6e09ec07280ab09b906164a28a1b16e224445a58ae5132217bc82b40b7806a00b411a85910342028c0fa80b71d1629a44a2888917fa46f4a7e89bd13820614010903704f622dc41a8829165a2c545ca85df17ce2a040a6838f07dd06162c8888914be05641f786ef019a141c4d887f116e22dd45588abf03d6094416340b7846a068401680a3016e06142ec8a69111222fc45e87a904f620f4055802102b2475a0c2c0b7006a00b411a85910342028c0fa85bf0ab6157c7d7941908f60a0c4a4818500d20f6c0f4889702b24a1c67486ef14be321c4048b770fe10f6e01680a304f614020c2c02d0146068411a80b71f5e16fc2ad9419047e39347b387a90012002c0d981a9030a14043944283815639347b38009001606a40c28c12816f00d411a81a1005a028c0fa8fbd0b9e29a42af8889117e298c13d87b90f5a15b201ac1a1014610c401a8fbd148a173a01ac283016e028c5f08431046a068401680350ac240dc45683db047e403426885ab09364712268c8552bba145c28c82a3104a1a8409043db806a15840d080a3005a517c2188e8b050602dc5f08235093a16ac1bd84470a2e0f6c13691c511d237921edca4327c500d611a802d050602dc0518be108620684436849d0b56111c1bd8035228601848e24035806a182c3a28905040a09b402d83db03510a0e0518be1086208d40d0802d14d207a42ec85d71d16))) (q (q (ReplayFast.packedGroup 6 0x3d4c3fd8787106a3aac1268b2f0e862d5c55b89c1043a06d423082a717422ba4072837f1799151e7da802c806710c405687270066151a2e3c1b72b61162e2518925069500ce393803300623d6a019c009015a10c43938c131fae00cc2c2d2170c6219b22b7c42f0aad15b64ad820a89cf02b4182837a81ab26ec51989891401023604688771b063a3c44f82350fd21dbc3b6866913fa51e4632408d90ee03542a1808d1b0629aa046ced510ee29b477c808d19ad03560168a69115e299a069cc130e4e05c40d8902f01a603542cc8413092a175a06acc130e4e05c40d8902f01a6035404a84e71a42528438b44e798261c9c0b881b1205e034c04a88770aae1c2c3538e370826139c44d8e8f174e17ea273c4e70059155e60987271e82046c8178547a0aa06c2280c7271722237446d84c9128a30d43e88ba717ee1fe42a192331f19139e6c188af1979137603480890e4e06ac06884dd1042257c31784d089bb31cc8d184d18c66080a259c3f109fe0fb2196c7af0f7601c403e8b330dde0544622823b16590bbe1778b2d165e2c2419686792bc64c4a196c6b70d62040c38142ef8cee578437786b10176040c0ab88f51ea106fe016812117c61cb40df88271fda22dc3d487c703ea313c0d5902f012a095410085710b7a17042e28c8f053a26ec4be8a008403313c6bf81ff116107d639680a10bf206ac335813921a506fe3968121034606ac09c8c4f0dde17e44eb41a397c604840168069205e02848028255036a25f415185c70b7a156461b85cb116207740f084a50ed6280426487c7043d028e01680a302b216447df8159110e16441f78dc5117a1eec0d182c2834f254437741a39002312a09ac431026a02b40d080a3005a221c7cc8d8309d2299c74541a182421cb40d941358146221c5c5802c814700b405181a3085e06fc09a81a3034e10bc05181a100d2056401684b3128a24bc49d8235112e1644675955f10de46f43bd8b651391068e05181a1026a01a401681a3205e1cc405092310172043406b80d903ea0804151829d10b60774223844508d216ac9a04201805a08042648667063a42445434201986e29ac76d87e909a63b0a051c1a1026a01a40ac802d0862024c04f8c33015a372444b80a3017210c4016855d053213743e48f350de21cbc30b8a870bc241ba0d0c13502b200b426881a10126027c6198dc9112e1644100855d05de13741968f3489bb035c06c82a3053a082c42d838f86020772100c135034202b426880931b9230cc04f802d01470e3c0d780db0146217c36f90870e1d06862688135034640bc39880a12462043406b80d903ea080442f8235054606842b0420189a204d40d180a1205e0434398923101ae03640fa80b900d213720fac55d25960a74239820a834704d40168cc909ce068c0fa855d0a02080478b85d5157a124c42784f3088e11a4aba45018aba29ac78b851509be082c01592ca89cf04d40168cc91dda06bc0fa811e89a304d40d3842f086201a40ac81f5205e02e426884dd82b212fc016859119d64b7422e83f107de46bc18f88e712765544570922f289e2bdc08185ed0a8e23fc51886ba89a312fc016885f0b2233ac22e83f1063e239c49d929b099208d65359332826b056401681350e5e1cc411a8431085e02244a3889307b612cc3a187bf1f2112ce25f83f3096612c464344bf8b0a2f1a259c36106be0bb4175831b1c1a161464343f3897a3f021edc677111a1bba11ac1350e6200b411a81bf071f1cc4397802d0147028c2748a6b12f23a2a051c89702b253540514235826a05642ae811f0352428411a88970b220bbc196c8d1064f37cc15142ef8aba00b478b85d51762136c55e851710b6077414e429989d229ac2ec4235a142047c2ae823514d63c5c28a84df259508d608f855d005a080478b85d5157a124c42784f3088e11a414e80d704d5080605b8a68826b04d4217811f036504d609a8201046a039409081f502b200b414c8a691daa33b42c8828285332514264815904de236c46f8fa310ee2e9caef87f91f1a07a213dc2ed1ea908d609a802d037e04d411a8201128a0564016827b14d2068444b85911ebe46f45fe89bd19d20fbc3788283070255bc03e928684f700b413788db11be2e9c3ee881d05460a7c2ac81dc84df557c3e8953d11b908d608c90a103550806535813503ea1fa446f88dd2abe1e6c5f941f5805a06fe2c88947011205646748ceb25ba0fc41f7845d07024a6c25e8f55245e2ba42f38abf0cb20844a8d4135886206c40d98dc900ba080421881b31b9200f42c8889702b204d48de89bf137a27041f88f57296d04d621881b31b9200f4090811f005a028e3e48591112e05648de83f1137a27041978acf19d211743778a5f16622cac57186770fe2130449e408d8b2246f452f89bd1382282c5408ced15cd013e44390aa806b36344f59139002a321c32c85dd0e8500be00f8a86805b00d401680a303ea00bc217804f1e1e29b409a872f005a028c0fa8035005e013c7878a6d085e04d4398894311a2023444b81bf046a03947a1811f007a211c5418ce10c2a53f48be82b5296d08d6051842f006a00b40fa95710352211c09c89870de21bbc00886170c2619ec33b8b3317ce33844c687bd216209dc3b141bf805a225c01a80a303ea01a460d81a3017255c442381bf02aa) (ReplayFast.packedGroup 6 0x3014353871f1d461c5a154c2a9206a1c7c33441378842299c719855f026d162e0418421107625ccad78c7720a2044e6f6900280a71f1c3d488e9120a25b4480896f1406014c24f84a51b0621dc44493a680a701943d487c7140627543ce87a50226014c34b8d828227338c0589257005240ec23c844a81c31e84334406580ca03843e287a90226162c692839b09ce10ac30c8373060239842e8841302e6563c2e74619a9ba0cdc2a38fac8b17139c215837b06f20c0c18294dd066e0cd439b86710ce619143a2860e89cf10ac27380ad06f60de41808303066e39844c3958d11dd01963d487c501c210ac3298303060a186434480ad06f22494251858b13aa01943a292b90cde183c39646898c32038432983010226221421585d11b061a24a6183788c330384329830506021ea43e387c5022610ac5258a0314ce26e43a287730c320de4a16866e8d1301a468846538f8e1f1407081130856407c30cc0691a2202b2089c0e10856044c1bd83d901c210ac3e2811306f60c042b783790bda042c79745fb8e3e355a2f6c30506060c0473086a7193210248f045d181c210ac3e387a914ce157c2e885ed02163982089c0e108561f1c08982e594ce157c2ec41138f521f1c3e280e10ade349404d80a7022610ac2fd839b02ee32641b994dd066e29ec671820b01a218642ce90032b5e240450182e513a9186607087c50f8e15bc69280a70f52026c85681128bf71f143e3810b1fbe17ec9f2871f1d4e0c322fdc83f1b0603ec43d8512874f10ac2b88e850602082c1b9837d06320faa089c42b0aba044c1d2810b04aa173c14e8e8512fa368c2c58a02874b044c2ae842b073605dc64c820a81c31f143e387bb0f5e1ea42fd8619084a194c1d380691a4a2d6405c83a506e61a6434486a102ee19a448586a701c23482344c0690d710e963e283a71a4a02e43d487c70bf61864329806916b2026c3dd87af066e29ec3448699074a1ae632f862f0cba1ae234ec1150d391af607280fd0d391ae60ca8ebd01ca1a7634a8fed0dbd1a660ca81930cfa03d42a543a594f60cdc329842502ee1a641d288ef0d4e1a7438b86a19d7a1c7a1d2c1771352241c2258e610cd20e9437c84188d131f143e387a9140626ec64f939913aa1e84344869982ee3af4186469791121674171447391d611ca344c193191e04e40a4923488e71a9c0bb869d0e390e9e3d487c70f8a17ec30c842506f60de419b8a7b066a0e9c50189d50e8a1e84338866f121600e4136860f001e11cc236871f0d9e103c6f443a79cc611d44848039089639844dc88ef0cde1d141d386450d4e1bdc20c4653884a02b4019837b06f20cdc53d83350ca6398c23a8909007226e4872866e8ca7280c4ea87450f4219c4337942f0e5918662fd86530c321f143dd87af0cfa2cb432084310d0b151c5f1467d90f220ac45e46538bf61f143dd87af00661904596864d90564592320c63901d203d431ed285188a01ac0c94639832a064403b92848c4f2404310c9b911de1dcc31046198bf61f1430c46218e3e2d4c34986330cf9182e3dd87af0c163d2c59646198216222401990ab0269182e74f90472a3203a4a7d45fb8f8e1ea4833904b0862042c833904b0862299c7198e852826214434b8a671c6649922f7d46b1fbd17b6719855f1d0a17422a3c8851b0509ee1f9836104f60d7a28fc13f19c220bc5f345019dce4c9c3e8955e892305140c7428380de4a22069c57d097648ec573408d8ade00cc0168215004204144238543011a034c6a988b926560f0485891f52796253c35c83970ece2c2c56e40d3811a08540109059085200cc0108a6b01a62e42046c0212ab615bc01982150a8642cc0168021108e3e742488bbf02a604146768ed30e4e16441418a6b011a1402248c215006615bc010802d0a8604141e182ed24662f247698ced15d2271424842158042085423185472ab6147a2f2c10301e22efa2e0c7bb0f5e2cba28fc21508c6151c28f9037004215bc21485611112447c45f89bb0f52531c82888271d66268c63c45478a3e0854231856f0e4e00b40b78547197a504c2698b8104ae0b846bf912f012a18cca4e4547a06205bc28f9037042a118c01087271076170404a8633035603942f287a90a8d179635b88b70cea3d622e0c021107600b46e4800f04aa17042f288b68b8309546e4802102de00b42e085e590ee28a4960859b0b7a080c12782a28b831ea42f285710b7a17047428a61053a26ec99745e5805a35bc6bf84a509a6292a28fd037042a118c01085c50b96299c41d905102de40c428f88b70f52151c6e4800f04aa36cc151829d0ee244ba2a3c7270042025431981ab0cd603946fc451fa06205bc393802110ee1794514446394d63b8a10ac0210ade40dc2148033005a13244a2854722ee17b42c885fb0a3e04e467483f107de33ac141831d070246bc9439139131e14fc10a84628a3f16444a280210e4e06ac2f780e51b9252546768ed5007a1ea414189e91382147a2fdc591128a01a4817836106be3f2484880b905da0c748d78e0d219e0ac494f45ef974e1c9c0d595671b92557c3198d130cd60bb42ed90268bdb40dc77185c50e4e00840b78cd720624e7c2f2cdb304b2003c319895e8a8f15bc01990370a8e10a22f1c5872be9151e0108547128a00b43e384c913d227ac45f85ff1182)) (q (ReplayFast.packedGroup 6 0x19a2020c261049e06043e3805309d2042404180410b1642b45c083990842044c200840f12fd0986127818112e1093e3e3805309d204249d28040837f2c2c59785c70be106063e3805309d204240418d31008104260208181081e06fc4b88041107a414408441bf83021f1c02984e90212221c0208b8109ea1eec3d7905120ca20b42e08b2d037e03b407f82731ac631140aa82be837f2dd47408c8706ae079452f82c1143609d486541818212010482c8020821301043e380531702134c26f84e909521f143dd87af1d0a04242b7802102de20f40828a6310ee21ec5149101049a090c14086bb09ba2c0c0db870282131f1c029804109a604242078fae82131f1c02984df1d0a01045c084d3081e299c1888bfb085e042428d8e13001a05846bf4109808222143e3805309be2e042078a6717f6298c74284d30f8a1ea40c081bf0212148451f8a212c3e30a43a541bf8e5a0994130902f250106065da88bc80831f1c0298b8109a61f1461b80410b9a299c2e18181042a06fc172825717c6093c9b985ac85cb1f143e3805309a62e0461b80410b9a299c0c082151dbe06fe44281bf0546096c8178d83034106fe6c181208303014c02087c714ce134c61b8b8109d2020c1728257037e1f1c0298b810082299c172825709d2020c2698c37065a1f1c02984e90106170c26984df0ee210f2020c7c700a6134c61b8b8109be13a40208e8504ae060404182ef083a0a7421ec1dd001237b46bf441d8f8e014c274818107ef020c86d42ef85de1f1c02984e90302020c0208b8104ae134c61b8771065b436c14e42ef8f8e014c2748181010601045c0825709a630dc0dfd0db054506063e38efb0f8a085402984df00823a1476d842f1702095c2698c3709d212a43dd87af1452042475a8827037e0cb417741098e8a1d1c45485ac80831f143e38041042a028c77d40418f8e014c27487c50f52020c63182e500823014084896b0e3e25944778631030219c2084c7c700a6042427441f59d7a21a2020c2e50f8e014c26f8c631cc213a40418b81084207d4602804085cb1f1c02984df18c6398427480831702556c60282e50842066c0fa42e58f8e014c27480830f5e065407480f507ed07d61cc8ded083104be48a905e81c31ba437880c70d190196060868c80a701943e287c70f52014c070812f14ce38cc3f18a4b181e3a14a0993a51ce2332c5d7844b094a273c0fa912f13dd07d616d8c4f02ce067c172412f825e103c097805301c201943e2888503ea151c0df41f58f761ebc04191f10d3104be02980e100ca1f143e387a9025e008438f808316b207d40728253032604e41fa91a318e61c647f6863111550fd665186910d263a8c058c0210c5e18c4319865d1fda1d2c47780b112020a96014877884a71c7c89785f510ca2d4c37f86de83eb014c032812f026f38d4010412f8f8a1eec3d7883b021208542a18a63020a0a1435d8807221a1d9a084c0831d7903860848053026e01943e287af0f5222240708547081e414488a91ed085204840fa40e181c2042409b805300ca1f143e387a9011a555c129808316b21c7c0978a03054a18bc338866923be0aa42fb86a71b9a23ba152c71f1fda0fd43198df1243e240435388ef0c421a4c238847713561c6470082a4825f1c7c0978fed13aa112424f84a307ea18cc6f8921f087a23ac481869d0dbe0eb4380841c887b1a9c477895b08390fd638f8b530ce219a43a591df055217dc3538e66825f1c7c3ce87a10ce219a48ef82a90bee04ba070c10900a604dc03287c50f8e1ea45258c0f087a020c5ac8c052ab61c7c070844513521a9c12989d511de1e743d08dee84a71f14aad871f0f52094c1fa40e18e3e123c07089b90e8a2d4c31889d481c323a448380e113a9123e4e689cf1fda189a21ec08d081e3bea084c13700a61f143e387a914ce38cc3f193651496398408493c085cb1914a3541098f8e019404181090e96272c4778ebd12c9042604187bb0f5e1fe408441378f521f1c029813714ce4f6209bc7c50c16023402780a280a7014c3e287c7026e042c217856f0146103c17241378f521f1c247843d00a601943e281370b171eec3d78083215621ec40f448f94ce38cc2af9264887b019402987bb0f5e1f1c2ae858b0b9e0b7c2178083087a161c2c685d1097a2ba4643936924f110f6041848f087a12f42e8c7bb0f5e06540c9864d02861d0c5968ab7250a07b42e8448f81061eec3d787c7091d162e03280530f8a1eec3d787c70f5215c4742844d1c66162c041848f891e22d49b48add15f62d9c0ca81930176186452d8a3924862b042a24619941e282c94e83952601123e04187bb0f5e06540c98a5f14c222f405d8143253a445454384b1091e174600d82188b173a147198137885e1a142b740538f521f1c3e280530ade04dc210858b0a8e174482841f58e5a06bc0fa89868ba3048c3968827107e15740d982a3035e035c817458b8f8a162c2b740538f521f1c09b80650f8a020c2e880530bf634c4aad83408ba330142c5c40f06831674ab1425381061f143d48c05030323a447691df0d4e1c7c318946b0cd20aa40588e670e36015c527405380ca477c04187a90f8e04dc3e280530b1610040c0859d180a1a9c38f86311d460aa438b4181880204dc21081812ac6094c20783410d4e3f920c0c1810552) (ReplayFast.packedGroup 6 0x1eee7428a6b0bae352c3d784308f4300b426084bd0f42508a3d8c05311811ebe07e83c28f43209c41d884714d63ecc0858a6b1f6604d439490be8f0f05fc66b91028ee74e74520476f8bbe23fa3b6d5bd0b8e1da62db85bb0aee12ec64347678c261df432b47538f7e4eba39eccb324d11cee49a891306b91ce68c485290a6a4b92387c1910df300fc1e183c10b7616dc2288017018a461a344cbfb19b23eba343c139032205c22e8c07f286d092e39f899f16ae2ca45398ae1142a1a1c125880e8b8322fc029c7390df2170403580770082014c44287bb0f5e2a1c3a18bbf0d121bcc45e882912e117062e081950df1170637c87390d12170407a80f712e1170637c85d10312014c0a281490b8201043d78c45177e2acc2dc85770afa2ba40f6870e8ba3014c44286f90f761ebc2e8807700d62a1c3a186ef0ffa22f239cc053110a1be438ec13f0dde03040c8470f843211642dd45d183261be22e0c053110a01043dd87af0b82323c52c85770d721d0c3ff88bc8b8317040298885008212b43d787c7117a1ff43ff86e914be24542bb89c90d722da22e0c053110a010425684b90f761ebc2e0874315d215dc2e847098b02323a382c00906061c2490b46f98d121be44b88053008257ec38286f90082014c44287c50f5205b43858c3f0e1e14dc717470f82da1f1437c872d0d12014c090870d014240bc12a90050546159c0ee8cb30e8a1d1c45482e08e171cb4056842705de30040d685f720c20cd47dd47058df2010402987c50e5a1ea42c08705086602b43388c010c221c2c62794690e1b04840d5470b910a0564378470580821be402987c52bf62f8a381cbc9138a537a37dc44b175a50fa37cc053110a01043dd87af117a20a42e087430df616042e8c6f90ba11bee0298885008222f441485c1107a209c34487c50de657ec211816d0ded1be62dc8a5f09fa1ae237bc11f27c606a412a902e8de708ec96a85d08d9f03dca2446c189c62e12344c6891056170415f80408d7312e42568c868d43535c8cc469994f6306234bc4ad22951a269fa80528d0b038c00743c99e862c0419a83c90825194e056872d21ae3762310c5bb0b72171c2bc857b0c4118f61968195032201dc313c13f177d188639684231e91171e2948535190d162e008801303261cb40568c4f1bb10cb60358c90841f1adc358820f0d6223e4519420f81ee17c2029c053041e01043dd8d8326d20afe11d85d1042f14a4a26420f80821f1c02982bf0b1617043d787bb165a085c107832d0b8d186619b8fac8c17286c52d45c788ee08ec2e889670b8d174611d85b722ce16ea2e3c41f0a46537c72a851b12da23bc19b8985041634841818f648b170d64029451b92da1a9a26ec8a71bb5123e5708c5488ef18e407b80eb0c790d664149164865b010415f80830986085c02987bb08ee24ec1968001032606547178049008e03ec1ac821908ae2aac0e24477857e020c02084c3065a064c024835e816302c445e43e7883e05f419a837906ea2eb4182839906931a9c690420f841e22d43d487c5069218cc04d866f057e014c3dd87af0bb600f4058c6bb0d6203dc07580b0841f22f43e287c70692026c0208217041e16e42b88581083e05f419a83791a0a2eb2107c7a90f8e014c10b800906921f14319809b0cde20ec41485c1057e010425484b9095a2ba427a820f12da183a107c0090ee61dd45018cb508960ce4252837900ce107c1078fde869300f4196c2bf0106010426180530f761ebc0c98195288e38bc2dc80bb188a13dc0038b2d153620a445e887d02be15e41f38ae708ae0d6215fc7a90f8a1c9c19687a90f8a085c15f8f430e4e0d241c38c9d0082130c1a9443d993e080c24b8a02869301043d487c5042e0afc1a48581214601021a4c7c5014240bc02082170f521f1c15f8349069b148c71743498736108c82a8f431b324b2c1a68905088a119c3538d210692249450142bf9e861c9c21680ad179e19c40d68631291a415210bc7c50082014c3dd87af042e039415f843d1b9214dc41e8471850a3e741e186bb0d6e23f42f8880b221910f63e282bf0e4e1ea4196c0951c4d0afe15f8ebd00a50bbe0568672847712b48c9421780a6085c75e832d00a601043e287bb0f5e1c9c05682ef179e12e42568c850a4a321c574823b0e850cb602980410f761ebc261832d165e08ee9b4823a865b16ec2dc85250a620cb220ec1031f410cb62be8ae8842f0afc3e28727042e01a4020838502e206aa177c727070a2f3a15fc0530f761ebc07e806b00ee0bbc15f819085df1f1402980fd0f761ebc4148743049a2a1c5818191018e031435a955911fa0efa15fc8bd0d6e044e06380b190062ee2029c0410f8a1f1c3d4802100a6044c05882bf04ba14dc5ac82170b750afe3e281130c66014c010871f0f5237c45ac80690db619ca12ec6310c5e18cc38f8fed11561b7c2fb85f50bf223bc3a5800f12ae0974b02870d104902c60108ca30d221a5434980691a4a2d6405841138f8a1c7c3e387a9057e19a4362871f0cd217dc08982e58042318c35341138e3e19c40898020857f1f143e387a905531c7c334946b16a63f7c89786c518e5014e3e2871f0f52014c2fa85f908021b14318824f04e73f7c130d12f18e5093e38f86310ce200849d681138e2e0aa4085817680a71f1438f87a927ca)))) (q (q (q (ReplayFast.packedGroup 6 0x196432b89b109162cbc3ae8a3a8d1702244a392970f521efc46f8b2d104e2c849088ccf01c10fe648482790d16312213cc9090b3a09e4397842902da255469790610246047402a80571afa22c41fc841284f300b44d584c90f9202244a3827906be424432c86571c5a27a49258cef0be6014424bc48d16062b341984279805a26ac26487c9121202244a384970446429c85a8e2d13d213244de8e1521120bfc13b8279158648445944497805a13243e4859d0112251c42f812b0aba558c1538469036a13cc23d8497135e087c1af9457252e351486f49af99ae4b3a4d5c9ab121225f45358c490b3a00b404489470cb2195ca2b89ae936b03a409f818e936318545b3918f16fd26be7db8947032a47b40c991f101f203d45868139177e217c5bf92f511c63b943a685f2935700b4484897d14d63124044894707e61efc3d987a91f6e47b40ca832d23e22d7c5b4874301f256ec42f88d910ee283452c8a5f09122b9c4e484f711c246024d4c8890b81265e0208dc4926b0c6c757492f8b3a00b4ab18b8109a620ae12b8d7b1a091dd609582a3054e096435286df12de1dd477946038c0620ac4604909805a01040448947117e19645d188c10ff61c04010908903263234301801f017631fa380c02d008236fa36ec8051be11af636e84e914d62f143e9885710ba18d435e8c0e8daf10a40d781b30056261a35ec475121226e231ac85d10be11ac6ae86348c77131c678463590ae3b94235885f0d7a217436486d110962f1441386350dae14ec0bf8c730c761e8c49784008daf14ec3808401083e0cdc60583728c6b215c77286bd08d61b5c3688bc50ef6217442f8827017a18d442f885d1ab211aa31ac53b126a18d420040bd8a76021c0ca80f3147228ec85d8e2f2312283c9888abf01791af642e846b10be14ec3688bc510ae265c77286bd1859265e235896390be357442e446b8da22f143bd885d10be209c23580210852255461681af036604e44c3816902c601a48178b63002200b444b94b70dde185430b896312fa1f24264906f21ea27ac341912092fb29ac78849638a864cac85d9211210111ae36b86d110ae212c42e885f178a209c235895b90be215c4ad82ab210600b436486d1178a36f43438d2292b7420c747446b9dca1674016846b084240eca05879903fe1e8c671906d04160e6c1348ded05c111ae2ce802d0a8603e423587990f46256c17082430509256e0b98dbd1c6a349433549558e5e05b421481ae925f03e4497493581f207cc497cc0d08d5244e20b8cc7239d241e49e85f290c721745e2884b10be209c380c0f90e02218c31e82be90c72e3c84581f310c629bc276470181f238d45c781f31816218a35ecbff1c5e07cc60141bd92aa1c7c01086bd04e61a4438086950d8a3a8433691fb253234946e784c9128a01a471a88af1b8a199c43d88810326088c1108147017601240de42738e3e008436f88ab0bea17e448f93ad04e51af64aa871f0042209c36b88f711821ea40298bbd1a5219a47fd8069080218bc0ca8b590d7923de38f8bc50fa23b02302c3550fde1b5c364871f004218143398669080201a45ac825c86ab1fbc1aa88f705ca1a9c4aa8983123e0aa21aac7ef0e3e23ac2fb83551ff523de3f7871f004223dc66289030d2a318c36f865d055123de3f7871f0042328c47b86731802318c2fa8e952931240e38f80a5198a0d1c34a865d0dbd23de38f8ca30ce219cc600862f243e581a3f9c05311c622fc4449369110a220432088c122221d6c188821d098623dc0358077177e0bf41c487f291ef014c0ca8193043603a4023815e91a706540748c8d2b7507de0fb809700cd22ee751871f0e922dec01087450e2e1c4c897810b02fa3f64a35800e916b158c2b648ad86ca34823afced70ebe2c9a038c31d00e20d7a446c52f048e0a12441c7e914d6217c39588de90e329ac704486d97ee4f5a41bc5af0afa15dc1b0845715cd180e0ca88c1117e03a441b8c8d0cae56ec301485184fe0f0c0db82fc893f10c42eb43d3949232ec7d784d314ca0f4c24f89fe87a7148c65d8faf0ac2157c269847b14ca214408283d290a342cc3f487ed0f5229941e18dbd1da63df42eb8431128e515c8d7483394ca20cc634952290671d243f6889d0b25209628280c9185d208e6ef837a903f2b9c6209447250a4a3a40bc52923391f9e93987e724c62294a0382290755205696386cf102706440ca813d0505201e20f8f6322a11fde8a7800e8fab225caf444bd930e57ca22ac4bd07c2113c62f425b84b60a8a1f0c7d5097a12dc25c8455089e12a43fb8be1239e0f8444e91a52a1d0f8622684bd09721fdc25d87d50fda12a425b8be1047e07c4225810704822014228844f07860394082860d038e14341f047f7897a12a425c84b709761f543f688050fee039407d80fd22d6201ca11882711ae3f8c2a88c19038607c4057873525811fde228844f07861fdc403c4bd095212e425b84bb0faa1fb44028ee52846209c423916b1caa072c65247f7897a12a425c84b709761f543f68805089a508c41388470fee1f82402c09703de08fa3fbd16b1caa3f8c2a88c19038607c403494ff25811f8688187bb82f21eea3eac455089e45823e3c0191b291eee0b9916a8f430c0c00744bd88a2113c22684a9005a130425e87a10f7600b43e2c0531ea5) (ReplayFast.packedGroup 6 0x14e409580ed10be0a8c12c8be50a9e206a076c5350a520224261894700a602f6680835e8003076c00080bd0042041c3aa80ed0a6e1b9a076c1db000202f43aa810700424dbc4348121099603fc219852317de11ec26c82371fd2313c0d48d710e1201a460d92dd0b6602e425b80ed06fe0fac1a783bc81db251c57191af16c20d741de80ed248502d68d780b48eab29947db46e7910a22f445f87ab22fe4192265c16d00424dbc43481210dce03fc5f7855509b21684323923d099503fe7f182a30122096412b841727ed02f60008087017a03fc3aa8a650fda34446fe475583b616042db808706d209f484440ff83b602f46428001017a076c4b880871a2221a429185310a4a032449181cb225e501c2b885b9198212ac0a1813d2b762b9a05ec00103b602f407f8a650fda37f4373853710311b9e53287ed10ba236477281cb1066032426c8bee81ff02f40438b59017a00040ed80ff11ea188e434817f20c603245f7855509b207c42d086470777498c26540ff800221a405e81db0a46032483181c91966021c4a38dbf0f524224072910b11663f8c254825703de0eea064c2a7054237c412c825703de49cc97e40bd92e200060ed80bd020e000454a81db0042251c29c80c901fe0e040a883bd07da0f041a7910a81ff076c29c80c908663ffc3978021128e14e4ae28581110a386496e85b3219e12dc8d78c8706ba0ef457a80ed87c62bfa064c12103b657142198069002a01d404081a90b6604e42b980c907024d341de40c9a35e29cc61e83c28003076c4a380bd020e14e4010816d0dce1cbc3f68997135642ec00086590cae515c30980ff01da24cc1e08e8110ee0324a5a8623050d03fe29c85bb0b6e4624255857701fd00060ed81070a7242ec01087ed000203b4484891312660f0477c86ed10ee03241c4862321e21d54143400183b6251c29c90bb0b7616dc8bf9189095615dc5868b25167603fc00086170caa1d442f988e30f9a1d9c07040ff977e46bc07f83c293571cbc42f870d23fe306c0e59004932f00840ed8069002a01d40d585b301ca418408e85710afa15dc1e181ef235e375449946e7817a1b9c0834955a80e440c27293ea8dcf00840ed85391c321b9a499c9090dde244e06280bb0781242606080cd07811b9e442926f22fe2bd205ec1db0dce2a5437380bd0fda021c42f878d9a22206a373c0bd0fda1e3442f86e71036076c29c88f5810e26d40ca8c9325c2462240dc72119f11e3605e81db0a761e3440cd08901ce03cc64991da8f1b1fb43908cd719f205fc5e2884b03e6472c88089128dcf1fb4095885f0dce154460c8417038607c42d08cc71d2e0eec00746e78fda3f8c151860d054e095c0e4841719660eea2a7c1db128e021c8448193192604fc63f801d003e0d841ae86550e7612ac25b83310dce2b3c5698ae3141e4b8a05ec0bd03b6153c2c090432221153e0ed87b70f5616042dc84ab096e4a7482192b114bd02f60ed80bd110a22fc45e87ab222a410c8bf857d0b8d02f60438947017a180c5d1812b20c6153c345829f0b2b096493940bd83b61eac3db80bd0a72460a2a7c68b0b2902f63d581db0a9e209c05e868b82fe21948318fed225e31a427291028a9f1eac3d481db0a9e16560959063053e4abc65282a704ae003c60c841703e23a5a2a7c83f0179082642e8a690e5e3dd20edc209005a076c26487c90112251c70a906f13d623d4012845f092f1d7485741db8412076c24b854f0042056453383df0b22225c1c5885d0e5e236c46f8be50de2206c30883d31a7225944b589ed11de31c4494454f805a125c1048a671f6e00844428b8a892f076c1048a67092e10d46318688892f08244b841db8412299c0168311092e00842148efb0d16217439788db20e63dcc0ed8e651c1616542ea83138bae153c5c041db92e2299c77d8429004200b436f896512d6418408e811102d2076c18985950baa3dac83545958b2a16647308b811f5e269423c468b86221a0e01680411e0918d641c8b2e892f0824188802d0112125c6028c48892f08241c6c3110717265c016427981ea07e2104c02d0112251c13c84970f92132410480211c2a24d4499906f252e44e44f580252242443c87a8a110d062c0c4a9838d15c1082613c802d1e6600b424b84c90f9209e4044894704120e2c499909100e241d432b8e2d13d2492c2f9878b16062c3c53989b50c590826016849709921f2413c8089128e38d46608e1501ce00740a18223044227ac5438209161a443a1c5c909005a125c26487c904f202244a3885f0256157415381b5043e24d403883610cae44e4716878d03da0e2c98b449784f22424535849700423edc0518159112e16441f8951d05860fbc44987d5237a09140d3868d27b6490a24bc90904f200b4044848b9a2231221fcca6b10be04ac2ae82a304b2095c5f28b8111b20b4c2e94279921200b4044894707f21f2426482790042122c848835f20de33bca2b8e2d13d2492c24b85f2891710a4010872f005a048c0d981af0dae332481a86350dbe25a45cb87490e8e206418b8c9684f300b41fc84c90f9209e44848089128e1a2c2458dbd01ea411c11183f324962aa40e2468b855636f2245c02d09921f24044885f025615749d543f984f224240168089128e29ac1fc872f00423bec4be8543112e42ec94b868b1962)) (q (ReplayFast.packedGroup 6 0x11ec88c47538a4614e40958385057705fc83182a71fda0aec2dc415f892e057c29180010ea61b9c43484ed019223ec0e492730452096415180e51be23784400ccb302f235ba3a9c7530dce057a3a9c5390256057c291800109da45cc0e48523110a1d4c2e38dbf0f5649e23f3c4ed100a49fc8b5817305e51d4e23d844b238622f20afc4970036148c000815f0fce08ec4b885310a4a321c5a087528fe71fcc826475380a6021446088bf0ff61d4c42447e789da27420afc5390a4629c40af8053005f08ec017415f8256000427691730392071c7ef87e7100a309c8b4401b82be006c3e18dbe84db324c8f895ba82bf006c257844f02be125c136478f883e3d8a136c2330a4a25c2119c7c31286321c58c8b41192a22fc3fd88491102076e3ab8759172a26f44f1415f803612bc3e1802f8b8e444200dc02f0dce006a017c02f00023db4254852310d223ec0649273046607240e38259054604ac6f8896512d623bc136833d06ed00be00d844f0a4614e429d8529005e014c35c88bf10fe4454460402f825612a40008c4122e611ec0e4844b04ae0a8c7f687db03e608fc986806919fa1e746888d468037200425680530036537c45f93a126d1006e0ed8001100200bc49c892d02be12b42d7844f00361ae45738ae315c22ba44738a9f158e2abc57b87f30a91006e029852509f213f40428193027a050c000819507d631fc197801b15aa086c55a81ed0f1e296a0afc4ad089e057c29286b915ce2b8c57488e7153e2b1c55787f282bf05fc28d86a0805f014c042815f032a22fc44092c703261964460813d005e4f320afc053010a02ee0ca88bf110232340c98659118202ec9e68aa302bd274643489de9003076c00084a9100216bc29189d1117e230443d8881104e277c876883904fa04f491d8b2c93bf23ec06489230452498a4e8c1db000212a440085af089e148c3d487b711f6149c29b90ed21ce310409e83eb0906296c530894f26d22b741ca48fb90d220148c548018c46125e29b94bc86bb025c1f341db889e148c00085390a7614a40ed80530d7244420edc12b095231048b9847b039607240e3844b225e3f7c12b91010fce4fcc048ca7124fd000604881db26ee0002048c1db000213142dd81db00020d742628947012202243e48e1513d641bc22b88fb004a125a048c80103b602441ae89d10e5e40547ff49d1900200840ed8001012213144a387c313d6116c4e5c7c30b7222fc8ab8c9524de15cc43c88ab8eb22baa19fc72f0356418428181ef088e1124278823e812322ac400802106ba076c00084c5128e024404487c91c2a0d7c6a2945720de27ac0a38331004a450488740bd898a02f42bb85b8817b1f2404489471c2a115c05e40918a4605b44b88537213204849b782a705463f8c0e581c904b2095c048874b2206112c3cd833f00cd26e62c0935e900320040ed8001136f16046b94801900222ae0ed8d33000120060ed880100021f2404384c5128e4d7c27b89ab115614c44d8c8d315cd22ae1ae897090eb30ec171480183b600041ae8087100221d42628087128e0d842dc81951926330441b801d0176311243ac85d212e335c390817f0e3225fc0ca80e51155200600087c31b7e0004291808703b621d486d880090eb251c26280870f8635cc4d584f710ea0d824d5c48506bd0d760ed800106ba34ca3bac16d28020bcc60d435d86ba00840ed8001098a148c29c853b02461dd43c6872f10be0a9c1a98423036606bc01489868f1b1f0c782477586ba076c29c81230a76148c010878d0e5e217c151825512d21dd23c6c1db06ba008400084c5128e1f0c4f58a311d6d0d760ed8001010e1e342658d3320560d723c6c1db00021e346994819a3a2539a3c6c08703b6000429185390a7604ac40c885f05460a9c12c81b513562e3c3c689969357021c2628d1e932f0a9c7f181cb039205e447acee5220520663e188c114622ea2400c17f20c60a9c39dcfed1ae60aee2b8913280031cec15d800103b620042b583e98e5e0fa2400c2bb0c8600023b3c6130c2a272239dc73b057600040ed85390ad6041a15dc2bb0e77000462f81da85770aec000808703b61c5626589710a6214948238ae68af713ec4008aea8577000404382bb0556065215dc1db0002021c81582bb1c5e076c0008087099640ac15d89470a5214d45738cc1032a4cd400e93bc8577076c0008c5f0576217c3f681db0002148c29c812b054e072c66081492af50aee0ed80010af6132c66094d10b6e0aec2ba88bf237622f22bdc4cb06b903b65698087128e03b2265c57b25590d7629a8529010e251c5738ad301db33040ca8141277a007400f835d0e760cc2000c0010996008438a81db0002356407644cb83b600040768d59011254fa076c0010996008407687158eaa1b9e0298dbe81db076c26581210042000404484c3128e03b449a835f252e1b9c397885f0b0216cc29185c705462da412c924317ca402c53046e781124a5c26180530cfa38bc11186590a6a1d7a076c1db0996048401080010112130c4a3816d01da1cbc0d784231c2a14e417582e905da0d7c2d985770afa2b9c5698b090e2a185430b833081db03b471744cb899600040ed854f89860e12265c00103b638bc0ed84cb0002130c84485b91c2a15dc2be83b908ae123a265c00103b638bc00081db0a46) (ReplayFast.packedGroup 6 0x179e42f817f19ae206c5f287d304b22a6468d82dd00c657221e2c85f2316025c0f78dbb0789032600d8c850191075e402823f1be23f8c0f98fec8193038c00d80010192250c3e190bd0c0622fc2ff806910ee462c0bc81ef1b76440a064c0c90036179a0e9c1d703a61d2c754800e8bcf014c164c3b72221032600084ed0192000444288bf0f5220146f88c3f1fc50326831868b0191038e00d80010256038c42f8497217a321420f812b10be0a8c12b94d7175a32cc0b3844b14f6179c1648c59139a10022f3c257089632cc12a81ff059a57e224bc2a304aa33f44f6401f832a007c32c43e58d72239a0ffc2e105c6096412b844b03f607fc0078fed1fa1038e07182bb80363212071c01b01c642f43e1812b000236fc15d906309520a7415382551fda33f40f98bec81c7000407194d70dce059a1dbc5b70b7615dc35c416782fe4e0c8cc40e3825613b48b981c914e232cc3f387db24e63fb44fa401b8002148c00d802101c600b42188cdb02ce29a49c28a6682cf059c00d800101c6150c7a3872f005a01045d141678036038c00084310042148c0908cad0e5e059c43482778546095412b8c33176206a416785ce82cf148c2188cdb14da00b4020852309d2173c44285711f9a22da071c01b0a460004071872f1e8e14e429885250a6e42643aa812105460a9c0948943098e30b412a81b50f921604619870d203227a409c8c4f13820fc41f780111a1e48bc039821e81c7125c00d80210a46000409080e30a62426415182551866322413b87c30252131c4e58baa8253048415182551866095c12c82a723161d4c0e588fb0252059c19c874b0f2a07da13bc0010036048429180e3213214e401086e726de03fa071c1211e8e10b407181a91866095436882a281c7038c2168f470242313c0b08303041615b436892cd075d038e2168f47024205b40d48c3304aa0e6c35f80e28037006c01683b704ee53146de4277803600b41f287c9076e021429180010a8614bc1fc819504ee039c07992c7044614fe5df94f887f326c4a6e8bb11a3a05e40b98e77001e0c0c81d43e580360f9401680850a4600042748c491a2226c21f2c01b005a01041db8ba3274625c21dbc52300360fe443287fb11a6217c01687c912860214000865707ca29a4296814b144626d46a28617031e163407a83b721ee0fb2296c72117ad0f961fc8943003600b43e480850a46219432b87fb11a6217c000852d19ae0f9451f8bb08a5b14fc296814b144626d430b818f0b1a478a1f2c52300360fe443287fb11a614fc2968943005a1f2404286570c2241d42ed800119ae1c8424385e701ca049c6f8818f1fbe3c8c69582e31306078402a890d2ba20b9c1df83e507c648dc5888b1715c653e499e45e780361fec66b8db310be206c29183f910ca234c016808500020a8c15386fd04b21dac4ac874b12ea1e64754890505c6003c09c8029031e0ddc1db831907d9121e3908cd70c22176c01680850ae23e5424380e5024e37c40c78fdf1e4604f46398d2b130619d4486921b246e2c4400385e71655121e3908cd710be0a8c37e82cf05962564a5f897511d2121a51fc59704ae334415182e100b637c2469c85f000210ac09582a304ae2ec450847fb80360fe401687578f9228fc46088bf0ff61f244a180851102234c596875720e928fe0008d4b147b29b44b84865805a1f244a1808500020c4421289b109522ec426d825710ca180c42f82a3054237c40da88011453078410f486582560e64151829d177621940ee4a258b3a0c440bf8a6d273d0fe600d802d010a148c00084e913621bd43808a6b07f2174c2b88a238296063c1db83ee8deb000427489b1005a31240208a131442299c43482df19963a144d293b90dea38ca510c8bf10f622043208e891181284e00084e9136210ac0958a11874e173a4d8c59d084a173a00dc4970035057e0bc8335083e057c7b149238fda236200dc9231362006c502c02f0f92131c4a180850b72324c11092971a19006e4d88923010a344400d49f584b20a8a00dc9b11246006c2988525047609b200dc9b113ea248c00d885f0a46000409582a3054e095412b81b5175a28444b885290a6a28143df87b30a6a27c40428c931a1a0862508c00108f6535c22549f59362248c22784ad13ea1494136c26d15cd27d649184ad089e12a44d8801b10be148c09582a3054e095412b89f5140a14a44b84a05836a00044b7841f15ce2b8c5578a05209a535c37d894b1966112c01488ef1ad60cec0074a05810a324c10d929703d927d63df87b3095a16bc227897113e3171c94e87431116297a4d8c923010a006c42f852310361ea44f884c7136204ac9d549b1928600bc04295bd0a4a26c24f8c85f10361c842918bf917ca14e412c812b0545248e00d885f0a460004491918b012e07bc6dd83c513da27be0728de093db0a8c3a984d51e550f160f78997196620041e2828b0471277e27687ed1009248e42f881b12462e3c1e8822913a309648bd401b892e006a0afc4e111f632cc682401b82be1f0c6df801a846713dc247402f88b2542200dc02f0036057c11d89710a621494119402f8036057c3e1802e8ea70a8c153825721e5006e0af87c3003636fc3a948fb89aa138422547538ea621a42918001070a25c483182bb0a6214946f382a11be208cc67e825703de))) (q (q (ReplayFast.packedGroup 6 0x49c000802917c2006c21380a920c2048419a81ef0b7612a460388050c360dc2093c2bb024d122e537836883832b9c5748a8f165e184c32b86510032022c0e08bbe890f01cc7cd446f931e12ec5d5446d895e56fa045c03f0032022a064c01b190a03221dbc9c9141e296a064c0290002109c064825f8e5e34bc656809320c1049e0008029084e02a4276825e819300a401080010dce02a420781208053032401681270f92250c1db8029010a4b1c6de819320ea195c07380f3150e2c3488789e3137e052c87c4127876e03240168085024e122a1e3cc4308250ede064802d000210942ce8029010a36f40c980f9027253746a583f90826172462141cf884a167427481ce819300a400d80c9076e0f160b390fa876f032400d90bd024e0edc064802900360eb442e8cd70e4205fc84b938b0e310ede064801b217a03240148127003629bc1b48721075b324c2db85bb2b7a15dc25d8ae715d207340c8813f24750da68458bc51481032615d80c882cf4b1c0e68812819300a40648b5912e2059c01483691b7a039c0798c9306db2efc15f436980020ca6276841f100e0c2ea6b8173073632cca6e8412819300a400d80c90002021417ac069053713b40ffd4dd0451049e0ff8127005a02140148369298206520ffc127005a010486a8028824f049c014801b12e2074e0648b58824f00a40e98a95024d074e41f8c9482cf000402d41278052103c0008029024e2d6402d41278052006c000805b019303e4387405b82fe25bc35386a080530004014802d010a032442f805b062215845348d4b0a5a052c09389430f9226d40c78daf0cae22cc07a861704b2095c5df93b929f249da093c0290192217c02d8a69000215842748bf92b960b7c36a8e850546269412c93b880b70324014802d010a006c0b381d30aba30dc23d805b12861f2483a865706da0bd409389b51b5e185c5df94f9288a2ba2093c5591d0a00042a68bb10aba217c66b852d0b9607fc09382911fbe4e7a0ffc7210c22176c00086fd0cea1a4c90d897511e223a448285f313060dcc581871b0632187409c91be80b7059c01481d30aba30dc23d85591d0a032442f802d010a29ac624814b136a063c07280f500b621dc77286f10e9a185430b8bbf188a2d9c3098b2d1392474202dc8d925ea2f943ef94751d96077402d948483a7059c0648029005a021400d829b12861f2446990750cae0db417a81d3136a36bc30b8bbf14e653e4581890683a7059c01480c90536234c4a1801b005a41d41b680850f92195c42f800119ae121c51f8db303a6112c0ff81271be23f7c0fd82e283ff000400d8029005a0214064885f02ce0a6c4a187c911a641d41b68657090e335c6d981d305ea176c0ff86fd0272256433a818f12ea486c07488f10c3a449a0e9c44d03a603941d0818f07860f0409e832883a70a8c153825903a50a6e0b380c910be00a40168085000213a45358c490ba6052c0c780e505460964169818797ca23620b3c0c9005200b4042801b000216742129009128621943e4855d0a9a30dc53d90750cae0db417a861102ce26d494b8617188a29cc5968b03141a443c51a416782fe335c3908db31a560eb420940c9805203242b0802d0e021d5c37a40c9819200a40168041000228846a5855d14da284a064c029005a010404280010192250c43286030ab90326212859d005a13a44d88341268215342ac8a7b07621bec1b988eb030e0c2c1d680b302f2104a05dc0851a2100a615d80c90036000405d8167217a000406480bb02ce021442f80290ace2fbc5328bf91966135c0c98139272a4bd2014c0bb0bce00040648167053600a45d686bf0aa10a6e05d85e7000203240b386bf025500a605d85e7000203240b3885f0d7e107c60c8a7b0b4200a414f8255051a0f1c1818ff708250a3620f83728053306453d8563051a00a40fd8800805308a401480b28453107c1bc416790be08a40b39223100a45ac6f88ca508de072c77287e08453217c2708c0911f6144489f829f1be207bc400416790be059c6f8829724e1059e0b38cfd194a05cc23781cb11e9059e79591cf053e543c23781cb113a32cc99682291abd02ee05d86e7053502ee14d80c9000202ec2b1816685370a6c3e18dbf019200040bf9063076e159c5f78cb309aa07c43238624876f0004064829b076e418c0bf87c31286006c30188bf00d221dc88185b708da36ec5be857103de501c6d98df11936003a1dbc17f1832158c19985a123324e6c48e89b28537032400084ed076e0a6c3e983c50ace2fbc659833303e2273c16d429b9fda0a6c63443c58fa60f1404b8cfd1be20954652846f044a49223e9c4ed02f205cc6f8916b001e49cc0e39472878b29c444292da876f0004831868b076e025c9048cfc876f0004276906318d205fc9f58bed225e1d2c0f7910312aa1a4423695c68193006c64283b70192006c00083c5217a00044348a6517f225944b586d511de0a8c12c825717ca2eb45d743b780363214064886900021b4402989711b7e02ee00d8053010a16dc2dd86f304760edc2bb84b9156a2a845738ac70fe602ea368d18b066a05e404b81ef00ce36ec400910304b2095c3cd88fb03861d2c3b58bec8193006c64280c881c70fc42d9831909520dc2064c0c901c6006c00083c5217a179c35fc085192606544da92e1057d) (ReplayFast.packedGroup 6 0xb4020859d02fe000438f86a7117e17dc43b8ba305c20b8c12c92f116f63a843a58633134e10f202dc04f062200b402080010e3e22fc871869119461a545d18b7b07ea3492027c17f009e016c08b938b00420aec07282c900021c7c6f886cd1c410aee0108117057603e4164c537032a1c3c01042bb8002094c4b2896b254252fa08bc0530a720b2202dd38312e2013c010800100b6039473b8117168a38d4692405b809e016c2618cf102fe000412984010c6252fa027c021009e0aec0ca420980021c7c05786c7041219ca24fc5f5225d0aee027801b0042049c311828d8a6e1c3a104c5f5257d049e29c870e809f006c010800101ca03e4345835480374e0c00091e50c090006000828d0576013c093802d0036042c104802084bf457c7d74001851a0aec027812700360004085843105320f4c093804f051a29a442e872f11bd03663808020809f097c010801b0576056406c804f1126049c00081350a8642c4859859121761f5422e8c50809f049c12f801b01b2008415d8001026a013c21884e9053229ac778849e8577049c000825f08620a343978c2d20c2024c135c1690361097e06c8127005a021400d8c050716097c4a187c91b7a064c07a80e9028229cc58190750cae443c87c89bf13c5097e0938c4881b325c409380d919c611ec291802d0036097c010800104d604d40ac81230856164444b85030f920aec66a872f036601a485890a7253a297a281c12701b2338c00d825f004200041358135024610ac027872f14d6366c15c81b311be024c4b78ef681b3097c010826b003605640918127000210ac2c8889707be0aec39782b903663bb437880d90c22082c1b28f8708010aee093802d04be008400d826b00022e0c09a426b8576097c13580208577097c09180010575097e00d810b04bd0c5e6de802c84bf097c18b801b024e052401680850556063218bc3170036097c0a48127005a0214000842b02561574804885f0f920a8c44b82a7048606d411182c3097f12a42b89562862f09ac12fc01b04be0aac000812729ba00b4042842b031a04e464c8d1d1cb1097e000812729ba00b400d812b0aba097a172c52f1f2509ae00d81270d05097e1d2825f051a1c8442f82a305ca09ac81d8d79060a1a9a172c7490e8e0c5ca4a428d824e00b40208dc50035097e000812729ba006c274896f051a0b94720412780360004093802104be140c3c68f7b0726370428181270042000400d825f0f1a3dec1c98159097e15fc1f78531112e46f452f87d513822024af38b2315d1140e4b8825f024e008400d80010a0614e43c6872f0a5a109c85e8f828a5b1534281c01b0a060ab400081270a5a1cbc0918c2c8a07049c2968123000210b400d82bb2a4e140a296c12704be00843c6801a8a1710b425484c717c212f40048303038e580212fc12700361684010852d0afe097c285885d14ca16dc39785230a6e048446d88df1d220a8a2d0c52d04be153600d85391b8114b6093801b04be008400085830a1651a41c9450b8dce510a1c9c12105750b5e49c904d07262b9c123850a84bf25c409382d7003615fc0838123000210b412f85b68a23225c3ea90cf01b9097e09380210036148c29d825f0a070084397885f054606cc0d780d71dd90b5e00d8127020e048c000802104be0aee3978c2c824f0aec093801b05ae0aec093801b06e31494298914d15ce2ba482390eb05050aee15d8970869313848aa4327866a107c0be878f11f60e644b683488577049c00d82b5057614e416bd3c701ea03a48a48c4500de411a15ac0850f92131c0c98221056a4d7a15dc2bb18be006a15dc5230a7604ac16b82ba85eb171c47342d7803605242c188972bf6217c19342bb8a76049c00d8a6f2b120aea14dc8e121ed049e00d810b024e006c62f829b010a301214dc00109da006c093829b0fda08dc13cc069180908de11f81e11b39049e00d8127046e02140c9819504f21bca16ac1f9032508de00d8c5f024e08dc29b829b14ca0aee3908f688537049c29285310a6e006c2c1823711120a6c82385b91b8a414459f8ae709061edcad188488537006c44481270a4a14c42c1800100f616e46e290511882120c24087ab0f6e297416287ff277a2cb212fc0531e0908de00d8127025314e462f41278036049c0428c050002107c00d8583080225fc19b89851a4205f40bb85b71cee003c29183030415049e093801b00020bd46024127800225bc20f801b05ca049c000829a824f33f40bb839b0802032619b8d20805336fc010401b80520084000801b08621c0412f401b8052006c00080c9024e1d5412f84270b0216cc25484c702520aec11b9061032e140c0f788051c0a440211bc2bb024e0004014825f003603243aa84270e5e16044a185b30952131c5f091cf097611b47a3802103561f6409c8c4f05ae0fbc1f88011192e08dc91742bb800200a406481270eaa097c00d84270e5e16044a185b3098e12a45f08129097611b47a38021057606ac830811d03de20147268e1122f50aee09c8c4f05aa33a41f783f1002208fc5748381177e08de3d486170086195a094c72f06d221740908a45092d049e09380290dce0082093c0c90052008400d81270f860aec094930921f632549378634825300040148be110d24dbc0948bef0aaa13540e18bed046e444c3c993ee8577)) (q (ReplayFast.packedGroup 6 0x18e000871f0fde18140578bbc809f0004027872d01b208d406f801b0b22018c851834701be0364027801b2126048400087e90e5a0bbc2fb80ad17e600845f488d703561e6c02f8164868f037c031801b0b22428c027825d8246094e000872d015a4b420d0ca090a41018e00080d90fd2013c396801b07d20f740558063086606cc0d881a123aa40e2031c0010fd21cb446b80ab07ba0fa401084ed05de48b411f85f70f36018c0b2cbdb0c89037e00080d90fd2013c396802100361d540e98be311ae227477285f505de10cc09186df12b20f5435280df152a0a8a06cc04f02ca03620d1c2c90862000439681a30e19059602780212bf60004027872d0042006c0b286e71ffe10cc0ffc001015a1cb43f784ed1802201483092ec82cb0004027872d00421b9c0b2404f8036042c0ff802d03a6014c0278253274a10d4510856114ce2fea129c01b021607fc0e9802d00a636fc1a3800102561574151826104b22dea027c01b009e042c0ff81d3005a014c6df800109d209745108a6704a61f8c07c912f0322065409c80691946547c63943558c62383a12ec01b021607fc0e9802d00a636fc1a3825c83ff006c08581ff00020d540a587e9009e402c8ff90d31d490d5600081ff0fd2006c085881a84c300042008631055107fe00d800103fe22146df8053117a1d3c3848d4d0f021ffc86c41ff80361604027810b000207fc851835506da09840fe8df084c30004130436d809e006c085800106aa39dc130c17b013218cc6518d8504c107fe00d8581021607fc1ff946904a709e40008df104a625944b581bd29c623ba0ffc01b0216013c0ff825d00a60d1e5d1897084f3000404d8b4484bb00040958253080206f4a7141ff80021fbc1aa8091a69639da027c01b02160004395871f110a052c3808581009e0ffc37392a9087a0242027c0010e561c7c44285c10036000438f814b0e5625c444280010de236fc33e825c8037013c0ff800100361fa43958235178a1b4c36b846a809f006c00081ff11061cac027908304f22f14425862f0be622ea13cc279068e07fc016836d00360004441812d24ae179a1b6c00100361cac0ff902914d6220c3f4804f21064f9c2fa86df0dfe3a8a1a3c01b03fe29ac00087e90e5613a421286bd149640f49cc902884f3000400d81ff1106013c841950083ff006c0ff800110ba1cac5cf41ff83fe357402741ff83fe09e41b6804f0b06428c1a3436d8002006c3f4872b015a0db213cc1ff0036013c1ee856b0002006c3f4865283ff013c2c1800100361cac0ff827902924aa442f83ff173d09e6000801b0fd21cac13c885d14ca54a22f9c6a70bee3a822f3c01b00021cac36d8ed884f3013c2c183ff03ff09e4027800100361cac0ff8c0500d2020c8e686111c7109e6000801b2a0107fe00d804f0002540413c804f0b064f4c0ff44e789d2139a2d0c42900021cb491890c70341166621286e10bae16647d7401b809e006c1c54405941e0e5a1b6d0d70e150da686381b2868f0484000872d0fde02ac86b81aa8037006c0298dc5009d0aee3188fd91a49006e02795fb0035097602d88bc822b132c2db94d1228d016e3bf874f21b1006e027805b1ef6006a02dc0010e3e1fbc02d8bf51ff604540de405b8002016c8098df080b700043f7805b0c5e09747f689031945016e000871f1d320d1a027c00100b6074c027875517c6109c21185391c5e0aea194c0010e56235c77288a10bea29fc76842bb800202ac1b441d3800221c2027c04f0002016c39582bb03a614dc07c8863024e299490084051db1049e093819483a7074c00087e90e56140442f8a65201614e4499832d022e0db20e9c0010fd21cac5fc853903a60c2e000872b10be483215dc2bb06520c2c6ac89708617000402d872b06163b642d0885d14ca4802185c41f00020c2c69245a18a76302c0ff43298002016c3f4872b009e04ac42f88d723fe22742fa86df12d210043528b971a523b648ef86a08577016c02782bb065200043958bf90a7646241b48069032606540a281cc86d3000439583690fd23b642fa90e11dea48aa15dc0010e560da43f4812b10be47fc870874703961de465289f72a690a963038d2480b7016c01680410549016e15d805a822f01dc07a819480b7045c02d454da3e206440a28d94822f00043f7804f022e1cb40b680ab035641840f7823f09ca32cc5534117910a42ac08b452d81f2140e29b80e18e1e065202dc05b07ea013c442809101c210f66df88bd23da1d3c0008b3b16821f3c3a0884881c319f407043f580021cb4055812102da06aa070c8851b7e47b445e8b25222a1e043bf8a5914160382048c0010fde02bc27681d7038602442aa405b809e016c38042c980022f8a02dc05b0577014c152cdbf009d016e02780010fde25c402d817902e639dc662800f081e4ad40e381f12915045e4428001117a22fc416883921b21e043bf8c8f14b21bc437485770fe204fc5ba8b23129a1a3202dc04f00b6103c095405b94e200043f7804f022e016c6599103054a07cc3ce8a4b25be35ba152c8a91fda0b6c40e81f118320a8a08bc40f009d016e2b181c909ca45ca027c00102fe013c3f48cd700b61a9c2fb88f71035016e00087e90e3e2a6438c871b0d26328c34a862f0c6218cc3008bc50e9623bc00789a70549013e02d804f0622) (q (ReplayFast.packedGroup 6 0x5e493e449f866a0cdc32241d380021c7c0e9849f014e34943328fdf0d2a468c34e449f803a093c000871f1f623fb424c424f80021c7c00e801b0bea17e42fb865b225e1fd47ef8d2b16f2093a24cc0010e3e1b7c34986950931074e0e980010e3e004c0ff849f014e34947ef91a31fda1a741398b6c893f000438f934b180219cc338800f1fbe17d43178255225e3fb4383874a83a7007400081d30d261a540ff849f1a4a126224fc0010bea17dc32d912f0d4e2e6a24cc0010e3e006c7d8866d0fea18c4319876b11de003c482803a83a705fc000871f234606f47f68355093e1b7a00ec01d002600b40fe81d287ff00042fc80210e5a1b7c33a92030cd9074e00081d30e5a008400d812125da17e484a8dbe87ab2e8c4b5435580021c7c5cd87190c5e3f7c7f6902483a70074009802d03fa074c6df835501be000438f8df1041218cc13c8e2920190d5600e8013005a16041ff80df037a0cf484c85b6867b000438f86df0bee0d5419e420980021c7c9a58df083a70074009802d03fa1ea40e9801d803a00042138be2803b004c24c801d041236fc00d87ad0f5200b49fa83d50b76419425486dc893300b4291853721321b421ead5bd0ed10db62bb8c86841300746df8013005a007400093f5104e0db429b80f9041206521b6c01b005a56f43d687a9000202bc5be86d11966148c16685bb0b6e070c25d85770aaa321c8f742ef96fa1f82166c8fb04ae44fc14f420997b2153209bc2cd0471007600080af00361c7c06f817f003a04dc35385f70cda381c319896b174637c209bc0df00021c7c38c8209114a403200ec0010e3e05fc0de871926c644ba009c01d01ca048c09b8e35003604dc009802c826f0074091812b026e420c00e812301ca04dc6f082539cee000404d8335083e05e46d5841f19664574209401d803a00b402082ee81832e1473040bf82e63494114401d80360074009c4c500260db200ec2530027007409b8013110e0f52009c0c1017e004a060c137110a1704afd8971018222fc45e90ab0f52209c00080af0da211ae60c855109aa070a1f4c02d008222fa1eac01b12e246a413ed14d0b8e0f542e393d5190d037622d848e803b04dc37380c1117e006c3dc87ad0182007409b802d128a13140008d730b7622f438e80dd028a09f43158b11162a001c03c883684fb238448c891506b60d7c4f2845700f228c463e40dd8326064403c806d04fa31fa060c885026d007600d802d098a251409b88bd117e1eb43dc86f10dd21c740a287fd0e862a1c03c8195003a0d8205fc1370182170443f801b098e052c0298001065a37848ab935f0b76162c2b980dd162a311431580bf12320fb206ecab315ce116410e40c18036131c09b814b00a600041f488c1065a37842dd80c104fa162c63f4013826e052c016801b000234446f09157002611ac1f486f1100603046ca804307da12cc4a880dd210a0192235c013008a365404780bf15160fb45668c60887b10bc164443580a635cc7179157118215cc22d88aa84d30e6c13443e9826e0f760a586ec87ab12ec2dd436d92e204dc00d80010c4247ca1a3c14b0de10bbe6df813683af53746d541378002008438f82ef01ca39dc31981370132075c33887a9117e21dc0c8813918e5075e000871f202104de17780e5026e075a177c1bd03ae0084000871f05de1a4434a82bb0d8a0d1c33587a9201a22fc0418ded1b950d1e00d800100d233140c988af0272372a19ec0010e3e17d42fc912f1fbe1c6a177c02100021c7ca5c887713f617d42fc912f02164af415dc00127c9075e000871f0042075c73b809b0c6609e4154871718e60aec0cd912e85770004a4e42a980021c7c70d427982fa042c0bd41d7837a075a127c799001e23bc19e8066837b00040de41d783ae00044b884010c622e6c1278c1f04f242b4897427980021c7c2fa949d233e1b7a127c001080218c438f81ff1d4a093c89741d7825600040de82790042075c08580010e3e006c15484010c622e6c7ec87931a4a52743fa42a980021c7c20082bb046909e601081d7021604ac00d8001015e10040de900f046a18c419b8793125238fc24c89d2846b00042fd41ff80021c7c11a41d783fe075c154827900350aa64dc801a84f310ac51e921c84c3229c5cd42358d261a546928bd483ff04ac00081bd083e05fc09580010e3e46642b1830104160e6c2008d250c6252920ebc00101be07fc80681d683ff04ac00088a510a609cca5c41d781be0004057812b0e3e4d2c3398c010ce2003c2fa8fdf0c62095489789612971074e00080af005a32141c285230952075a06fc0010e3e5362031c07700d64202027c4ed1495006e02780df178a006c03180010e5a212c810879d0f3629ac42b885d0fd219a452589fd0bee3afa0b2c0ad17e5037e06f8edf009d037e00d802100c600b4027882703a6010475b401b80c600b402788270036042c0e980d980822302031c04f01b2258c03180212bf6036600d8581009e036442f8bff10b9036600080630e5a008400d80d90dce041c2198ffe81b3018c01086e703fd018e00d804f00c6217c54a885c80c7018c027882727e9018e00d810b009e018c06c8bc480c7006c0858581009e018c1ff80d918ad018e00d858100c6428c00087ef04c1018e027882704f239dc3d8806281b300043eb862f0551) (ReplayFast.packedGroup 6 0x217c395806311ae2e9c3d488db0052006c01684c904b251d415181b50b9616fc1648ecb1ad228a2031c02900260004031817d0afe04ac85187ea82fb004c42f80010e56006c28088d7174e096415b40638052018c9bb801a8257004c42f800101eb1cac46b40e98026217c06bc0010e56235c04dc00100261cac5d3869104e61b7c32d871280c7068c00e40298002035c01480e5024237c4085809b1b620ca40be402980360934009800101ae00a40eb889702c60e4c7d98a69025636c460280f501d201ac54391cd108a2c64ad68a0d1416018a095c24d0026075c06b816302563dcc212802910be157415182a7103a54341058bbb071d058e08580a282570004009824d10be1cac46b8ba70ff24acc0eb80d7112e006c0148393025636c407a80e9180a01ac8e68845150e46340318b1911ca18aa095c01310be04ac00087d10fba0934014855d02c639a47308bb12ac5075e00980d710be008408582a903ad0ca600080130e56226c7478633174e17d433542a98026000444d8ba703fe074a0bec0010136004c395863302fa0aa4639430b8afe4d7a131c10b0041093601480d7003608262c1935e83af004c00081d70d222e9c0ff41d78026217c00082730411058e20f81d6825700040098ba70e56481469240d78026217c000872b0a02035c095816314d20934127c8c900260ca2126c163049e0004009872b0a02035c014885f11ae2e9c12c824d0296098c6f8809b24be0b4e2df85c329060a82131c25928ea0a8c2ac85bf1f2e0026170800929090936000801310be1cac46b8ba704b21f440b180290b3a109476582e102f205cc9b08df104063494a3a8a7b099e55220b1c0d70002004c39585010036098c0b188c91dca29bc12680e51bc204820b1c26301ae004c000872b0a0200a442f801b11ae2e9c12c816302420ade1518a6f1489058e4f7800100262e9c12c801b098e217c0b142638052006c00080130e5614040d188c91dca29bc2fa824d1be2026c339424d800217d4009872b0a02217c3398a45235634920d1c01b098e0004009872b10be235c5d38259034637c40bc82e1046f15c49af41a384b2058e15185230b7504ae009885f00021cac095816308561574151825904ae2e9c5d888d705a6173a0b1c00100261cac28090c10035035e009885f00021cac40d8cd7174e1a4406b8df101bf18cc0bd8c7281af0004009885f10362e9c3488cd704e60d52014c01310be0004395801b005a1fac7d280af14de00a409081ab12ca291415180d71ff500a60098001005a00a43f5801d0b0616e425482368053007400080130fd6217c39588d72a22227caae401d8002004c3f5830a802700a40d188870b8200a40d188870026007400d802d098a30fc06f83d51c620004055872d024206ac0b189870bf2071c5f586de834700a400e801b00420adc010802d01bf006c00e84c50052004c2658d730b76493c2ba85310e2a2ba4573807900da2efc07480ce8053037c02980290026007406f93a5003a006c06f84c900a6004c4a285ff067a0d34457887f10f227ac4f488c10eb210d42c58263165a29dc12681a3227238b45578aa50272313c43780110912071410e434d803a037c02985ff00020fa4396816d02421c342d0902f04aa0d3415143e981be007404183f51bda0fa21fac01d00361324009894507e90cf600e801b01be13240298013128a0084041833d148e045c320822307e62aa43ad81c487eb020c8858e34867b007406f80210106004c0bf83e908760fdc19e43e9803a006c06f84c900a6167445f887710e90cf60bf80df003a008404180130036251402985ff099206f40e986930d2a397c18c835e81bf00b400d801d098a0e1400d801d005a13140098e3101be00b4009801d00360fd492788850026007400d80011b7e4fd43d687b904c61ffc3fe91ed14b21ba43778b19137a051431540df8036007401684c5002638c40bf80010e3e0074831833d2416037c6f881ef202618cc03384111b0a56da19ec02d003a1cec00d40df805a006c000920b053e32941538259201a54d4615846509e1007600e833d0042221c06f83e907ab00840098887003622fc3d687b91b8245349f088bd0a6215ea19ec01d0216037e00e89a9003a00b4afd80de84a32afc12840df805a007406f8f7b002508269538b9b0c5e3fb206fc0df003a37143d49051104e08240e9c0010e3e06f436f85f50bf217dc8ee87172c0a52aa00ec01d0026006c0e9824f098e38c400e801b03a6093c2638013000202b439681210e1a04e462785bb21320ffa127c4310591074e00e81d3049e014c00d88af2742388c440858a84c3000438f871918e618c4aeb424f803a1b9c12786cd03a60074029801b1d0e05fc000871f0e320f54353424f8026074c07c824f1bc20cf41278013003a014c5108260867b00042f94261803a014c00081bd067a35043178260849f0074373801b0002126443b912f2b0e17d412780010e3e19ca24cc001093217ce34a81ff1a4a093a24cc17f0bcd093e000871f003a006c12784991f624d1a2f3c0010e3e06f438c41d383a603946f885f31bc2000404d871f0c6605ec2f345f383a637c400e801b270a17ca290c09b0c6e14822f9c1790002026c38f86330bcf0aa4a518c728b17004c3208b2c83a7007437381d28a9b256436f4521866a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6010801b003a026c05380bf0992020c4a28e351b4e064c07980e7028a31145df835f20362cb456a9291005102fe2ce80130002382420f94dd07f2172405f83c6814f007431d801a81370004009872b0036122c01640919af22ec420f837906e6029c180907e80c700741558db100430004009802101d202440318a6902163822031c09b0036018c074801d004200b4048808301f2150c333831b063e35da04dc0910042042c06b809b01ea037c73b81bc81eb004c00080910042042c70488cf0e561a4c36183448137004c66b80010e56235c04d8ba71cee1a4406f40d780260244010810b19ae000439580f501362f1431786c90e25026e0098cd701ad024604d938b0122004c04d885d01d229a4031802d00420074000812b113605d4096925717a105d604d801310ba00040958e8f0bea074c37f91fa8257004c42e80e914d2000439588d5174e1a44a8f8712813703a4016802100c6020c00d84c9003a369c04880f90a863e8404d8d5b1aa62cb49de8e7e813700740488543004203e400d80e9005a018c04184c9002600047048cd70b3a28944d7824303c20a1411087a90769024604880010026226c5d391fc81234e0c048802101d2004c07a895b0136004c00091fc81eb03d400080130e5639dc67f8d9681eb0004009872b27ca08d48fc871281234e0c0bf801319ae000439582bb0e35018e0488021021604ac07a8063002600045d3889b049d04ae031801300022e9c44d884b013634943308cff061903d6031801300022e9c44d884b013602440cd80f500360084072872b0db604ac49b866d0c2206dc09d818a825700040098063174e212c00e889b013602440cd854301ea006c07484250ff21ea4016812b176612a46d3817482570084031801300022e9c44d884b01360394348872b1aa21c6207ac063002600045d3889b049e006c07a893712560084074802d00d601dc0be8a0b003a018c0098001174e226c425809b0122066c2a1802101d200b4072801b07820f0c7e9812a82fb0074031801300022e9c44d884b013602440cd854301ca03a401688e715962a1c1228851002600045d3889b1096026c072801d01d200b40dc827e81eb0074031801300022e9c44d884b013602440cd854300d2006c074842501ca1fe43d4802d07860b9c1bd84a91762406c4f480f513d505d6212802d0d4e2ecc47884a9176205f480d89e901eb13d4981409180c6004c0008ba71136212c04d80e50d22008404880f51aa2098207ac01301d200047048063174e226c425809b0036289407a80d11a49024600080130e56018c5d3884b11361a4403480f504c23f7c2fc8eb900c6004c0008ba71136212c04d872b01d21a4403480f504c23f7c01885f9004200b40358077003a382453481750a86037c072801b0c6216142e285cd06ee0d2c2508d5f0486024449589372466007447390b3150d024600e8543002600045d3889b1096026c07287f90f5203a4016801b04fe48cc04840f5802603a40008e0900c62e9c348889b0e56006c212817f144a1c641328bb11765018e00080130e5607fc0318bc5113e18bc6918b9b037a0004009872b0db213aa031c00100261cac07a8e8f04c6000400980f51d1e335c3a68063049a01a469280b904e60aa4308801d004203e42a18d5303ae0f0a154c0131d1e00043958ea483af00742a181b705f2075a139c01d004203e40c5424d802603d4000872b25ce3a3a0dbc01d004203a401680f90a86354c00d90b10316075c0db827f055e0ac468541d78042050400e80e9005a006c92681a39ac61ed444a93e88123084c7c640638122018c0eb81a281d3093400d937701d1094e293853315c5066e3488013004200043958e770c66066c389424d802600041268ba710961cac44d825311b5093600080130e56006c126889f1d1e2f1446f8a6f04c725944b588ef0c623a92126c24d03fe0004009872b01ea2f1436c862f09d6348a07ac001002603d2129c0e90042006c000810b14de093e9c5951f1735024600080130e560242126c0e90026258c07481d703fe008400080130e5609cc5cd87190216487a0ebc013113e098c5e282a8834707fc00080130e5609cc36f82350cba2e6a074c01d0036004c0008cd701d21fac5d384c710961a4404d80df1c6239da095c07700d60bf40958ac282fb279c51a8a0b1a1104ae5398389165103a600080130e5604ac0748bc50d9618bc8d18cff29ed037e0098cd700021cac06f41758026335c73b825302f60982095c013003a006c03180e910ba048629d8d3281d3004c40d406383fe004c66b80010e56179c0ba8fdf1a4a3002014c88b23a1007600e8063024203a40728db0803b018c09080e5005238d400e40e980c637c4090801310be0004395863304f2346c5d38ea529d1018e009885f00021cac031812b01d205f42d080a30a0210f41278a6882fb04ac009800101d200b403180290e56020c6028501119200a40958013000203a4016806310ee217c3958ee5113a17d42a686df0d4a19d48ef91d30dd104ae095801b26ee00a2095c0e900c6004c42f80010e56006c2808ee5113a29bc2fa854d0dbe29148d586a481d3018c009885f00021cac66b889b1d1e098c0e98ba70bea1bfc33440638052004c42f80010e5603a403188d70256058c2d081491ad2064a095c0010026) (ReplayFast.packedGroup 6 0x75c069819b034232ca069c0010a6e03f40c885b70b760f0448984ff01a5075e43084970ace2fbc65981f10c1220140b941d385c2445c4aa41b7836e0b9c3d741bd837a000204dc9df0fda07248b58c69013507460008021037b03f4093418b99ae05fc1704173831645ac0b98255194a485417041b7a6c20ff4985418b90b6213c7729407171e1eea074c175030a03a4010818b036e06f4659852d0392159c15381cd98d2376a0dec001004203a40ba8185031606dc7b180fd1d7a0644034813906f60b9c1df83c3018a148c292853705063f8c9f5895515ba209c8979359072d06de0008f63004203f43e18d27280a17fc1bc8fe314f62fba0c5c175030a3d8c074818b004106863f68a651329066e00087ed14ca2fe43b9873517ee05fc899418b800203f46938ebd239e1c3c5fb85230a6e3f8a0c2c02111f6167c60585230a6e05f612b913f053905d60738020825b0004532811d10c23bac12c873517ca4e5a091d3690de5047643082a282232904845955e81e724241cb40e98002008429c80fd07860b9c605837b00d23af2073c00101b7021475e409baabe3292010c0211f5a0cdc0148311083e026c06d4029883e0c04181802919664d848ac40db84160dcc2918553175a42f447d409b80423eb419b896d0622107c1cc83cd079626141b988fb01b6026c85e8a050d4d00a653d8cb3083e0c1418193612332104c353839b18ee00a44c040218042029e000841f01ce56bc182903b17620dcc53d840b014d039e2ce841f220a0194801841526c229ec18180a799c6082a032c001083e0e6c63b8399079a39241e5800f12e62ec453d890106f6395c22540218002107c03295af060a0084105839908160dcc1ba8985095223ec03489431b7a1f2483a80eb01ee03ec23780a68043000420f802117660dcc0348a7b1a623062032c001083e019407380e923320c04271820b0ada0dec1b9839b12e60cd44518b5481d3107c9b08303041610244c240e78002019420f809b0602082c2b6839b12e6240406d837b06e611e419a88a281b700042268943095213840428dbd0f9241d407580f701f6029e1118c8d1915026e20f919902724d84181820b073210242258d7503250196000841f07b20f34032809b09c6158c372837a8137000420f8cb32332105409c8a7b06863062032c523083e42f40108373100e29ec0b98c190b4e1062014c00f123e07ec19d836f00cd00862918c0a803b40ec5d8401b800219e490c40138f9224f2000c0010036004c395801d004200a404d802d00ca21745348e0902b2036c05384c91f46237c8dc859112ca25ac53e8ba7252a5834a7e88ef0ff20914486845d030a297a053c0a701b725c4032c09b005a00a400e801b00ca251426480db0a86584c85990b1217601c480d8bb881b7026c009800101ce00a4032802d00361324010801d0e5610f4091842f0366056403488970b22356c6d383f10636036c413960d1b42092459794e081b70194014809b005a006c26480210002004c39580e7024610bc0d98069087a05644a2859107e20c6c18c82b9205e036c00e8d5b112e0f7c36f865d080258344948247049226ec6c940e78052019404d802d0042052c9be406580420074053806521060972032c0210052029c04d843d0296004c0008065178a1cac98c8192814f026c00080130e56029c0568431036606c4830811d00be01747ee8fba814f00a4010801d02964aa2032c25d004203a404d842b005a0004009872b003a006c01080290592052c032892b126e3784196819301ca073403480a715aa2f2446b8a0b174e039c2c6858729c24c72073c02100520b240a580130002026c704801b07e20fbc18c832f06fa0de44e08bb10b92170c52d8265034101960108029013610ac164814b0002004c395802d003a006c6f0819301ca03cc073806b177e029c46b87a9174e1fe4200890d00ca04441f684b307e2069c095d4f914ae27a2088c14721ed019600e80f301ce2a1c5928021003600a400080652ade0f72053c0210002004c39588771dca1bbc2fa89d6813700a400d80a721360444053809b0052405416441118036029c26280290b022a5c00e40f58f823e32053c0290b02007400980a710ba03d408885370b650446053897081eb000404d80ad00261cac00d84a9098e1fac11f88d703c221dc92380291e060082053c001013602b401485810036007429d8a6f0b66026c00080130e56006c25484c70fd63eac46e823f0f3e2f1204dc01d004200a40a592a912e200a408580a70135018e6da827e80530004009872b022203d400e80630b0651a401489708223008403180e9a1060072031c0130052217400e831100c60b2421384230a6e38bc164842702da004c00e80010e56006c3f580ab23fe235c19f8cb305b2074411c406380520c4400e852d12e100a600080130e56018c01480e901eb10a407a811120c203e6817826a81eb0004009872b219103a66ae801c8053018c00e80290a86006c16484271a6610a2031c01d0052150c010801b01f2420c04d80a7065a38d41e090bb216247c408b81910c7a1674212837d188a04e456e8b2d20d622444df894b080a2962014c01b003a0004009872b0052048c2118f7f0592018c06fc58301af14ec6d640638846048c00080130e560da415c402980c600a205fc9bd2b35)) (q (ReplayFast.packedGroup 6 0x18641ba463581f6349c31282298c3208a2312c58327a5186e07d861b0c470c446f0862194d21c9466b8bd711ba21345d3461b8216109430d86211f5e29ec267837900d211e2310c10b14d21b821cbc951072d187631787a68c37042c534907c88ab18bc436400188aa00021f0c3e10001184669880008c1f1f14000460daa8600021acc3590001181e36780008bcb17940004605903e0002238c4710001180e40a80008c031dbc000420f841e000201ac03500010b1e16380008bff1dcc00045478a8e00021edc3db000117462e88000883b107400045fbaab6000228fc51f000117e69c88000873f0e7c0004027804e00022fbd001000117d6ac080008be72ccc00041d583aa0002183c3070001144e28980008bd74d6400045e994c60002133c2670001179e7598000826704cc00045e1982e00022efce0300010d0e1a180008bbb4dac00045cd92f200022dfd5af000116f6af080008b4f553c00045a1a84e00022c5d5df0001161670f80008aff5014000457b9dfe00022bcd559000115d6ac580008ae754e400045598d4600022aad46d0001154ea2380008a9b3d4c0004543a392000227fd1c1000113ae6a1800089674a3c00044a79b060002159c2b30001030e061800089335704000448b99c20002244ce83000111fe541800088f33af4000447795ae0002229c735000110f63998000886b1cdc000440590d60002200c87300010ffe4b9800087fb25dc0004131826200021fccd3d00010fde4af800087eb33dc00043e99a0e00021cec39d00010f7e355800081f703ec00040fd81fa00021ecc6a900010f563568000879f1abc00043cd908600021e5c84100010f1e2ee8000878b20d400043bb8cee00021dac83100010e9e4178000872720a400040f181e20002077c0ef00010e3e33f8000871319ec00040eb81d600021bbc5e900010dbe2ef800086d31a0400043558cf20002081c10300010406080800081ef03dc000434d8bc200021a5c5eb000104160828000868b20ec000433f907a000219ec6b100010cee359800086731ad40004333908e0002194c6b700010c365f3800085b7183c00042cf9116552a164d49122f90aee4308ee51c0a287c0e58351049a359a15cc001029633540378ce08563222c37742af8f7a263449e8a3313ce282c05f41858c1208e414b828b0309098e01080e51b7a049472a81ef04c6335c0e88fdf0557440447d426380420394a7f421b800220bc4208a2f0e86566452d4181879e104a010c001003e00b4042802104c6060446088bf105220d4a3681b5055e086c2408789258e3462135ca6b11b24bd45f285bd13e9099660a854484c7000400f802d04d6000400f802d010a098c5358ebd1a95098e0008021003e00b404287c91d7a44746a5855d048f170c1d3401f80020084123801f107a07ee45e800110f61d92058c5b70b760a242bc857308a6310200fc0010042091c155852303f602c400f80fd0a62149415884a904c608d442a8ddb03ea49cc0f9880522d63784960401f8162008412382ab03f6148c15884a9003e230445e87a900a621dc11a88051bb645ac0f98265047d007e00082ab056216bc22784a90162008412381fb0a46209c4148835046a021402984ad091e13f400f42b782960fba00fc8bf26d2220452d819316ce2cb44e4890f003e4a12158c38500410abe0428053044502c60008021048e0aac0fd8523107623043d480530f561edc2768805046a45ac05c8255053a072c43587f9258e2f9c05841fb8a46325441383850952131c7f1875305460a9c0fd88050672444c3ca879703ee0b3c25340dd8b722eac2b980dc8557321401042a98d760002132c0691a224b02127d2d90001091e0108581049e091c2db853b04ca09ce000826b81f636f2132c00114ca13b43f6877324d62fda127c0210b02093c12385b70a4604b42948535004216e425482630c1a0742131d40f04c311dc000424f848e16dc291812d0a5214d4010814b07e200042dc881508fe2ba205dc0010e6a052c05d87ed07e216cc1f0847f1882283c8678a39104e402a123c0210b0200040108247078a16e425795c0848f091c010824f10c24d7c24b8bef09aa07c40e8424f99ae4d7c1308523092e183412781d12582233447d8cfd1dfa4402130c0010b6612a40e881f303ae557c07e843707860b9c1bd8cfd044a3292123c02104ba1604123425d800203ec6f042478002091c010935f02960fbc43084970a4615a42d9846d01fa4de41c084bb15d20a0ca7f424797fe00049af8735048e148c127c4972abe29bc845424d84ae23ea123c0010042052c2d9846d07c233540ff42458002177c2ee8cae83ff00046c88841253a296c4ec8a3483af07c460c860c83a3335c9608cfd1e563fca0dbc3011169066e2a882570c1a06161a88d5e81d315b47904021804203a406dc00101b600b20bacd7b082505ce0ff8cb30ace143c3c8409b8fda277c04d8cb302e503a60748175030a00840e8819b03ae14b40db81ff1966159c28781c924e6106c67d41b7a6c205e40db81c70a4631a46ed8fe283ff074c0fa81ff046907d66ed8c1f03ea07cc9da42359fc61d4c15181fb012e471a0ffcbef0aaa0ccc0f889cf0c8e0b6c1dd41b7836e00020ebc00101fa1f0c06985ff117e21dc0c88139220611142b38752833707440ba81850042) (ReplayFast.packedGroup 6 0x14043f58003128a1d344c68ee5265a279434889bb19661e9c0e4865f04711abe26289bf112229644f28a2d1a651ab607b80eb0b02052c2d992dd260e14a4a2546918fd6039407d82f303ae1a42012c4c50006251415483290712009403c86ab150e2ea47168491961a3ca203cc06d0921009603c802506c11aae3a88389150e17cc58687810be2262c4f246a9960a083a1a3c75128c61df43bf83468cfb0d14460861b0cfa154c3d691ef165a12cc09f91ea8d4b282c506868e89a31c6416e8c73290e1342351cd251b0119a666b88d728ee209c31791a30cd219d42ed833a8d434d2415446958e8a0b6a090c121000511ae3f58695015e11aa10cc7a9174e1f4412c82dd043226b234eccd70ce218bca3b428f826e51dc46b81f3239e08e40e4828f09e2124c6af46958fd602bc09b8b7d092e51dc65982571bfd1a4e2348cb28d230b8c95a93608d1b12cc57341b983723592345c4b30d0714d461142f3814a33149b082f287570eac67d46818ad2219c0e5845a8cf32fbc150461b878a479a2d2cfdf05c636cc898455587120ce224bc8fb038511866b781f30bb90e5e029808304450976029822084632d7c3a189bf13d2186c4f341ed87760cf200bc4610389000e12e8003021608c40f6858126be455c2dc8d730b6e12a425d80af0a46005c24784f509f213f40e183ef056e297c3f2900d027221dc12c850f280e505c7f9401781fa149423c8de103222ba4573813d16464a1400c801705520ce41df83931d390b361c9933e846f0f14597400384ba000c2b4823703da08c416683972b7a16e46b985b7095212ec057848f09ea070c3d487e5201a36fc897850f02fe440a22dcde705420a9c66282591caa40349204397846215f42bb825d03da08dc00182cd072e13144a285bb091e116c22b89eb13ca0d841ad87ad0f7226f452b806d117a0cc41c98d48872f02bc33242cd898e56f49af85bb0aee045e029848f08b6279c52b88ae811f014c45788c1078a4da2001c0fd0462045c9af8d730b7216dc25784bb0a4a2b9c5478191032a00fc001808e822f03f411881170322065401f95bd0aee1be42988ae715d22a3c5848003011e2efc06280c7179a15e2001c003072d045e11b81ed0462045c07e8e350322131c2dd85250a621b9cade938f15c203140638ac3077e568447e8338846f16940a4849704ba155407e8237046216e46b98679095202bc16645a5832601a424b855501fa08c42dc8d73095208a22aac237046209740c88195029201a424b85550b7235cc33c84a9059b13d428d841f059a1c442d2467f858e0e4c5974679a29a16e42db84bb091d15562aa85250b6d15562aa865da29a4c148a4455582764ef41cbc019002e2b6c1df83970671125e2c18230859b02bc20f8fad066e38fc20a839911f508de4d481ed83da09744308231046e0b3432d8de101ca03f42b489b7092d0b3611889b903d908de08581ec826f3b941a881cb026d07b61668231098a0974430937703da196c88485b90aee15f42a985bb0a46265c0728195032201a4036813f030a31140f78ae70a6239520f6c25d04620b349bb84c510c208dc0418195032616e407580f709fe05142be81b503da311455942cd84ba218411882cd01ca03ac07b80fd0ad2155424b82a7098e06d411b832d0c0e311455995bd0cba07b22aac25d01fa15a407288610462160c10487eb09fe0a8c0e5824329d2052444b82c285ab494c16a42cd84ba21842aa86790fd602bc5be8cb3032204e488188a1113a0aec166950e8cf3155412e8231032a08dc31e865d84621bcc20f8619005245ba11bc861046e18e210cc1b518d907b611182190f6a07b231cc72519ae062c99088d68aab097443082311a4e08243f5819102921c94ab094e90e8a4d2c54942a5927e4b12118c231005a020c26482a50082291c71a80e526fe1552152c2310cba00b4041825d1a2245da118c25d0ac2197433c8231054a039407e842b1a96091c2e78bb104ae290c2b94247848e352a152c02d00820a941c983c50c7219ee7368b2c846300b474f80eb01ee40ac0358c45115e08c4a14887d078a2cb233cc65d04ba45dc53481631a9603f46f0465d871a00b432e808304ba45dc60283108cbb0974016865d00823714188465d94d23eca12ec25d0cba03ec71a802d098a16ec07d833f1c6a00b40ca806d0322154c26289450cf2537c5df80c7117a16e452b93692a820cea33cc57d1ae5197612e80fb0cee13149bb86790cf616e40ca85770afa01e403681910cba48a233dc7eb01f6196c5fb8d272acd19e607d8e348cb71c9432d467781f619b671a802c8c3723cc4cf425d84ba186c33b80fb067e0a940ca8191027a050c33690fa8cef03ec19f82a5032a064409e814322ae537c336cbbf00320aa2335c33f03f5198649589371791186e07d861b0cc2349c2968665883e186401483748a0b14dc14283c10652141440593ca8cc318d412e4641867e1ec231ac33f20a1186e12e833f054b0364016425d81f6186c31a82a504ba190232ec4bb0a6616ea320c5811a4e190232dc7eb19f1194e39287eb29251906392935f0b721fac67c84a9239e2fda152c63501f6194c20f86410c3200a415283748c83107c3208cb28ca714b430d463581f63a7c31a43498c320d2231ac61b0a5a18d2322c5652995190669386378602))) (q (q (ReplayFast.packedGroup 6 0x28340904061800605141a2801919ae209c39288d7174e09643e887dd1dc600ec0128a6f044e04e4036939f05ba1a6c742859b0b8a349410180611b55089e12c8cd7031e01a4169939f1d9605ec1018445099e128475a85230aba172cabf417994de183c7714145803200ec00183290322183c33a813900d904865438c45161a0a6c1bb8e25060e2cb2053c14502f2395405340198076000c00c8149180a225c03b806b008a06448e6884507b603ac1aa8a870cc22c64ab795ad137a187c5078d930b1e298200cc1210006006419983cb074e209c01d8025065a011411386610656039407580f701fa15cc13e8f1f06810cae1968de1032206542ce813f00d201dc9778a870952406c3a142279296006c1be822701ca03f4215855d04160c141ff42279bc20644212859d027241aa0a2c59d084a0d045d884cf10550066001812100760cb40228afb028a198411380fb06860654154813f00ee2a1c586829b06ee389400c8307a9c212d480d429b979217c44de9540844f000c090803b008a2bec0a2832d004a089c07280eb01ee03f413e8341176240ec1b1802884fb04842ae80250856198456e80030076052c12385cf176213d41ca82b707da163414d9514844f00ec001804502422bec0a28661065a00946f0819505520ca42ce806900ee0eec97784a90d563e320a2ca0b06aa484400d8a33065213e44c780fd01f61512090c03b0006044e02282be80330aa41948195003217ca022c32d0c0e18f201dc003005a00ec1a28333008a29bc771403b807600b40128003008a044c6ae80a58e4a54ea022c045007700ec0168025015e000c0528827074e0d1419987eb092e13d453788d910ee228444e81372a1e148c25485b31c9615f44df8a531ee102960168003014a0484089c03b1181029601280a501f60d0c0ca82a9027e05143e340a5804a02bc05287eb005a000c08984a90482473c0e58a6f2659083e72a81d6822702943f5802d004a02bc00185b90b7615c4291853b0a7204dc24b825703364c8c6af40a59b7e00ee0168003014a00ec1a283330e4a29bc7b4403b814a00ec01680250006044c39f898d0ea20aa419e8a3304fa03ac4a683a882271ea4057802d0226083c13e8b3b0f961dec3c0822713c24dd2113c02d1476279429d84a92ac2543a107c725005a2774107953a82271eb47a5827d0e85029601d8045804a05240c8819301d603dc6ca8045296d00ee3d48025015e00ec07280fd01f6125c22482570aa24c943a9829d038e02948978fdf2202089c83c40a5807603ec0728025015e1ea424b80fd0aa211243a98827264a13d45be80f701d600b400180a50336075caaf8571196608fc3bd814b09520adc1f885b30a6a044c1679463068e263419e89e506aa123468142cf8776222c50682cf101d044e49b89dd1e260caa052c7ad0f7210143fc811280771ea401280af00760294392865b104e1a82052c03b00060f740168003014a00ec3d48025015e0eec183882707960ccca31877b0efa1e0453788d914b22274515950f09522792183c389077600b400180a500761ea401282a90bb61d441a394630ef61e0422d853b06860514183445b815e00b4aaf845b131229bc99681cb0ef1116e4f28a3b0952148c09b82ee814b00ec00180a507bb0ca41d383cb28c61dfc3be86e8814b24dc495835511ce0294001420f8a7628ea052c76d005900ee0168003068a1ee41078328804b000c4a2803b0992020c1b0835f004a44e471689eb131a0654026c0eb01ee03f407d82ff15862b245398a85009a071410f406d99ae1c948d1947726421342012c003128a00ec264808306c20b9c0128f330aa611e40ca81930966039407d814103f215742108ad5159215b41ff94f111e2263c17f4025804a00ec02987250f52020c66b819501f651dca4a862f2ace477c2f783f6807700940018945005a131403680e501ee03f407d84b3007627a44dd854d0e4a1fac66b81d70c3a51da01dc06d01f6000c01680f7096603f407280250f52116c001802d00da03dc259802501ca03f407d83dd090a1ea41a288bd1ae60cf443b85710bb6169405281c71856090401d846709e10f763d4874d0f723b94a7481d707ba557a259cd731a6614d461193bd0965121603683d50f5203ec07e80e5005a0094001820f08b71c9466b81d728ee0f769608cc52acd083e45e87ad1006044e3b6874280db00b4012800300da044c090ca6f0ca5044e0678d730d0634ca036c3451182186c45e8553032a064419487ad00da044a012c003128a009401684c901060d84602835f05ce0c6409080e501ee03f407d855d041e1674210820b0ada0ffc1be901b11e223a400d89811a5a04e4ab286ed077603d4192c5f3064a0fd2107c12101fa03dc0758003128a009401684c901060d84038880d0c0e2a1c5648b19041e44e471682fe841f1f043da85f30c560f72090c66d004b000c4a28121041e493c012420f829235cc3458d3282431314041832d1c5e4d7c0ca835f0133181c2948535090a2ba2012c4c5000619f43f58a6f0242009441388d91dca072c22d8523183216cc61585710b02026472a82f2804b000c33e812114de13144a280250d5a197c3488ba91c5a27a44df89bd1382363c78083f50b8e2c341074691800619f44a286af28c61f2c50683bb0d522cd232fc0e503ae) (ReplayFast.packedGroup 6 0x3ac16a82be801300b43078003001a039407e80fb00b6042c03b80f70fd229ac7718ee7029633ac00485711d0a0fbc1f892dd089a489c18f860705662d845748891076d002653580fb01fa157401680e50ba6137c5c082570ae60a7442d88c30012077203bc55d09d210ac508405b805a003407d80fd0006108403b4037a312465496a402580a6048a006c00d019e22140988037004a000c0ca812701062dd41668dbf117a0f1402d90d90dd21e041aa8c8f14b215dc50d403f8fde05fc831803f198a09540b98cfb18d207c46ed867882e713941159248807f418c12082391856139420b81f317de376c39e400d8262033c01b800d004a000c0c881950aa600fc03480830fde05cc2c0813d177e02442dc84a9095612dc0e184f50c0905ce034803f197e08140b990630481081609c84d909ca105c0b98bef2206137439e4173818e0cfc1944131819e081421a8131000600dc00680251bc206440ca813900d2199437380e10fde13b471c82ef0a46125c0b98241047e1e8c454881d05b21772102c131001a0094001819500d208143f784ed092e201411f916b27d6095c0f9912f0e96376cae64205819e014c102835904c2091c1e2867a848f0d642894205840a033c0298037032a01a4001800d271e02e4091822987ce107c3fb4205806e12a41c28003175a138c0678053006e064409c800d004a0814091c8c1078a014c09188be840b32cc20f86191a0904c6067802500060654034813109da08143358228840b0a3401b41318c82033e00680250006033c0988e35026d05069dc84ef0fc504de53287e910c223647728eeb039620cc65084d90cc62fbc09b4131819e00940018a65006e003471a86530122049e0c8855300f2189a048d189012216e42dd857d29bd033e00187e9004a299400680cf10c23b8c46c88a11dca268c9c987e32732135c5d689d5124e378447688e9123a4bec28c851d07fa0f5c20a40cf806e000c3f4802514ca00340c8819500d2033c0a585030cc903662719590819f1c9466b84550ce100de0068025005a00dc71a806b8006299c274806b19ba504c21580d91d0901ae3358310806f00340128622801b01ac093800d019e4dd425584b715ce222401b84fd25c5003603581271b6226a4123888903220654012800309da09e40a0813b1b2a004405785830df216e429185310a4a310423d84810582090c00187ef27d608fc13e8ddb040a0a8c006813084fb18bc3d2866f1406268416d4279a2b63eb2123c63500d5049e1c5806a81b326942f0406b800636c403540918956537a035c0250fd21c945c6402580d6024409380d9012201ac0938024844f0acc58c8bbf112218ac1c486ec8347070c9f582410b3e3b94aca9406824f01e40c88553027e31145df8738804b01ac0488de1004a068c00187e90226049c27680af24fe11ac46582ee834736c404841458a720f0a048c06b004a000c04881451c6a1fbc0d183451c6a089c3268512844f418c0bf81bd032a01a412084e5082e440c0e7d325225d068e0358091006e033c26585290a6a2b9a0a2c091004a000c3f487251c6a3da4a4a814519ae51dc31781f325821e9c66289f32a4105e63c3906309ca31a20a2c003004a024471a87e9032a045603494968123024406cc06b004a032e0018a710c1e1fbc057927e81230094048872500061fa40858d270d39024601280030fd20244053c725015e54ec34e40918e4a000c3f48025012205fc33440918122317c035409180d614a429a806b2b4e1a5c573406b8cda000c274802500d602443f48a6b181e292c7d9814b0216352c0c78069014e174c2918c370786128c94640a78ae23a141f8847512410246380806b805a0094001806b08c501de804806b868a036201bc0cf0229009601b8025005a019629d83330c1a0a1419490bb147233c45ff83a30196142423e8c2e804b00dc0018025022637842078e35039d009601b833306520aa42ed8003032206540638069271e19ac012403b933a28ca01bd08306660aa42ed8003032a414403480258e4a3b6200ec62f0c66557c3a58e551f9e003a00cc1770dd5000e01b8019004a000c053810b0076039407e80fb074a349421280650d4e0c1400e837a807700dc00c803b000656acad38191032a04ec03b8007122229cc5888b1f160601ac47088e30c52024434783290796068c59640918e7e0e9c50685f480d700dc0ca803b032204ec92995ab00ee29cc5818ac900d2042c00c8687014e00940018579012201ac0a24091806e00ecad5819500ee064409d8a731606494c0018579004a0064053810b0d0e01a40488ecf05360e9c1544145884a2544ad08c9900ca15741d2837508161a8c092820a81232b2421289370cc215e44a895a119320dec1ba8bb1066a40ec72a806b866601ac1544065884a157404883350bda3954032412182ee09e4007406580ca082a053c037041200ea030c41f14f6102460c820a806f018407d80fd01ca006401d802500060484215855d1a96029c53682470e4a335c6d985cf1a4a2ec412b857305c20a74467955f1fbe00dcb08412180c203ec00c803b02f2000a035ca0b06d228cc543849080c300ec0308003066600640c881950f6204e403b806b0e4a335c15483290cea031c38c91a318e64e3c9298a8709a218c458682431306169c4a585f50cc2)) (q (ReplayFast.packedGroup 6 0x342a035c003128601ac0168147018a01dc08884530262021c262835f018e30444068fc9063a14a429a814a818f01ac0168131098a000c0a380c500ee0444229804b018e418c0bf81370bfe33ec0f9955e826f2e3c11689d08263000c035802d028e031403b811108a601ac01680c50006008403b8147009607440f781bd1ca9031e001894300d600b49259019018a01dc0a3804b239e3cacaaf950f0bfe29043fc87a908a63e34572818b14162d0c2b8889914bd0316001858326ea45342db80010a522b9c57480af01d603dc14182fa815f000c0c8813b247501ae026800300d60452026c4c9009901ae0238003056a042c7d940478006021407d833305520d34023888d065250d40c694f9018e2efa023c00312861f24023404b8006250c254806b015e04c45378a6d0b8600b404287c9009a2ec4010825701ca063c83a8657203204e402580c4826302bc03584a90006250c098802d2032051c0a0808706be04dc608880d1f920c7429485350306052e57485750c0e04f40c74137805a000c04384a906c20d7c09b844d039211941e88ee70bfe114caaf817f226615c42d985290a72052c07580f719860c8432a8ac302e70dbc17f414b904e000c0c7952d05520124063834d197d051e00187c30a99050603580030042039409888fb09ea13842548943005a406405781370b0216cc29c853504c6086c15c8308826f000c3c38cb308a63b9c1178608826301ac2548003009a045601080ed81ca36f2026c003010a004c3e4894306be41d480c924b2272051c94e804c818b147c9cf404d8006021432b85d106be0d84028804d031e147ca978cc3018a031c4a940af80d6000c07d831700ef03ec032406b8952000c4a1806b26ea00b403b8a6d0b9203b400187c9010a02bcaaf88c51f7103b6001894309524dd403b85c914da00b403588cf015f000c3e480850446174492589eb036a263c15381c501ca2aa49de818c80ef12a49ba806b0216000c01687c9010a250c11082230ba2492c4f581e5131e3ecc0e280ed155101ae2548003128603ec19980470552193c3084047866603ec001888d06520aa4a1a9019249627ac4f4834d07f2263c4e0828103aa46ca022c54129c23d541b48bbe801b0f049e5832880130c442618047008a0e5c8518e2f15f6116427b85488007003407e80fb001215a40358077015e020c00180e5021604540e381c9005a10e4965837d0b021a043f780f7056e0fbc1f585b9225e050c18d84a9096e4f44960950a810703dc041805303264a1446088bf078a0e4c91c40af801a03ec07e80090ad2039400187e9026101de00680fb01fa00242b480e5000601dc3f780af0d02007408a81c703924d8465982f3047e41e40f78fe2815f02bc016806b0012003409b84ab096e05020a4c02d2b6a16dc622848f156613ec3c182c08283160c44480fb01fa16dcafa848e826f4dd401640af800600b400680fb01fa00242b480e514ca218409b85831dc60a8c44b81491be501de0358009001a03ec07e807700a6371418884c3072e08ec8518e2f08b215dc24740478986020c9be825d008e32fa03bc06b001a03ec07e80090ad2000c53287e910c2044c03b93e7024e4ca203bc74713460502035c14b00ee003407d80fd001215a40728003021601ac0b987ef09da02bc11a8ddd047d05ce2c080f701d616e425c84ad04c216dc57384f909fa0fbc1f5814321ee245c52d414b80ee05cc029800d01fa000c004814b1b7e146c0bf8fad0d8246620b9c00d01fa107c001800909da02bcaf5414b935201de001800d01fa03ec00485690fd2039403b813190c22994085811d11b2096412b8ee513464ee203bc14b00ee000c00680fd01f600242b48a652a66039409381308297003407e841f00061fa40048a6509da02bc5258379124a3eb2098c569023a09546928664824f160c6028d9d041a16e203bc00d01fa107c00187e90012299407d851b00ee3eb40bb80c98736032208ac29d04b2095412b84172a69044e21090088137082c2038372803b13642728417183232cc0be40098006002400e810b0b02029c04d40cb9392296a053d0a30b72205c1f084ab0c09026e004801d0216003407d80fd01ca000c06587e90136044c27680af03ae08fa04dc003021603ec3f487250d3a029c03482bf0326050c303401d803a151c00e85fb001a03ec07e80e50006183c3f790630136167c65984170ac60eaa04dd0630fde05fc179824112aa073c20b401d8012003407d80fd01ca000c3f4809b003a044c08a81d7024e167c65984171d8d049e3f482f30336105c0d1411598be052426585290a6a1a3200ec09b00061fa400680fb0e4a007408a8cd702f251da08ac00d01f6000c3f4800901ee0454091c19303f24ef439c401d8e4a026c00187e90012003407d80fd01ca016c0bf8cd72ac251dc00e862f19661c6c1fb84730ac6100c20691df1cf2082a00eccd702fe1c9431c818b1b660a5400e83f68137000c3f48009001a03ec07b80eb01ca048c27680a70136301444b85832b6a3652091c00d01fa107c00187e9001203ec0898725024605fc66b869d28ee3494317839b1b66351c38d8c5d082225ea091c00900b60032067c0fd083e03ec07285510732145c10583ff06062564090868480ef1c949a58d25001e19cc33885fd0c5e557c9f3405b81ee) (ReplayFast.packedGroup 6 0x11c9b08e97024a0072076c4e51d8d011e01087ed0032011c6b781cb04ae4bf2073c0210fda0064831878709ca33ea06dc00301ab021c3084099818a033c04c8e2f000d026600c8003010e0084291809921b604b204cc0070986000c4a38087032606541af90a300920262067c2730005031600380030032007c042802113be395427687ed018a019600380030032007c0728064818b29942ff801900422fe43f6903917ee230c63481f327760b72042c00700060064076801e809711441bf8c408077021c23c40198076006407e800300961eac3db905107260312025cdc50077006402580850076001c00c80cf0a6e317c00340cf8042299400188610166114c74940b394ca21843f688d909da4a8a025c0fd009502be0738002810b000c04284790031016e1e083290bd603ca01dc0070252006600385830032222405980eb01ee03ec01d89a90bf6371402d84ab096e052202dd375000d00ee010803b00b613b40578279032502be2fd801880b702cc02d80ae807702cc07d80191112042c003800300d20214253803a8167000c0ca808700322224253800700d6042c0349051067e00eeafd8569004213b420f835d1caa033c7d68b850df50066003802100060064043804b01ee03ec091886114ca00ec3f688d911be13fc22981cb1d1d00ee2b580068033042c010801914ca00ec07280fb0ad221844b6896711de02bc3f684ed100e096c5d740af8216107c07280fb0ad225b44b388ef066e00840038003024e1a9c05780cf2b221bec2258373139a0c0c494863f0165033e20f896d0d4e0e641058fad06060cdc0908d20815f1894003403b80420064532800300d61fb4276803b10c2236446f8453254500ee0ca806b00d2008400c80070b064dd405781910b6e2bc422784cd08f6008427687ed14ca042c40381a1140e292c8ad800b03be27543d2823c8033042c00385830042035401d805b26ea00042db8529188211ec2408d9d004213b4072841f1ec6201c1cd806f060a0c04353844b019e0062037c41f06e61a64105405b80b6001a01dc0d50216008403587ed09da349c5be93eb048208fc0e381e1207e00ec41384ed083e3d8c37d8e550aa20a8a01dc195000e0084001806f00f64dd400082a9065202bc0c88d9d078e2d6c09d8a87164a1a94275803a81ab3574003408387065682003c00301b600b40108007026203545338d4b1e22000c0428083032904c61c5800681ab001c307802c800f00b40108a6b026e04c44be8f19027e15740a0800709520f8425885d30ae201ac0728003004229ac775845319ae00b404281930c0604e4574826b141e209c46680d514b505060988003004229ac78c813f0aba0f5c0964007804229ac0988003027e3bac229855d026e251c4be802d010a385449a880d00e20d7c0a380eb01ee181c0038ac9162205042b88e85246e11340b98654828303ac07b8c45000600845358eeb08a6335c01680850ba605042698b8102f613d412b8cd104062b9c2b9877b08ae209c90885a0828f000c09b802114d604c44a3897d027e3bac2298cd70aba00b4042818f027204f41f181411d0a11340a3882711b21ea432c85d1073e0f6490c94ea828f000c27582a9069a2f020a0ca6b0ba64be49cf4131821604c209fc677026f008453581310216352a098c02112f904560f7880517da0a2c3b5912f05b9037643d824a81930d3432a409b919a27d45c7407783de083a023cee5280d00c61718d6f08262274134402f8c960ce2010c0470062039407e80fb0ad2008403b809b0192218408e802f054e265c12a8257038e072421c92cb075e23ac18a856c819301dc01880030f8623041e7936c805f00840018077098a021c01880fb01fa011c4a1935f135638bc0178232813700849bb8077804200c40728003003e042c01880e50006008400f809b008e00c407d886101ca000c010801f01fa15a410484ff0546071c1218077180a00c407280030042007c10480fd083e011c193851b0242003c0648fac80ef00841048583006203dc075800300de06246228ab3057a0b0c8a68c7a804300b401084c900ee000c3e4803101f6011c07e856901ca250c085808314d2218408e825904ae27ac4c493b8804301dc01880e50006042c0104077806203ec02380fd0ad20394210838d14d2218478b8abd0ba900c6018804ba112000a018c19500ee012c01881150006021403491571bc2008402381910c0604e487d92d51caa07bc6dd83090f8622fc06e88770952441a08ad1570006059c24c90fa818f0aec4308115220633f42b38df6806306540638077008e000c04280690042064409c81150f8622fc4608877104e440c2b381c909c236ec2878de903de07cc007874b0062076208ac2bb2206159c0e483d116f9031e0ca8003018e034e19f8c94818f000c03d806f00ee012c0698047032256f4063813f176e0eb2063c003010a01a420f8349061103160578b2c8137562400140778322000c02380770096160c9e385b906e212a413c40778412012a035cdbd000501365348cda80970c5c001404780d629bc016804d00060454001806b14de00b40428479009601ac537802d009a042c21280470aba558c7308301013615c403b409b81ca026a03bc00300d629bc0168085286a063409d806b14de00b400194fd20ea0dbc1e3830d111e)))) (q (q (q (ReplayFast.packedGroup 6 0x236001811f085e021c09a8d4b1e8e234413b404580060114057842f003e14bc2a08019005a0234044866706362b8456180a6815f000c2178a6b1e31029e4a387c90992004c2e882ff1c290236001842f008a007c291802d0532021c3e48943090e17440468097896a3e2a046c52f29c2099c0778bbe808b000c00c85910a5e15041998523085e00b4023829914d6176428a84a9010a02244a38e1517fa0b9c105893506be039427582a906520d340224085800629ac04687e90e62237c46e88111ee61002023c0030b2200b4199808509922514023856f0f9202246d38f9300e253f40778056810b164401680850f92250c2e8808702b2225c82d408780061ca479a8f3b1eb50216001842f011a02b4398805d9e6a06cc8508f4300be0174010c003015a0dd418285848033000c291842f003200840b6859d125e3c945368027800610bc08f816d035201a40d7834109521674792892f005a007c46588d10f920b8c15381e1036a087a010c5fb0032044c001842f0032047c03d8897005a008403c87c90992251400980272496342a03dc00302e21ca40d7407980061cc486440218006006408f8523085e30b403c84e7053210f401040798006006483e842f005a29b40038009112e1f244a1802714be29845058a0d141e27046eb84c104c9009e00c85710b12163cab182650952511200cc003005a00644be801d82122e8a00cc0030032148c217859d0b9e007425485d50a5e150453680030b3a05b4217802d128a009c00f87c9127a27a405f894b00360df4835401f80061cc47a4401d800605b45d88d1d066a0dac7a18c88803314bc2a083330032007400f833320a2000c01684c9066610bc4a280470ade05c439487c9011206bc6ad8da701ca3d0c01e805680cb399c1ce4057865232c40ea4047912e0b3c5308a5f29fa270450580f52539009e001842f02e21ca40d781b11e86015c0c0401d8666414400e4021800613a40b88c991b3230cc114401d80060064016842f12fa001c00488970f92250c8628a61090e17444e08a36803314bc2a083330a46006400e801fa0a225f200cc003085e00642fd8298803b000c01684c90b1e14bc1998945003a023444b901b103226f45298a33131626346c683f526290076264854106ae1f240448da71ab62cbc172838f262900662fd800306ae15c40168333085e173c254800700121f244a182af216a40642438b2f0be64c52004c003015a1cc46cf81b2800f000c0b887291e69000e003801d01fa0384023801f000e007407e80090a4614e4032847b0006009c0e4844b1bc2006412b8009004e07240e3801d26c232cc88181f508c20a8a001c01d01fa00240108003211213b2032c007003a14c4292801f04da000a01dd2ff059a49bc11b401f8006007401d801e804f0064004802118d2376c04382a6803f007c00e80fd004e000c03283c5072601e44408b2d032a064403d928480f3007c00385810b6e007c003801d0006093c0038581061e0e12032c01f004e01e443d801d01fa144c013401f8042002427680070006006400f8047004e05fc8318065010a209c1a28bef010f0a842ca8d66810b00640048047004213b48318c6902fe01940038003003e01e443b81d3010a2fbc6ed841b24c6359a042c007037a007203cc8bd004d011e00e852d000d007602380db003a001c2c08003010e009c0108947087201e464283850ad2330484484b7095604f40a180e501ee123c5df8bd309fa2d9c18f8a5f14b622044e4401d803a011c0018087004e36fc9fa908903261eac3db839301d603dc2a540658032002401081f109b2498c67d401d801200640329063008e000c0438079032a0064004802101ca13fc00e81cc80f3000c00380270a9a129c3d587b710f64da48cb874280cb036c023c007008e000c00c801f01ca3784010800909da001c0018019003e019472a809702f60452032c027067e07ec023c021001213b400380030032007c03c817f008e395404b8114808f01e4032804700d2184203cc021001213b400380030032007c03c878f1ca901e6013806b867e4fd2023c01902fe107c004851b06924662004c007015e00242c090a301090026023808500d603dc0758027019e006400440478c1e009e00180bb128e011c04380a7000e03f429680ed0a7233b40c78ef91226009c76a92330742571405a4027800e011c0538003017614b4076853901fa021c0c789131df20f040a280190042009c413955f2a5a17e451c877b02f20eec1e3843e804f001c00180bb008e14b406280a701da14e407e8087031e244c09c83c106fa107477c8ced087600843f6801900f2232c229910320c6039c22384e503de070c62d8cc70596009c14f4079800e011c29c80bb0042029c3f680fd003233e48ff80790e9a31145df8b5b15ba2674a818a348177001c06385810032029c01084ed0fda011c001801f0266277c8b580fd086e03b429c80bb19ae07446d981f303e20514aaf85a305ce1434a4f837a818f001c0238019014e00843f68003003e13b481c8133037a031a062c021014e1fb400c8003022217fc22981792abd029e057804681330f2c1d38742808f011c04c80c501aa03b400380190042160405340ed80421fb400c800314ca21842ff40d5800603540624047804202643f68019018a036c03b80ed1966) (ReplayFast.packedGroup 6 0x316001819e8187000c0cc40bb8006069205cc003032d02de001810c816b000c0ad40a18006028204ec0030139027e001809e814f000c0d4409b800606c203bc003023501be00181ac80c3000c0d940138006002c08380011ab2000c000800b008e14ec0838013066600640b6802900d230cc05c802b0ae232cc2268061095a01bc1678a39252e283c86e929c80df000c0058107000224b449c809b1471018654b80008057000c619839b08464ffa014c00319123d0c19a80291601004e0018423020e1ca466b807b00263d147a1802b1fd5011e0018001008e047c005810700ee130c02e8c2d033a30cc1cd84a9084601bc18280608137282c50783e480ef4dd4000406186ca16fc690405d8006047c21181a9130e0c0c0308eee808f000c00581070002160c29d80191fd6011c02e84ad0972029c03b809b017230ca053c897066628e48628a0f15d201cc94b929d01470f1c03fc7bf0cb101ce03f8073177d026e00184a90002002c08385830a763fac211807706f20dec05c83350f41011e0018019008e000400581070b0614ec7f58729070e30cc05c805d0006002c083800109720ccc29d90bb242228e451d8a0f0d722c945af868f067a0dbc1e3899c80ef000c49c892d0016041c00084b9095a0ccc29d858300ee225404686b9141e28e2046cb6911ce2724aaa4077925a000429d85831ebe0b5a02ec0010a763132023c0030002002c08385830a763fac211810f1e8630cc19a8e7b0b69004e0018f43021e30cc1f3400b8006002c023811f0026000402e858100ed021600180ab1f0901de00183450a8e325403b8f8480bb000c0058047023e004c000842302da06a402e8077868a3254001935f015501760018047023e002c00985710c1e1dd2023c01300020d1454a8c950006002c2118013008e103c816404780a62e8a013c003023e0a7412b80e8802700040058013004e000c2c0811f190a0e146b985230952131c7a3807717c2026c11f404380061cc428040278006004c08f800b084605b403c801d035201a4000802700860b242da84af097607fa021c0031286047c00580010ae21dd426387c90012121c110846f1a19009e0018943023e002c00085350a52009c164821b059e010c6b980a88087131c3e484870442025c9258d18804f000c08f85710b5e1dd480c87c9090e37d2009c001152a000c0138423000214ec00983330016035c6338729059216d42578d90805701546014027800600042bb857d084614ec00983330016250c0138c670e5242ec8588b4f242228ec51c8f011b22406468490f1131e278452a8d450ca2246c021834d0185009e31d80008027000c00580010e6200647a38581098a16c2005c5fb0002160c5378013004e002c015889702b202dc8de8d8b0b1652dc1f883ef13823e54288832f006b2b4456c402b80061ca47b4400b800600045378013004e00ac4a1811f0b06007444b82c914be29845058a0d141e27046d480351a162cbc94e8601042e11bc1788b4f0f5212f441388d90016071c7f4881d23d100d6001811f0f7a492c01a850a8057000c39880ab04de3eaa013c20900010076001811f084601ea00cc00308460072009c0030002160c00980d700321ca479c8d7308590066199853b0b06225c1648b4f216228e46c58d4e8027000c0008731002602ac156911a8027037c000c003005a0004084854c801345f494b820d203500060018019085e00b4000855d023e0024013801f015e02343e484c9128a022433380131c2a0c7c18d82e70ada082c780901b24963c6c1be83a71262006c39440098006000408f855d085e00b4015897d003a01ec3e4889700120f2c1d380470592297c6858b2f141e53e449e4047800600042ae802b085e047c03d889700120e9c4be801d128600b43e485710b12163cab184a920363f9a004c003085e00044be801d128600640168b4f1476484451c898d141a342c25f8dd68003000c00c842f005a000400f80af001205bc3948cd703623d040d78f4300aa2e748e5804590420b72004c9430f920ccc5a78a3b1472484485d90b1141e375c6d490f1096a364c32b820d22f900061998019005a00244be80850b2201144a3808917fa28ec51c8935141e011c0778101177e2ba4000845f1c29011e154828505120d340dc404580060024042842f14d62dac4be8591005a0ccc00c8299010e338c44b815908f60b3c51d82c5252a224ca5b91530c2a516c4cc812e80130ccc00c8009147628e44c78a0f008d00260018009128a00b42648333003210bc00e87c91f1d0076001873100f2043c07c8f428013000c0168019085e021c00e8731001202b402e401d86661f244a18b4f1472484485d84870ba2283c2ef853f1bad0066001801d023e00b40228109068a006429180a3014e29b405a80bb128e02242e886570cb20e7c45b8785078e221443d9369165a2b2458a94d3063e0c7431640bb8006047c21784e90b9e3a142cd8301036e0ffc4748822816b000c0168109085e3adc60940a78006047c2178d350baa3a142cb846908ce03a2051c5fb008900760018045003a00b2022c0030a460064022808d023e10bc016802b003e02bc04484c90026199c70a831f05ce115c2b6820b014e3c6c1be8ac30e52006c594402b8006047c21780a30b221ca40d981af027241541f7802b15d9)) (q (ReplayFast.packedGroup 6 0x1cc7c940ef8ba22efa02eca65020e047c430805d054e027c0ee8f971ee62362068c8970a4e14cc06890c514c204543c087bf01de2384a2d80f481df14cc293889701de239430a87030dd20eec59740efa8b603bc1f44115912e121c85a8bbf29be07944e380f481a314cc2938897000224b45308a5f28b6034407ac2c501df0b040aa827504e2122a068c5330a4e225c3a08613138e110c5b887f10dd100ae0708cb300561992031c30301dd008619a80f90c660082011c0f914d204fc2cc8c090dc100262b8800101f204fc2c180d1001203d42bb857d028e04dc0318023022a04141da83cd07860f042dd837d08a241ac0968c4115ce20944a5874304fe41341099296822b209c53280d101ea4bd443b8ee5114224cc4d1811506fa0f0408183d50dd21bbc30b80b4822b03e420c841320d6257453d8926804729945fc80f901a203d4011812910c24bd443b8ee512661d344d1814f08ee024c07d82550229053e0a7805b0bd613ac3a086130f662b6456e808b2c1201cc4968cef1235008e08283c3029e016c15483290e822b740118389157e081a031c001026e03e42b8813f0b06034400485770afa059425d84c715ce2ba4054812915b62a14072805b07860f041da83cd104a018a0b2c00101f215c409f858301ea250c09b80d10012051c0b283c106fa4ffa0bac12d0e85059607c80e501e2040c23b818300d21f2432c89e9090e0f7c52b80b50ddd053e02d82a906522b641e383bb15c9034607c807b021a062c0c980d101f5002600080f90ae204fc2c180f50afa051c09b85230a6e14c496a85af0252218400e8ab5150a002453292f5113a3b944d193b91a72112412b851d02e900264a187c9001217445d5821d0ec2071209fca690bae4dec2678fae826f15c407c81370abe4dea09bc57101f2051c2c18007005606740d4409d8246027412a818f05c207cc112937301ad04b62be836c825303f4054811103de36ec6598184822b35fc6b782e109ae129446588c7140102de07c813f016e044407d8129013502d69c680b481eb03e407080ce807302b407c810b095203d426381651db20de41bd890b093e00e434a40f581f2042c3f581372072033a063c0f107020f02030c177018e04940b8811900c1033e08580ad013503360a786ee80f3042c03c8177023203ba050c911153a033a04ac127021205cc2199063015605bc31981ef0472019c3f283fb2b6d02360a0810d01ee0444319855911d61612045c3c106520334acb407f8bca0ca41548a1d069a2efa023c1150221007608680f900f6064c0498110800317340004013822605f405b811101f604b404d4011823e03d2005c08b03510006000800b0c1e041a000c001002616040058107008e06ac26185b30a6a00444a38089126a4a5c40685c713e202343df839e8023000400980470b02002c08381ab098616cc291801d00fe047c085801101ee0254050817104aa067a071c0e303b9004629a858125ba04e409283f1260e004418f85c7044e085a0d5c00100261604023801d00fe047c00581070132024c07d809f04aa30e40cfc29d05461dc40ee955f01c7111c22285a3033d026609080a7027204941f7830306fa038c291820a80ff002c0838001112e05643ea82bf27c2205c1ed838904a101be08580ad00c1011e000800b020e007408f810d008e153c0094047824204f407d8060803b004c54a800080370484056816526961c140c8814100dd004e08d800b020e000402380e10032004c08f801d014e01a404584c3128e38541af9297063206ac2d985710afa15dc080841306fa31dc00d8981121a0264506807f073e55440d64099947228d404c845f190d06ae000800b020e130c4a3835f06324a5c70a82e70a4614d4105856d06fa0ffc00d88f111d2260408081ab14b606bc506807e835f33bc19181ad8f7e4a7203fc24500fe353a0d5c917091a0bd2045c0e101f600ac65983010ac603aa001c003011506a60018c88834b000caf841a3800607020b2c00302c90686001856e8067000c019419f800608020cec0030791066e001821481ff000c07f419980061bda0cbc0030979065600185568327000c7eb419180063d0a083c003020d063e00188b0831b000c321418980064dba0c1c0032be5060600195fe82ff000c1c3417d80063d6a0bdc0031ddd05e6001944282ef000c9184173800640da0b8c003205d05be001945c82db000ca2f416b800640b20b4c00327c5059e00190fe82c3000c9f7415d80064b0a0adc00327f9052e0018f1c8293000ca00414780062d420a2c00327f5050e00193ec8283000c82a413f800630b209ec0031e8104ee0018f38826f000c7bf413580063bea099c0031e8904c60018c66812b000c04a412d800605aa094c00302d1049e001816e824b000c627411980060462091c0031835047e001811e8243000c216411b8006108a089c0030861024e00180928157000c05540ad800602b2088c0031b91043e00185ac821b000c394410b80061cc2084c0030e4d02a600180a88203000c6e940fd80062f8207dc003186503e6001842681ef000c0d540f5800606ba079c003085d03be001898681db000c5f440eb80063662074c0030851039e001817081c3000c0b640df800631ba06dc0031805035e001900481ab000c61a40cf80060572063c00302c1) (ReplayFast.packedGroup 6 0x250c8ab865d11ae05bc96a8b150f5200f459781db00fd00d60048013000e008c0158029190a14941c2844f0b2246f452f848325aa310458b894329fa362c4ed80cd172a00e41e38a15165d00ae4448179117e447c4ed83848053004c0058023000e164400088610fd6042c07688d710ee02940ac91bd07e226f44e089bf08ba0174a5b83db1f2a559468a90f7126e0be44c8834b11fd004e005802301fa001c00485910002048408f8569020e029c09c801307e20fbc1be820b1f5a0c0c4868141112e0174a5b8d4d034e46f430b850713820cbc01a8394802704840058009002657ec0ca40238016001c0048591000200a44d48861005626e41c28a65004612e444b8159237a0b149bc83f128b608441068cee805700240058007000226e407640298012002c00389a913720004430816904862994011889727c1004e08f812100dd002e00380092126002c09080131112225c086813a8027002c0838009000e16440008635002632144a183850a4e14cc25794fd237a297c4ed801b017e00e200dca150151004e090810b00de033c0c8805f2459002e00380092126004c00480070002002c4448897112a223c00d8353097212b40148c850a4e537c35c8b17165e2d7c3df83cd03760f1c3b18b9511c2266a014c353095a12e42c88001125a16dc293825301522d84065401b821a1fa400d400b80161704039400b800e002401584a9010612b425c8591190a149ca6f8ae7001600a46228bdd0ba20b043df87b3283901ce000801314ca001c004802b0952020c2c8892d237a26ec4ff8a4b13122f943fc87a9001612b42fb80290b6e417ca6f81e700e646845df4083824202b41bc8319216e0652015c00906a6001a014c14d2185004e003830b0013001c004816300260e2c08640098c6a0022005c15329b5001600294108013044c0008a69027e002c004825f0531008e08690be8013001c005802d0b220004004889702b246f494a83f1137a2704162951d08ba297c0f18a1b065e2b445b8400980160414003800114d200b42c8810d00663ea44a18ed329fa025c01183c307820e0c0044023805a00045348033021a3ea404b85d1000e041476981130a4614f42ec8ae709522b1c4f4803911c6020a005c00114d200b400381130b22157c04382990bb2225c0ac84a91762431427a800b0f9203d45ba813714bd002e4b6810b015a01bc067819100ee017c2c24007800e03e4000800b004600a40708311016e00ac21e8025015a037c0c481111b762004290829105264952015c00b000200a41888023000e009407080f901fa037c0c48111008e36ec12688008053001c01595fb0051018e0008c87046100ae0038889004603e401585c102f100ae444927502e500a61c580068047001c0358007067e002c082800100c614141884021820a1c8a005c0010016008c2b480d1004200ac003800b1352041a010c0f912da259c477833701a2039c28d80211a420e6437d4023800e002c3208106804303ec1cd80e701f2146c45680ea80170004010811f0052002c010800112ce25b447783370046047c07e8197060605ea011c209004500a607c811f12ce25b4477833701ce146c690839b01f60602010c00100c600a4003833f192a0082031c635000d013e1dd87f08043042401040238002008c08f896d12ce23bc19b804f17620304ab1404fa076018c68e4023800e0cfc01680411b7e00b45b7803280130414a0483b5079a0bdc57540078002008c00480070b6d00760008a6514c226ec8c24007803a0384000811514ca001c01180090a4614dc430804f1a7228244ab8a5f14b6250443b89bb05c20a8434989fe809f21840708a65134a268c6598ee525e900760008023001216dc00e8009000e0004011889714be282453089bb00ba045453280f90a4614dc298852500f2218469c89a107fa252c07787ed009d03be73e86f30b721a5c1218ae70582413410881e301dd04a60008a6114be141c09441158002008c00481150b6d04a657380bf158e238c4a783c1077a040c17e4115800e0004011801d001203e429b807912860b240668897111604a426387c91756025c4f4848725aa26f42f2847f0eb22cba066c5250a6200045308a5f13824b5405f8355142a1ba45978617078e179419c40bf9382321c5bb80bf14360dbc3ff81ec80bb0e24066401d800e0004011800928d20072014c02b0052159402e4007800e000401180090b6d03666438ae916d201cc94b89c881a3159418080eb01f603e431b40a995d2110c5978b71078e0f343f8833c804302b40bf819100ee008201cc9bd15d202fc58b836f1729001e0008523000e00e4015802900bb0c0407580fa807300e405480070a460004011800901a2036402e40d1820e225c00085270a66431406884ad0d72537c2218b7716be2da40398ad90722053c5308a5f252e04544e488e51435053e5738001127224b4826899b06aa17dc4a98a150dd22984309905e8153148c0008023001202a408f8861054e4d7c0e38196815300e4003800912860b2400080230a4e14cc2dc95bd26be537c22180a9156a2dc444b90c514c2297c4ed8137027205540c18bbf03d603941a682c10ca209d4371833a826f225ca8e87f10ddd02a60af8191015100e600380010046002401c85b8822b0eec12488970582516c30a86e881eb))) (q (q (ReplayFast.packedGroup 6 0x35845d3884d1dc1005e074810b005a00240828003128a000453484c92036005c3d487c101aa3e8c6b08827117211c419485eb0a460eec9bd8ae50ae22dc450d8e72802f000c4a2802d0992002480d81051d0227ac04b8017003b000c4a2802d012e13244f5901b001204147408001076a0f3487e80630a563be200bc10511720aa41948ae911f21d740df4009800600b42648001128a002400b8041003a0c44038901b13d6025c4f489bd003e02242e8839f1c2a41bc22f8027878e43f41c980dc803f000c4a2802d0992000400480170082007418889e900e203cc0d08885058e22dc41383930332345409c86f0803b00b400080091f6a005e08f855f01e629a49bd8861157a3a2a004c02d0012003e020857e8013000c4a280010abe03cc01684c914d24dec2ec849309e61134004801f01121f2470a906f0ba20e7c4f583c71c9d002607980010abe29a42ec802d00064dec24984f3089a111c2b88945099216ac00c80890f92356c04b8009112e43144f489bd001e297c50c8a17048a1962007c0f515d10026073807b021a064404d851b00b2039c03240078cfe22da001c009000e0004001800f002e160400e806b0dce03f408384ed031208fc5f687ef038e10f409287090a86009c2d983c10786120c0254027800e000c0008009001e005c00e806b0dce03f408384ed031208fc3f7843d17da071c0928543110a1ea445b83c51a9a1c249fb87f90b0214c42928027070611744a683eb02a21ba419c848d0c92068a013ca1b0882582a00ec00f00120004014801d01fa13b4023401d800200a44308027001e29940048bf9007a2fbc00e89a3009a3b9406288d925ea2f9424e9260803b0004004800f002e001c2c0803d0a4616cc014886114ca007443b83d311b101365f784d70ace218453289a113463b9446c8be50762457c2508eca807b00040148861000e0024007801714ca160401a8d391412297c52d8877137623644ff89f9175900d64308a65134639f47728259030d00a600380010012003c00b81fd004f00040078a650012009c08f856910c2047412c825717ca4a2c9dc4027801e041c004800117f2042c00380170b02000c013888b112216dc29985270b0200042dc823b0d722ddc5af8b690e861efc1e681bb078e1d8c4cd88e111c627243054027800e0004004800f002e160400185b70a4e041c2c08a611a9a00042dc823b0d722ddc5b4804f0ece1ba200bc11309d239c2007c003000e003c0138581002e221401287091b160b1c4e089bf006a250c3e180cd116e031c2d983930976068c53b812919d22b3c01440358e1226fc4e08885058e16046c5803d0b6612ec4ed88b7072629dc3a18b11190e51541bf83d50781005e00480170002218401a80fd008e135447d8bef0ea6095c1a88142808f06244308f2b047e38140b040358002005c4308007004e1604004800f0006131c2d98523006a042c019803d10ee402c5d387dd04b2047475a80b9088e11142d4403d8a4a14c42c080011b16353453089c1137e00e696a8c87162e2ddc0279454806b160426385b30a4a14c400087c912860b245d58097090e033496a8c8700fe222c3ac82308067042c0304027802e001c00780030012000401681130ac201344428053058e22dc4138393004e15c47428c8f089a27044de89bf165e2b54574837f19d200a61f58157065d009e089802d0b9e2ec426d84cf04ae3ad43a280238e8e22a40874017800e003c004800103fa00b40898cdd0c8229a2007c009000e0004090800f002e047c2b481a5024a071c1818026802f000c0358007001e00b42c08009024204c407e80010132064403b80c303de005c43b88c31c0a232c7728a5f047e08e43bb8a0909aa191469c4017805a0b8c8808e4d0b45003e00389b902420024000855f009a014c6df8003800e002400081270006002c00780fd09da005c0c49263047d005e083802d020a14dc19f80b0801f000400480030016014c007857f004a044c2748a671d99003e0018009024e001c0008121001e005c08f8569014e024c07d809f04aa05a414e8ddb10ce038a00bc0010012000c320800a801f299c6a5400b821a2fe2001c009024e001c000800b005a03f42c08017004651a40c48029000608fc5f681cb038e444c89794070f2a440496085a3001e126c0fb400380460024005802d000e160400b94690002062401487c3128612a447d85b3203227a427a8531137a000a014c0fd024e05ac042804702220d9c319806680470024003800b005a005c07e81270002335c086854300462fdc32d8cf9171e1fe4014825902c100a62c080010a6e3b4c1e183c10b6611b4228838315d2321c2bd8b77137e182a011c0fd03e60aac8e74017824e04840988195034a0434069811e8017001c4dc800a80270da44a9400b800e002c01987c9000200240898cdd14d215fc4a180970ba222bc047861b110221ec56a8ac90e862adc5568013002e53e41bf8ce907d60124050832f01e22384ad0401793d6005c10e40138b0e04aa005c0071372048400481270002352c005811f014e03ec12a8a4302d1002e0198087067e2dba001c9c11286001c574803915222c5c22e9237172a000c32b4009800e004c0048023005600a4000800b10c203f42c88385190a12a4291852502da00d443b8897112a223c059810d0282) (ReplayFast.packedGroup 6 0x157c2ec84a9170227e40058089218a38545fe83f111260c7c666951d0b16405a005c10b173e25b446e885917ee1e6c244400994ce03a40048e610ab63b72004ca6706264dea003c00d000e001400580010012321408385230a6e062400b8ddb0021002600380050016041c00488890006003c01b80190f561edc59783931179006645f8008802f049c9318167114e057411f4011824e498c07f802702220a2c0e5912f0295003600380050016003c0048001031a003408385b90b6e12a429b906318d20042006c00700120004002800b0b0615c407391330022041c0828537067e15dc2f4887b00190046073818920c6376c93180268017001c00184c3070a00440738009000e014c00184c3001e000408d800b0b72047c2b488bf1182029c43b88271992036c15380551145003e00b800f0012001c0018011086600ac0b54017800e003c0048005000200440bc803f0a6e16dc00280010012000c003800f002205e401f80e7021202ac2a19357067e15f42bb8ae90afe17a49b48751055100460048025000d003e0848009000e00140018107098626a4093800b02ee0e1408d400b8c82002600380050006000400585832146043453287ed1ac1001e0028003000200b45338007128e022400483f3001e01042bf85d1073e196432b8561026a0f1c6e28935002212a42e985711c1a3e54050922f01e20efc1a783ea8023000c01680050002299c020857f026a24d46e283f3101a01c4008888110f61d7c68c821e802300140008a67026a00b40208003116e0f3c6bb85e31d19003e533810d1ef1002600380050002002401680010abe001453380f320662fea004c55f01e6299c08685d91ac227e45c0400780020014533802d0336003c00f4005800a000c2628385000600644a480170f86002400284c50002006c00e89e9203227044de8011005216cc96a8b17000e4da41e38885172900a600080170012006400d801d0022000c4a48005098a1f0c4f489c1203215dc52b800715aa2ba4174928706b601d4948401181c2046c08f8569002200cc21e812320c637ea00ec0d3002d006e00d8030803300240708017000a000c000801d006206240558033012a00643d492b524a208e411f81c91966440c278879b0c8e1254a824019802e22141638003128a00142628ba913d222dc4e089bd137e0e4c53b8019162216cca2a802913260fd2019c11f029100c600b8003000a1314000935f047638bc2bb8025022d007600b800500120cfc9fa801b010a05ac07285050235006e00b833f148d00660018005098a14c42928062802f000c00284c5070a00640048001002e2184070801b0312007401381cb039223d2013c23901ae048a00ec9d1171d006e0018027000900660048001002e21840028003021600cc00c8433023e05a412c8255174e05c446b82d101ed00660858009002e0014001800101c200640c487eb01560a3c11c829701ed00660018005128a005c00088610012006c00c810b098a406c01885b30a4614c4292801d1116402c3d48ba7012e2ea403182590eb21d7408e80e50551007600285250a62000400e403180062514002801700022184004801b098a406c00c80e102164c9c2b88031007247fc805874d00520ba41f983c300d2039407b4029800a04b458c802880732e9c464825905c100c6002857d0006131480d810b0012000400b88610a4614c496a812d162e00c43a687dd201600a63a183bb00522384a2a403182163b9410c91fe80532d7c0018005098a00043a1899f077627944de945480370384019810b19ae196c31c806d11ae100c5d3801b0d3605c200ecd8b14c2297c4e080388037042c07b81190119005e0018005098a00044a28017001200a400d801d020a14dc74085b3203204b42b8857d0aee2d7c5738adb0062016c1da83cd0e8500c677c80e119ae04348998bf711ae1ea45c78ba90ff22e84006401d800600144a28009003a00a400b84c5221202442dd95bd00620c641af803d00d201d4040836f02922efc07285548063046c07084131a0a0e6c018812302b6051201ec35f06b602045f84029802e00144dc8003004f131405e85ba803b046c0708cd7021a04f403d81330322016402a8b9d008a0fda00dc003136e001200bc003000a13147188005000613141c28018801300149bb8002800b00b400280410012000c2648001128a406c4f5809713d226f400b80890cae17441cf83f306be41bc0288026802f00b400480050082000c4a2857f099227a480d800103363c144428311058e001c45b80710726345437483550be601f4989401387760ac2002c00114d20024001802d0992251400283112036004c2b08861008602243e4839f126a0fcc837802913d5004e0018945005a13240048001000a0c4480d8071020a3b4c740801701121f242e8935104f624d4917801b0025005e000800514d200b4310810b002e03547d188591dc9005e00481050006251401684c9203627ac4f4801d137a0aa4194875d11f20fd2002c009000625140008a69005a1324002856110c2005c04487c907e60a94837901b13d6025c014c3c7131243f44cf85e71a721fe45ab88eb14ea289a00bd17702c603a403c40058012000c01684c9020a005c04487c9214a356c00e88b91b4e001402b4017800600240008a69003e07a400b401f8216)) (q (ReplayFast.packedGroup 5 0x3a0415484ab104a52d41434011801e000c8518008801f002c43b800d0012001400080db001e1fb40f98592801f0044003800b1122222c0018009000200340028bf90216251c2618e150112028c17481748017000c0048001001a00140038bf90216251c532801514c2297c4dd801721461fb4007800b16ea2d9c00c801d009d00663748615139212ac24685b306b60d7c1dc802e801f001c000800d000a000c5fc810b128e005453086130f02270c3749457001e194200bc0050006002400a90a3020d0056001800900020034002800717f2042c4a385810afa15dc0088013002a00dc005cbf90216251c59c800b00ea185ca2b8655078e1f32005c7ed17f2042c53285e50916209c4918ee50e9a2cbc00581890396009a00ac6130de21ba41c48015016a0204064401586aa184c03a9457009219543c0835f06de0f641ef891b0b5e022a009c9470986385404480a306be0bac17682e9252e0c9457386ef0dd22b4c0248615066100460048003000a041c71780090b02046c0018001001a00145fc810b020e0224003894709860d7c18c81010ae2051c2098c771302243494b80a31c2a15f422b8837025a2b4c3a183310092004a006c005002200340bc401180060024002800d020e1fb40008a65000e225c2c1805d14c2297c4dd946901da251c00880150032006c00b801d89ea105c525401b8ffe1d3ca5940198c2e0554a5b4015800e225c02e80030012160ca2b80190a4a28642d9830d002a196200cc0070006515c44b805d0012160c00080170ffe0c3432c8081002a24445df85b316e24b54027848d0d3e0ce200bc0070002122c08185e516ea013c374833d0c2a0f1c1b790528023000c4a38007112e184c449878113861ba43288155001f0f641ef847e801b00242b580028013001c0028001005a00240068041110a15fc2b088b7104e004416f800f09be2e043a282571d690046016800d0082001c4428001000a299c00488b7104e15fc2b085711d0a297c4d28a091a71003e016800d0082001c4428001000a002445b88270afe158416f84d309be2e0412b80231d690036000800514ce00240018311000e00b4057868917f2042c05d8089128e4a5c49a83f3014600342b08861006a047469c8957128100360828ed315d6002e1da83bb065100260038701000e0004002800902b216440b18897005a002c94a800d218a001c082800302b2164444b8005128e46f41f8831b063e3a0406c400d8016001c0008005001205640b1889700064a542c8802d02162e7c4138bf7237a0fc43bd924306362d840108ae28017001c0008005001205642c88163112e299c016800301e6) (q (ReplayFast.packedGroup 3 0x321c5bb804f0dd20ca43c583c5025d00460058005000600240038885001e1704083800d000217a40c487ef01564ad4092823f082e095c6b7859f086611dc2de84f5095216cc52f8c8f091a27141f583830766286c1ad8b7112762d2a007c0070016221400785e9001a00240a385710016001c0028001031202746b7923d0021003e00a800f001215dc2be8581000e002c4428013000500560078009028e15c4003800b110a00340028001004a02ac3f785e9031235bc008d2df047d003e0058005020e1b9c003400b801a0024003800500060004532800b10ee222c448800f0022041c491882710c214dc08285b30782) (ReplayFast.packedGroup 2 0x280090016001c442800f0b82041c00085b90b6e000c00484ab000e002c01d92d48003003c003800b110a001400180090b82041c52f8c8f000200342f4818901561fbc95a823f024a12a420b85b309ea095c2988d6f0b3e10cc23b85bd0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok649810 : (runProg 6 (evenMask 217) (s649810,get4 s649810 0) p649810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h16 h24 h40 h55 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u120 := (R u56 Z2840 56)
  have u184 := (R (R u56 (R (R (R (R Z2864 u24 24) u40 40) u54 54) u55 55) 56) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s649810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u41 Z2283 41),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z559 u73 73),Z3101,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1182,Z1755⟩,⟨⟨Z157,(R u63 Z2388 63),Z157,Z157⟩,⟨(R (R Z693 u16 16) u142 142),Z3324,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u25 Z1344 25),Z1881⟩,⟨⟨Z265,(R u118 (R u113 Z2553 113) 118),Z265,Z265⟩,⟨Z920,Z3613,Z920,Z920⟩,(R u25 Z1459 25),Z2015⟩,⟨⟨Z348,(R (R Z2834 u120 120) u127 127),Z348,Z348⟩,⟨Z1045,Z3901,Z1045,Z1045⟩,(R u63 Z1562 63),(R u41 Z2173 41)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u105 Z2320 105),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z590 u16 16) u140 140),Z3141,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,Z1229,Z1783⟩,⟨⟨Z180,Z2415,Z180,Z180⟩,⟨(R Z720 u80 80),Z3388,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u89 Z1381 89),(R Z1920 u97 97)⟩,⟨⟨Z288,(R u113 Z2614 113),Z288,Z288⟩,⟨Z944,Z3666,Z944,Z944⟩,Z1497,Z2058⟩,⟨⟨Z391,Z2983,Z391,Z391⟩,Z1077,Z1596,(R u105 Z2210 105)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2346,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z617 u80 80),(R u118 Z3195 118),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1261 25),(R Z1813 u97 97)⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z747 u16 16) u143 143),Z3449,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,Z1410,Z1954⟩,⟨⟨Z305,Z2644,Z305,Z305⟩,⟨Z980,Z3749,Z980,Z980⟩,Z1519,(R u41 Z2090 41)⟩,⟨⟨(R Z480 u9 9),(R u63 Z3006 63),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R (R Z1119 u24 24) u54 54) u150 150),Z1637,Z2239⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2371,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z658,(R (R (R u63 (R Z3236 u55 55) 63) u64 64) u191 191),Z658,Z658⟩,(R u25 Z1298 25),Z1853⟩,⟨⟨(R u65 Z239 65),(R u49 Z2490 49),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z774 u80 80),Z3553,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1434,Z1977⟩,⟨⟨Z328,(R u113 Z2720 113),Z328,Z328⟩,⟨(R (R Z1015 u24 24) u148 148),Z3852,(R (R Z1015 u24 24) u148 148),(R (R Z1015 u24 24) u148 148)⟩,Z1542,(R u41 Z2127 41)⟩,⟨⟨Z512,Z3068,Z512,Z512⟩,Z1159,Z1725,Z2262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u41 Z2293 41),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z567,Z3105,Z567,Z567⟩,Z1186,(R Z1759 u97 97)⟩,⟨⟨Z161,(R u63 Z2392 63),Z161,Z161⟩,⟨(R (R Z697 u16 16) u142 142),Z3328,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,(R u25 Z1354 25),(R Z1893 u33 33)⟩,⟨⟨Z269,(R u113 Z2557 113),Z269,Z269⟩,⟨Z924,Z3637,Z924,Z924⟩,(R u25 Z1466 25),Z2019⟩,⟨⟨Z354,Z2946,Z354,Z354⟩,⟨Z1052,Z3907,Z1052,Z1052⟩,(R u63 Z1569 63),(R u41 Z2183 41)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2331,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z595,Z3158,Z595,Z595⟩,Z1235,(R Z1788 u33 33)⟩,⟨⟨Z184,(R Z2429 u127 127),Z184,Z184⟩,⟨Z724,Z3417,Z724,Z724⟩,Z1394,Z1929⟩,⟨⟨Z292,(R Z2626 u116 116),Z292,Z292⟩,⟨Z954,Z3699,Z954,Z954⟩,Z1504,Z2065⟩,⟨⟨(R Z400 u80 80),Z2987,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1090 u81 81),(R Z1604 u127 127),Z2223⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2354,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z622,(R u118 Z3202 118),Z622,Z622⟩,(R u89 Z1277 89),Z1821⟩,⟨⟨(R u1 Z211 1),Z2467,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z761,Z3495,Z761,Z761⟩,Z1414,(R u118 Z1958 118)⟩,⟨⟨Z309,Z2648,Z309,Z309⟩,⟨(R Z986 u81 81),Z3765,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1525,(R u105 Z2106 105)⟩,⟨⟨Z497,(R Z3023 u57 57),Z497,Z497⟩,Z1127,Z1645,Z2243⟩⟩,⟨⟨⟨Z141,Z2375,Z141,Z141⟩,⟨(R Z669 u73 73),Z3306,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1317 89),(R Z1865 u116 116)⟩,⟨⟨Z250,(R u113 Z2506 113),Z250,Z250⟩,⟨Z894,Z3560,Z894,Z894⟩,Z1438,(R (R (R Z1998 u40 40) u55 55) u167 167)⟩,⟨⟨Z332,(R u118 Z2770 118),Z332,Z332⟩,⟨Z1021,Z3857,Z1021,Z1021⟩,Z1546,(R u105 Z2146 105)⟩,⟨⟨(R Z533 u9 9),(R (R Z3077 u64 64) u188 188),(R Z533 u9 9),(R Z533 u9 9)⟩,(R (R Z1169 u24 24) u151 151),Z1729,Z2266⟩⟩⟩,⟨⟨⟨⟨Z35,(R u105 Z2303 105),Z35,Z35⟩,⟨Z575,Z3113,Z575,Z575⟩,Z1192,Z1765⟩,⟨⟨Z172,(R u63 Z2399 63),Z172,Z172⟩,⟨Z705,Z3357,Z705,Z705⟩,(R Z1366 u155 155),Z1899⟩,⟨⟨Z277,(R u49 Z2578 49),Z277,Z277⟩,⟨(R Z931 u81 81),Z3644,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u89 Z1479 89),Z2023⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),Z2960,(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,⟨(R Z1063 u17 17),Z3914,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R u63 Z1573 63),(R Z2195 u171 171)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2338,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z605,Z3177,Z605,Z605⟩,Z1244,Z1797⟩,⟨⟨Z188,(R Z2434 u127 127),Z188,Z188⟩,⟨Z739,Z3425,Z739,Z739⟩,Z1402,(R (R (R Z1945 u40 40) u54 54) u166 166)⟩,⟨⟨Z296,Z2636,Z296,Z296⟩,⟨(R Z962 u17 17),Z3706,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1511,Z2074⟩,⟨⟨(R Z404 u80 80),Z2991,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1095,(R (R (R Z1627 u16 16) u24 24) u160 160),Z2231⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2363,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z643 u9 9),(R u63 Z3223 63),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1290 25),(R (R Z1839 u40 40) u164 164)⟩,⟨⟨(R u65 Z225 65),Z2475,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z765,Z3501,Z765,Z765⟩,Z1426,(R u118 Z1964 118)⟩,⟨⟨Z316,(R u49 Z2700 49),Z316,Z316⟩,⟨Z992,Z3773,Z992,Z992⟩,Z1534,(R u41 Z2119 41)⟩,⟨⟨Z501,(R (R Z3046 u121 121) u127 127),Z501,Z501⟩,Z1133,Z1654,Z2254⟩⟩,⟨⟨⟨Z149,Z2379,Z149,Z149⟩,⟨Z679,(R (R Z3314 u120 120) u127 127),Z679,Z679⟩,(R u89 Z1321 89),(R Z1869 u116 116)⟩,⟨⟨Z257,Z2522,Z257,Z257⟩,⟨Z898,Z3585,Z898,Z898⟩,Z1442,(R (R (R Z2002 u40 40) u55 55) u167 167)⟩,⟨⟨Z336,(R u118 Z2780 118),Z336,Z336⟩,⟨Z1036,Z3869,Z1036,Z1036⟩,Z1553,(R u105 Z2150 105)⟩,⟨⟨Z544,Z3084,Z544,Z544⟩,(R (R (R Z1173 u24 24) u55 55) u151 151),(R Z1736 u33 33),Z2270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u105 Z2313 105),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z586 u16 16) u140 140),(R u63 Z3121 63),(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,Z1198,Z1773⟩,⟨⟨Z176,Z2404,Z176,Z176⟩,⟨Z715,Z3380,Z715,Z715⟩,(R u89 Z1371 89),Z1911⟩,⟨⟨Z284,(R u49 Z2591 49),Z284,Z284⟩,⟨Z936,Z3651,Z936,Z936⟩,(R u89 Z1486 89),Z2027⟩,⟨⟨Z383,Z2965,Z383,Z383⟩,Z1070,Z1584,(R u105 Z2200 105)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2342,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z613 u80 80),(R (R (R Z3182 u54 54) u64 64) u190 190),(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1252 u120 120),Z1801⟩,⟨⟨Z194,(R (R (R Z2457 u16 16) u40 40) u176 176),Z194,Z194⟩,⟨Z743,Z3441,Z743,Z743⟩,Z1406,(R (R Z1949 u54 54) u166 166)⟩,⟨⟨Z300,(R u56 Z2640 56),Z300,Z300⟩,⟨Z970,Z3730,Z970,Z970⟩,Z1515,(R Z2081 u120 120)⟩,⟨⟨Z471,(R Z2997 u121 121),Z471,Z471⟩,Z1112,(R (R (R (R Z1631 u16 16) u24 24) u64 64) u160 160),Z2235⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2367,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z648,(R (R (R u63 (R Z3232 u55 55) 63) u64 64) u191 191),Z648,Z648⟩,(R u25 Z1294 25),(R (R Z1844 u40 40) u164 164)⟩,⟨⟨(R u65 Z232 65),(R Z2484 u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z769,Z3521,Z769,Z769⟩,Z1430,Z1968⟩,⟨⟨Z320,(R u118 (R u113 Z2713 113) 118),Z320,Z320⟩,⟨(R (R Z1010 u24 24) u148 148),Z3845,(R (R Z1010 u24 24) u148 148),(R (R Z1010 u24 24) u148 148)⟩,Z1538,(R u41 Z2123 41)⟩,⟨⟨Z505,Z3056,Z505,Z505⟩,(R u118 Z1139 118),(R Z1658 u80 80),Z2258⟩⟩,⟨⟨⟨Z153,Z2384,Z153,Z153⟩,⟨Z689,Z3320,Z689,Z689⟩,Z1340,Z1874⟩,⟨⟨Z261,(R u49 Z2530 49),Z261,Z261⟩,⟨Z902,Z3601,Z902,Z902⟩,(R u25 Z1452 25),Z2011⟩,⟨⟨Z343,(R (R u118 Z2784 118) u120 120),Z343,Z343⟩,⟨(R Z1040 u116 116),Z3893,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1558,Z2169⟩,⟨⟨Z548,Z3094,Z548,Z548⟩,Z1178,Z1751,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u41 Z2287 41),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z562 u73 73),(R Z3102 u116 116),(R Z562 u73 73),(R Z562 u73 73)⟩,Z1183,Z1756⟩,⟨⟨Z158,Z2389,Z158,Z158⟩,⟨(R (R Z694 u16 16) u142 142),Z3325,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,(R u25 Z1345 25),Z1885⟩,⟨⟨Z266,(R u118 (R u113 Z2554 113) 118),Z266,Z266⟩,⟨Z921,Z3632,Z921,Z921⟩,(R u25 Z1460 25),Z2016⟩,⟨⟨Z349,(R (R Z2835 u120 120) u127 127),Z349,Z349⟩,⟨Z1046,Z3902,Z1046,Z1046⟩,(R u63 Z1563 63),(R u41 Z2174 41)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u105 Z2321 105),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z591 u16 16) u140 140),(R (R Z3152 u121 121) u127 127),(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,Z1230,Z1784⟩,⟨⟨Z181,Z2417,Z181,Z181⟩,⟨(R Z721 u80 80),Z3390,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u89 Z1382 89),(R Z1922 u97 97)⟩,⟨⟨Z289,(R u113 Z2615 113),Z289,Z289⟩,⟨Z945,Z3668,Z945,Z945⟩,Z1500,Z2060⟩,⟨⟨Z392,Z2984,Z392,Z392⟩,Z1078,(R Z1601 u127 127),(R u105 Z2211 105)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2347,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z618,(R u118 Z3198 118),Z618,Z618⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z1815 u97 97)⟩,⟨⟨(R u1 Z205 1),Z2463,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z748 u16 16) u143 143),Z3488,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1411,Z1955⟩,⟨⟨Z306,(R u56 Z2645 56),Z306,Z306⟩,⟨Z981,Z3753,Z981,Z981⟩,Z1520,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R Z483 u9 9),(R u63 Z3016 63),(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R (R Z1121 u24 24) u54 54) u150 150),Z1639,Z2240⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z659,(R (R u63 (R Z3237 u55 55) 63) u191 191),Z659,Z659⟩,(R Z1314 u154 154),Z1857⟩,⟨⟨Z244,(R u49 Z2491 49),Z244,Z244⟩,⟨(R Z775 u80 80),Z3555,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1435,Z1990⟩,⟨⟨Z329,(R u113 Z2725 113),Z329,Z329⟩,⟨Z1017,Z3854,Z1017,Z1017⟩,Z1543,(R Z2143 u170 170)⟩,⟨⟨Z517,(R (R Z3073 u64 64) u188 188),Z517,Z517⟩,Z1160,Z1726,Z2263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u41 Z2294 41),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z569,(R u63 Z3107 63),Z569,Z569⟩,Z1187,(R Z1761 u97 97)⟩,⟨⟨Z162,(R u63 Z2396 63),Z162,Z162⟩,⟨Z702,Z3351,Z702,Z702⟩,(R u25 Z1355 25),(R Z1894 u33 33)⟩,⟨⟨Z272,(R u113 Z2558 113),Z272,Z272⟩,⟨Z925,Z3639,Z925,Z925⟩,(R Z1471 u157 157),Z2020⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z2957,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨Z1056,Z3908,Z1056,Z1056⟩,Z1570,(R u41 Z2184 41)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z599,Z3164,Z599,Z599⟩,Z1238,(R Z1789 u33 33)⟩,⟨⟨Z185,(R Z2431 u127 127),Z185,Z185⟩,⟨Z735,Z3418,Z735,Z735⟩,Z1399,Z1931⟩,⟨⟨Z293,(R u56 Z2633 56),Z293,Z293⟩,⟨Z955,Z3701,Z955,Z955⟩,Z1508,Z2067⟩,⟨⟨(R Z401 u80 80),Z2988,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1091 u81 81),(R Z1605 u127 127),Z2228⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2357,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z638,Z3203,Z638,Z638⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1822⟩,⟨⟨(R u1 Z212 1),Z2469,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z762,Z3496,Z762,Z762⟩,Z1417,Z1959⟩,⟨⟨Z310,Z2681,Z310,Z310⟩,⟨(R Z988 u81 81),Z3767,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1528,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z498,Z3033,Z498,Z498⟩,(R u118 Z1128 118),Z1647,Z2245⟩⟩,⟨⟨⟨Z146,Z2376,Z146,Z146⟩,⟨(R Z670 u73 73),Z3309,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1318 89),Z1866⟩,⟨⟨Z251,(R u113 Z2507 113),Z251,Z251⟩,⟨Z895,Z3561,Z895,Z895⟩,Z1439,(R (R Z1999 u40 40) u167 167)⟩,⟨⟨Z333,(R u118 Z2777 118),Z333,Z333⟩,⟨Z1023,Z3866,Z1023,Z1023⟩,Z1548,(R u105 Z2147 105)⟩,⟨⟨(R Z536 u9 9),(R (R Z3078 u64 64) u188 188),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R (R Z1170 u24 24) u55 55) u151 151),Z1730,Z2267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u105 Z2307 105),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z579,Z3114,Z579,Z579⟩,Z1195,Z1770⟩,⟨⟨Z173,Z2400,Z173,Z173⟩,⟨Z706,Z3372,Z706,Z706⟩,(R u89 Z1368 89),Z1900⟩,⟨⟨Z281,(R u49 Z2579 49),Z281,Z281⟩,⟨(R Z932 u81 81),Z3645,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1480 89),Z2024⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),Z2961,(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,⟨(R Z1065 u17 17),Z3915,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1574,(R u105 Z2197 105)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z606,(R (R (R Z3179 u54 54) u64 64) u190 190),Z606,Z606⟩,(R Z1249 u120 120),Z1798⟩,⟨⟨Z189,Z2435,Z189,Z189⟩,⟨Z740,Z3427,Z740,Z740⟩,Z1403,(R (R Z1946 u40 40) u166 166)⟩,⟨⟨Z297,Z2637,Z297,Z297⟩,⟨Z967,Z3725,Z967,Z967⟩,Z1512,(R Z2077 u120 120)⟩,⟨⟨(R Z405 u80 80),(R Z2993 u121 121),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1100,(R (R (R Z1628 u24 24) u64 64) u160 160),Z2232⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2364,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z644 u9 9),(R u63 Z3224 63),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1291 25),(R (R Z1840 u40 40) u164 164)⟩,⟨⟨(R u65 Z226 65),Z2478,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z766,Z3503,Z766,Z766⟩,Z1427,Z1965⟩,⟨⟨Z317,(R (R (R Z2705 u54 54) u55 55) u181 181),Z317,Z317⟩,⟨Z997,Z3774,Z997,Z997⟩,Z1535,(R u41 Z2120 41)⟩,⟨⟨Z502,(R (R Z3048 u121 121) u127 127),Z502,Z502⟩,(R u118 Z1134 118),(R Z1655 u80 80),Z2255⟩⟩,⟨⟨⟨Z150,Z2380,Z150,Z150⟩,⟨Z680,Z3317,Z680,Z680⟩,(R u89 Z1322 89),(R Z1870 u116 116)⟩,⟨⟨Z258,(R u49 Z2524 49),Z258,Z258⟩,⟨Z899,Z3586,Z899,Z899⟩,Z1444,(R (R Z2003 u55 55) u167 167)⟩,⟨⟨Z340,(R (R u118 Z2781 118) u120 120),Z340,Z340⟩,⟨(R Z1037 u116 116),Z3870,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1555,(R u105 Z2151 105)⟩,⟨⟨Z545,Z3085,Z545,Z545⟩,(R (R Z1174 u55 55) u151 151),(R Z1737 u33 33),Z2271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u105 Z2314 105),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z587 u16 16) u140 140),(R Z3130 u57 57),(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,Z1199,Z1774⟩,⟨⟨Z177,Z2410,Z177,Z177⟩,⟨Z716,Z3384,Z716,Z716⟩,(R u89 Z1378 89),Z1912⟩,⟨⟨Z285,(R (R Z2600 u55 55) u179 179),Z285,Z285⟩,⟨Z941,Z3661,Z941,Z941⟩,(R u89 Z1490 89),Z2028⟩,⟨⟨Z385,(R Z2968 u57 57),Z385,Z385⟩,Z1071,Z1585,(R u105 Z2207 105)⟩⟩,⟨⟨⟨Z87,Z2343,Z87,Z87⟩,⟨(R Z614 u80 80),(R (R (R Z3184 u54 54) u64 64) u190 190),(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1253 u120 120),Z1808⟩,⟨⟨(R u1 Z195 1),(R (R (R Z2458 u16 16) u64 64) u176 176),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z744,Z3445,Z744,Z744⟩,Z1407,(R (R (R Z1950 u40 40) u54 54) u166 166)⟩,⟨⟨Z302,(R u56 Z2641 56),Z302,Z302⟩,⟨Z971,Z3732,Z971,Z971⟩,Z1516,(R Z2082 u120 120)⟩,⟨⟨Z472,Z2999,Z472,Z472⟩,(R (R Z1116 u24 24) u150 150),(R (R (R (R Z1632 u16 16) u24 24) u64 64) u160 160),Z2236⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2368,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z652,(R (R (R u63 (R Z3233 u55 55) 63) u64 64) u191 191),Z652,Z652⟩,(R u25 Z1295 25),Z1846⟩,⟨⟨(R u65 Z233 65),(R Z2485 u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z771 u80 80),Z3522,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1431,(R u118 Z1969 118)⟩,⟨⟨Z321,(R u118 (R u113 Z2714 113) 118),Z321,Z321⟩,⟨(R (R Z1011 u24 24) u148 148),Z3847,(R (R Z1011 u24 24) u148 148),(R (R Z1011 u24 24) u148 148)⟩,Z1539,(R u41 Z2124 41)⟩,⟨⟨(R Z507 u73 73),Z3062,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u118 Z1140 118),Z1712,Z2259⟩⟩,⟨⟨⟨Z154,(R u63 Z2385 63),Z154,Z154⟩,⟨Z690,Z3321,Z690,Z690⟩,Z1341,Z1875⟩,⟨⟨Z262,(R u49 Z2531 49),Z262,Z262⟩,⟨(R Z906 u17 17),Z3603,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1453 25),Z2012⟩,⟨⟨Z344,(R (R u118 Z2786 118) u120 120),Z344,Z344⟩,⟨(R Z1041 u116 116),Z3896,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1559,Z2170⟩,⟨⟨Z555,Z3097,Z555,Z555⟩,Z1179,Z1752,(R u41 Z2277 41)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u41 Z2288 41),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z564 u73 73),(R Z3103 u116 116),(R Z564 u73 73),(R Z564 u73 73)⟩,Z1184,Z1757⟩,⟨⟨Z159,(R u63 Z2390 63),Z159,Z159⟩,⟨(R (R Z695 u16 16) u142 142),Z3326,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,(R u25 Z1352 25),Z1887⟩,⟨⟨Z267,(R u118 (R u113 Z2555 113) 118),Z267,Z267⟩,⟨Z922,Z3633,Z922,Z922⟩,(R u25 Z1464 25),Z2017⟩,⟨⟨Z352,(R (R Z2837 u120 120) u127 127),Z352,Z352⟩,⟨Z1050,Z3903,Z1050,Z1050⟩,Z1567,(R u41 Z2181 41)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z593,(R (R Z3153 u121 121) u127 127),Z593,Z593⟩,Z1232,Z1785⟩,⟨⟨Z182,Z2423,Z182,Z182⟩,⟨Z722,Z3412,Z722,Z722⟩,(R u89 Z1383 89),(R Z1923 u97 97)⟩,⟨⟨Z290,(R u113 Z2616 113),Z290,Z290⟩,⟨Z946,Z3670,Z946,Z946⟩,Z1502,Z2061⟩,⟨⟨Z395,Z2985,Z395,Z395⟩,Z1082,(R Z1602 u127 127),(R u105 Z2212 105)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2348,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z620,(R u118 Z3199 118),Z620,Z620⟩,(R u89 Z1272 89),(R Z1817 u97 97)⟩,⟨⟨(R u1 Z206 1),Z2464,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z749 u16 16) u143 143),Z3491,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,Z1412,(R u118 Z1956 118)⟩,⟨⟨Z307,(R u56 Z2646 56),Z307,Z307⟩,⟨(R Z983 u81 81),Z3756,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1521,(R u105 Z2101 105)⟩,⟨⟨(R Z484 u9 9),(R u63 Z3017 63),(R Z484 u9 9),(R Z484 u9 9)⟩,(R u118 Z1125 118),Z1641,Z2241⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2373,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z660,Z3302,Z660,Z660⟩,(R u89 Z1315 89),Z1859⟩,⟨⟨Z247,(R u49 Z2495 49),Z247,Z247⟩,⟨Z776,Z3557,Z776,Z776⟩,Z1436,Z1992⟩,⟨⟨Z330,(R u118 Z2768 118),Z330,Z330⟩,⟨Z1018,Z3855,Z1018,Z1018⟩,Z1544,(R u105 Z2144 105)⟩,⟨⟨Z518,(R (R Z3074 u64 64) u188 188),Z518,Z518⟩,Z1162,Z1727,Z2264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u41 Z2295 41),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z573,(R u63 Z3108 63),Z573,Z573⟩,Z1189,(R Z1762 u97 97)⟩,⟨⟨Z163,Z2397,Z163,Z163⟩,⟨Z703,Z3352,Z703,Z703⟩,(R u25 Z1356 25),(R Z1896 u33 33)⟩,⟨⟨Z275,Z2575,Z275,Z275⟩,⟨Z927,Z3641,Z927,Z927⟩,(R u89 Z1474 89),Z2021⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z2958,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,⟨Z1057,Z3909,Z1057,Z1057⟩,(R u63 Z1571 63),(R u41 Z2185 41)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2333,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z600,Z3165,Z600,Z600⟩,Z1239,(R Z1791 u33 33)⟩,⟨⟨Z186,(R Z2432 u127 127),Z186,Z186⟩,⟨Z736,Z3420,Z736,Z736⟩,Z1400,Z1933⟩,⟨⟨Z294,(R u56 Z2634 56),Z294,Z294⟩,⟨Z956,Z3703,Z956,Z956⟩,Z1509,Z2069⟩,⟨⟨Z402,Z2989,Z402,Z402⟩,(R Z1093 u81 81),Z1606,Z2229⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2358,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z639 u9 9),(R u118 Z3204 118),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1288,Z1827⟩,⟨⟨(R u1 Z213 1),Z2472,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z763,Z3498,Z763,Z763⟩,Z1418,(R u118 Z1960 118)⟩,⟨⟨Z314,(R u49 Z2698 49),Z314,Z314⟩,⟨Z989,Z3769,Z989,Z989⟩,Z1529,Z2117⟩,⟨⟨Z499,Z3034,Z499,Z499⟩,(R u118 Z1130 118),Z1650,Z2246⟩⟩,⟨⟨⟨Z147,Z2377,Z147,Z147⟩,⟨Z671,(R (R Z3311 u120 120) u127 127),Z671,Z671⟩,(R u89 Z1319 89),(R Z1867 u116 116)⟩,⟨⟨Z255,(R u113 Z2511 113),Z255,Z255⟩,⟨Z896,Z3581,Z896,Z896⟩,Z1440,(R (R (R Z2000 u40 40) u55 55) u167 167)⟩,⟨⟨Z334,(R u118 Z2778 118),Z334,Z334⟩,⟨Z1027,Z3867,Z1027,Z1027⟩,Z1549,(R u105 Z2148 105)⟩,⟨⟨(R Z538 u9 9),Z3081,(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R (R Z1171 u24 24) u55 55) u151 151),Z1731,Z2268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u105 Z2308 105),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z580,(R u63 Z3119 63),Z580,Z580⟩,Z1196,Z1771⟩,⟨⟨Z174,(R u63 Z2401 63),Z174,Z174⟩,⟨Z707,Z3375,Z707,Z707⟩,(R u89 Z1369 89),Z1901⟩,⟨⟨Z282,(R u49 Z2589 49),Z282,Z282⟩,⟨(R Z933 u81 81),Z3647,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1484 89),Z2025⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),Z2963,(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,(R Z1067 u17 17),Z1581,(R u105 Z2198 105)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z607,(R (R (R Z3180 u54 54) u64 64) u190 190),Z607,Z607⟩,(R Z1250 u120 120),Z1799⟩,⟨⟨Z190,Z2436,Z190,Z190⟩,⟨Z741,Z3428,Z741,Z741⟩,Z1404,(R (R (R Z1947 u40 40) u54 54) u166 166)⟩,⟨⟨Z298,Z2638,Z298,Z298⟩,⟨Z968,Z3726,Z968,Z968⟩,Z1513,(R Z2079 u120 120)⟩,⟨⟨Z459,(R Z2994 u121 121),Z459,Z459⟩,Z1101,(R (R (R Z1629 u16 16) u64 64) u160 160),Z2233⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2365,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z646,(R u63 Z3227 63),Z646,Z646⟩,(R u25 Z1292 25),(R (R Z1841 u40 40) u164 164)⟩,⟨⟨(R u65 Z227 65),Z2482,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z767,Z3505,Z767,Z767⟩,Z1428,(R u118 Z1966 118)⟩,⟨⟨Z318,(R u118 (R u113 Z2708 113) 118),Z318,Z318⟩,⟨Z1003,Z3823,Z1003,Z1003⟩,Z1536,(R u41 Z2121 41)⟩,⟨⟨Z503,(R (R Z3051 u121 121) u127 127),Z503,Z503⟩,(R u118 Z1136 118),(R Z1656 u80 80),Z2256⟩⟩,⟨⟨⟨Z151,Z2381,Z151,Z151⟩,⟨Z681,Z3318,Z681,Z681⟩,(R u89 Z1323 89),Z1871⟩,⟨⟨Z259,(R u49 Z2525 49),Z259,Z259⟩,⟨Z900,Z3587,Z900,Z900⟩,Z1447,Z2006⟩,⟨⟨Z341,(R (R u118 Z2782 118) u120 120),Z341,Z341⟩,⟨(R Z1038 u116 116),Z3871,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1556,(R u105 Z2152 105)⟩,⟨⟨Z546,Z3090,Z546,Z546⟩,Z1175,Z1749,Z2272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u105 Z2315 105),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z588 u16 16) u140 140),Z3139,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,Z1200,Z1775⟩,⟨⟨Z178,Z2412,Z178,Z178⟩,⟨(R Z718 u80 80),Z3385,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u89 Z1379 89),Z1913⟩,⟨⟨Z286,(R u113 Z2612 113),Z286,Z286⟩,⟨Z942,Z3663,Z942,Z942⟩,(R u89 Z1491 89),Z2029⟩,⟨⟨Z386,(R Z2970 u57 57),Z386,Z386⟩,Z1072,Z1587,(R u105 Z2208 105)⟩⟩,⟨⟨⟨Z88,Z2344,Z88,Z88⟩,⟨Z615,(R u118 Z3186 118),Z615,Z615⟩,(R u25 Z1256 25),Z1809⟩,⟨⟨(R u1 Z199 1),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z745 u16 16) u143 143),Z3446,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,Z1408,Z1951⟩,⟨⟨Z303,Z2642,Z303,Z303⟩,⟨Z972,Z3745,Z972,Z972⟩,Z1517,(R u41 Z2085 41)⟩,⟨⟨Z474,(R u63 Z3004 63),Z474,Z474⟩,(R (R (R Z1117 u24 24) u54 54) u150 150),Z1634,Z2237⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2369,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z653,(R (R (R u63 Z3234 63) u64 64) u191 191),Z653,Z653⟩,(R u25 Z1296 25),Z1848⟩,⟨⟨(R u65 Z237 65),(R Z2486 u80 80),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z772 u80 80),Z3524,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1432,(R u118 Z1970 118)⟩,⟨⟨Z322,(R u113 Z2718 113),Z322,Z322⟩,⟨(R (R Z1012 u24 24) u148 148),Z3848,(R (R Z1012 u24 24) u148 148),(R (R Z1012 u24 24) u148 148)⟩,Z1540,(R u41 Z2125 41)⟩,⟨⟨(R Z509 u73 73),Z3066,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1142,Z1723,Z2260⟩⟩,⟨⟨⟨Z155,Z2386,Z155,Z155⟩,⟨Z691,Z3322,Z691,Z691⟩,(R u25 Z1342 25),Z1879⟩,⟨⟨Z263,(R u49 Z2532 49),Z263,Z263⟩,⟨(R Z907 u17 17),Z3608,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1454 25),Z2013⟩,⟨⟨Z345,Z2829,Z345,Z345⟩,⟨Z1042,Z3897,Z1042,Z1042⟩,(R u63 Z1560 63),(R u41 Z2171 41)⟩,⟨⟨Z556,(R Z3099 u116 116),Z556,Z556⟩,Z1180,Z1753,(R u41 Z2281 41)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u41 Z2289 41),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z565,(R Z3104 u116 116),Z565,Z565⟩,Z1185,Z1758⟩,⟨⟨Z160,Z2391,Z160,Z160⟩,⟨(R Z696 u142 142),Z3327,(R Z696 u142 142),(R Z696 u142 142)⟩,(R u25 Z1353 25),Z1891⟩,⟨⟨Z268,(R u113 Z2556 113),Z268,Z268⟩,⟨Z923,Z3635,Z923,Z923⟩,(R u25 Z1465 25),Z2018⟩,⟨⟨Z353,(R (R Z2838 u120 120) u127 127),Z353,Z353⟩,⟨Z1051,Z3904,Z1051,Z1051⟩,(R u63 Z1568 63),(R u41 Z2182 41)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2329,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z594,(R (R Z3157 u121 121) u127 127),Z594,Z594⟩,Z1233,(R Z1787 u33 33)⟩,⟨⟨Z183,Z2426,Z183,Z183⟩,⟨(R Z723 u80 80),Z3415,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1392,Z1924⟩,⟨⟨Z291,(R u113 Z2617 113),Z291,Z291⟩,⟨Z953,Z3697,Z953,Z953⟩,Z1503,Z2063⟩,⟨⟨Z398,Z2986,Z398,Z398⟩,Z1083,(R Z1603 u127 127),Z2221⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2349,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z621,Z3200,Z621,Z621⟩,(R u89 Z1273 89),Z1818⟩,⟨⟨(R u1 Z207 1),Z2466,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z750 u143 143),Z3493,(R Z750 u143 143),(R Z750 u143 143)⟩,Z1413,Z1957⟩,⟨⟨Z308,(R u56 Z2647 56),Z308,Z308⟩,⟨(R Z985 u81 81),Z3757,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1523,(R u105 Z2102 105)⟩,⟨⟨Z496,(R u63 Z3018 63),Z496,Z496⟩,Z1126,Z1643,Z2242⟩⟩,⟨⟨⟨Z139,Z2374,Z139,Z139⟩,⟨(R Z666 u73 73),Z3303,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1316 89),Z1862⟩,⟨⟨Z249,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z249,Z249⟩,⟨Z883,Z3559,Z883,Z883⟩,Z1437,Z1995⟩,⟨⟨Z331,(R u118 Z2769 118),Z331,Z331⟩,⟨Z1020,Z3856,Z1020,Z1020⟩,Z1545,(R u105 Z2145 105)⟩,⟨⟨Z519,(R (R Z3075 u64 64) u188 188),Z519,Z519⟩,Z1165,Z1728,Z2265⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2300 u173 173),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z574,(R u63 Z3109 63),Z574,Z574⟩,Z1190,(R Z1763 u97 97)⟩,⟨⟨Z165,(R u63 Z2398 63),Z165,Z165⟩,⟨Z704,Z3355,Z704,Z704⟩,(R u25 Z1357 25),(R Z1897 u33 33)⟩,⟨⟨Z276,(R u49 Z2577 49),Z276,Z276⟩,⟨Z928,Z3642,Z928,Z928⟩,(R u89 Z1478 89),Z2022⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),Z2959,(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,⟨Z1058,Z3910,Z1058,Z1058⟩,(R u63 Z1572 63),(R u41 Z2186 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z601,Z3168,Z601,Z601⟩,Z1241,Z1796⟩,⟨⟨Z187,(R Z2433 u127 127),Z187,Z187⟩,⟨Z738,Z3424,Z738,Z738⟩,Z1401,Z1942⟩,⟨⟨Z295,(R u56 Z2635 56),Z295,Z295⟩,⟨(R Z960 u17 17),Z3704,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1510,Z2071⟩,⟨⟨(R Z403 u80 80),Z2990,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1094 u81 81),Z1607,Z2230⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2359,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z640 u9 9),Z3207,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1289 25),Z1833⟩,⟨⟨(R u65 Z221 65),Z2473,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z764,Z3500,Z764,Z764⟩,Z1425,Z1961⟩,⟨⟨Z315,(R u49 Z2699 49),Z315,Z315⟩,⟨Z991,Z3771,Z991,Z991⟩,Z1530,(R u41 Z2118 41)⟩,⟨⟨Z500,Z3035,Z500,Z500⟩,(R u118 Z1131 118),(R Z1653 u80 80),Z2247⟩⟩,⟨⟨⟨Z148,Z2378,Z148,Z148⟩,⟨Z676,(R (R Z3312 u120 120) u127 127),Z676,Z676⟩,(R u89 Z1320 89),(R Z1868 u116 116)⟩,⟨⟨Z256,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z256,Z256⟩,⟨Z897,Z3582,Z897,Z897⟩,Z1441,(R (R (R Z2001 u40 40) u55 55) u167 167)⟩,⟨⟨Z335,(R u118 Z2779 118),Z335,Z335⟩,⟨Z1029,Z3868,Z1029,Z1029⟩,Z1551,(R u105 Z2149 105)⟩,⟨⟨Z543,Z3082,Z543,Z543⟩,(R (R (R Z1172 u24 24) u55 55) u151 151),Z1732,Z2269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u105 Z2309 105),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z585,(R u63 Z3120 63),Z585,Z585⟩,Z1197,Z1772⟩,⟨⟨Z175,(R u63 Z2402 63),Z175,Z175⟩,⟨Z714,Z3376,Z714,Z714⟩,(R u89 Z1370 89),Z1906⟩,⟨⟨Z283,(R u49 Z2590 49),Z283,Z283⟩,⟨(R Z934 u81 81),Z3649,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1485 89),Z2026⟩,⟨⟨Z382,Z2964,Z382,Z382⟩,(R Z1068 u17 17),Z1582,(R u105 Z2199 105)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2341,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z612 u80 80),(R (R Z3181 u64 64) u190 190),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1251 u120 120),Z1800⟩,⟨⟨Z191,(R (R (R Z2456 u40 40) u64 64) u176 176),Z191,Z191⟩,⟨Z742,Z3430,Z742,Z742⟩,Z1405,(R (R (R Z1948 u40 40) u54 54) u166 166)⟩,⟨⟨Z299,(R u56 Z2639 56),Z299,Z299⟩,⟨Z969,Z3729,Z969,Z969⟩,Z1514,(R Z2080 u120 120)⟩,⟨⟨Z470,(R Z2996 u121 121),Z470,Z470⟩,Z1103,(R (R (R (R Z1630 u16 16) u24 24) u64 64) u160 160),Z2234⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z647,(R u63 Z3230 63),Z647,Z647⟩,(R u25 Z1293 25),(R (R Z1843 u40 40) u164 164)⟩,⟨⟨(R u65 Z231 65),(R Z2483 u80 80),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z768,Z3506,Z768,Z768⟩,Z1429,(R u118 Z1967 118)⟩,⟨⟨Z319,(R u118 (R u113 Z2712 113) 118),Z319,Z319⟩,⟨Z1009,Z3842,Z1009,Z1009⟩,Z1537,(R u41 Z2122 41)⟩,⟨⟨Z504,Z3052,Z504,Z504⟩,(R u118 Z1137 118),(R Z1657 u80 80),Z2257⟩⟩,⟨⟨⟨Z152,Z2382,Z152,Z152⟩,⟨Z688,Z3319,Z688,Z688⟩,(R u89 Z1324 89),Z1873⟩,⟨⟨Z260,(R u49 Z2526 49),Z260,Z260⟩,⟨Z901,Z3598,Z901,Z901⟩,(R u25 Z1448 25),Z2010⟩,⟨⟨Z342,(R (R u118 Z2783 118) u120 120),Z342,Z342⟩,⟨(R Z1039 u116 116),Z3872,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u63 Z1557 63),(R u105 Z2153 105)⟩,⟨⟨Z547,Z3091,Z547,Z547⟩,Z1177,Z1750,Z2273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u105 Z2319 105),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z589 u140 140),Z3140,(R Z589 u140 140),(R Z589 u140 140)⟩,Z1228,Z1782⟩,⟨⟨Z179,Z2413,Z179,Z179⟩,⟨(R Z719 u80 80),Z3386,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u89 Z1380 89),(R Z1918 u97 97)⟩,⟨⟨Z287,(R u113 Z2613 113),Z287,Z287⟩,⟨Z943,Z3665,Z943,Z943⟩,(R u89 Z1492 89),Z2057⟩,⟨⟨Z389,(R Z2971 u57 57),Z389,Z389⟩,Z1076,Z1593,(R u105 Z2209 105)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2345,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z616 u80 80),(R u118 Z3189 118),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1257 25),Z1810⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z746 u16 16) u143 143),Z3447,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1409,(R u118 Z1953 118)⟩,⟨⟨Z304,Z2643,Z304,Z304⟩,⟨Z979,Z3746,Z979,Z979⟩,Z1518,(R u41 Z2086 41)⟩,⟨⟨Z479,(R u63 Z3005 63),Z479,Z479⟩,(R (R (R Z1118 u24 24) u54 54) u150 150),Z1636,Z2238⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2370,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z654,(R (R (R u63 (R Z3235 u55 55) 63) u64 64) u191 191),Z654,Z654⟩,(R u25 Z1297 25),Z1851⟩,⟨⟨(R u65 Z238 65),(R Z2487 u80 80),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z773 u80 80),Z3525,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1433,Z1972⟩,⟨⟨Z326,(R u113 Z2719 113),Z326,Z326⟩,⟨(R (R Z1014 u24 24) u148 148),Z3849,(R (R Z1014 u24 24) u148 148),(R (R Z1014 u24 24) u148 148)⟩,Z1541,(R u41 Z2126 41)⟩,⟨⟨(R Z510 u73 73),Z3067,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1148,Z1724,Z2261⟩⟩,⟨⟨⟨Z156,Z2387,Z156,Z156⟩,⟨(R (R Z692 u16 16) u142 142),Z3323,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,(R u25 Z1343 25),Z1880⟩,⟨⟨Z264,(R (R Z2548 u54 54) u178 178),Z264,Z264⟩,⟨(R Z908 u17 17),Z3609,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1458 25),Z2014⟩,⟨⟨Z346,Z2832,Z346,Z346⟩,⟨Z1044,Z3898,Z1044,Z1044⟩,Z1561,(R u41 Z2172 41)⟩,⟨⟨Z557,(R Z3100 u116 116),Z557,Z557⟩,Z1181,Z1754,(R u41 Z2282 41)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p649810 ok649810)

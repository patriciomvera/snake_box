import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s652023 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33484550841) (lf 3589) (lf 3589)) (node (lf 9928185473938954) (lf 102472) (lf 9928185473938954) (lf 9928185473938954)) (lf 6768137019150488) (lf 11968221721)) (node (node (lf 27015844485) (lf 213919) (lf 27015844485) (lf 27015844485)) (lf 7125357093) (lf 8471207455) (lf 6273380153014396956)) (node (node (lf 7189452631118980) (lf 199979) (lf 7189452631118980) (lf 7189452631118980)) (lf 16105367230090) (lf 29178039945) (lf 61459684)) (node (node (lf 9716666118187524) (lf 200019) (lf 9716666118187524) (lf 9716666118187524)) (lf 95925) (lf 28105874065) (lf 14656248365))) (node (node (node (lf 43324037) (lf 34022746332) (lf 43324037) (lf 43324037)) (lf 12489864725) (lf 65894059) (lf 33477209753)) (node (node (lf 4794436536768141323) (lf 216337) (lf 4794436536768141323) (lf 4794436536768141323)) (lf 15691170269828) (lf 21998972991544) (lf 34015124125)) (node (node (lf 21378702987) (lf 199987) (lf 21378702987) (lf 21378702987)) (lf 12942929384612) (lf 31595535051) (lf 27037223)) (node (node (lf 7388540423) (lf 217441) (lf 7388540423) (lf 7388540423)) (lf 64322229) (lf 8458639374389392) (lf 29138479))) (node (node (node (lf 39654023) (lf 64097) (lf 39654023) (lf 39654023)) (lf 15139397511308) (lf 16793229853) (lf 24951387)) (node (node (lf 10342373899) (lf 214297) (lf 10342373899) (lf 10342373899)) (lf 7661178405) (lf 11428727301) (lf 12773531167)) (node (node (lf 7259959083474570) (lf 209815) (lf 7259959083474570) (lf 7259959083474570)) (lf 8386960926004390) (lf 29715961485) (lf 65391305)) (node (node (lf 78361) (lf 218023) (lf 78361) (lf 78361)) (lf 50163351) (lf 6128983214411515924) (lf 32408969392))) (node (node (node (lf 5507387909) (lf 31769153) (lf 5507387909) (lf 5507387909)) (lf 21381328527) (lf 34006723245) (lf 65910427)) (node (node (lf 27555863179) (lf 217375) (lf 27555863179) (lf 27555863179)) (lf 7931189803) (lf 11477126249221638) (lf 24202299619416)) (node (node (lf 28097979017) (lf 218441) (lf 28097979017) (lf 28097979017)) (lf 23801975441) (lf 11759152057322510) (lf 62772939)) (node (node (lf 29165432457) (lf 207227) (lf 29165432457) (lf 29165432457)) (lf 8739115545) (lf 31239751) (lf 31780439)))) (node (node (node (node (lf 69253) (lf 32298555) (lf 69253) (lf 69253)) (node (lf 29435443867) (lf 122992) (lf 29435443867) (lf 29435443867)) (lf 16021035) (lf 11967697433)) (node (node (lf 27022144137) (lf 218023) (lf 27022144137) (lf 27022144137)) (lf 13569905189) (lf 16543263) (lf 34015131341)) (node (node (lf 6312697355) (lf 211245) (lf 6312697355) (lf 6312697355)) (lf 14641550885) (lf 54891145) (lf 28625445)) (node (node (lf 28629611157) (lf 209235) (lf 28629611157) (lf 28629611157)) (lf 16020021) (lf 32405562063) (lf 15195756111))) (node (node (node (lf 51714693) (lf 34021161148) (lf 51714693) (lf 51714693)) (lf 9998687764228108) (lf 8740173341) (lf 33477208777)) (node (node (lf 53287563) (lf 199957) (lf 53287563) (lf 53287563)) (lf 7394316839) (lf 13288409755824) (lf 114271)) (node (node (lf 23526186631) (lf 208179) (lf 23526186631) (lf 23526186631)) (lf 12942929381516) (lf 16109670602378) (lf 118439)) (node (node (lf 11691376151) (lf 200035) (lf 11691376151) (lf 11691376151)) (lf 8597930794895508) (lf 45389229140) (lf 32409243311))) (node (node (node (lf 43851399) (lf 62017) (lf 43851399) (lf 43851399)) (lf 15143559047308) (lf 25953662621) (lf 23893531)) (node (node (lf 10339228165) (lf 203035) (lf 10339228165) (lf 10339228165)) (lf 10418427941898248) (lf 30789702341) (lf 30257559199)) (node (node (lf 18693983049736) (lf 217409) (lf 18693983049736) (lf 18693983049736)) (lf 8386960790473870) (lf 7754883078391948) (lf 63279785)) (node (node (lf 11960332823) (lf 205173) (lf 11960332823) (lf 11960332823)) (lf 64843415) (lf 56994453) (lf 13097123361892404))) (node (node (node (lf 5509489161) (lf 199555) (lf 5509489161) (lf 5509489161)) (lf 29980704411) (lf 8879681321920668) (lf 16801642061)) (node (node (lf 27552717445) (lf 207141) (lf 27552717445) (lf 27552717445)) (lf 14373115403) (lf 27835862663) (lf 30257033937)) (node (node (lf 14317311564940) (lf 206155) (lf 14317311564940) (lf 14317311564940)) (lf 32392960657) (lf 29984921231) (lf 61707947)) (node (node (lf 14868143221908) (lf 210303) (lf 14868143221908) (lf 14868143221908)) (lf 25952612009) (lf 58569431) (lf 33485074103)))) (node (node (node (node (lf 68101) (lf 34023003835) (lf 68101) (lf 68101)) (lf 25140475531) (lf 50166459) (lf 16265818649)) (node (node (lf 7048439726935172) (lf 210183) (lf 7048439726935172) (lf 7048439726935172)) (lf 13569903109) (lf 25954184879) (lf 34016180949)) (node (node (lf 10607664647) (lf 220461) (lf 10607664647) (lf 10607664647)) (lf 10559440846080012) (lf 12234562123) (lf 125669)) (node (node (lf 28635904661) (lf 212315) (lf 28635904661) (lf 28635904661)) (lf 13912597) (lf 32401365705) (lf 29679151))) (node (node (node (lf 69127) (lf 61023) (lf 69127) (lf 69127)) (lf 21112892045) (lf 8740170285) (lf 30255977113)) (node (node (lf 44906123) (lf 197911) (lf 44906123) (lf 44906123)) (lf 7394315783) (lf 25953398960) (lf 13044067871)) (node (node (lf 23529856651) (lf 214327) (lf 23529856651) (lf 23529856651)) (lf 10633247847109670) (lf 14649955909) (lf 65397479)) (node (node (lf 24603603607) (lf 209251) (lf 24603603607) (lf 24603603607)) (lf 14970391) (lf 57257172) (lf 16524813913294))) (node (node (node (lf 6977933276680327) (lf 32830065) (lf 6977933276680327) (lf 6977933276680327)) (lf 12758824471) (lf 34006726301) (lf 58046155)) (node (node (lf 6047406597) (lf 211229) (lf 6047406597) (lf 6047406597)) (lf 44387977) (lf 15696547383940) (lf 29988069023)) (node (node (lf 36511685640) (lf 201031) (lf 36511685640) (lf 36511685640)) (lf 32392961709) (lf 15146256009356) (lf 17073360179368)) (node (node (lf 9855475836790792) (lf 207223) (lf 9855475836790792) (lf 9855475836790792)) (lf 7664849433) (lf 64334533) (lf 33484557013))) (node (node (node (lf 20573393543) (lf 203659) (lf 20573393543) (lf 20573393543)) (lf 29980704399) (lf 8740697631) (lf 13043542557)) (node (node (lf 23260895877) (lf 207143) (lf 23260895877) (lf 23260895877)) (lf 10492234943714826) (lf 22551818701892) (lf 30257295568)) (node (node (lf 3898878469) (lf 216397) (lf 3898878469) (lf 3898878469)) (lf 6767586187497616) (lf 7825252091006094) (lf 14657821229)) (node (node (lf 4168365579) (lf 73744) (lf 4168365579) (lf 4168365579)) (lf 25952610985) (lf 64863959) (lf 31779385)))) (node (node (node (node (lf 18106885) (lf 32815677) (lf 18106885) (lf 18106885)) (lf 15005851924106) (lf 50165419) (lf 33479307991)) (node (node (lf 11278859) (lf 220427) (lf 11278859) (lf 11278859)) (lf 23264053893) (lf 25683648159) (lf 34016180893)) (node (node (lf 6316367371) (lf 216367) (lf 6316367371) (lf 6316367371)) (lf 23801976461) (lf 12234561035) (lf 64342693)) (node (node (lf 77335) (lf 207763) (lf 77335) (lf 77335)) (lf 48589461) (lf 32405562057) (lf 14926257711))) (node (node (node (lf 18624007) (lf 32300607) (lf 18624007) (lf 18624007)) (lf 25408383629) (lf 16794286621) (lf 7896240252620952)) (node (node (lf 72205) (lf 206103) (lf 72205) (lf 72205)) (lf 24607806119) (lf 10353936901) (lf 24950351)) (node (node (lf 27829026447) (lf 198973) (lf 27829026447) (lf 27829026447)) (lf 5444222897720151054) (lf 11688643591178252) (lf 65392297)) (node (node (lf 28904862359) (lf 205711) (lf 28904862359) (lf 28904862359)) (lf 50164407) (lf 24422981) (lf 49421802604))) (node (node (node (lf 9802355207) (lf 32825921) (lf 9802355207) (lf 9802355207)) (lf 10069194215795726) (lf 25953655453) (lf 65912539)) (node (node (lf 21110266507) (lf 218397) (lf 21110266507) (lf 21110266507)) (lf 46486153) (lf 13845172807) (lf 15423149546654)) (node (node (lf 28097979023) (lf 211273) (lf 28097979023) (lf 28097979023)) (lf 25950510737) (lf 11759152057324614) (lf 28628523)) (node (node (lf 20574972553) (lf 199555) (lf 20574972553) (lf 20574972553)) (lf 8739121689) (lf 110167) (lf 34021419701))) (node (node (node (lf 27017941639) (lf 207763) (lf 27017941639) (lf 27017941639)) (lf 15281266963598) (lf 17071671) (lf 16801638989)) (node (node (lf 6062451602035844) (lf 214313) (lf 6062451602035844) (lf 6062451602035844)) (lf 25144153739) (lf 22551818700808) (lf 47540915300)) (node (node (lf 7121152517) (lf 216399) (lf 7121152517) (lf 7121152517)) (lf 30261) (lf 8389164117101710) (lf 16806894125)) (node (node (lf 12221429259) (lf 86056) (lf 12221429259) (lf 12221429259)) (lf 25952604825) (lf 111193) (lf 33485089465))))) (node (node (node (node (node (lf 5637) (lf 65385145) (lf 5637) (lf 5637)) (node (lf 9928185474463242) (lf 104524) (lf 9928185474463242) (lf 9928185474463242)) (lf 8738943295645864) (lf 16263720473)) (node (node (lf 27017941637) (lf 214277) (lf 27017941637) (lf 27017941637)) (lf 6050564613) (lf 16545327) (lf 30257034957)) (node (node (lf 7189452631906948) (lf 203051) (lf 7189452631906948) (lf 7189452631906948)) (lf 16105367754378) (lf 52792969) (lf 117349)) (node (node (lf 9716666119236100) (lf 202067) (lf 9716666119236100) (lf 9716666119236100)) (lf 95927) (lf 30253883081) (lf 16805829165))) (node (node (node (lf 51712645) (lf 34022746300) (lf 51712645) (lf 51712645)) (lf 12498254363) (lf 65894043) (lf 30255983305)) (node (node (lf 37558923) (lf 218385) (lf 37558923) (lf 37558923)) (lf 15692244011652) (lf 25954187953) (lf 7896515667400860)) (node (node (lf 23526186635) (lf 202035) (lf 23526186635) (lf 23526186635)) (lf 12117892221068) (lf 27836913291) (lf 122599)) (node (node (lf 11683507719) (lf 220075) (lf 11683507719) (lf 11683507719)) (lf 47532693) (lf 44629) (lf 32409245391))) (node (node (node (lf 43848327) (lf 64065) (lf 43848327) (lf 43848327)) (lf 15143559050388) (lf 5696917197384345644) (lf 24426059)) (node (node (lf 10346568203) (lf 217369) (lf 10346568203) (lf 10346568203)) (lf 7661177353) (lf 13576210949) (lf 24948255)) (node (node (lf 7259959083474566) (lf 211265) (lf 7259959083474566) (lf 7259959083474566)) (lf 8385998717799566) (lf 29717011085) (lf 65391273)) (node (node (lf 3361483273) (lf 219505) (lf 3361483273) (lf 3361483273)) (lf 64847543) (lf 58045141) (lf 125557))) (node (node (node (lf 9802355205) (lf 29672001) (lf 9802355205) (lf 9802355205)) (lf 25677346455) (lf 34006723229) (lf 113245)) (node (node (lf 27560057483) (lf 220447) (lf 27560057483) (lf 27560057483)) (lf 6320051723) (lf 11477126250794502) (lf 30257560281)) (node (node (lf 12114126772360) (lf 221513) (lf 12114126772360) (lf 12114126772360)) (lf 32392960681) (lf 32132404935) (lf 62772907)) (node (node (lf 29173822103) (lf 209275) (lf 29173822103) (lf 29173822103)) (lf 16257413673) (lf 22842903) (lf 31780407)))) (node (node (node (node (lf 71301) (lf 32290363) (lf 71301) (lf 71301)) (node (lf 25139951243) (lf 127096) (lf 25139951243) (lf 25139951243)) (lf 16021019) (lf 16263719449)) (node (node (lf 5921439234722948) (lf 220075) (lf 5921439234722948) (lf 5921439234722948)) (lf 13566757381) (lf 16539167) (lf 29719632541)) (node (node (lf 10607664651) (lf 212269) (lf 10607664651) (lf 10607664651)) (lf 8199099917) (lf 56988297) (lf 30722597)) (node (node (lf 24333593221) (lf 217429) (lf 24333593221) (lf 24333593221)) (lf 14969365) (lf 30253883025) (lf 15195756079))) (node (node (node (lf 51718789) (lf 63087) (lf 51718789) (lf 51718789)) (lf 9998691925767180) (lf 8202770973) (lf 29181186713)) (node (node (lf 40705675) (lf 205077) (lf 40705675) (lf 40705675)) (lf 6319001095) (lf 25953925304) (lf 25476699)) (node (node (lf 27821153927) (lf 217397) (lf 27821153927) (lf 27821153927)) (lf 89647) (lf 16109671126666) (lf 62770887)) (node (node (lf 9787172569755142) (lf 202083) (lf 9787172569755142) (lf 9787172569755142)) (lf 93751) (lf 110293) (lf 32409231023))) (node (node (node (lf 52240007) (lf 57953) (lf 52240007) (lf 52240007)) (lf 81439) (lf 34007775931) (lf 32290331)) (node (node (lf 6047408653) (lf 205083) (lf 6047408653) (lf 6047408653)) (lf 20348492073992) (lf 27567426181) (lf 30257557199)) (node (node (lf 18693983049736) (lf 222127) (lf 18693983049736) (lf 18693983049736)) (lf 23802501801) (lf 14321218848908) (lf 65376937)) (node (node (lf 7656974857) (lf 209269) (lf 7656974857) (lf 7656974857)) (lf 8668436978551958) (lf 58043077) (lf 34022484709))) (node (node (node (lf 9804456457) (lf 199939) (lf 9804456457) (lf 9804456457)) (lf 25677344399) (lf 8879474759260316) (lf 12506143261)) (node (node (lf 23260897933) (lf 208165) (lf 23260897933) (lf 23260897933)) (lf 7931188747) (lf 28911177351) (lf 15491736383696)) (node (node (lf 14317311564936) (lf 209227) (lf 14317311564936) (lf 14317311564936)) (lf 25950507665) (lf 32132404879) (lf 17211874710698)) (node (node (lf 14868143221896) (lf 211867) (lf 14868143221896) (lf 14868143221896)) (lf 25952611993) (lf 56995527) (lf 33350864086)))) (node (node (node (node (lf 3412485) (lf 34022995643) (lf 3412485) (lf 3412485)) (lf 29435442827) (lf 49641131) (lf 16263713305)) (node (node (lf 7048439728771718) (lf 211867) (lf 7048439728771718) (lf 7048439728771718)) (lf 10280715587439108) (lf 25954184863) (lf 30257031837)) (node (node (lf 6316368399) (lf 210223) (lf 6316368399) (lf 6316368399)) (lf 10562739380963340) (lf 14382045771) (lf 117445)) (node (node (lf 14589506955908) (lf 221531) (lf 14589506955908) (lf 14589506955908)) (lf 5552520258781464596) (lf 32405562061) (lf 15195741743))) (node (node (node (lf 18616839) (lf 56927) (lf 18616839) (lf 18616839)) (lf 29703354005) (lf 8740170269) (lf 33479307929)) (node (node (lf 53294731) (lf 200983) (lf 53294731) (lf 53294731)) (lf 13836766727) (lf 100933) (lf 25476687)) (node (node (lf 27824823947) (lf 217399) (lf 27824823947) (lf 27824823947)) (lf 10633245832530958) (lf 14654151243) (lf 63295177)) (node (node (lf 28898570903) (lf 212325) (lf 28898570903) (lf 28898570903)) (lf 16543255) (lf 109141) (lf 16524813913262))) (node (node (node (lf 70153) (lf 32830049) (lf 70153) (lf 70153)) (lf 12758824463) (lf 25953659565) (lf 65911515)) (node (node (lf 10342373893) (lf 212253) (lf 10342373893) (lf 10342373893)) (lf 23800924809) (lf 15696548432516) (lf 29987020447)) (node (node (lf 36511684616) (lf 204103) (lf 36511684616) (lf 36511684616)) (lf 25950510761) (lf 106063) (lf 120427)) (node (node (lf 9857674860046344) (lf 209271) (lf 9857674860046344) (lf 9857674860046344)) (lf 16255315497) (lf 55937685) (lf 33484548789))) (node (node (node (lf 22720877191) (lf 204035) (lf 22720877191) (lf 22720877191)) (lf 13078081645710) (lf 17071675) (lf 16802691661)) (node (node (lf 27555863173) (lf 208167) (lf 27555863173) (lf 27555863173)) (lf 25144679083) (lf 11546531175368712) (lf 30256771280)) (node (node (lf 7121154581) (lf 221517) (lf 7121154581) (lf 7121154581)) (lf 8456436047761552) (lf 8388202044427406) (lf 15195228749)) (node (node (lf 7926987291) (lf 77848) (lf 7926987291) (lf 7926987291)) (lf 25952610969) (lf 58568343) (lf 16271061561)))) (node (node (node (node (lf 4686138626356023301) (lf 16807934525) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 80413) (lf 50165403) (lf 30255984281)) (node (node (lf 11286027) (lf 211217) (lf 11286027) (lf 11286027)) (lf 30781297317) (lf 13150432353438) (lf 34015128269)) (node (node (lf 10611334667) (lf 219439) (lf 10611334667) (lf 10611334667)) (lf 25412589197) (lf 11618139153405450) (lf 60132005)) (node (node (lf 4167314951) (lf 211297) (lf 4167314951) (lf 4167314951)) (lf 64320181) (lf 30253879953) (lf 29150799))) (node (node (node (lf 18632199) (lf 13448829780671550) (lf 18632199) (lf 18632199)) (lf 29711743637) (lf 8201198109) (lf 8741146622273688)) (node (node (lf 6044260875) (lf 208151) (lf 6044260875) (lf 6044260875)) (lf 15829951401606) (lf 11427678725) (lf 12774579743)) (node (node (lf 6132957785691270) (lf 203069) (lf 6132957785691270) (lf 6132957785691270)) (lf 23802498703) (lf 11688645605233676) (lf 65397477)) (node (node (lf 28904865431) (lf 211313) (lf 28904865431) (lf 28904865431)) (lf 48590503) (lf 30718549) (lf 63299281))) (node (node (node (lf 5509485063) (lf 32817729) (lf 5509485063) (lf 5509485063)) (lf 10069198377858070) (lf 34007775917) (lf 58570395)) (node (node (lf 23257750155) (lf 210207) (lf 23257750155) (lf 23257750155)) (lf 48583305) (lf 10622373383) (lf 15353758981278)) (node (node (lf 23794621065) (lf 213321) (lf 23794621065) (lf 23794621065)) (lf 32397157039) (lf 11758050531118094) (lf 28087851)) (node (node (lf 24870465173) (lf 201607) (lf 24870465173) (lf 24870465173)) (lf 7664325145) (lf 23375383) (lf 17350658476212))) (node (node (node (lf 27022135943) (lf 208131) (lf 27022135943) (lf 27022135943)) (lf 15281266961550) (lf 8740691487) (lf 12504570397)) (node (node (lf 7188351508878468) (lf 216361) (lf 7188351508878468) (lf 7188351508878468)) (lf 31586604683) (lf 52793029) (lf 118501)) (node (node (lf 11416119813) (lf 218447) (lf 11416119813) (lf 11416119813)) (lf 30263) (lf 28105874121) (lf 15195216429)) (node (node (lf 12229294619) (lf 88108) (lf 12229294619) (lf 12229294619)) (lf 33470902953) (lf 13042495049) (lf 65400505))))) (node (node (node (node (node (lf 5639) (lf 17144231342264) (lf 5639) (lf 5639)) (node (lf 21381854859) (lf 105550) (lf 21381854859) (lf 21381854859)) (lf 8738461856125080) (lf 13042494025)) (node (node (lf 22722978441) (lf 215971) (lf 22722978441) (lf 22722978441)) (lf 13567808037) (lf 16545311) (lf 34016180955)) (node (node (lf 73231) (lf 204075) (lf 73231) (lf 73231)) (lf 88621) (lf 56988357) (lf 30726757)) (node (node (lf 21112367749) (lf 205139) (lf 21112367749) (lf 21112367749)) (lf 48852148) (lf 32401366729) (lf 122479))) (node (node (node (lf 39131781) (lf 17419646122172) (lf 39131781) (lf 39131781)) (lf 12498254357) (lf 96829) (lf 33479307989)) (node (node (lf 40704651) (lf 220433) (lf 40704651) (lf 40704651)) (lf 15692245060228) (lf 25954185905) (lf 8881884648548508)) (node (node (lf 27821153931) (lf 205107) (lf 27821153931) (lf 27821153931)) (lf 12942929384588) (lf 31598680779) (lf 126695)) (node (node (lf 7390113287) (lf 221537) (lf 7390113287) (lf 7390113287)) (lf 64318117) (lf 46677) (lf 32409245359))) (node (node (node (lf 52236935) (lf 62065) (lf 52236935) (lf 52236935)) (lf 15143559050380) (lf 5696917197384345628) (lf 24426011)) (node (node (lf 3896777221) (lf 220441) (lf 3896777221) (lf 3896777221)) (lf 10418427941898248) (lf 11406619798702596) (lf 24944159)) (node (node (lf 7259959083209862) (lf 213313) (lf 7259959083209862) (lf 7259959083209862)) (lf 8386960926004366) (lf 29715958413) (lf 65397449)) (node (node (lf 11951943189) (lf 221553) (lf 11951943189) (lf 11951943189)) (lf 48058007) (lf 56994501) (lf 16271067701))) (node (node (node (lf 9804452357) (lf 13519336232763456) (lf 9804452357) (lf 9804452357)) (lf 29972313751) (lf 34006719133) (lf 13043545677)) (node (node (lf 21110266501) (lf 198949) (lf 21110266501) (lf 21110266501)) (lf 14373640747) (lf 28911178439) (lf 30257560273)) (node (node (lf 14313150027912) (lf 203083) (lf 14313150027912) (lf 14313150027912)) (lf 25950509713) (lf 27836386959) (lf 65918667)) (node (node (lf 12664958429320) (lf 212349) (lf 12664958429320) (lf 12664958429320)) (lf 16257413657) (lf 31239703) (lf 31239735)))) (node (node (node (node (lf 71303) (lf 13308230401307706) (lf 71303) (lf 71303)) (node (lf 29434918539) (lf 129148) (lf 29434918539) (lf 29434918539)) (lf 15488539) (lf 16265818697)) (node (node (lf 7047339141565572) (lf 220421) (lf 7047339141565572) (lf 7047339141565572)) (lf 7125355013) (lf 25954186927) (lf 34015131293)) (node (node (lf 4165213703) (lf 215341) (lf 4165213703) (lf 4165213703)) (lf 14645746219) (lf 7614145052117128) (lf 26511909)) (node (node (lf 28628560517) (lf 210263) (lf 28628560517) (lf 28628560517)) (lf 16017957) (lf 32401366673) (lf 29679207))) (node (node (node (lf 51726981) (lf 63071) (lf 51726981) (lf 51726981)) (lf 5119330265992800268) (lf 16793237037) (lf 33477208729)) (node (node (lf 44899979) (lf 206101) (lf 44899979) (lf 44899979)) (lf 13836767783) (lf 25953925296) (lf 13044069919)) (node (node (lf 23529857679) (lf 219445) (lf 23529857679) (lf 23529857679)) (lf 8468059687) (lf 105037) (lf 62770855)) (node (node (lf 9787172571328006) (lf 204131) (lf 9787172571328006) (lf 9787172571328006)) (lf 16544311) (lf 112341) (lf 32139746991))) (node (node (node (lf 43855495) (lf 57921) (lf 43855495) (lf 43855495)) (lf 4167839247) (lf 25416260253) (lf 6237280849678341146)) (node (node (lf 10342375949) (lf 206107) (lf 10342375949) (lf 10342375949)) (lf 20348492072968) (lf 28641168005) (lf 30257557151)) (node (node (lf 18693983049736) (lf 204101) (lf 18693983049736) (lf 18693983049736)) (lf 25950510765) (lf 15146256012428) (lf 17074702895272)) (node (node (lf 11960332821) (lf 201079) (lf 11960332821) (lf 11960332821)) (lf 94777) (lf 64338645) (lf 34022484693))) (node (node (node (lf 9808650761) (lf 201607) (lf 9808650761) (lf 9808650761)) (lf 29972311695) (lf 97855) (lf 16801642013)) (node (node (lf 27555865229) (lf 200999) (lf 27555865229) (lf 27555865229)) (lf 14373639691) (lf 15834254773894) (lf 30257297624)) (node (node (lf 14317311563912) (lf 212301) (lf 14317311563912) (lf 14317311563912)) (lf 32397157033) (lf 32136601231) (lf 15195231821)) (node (node (lf 14868143220872) (lf 199041) (lf 14868143220872) (lf 14868143220872)) (lf 33470902967) (lf 56995479) (lf 33212181686)))) (node (node (node (node (lf 9710085) (lf 33750103226) (lf 9710085) (lf 9710085)) (lf 29442784923) (lf 49641115) (lf 6201181820950194200)) (node (node (lf 7048439728771716) (lf 214279) (lf 7048439728771716) (lf 7048439728771716)) (lf 10280715588487684) (lf 25954180767) (lf 34016180941)) (node (node (lf 10611335695) (lf 213295) (lf 10611335695) (lf 10611335695)) (lf 10562741395018764) (lf 10623424011) (lf 117413)) (node (node (lf 14592728181380) (lf 205149) (lf 14592728181380) (lf 14592728181380)) (lf 49640117) (lf 30253882001) (lf 29152847))) (node (node (node (lf 6036999) (lf 56895) (lf 6036999) (lf 6036999)) (lf 25408386701) (lf 8740166173) (lf 33477202585)) (node (node (lf 53302923) (lf 202007) (lf 53302923) (lf 53302923)) (lf 10351222039006726) (lf 11428729413) (lf 13044063775)) (node (node (lf 23529856647) (lf 212283) (lf 23529856647) (lf 23529856647)) (lf 10633247847109646) (lf 11688645605233732) (lf 63295145)) (node (node (lf 24602029703) (lf 221541) (lf 24602029703) (lf 24602029703)) (lf 14437911) (lf 23374405) (lf 16455422287022))) (node (node (node (lf 3359904263) (lf 32830017) (lf 3359904263) (lf 3359904263)) (lf 12758822415) (lf 25953659549) (lf 58046107)) (node (node (lf 10346568197) (lf 215325) (lf 10346568197) (lf 10346568197)) (lf 46486181) (lf 101959) (lf 15423150599374)) (node (node (lf 23794622089) (lf 206151) (lf 23794622089) (lf 23794622089)) (lf 23802499729) (lf 12771432007) (lf 29153899)) (node (node (lf 9857679021583368) (lf 214393) (lf 9857679021583368) (lf 9857679021583368)) (lf 16255315481) (lf 64334485) (lf 34021427925))) (node (node (node (lf 27015844487) (lf 205711) (lf 27015844487) (lf 27015844487)) (lf 15277104901262) (lf 8740695599) (lf 13043538461)) (node (node (lf 27560057477) (lf 211241) (lf 27560057477) (lf 27560057477)) (lf 23533541003) (lf 22549804648456) (lf 52837)) (node (node (lf 11416121877) (lf 210255) (lf 11416121877) (lf 11416121877)) (lf 8457467242565776) (lf 8389164252632206) (lf 15195228717)) (node (node (lf 12221954587) (lf 79900) (lf 12221954587) (lf 12221954587)) (lf 33470902965) (lf 64859799) (lf 13237654830231608)))) (node (node (node (node (lf 37032581) (lf 6849877879488034876) (lf 37032581) (lf 37032581)) (lf 3899402765) (lf 65896123) (lf 33477209801)) (node (node (lf 19674635) (lf 213265) (lf 19674635) (lf 19674635)) (lf 24338844293) (lf 98881) (lf 29718059677)) (node (node (lf 10615528967) (lf 220463) (lf 10615528967) (lf 10615528967)) (lf 25412586125) (lf 11618139153929738) (lf 118375)) (node (node (lf 7390114327) (lf 213345) (lf 7390114327) (lf 7390114327)) (lf 49638053) (lf 32401363601) (lf 29150767))) (node (node (node (lf 4722237929827078151) (lf 64121) (lf 4722237929827078151) (lf 4722237929827078151)) (lf 29711743629) (lf 16793233965) (lf 8740665182752920)) (node (node (lf 10339228171) (lf 211225) (lf 10339228171) (lf 10339228171)) (lf 15829952974470) (lf 13575162373) (lf 24950303)) (node (node (lf 7258857692533894) (lf 205117) (lf 7258857692533894) (lf 7258857692533894)) (lf 32123999887) (lf 11688645605230604) (lf 63294153)) (node (node (lf 14730435571334) (lf 213361) (lf 14730435571334) (lf 14730435571334)) (lf 48590487) (lf 24422933) (lf 63299249))) (node (node (node (lf 9804452359) (lf 31777377) (lf 9804452359) (lf 9804452359)) (lf 10069198377858062) (lf 34007775901) (lf 65910475)) (node (node (lf 27552717451) (lf 213279) (lf 27552717451) (lf 27552717451)) (lf 6486041818646664) (lf 13843598855) (lf 115297)) (node (node (lf 28089588361) (lf 214345) (lf 28089588361) (lf 28089588361)) (lf 32392961681) (lf 11759150042745870) (lf 6525512327493358634)) (node (node (lf 29165432469) (lf 203131) (lf 29165432469) (lf 29165432469)) (lf 16255314473) (lf 24948295) (lf 17075373451444))) (node (node (node (lf 20573393541) (lf 209815) (lf 20573393541) (lf 20573393541)) (lf 7824008685366414) (lf 17071663) (lf 16801634845)) (node (node (lf 7189451020506244) (lf 219433) (lf 7189451020506244) (lf 7189451020506244)) (lf 25144678027) (lf 27030030985) (lf 120549)) (node (node (lf 11422415381) (lf 221519) (lf 11422415381) (lf 11422415381)) (lf 41085856820) (lf 30253883085) (lf 16805841485)) (node (node (lf 7926986251) (lf 89134) (lf 7926986251) (lf 7926986251)) (lf 33470902937) (lf 13042495001) (lf 65399513))))) (node (node (node (node (node (lf 34630798340) (lf 128635) (lf 34630798340) (lf 34630798340)) (node (lf 25140476571) (lf 114784) (lf 25140476571) (lf 25140476571)) (lf 95803) (lf 13042493977)) (node (node (lf 27017945737) (lf 216325) (lf 27017945737) (lf 27017945737)) (lf 7124306437) (lf 16543279) (lf 30257034909)) (node (node (lf 4165213707) (lf 207147) (lf 4165213707) (lf 4165213707)) (lf 8199099941) (lf 52791945) (lf 28625477)) (node (node (lf 24334643861) (lf 206163) (lf 24334643861) (lf 24334643861)) (lf 92725) (lf 28105872017) (lf 29679211))) (node (node (node (lf 43326085) (lf 34022734012) (lf 43326085) (lf 43326085)) (lf 9996488740972556) (lf 8740173357) (lf 30255983257)) (node (node (lf 44898955) (lf 198933) (lf 44898955) (lf 44898955)) (lf 85543) (lf 25953661617) (lf 8881678085888156)) (node (node (lf 21378702983) (lf 207155) (lf 21378702983) (lf 21378702983)) (lf 12942525941900) (lf 31595009675) (lf 118471)) (node (node (lf 11685080583) (lf 197987) (lf 11685080583) (lf 11685080583)) (lf 64318101) (lf 46679) (lf 32409243343))) (node (node (node (lf 39657095) (lf 62049) (lf 39657095) (lf 39657095)) (lf 7753502233798796) (lf 25953662637) (lf 24950347)) (node (node (lf 6044260869) (lf 197915) (lf 6044260869) (lf 6044260869)) (lf 20346478020616) (lf 28642218693) (lf 30257559247)) (node (node (lf 74257) (lf 215361) (lf 74257) (lf 74257)) (lf 8386960926002318) (lf 15146256012484) (lf 65397417)) (node (node (lf 7656975881) (lf 199029) (lf 7656975881) (lf 7656975881)) (lf 64843431) (lf 64336597) (lf 13097123769010228))) (node (node (node (lf 9808646661) (lf 197891) (lf 9808646661) (lf 9808646661)) (lf 29972313743) (lf 6768412433930396) (lf 13043545629)) (node (node (lf 23257750149) (lf 204069) (lf 23257750149) (lf 23257750149)) (lf 7930664459) (lf 31058662087) (lf 30257558225)) (node (node (lf 7330463521249416) (lf 204107) (lf 7330463521249416) (lf 7330463521249416)) (lf 32397157037) (lf 32136601291) (lf 65918635)) (node (node (lf 14863981684872) (lf 213919) (lf 14863981684872) (lf 14863981684872)) (lf 16255308313) (lf 6165082517614136342) (lf 13167217497123894)))) (node (node (node (node (lf 36244612) (lf 34023003867) (lf 36244612) (lf 36244612)) (lf 29442783899) (lf 5660817894048289818) (lf 13042487833)) (node (node (lf 7048438653193348) (lf 222127) (lf 7048438653193348) (lf 7048438653193348)) (lf 13567805957) (lf 25954186911) (lf 30257031885)) (node (node (lf 6312697351) (lf 216365) (lf 6312697351) (lf 6312697351)) (lf 14645746213) (lf 104011) (lf 12533622444951588)) (node (node (lf 28635902613) (lf 199001) (lf 28635902613) (lf 28635902613)) (lf 16017941) (lf 30253882057) (lf 29679183))) (node (node (node (lf 6907426824589445) (lf 61039) (lf 6907426824589445) (lf 6907426824589445)) (lf 9998691925764108) (lf 16793237021) (lf 33479307977)) (node (node (lf 53288587) (lf 208149) (lf 53288587) (lf 53288587)) (lf 7392742919) (lf 25953923248) (lf 25476695)) (node (node (lf 27824824975) (lf 210231) (lf 27824824975) (lf 27824824975)) (lf 10629947297647630) (lf 12502472261) (lf 64868007)) (node (node (lf 21380804231) (lf 207203) (lf 21380804231) (lf 21380804231)) (lf 14970407) (lf 112343) (lf 32138698415))) (node (node (node (lf 52252295) (lf 49729) (lf 52252295) (lf 52252295)) (lf 8463857175) (lf 34006726317) (lf 58571483)) (node (node (lf 10346570253) (lf 208155) (lf 10346570253) (lf 10346570253)) (lf 44388005) (lf 15695473642116) (lf 30257553055)) (node (node (lf 36511685644) (lf 209221) (lf 36511685644) (lf 36511685644)) (lf 23802501777) (lf 15145852569740) (lf 16523604365480)) (node (node (lf 11960332809) (lf 203659) (lf 11960332809) (lf 11960332809)) (lf 8739122729) (lf 58043029) (lf 34022484661))) (node (node (node (lf 9808654857) (lf 201987) (lf 9808654857) (lf 9808654857)) (lf 29980704407) (lf 8740697647) (lf 13043542605)) (node (node (lf 27560059533) (lf 204071) (lf 27560059533) (lf 27560059533)) (lf 10492234943190538) (lf 102985) (lf 30257297616)) (node (node (lf 76309) (lf 215373) (lf 76309) (lf 76309)) (lf 32397157009) (lf 8389164252632262) (lf 15195231789)) (node (node (lf 79387) (lf 205185) (lf 79387) (lf 79387)) (lf 33468804761) (lf 58568391) (lf 127609)))) (node (node (node (node (lf 18098693) (lf 129661) (lf 18098693) (lf 18098693)) (lf 15005851399818) (lf 65895099) (lf 30255984329)) (node (node (lf 71179) (lf 210187) (lf 71179) (lf 71179)) (lf 24338846373) (lf 25684696735) (lf 30257027741)) (node (node (lf 10615529999) (lf 215343) (lf 10615529999) (lf 10615529999)) (lf 10562741395015692) (lf 12234036747) (lf 64342725)) (node (node (lf 14592729229956) (lf 206173) (lf 14592729229956) (lf 14592729229956)) (lf 48589477) (lf 32401365649) (lf 29152815))) (node (node (node (lf 10235399) (lf 48703) (lf 10235399) (lf 10235399)) (lf 29711743643) (lf 16794286637) (lf 8741146622273736)) (node (node (lf 7118946179815563) (lf 205079) (lf 7118946179815563) (lf 7118946179815563)) (lf 10351222040579590) (lf 13576213061) (lf 25476639)) (node (node (lf 27824823943) (lf 217403) (lf 27824823943) (lf 27824823943)) (lf 10633247847107598) (lf 11687544079550476) (lf 65392329)) (node (node (lf 28896996999) (lf 212331) (lf 28896996999) (lf 28896996999)) (lf 5588619561984085014) (lf 23374357) (lf 123505))) (node (node (node (lf 5507387911) (lf 32825953) (lf 5507387911) (lf 5507387911)) (lf 10066995192540174) (lf 34007775925) (lf 58570443)) (node (node (lf 10346576397) (lf 217373) (lf 10346576397) (lf 10346576397)) (lf 44386953) (lf 11697689159) (lf 15423150595230)) (node (node (lf 28089589385) (lf 209223) (lf 28089589385) (lf 28089589385)) (lf 32392961705) (lf 14923112007) (lf 28628555)) (node (node (lf 9857679021582344) (lf 215971) (lf 9857679021582344) (lf 9857679021582344)) (lf 8739121705) (lf 8600134121523348) (lf 34021427893))) (node (node (node (lf 22722974343) (lf 206083) (lf 22722974343) (lf 22722974343)) (lf 15281266963606) (lf 8740695583) (lf 16802691613)) (node (node (lf 27560065677) (lf 213289) (lf 27560065677) (lf 27560065677)) (lf 31587130027) (lf 22551818701832) (lf 54885)) (node (node (lf 11415071237) (lf 213327) (lf 11415071237) (lf 11415071237)) (lf 28213) (lf 8389164252630158) (lf 16806894157)) (node (node (lf 7926461963) (lf 80926) (lf 7926461963) (lf 7926461963)) (lf 33468803737) (lf 8670640305179798) (lf 33485089497)))) (node (node (node (node (lf 39129733) (lf 34021423805) (lf 39129733) (lf 39129733)) (lf 8194897429) (lf 49108635) (lf 29181711001)) (node (node (lf 19682827) (lf 215313) (lf 19682827) (lf 19682827)) (lf 15692245061797) (lf 17070649) (lf 34015128221)) (node (node (lf 10615537167) (lf 197939) (lf 10615537167) (lf 10615537167)) (lf 6626779844921484) (lf 29448051403) (lf 31247911)) (node (node (lf 11685081623) (lf 215393) (lf 11685081623) (lf 11685081623)) (lf 49638037) (lf 32405562001) (lf 14925209135))) (node (node (node (lf 37556871) (lf 64113) (lf 37556871) (lf 37556871)) (lf 12940374255756) (lf 16793233949) (lf 112219)) (node (node (lf 6047406603) (lf 213273) (lf 6047406603) (lf 6047406603)) (lf 86569) (lf 13578312261) (lf 24948303)) (node (node (lf 7259957204161670) (lf 207165) (lf 7259957204161670) (lf 7259957204161670)) (lf 6697148857535630) (lf 27567950477) (lf 63294121)) (node (node (lf 14730437144198) (lf 215409) (lf 14730437144198) (lf 14730437144198)) (lf 50163367) (lf 22317589) (lf 63283889))) (node (node (node (lf 3359904261) (lf 31777345) (lf 3359904261) (lf 3359904261)) (lf 10069198377856014) (lf 25414687389) (lf 57513627)) (node (node (lf 23260895883) (lf 215327) (lf 23260895883) (lf 23260895883)) (lf 87595) (lf 13845171719) (lf 25475673)) (node (node (lf 28097979021) (lf 216393) (lf 28097979021) (lf 28097979021)) (lf 25950509737) (lf 11759152057324558) (lf 65920747)) (node (node (lf 24870465161) (lf 205179) (lf 24870465161) (lf 24870465161)) (lf 16255314457) (lf 24948247) (lf 17350251358388))) (node (node (node (lf 22720877189) (lf 212229) (lf 22720877189) (lf 22720877189)) (lf 84517) (lf 17071647) (lf 6273380153014397004)) (node (node (lf 7189452631906954) (lf 220457) (lf 7189452631906954) (lf 7189452631906954)) (lf 31587128971) (lf 56988359) (lf 120551)) (node (node (lf 11422411269) (lf 197971) (lf 11422411269) (lf 11422411269)) (lf 93877) (lf 32401366733) (lf 16805841453)) (node (node (lf 12221953547) (lf 98368) (lf 12221953547) (lf 12221953547)) (lf 33468797593) (lf 16263720521) (lf 65399481))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x598d12644092ea4b68ac22af8a7a597c9b626b965b2888a2a52656534028e623df8fda590c92625755eb2e78b9a0f4900a39895e90f2d64252b83ca3798dde3138d922d843cb0f287e61f5870a225891e3df89590f2cb122cc964252b964a5948c4e3738b620f283621c288ae595cf7e25843cb59296560f2965a1d3873e414565b1c2892625784ee13d86b610484260cb801209f5657592965622b870a249895e13b84f61ad842601f827d595c95624a904e33084ea01f827e005811d594d64a52b8dda3648b62594964e0f556535928362137870a22b8955593c3d200f83120c7811e006807e591564b225891e255564710b870a24984e5590cb562d78c3636683663768de234c8b322c496420f583d200f811e0cb801a01f870210b84e9590c7e61f5870a225891e25684ee13d86b6108827e004807e0cb83cd58fc2d20b6824203f4d1334d8d122d8515b43c915958ec9c600392a24ed90d5556caf655656373e79633230905158bc22608a962d55cc0da0a84aff2bf957158bd40a4fe8afe3d586a23e052534948b5243e931158ad24a1be56271c288a2588cf9e414561f26283064a690ea455561b577913d511d4461be559f567848212484125418b620d88c5a0f4424f090824d585cf5a4fe51c744791c543dc00e43e90f5584c9b627b560f24c8709582c6fa37c924a581d3724d652bf44492bd580c7ca51d54470039446492468b1a293f9579ce723a18c5a3fe95e638055ff43b93324d755fb3168f9a2eb55f7389899d509d42650155f357593f957bd1c24bcd3824bc55eb0d88fd9579cb624079041578c25a0b155df4eb92b915cc6961a3868a15c85e61c255db2bf9409575ce6a39f8e021b18f4a17b86821678645574c04215155435508301573cafe2908a95572d58a44d55c71be90fa49455c31b080fe16b85f6191406b12d84ba01a800e43390d643490da45391660c08b460d5553754d830156fd3d64ba54d70f495021bf879253555bb3e788c2411551354480e20b655b717b93f956cd3b24d355af2b89409532c0e253255ab56793e5093c24e00740ff03980fd567cc420d983d1544c2d20b68242532443b05c843a544959e4fa82de0f7848234c941a3498d0e2d8847e55a88aa53b8fd352587da3f454df24994dd569d5064fd559f4ff951210e93ea0f782de05c959d531ce6253154275099409568c2a219a950e44d559f1208d32566d086506547b5048f824fe947a4fc519b4cc9199565c22a0a8548b5229411564cb3250054c31ca8822530558f5358742402558b4f591b5561d12644d555310095522d455834fc85724fe552327c952155fc556197557b437800d55dc2a253fd4fe25055733d58f81553c00e100954e4374f4f3d18f4e380556f504940250294673e08f463d3946555ac89222a8709467d0fa467475b0ce84be1d683a9559d39e4c143470d183a9558c5ee557ce7e39a8e014acd2ea4f592b1556ca3e2a64c233078c22555d54a50055534c1954f4e79191552ce8a5054b3b2ce94013a5ce964fc554748f86f9550d15654fd446003545f39e945d23bc8ee54ec34a12f55372d4914e4ec92fd51ecf523d2947954cc3ce1de83d954bcf523d28e0154ad3b2463411304493f1549ce8e4fc55233a29401547d38245054ff53f9141546c3620f455130b7817210e93ea0f7847e503951222e908250651f74e091f5545d4d65055513503909e4ff550f4f5922503fc0fe007550b464939e491550722f889a1c255030f483da020837d53fd3824a454fb4eb918147fd11e47f4fd33f494d553dc7d60dc94e553cd4ea53bd07a50553d34f593d153ad49653554e730d83d1538d3ce4f254df3438d262d8837636684ed536c10250054d74028b9a3888fbd534c9260d887d613b83d2533cc9e2e18bd22d854cb03e801d531ce7638054c31dc8709042c10a4fc54bf46393b245348031c0870620054bb256896224789261fa870952dd4b63788dde342949552dcd92366949652b8de552ccde23778caa52543870e1838a27c54af3488d0a2d854932cd8d3250a48c721a949214a923e4ec91c9228c8c6228870952ac3320b78386529c3ca4f9549730c9495528cf96414549f0b882ea512549b25c896a512c00e5128b51276ce4e27654973128b61524c86621486f9523c252091801d175c5d608c8669522c0d20359402521ce924fc54833918a9a2a88ec23898e0151fd4764fc547b39f8e0139bce8239b8e0151dce8e505546b5058e8a3a3946951cd1ae487d382487546f4f392d951ad3f20379401519ce7a38054633e09411517ce66380545b4d78df1515c5c219a538f4ec938d3a5ce9650054533418b61385c2260a74e0b3828e1618b544f00390f243b48e32388941512d30a511d37243954431f487e21c2543f3d293f950ed33a50dd3ce469543330b8c462d8542f3178c6650093e603783ad50acc5e37954272908a99508cbaa1d38fb9507caf62658ade291801d278c15e295406727c89e201989c5) (ReplayFast.packedGroup 6 0x2abd3fe50194121ad86da1b393fa4fc93f62ab94164178f931f3819e0348bf252b8d322ec8c2e4fa94020a9913644f9126442912e46091f24ae83aa0eb859627b876a01b82e20ba855a0d6916645b90da43a90d64c092a60038b5227183f228a821617181412abd4124ff86ce4fd819e1b693f203486b64fe8dd233193ee52d94965068c7e3438f064fa88820a9913644e9126440925e4699216115845e18a813620684060b882e60ba919243890de491930600386fa2d485561e883423f2890e1db4aab4f993fe5018dba5048ff63788dda2cc8b12331940250280d63e98f921ad86da1b393fa4fc93f608b819e0a6913644e913e449910244292264b691f24ae8aaa41b906635c8d7e19a866e17185ca155855a5268a7a3c18f024328df256c93d92aacc261f389ee1668aaa2ab8a76184906e19a4f934f993ee3fd8de22cc94020358b125028dda5018fd25058c2653793f259f87ce2568962236892624a880a4fe870e08b8f4241e906235f941a34c93ea066829a44d913e449910a489918247c92ba4ea866e0eb83aa16689f23fa855215582ea386835a3e4938e4584fd352e966255a8fd21c28896247882a13b84f2023837a2d58b5e3534fd359894ba1fa8fd13e9d4124fb93fe3fd8de237694065a094163e98926247870a1fa8f7e52e8fd31d096522d78b5655a88ae3534fa750494064fb93fe3fd8de2376968250593e62cc94020358b125028cc636e8fa650690ca52b8d324f68bb24fa90d2066934e3f494ba22b889659887093f4c6b61b382a64fe93f644d913a08b8f4244991024ba92da2b08abe26c89b62888a2628a8df25268f0229e4fa74fb8ff63788dda501968250593e62cc94020358b125028cc640b8fa62d58b5e3538fd255a94ba1ad86da1b393fa4fc93f608b95ea0678f0625a829a29e946e44e4fd32d786fe3f44fa74fb8de2376968250593e62cc94020358b125028cc63e98b623438caa4fa84ee13c819a02393ca59883795a0cb325008b125028f7e4f98c2603594de4fc967e25688da24a93fa08b8f4241e941a52b8d322ec93ea06682a644d913e449910a48992ea4ae866e2af89f2155965959fcfde59f8926247870a22b905d59fc95e1ca880a1c1877a13b84f632a846e055842d537d67a417d07a5064ff750193ee4f98d523668d9e3648b625028ff63728b3250080d63e9941a5379416309952641793f259ed67622b88961c294425905677258895a2479441417d3e603594163099526506857e4e493f6067905d4e4c8b6258895a41489263ec8809417c7ce0358c26549941a2d982a644d913e59991264428a224ba91f24ae93aa166859627b850a140854e26c96762af8f2a4178df23fa935a3e490ea4e45677082822e4fe892a1a3867e2568f4a3d4882640a8e023ea9041599d13644f912644292ea47c92ba16689ee27c850a26c89b626b949a2d48a2a085930a2af90ea3ca965f4d68df1549c6b61b393fa4fd822e3d0819e0a6913644f912644292ea4ae8ac22af965e27c54df3e696521fa87da1c288964144fa70358b664fb907a50595264fc95ea52e96623e9879a1fa94de1c2566324987da25755eb1ad86ce4fe93f608b8f420678f060a6913644e912644092ea48592da2b08abe26d89ae2888a2a5268b5229e930a40c90ea18b90e6141800d537c0d655a888e4fa93f60668cfa3c182a644e91024b68a7628994dd4d5d35637c4fa703596523e9870a2478956257956a4fa819a33e93c9549c6da1fd895e59489262478fa61c24ff74fb8d9e5028d923668b6235494063798cc634994ae2e693ea506907a5058e8a50094c63a98ff6402879a1fa87da1c29526537c80e06693ee03493ca52e884a22393f63c182a644e913e440910a46992164b691f2115845e18a8a761658c9204e82e2101919246590e243a90de482800e15585e14f2c6b61b382a64fe93f644d913a08b8f423c196613fdce623fd8fda1bf8706249895625786ce235446736794090f2c3ca1fc86da258895e249891e1c288ae506907a51d43cb50183ca506846636493ca3768c6653b53cb3648c7e2d783ca5068cc63438caa4fa94de0d894ee31987fa37893ca1c2891e3df895d4f2c3ca50694de57a87e60d793f24f88de20f68b322c480a6047940250280164f284f225786b609f53cb06688da24a93fa08b8f4241e829a505913644e965244991023e1874248992ea4b693ca258866a19b86ce15593f63c188821718a7a40e949a416965726b8ac157ac7e60ee873e5958de1537c4ee249891e1c287e641e94163198de20f4874e594446750183ca50693f24f8966657a8b6230d83663768d4e59b96760c38466537870959dd4f653996731f9870959bc91e10384ed57ad3e24fc83ca50696663138dda57a966b1fe94ed57ad4ee2d595e9599cd523668d9e2d8940a313907a50587fa57a8de62cc940203696523e98baa0f48362137870a257895622386b622493f64fe93ea0678f0608b8f4233e829a44d913a)) (q (ReplayFast.packedGroup 6 0x1a493f94ead24a43c935f379935b2d69432313812543cc1d643c524b22680ee2d6807e007804600e803e2eb9496505849223288b2506912f42a93fd226c1be226912e2cf84822e48de544bc1be226924a44b534f12f84ba0cd954d497c33a0cd9445492c312120512f00680164928119226c1be059889a2c98a99226c1be05590f22d6912e50c8899492ce92045512f006801603b811a313831257d8bad43ccb3e1b482d1226c01a00580ee2268bae0c48de62cc8b3e046489b06f8de600680162cc8b3e267811e14d924903bcb5a2e38baa03b90f21208492541889a44b8b322cf925e1f783d2567836a10c80163a3811d497c8b24ff88ca50690aa505524b005801a058811e1b1864544bcb8e37950eb43a965d43ccb8e43c8de62cc8b3e3a3812504ad5ca12e412704a801204950f303b8baa1248e2249250ef0d690db2d491663edd3b64c0476337c95fe003463708b88fa55d463335c8d7e2d440ef10d8b66029817200e81be07b81d600794064f8806203b93e649785be18c86364ea94164f2940204a8c263888e6a3808ea63b185ee3b393fa3e0904e2c48fb6502870e08b829644d913e449910a44b91824ae89ee27c89b226b896e25c8df2374934e4d4935a4d790d243690ea43c914e459930a43b83062d4800e0e983ae05087620ff83594f2cb323888e663808ec63e053ab3a38e8a04a53932cc8de5497c0ee00e81d6497812a3888e8a505938e49286421b390924ff538f1d28545497c5ae1b18e223a38642492c7422328fb5479d0f227990ee25c800d43ed0fa479523f1be835a49093b6459518f0a5913644992ea40ccac22af89b2201c9ae37446a3179867d03bc03a06f801e01f808207593e205c8baa2e380a603b8fea1a89506226846a22c87721f784e64ff903250546a32ea84860f787362e38de63768b12354940a20186ce1a882a64ff93fa44d822e44991b6463840e4fb88f612e518f1c287de3e8d09250548072ea84861cd88061c287de46348071cd870620d883e25688063e88546190518f2d68e223ed854641386423b39029458cabe438c29a56192e9437c6a250450cb15b86fa47693b649050332e68baa2e38b5a10c8de62c981f607e84863fdc8ca42a94193fac3d20f680823f2c03a0074f930f493e5374ca222898dc72d48df2367d6064c24aaf3c98f712aacffe3888ea1233c79a421941a24e9042414884a20b872a23389421c2909223688fa1dd94164fe94c617b8681196c172067858319493f50f2ce4227b43434fb940636e94124f893fe0f293e62aa8aae3e493fa36794963178c7e364940237780d62c4940a1608dc652e9662247884a55a8fa61c293ea4fd88ae5068f0633e8341160d3e6035822e50493fe1b393f6067829a44f910a4ae913a44092da485913644992261b693f23f78bf23d08fd2418865a1e687b61be923e49290d243a93da43990ca374858227c866e25a906e57a4dd33c1862e189884a40c85c62558a7a236897219b8556003465b08b93fe50486da4fc86ce4fd819e0a6913644992263d090623f4913e44291f244e91024858fde3fd86fa140858a21e941a4328dd24f78fca43a884a3fa865a188487b3c1887a18b5063154890e19b4ff73d0822e50493fe1b393f6067829a44f910a47c913a44092da44d912648986da4fc923e49290d243a93da4328f063fa906e57a896a33c8a793fad35a439866a19b85c61728556156800e37c851e1664fd3170890619a4fcb25590024144dd3249891e25196221c24d9f50493ee4ff8f924fe8bf24f99416374943250080d63f286da4fc87ce3fa8d9e3f44feb50493fe3778b123f4d40a1b693f21b393f6067822e0a6913e44292ba27b89ae5498d723f44fcb50593ee4ff94123f28dde5378b12502907a50593f24f987ce03593fe4fb941a3fd93f606782a644f910a4ae89ee26b8fe93fdc8b6256896241489261cd88093facf4208b80d606782a644d91264ba8fd235c8a222af4fd344f910a4ae89f225a91f2165855644d91264898f4208b9666526906e17186693f2d3e603594163548d9a3678b625028b6608b907a3d0941a59e93f24e487ce4fd819e0a99136599912628892ea2af4f9324a86b62568dc65058dd23e48d9a3738b622e3907a50688963e090423d290293e4d4161ad892a256895e1ca94de20287061de84ee13d815610b88ba4174dd32d68b5e3648c7a2cc8ddd371c95a257872a525966230c8d921c2882a3f24aaf2aa93e64fb93fe50194123318dc63748aae3e494b652594b231794ba5988c325068c7e343940221293ea0358fa64fd8f060d093fa24a8fcb13b84f202383790d0c19a0a9913644e9126440925e46992164b6845611782e20b982ea18b862a29e8e1a17185c2101918e46490d243891ca43792464c1800e1be8b523f2890e149834215587a21db4fa722388a61c24f933748dc64f993ee50594de59f93f22568962249891e24a880a1cb93fa41e941a3e493f61948f82190814e3b18605) (ReplayFast.packedGroup 6 0x2d594ae50684ee212887218f93fe25887d61f9895a20c8709200c03a07d44ef03c8b322cf8f4a04980ee347940634993ea4f8819a3728b5652b941a33188a613b966a4ff44ef0ef879a4f880a60a9913a450910244491a64a4845625083de23684ee23f93ed1a8c6a24fe467b25891822574103447918903cc0f23998f4a04880f63e08f4a3a28e6603d8b5603b94ae5068d26040803a53b94c639d8ec636786421ca811620088d1045c7da3e941033918f4a3a280f604094165318e763b1864a191872a57441033d281164f880f603c8fde0408ea24ff8e2a19e82d13d2c5b63a2c0f6229c0ee2d594ae5068b5a3a289622578fa6229878653c4e930f983e25114e8f0cf905d3a2c1024ff4e6b4c28b51399c1164f880f603b8b8653281b630182d20928b5a2d58e8d367c72e15144eb13a93ed336c4ee4fb411704580ee2e18de1045c0ee03c828e03d8b5652b941a2e78b8604093fe0458cda3d38e7653b4cdb03d8f81045cb5a2d58d9e36d85ae049410303b8b5652b959903dc0ee2d594ae50686ce4ea40f303b8d264fa8d1e5018b5652b941a02981024f8819a045801200680f603c81f64fc93e63a28e7a39994163808cda1b3912d336c7ce0a9913e3e0910a3b191f219184fe166411703b8b5652b941a045940a51986ce33693fd045c0ee0408b5652b941a2e78b862a98e8a50590aa4ff86ce3e08e463a48e7a3808d9e3b18e6a0454d9f2d68b563788db64d7891e13789261c287e60f4411304493e5040c0ee03a810200786d206d8c063678b562d68b863a3cdb63784d9f1b49465336d0aa5524c0709082d12a8c33e30183a924cc96627c45a33d285a11f2d5124fb468f56182a51a1ccda0fa8455194d1164b046333f989f117bc6fa5428405168c5ee1a140ef2d6868e1688b8a04680ee2c98aa22a394b20718ec229545af4ac8931046cb124f640ef50185a23138bf203b93ea1a38e92500811a03f93e23e894de2c485ae502434342a834116bcb6606686c602985ae55786463a995624fe822e3d0829644f910a4ae90e627c896e4638df23678631046c5a2313868e3a48016006811a2cf81b653745a32d68b563798b123768db61a386c616889324ff87ca421941a194904e1c2902255747cb1b189324ff87ca1c2889e5664e6b010803a19149333e996751f2d59a194cfb258c45a337680ee4fa868e3798b3e4f88d522c994060668b125028e92500857e2d980a61d585a223689324fe822e3d08296463916244d8dea288912648992ea19b8ac226d89ae15a8b523ed91d9168c68e16d868e03b8de62cf8b263a487ca16886c63e885ae19447cb1a386c64ac93fe03b8de62cf93e22c98b125028e92029884a16893e63e88e8e57594164fe87ca18d45a31a38b560d88e8e1688e6a3f587954acc7d259051832498fa53e8c03a3e881f5439c9b227b4efb3be90d325b8a793e8c01a046468f2d693921a381262cf8de62d694965058b8e1b48fa23e0505f2d4930a4dc8336439800d3e8cb5a460905d3ddcac24ac89ed384c9b226b880637492ee51b8a7530ac3ea0f89499233d46e4ad48072af88062b0467b37e8f82191865219e888e181468f50093f203b93ea36e8b6602983823138de63768b3e2c48b2635493e250294060668f7e3dd92da4ff82a644f9142442911247c9292541951a30a93fa3e8831e1a383d21cd88cd1a3c4da137868d30ac2a644f910a4ae91f244d91264ba922608b8f4223e866e1558ac22af918e26b8a2225b8e122d489f216692fe1f190d24c78c293e8d3ca1a085ee5318fa1546d3f2029854e0218e52165811e15d879a00f9519541cb5a2d58db54b6cb5a2d5950636d4e1344f910a4ae913a44092da25b8e121458a7227a8a2a28889ae512504b4129419541c89a3138b5a1b3935e13884de24796461f9964d4d7c95a25787d63e9535b26b8bb627b524b2a89405460d052410889e3af9029433c68e4fe4ff7433800d048c0160068121226c016006811d03bd24a43c80ee2c493da4d740ef49290f23fd80ee549941a2268b5a5679182118846a2eb94964d694161b1950610c8836256912d541c6c611a9526506967644b518303b95265069182541924a43c95b203b952650684860c481261b196764ea54774fe93cb24b960d460d40a49290f24f88ff656c940205c80a64fb822a57f82de0c493e604993ca0a5913e44291820eb8c2651d55ff56780ee549941a2d68bae525941612188b244b559f56c959d57ac95a4ff47df1f787ee1c255b32d6939350c9391567cff607b803a57d55874479149553c9324fe4ff703b95265068ff64f98312124950722c93ab42193fd3fdd3aa2cc924a43c838204986c63fd93fe22c895a541848a20d9441549c8ca4144ff749290f24ea8b320e081261b18e8e50585ae3fd86514f2c6c61e693ca541c8b225853ab4ea94df52c85ae1b18e7e39a8e023b1864552cc6c63e053df1a193f94f6c6c639f8f4e3e053cb58093fd294cae22bb8ec22944693))) (q (q (ReplayFast.packedGroup 6 0x2c593e12ced4122ce93e12c6d4124f88b1a5024c7b3f79421182cfde3f5454b3f789de0e08c7910dc60a152420718284360a38a5a08141f710d8a5a0a381f524ed3fa52393e11bac60a15f828e3db893a1ba41ff10d860a296828e07f4e9f2778f6e15f8e9d195c6563db8f653efd02e3ef453f15f860a14f499f29689de2674fbb3f78fb92b9cae650246831a093f9124c4924fa4e6f5058e6e50049e32a989e13dac6562a98f6910bc43610b448f12393e9121c4864fa447f11f93e9120c4824fa448b12293e9180c60a180539356d93f517dc5f64fd45eb4fd85ea4fe45fb17e93f917fc5fe4fe45f317c93f5181c65618150474119419410d042506457715f857519dc6764fe457b195857924dc65612589350dfc4960df48d710d902e18288d5202cfde15f8382202489f506889e4fd488f4fd888e4ff45e74fe85e64fd489750688964ff50274099419107c41e4fa442b10a93ed134c4d24fb494b25293fd251c9464ff491b4fe891a4ff49234ff89224fe44df13793ed135c4d64fb44e313893ed4d7d54e4fb492f4fb892e4fe492b4ff93ee24a93f9249d3fe24993ed247d3fe24793ed2b7cade5024aef2bb94092bccaf250249935018992500531f501940a5079401263d4062639401266c99a5004997501899650049f727d9401402d00a50543db0f693e50f5c3d64f9495f25793fd190c6424fd464f19393f5414d052506504f4139419192c64a4fd530b50594a2506496325893fd255c9564ff495325493fd2d0caa63db89de296828e2d0464719193f527ec9fa50042bb0ae93e10abc2ae4f8410750081064f943c30f093e5043d4024f8810e4f952ff53693e103ed3e203e93e50adc2b64f845a716993f1044c11250040e74f880e64fc42c30b093e1049c57e0e0828e27781251b9c6563db828e15f860a1b9454715f8545150c57e18285413a8cfde277857e3a84e9b15f8fde3db8e994bad40e50b941529fca7e5014a4f2939405295caa62954a4b2929405291d4062919409047c28e277857e04742031828436296820107cc436182828e07c41fb1828a5a0a381f909ecaa60a3849609e427719584960a3827509fc6562a9828e09f428319584960a38aa60a042c70b193e113cc4f24fb44fb13e93ed13dc4f64fb42cb0b293e10b5c2d64f84aeb2ba9409269ca5a269432f10d832d0cac3820ca432710d83820c949a327789a130ed40230e941530cd40e30c94150ddc3764fb43674fb83664f948b34ff93f622c93e922fd3ea22f93f5232d3ea4fd88ca50648b750693fe22d93f5078d3f607893e9075c1d64fa41df50193e207793f51b0d3f64fc86c24f846974fe93f61a593f11b3d3f64ff86ce50446cb4ff93e21b293f51a6d3f64ff869a4fe41eb4fd81ea50141cf4f881ce4fd469f4fd93e21a793f936dcaa61258db50a2c6562a984960a2428719584962a9828e0a146e3195893a15f828e18286e10b4c2d24f842cf0b393e10b6c2da4f852db50593ee52e93fd079d40607993e92c0d4064f88b025024afb501940e2be9409071d40607193f506ed40606e93e1074d40607493e12cad4065038b2a4f84b2350494022c894052c9d4065048b265034b2f50493e22cb94054b0d416525940d350cd424fa4a832a094052a2ca8a5014d235038d225064d3f5068d3e4fa4d334fa941a34c940d3d7d41a52b940d341d406341940d34ed40634e93e934dd40634d9419347d406347940d2a1ca865014d2b501940e34a9419351c4362968dba3514d4b36e902e10d8d49346d41a34693e9345d40634593e934bd4064fa8d2e5034d975028d965034dcb372940d373cdce50344ef2a98dba12584ed368d3ee3689409369d3ee3699409136c4da4fb446750384664fb4d9b4fb8d9a5034d934fb8d925034de7379940d375cdd65034de3378940d353d02e10d8a5a3534f5b4fb941650694b650346b74fe93fe1ad94111a9c6a64ff46b34ff93e21ac93f91b6d3fe50486da4fc46df50493e21b793fd36acf5a3d78e01139c4f61398cb636a41d74f881d64fd52bb3bc8ef6350d41a3509405494c2a60a780d208986a548ec2a60a780d208b86a74fc86a64fe518b3138c362d8518303680d25008c6331893e5451c0d60a9512f2c18c5e37851272c18c62447cde23798d9652b51171c88301444cd2a3188de5442c22a0a7510308b8fd1438ccb240a4fe74388ac13f2c7ea1f687093d8ce463d845ab19285aa1934fb752b8ddd3e8d1a64f3917d3e0c55a15587612b8ca462b84f4b44792393a2c8fe399c22a36284bd36cc9ca2b843cf0f393e536bd3464514b330518fc9256cd1e51448d32c78dde3788d0650c437b0de809a13948a70b681d209382d5200d2521be437b13984f22f9837918fc22624595a113bcdae2d78db10f4c62a18b85c21728502142960903dc7d659c40f313993ed03bc0ee2e18b9e03c8b322cf8f4a226812603d84ee010801e02083d238a8d9d13bc0ee3478d2603c8b3e2cc8f4a226880204993ea) (ReplayFast.packedGroup 6 0x59e93ed3fad3ea4ff966e4fb4f4f50393ea4fd93e243c941136cd40a36c9401296d40a3d394110d0d41255793f10a3c28e29683425034a535028a5a29443833fa93e50dec3820de93ed51dd4764fb46a31a893f53e9d3fe3e993f5545d41a4fd95264fa45af4fd93fe4fb85ae4fc411b50493f64fc940a046940d168d4124fd85a24fe4c074fb8c064f8467b4fd93fe19e93ed4acd3fe4fb92b24fc55134ff93ee59d93f1542d3fe506964a4fb48a74fb940622993e103dd3e603d93fd256d406256940d048c57e2778382048489b15f89de0a38899234d40650388d2500550750593e657e941915cd3f64fe85724fc5503505941a58d93f553dd4064fd962e50454c750494c650554f350493f257c93f503fd3e203f93f1532d3e253293e553bd41a4fc941657993e553ad402502955a50154e74f893f258f93ed537d4164fa962650649db27789d9536d40a50495ce50154d74fd93f257093e12bfd4124fe940a2bf94051f2d3e61f293e140bd3e24fe95e24fb4497505849640b94d64f954d350595aa4fb54bb505941a56e93f5344d406344941952dca5a27795f5093d3e209393ed52cd3e6125950152bd4125489415528d3ee4f994d24ff549750493f64fe95624fc54934fa956a4ff548f54c93e5521d3e64ff94f65034c233089411520d02e50594ea503547f40b951551ad02e5639415519d5a64fa54534f994e65034f535048f524fe5443585940950fd43e5044f475028f46504501f4079419408d022506447711d93e90c8c3224fa440f4fa840e4fb44134fa84124fb4fab3ea94193fbcfee5054ff33fc94153ebcfae5064f975058f9650644c313093ed132c4ca4fb44c713193ed19fc67e4fe4f9f5058f9e5064fb33ec941922ad3fe22a93e910cc49610c431b0c693e50c2d3e60c293e90c4d3e60c493e90c3d3ea0c393e50c7c31e4f943170c593e50dcc3724f9435f4f9835e4fb43b30ec93e50d8d3e60d893ed273d4022739409400d00250547d74ff87d64f947f34f993fe1fc93f11f9d3e61f993fd1fbd4161fb93e51ffd4164fc87fe4f943bf0ef93e51fad4161fa93fd1f6d4161f693fd0edc3b64f943c70f193e51fed4164f987fa4ff543352094053fecffa5054e835058e8250045b716d93f139cd41639c93f1401d0065054fff3ff941539dd41239d941539ed41239e940150bd46a5044e635048e6250548c350688c24fd48af50688ae4ff48a34fa88a250648bb50693ea22e93fd40fd03e506446f11b93e9253c94e4ff48934fa88924ff542b505940250693ea4f894925034a0f2839401281ca065004c6b500941631a93e5508d55650445374fd85364fc459f16793f114ec53a4fd4a1b28694013a1d3f23a194153a5ce9650545bb16e93f114bd3f214b93f514cd3f614c93f11f8d3f21f893fd1f4d3fe1f493f1507d3f251093fd042d3e604293e11fdd4164fc87f64ff4e7f5048e7e4fc53db51f94114f2d40252194112a5ca965014a9f2a794050dac36a4f9436f0db93e503ad40203a93e1038d3e603893e1105c4164fa442310893ed109c4264fb440b4fa840a4fb4acb2b29409133c4ce4fb4adb2b69409091d3fa09193e1094d3fa09493e1095d40a09593e1092d40a09293e1090d3e209093ed098d3fa09893ed09ad3fa09a93ed09bd40a09b93ed099d3ee0999409096d3ee4fe825a4f84d275038d264fa4f9b5058f9a5064c575008c564f94c5b5058c5a4f94c4f4f98c4e50349cb50289ca5004a435028a425014ac72b194092b3cace5024ad32b494092b5cad650249d350089d250249d727594093d5d40a5048f564fe427350293fa09c93ed097d40a4f8825e4fb42b30ac93e116cc5b24fc42ab0aa93e11aad3fa4fc86aa4f846d34fd93e21b494111afd3f64ff86be4fc50df4fd90de4fe4f7f3df94113decf7a50446af4fe94121ab93f11aed3fa50486ba4f846d74ff93e21b593f11b1d3f650486c64fc4d0f5038d0e4fa4a3f5018a3e5024d8f5028d8e503441b10693e92a6ca9a5014a8f2a394052a4ca9250153ab503941650a9401376cdda5034ddf377940d318d402318940d0eec3ba4f94a0b282940130fd3e630f9401310d3e6310941530dd40e30d93e530bd40e30b94013f7d40250c940d285ca165004a032809401319d4165038c664f94c535058c525004c4b5038c4a50549ff27f9401311d40e3119401317d4025038c5e5054c7336e83822778c7131dc38236e8fde31d4c6f36e89de3f78c6d07bd3ea50181ee4fd41db4fa940607693e111ec47a4fa447311c93e918ec63a4fd446b11a93e906fd3f606f93e906dd3f606d93e10afc2be4f8446311893e9072d3ea07293e106cd3ea06c93e1070d40607093e9342d41a342940d284ca125004b0f50093e22c394092c1d40e5028b065004af750194022bd94092c7d4065038b1e5004b3750394022cd93e13f5d40e56494112c2d4125008b0a5024f6750495da5014b13504940e2c494092cfd4125038b3e4f84b17503940a)) (q (ReplayFast.packedGroup 6 0x24a86895e8c7ca06e94c95e4c7d624997915e7d5ea258891e03d579b09a801d549c1c25495797253949225197930d8879534ecd3a3458b615e3c36213d578b24a82724335787124848a0c2840a0074267099801d5e0cb322b9577f2918ae55decc9e2d857775d3911234291815dcc552165576f5d3895a30d8d96378576b2638b615a3d6865a38fdd417caa241783a959cc85659c576714085995d8c33e35884bd5d7c34e12f575b57a895e22580f55d5c7f225856d35b48dba1f49491480d3b6480575322b88961c2574f3798dde36391815d2cfde28651b711584ba56291a1469d5ea257872a2358706202517b45f917a4f393d646991b65d1c2e211748cf29e88ce27c5743258895e20889361bf88d55cfc3aa0eb833a0cd82e60b89445596ca765968a795c6c96a27c403f34b803d2e9cba607481ba24e96b353282d52e9c2da0b48246532448326a8bed00fc07e2e9828a007803e01184822a48cbe5c64ba705781562a496b22e984815cecdde3798bd215297372d68db5224d6d203d891a22495e95ccc92224680f61c288ae258572f28d83564b2916b4e791695cad6865a391815c9c55a15496095b4c9625b4895d5c8c8da257529b4dc92995c7d0620f4571b12084922a4889229184315c5c0d20a9569736496955c4c2d60b681ce093570f073801d4c3d30e2d4570b1dc880a1c089355c1c33a0ea570319e80f6223891e57a56ff2f48cae2d856fb17986495b7d6da03d888e5b755b31b388b225895ea03d891a20c822656c829d5bdc8b257a476329d8a7a2898a2a25b89721d856f319e81164b656ef38685995bac8b24b656e722c89615b8d6da3db81165b7c91a57a56db258895e2488fa55b5d43644e56d324894915b3cf9252c96cb2fa90095b1c0d20a456c34b992234a592215afc62a55391395aed67a24689223db949225856b714292155acca92120805626856af15685955aac2da0b5814608080120a256a701f8289485d21618b52274f59226590d64219a51b746d922612e866a19b83e21728f815a8d69a4b08d0e5a7cd92377569b3798de23498d0e5a5cd9a2d856935a192c25a3cd0e5a2cd8e37756873798de23498d0e5a0cd962d8567f1fa896159ec95e57a87da52443072df802e0c14c8f3248c8e12c56772169673170862959bc50221e524f49386f9557c0a6557566b1048cd9599cc9e32d8485598c30e3e4565f06782a5594c48a121804a0ca564f1078489384ce122b0564b00e8201485c59a48593ce47b55471e885954ecd3b255154ab02994a93fdd3b23fd564728e95672d495664b2564319b85ca552563f3e496370cb96330f5803e3e4562f0998ae9589cc6637956233638b61581c91e581561722e8961583c9624f8950a22b8709581c9261c2560310495f557fc50a1664c732e18c722d78d4557ecd6e245822612e55f71228486012938d47cd3ae47c55f337f8ea1563c8261814e3738d89a148cd38248c414f427814d3b5ca423b54cef38a8545053ccc633b88b6414814e190864a013857e579414f3318cee22d904e41495e65748016053857e1604cef3318ce633b95f222c864a16095e657d95fa1818dfa3b48a9e016958d57ec01605a81622a68a9e1238b2238d8ba626855f722c883e12255f33398cee07b55e742393d9578c74a38c8435576c91a2488709575cc7a12355d33b3884218155cf3308431570d39219241e306f81e2007559306f95912ccc07e2cc55bb50f8ece1a055b72e889a156cc17219255ab507892225455a70f594a62e4832d567d0e240a8cba2bc559b2d68fb9564c5ea192457f38c857d563c5461d18491436d0da0d5556b5258649558c22a2af555f03680d231a83d5497c0da50851430a4913a45093ce4e091a6470845e11584be0b982e20f8925d396ce5a15d555b4c28ca641140a30cc854e02855573079421553d3ce485554b1718f810c9cba60c95533364918154bcbe63d75527079801d548c9662a3545f26a8a422b7514b4a5914a0a7543b124814a121541b5188e7e296541734a941350c9461503c22e0a7540b3eb93e9501cf5e4144d3f34f8d1a2d8540342493d94ffc1b2072801d4fecf4a19b53f751893f339e9519314ca7a25a8c514fbd1ae4b8d3824b853eb41190523299029490d3b649086f9276cae62ba8bde27653e750e845d314ca7a29d896e3744c3b30e8c522d8538f1d38baa0ca52bb05c819e0658d421224dbb57a896236ac91a5074aa75028daa4fe44e72a98dba13993ed494d2ba4fa523b49493fd462d23a4ff51834f9918a503512f460940d449d40e505940a44b9401447d3e6506940250391265025113502941a447940d3f2d406506940e4f991125004f6f5058fca4ff4f633db8aa63d845ab4fd85aa4fc4fb75038fb65064ae35018ae25024d9f504945e500457f15f938d2aac57e36741174ff93f60459415277c57e2778aa903bd4124fd80ee503551b504952e4fe47df4f987de50553e350593ee59893fd43cd3fe4fc941a) (ReplayFast.packedGroup 6 0x5789812319962653297f2347808e0f583ce1fb832d604c86a2cb97ca3d0823e24593da50b87c225093b64a292864a3855a154954e54391f20f4866a18485994e9d08634a51770d58fce45d93a5603c2ce2cb9086505580b34b941110dcd8e4b0403f0b38b2e424946239193663da8dfa3a8803e07681d206e81de57880fe0b5809210d98061fc44375d08d2a10d58075ce94d741e8d2900fcb2e42482ce5188e464d98f6a37e8ea20b682d250594d600f85b65d053674cb936607495e209282d60229802365895a2b358033778a8256b558f291958d5ffce2638897ed5fcc0e20b557df0b880ca0eb417f171817e18a42cf2cb82ce42397d125dc3e252742cf5f7909e0b395e201881da07781ba0748d6e2cb891608f8f4242394624f694c63a98ebe3b090825fc97fa3318d123708bb24d293423d291c64bc92be19a84ba2af85c60fa97b628d80ce4b289f225d92455fed0425fdcf962a357f32fc8c1e1fe96b2532808e0f557ef4108a8e4148cba20bc82e40a57eb1ef97e70b983ad5f4d46250f94c50b3cb2e5f482ce4239082504946234d8e765318ec22a5804626857e329094c55f7cb2e42397c95f4cb2e5f4908e2e557db38989a12e5d4125188e76531951a3b08a962e589a25f5c01200582895f4cb2e5188ad62968e262a557cb5188e762964a0f2cb8a0e3674a4f01180422a597ca1914a0f03a92fe283801e2938a955f2ced25f2558f191958e16042470b682d209180fd328c3ce1f9832d278ca9632889e20b457cf30d8de145ed1b645e83e20f9973d5f2cca229557c72d58b5a2e28db637557c308a817207b910a44d958a54395be12e866a558813a0fa83e63ad85de28d97bf4b3920d5eec8b641457b743d92d628d57b34e4950222d854619057af5b68dba1f48fa55eacf6e254576b3798dde32b92c14d8c07e4d84f973e68f9626853af34a8afa28f8a424eb574b2728db22f48a195c4cce23338b51593c01200681f1578c1d206e801d446c5020b987b644695ab47d8599564cf720f4957b488938910dc5ba38a95e210d88ae41440370b8850600d53d741389624f595e953bc8ba59e904e25893d720e8f6d4f3c4ba12f83e20f9833a51153b719b859647c922d092c256092801d4ebd2c23758d962d88f9a438d042414882e438539f2de92f54e0ce6a2d4953e45d820e0f8829e44d958a12e84b224483554dcc36e0da8b62524964e1c2441710587094dbd2c24cb536b3638a3e56b532f379932e37853670b482da2b582560928a964d8c04600753570b482da095824a4d4d2fe0074acf3658ace3638b622e28a8d4d1cc5e375531f3658ace4d14e8706282e20a496d61174baf4b08de12b4cad22eb8e862b789ca2568a9a2a38146014801d3a1cbae28f8aca3f7931e2864baf025808e2eb4ad33658ad2363895a2d88bef2638a8d2ebcade28f8a423f78a1a389898e3808bee2d849cf3a189d227389ca25693520548a3e2908a7e0078fde2d88e020128e222eb53532568aea4d1ca8e36397693a1caee2b98d8e29f974939cce8639c8e014ccd2f639a945a145953d4cbcd9625653274c88aee2ba89d22728a46007895a26592494c8cd96363895a2d8898e492531b2b98a3e29f8c3e28641c707181ea0074e370168e353b5cb8a4924c5738a843530fcc5630f8b61352d31a2a58a9a26589922638d4a3278ca62b78096273801e380815a3b5531b28f8a422b28ad24c58d4a2d8924a30f89924c78e020238bef3928bed4c5c98e3158a194c4c2562748ae64c3ca4239b4117257811657a530731094ed0a3d0a20a353031a995a94a0c8ca564515f4a0915d475d28247551774a091754bdd3324c352d34cc932d4b3d3324b452ab4cc92a945cd33245c52a74dc92cd4a5d3724a951cf4dc91cd482d37248251df4dc91dd49bd39e4d552474e792451bed39e1be526b4e79579496d3b649651334ed9131003d3b600351534ed9151050d29605040374a58035499d3464bd51b34d191b1441d38244151234eb912101ed3ae01e50d74eb90d53aed3ce3ae4e1f4f38e1d326d3ce326481f4f3881d43fd3ce43f4bcf4f58bcd443d3d64434ebb4db8eb9387d36638752634da8e1d37cd36237c525b4d48df1326d32232652574c98c992f3d31a2f34b834c58b812d4d3122d452474c18b5144cd3022d4481f49a881d44ad26e207476f499876d448d2621db47274968725446d2561c946fb49186f9050d132050407b44a8079443d12201e4037446803543fd0fe00d51074438035435d10600d400f435800d1b1c6c62308702500941e25842871f281b653297110a0c286006828153bcd1253b51033d091014bacbf24ba57335cc97593f2cb1e3f2555b3e5955956ac70656a55934379591175c90217548c71c688c55dbcafa5db568f2c1968d5b4c6a65b44dbb1a98db95b7c69a5b756e31a696e15b6c69a5b6556f1ac96b951ecb0a55b45af1af85ad2c8cb2251845a343785a1445c6ae51e432700a9115015c0560c957a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2a18b262b48d2a50594623918bda4694ad34218acf0b38a862c98ace50594624698e862c9834239f8ad1469cd2a2c994c63af8ec25ad80522a34e872a18b265188e4634a8bdb3a895f25ff4acf2b3907a4f64aff08b8d8a2458abe2b0866e39984ba324813a26c89b61da8a3615a90fa4b54acf2a18b262b39462546907a39d4acf00f82ce0368ace2a1822e3d082a244d913e562950e56f91f257791024188afe4c98d8a2458e662af8ac212e95a24d689b6324813a1728a365bb92ca166916a1be87b60d54aff0b3803e0368ace08b82a244f95de2a18b262fc89f22598afe5318c325188ec22568a8d2bfcace0b38a862c989e327894612b3ca862c9941a5188afe2968f463888e262f68ace34a97ed2f6ca862b8cb264cb4acf00f82ce2a1976e035983a2c994624f78f0a2968e062b88ace3774ae35db8cc634b895a341888246997423658bda2f588da2478ae208282923a1922644d4ae313a8ae210b53272c98de23798d9a2564ad33af8ec25fc48ef49a88ee1be46031808569273cad227393252c8cd9658842cf2a18b262c892960b391ce5088d9e3af8ec241e97f1602cc6237953df2a18b2600f81720659809234c8d23668d922568fde379477f085953d17fc01a17f81464f7868a1df857561ac8aa1f9830e1d44a872a198674239421618c4ea13d883610b585f32497b5616c9ca27d8d122a358573e0858d612c59a165850a3e057b343a945a39a83fe51356ef141850251153d749182f649a513348c91c1338ca0e6039449333c7f62544a874278a8515cd47615c4a873388cce42393da42088b639d94c65469392518864a07a8a865ec4dbf25485e63db4ce3427908e00f8ce203693d9338d08e60e8f42359803e08b8cce42088b605382a254793423708c1e5e289165f0863e16f8649333d09e579803e4239132036983a42093d606582a6547934244f95de47c913656f958a44e943635996ee1fe978a08a94c63a98ce22fd8c0a3338dbe476984a49192f64b2984e2b08ab641a98532e58a35333c22a35980da06582a644f91f244d95be333971249192f643e92ca6138ab628d80060029381613c9b226d945a1429847166858e1d7856d338d4c63a98d6637089ee52b8ce233389b226b89b64e092f625e94595bbd08e60e8d66579803e44c80da42093d606582a6547934244f95de47c8c1e3708ce233394c652b89ee3a989b226b89b65c492f643e945a14296ee16387a215b53d722e8d42414904e5318ffe408895224894dd44cd09e4f54dbf1fe978a35a98462fd8c0a36f9132612c3ea12e8456236884a254584737089ee3388cce26b91314f5c03e423983a08b95e603690823598f424f581960a98fe6458913644f951e26b89b6562950e53e934244090626118c1e370971257197e71ed97e5611c03e5e2863e24595fa17185ca12f83ea5cb53d722e8d424f5584346792d560fd476098868960ecf665f255675598a3553cd47653c549714b94961915817605835560dc60215b583316691f244f529f0a9913e53e91f257797ea0eb97de16689f20ba8e1a262852a475929d60bc3da5298bda0df4c07301934160ac8ba57a561f035971644f94fa47c95de1f389f20eb859a5bb8b7e00b850258754ab52a84bd609c42e03c582338a858157ccdfa57c581f0d7801d606cda23698b61601c4d2121578b5d6979e5afc9265d4468f1a392c54d9c32e004827d4d8cf565e251cf37e8df63da4ca30d683a5301d2be27b4b2f3578d562004a4f10387091cad62a473852505dc21205d85c65af829d180c00e47640ff26b8dc500fcb2e00f80fe22980ea4bf95e209382d103fc03e2cb980603f81bb06e895a30c84e33668de106ecde63778d924b040ff2938b2e00f88a63289092138825a24a82d225795ea06e95e21ca80fe021880a433867e1c1943e18044e32cb803e60188a613881ba03f94624d989e33918ea237e8f69138d8064248b2e00f8ca229388a630182d250594e6097936260691a61388dde5188a963b089e1606cd2e4925817477916d293cb2e00f88a60778c060b4824e09793622939249604cbc627b580f0689745601d08e00f909e4f892da5fed0825d457a320f8601328d7a22294a0f0ba8ce2117403f00f942200f8b2e42390922c892964f28d9e39e8ebe3b08a0e07681d207795e203a82d6025808e5fc9742318931632857f334a91795d0d7425c291a5283cb2e28352974fc8b21328cca20f5517b410904e2a38ba21d08fb9283ca0e0b64ba710089c24a591950b3cb223d18d9d00fcb2e00f97d200f82ce2cb8afe6018ba53bfc2362e5c3e212e403f0b38b2e00f97ca362823e3d097f251894c63af8ec22e5817207681d207795e201896b65d087fa5d090063798cc61e688824f694c63a9891650b917a3008c124ed855a46d83ea0f892f64cc945a3bf92155adcd2a5fe517b24588825d0879a4018de6331917a3bf96b52e5cb2e00f97ca2e582d15fcc2ce00f8b2e603817207681d206e81de) (ReplayFast.packedGroup 6 0x8e855619b41e700f8282427803e1b69866036827608b8f4235980860a8913656f8abe28781e63df8a99079c2763d0822e359803e1b6986603682a244d95be2af8a1e5479342543958a1b3908e42080863318d423448d363708bf230787fa079836658c8f7e39d89a22a54a330b982e2571924e2d48a325134f6b213924d3d9c30e22a849109dc2764208ba33d980864928a9a5098a3e20b8e2e2e88f6a3ee94c53dac82e1c0874240a904d20bd04220b905109dc03e09d8281276c0ea4d442773d9808600f908234d908e5088f7a4f694c639d80da5368a42268896600480162768276082981a0a88ade44f89aa3da5143151864d393c7de58c4e2b24385524ed4df7166859615596ed369cf9a2d84d3b2df8b6e52b4bd73e690512e2c9ae30089ed1eec3e624084b9021c03e0218b261ee86de2e28bd64248bed2f5c03e1ee90861b74b8b0218b26508907a27547bb0218b262f594222e287b92ebc9b23f94b8b4218bed1eec03e1ad86ce2e28bd650893da036817208b829a44d950e440913a50d80862c98bee06e87ba36289163318d2e2568d062208c322eb845e4508be60b787fa3e44bd70218b2641e8d2a27590921eecb8a00f80862c981721b686b60368f4208b87b92e2c0862c98bd634a932e3778d963638b622e38b8a4108a8e3b297ed2f5c03e3de80862c9907a4cb92c25a2895a2a08d962f58add32bcf9a5a54bef34a976a3798dde2a392c20148cb25ad4a4b568866e1709725282c3e25ed49d734a8dde3798fde32c8cae410917a38b8a8d253cbf237547bb0a68dde379913e3548bf2577916227c8a1e548460b14087ba16644e7087821254f408700f80860a0d09e1b74087021803e070d09e1ad41273168b61021d09e02140a312f83364f3408705c803e1b386da4208086070822e5b19136562950e56f986630781261398d4254988ba587904e414822e3d08d662b089aa07c82822458e66028866d07ccf9e22e960607c89564088f6d139c0866198c1e05c803e1b686ce070822e5b1951e4d0913e53e913656f950e03497e608b8f4235991024188ac237095c626b971107cd60257d840e40a41c3021803e1b68172619971644f95de0708c1e3d980d2420908e38a8d123698bed021d08200f86da1b3808607c986511ac7a65dc41f308b8172036829a44d93d2543958a3d08d663f9906226c89ae26d81f235088ba4139052403908e1fe8f9e25596062368e6645d907507cc22e05c80da0a6913656f950e562964e07991a642387fa07c8c420d9963204783d507cc7fa5428d1207c88ae118cf9e41441f3581870a0d884e5079cd6a08b8f4224595fa55890622b08e6619a83ea0f88bc601c85ca5cb40874208a0a02181c33d9908242381c235081e622e90523e589d5070c03e1b3908e3d9964e3de94c6290894d021d0822828f6600f86da1b381f2350952607088ba0d7826e414860a11a846254296060e08f9e292808507cd0822828f6600f86ce5938d3a3938bf230687fa3de94c629089da07c814637d4e4f00f81721b680da0a9951e4d0913e5778f663708cc64238e2b53194ae290952134ed0822828f6600f86ce3548d3a2fc8c1a1fe8f7a5318a4207c962e37dc04a0e04d3b354803e05c86da4208a0a03682a644f95de4238bef3d9803e3de94c651789ed2bbc9aa2b74a0b3d9803e1b38d3a2bb8d9e39e9422290985a4738bee2b993160518276593808e35088ba28290520f587363ee4bef369981a3448bed34ecf7a00f4aef3d98d9e290985a2b74a4b3d1940a29649d75f88a8d11ac95611c846a5298b3203c494f276814609d460b03d894a10380f1118c312118981a13a4087549826e07989d62bb8ae6369981a2a08b922e3808625380f61038485021c35e52980861828ea21508e4a292460b37d8e2a1828a4b61a979629249d739389d60278ea234e860a31b979238a8e225e58b9261a8a4e1214a4b5818955282cc3e2928a094a5d1b60f99141282ca0a30f8d162a351cf2819781469c14609f4f6b57789e93b0c0c643f41c7071924d3a1cf3a5164a87142862d0b3d33a4d2943647194aa11742933548cd9071c5c6513403f2a18b26518803e445929650f94c641e8e8500fca862c982ce5188e46071803e5048d1e3da91ce3b18ec2191864a2a5805a1ce89a2505403f2a18b26518803e0a4942242191a54a7cd2a4144293424803f07182ce2a18b265188f0a00f82922458d8a5f042930b381ee05c8a862c9803e5c088d24c9948a16b867a2fc879a4a79005071c2ce2a18b265188f462968e2638a829207181ed0a4d58e2a541c70b381c601881722a18b265188a5a381947a00f811a03697ca5db8c261f3969e53d829244d913e56294fa47c83ae5fa8aa25f7859a0ba852a4758b522458d7a4f3569f119826e6008dde2758959588c0ee2d8541715193c94f7d7da2a3522760195e939fd69e4604bdb4ac94925444acf1198ddd0b3c2ce5008acd07cd64e07c81462764ad32fc89f10b3c2ce)) (q (ReplayFast.packedGroup 6 0x5088d6a307803e59e8cea370934212792be4ce943621294c652b89ee2e28ea625c896e30a89b2115945a060944d127d2be126c0ba58440374f686de5088c1e5fb8d6a00f8cea37093424d281ae12680de5c8897200d449b5fb8d6a1b7942233a849a236960a3078dc24ce934251b92be127449b5fb8d6a1b7942233a81ae1268dc22fc8c1e1fe960a258884a40c82de1cf845e5d191ae0f597da029850625c910540cc7fa2588f920f680825d187820df87425b2449b5fb8d6a1b7942233a81ae4ce934250d946e4bc92be12687fa258884a115845e4f389720bd8a7a3c18f025dc8f4208f90314f3c2de0fa83e22588cea54f93ce1c382fa5d18e6a52989ae0298bf627b53cf0f8953e45581ae3a483021d597e1126d34a47181024ce943635a8cea06b80de30797e65f783aa4f397ce0ce849a58a97932158455127d7ee35a86de5088cea236960a307849e370560b1fe895d127d34a040933a50d8cea06b80de30797e60ea8766127833e11589ee596885626c8ee23c096095c8cd6a1e697225e457ef1b797995e4ccea1e692e25f6933a50d896206b884a115845e5e483e21c587561e895425f8d7522d18f0659657db48c92e233a81ae3588dc25968c1e3c18f025dc8f4208f96415e4c4565e4845d5f3d3ce08d953d5f1c20e05e82955f0c2260a857a3242924d5e6cb1a5f2571304896a55adcc6651a96251a7c69e24a81b65ad89525c484710a0c9560a084f5569c6fe1e095a53f0cef63f0579720e904d5e4c7163a4578342b975111cd4a60f58b921cf804a0cb84715ded08a31957731ac973154bcde654b8de15d1c96225788221e087095d0d07e3d7557b3928fd954bcbe65de4fc306b8aae55e862d353c9622558bff24d86b12f3cbfe26b8fc22f3441f319803e2cf972e1068de23278d4d106cc66589952e378436b106841e0da572f2cf8de540bd00a3888fbd1a7c69e40b570f06d970d5c4c35e130801e07382c55bfd43651b845e29b896a0c056b7096902e03c81b6073981d5a7d4a60f58b923108b615a2c47e0d89465071c5c20714c5b0c48c5a0f6436b007836a1c24187490800e17381861885447206813651148f723d823e12e4d633588bf63704c833208b722d4529f3ad8a3a5ef85e1462cb123ed5123083953d312d53213a47971a989511dec92a1ac895d19dd0964a788ba5d4889619d9696364877a44887964228c49448c92a09686b203c895e10b8776058867d1e5d08a4a788ba448819619d8d9a3d78de61de84663c78d925a597521e5889624a8f6e4f8955e3e6900a392968a3dc938a561918a0a683d60828a1222698255a2cef620b8b1e37e8e9d1dec67636496964a797521de879242292c2593cf9a4024677448929e5d4879622e892a19d83321de83760d8895e3d786b23768dde06580d22fc971644f8dae53e91f257793860e983aa0ba87ce31792c227b8c7e54889aa58b82722be84f23bd8cbe3dc8f0a2bc562f2e292f63fbd1e261346774a788ba225892a13d8cda098842e3428cc219d8dd91e5c6a64ac46774a79752225892a4228f6e4f886761e58fee410561f2ea9051563c3660f194d73d78dd9412ccc2412529f422929d2decb7a0eb529f45e892a4a7867653594da2558f6e1f688460de4e5f1e38e5e2f88fd9549d5f641254f711984f14aec4663764caf32b8dd94a7c92a536917a1ac86a644894d653d8f6e3ff884221195264ae971636b93864258f723bd929d549cf0a3c782721a455233c38ede3dc523f1da806e48f50cb0ea83ca1da806e43254f724a8955536c7fa25554d724a90463ff895552acdae4e18f71522c7061c0801a09885fa60f8e5a19f54832e68fb9505c67e39697a54e9c1625e84aab2aa864147dc4fe1904ba31f380d22e8859545ec92a57a51231a6892a22d95e931dc0d20a84ba347e8dae0a94b8703689f12c9c04e07d4873098979911dd49211d94a11e9c0c214198320a6476f4bd917911acb8631d41c31e985523f19121021c76e47d846900fc1c22c98ba202181c200f88724e986dd2b8c7c2166487321c81c22e88b26021c0865da8a9910dcdde10d8de521cc1c200f887234a90861ad48730708d2e21c8ae23d0822e2e88d2a3318b2600f81ba2458d8a50580d656595a244e913650d958a56f8e6612e8abe42183360fa83e23ad86ce5ed888260348732b881c2341895a34b8d2a2e88b265058872517cc323788be22f9945d21cc79a1ff87fa036887218d545f3e49482509c74e40254172e894212b8cba2070895a30c8ae1504c18a5d153534608de13aecf2a3ae532f15a840246691e14c9d69a4c5cdde311cc465a551d3023801d473cd9a5f3426709b82653b5c35a45c91d12e8d1ce0708b260218ba23b58a9a4928de637797c65bf4ed747381c22c980864c98dde3b596952e8d1ce41e8ba1473c1c2535517b165859a156850a51651770b8953d3dec84a4144d3723a855219b42830d8975109dc5021c58599079c35e33641c300f81e6070423b) (ReplayFast.packedGroup 6 0xf8a4a3248bfa5084a4b04d881a554471b00d95e60a7913656295fa547934244e954e168891635b9762034814e5558dc1053c27600d803e3328e6a2d4919e053863e2068136100463f18f8f2e3ce90ea1c5c50a3c08625053c6ce053471300d95e60a7913656295fa0f78d6e547934244f94fa09d879a42387fa1f680d2524871237083ae33182de121471342395561fe45a300f8cde35b80360a7951e42393423708c0a50845932c294610e5c3024568592455839612f84ba0f883e6550834e1c4459324497a10e5c21a4484277423942229295e635b839600d803e0668cea03685920a9913a44d913e547943656291f24d0839e3708d6230285a209d87130c0953645391560fa93b224484b612e834a44845a3302839e35b845e11488760f883ea2fd8b5208695c62449539164d5e600d80da2928d6e0e5803e0668cea4418c1a4ce934a4d0943656191fe4af829632697c6082953e49e8bf65c68dc60f985a211785924208885164c71a1c48591168d53e45595420c98716164d08e531859215385a12fdd53e2fd8c0a39a83ea371c456114871e5504c1b1b3803e33a8dc230690821fe88b6254891a2488dc61c28f9e14e83161d451070368d6e08997c22459136547958a54393421ee95fa3708d620f883ea302938239a855655f920a3fdc66e3cb85dd292d5e635b839600d803e0668cea008800200180c2420986625c8a4a1b388b642387fa25488da37182265f0913a44d951e51b958a543934229b8a7a57e84be3708d623ab83ea3028e6a43692a64188f4228e4dc722d86ce24689221c28f9e4fa943e00f8e62531939219285fe07d4a4b00f986625c90825798036030800600883960668cea0a9908e141913a44d951e1fe90fe50d954e51b958a54393420b782f60bc839e29e8d623b88f0229286b63718456212895224689221c28f9e39d85421d44dc70fa843e39a862248285e1292c22624595fa29283ea3ce8dc520cc83224d4ec325c89f135ac3522f34d5b0fa83e20668c2a39a8ec254f4c9b08680b20a54c731d1832d303c8b6120c4821904c073278d452fec5ca1718a7629b8f02184897261544ef04f929d12ac9c625b89e9129d15e43d83e2115845221d83010e7c3e65e4439b06680c602c8ff649a914e4b28a3a5bf439735b84a600d803e0668cea0e586da1ad923a1e887b6089913a44d951e50d958a4d087ba370924e303839a2fe84520fa92f50e5c4a600d803e0668cea13b8c0608984aa21283960a5913a54794364d0845e0e68dc10e5c39e0e593e63704c0713b84aa129879a301895d13bc4a61e6803600f819a33a8962257884a23684ee301c9225fe44ef03482264a544a7129986512ac96242387f5129c03600f819a33a80d630784a60eb83aa5f784ee0b9833a0cd884a3a4845646b9436547933a0a584aa37044a730780d60668cea45f918653e9436547933e5f182963708d6208684a6356949e11444ef00d8c1e03583ae0b997de0ea833a0cd8e9200f819a4238c061ad84ee48e4c0757a89623db891a5f084ef57295f900dd08e00d449f05c81ae22d858219284822108ece4fa902a1d28e325664483411904e1d28e32520404b0f683d6051804a47442cf0b582d203a93fd060d3564ff80ea09582d5040cce633a88b900dc6de00f97ee5088d6a4418482420803626c8102307942e3018dc1040cd6a1fe960a5dc896208f8f3a21288b62b081ae4bb95be50d93361178dc20b78bf240c403742086de00d88b613b803e1b7910650897ee1208d6a42081820b38dc24d291c60409342326942e12788da31c879a1fd8f6e0ea97de5f9880e0ce97ce58a4c7332688da1b797ee5088d6a00f9106120908206082ce3709342127942e00d92be4d291c631c823e5d884ba30a89f131cc8b6248891a1c28f9e54094ba4fa8c723298dfe4028d462d58fd900dc03e1b7910650897ee1208d6a42081820b38dc24d093ce12780354f3c03e0608f0212081ae1b7910650897ee35a90820b38dc24d092be4bc934a471933a51b94361fe960a5dc8962236823e3d0884a12e84be2b0880611780720bd93cd0b3cd6a2fd8c0a30787fa582977225888da08f884a22d81ae3b88f0246d90ea0fa8e69060d082120803e1b7910650897ee0608bf22fd8c1e1fe960a258903221288b60b781ae31493ee1174183420848200f86de44197ee35a8dc24ce934251b92be060942e1fe960a5dc8962236823e21288b606b82cd060d4225fb803e58481821d844ef1fe8961060c1a606090f613b8ff325b89f113bcdf23a994c5120c03e1b791065fb9422420956e3d084ee08f967a35a88ba53b961634f879a1fd8f6e1fe80de20e8c1e4118dc24008ff24d2934204092f20ea8ac20cc8481441ccc63398cea53b4c9b50893da03786de59e97ee5088d6a307803e33a8dc24d0849e4f692f24d291c6040933a5f99106254879a3db97de0ea83ae203833a0cf82ea28c95c658a973e3a48b525f3823632690722af51071b797ee))) (q (ReplayFast.packedGroup 4 0x5be42770c2801600494ca4ff982e124847e1c18caa10c414f49396ee51381aa18b409f00d814e089822a1ad8f56164803605382260278276248949224695e61ad857637e8dfe3a88f6e2584577420827600d814e089809e2489492576891a4fa908e3e7409f5798036053822608a8f561ad820a09d90ce1a2871a22e94622548b0a39487762778576411809e2108ece567471b00d814e08986b608a8f56082868a00f871a3c188311c6c03605382261ad822a3d5820a1a2871a20cd39242994c51c6c03605382261ad822a3d5820a1a285be579820e086827600f819e224946203497162c2913a44f8c1e55394fa168862618a885a5bb414f05386b609d871a22a89621c6908e1fa471b053827657686b6423908222e89525ea8ffe4119022531471303497c1053c03600f814e067827622c81721b3863f19295ea258877220c45a31e89705053d08e1c48d6e00d891600f95e60a7913656284be0cc95fa44e954e168955e18f8cc63398102053904e4148bb23e68b6240794c518fc71235b8036245803e579829e44d958a12f833209d871a55795fa547934244f91f2543913a51b954e1688dc22ed908222e89621b38bf655f865e18f85522fed16e0d54bf7) (ReplayFast.packedGroup 0 0x164d84228e457738c95d510cc89e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,52750191620),(13,7709617307152),(15,57420),(18,7612487985074200),(21,26479966745),(25,3031142316867287814724),(26,354278422575428178042116379652),(30,7586527292834713607),(33,293117860451529855734393864),(39,15057846303),(40,1351464929796612019198980),(56,18423230480),(57,18423238672),(58,18423255056),(59,14655665782828),(60,13077409504286),(61,25013026840),(62,18422706192),(63,979518429187830223431),(64,13001024641600),(65,18422730776),(66,18398326800),(67,18406715408),(68,18406723608),(69,13080354390060),(70,7709486766120),(71,4829485121950225),(72,9570414252569),(73,15010027335704),(74,9611801540703246),(80,7802841087851632651),(83,371643503939319084194547897350),(93,3804041674236427),(95,5408123594518837771),(96,7330454510254096),(97,951633115444373708824644612),(108,18961152016),(109,18961160208),(110,14309782493214),(111,18961160220),(112,7588323349516538390),(113,974610342727126020),(114,18959579152),(115,18959587344),(116,18959603728),(117,18936248336),(118,18944636944),(119,18944645136),(120,18959849500),(121,7824008009235480),(122,18959603756),(123,18944645148),(124,1187577680888099528783897),(125,4970497489254929),(126,4970497489263121),(127,4970490098891281),(128,4970497489263133),(129,4970077782030865),(142,5444224067965833735),(144,19229588496),(145,7330462824943632),(146,19227778064),(147,19227753488),(148,19228548112),(149,19228564496),(150,19205209104),(151,19213597712),(152,19229596702),(153,19227778078),(154,19228548126),(155,19228564510),(156,19213605918),(157,3393189988105465872),(158,5040866502393361),(159,5040866502401553),(160,2051017811597851638808),(161,7330449935839248),(162,5040866502401567),(163,4406374472891409),(164,13077409480222),(170,23794094608),(171,28089061904),(172,28097977872),(173,23793570320),(174,28088537616),(175,28097976848),(176,28097974800),(177,12113723592720),(178,14312746848272),(179,7330463100188688),(180,14317310777360),(181,14317310775312),(182,14317310251024),(193,18975850248213),(194,20033320984),(195,24332482584),(196,28627449880),(197,24332536344),(198,28627503640),(199,28635900440),(200,28635900444),(201,18977859579925),(202,14592727386137),(203,14592727386141),(208,61399080),(209,5047133793515999239),(215,20302281752),(216,24601443352),(217,28896410648),(218,3951497132372932632),(219,28896464408),(220,28904861208),(221,28904861214),(222,3429150769381129241),(223,14730435300383),(224,7612488656163864),(225,11545499700309525),(229,691950246970050164502569476),(230,69320466670507703866854568442904974345),(231,5119330199422122508),(236,20306006552),(237,24869939736),(238,29164907032),(239,24869933592),(240,29164900888),(241,29173820952),(242,11547563981557256),(243,14863578501144),(244,1417707908624301344182796),(245,14868142428184),(246,14868141903896),(258,20840201244),(259,25139362844),(260,29434330140),(261,12531144660508),(262,7328742709968920),(263,1958079275822268821520),(264,25139418654),(265,29434385950),(266,29442782750),(267,15005851128861),(268,6591591031528492),(269,15146233675854),(270,7088653),(280,15143565326456),(281,29955759134),(282,7790687112446489),(283,29711742492),(284,6662510878199832),(285,3987842508317538328),(286,29711735324),(287,12939970025500),(288,4510226406800683564),(289,15143558260764),(290,15143558256668),(291,7753501829568540),(292,15143556683804),(293,1045639102639545008537112),(294,11546531981439495),(295,3174905325216086541),(297,507004581166553057552686386180),(298,794595771747045478064459782),(304,20843404830),(305,25676295710),(306,29971263006),(307,29971258910),(308,29980702238),(309,25675243038),(310,29970210334),(311,29980700190),(312,14872318361630),(313,27562822868484),(314,15276432759838),(315,3171963688737835),(316,15281265646622),(317,15281264598046),(318,7824008013224990),(331,24336685096),(332,22180812840),(333,30779136040),(334,24336730668),(335,15692243163689),(336,15690221247017),(337,15692243208233),(338,7649743197213209),(348,4293769796583968798),(349,2263695942722878763548),(350,15829951122479),(351,32926664745),(352,12942927009836),(356,9964473665754634),(359,43862568),(360,5047131592481059336),(361,23799861800),(362,12942115362856),(363,8601489438),(364,46469672),(365,48566824),(366,6486041415454760),(373,10633247444450827),(377,25143565356),(378,22987693100),(379,1623340277273474570),(380,25143612972),(381,31586063916),(382,25143612974),(383,2199404032940334406697),(384,1839371358076144644),(385,16105366950959),(386,10422896320336392),(396,5912988070127366664),(397,1425428597131977224),(398,25410476588),(399,3392908998599268383),(400,12942928594988),(401,12117487982636),(402,12942928582700),(403,12942121703468),(404,219977),(405,16455422239279),(406,6626778612507149),(413,8536398519326),(414,12668022839326),(415,6697148185386030),(416,8386960924691502),(417,5120493484737575436),(418,8386960924679214),(419,44162095112),(420,8386960118324270),(421,23768619048),(422,23773338668),(423,870541198539665272483856),(424,3429327311327484972),(425,23773338664),(426,23768616976),(427,23785921576),(428,23773338640),(429,23785930798),(430,23785921552),(431,23773337640),(432,23768092688),(433,12454897670184),(434,23773337616),(435,23785930796),(436,23785920528),(437,23773335568),(438,23785930792),(439,23785930768),(440,6232106945761809),(441,6235405480645137),(442,6235407896564241),(446,53299670068),(452,9573384534635025),(453,5407878471876104716),(457,7714248079919302676),(458,1803484262370920964),(470,1353181054724506241997832),(472,1568823637203751918639110),(475,716185487714725584430191112),(478,12652985728016),(479,14114364331920388),(485,6697974671367208),(489,1010392433058912261),(494,5155429365453699598),(498,7330462820741136),(500,24878284840),(501,24878284824),(502,24878313536),(503,25013055512),(504,24877760552),(505,24877760536),(506,24877789248),(507,24877789208),(508,24847077400),(509,24861769768),(510,24861769752),(511,24861757464),(512,3172514652515380),(513,808082850404388673848381966),(514,6521639972131353),(519,7516300940524934170),(523,16799017055356),(540,19227761694),(542,5408722897880762380),(547,25416204332),(548,12103229913112),(549,25416235072),(550,9570414252561),(551,25416235052),(552,25414924316),(553,7330462295931920),(554,25414631452),(555,25414662208),(556,25383950364),(557,25399689260),(558,25399689244),(559,25414621212),(560,25414662188),(561,1803731034279524868),(562,25399679004),(563,997784606169147381768),(564,14306556022814),(565,6662652339444253),(568,11263473902972959),(571,961238565758067921871442948),(573,5155430742263348762),(582,25684639790),(583,25684639774),(584,25683591214),(585,25683591198),(586,25652386846),(587,25684630558),(588,22566452367880),(589,13150432288287),(590,19227761680),(593,25685221952),(594,25684173376),(595,15285306310745),(596,13081981837376),(597,25550745664),(598,29718265932),(599,25549692992),(600,25281257536),(605,831653814300775295494),(611,28640057416),(612,30787541064),(613,26475796552),(614,28640086600),(615,15694516230729),(616,15696546564169),(617,15696546564173),(626,28909018184),(627,4294754553405413448),(628,26744757320),(629,7326886875142216),(630,18557997072),(631,16867190411817),(632,1921636182819688701481),(637,52267592),(638,26761040456),(639,56987208),(640,29177483848),(641,52236872),(642,501402322402748152941572),(643,5119507910001701388),(644,54858312),(645,56955464),(646,7614144648908872),(652,208332649757792476317624838),(655,29446937676),(656,31594421324),(657,27282676812),(658,3172514648569883),(659,12531144604700),(660,2051523063031773305933),(661,16109670306895),(662,32137863246),(671,27297913420),(672,29715405388),(673,5408126413762220556),(674,29713832524),(675,15146255222860),(676,7754882674137164),(677,14320814594124),(678,15146255194188),(679,15145448314956),(680,5048294877796512264),(681,32137845806),(682,2106322052548987476009),(683,25303962394159),(689,32131354190),(690,27298438734),(691,15146227375134),(692,22569132787720),(693,32131325518),(694,32136568398),(695,8389164251319374),(696,10419046416658952),(697,8388201372261454),(698,8389164251290702),(699,8389164251257927),(700,8389163444935758),(701,28071991368),(702,28076710988),(703,212072200155986730828941850852881),(704,28071991312),(705,28076710984),(706,28080905288),(707,28071989264),(708,28080914510),(709,28076710928),(710,28080905232),(711,28076709960),(712,29986177102),(713,5815129383123473),(714,28076709904),(715,3419423732427828),(716,37558921),(717,28076707856),(718,28080902160),(719,28080914448),(720,7361309690860049),(724,54784470100),(734,5047309787996369416),(736,7642192689208002580),(737,11546531174830609),(738,11546463261962760),(741,5155429569464114187),(744,4260131628130828),(745,247046674694376561815852038),(747,520412016573501108918280),(755,7444210364767310358),(757,15146922604664),(758,12103228341276),(763,3751964423783225417),(766,14079665964592646),(767,3447306939237678608),(769,7861330459793949),(771,4509803775843926060),(776,15057859097),(778,794599677059715577350),(779,29181657160),(780,29181669472),(781,29181657112),(782,29316411464),(783,29316386840),(784,29181669400),(785,15353593761822),(786,3914553196864879640),(787,29181132824),(788,1568823637204233224491532),(789,24202512429),(790,7506933923723288),(791,29156753480),(792,29150449688),(793,29156753432),(794,29156741144),(795,7649743197225545),(796,14590714120221),(797,18697207161358),(798,32943188601),(800,28050321615941),(803,10068993964256270),(808,678312090074309635278376966),(811,4421283056764108830),(819,6697973612314664),(822,15281265650718),(824,180126688284377341893606332437510),(827,24202512425),(833,29719576652),(834,29719591008),(835,29719576604),(836,29718280268),(837,29719566364),(838,29719590940),(839,29718003788),(840,29718018144),(841,29718003740),(842,29694672972),(843,29687322652),(844,29694672924),(845,5444223104953635342),(846,11548735437023752),(847,29718280220),(848,29694662684),(849,7790755557186077),(850,151108259370503009076061361158680),(851,3393263881819274768),(854,264411816454798243124116743791110),(858,3811435706760862920223),(867,29988012110),(868,29988012062),(869,29986963534),(870,29986963486),(871,61399112),(872,29988002846),(873,16865587427448),(874,13150267137064),(875,219921),(876,4006775429904505928),(877,15353758916127),(878,25249733672),(879,1755833598138831100972),(882,29988594272),(883,29987545696),(884,1840993006346082891),(885,15285308465248),(886,29854117984),(887,29854113888),(888,29853065312),(889,29584629856),(892,54788672612),(893,1398356445217061049996296),(898,10563365377169932),(900,211834085243518044184108266167308),(901,18698014040588),(903,14679869142370340),(906,1983557946770201608),(909,28505885257),(915,7612626361446424),(918,16448426413097),(919,64863911),(920,60616816),(921,10068167585704977),(922,53710728276),(923,61403208),(924,61403176),(925,60092528),(926,60088392),(927,7755501928463384),(928,60092488),(929,27777594607663),(930,10068167988358161),(931,1624253486774096900),(932,974609241063820292),(933,31494184),(934,15836113068585),(935,15836110950953),(942,7516304107934356522),(944,11546531712995333),(949,10314938152660486),(958,5985185304694526476),(959,5155430741856500235),(977,32139698254),(978,221999),(979,5003890314459152),(980,32138649646),(981,32107437102),(982,14310325665822),(983,29718280288),(984,32139436623),(985,7753018892105752),(986,14218961291339821),(987,25013055552),(989,1016267379177315376136),(990,32806860861),(991,54878832),(992,1913047914542535684),(996,14868142434328),(997,8633726647988297),(998,32939243640),(999,32930855032),(1000,146201),(1001,25414893612),(1002,32943483516),(1003,32943467132),(1004,32939272828),(1005,15284501018720),(1006,16866929109113),(1007,16866929109117),(1008,1043666890972978235421),(1010,8534119976984),(1012,10633247444457998),(1013,28080914504),(1015,29316399176),(1017,1016267061891960412168),(1018,7823801295322140),(1019,978210861830696521432322568),(1020,11547426543669768),(1021,731599033154689269268749322),(1022,64336504),(1023,64320120),(1024,32940323448),(1025,56980088),(1026,16937797120120),(1031,33750365820),(1032,33750349436),(1033,33746155132),(1035,4439156450976135800),(1036,1995695312712035745304),(1039,32941374076),(1040,33618507900),(1041,33618491516),(1042,8600134517601916),(1043,33612200060),(1044,32806893692),(1047,346916196874408596676618489860),(1048,10633246907585038),(1074,406721747587192382741909615112),(1076,5984587170369016332),(1077,7586456786382622725),(1078,1624327501543124486),(1079,23785921580),(1080,16799017842812),(1081,11547563983147528),(1082,53849148516),(1083,1624327501544697350),(1084,12111287701534),(1085,54897675268),(1086,209703),(1087,7514399192344694789),(1088,10631117140679185),(1090,18702309007884),(1091,7442412104758857735),(1092,14871356817486),(1093,27946671144),(1094,1070993888055330615816),(1095,8534120501272),(1097,15271855168584),(1098,7642401730091308058),(1099,14925022110217),(1100,155423),(1104,2106321876210783639593),(1105,18701502128652),(1106,58120739852),(1108,201493),(1110,207637),(1112,1016267062166838319112),(1114,203543),(1116,207639),(1117,14110929433400326),(1118,12942900747294),(1120,29316399128),(1122,7825653244149838),(1123,136415634163953248614003251208),(1126,207643),(1127,209691),(1129,5041072660831761),(1132,219933),(1133,444752118623041405590540),(1137,221983),(1139,14802629966872),(1141,209701),(1143,205607),(1145,1915585279571586082934790),(1148,215849),(1149,12942928533541),(1151,221993),(1152,201515),(1154,205611),(1157,997207017313610504200),(1159,217901),(1160,221997),(1161,2060781758667162663964),(1164,217903),(1166,4906148430652645900),(1167,3029848718851095),(1168,52762799156),(1169,53308075092),(1170,15146253621324),(1171,54239194164),(1172,15202199558684),(1173,7786519121493791770),(1174,52775406692),(1175,8261380350473),(1176,15207634723702820),(1177,219983),(1178,53287062532),(1179,53312277604),(1184,4899163979929628),(1190,205637),(1193,205643),(1194,207687),(1196,12599303360542),(1198,15147301116958),(1199,217929),(1200,29316411488),(1203,207691),(1204,207709),(1206,12942915436574),(1208,217933),(1210,5051674850635043348),(1212,217935),(1213,54381816916),(1215,18422730768),(1216,12943840271400),(1217,7643546084462616),(1218,15766337419384),(1219,13966180390984),(1220,2198914297808467038224),(1221,7755501928484894),(1222,576432771155678611758944280),(1223,2208410882544321992776),(1224,4024538850641090632),(1225,7754868414495772),(1227,247046416114608335506641926),(1228,501513255459441381479430),(1233,7826076837396552),(1235,354278554875584761215648797700),(1236,15285037875224),(1237,7330462833348624),(1238,11546463261961736),(1239,25683581982),(1240,3176382450502753310),(1241,1002804590521235669793297),(1242,3952485248511548492),(1243,7684502897859660),(1244,1040879229017345914583064),(1248,116584377239196625329391143940),(1251,32922470425),(1252,31586016300),(1255,27843893963797),(1257,31451854381),(1258,15146233675848),(1259,7150964880481356),(1260,52225928244),(1261,1015689790321778498568),(1266,29397032),(1268,211839),(1269,7154888715525166086),(1270,31514664),(1271,3970641079766653001),(1272,12599318052894),(1274,16799008650364),(1276,32107434030),(1277,14317302878254),(1278,15242400590744590),(1279,18959841296),(1280,29393448),(1281,16796324264032),(1282,8248905110743676),(1283,18702313202188),(1284,5119330265992536581),(1285,460252908534372992718230046),(1286,14317302881320),(1287,25013026856),(1288,31514696),(1289,8670223684414072),(1290,4371121380014096),(1292,16453537437772),(1293,213789),(1294,15143556683292),(1295,32139698222),(1296,32139680814),(1297,1903535284030468),(1298,3172514639907844),(1299,54360804356),(1300,7577304554323992),(1301,5444222899332078094),(1302,54251801700),(1303,1045657568244916058898456),(1304,31998435440),(1305,25414883356),(1306,4439332648386624120),(1307,213837),(1308,154397),(1309,25682795550),(1310,23651720264),(1311,4439332647714486904),(1313,7577235552763928),(1314,3429327307678437918),(1315,14868007686168),(1316,25414893596),(1317,3266808215475083304),(1318,1624327023068713990),(1319,1624323718078796806),(1320,3987631413368208408),(1321,12664555245592),(1322,36671118444),(1323,11548735437834248),(1324,3898652202525277720),(1325,26475534921),(1326,17204195160108),(1327,145173),(1328,50166457),(1329,61403248),(1330,18557972496),(1331,58571481),(1332,7577304278514712),(1333,15284771027040),(1334,13081965002776),(1335,7753368142409756),(1336,213885),(1337,7330462823365648),(1338,7755630235916360),(1340,3247525246566158366),(1341,6695632580418590),(1342,215833),(1343,18769157584952),(1344,15142610858028),(1345,3970675432255189016),(1346,12875270750238),(1347,211759),(1348,12942900744222),(1349,16797112752156),(1350,32137863214),(1351,217873),(1352,49421801005),(1353,4511353129193715737),(1354,199451),(1355,14871915736672),(1356,15353593740312),(1357,1624327501274688004),(1359,53823933444),(1361,10418359222415880),(1362,979480532521201192452),(1363,213805),(1366,15766203201656),(1367,6484248502739465),(1368,6020685853350182417),(1369,1912698756662334986),(1370,3392909005041457192),(1371,8254939215888),(1372,18701506322958),(1373,1173121464875097096),(1374,64859318),(1375,5442533016396372999),(1376,24605645864),(1377,221969),(1378,211743),(1379,4005715971250600984),(1380,273737693509785262237176332),(1381,18702309007880),(1384,1983768502569540616),(1385,3447236633727875608),(1386,29213304571912),(1387,7825251418840142),(1388,2510777061485199765521),(1389,16866925152329),(1390,4529895433687326766),(1391,211791),(1392,8281270361545772),(1393,54910282804),(1395,17273593861151),(1396,33733547055),(1398,25682804782),(1399,215881),(1400,18959865872),(1402,25550741568),(1403,171807),(1404,31572922921),(1405,8635314719963161),(1407,10421522333454856),(1408,4421283271488845849),(1409,25682804766),(1410,13080354390040),(1411,6486035766738974),(1413,12668038578204),(1414,168721),(1415,15146922617468),(1416,7684917500624940),(1417,15146233675800),(1418,53702323252),(1419,106629829328445964865743388059906568),(1420,14868142426648),(1421,1996073898758783646232),(1422,1840499873618070532),(1423,3898581833513187864),(1424,1427171052375204763540484),(1425,1912698756662859274),(1426,4970498160351773),(1427,8670227577501816),(1428,3970639702430070809),(1429,6020685854425256462),(1430,1568823456848660591286278),(1431,18702044242440),(1432,7612493087651864),(1433,15353886353436),(1434,7826005709831196),(1435,5408722897880764940),(1436,5408123525799361036),(1437,5408725028990376460),(1438,13080354390044),(1439,12943601233984),(1440,15353758400590),(1441,14871349468188),(1442,1423124684764276602904),(1443,12905386012),(1444,14309782494236),(1445,29986177054),(1446,14871349443612),(1447,7682857667457048),(1448,14309782469660),(1449,5040866905054751),(1450,503745533265117721248152080),(1451,10421659772932616),(1452,7330463117488144),(1453,2272703178463764332568),(1454,12110750833692),(1455,13150819745822),(1456,170797),(1457,9572970066615308),(1459,2254400373521918213656),(1460,8602013724),(1461,146193),(1462,24712862764),(1463,8602015768),(1464,16122928172),(1465,12668022839324),(1466,6200704426327068),(1467,1046738167531836422),(1468,12110750832670),(1469,13080339699740),(1472,12103229389848),(1474,3447267545523174937),(1475,18959849488),(1476,1321412958454267788825),(1477,18697207161356),(1478,11546532787819016),(1479,374583767814230499111806966796),(1481,1913048671935287847),(1482,14306556524568),(1483,15147305320464),(1484,12111287704600),(1485,15353221783071),(1486,2032893106914737798681),(1487,1323075318750316469687304),(1488,29718274656),(1489,12668589125184),(1490,1986779103545023044680),(1491,15146227375128),(1492,25414924352),(1493,12942900744216),(1494,13080355438616),(1495,5155431291612306439),(1497,10418429554348552),(1498,15146255446112),(1499,12905388056),(1500,8529817120784),(1501,14310319365144),(1502,29154918424),(1503,4294758820202978380),(1504,13012438401600),(1505,3969791972758534168),(1506,12111287696408),(1507,7824011903384600),(1509,15143969846908),(1510,12110763432976),(1511,12942900739096),(1513,4293630996131109918),(1514,6697974969200704),(1515,8602015784),(1516,501513435603425131498500),(1517,1912698068242271236),(1518,16797112762412),(1519,169771),(1520,18698014040584),(1522,14317304995918),(1524,14317304995886),(1525,9844756864543),(1527,5047132831444382213),(1529,5047131455041581576),(1530,5048294946112811528),(1531,8261390073872),(1533,1159012684262391907653705),(1538,15146227372056),(1539,5119330268141072901),(1540,11546533055180296),(1541,10385306895265286),(1543,10395197651992),(1544,15762039314476),(1546,13080355438620),(1549,1839371770393005060),(1553,2735417948043362701318),(1554,1398799166828401490661380),(1556,409212219972463189291807029774),(1559,1912205411871099908),(1560,4006876989236984861)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s652023,get4 s652023 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s652023 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44d950e19b866a44f95de562913a50d8ee63b69096002812a04d8d5236184ae2718bf20e28dda331845234c49c70f289ee49692a22714053425907e1c980023c889160898d2a2b480d63dc97c2568909a44d913e3ac958a54395be577866e2bf8afa3b293ae2a3896601489ea27c8f9630097ba1718ea92bfc0023c889160898d8a2bf8e2e04a84ba08e985d2b4d09641f8a5734a8b1e4ea472708989163c887262da829e44d950e19a866e42687fa2b48dae4e1958a29580022588f723ac8ef63b986be418855a1558f82496812a04d91663618e912b4c9160898f221c98b6a0a79136543866a562802656f907e000909624582263f2976e3628dc638b812a26d8eb65ed4a5742687fa425884a1c98b6a3198f2224582260a7913a44d8dae50d958a4e18a562b48b720b78b9e1178dda589864e2be8f7233e8ef622d4b731fe8c663e494b20cc879212f900a3548b9a3764af31bf831e52c4ad32b48f921cf963d2b4d09624582260cc84be3548a9f5d08dd9295c7fa3198b5641f975222b8a551c9d07e1c949831e195791c9d0963198d3237687263638d962d88312541909a22e838e014849124cc17206788ca12447274258d323198dda193872642689311c9d0964268d32319872637649331fe88ba2588d325898b622f9969e16c8a121b98b4207b80591c9c8ba32c904d193cb565cd438f34c96265a38afa3638d962d8831252d9505063d08a41f8c6634c8dd9062cd7a10040270fa8d7a12e40034258f222458226009913a44d913e36b9436562950e4e1866a19b818a3548d8635e8d8a06384ae3dc876a5778eb2422907e0e381923bd800234c912637680c625c8ad1000c00600085aa49190da481949e177881211345ab0bd8cf6114418f06289160898f220099136543866a2068d8a35e8d86354913e577913a51b8006425909a422907e16a872606385ca24c864e28e92ca4b5924646789821008cf629e493334a8afa10d47270018612008848e1938d2a2be93ae5ee97f64d1464f29c8a7625c8cc62c19345184ceb617797be28e45ab20680063ac838e0648ef6177920648392464b3919a2608a3a1008cf629b438f34a976e2be93ae02f93463758a8e2fc8931062cf2208989160099136543866e19a8dae4e193d256f958a44e943644f800642584be12e876a206909a422907e3dc8eb204c85aa062864e41d901a4ee93be4f086fa48292a64b482f21778ef6186861228d845e38b8cfe2dc8b765db90d60e38725193ceb21da8bca38f8fce4e692024968eea17745ab0f780060008d3210088ba4139052464900e57d916a41d8bca0d5413331f83ea32492c234c88ba38b90523768f9a5a04027089829e00997c104ac13204d812a0a7448f2da848e4258d31123cb6a23281721238a9e540930a41388462bc95ce005864e15185a92a7cb6a2328172122448f1238b6a232817231e849120fc32a2d891823fd448f2da88ca05c864e123883e3ee448f2da88ca05c848e2a7905138cd2662b04c7b4148e3231e4ff70dc83d53eed04e2bcc1625734a9f3888c7926ac9aa2bc416700581662a74b6b066803e4268b693ebc9b626c98352a7cf962a74f1337e8dfe3a74e2f3c78e2d3b2cd2a4eb8a9938bcd8a5584cbb36089ae3dd4b6b05c819a0658f1217a8059159c66a19b85de481926e159926921fd0a239c405b34a88b621f8059041c9960418a19295d4860dc9635268c52a4758df1262c9ea27b8b6a26245eb41f803d14ec53a007416b3178b1e1fe8de62568d06517405b17a816a01648433fd865d1d2d5aa461416b34a97ba41388421c2874a3ec8fae160869a574801605a8a9a2a789a22c7487f5ee904e01695d2005816a2a68a9e2c78e2e56d405b34a904e5ee864a19386be15f80160168a9e4928cba3b28a5517ac69a17a8649217c85e21f924d17ad39217a86fe576869a1c18d2a5ea85825ee930238c857e3ee805a2d68a9e4928a572958af9433c852219924d3dad0c600f452f14b88c21604f3f42b803d3c4c19a3b7d09600f4ecf3ac85dd1d9c4ba1d983553aace4201d9639352d0ba00f4adf44f95de27b49fb2bd8ade35289fa2a54d4b2bd8aea2b78a9a35289ca3444e930d584ad371cf1e3628ac134ecb7e00b95351f1c7c61f08c65061c22a21a819606187c253f96c5061d09a065886a08a803e0a7913a44d951e50d954e562929225087c60618d8a12e84be0fa83e20f995c658a920a34e834e2f196ee0538fe61888f023aa85e23cf8dc534ec03e0a7913e577913a50d8b5233d8d3a117458711584ae1138cf6436800254d4187065822a0a79136562913a55380c202b85863a4818612e84ae4598d820d54ea33b78f123dc4a873ba8a85371d45a43a962a0f9839e12e844e35d8d824e740ff26c80fd358c4c634f848514fc01614f81fe0174ce75d49409337d3fe0b44ccb5b584550ecc3b25a24c9b3638d0e3754c1b1198de1302c8623da4bf71b690f1216c4c211f48331b782d51c6c17e59c8405) (ReplayFast.packedGroup 6 0x2888a2626d89ae26c954e51b950e56f949a44090625bb80b20318f025c78c524988cc63e1903641440c7590880637c90d60bf95c502cc84a22e8f060f4406f1238b7604680c201b80d612380b23628ba502cc48e030806e03583260468ba603080b2031848e00f89160898f420d2944e0be920e470951e4bc92320a7956219a819e2898812177434b089812a05e871219a432704680c201b80d612389160898ba63628f420c9829e44d958a54384ba0be813619a43273d08d8a04680c201b80b203580c6123803e245822605e819e0be91c2562951e4bc92324a195b22b0866e25089b21d786010bec0c202c80c654f919645b8f4236280d6123803e245822639984ba0be84022d38a220d595621da93fa4be42fb1bd881a0d5866a26b8e3248d411b030806e02c80d6031848e24582262da8b9a0a7913a44d943651b958a54395be009835212e84be0f8944e47882fa0d281190becf422b0866e26c876a15a411b123803e0308b9a01b80d62c48ff61238b9a2c480c201b80b2031822600f8b6a0a791365628916035913a50d946e009835212e83e254f9156553845e0be8b460e58326046887a5dd42fb2da848e00f80c2089829e44e94361179136562891612e83e2009946e02c80d6031938230a82fa29e8a6e3ab83990d4c03e3618d8a441834a11583e230a90f629e8a6e4b58e910d2c84a0d4886a046406f123803e030891608987a62da82a244e913644f9436562950e577802601b86f61bc83e61ee84ae361834a161884a21483531b697550d2c03e0cd8d5a0d289f230993d90d2c96e52685d601ecf2e3a1406f08989161e9848e00f80c20a89136562802644f95de543913a51b94362e68b6a1bb852201b834a361807a12b833a356924d01ecd863548b1253e803e24583e21288fba4938352110896e30a856201e866e26e8f2e516444300f8a6629e4353331844225383a50d2c4ba12f83e20ce833e3ee924d01bc48e1e98b9a1488b121bb8226245803e03082a244d958a009913e577950e44e946e50d8b6a01b861a12e84be0f883520d2876a3ee949a19b865e4838f2e3ce85de5168f0229e8cc65d3461b00f95de01b89160098d52361910644884a21da8456114865e34e8a7a29b861a04f8611448c03e577806e245802612b83e24488a7629e896a30a8e6a15892a619b8f2e28e512300f83e23ee920e2998c2a34e8562117865e1868841299c03e29b8eae29951072c4803e3fdccfa5dd4a672c4803e2878a3a29992ca3fd856219b807a3c28aed3fdd26a4f5845e435861e0464fbb4b392f633d896a29e8a6e3a4ceae28e406f245802649395c658a92ce45c91de482806e36192f633d896a29e8a6e3ab8a3a00283e23a4406f245802612e84be0f8806e19b88423cb8f3a28e8df23b2c96e3c08a7101bc06e15a83562ed83c9148c22624587a612380c20a8913656280265438d8a3d08e6612e866e148876a3b246ef08989161e9848e03082a244d958a00986ee3ee8d8a3d08e663b2852212e4fbb245848e2e682260a8951e4a4811a3ee87b21b68e3d3eec48e2e686ee3b28e3e3e5d4021b64ecb03082260a8913656f950e56289163628f423998ac219b807226c856a26b981538fcb1250647a712387a64f64db730489f11ecc7b22188941365c3fe356d2f62dccc125c643ff0ff8c8a324944e25c8a6d1e9c48e1e9908e2c490922dc4ba72c497292dcc6da506418b12b881a06249c339089e9164c81a3248eb616484011e9c48e00f80c208982a244d95be543958a2458d8a3d08e665588ac212e95a219b8a2a28889b626c881a1da932d148c03e2da829644d95be2b089ae26d83e2526913e577913a0ce949e27c8c124638d5a3a392f6148924d030c48e2dc8b9a3f58b6a00f8916089829e44e913644f954e562950e47c93ca5088d9e424907a3a98482030911e2e980d21f3906618287a602840c31238b722e68fd65088d9e424907a1208ea64f28b6a089829e44f91f244d95be543958a44e954e00f89163628f4239995622b0823a440866e4188a2a2f18e4203089c23c092a20f4887649044831b388b65188ec63af848131ec87618b4ba7418866a19b8fd217185565bb80c23c0862e220887644781c61f387a5030c55a3e08df2030860a5714b9b1238b752dcc48e2dc8b77427809d2dcc48e4f2968e3d08d8a1238fd600f89162dc80a6034912e3798de23438d2636d952e2f783ce286830a39e89a52dcc2265f095a244d812a562950e56f84ba12f823a19b95622b0881a1568a222f18ba52b4c3d60f683120c28b620db801d1c9c312124418b12b818a12f471348d8dae0a7456734a97b9123d08a000c726000938a56187125f080d63a540533548d8a2be8ddd000d09641f87260008f2224582260148f724268eda3bd8ee6123829e44e913650d958a543866a159812a3548d8a2b491252bfc2ea0b98801159c91619b866a3e085661fd86be20688125b984ae115802633d8e8d2b4c0d63c88226245829e)) (q (ReplayFast.packedGroup 6 0x2b829a44d913e56f95de0bf834a3cd89be2b0434b0d2834f3f593f2030434b56f800a36289b62b08ab63ca90ea49b920627a85e225a8a621898dd2140834e58a855e44342ff2dd909242194220bcc22a36288fe067829e44d958a12e8e66547929244f94fa0368186250884a218886a34c82f20ce83360cf86fa49395c646483fe1008b5228a896a3048b7a29b42f3036822a36288fe067829e44d958a12e83de56f913e121848a0b7830a07e812e0a888ee46484022d38b4a288918e2ad8f363ca89b65ec42a3141897243541870cc822a067829e44d958a12e95be1e687ae1e787c21f181861be924e464917258c83d604780620d583fe26b840228a8ab5046c11a0038f562c280c2089d092508411b06780da2dd868e0038f562c480c223f819e036800e3d58b1203082a65479292046820e086822621a84a2250879e1be96ee05392061888ee217842273d58b120308ba642487c2250884a21b8d3205e411b06780da0038f562c480c20a9913e53e9136562946e0469576218886a21b8ba634c82263548d8635e8dd63568bf2168924d089c4ba12f833a0cd833e365924d05ecb124148f9a3fe8b22375411b51b94361eb879e1f0924e0648ba5030c6b6518400f0898916123803e030806e03682a22e6913a44d913e50d954e51b958a54394fa47c95de003819e04682fe0bc90621548f2e3ce859616387a2142817a06494590bfcb1200f89161bc85c23f4957e1978f2e3ce8716516915a0648ba65a18bf227c89c60c1833e0e942f312380c201b80da2e6811a00f8226245800e06782a244f95de47c9136562913a51b954e50d82f217195a23cb8f3a1c590ea0d4976658a42f312380c201b80da2e6811a2c4803e0898916003819e0a89136543913a51b82f23548d8635e82fe3b2807a29b8cc637742ff0bc8d7a3618d5212380c201b80da2e6811a2c4803e089891600382a244f95de44d950e287834a0bf807b25c896a59092f601e42ff0bf89f10d2c03e381896e2968aee27a42f312380c201b80da2e6811a00f8226245800e06782a244f95de47c9136562913a51b954e50d84ba0d28f2e3ce8df60d4896e1428f023b289ea163862601d82f10d4c03e51690ea064962a1ed8ba50d2c91608980c201b80da123803e0a8913656284be12e811a003819e44f95de543913a51b9436568866e172855615696ee0bc8eca590945a0d4819205e42f351b9436324859228e81924b2924e516926a25b82f243f411b123839a00f822624580c201b80da003819e0a8913656f950e562913a51b954e44f8d8a3d0823a5588ac2440811a12e834a41896ee28989ae26c8c2a0318f025c7844629e439b123803e0898916030806e0368b9a003819e0a8913e47c913656f950e44e954e1b890920be8d8a3d0823a5588ac2440834a41896ee2888a2626b89b252680c63c08df624f971d0becb125f2417b089891612380c201b80da2e6800e00f82a244d95be543958a2e98d8a3d08e6608e95622b0910212e834a4188a2226b84020d5916a464400f0be80c201b80da123803e08982a2547929244f95de44d950e562913a51b94362e6891605e8ba62da8026064920e0e6800e002957e155843a21086f2204881a161439b2458d8612f8bb6604400f245803e2e9819248380262c4839a10e800e0f9924e11084a21b3977641e97c9128c7ae25044432179775003c4ae0d590da45985aa003443b1bd8552210439b245819200983e212e84ae35482fe5c690da41889f23cb8f3a25b94590bfcbf2378419300981920bf8fba4bd83e233d971a2db84510bfcd8612e84be0f88bb62f191e5064c0260028fba361975d05ec0c201b80da123803e08982a244f95de05e8d8635e8d5a0e6817a35e8d86354848e030806e0368b9a0be8b1200f82260a8913e57791f244d950e562913a51b89160bf95a219b8556156949a10e8eb23ad8a6a29c8cc60648dd63aa8bf2279443b483945a1778326145881a27c859a0e484ad0e6c17a35e8d86030806e036848e00f82260a8913e57791f244d950e2458d5a0bf95a219b85d6176855a5168386418924d0bfd06605ec2fa030806e036848e00f82260a8913e57791f244d958a44e946e24584ba12f833a0cd833e0bf8f2e3ce83520c9817a0fe8d96493945a0e1c7b614485990d4c33e0cd95de036819225c8d9651685160e190d50c9d44e43d945a4ab84a90bfc91608980c201b80da123803e0a8913656284be0cf83360ce84ba0be913e57794fa4f4950e44e946e568834a19b881a15682fe0c98c8a32590760d48d9629d920e3b34353036819210e944e51193a21ed8fce30983ad0c9c4ba0bf881a12f833e0cd8d5a526920e1778eb229c8b6a064934d0bfc81a32486110bec0c201b80da123803e08982a244d95be543958a44f89163628f42399823a5588ac212e95a20d290622888a2626b881a52685de481916a49186fa49a83560bb850e06490d5046cf42036819e0a691623f9913a44d913e5618a2a) (ReplayFast.packedGroup 6 0x28b91751a3cc120ba83ad195d02241044fb00f9252492446b4db8d8e3418ddd0aac6ca0b440eb03a8ede2c0803e422936d074c56e43e8df100ac596166855a1c8802a26840eb0aa8ede2d68b0203a8a3e0748b5e25693dd0aacb0200f8b5e28f8a9a25690ae34441071e284f903ac1062c080ea4c393125788a9626589f60928ae503ac1062c080ea0aa8d4a27342ab0aa846903ac1062c0803e1a395e203a86564c4468f2c09355195d0ba273444314181a2110980d11ac1062c089da281977d041cb02041824a2b581d22658a95041cb021a38e263a086561bb81062a58a4627682c9041c1062c095e22a080ea5d28a1a11a89591bbc68e3a086563898b0200f8a8e50c8a3e05489da28690ba3f7468f3918b0200f8e02290865656b868e57880ea1b882d61b58e9a1bb8ede4c746ef3278a8a30e8a191b8d09a00f468f3918e022908b0219595ae00f90964c846572c08a0627489f627f95e21a3410719586e253a86e20418b0257889d23b793691b8c656041810e2c0803e30f86ee2638b6227286e229f931a36c90964c746ef195810e2c08a1a27495e249246570438b021958c3e1b895e22a289d228646e30418b0204382c91a3ca962b18a19195c1062c08a3e3418d163278caa2ba95ae27495e22a58996264801e2a9865605b41072c0824a07489961b881061a38c3d1b8c24a26581d22c08aca2a5465700f89fa56b8ec639586551a3ca3e2a543a743182010d2ca1a3a089a5080c0361b786ca0808ef23bd834a2ca83a50dfcf1220b4203080834b00d90961b7420308080361ac87fa31983a60b082be2c583d60d28bea1e48f5e5d4837e376895624d864e1c086ee4dc434b00d86b208086d61b7834a0e98b162ab938a3d2937a51b954e1fe8c660b083d60f68b2a0af900a3c48f9e3888baa3808e3a1a388ba34c8956122904e1e0884624d468f1ac86de3c9823e1b586ca06b868e1bb87825c7884a255468f2ec8be63148cc637643a731987fa1068de63788d323488f5e2f8963e3e790090d2cc661fe810e2cd841a0f542031a383a60d287fa31a810e0f586e21d28bea1e4837e023801a00480361b2872a2cd816a08082c91d2d00a2ea902d0e9c0361b790ae1a380361fe8c660e9872a2d5902e2fa8be20f582c2378472b31980361fe811a37982c20af83d6316902e4dc87920df43a7319868e00d87fa1ca83a640b963e1e486ef58f86ee0cb80120df43a71fe868e319872a00d86ca22086de1b586b22d983a63768de63548b162ca823e3c98aae3f081ae33e937614295be384472b2d5902e2fa963d1bbc3da3e494b20b08b5654b468f00d86de1fe86fe1a389561d0873e42b8c665b346e31fe8c6a04383d91a3c6fe1c08bfe00d434b00d90ae1b740371fe86e21a3803658289621cf903242b8c6500dc6e21bf87021fe80360d2893658246e31fe960a25895da20889361e186e21bb87134258c651bcca1e28f823e2af46ef58295da1fe896220889361e1974640c900a3888baa3ef963e58546e31fe80362cf8c6637996b640f90091a3c6fe1c087fa5d48d4d0fcd15a51383020fc8c024bd468318b96c229e402f00b87223868729189cef62ab461b2898f322af461323a89421d7866d177c79e23a8941176c0d62b7965d175c5021ed874a5f9459339485b9161c7f2581856b1b6895d158cb12306452341e8c65145c36630d83d5143c11a12144af0f683d60c5981d12ad47613d84f20d88a4d0d3c09e0d344973218c9211444473238a0a12c444351c862d10ec01200681f5049cc4204942ff0f88a3501bc06e0bf44033e790450ffcdae4e18ef22ab43a73198f5e2e784950e6d0ba02743973c286810bfc6a61fc82fe027834a41e97310d2cc66258895e40c873e57642ff1a9907e5cc42f313f85b9089ca1a38989a5046cd0e3498b61030c00e3d5811a0278b12030411b42782f2046822621386f20bc94362c488fe06780da0a9909244d951e421958a4a489421f087c62e9839e0f98cf6331844e37582de3548b220e595060088e7626742f344e8226036965d046d54e046412b067822a04a8dea0a7913a51b839904acb76362822a067800e04a86b60d380da0a6913a44d9586553946e56f81860d282f251690ea0bf966e3c1962a1d88cf23348cfa4bd8d6a5ae42ff067812a0038b760d3822a036829a561913a553946e061913656f82f243a834a44f91f256286b60bf850258a875624497520e985961da8e650e9c79a25842ff067822a036829a561913a553946e0618df243e913e47c98450bccd8a3ca8a26558418725b850a3c0926229e862e3e18cc640d8f7904acb76362822a06788fe0a7908644e913644f946e56291f23a2812a03682f206195fd04ac22a067829e44d958a3a2913a5538b7642188fe362800e3f582fe37b850a3c0871618b812a218886a1788d32481980a0ce86f90bfc22a067829e44e946e0bf439b2dd8d8a08a819e0038f360d482fe0d343530368bad0d2cb76362822a067800e))) (q (q (ReplayFast.packedGroup 6 0x105d07e5d443f32d8918210543773c88f710bcc8965a58d222f58466225891e57a96963488b6635482f23ea8baa41390223808e3a422803e1ad86ce3f585aa08b8f42036829a3f9916244e958626b954e0618dd10bcd696348889641440ab5a58d2222e80aa103961e12140ab22e9696348905202a80bf3ec960502ad69634888ba4148b8e37980be2d98466354828e57a879a3db941e03d82be03480aa44e913644f958655395be47c908a00f86b61b38fd608b8f425ab818620140bf587849102ac0aa1ad86da08b96c502ad6962d98d5219d8f1e08b829a02a80d602f80d209d85ae3bd8aae4e293763d295be4f48fd22b0861a2af8a2228a90f64f18b524068bc241d88da42287f60a3c8ba255410722e975222582f20dd909623a88ba5d488960bc837624988b6065884a33183f21ad978a308865e44e951e50d93421158dc20f78d660a38272041465f065865d0fcc8ea22e97520bc892622d81960fc91ae547829e503820a5e381965c5914623743f323a88d234488ba5d488960bc837622d81962128cc6115845e0f782de528941228383f2197d71645193c90fcd75230888ba0b9875644e951e55393420fc8b2e37043f30f788ba5d4892622d819617089060fb96723c08ee242383f21b697163e084f244d820a543865d0fcc3ee24185c20b981964f697163e09136543910219786625f2821e3ce88ee2c283f251648ef5c5951e4d0906637048eb2348d1222e975222582f20dd88b621290963018b9e3548196331908e50893da036965e44e951e50d93421158dc20f78c1e52848df1b68b0a50648d322e975222582f20dd8b562d788bf3518edd0ddc9263428d223d796960dd837333684f6055842d0bcc8ae225975222e82f221e8d0a34883723d742f30bc8bb221e8f5d0bcd7521d588ba22d81962128cc621891ae547887a38582f121ed09602742f35d4875622e88b606588ae225884a3318d2a3428d223d78bb20dc886221e91ae0d3951e4878ef648e9716597862e1f4958202982f10dcd18203d837258f487b065886246b951e45148630e7845611783ea2bf43971538395217c48650e8099216c5c22378669211cee22898a75210c6de0809606582463b2cf82aa5c4863920fc6ce5ba47ff1ff8d3232b482337684f210492c11ffcd32545471f4e495c2190804e33b420711482ea115871e20041ff07f8016081407b25b8079061d2e606140b302c88b11a2c7061a2416705281651f1cce61c2478b0ba8a310dbc87644642a3004836d033c0ce0a847832c789d51ceccf61e0471308a8dc51b0cb562bc45ab0668931014cd6e01441a706985a9063d09606346a335f8bcd070c90e07045ff1dc95a517dcdfe17f45932da910911dc6ce5c0404b2cc8049060cb0e060416b05a8fc911bc92e52241bb2ca81b911acb3660243b32c5974d0e9c46e11d428f1ad936109dcb1e23442472be846906dc6aa0914163429828d026c846573403709d80361b494ca06d80fa02681620ec83a5058c1620ecc5f653142af51d81630ab864900dc16242b80350abc73a1914037058827600d82c21a890c61f1416309d80360ab82c21a894ca06d80fa043809a31985920ec86c21c485f2058878a2308f9e4028e4a6088e9d1e2c70a0d880f258f878659347130e988c219246c300d82761a885920b090b219e440b3548dd90ecd4ca06d80fa093840a0ec8f9213a82870c4969500dd09a1b280360a146a31fe86a242686d11a8c27653287de06d85f219287fa421889d1a2c6a215ece5a1a2427715e827642787f91a7cffe411457b15e841e1b482761fb8c662cf972e18e828637881d6073970e327864e2d8836f2d5836e0cb83cd15ec27642687f90c2ce82450427709d830a4278201107c6d25e6427709d8c660f583da15e972e2e7841d15ec5920c2c30a31983d60d7970e15e863b1b48b3e0b6457b0c28c660f683d60d7970e145857a09382c642686c915ecc660c696962a744170c783d90c2c4160c2970243184171b4909e5c0436b0c594a50c2d0c61b2427709d86d21b2836a0c283da4318c650dac2761b286d215e81d618e8c5a31983d60f6830e0da848a34c811a2fa947d0dac3da0c3836a2b4883e105463b09d86ca43186d115ed0b2232427707582c609d824e080857a02383d64278c6515ec27607582c6007857a055830e22f847d09dc1d60b1830a0f694a6319827623290b622c42770c28276216457b07582c6026801e05683a733b8645026d3da1c482021a781d615e81b600787fe04286c20e98c660f683d602685ba18e8c722e78baa42c90510e9c3a61c4c57a1a781b600787fe04286c20d784720f58c6643192d91a7c57a04286c20b1824e164d09a080457b1a787fe04286c2004853216485ba15e878a1c496311a7d09a1ff810a1b080361a747c700d960d1e9d04e414901e36947933b990d11e0c96a30482ea2e0443710d911234292c11dad67251c839d1d7c8760b9845d1cac50231e46ef571962a2d48496) (ReplayFast.packedGroup 6 0x5e28946581801e03d80420c3816e02b8f9105bc36635840af02b801900ec03a07e40bf08b8299010c01a01080af4238125010c01a5e28946581801e03d80ae2d8831e3ec83da1d4804216980be42586cd02fc9261508dfa1f140af006978a251960600780f62d583663e4874e22f9051021d4ce3e48b9e58f407f1b79096006405f135836a093401b5e2801e03d801a1de805e5a580862c58b3e3c98b2a2cd86d61b282b20af82c23bd804a1458aae23696062518f5e2d8937a4e293764df870e3d98dda31f954e51b8f4a06b8c6659c823a01f83321a881c2596924e33d92f501fd4a613a874e412405f006801e03d8c4e3488de602f975224983625d682c20f5401b00780f601f9696364846654c8d22379805e02a80be5d488b624983625d683d658c848610b801a02b893205d40af00780f601f95325a58d2202f97520d883d624985b25d6405f348817201788ba1c9407f01f90f21b6977a01f801e03d90f23768f5e16c8515021d1ce3ed407f197801e03d80ae01f975222e88ae22d89260d883725d68cda2d7842624c918a1ad936605b407f02b801e03d8956581892a021826605b874e0c5940614591ce01f81770478fd505bd4523e494a6462888e31840af00780f6012960622b808613a826619780ae2d7851651491ce3f5889a10b830d02bcf5e2d88cc2413408758188ae5e7801e03d83663d78dde0998f7d017c172065819a016404b00780f60a0401f247817607983ba007950a22587f20bc958e13d401f00783ba079804a05d891e1c1870241e87fa31994da23b882a3e994f606583c60f6856a16a85b1007c91e58283ba079804a05d891e20387061c095ea5c0895e212882a209819615f879a1fc94f613c80f235496960cc835e0ef83b6505822e02b808633e81fe29d907e29e8a1e259816e007853e01780da13f9215021cf4208b803e09d80da0d4808656440af06592e64b7958648881c20a6862e05f80ae5bb441717986890eec3ba247841641e9609105c3ba41f86dd0f1c7061c0957a1d243bb22586625e7831b42286dd079c176079842a20a84ce460831a5e782b2378431b05d81e620a891e25587f20c683ba24f88d10eec1760c681e610a91821338dda23a8d290c6c91e079882a25587f2536831a5e790a224c431b07984ce05d842a4608dda20a979e1308422012870215886b624b827e0f380122e7832d079c1e60ee87065d4817614841e705d81e60f1969613683190f1c1e60ee817624783c637882b225743c71c183c5079c7060ee97523e9857e212820a0128176247880e1c0819624d96960798cda0d98b6231f8dda3788cc62568416158856a1618fd6036829a44e9436553946e18a8a76116893e0f6441710583b9116ceb604f82de0cb845a0058406465920a4a985e209f8a39105c706105493f05887f924dc7060ee975205d893641f856124dc7060ee8fa6012819605d891e24d893e2e78f920f684da1218de124fc7060ee8fa6012819605d891e3768de613684860f549371c183ba0f1c7fa41e97510eec1760ee969654c84da0c6891e25587f20bc907a536431b090824e532831a0f343bb05d891e33683ba0f1488f226892d0f1c9560f18dd90eec91e336836605d8f5e25683ba05894d90eec17624795ea0ac89560f18de1012c1762478706524840e2108fea13c8366046850e12283b60ee8049210d6963668312143417705d891e210888e1b795e9223c88e210c7065d490a605d870221087065e0488f247898d198c91e198417705d803e247888e42b8661223c176352466322594d9021c5523f1890e02141771c18176524893d05dc91e05d8662225898d198d0ae05d430309c8f565e941772478176225893505dc91e198888e15f888233a819e247880e42987fa25786b605d899244e9436553946e117845659b862e29e8a761418b7e324830252f8405264d25e0a9488f247888e26495e9266ca2228a9449264c88e24786ce263d0ba536453f00f831a2668e7a14f457f3c18ef200f41eb07a857d253c03e1928b26190493f247893742394d924cc6e619d492f01f827d23bcb560d9963d23ad702237d07e1b348d322d97021b386ca099908a1fe42670bc977a3788dda3d78d2a34c8d0a0d9851658c88d244782662269861234cb42284465f3138d2237642f35a595323488de60bc80f602fd05202f895516ad07e19d86e625796be258456b12180a600f85aa0d883be0f0952e15a895e2558de203b86b62129752354822e3d08f060a68fe6458913a44d8a2a553950e59d966e418971e26f814d16ac4864738cda5a595323798f5e2e78f9241e87f9121c4863f585aa33680f254c865e198c7f215a465f01f889a047827e58c86b61fe907a5e245ab1218fd600f80a60d883be0d7856a257895622686b61b394925d4822e09f8cfa3c1829a13c913a44d9586354969655395be0618b663d08e11121c48633680f254c807e16a87f216c895d16ad08a1fe96320478a11121c3620ef8956)) (q (ReplayFast.packedGroup 6 0x3318a5e3778d522af410f04080960c682d9042c11a3498d2e30b8de22f78225040c1ca5f582c9025c05202586de03d8c5e3798de20468d2634b8bde0d240f700480f603e8aae41f925241390524e3885d03ec9160378f2608f938a4df91c647f8f4a5778fd2418823a19b866a03c85c637d87b65c981c6493897a46689f20e4818903dd07e22e40970b582da4ff809601881da05c89163d0805208f8012024879a4018de63318d320468d2615f8bb20d280b3037965a4ed92e6156855248891fe3d283d2166860e19a409307681722458f42362823e0048962585884a524847a15f87563798bf231792c20378c7e32e8f7626c959202c9212486950e577807a52b40531b582d60b697d607593fe02480f61fd805103dc6d60b597d600486d60b582da4ff809207580521f4941e1f8949257a88360178dde1939651017d07a34c40531b5896216e88aa31540130178012014907a08040e33609655017c01201482020c680e258580e225880f600480e2014820222b9746017908a0528b3e34280864d440f70048052080839a014810a1b580f6038801204c8962257961622b975217f97465f584720b140f70149771038c05203d87f21f5810203e94ca038810e1ac891a24e85fa15e867d043c05200482024228052040810e1fc8012080809e1b78b3e2788131040c7f200480520808102422814b0048052080809e1b797722cf846a27883b1040c1021f98052004814a02786de5dc8b3e3d781320b582da30d82a20518289052c012014908a08041330148b165dd4103004805208081020e68d31040c0f622597960148012080831a5d640f31728f1619a40c30b7845d01bc21a083944d017c87a0044053004887a004806e0048052003834e01780c203c810241f911d040c0123c794aa16440c30048052003834e4228169017c0520178b1e34b9809017c012014800e0d3968e3c7822a5b780f206794aa0a74053004800e014805e014801200380c208a907e422818e22e87fa3198b2225586c257640c3004957236b938644d958a014800e03080f23dc906641a907e422818e12f87fa319833258c8f1e0e340f33bb8ef61a69731030c05234b8052004800e42287fa41f88ba41489563e795d9014c01200380da2da80c25cc96de1ad82a644d913e36b958a56f91f24e1952203c810234a976e0148e2e422871226b89b63fb92ce45c813228d80060f887661114133004800e5cc86b604c876632341032da80da0a98dae4e1952244f95de44d958a44e946e55394360038ef63dc906641a8f1a3c784ba06483e60f8920e51685e21c540f3004800e03097325b786b62da80da0a98dae4e1952244e946e50d822a086976e3bd8f723c6908a31980f23318dda3638b223e6837d03ccef629e879225a89721298df1030d07e0048b6a003803e33e96de030888204a822a36283e624291b5017c6b6224404b3788dda2d08d2900cc3d614580320d882621c283f21098d9213c40330f584ae00c40130178011007c3660d780f1004c03e0128012058801d00cc3621c2401f004810211d804a052960600f819e004801e03d80320c3874e2208cfa049836605d403300780f6052960605f92da1b68476012892a23680125348f920f6812613180a63e1803211f8382226942100cc03e067857e2208cfa0a9913a44d954e51b94e2543862e29e903a00c850a4209056590822e158417f1cf87425348125052c01e03d895611d8012052870a23583620e990823198dda0a18f91052c01e03d895600486fe1cf87425349082319900a3988fd9012c01e03d804a01786de257405f41f8011012c012420801e03d9606017801241f8049049c98240241034208c6503cc11a5e1407f39f8de5017c242532805d012d60600780f61b789621cf8b3e1f288325ac814a0128c4a3e4404b13783c2378404354a8719006cb5e6184013006801e03d978a01f80420a389565d488ae22d836206581022d6963e2fc801233a804a3548cb637080f24d2820a452404b006801e03d80420a3801233a978a01f895622d81965d48362212804a336811308283de332829d004c01a0408b5e00780f6010895622b828e5d483622d6963e0498c6e5e2807e04188b600f867624c811211c94a60cb8012005899605f804a336827e32f8af62a4417f32d8da209f80f1040c1265e2807e00780f6010828e25588b606597520d8884a006837205f8102352417f35481762fc8bd23708b624d28b9256194a602982a505dcf920f582de029845e5b582a5049d78a01f801e03d80420a3895622d81965d48362212801a05d81265a78f9202982de0a985b244e893250d803e33a845d05dc01e03d804225597520d888b622b884a0a3978a01f801a2d6963e2fc817e00f893205d417f0658cea42586da55782a644e951e50d93421158dc20f7829105dc04200780f625597520d888ae0a38b5a4c1963d010d6065e28946010801a05d8ca6423840105dc01a5e2908e05bc94602bc4625814043) (ReplayFast.packedGroup 6 0xf8f1e01286e200480023a88f723ba945a4b3815a236890a2448cce1e2884a12582fe113415b0099851043c03e4228261039c06e02840572ca81b657880e609482d5012c6e200f810e07780563cf810e07786e22ca82aa03a800601280021af82da5a9815a05786462a68a963478e35043c03e001848e012c6e200097ad002cb5e2d6854a3264007012800200186d643c804a00080061b58f3e002404b00181b9002cb2a22994e603995e1001c03e42286e23b7824609a8012012803e00085ae065914644d950e440810e0538d2a3c9822e1fd8dae4e1913e57794fa56f913a50d80d62ab8b8a3a88eea05b89565d48756002929a43a89b22628fe627b8aba0018d723049565043c6e23b782460008012012803e09a85ae06583fe451400b4ca919645b804a1b880120358ede043962a0b9844e1178c8a33f84062d18c120028ca109ac6e2000803e099c67642886a624a87f625741eb195882d012c03e42286e23b78d2e17a81ea22e8012012803d090d2c2376404b414904e3e695f633096964b08049043c002212810e1b886d654441bb00f8f6a42f81b9043c03e42286e23b7810e21280021fd85ae25588825818d2a118410f00f908a04341eb2be8acd043c6e200480d6212800200f87f6090826242581ea34b89562368926247810e4e28aae15f94dd043c22e5618f4a0a68616043426300f9096091424324a8795089cc6637641e710481e5080c1c619941fb12497860c4830e09a969612a40031b8800107ccbd65a541a351396ee068862d063cd2a2ca9739040d08a00f400300f908a17a800201640fb1ee9132063405b00f909634a8b2a5da8bee2a640574258059000c03e01585ea03e86e6000814d03ec05617a803e22d8ede34a85665408f9a00096065a58dda4008955015c5ea004803e19d80fa03a86b255b8ede34a8b2a377976a1938a8e38d8056040816757a895e2258f6d040c91a24895da3db97523e7875103ec5ea00f867600480de0598b6a0a9913644f8dae56294fa47c95de4e18ede34a810205f824608a8ea23c78d8a03e8f720d4875a27c8e0e43a962a07bc3e624284b903ecc1200f80de2da82a636b93863a8913e5778b8a08a91f244d95be562913a50d8e2e37180fa58b838a12541035ee88b61a6950204095da36f416717a803e19d801222e8d42414904e57d816602641eb34b81ee22c848a104840e4b08f6e37684d225541e70b7850d076c5525514113336811213d41d71e8855e16541cb115845e1a18975070cf0e3c690e902dc55602d859506cc6d6257407f4738f5e01f41ab2d78c6636494d504dc81a04d85ed062cab245889b61df4183319972d05dd5de47c89c216340cf06a80cd055c6de053d2da4f89751052c0ca3b04133430809d043cf2619a410319281ea19040fb12c8c8e0f8956503dd09630840f311b85e625340b341481f2413409705f859a0528595024d69a4c98c2e046405f06086de425968d014c33e12d404721e805201186de01793da16d907a585405f0118b3e01480925088a160178de5024c0462cf86de5188f0a00f805208f801204896a63d382d205c93fe04c8092018967a531879a4018ffe24594c23af8de64118cc6046857e2ec80b1011c052004810e02586ca0b082b603c810203e8aae03d804613e40f301480961b2810e03c8f26029823e00481764e291fe3d28189025c10e014801202589da2cd92fe0b381b2055814e122847e349832a1cc8961053c8ba428949222e8b3659e8c5e4ea87da1e19469043c6d604340f303c814e04340f3053805202589da2cd82ce06c815603c8d2e4ea848a42888b903cc14e014809627681b22cd82ce05681c204b80a6189937a4e2954e47f8f4a03c41c322c8649025c0520708b2a0ae810202541c3014801204896a60b481d604081d9053cf2601486d61b282c20ad814e4be938a05d810234b8de62a6908a36286f24b0417701482c21b2862634b93aa4288781053c0520b086ca1b58f26029823e48891fe3d28176276812e07080f33bd823e3c9818e0048916418823a03c866e19a96ee1568df20e18aae4ec81c6053937a49c81aa261888a51b8e1e40d8a79070c18e0048d2e4188df61f393a905dcf26029823e004810234b8dde3798d522fc8f7626c891603e80f22ab8eea37c41030048ef605d405308f80120148b3e2ca8b363c981021b586ca0378ef62ab938a4dd937e47f8f4a56f95de038816a0628b722d4418b063817e06287a2571418f2409455062c59a165850a14185525908902571417f1ed976505aca2235d8abd040c0522cf8b362ca80120408ef605a817703e8aad05acb3e043d08a1fd907e585410b1fd8961040c1d6025c8b218f405301486ca07582d9014c102025908a1b78052040809604381320428dde379864e3f7816a41e88b905accb600489625998732594414b142972504cd3fe01881da05c801230981321b789e104cc012037823e3c98ef632e8aae4de93764df946e56f95de59689f2)))) (q (q (q (ReplayFast.packedGroup 6 0x67817242296d242a90de2329569024d08a04c80ce1f3801630980d602482a62e8913e53e91f257785a20eb83aa1668b860f283361c8856e0c19152476409303387ce0058c2603580920a98ba244f951e53e91f2577929216897ea5f7859a0f090ca23188e1024c0ce1f38016035908a1ad814608a829644d913e561958a56f94fa0058c265f780d65fa822a362809224280a1051cf562c49461033d08a04c80ce42496d1033d09200580d642286ae38f822a0a591365628d8a07b80cd034c3e612e40cf00580d642286ae38f822a0a5913e53e8c2644d958a362875a5fa95de56f9586547924e02480ce2368e66009805a0cd833e4bd825218c83b9033d08a1ab8e3e00580d608a8296561913656295be44f94fa024879a3098d8a1d697ea49397ae577913a50d89522128b8a27c88620b182be4bd40930058c2608a80d6362875a5fa924e1a397de2a8973e4bd80a20f882ba0af816a41c9255005c0920059421023c8ba0048d1a580905100bc45e00b8269005c09241f90964268c5e051800e3a5814e24c88b60058b6a1114017425909a051800e0248c5e41f842a0518f22024907e425909a0038e96033822e00480d20a69136543906244e9436080814e24c88b63d6827a3318f5e3728bb200589562369606568870e04d84562048205005cbb200488b602487ea3db894a20382060f784f2336808e09f91a600585f20c2427b051809241f9096426800e3a5814e24c88b631781f1051d09a02481460678b6a10e414742680120248e9603482a636b9386051828609e8f1e3dc427b41f80924258c5e2c19111051d09a41f86760248e9600480d20a9913656f958a44e943610e84023c78d8a08a8e2e05a82ba05188da5768e6612e870e0ce83360cf83e61be83b252792760b28886117414741f909a100869a024843a22d8e9619d97aa10c839a105814609e4403024840210e444734c800e07cc1f2376443b1a696b910bc6c65818ccd10acd3202a8dd9100c0923a588b61a68e6e51093921c7864a190839a17d85390ffc86e18b409341e8091007c1e200740934248091085c216088953d0d3c6220a485e1012d696210831201241070a7828a5164093041834e422908e3f5800e02441070d3810642e83f322e809e1ad9179041d08a04142eb0ba8c160eb434f42390920d3800e0fc8012033908a3f584221008cc60ff44270e98095108c482367440303487ce2da940e44f91f244d950e44e946e0e99102025434f423908a42481073f5834e1ad892a57a81060ffd31637943f342293c9033cb061198ace3788d0a3f74003033800105ac16a00043c75aa8001052c14a00043c33fc80010efc792000403b00e80010eec73a00043b726680010ecc6ee00043a721180010e6c43a00041ff07f80010e4c716000438f3568001031c0c6000438b3b2800101ec07a00043270c98001064c19200043873ee8001061c186000437f1a080010dec5da000412b04a80010ddc49e00043733be8001069c1a6000436b3f080010d8d64a000435359b80010d2d65e0004347233800107dc1f6000432f52d80010cac99e000431f2d080010c6cc2a000431729480010c3cdd200042ff20180010bcc65a00042cf4638001067c19e00042cb33d80010b1c96a00042c328880010afccd600042bb28a80010adc97e00042b325b80010abc97200041af06b80010aaccea00042a33c080010a7cee600042933b880010a2ceda00042873bd80010a0ca6e000427729c800109aca7a000426733e8001098ca7600042535268001091ceee00042030008a2235c9161077cd722af419b26b8d7e3f94103212975218b845e1d5802d010c002065801204085ae06780424518dae4e180023bd8375010c19606e8002066819600480d604086da43c85ae33e857e220965e44e9436553946e504845e115862e3be8a760b98526324804247241bb1b68bd906dc22e000913656f913a51b8df2289861a29c8a762ae8bba320418f34c8ddd043cc66158401f0d894660074103040819609986a64f690f2000857e06790a6000801230980d624a86a65b4951225792b233e879a507882a209818e06d820a043829658690e506dc37a19f41974269401058c162000418f119827213c415f000815e34c96a21048b424b092b9057cd32122415b00080d65974103040815a19d869614b84321c2815e191939242f8e71057d58251d869614d853221c857219f8aa64e48f61056c102056939221f415b1a5864614c859e21c82ae19f410f0a5800244e913e51b94fa31483461d8410353c869652540eb1538691016c20e2e540030408001015d5ee2af404b13283cd000c5ea0008ede295403f1a98dba25789225d440075718df226e8e42080400300f8ede00085ea1b88012001800e06380e900fc00217a80060038059000c6e200086a600f8ede015403f00f908a001810e08a80021b896d2004803e2da914636b938644d95be562913a50d86a63c78e2e1c480e226c89b60018d8a) (ReplayFast.packedGroup 6 0x87825252b408f22e80b20044043019801201480f600a819e00580d607f82aa01082a644e913644f951e5619436553946e54395de4d08186370906e4198d563598d5e023813e0a4815e084821e0e18ce2094945a1878175023c05200482aa03d801600a819e03580660a9951e4d08dc23598d52012806e1ad82723d58302531837a3b489a901bd096014406721e8053012809200a819e019805234c80aa0238241014c04a0248066053802a067801600480d601486b63d68b1208b829a56186da44e954e061913e47c806e1ed872a14088760b98292188858a000954901bc0520128092019814e1ad8f5a2c4822e0058012035802a0678f42080819a1b6829a44d950e4189102561913a553818654795c64e58b523e383b9019c04a014802a067801600480d600386b603c814608a8d8a0a5913656293da07b8129014c04a024802a005805205389321fd804207f88ba34c80ae0a3405300a801600480d60d28dae4e1913e5779136562913a51b8286067848e01495223dc8f1e3c6906641a806e0198b4e3228c8612d84ba09d833608382ae0c94067005802a0a18dae4e196d23dc8f1e548913e577913a51b954e06780662a183920e2881213b40673c68f1e024801200581c2516932a4aa8d022d182c6304806501bc02a0058012035834a44d958a44e946e0a1819e0ef826a098945a0ab82c601b84ba12f813a3248e8d014c016123802a00480d60d28dae4e1913e53e9136562913a51b954e0a1819e039872a5488f723c7906641a81020af82ca0148a860e4838a21584ed014cf1a07080ce39a83e6014410300a801600480d60d28dae4e182863dc906a3c68f1e548913e5779136562913a51b943606783be09a945a0ab806e06440e7005802a00480d60d28dae4e182865488f723c780e60b282be00a801600480d60d28dae4e1913e5779136562913a51b828606781020ac838a3dc89f2419906a300805a591410303982ca0af802a0058012035834a36b938644f95de44d958a44e946e50d82860678f723c681c241a945a39a8192300814a01b40e7005848e1a9804a1fd802a00480d60d28dae4e19136562913a51b954e50d8286024819e0e783be09a82ae040895223695da1c395223dc8f1a41980e651640cf5168df24bd95c630085a1024d082012907e024802a15f819e005801203580ce03c800e5a88b1208b8f420a6819a080913a44d913e561954e54395de061835259d906249395c64bd81b60b18c1226c89e503cc6b65ae40cf5b4800e06e409341f826600a8882004857e067801603580920a9844244e913e50d954e51b91f2115835218a826204e881a32480ce17b840646481d649a40cf04a800e13b409341f809900ac04a00a8092033909620f40cf00a82aa2da80ce22d801203d801603581061b3813203c914644e913644f951e50d946e54394fa57793425f983c2370906e4198d563598d5e04f815e084821e0e1949e49f845e1148816221415f00580d619a866e3ac855a0e3945904fc01609a82620ab82c639a84e619a866e04f8eb63e041331b380ce22d804a024842d041d09600a40f3024892a012895203c8f6d00ac0ce024801601296f21b3802a5a8831e11988b20578d32078816e09b8821033c04a02488de5bc402b2da80ce01280925b88012005914636b938644f91f253e80d63c88f7209188b6053802a1e68956542960605b94ba3428f1240a402b0a2829e07696ae02d802a04183ae0e891723008359024c00e02440cf024800e16b409b01293d9024d6e2012d08e01240770af90ed012d092012809a04c819e00580da024908a00487ce01d81d20338d3202a8dde2c4822e3d0829a44e913644f954e54391f241891025ab80960a483d1074c01201d809a1f38092422804a04c819e00580da03380aa0638b1208b8f420a6913644f950e47c9062440859a05f95fe5ab95c618781b501dc09a1f38016309804a04c819e03680920d2913e54785d60de8ba253e807615482ea5f783aa0718bc643b923e405890621583f644a404b424804900ec03a376404b42280ce02681320678016036809200486b624a827e30987ce57a88ba5d4834a1d5913a44f85d60de8ba253e91f257789b226d89ae0ba97de57f90ca074830e3eb901217382923ae403b5a5831201281fa50e803909fcf562c4846609c8aea1ad892a0c094f63b493a5007c35e007427b3138d260c480ee376948e519804906fd0de5704163437814504cd0920268092422801600486ce19e813205888b25bd9606247872e160864206f95f218141631f3801630980da0248b6a4518ba244f855215594fa47c95de5fa83aa5f7859a0f089ee14a8bc63b5413342286ce024892a57a88b6033c092058409b4248092005804242281ba07f85ad024c00e02490920044093024908a04c4093422809206790de2da81720338d324a088ca545904e0bc809a15d40cf0338092422819e43790aa2da819e22c82f25b995ea1cb877220240cf0248b6a)) (q (ReplayFast.packedGroup 6 0x5a88032319801e013822600e80925a588a23e6935e023404f012800e01a96a200c8c66372811a0d98066013406b00a801e0058052036834a547929244d950e44f886a00380320128042043819e01a88fa08b91023d08612128819a08095a208e81c657180020bd8b5101ac0320038052012801e00a886a024807e00580da0d2913a50d819e01a8cc63728f5e11783660b7811251487ee51d406b0108032003804a024807e31982265a58d9a3e6806a40281265318f7e397807501ac032003804a02482265a58f9a06a81ea1f7403300a80521f080320038016007815a547929244d950e44f80d6067804a23e809201087b22508f5a2c4822e3d0819a08095a234d823a30281c64bd82ee000403300a80521f0800e00c8016007815a5479292012908634c8f5a01b804225088da01a8dda5a58f9a41488a2023c08e40294c63df878e01d408f1dd94c63df807756e904101bc00e00c804a00a801e005815a014908634c913e53e884a02381f101ac032005801e056913e53e80d6373806d00cc016007802a056951e4a4886a06587c225088fa00a8016007815a44f80d606587c221a951e4a4894247c88f2239906e41a803205f80cd00cc01e00a886a005815a547929200381961f0894223680d644e954e44f91f236b938602a804a1198b123d582722ba94c63b480ea165401f003802a0128032319801e42187fd007c032003804a02481aa014801e00a80160368b6a0a9951e4a4806a177913a50d8042043822e31988fa18d8f42128879a08095a204d844e0b794d258883d901ac00e010804a00c810e007805200a885221980160368b6a0a99136543913a51b943608b800e23e8f4234d8202066823a56890ce5718b5204d82c60b281a60a082ba5134033007804a010802a0148016036800e1f080325a88b1201a863501bc00e0128bf24b083aa0cc966901ac0320038052007804201296a22c4822e31d913e53e884a02380921ff403300a80521f0801e0058b6a451951e4a4803223e894100cc02a214886601487c200580da2da914644f94fa1a39136543801e00c822e3d08d36080819a200403300c802a2148866010809201487c200580da2da914644f94fa1a391f244e946e50d801e012800e1198b123758cc63d78bb253180b607685963a983b25c982b20a04033007802a23e8852219884a0248b6a0148016451913e57794fa44d93d244e94361f0804a0368bf24b092ea01a83c20ea8c7e342843e1128e3a413950240390261c2875658a820643a8bbe2f28f2e41d401f0128042003806e3198032007827a0199696013d47612a8cda21c840e3934033012806e319800e01090de014809206a804e1f7809a230947623b962200c404f003846e179889e10c81f6013864101bc042012800e01b809223280ad01bc06e00a80521f08042003816200580da2da914644e913e547943653e91f24a4868e250906a23c88e641b80b23008ae203385120b982ce0e8845e0888075033cb6a00a8016451913e47c80da1f0913656f94fa1a380b23008596003962a571923e2d483a20b082e206240b300a87c200580da2da914644f94fa1a395de0f097de5f982ce085962901bc042012800e212806e02480af1ff8e6201a408f003802a1f0804a4b08c3207992e901bc84a01090de012802a01480160368b6a451913e47c94c601b8ae101ad2c230c8d0a55687a638040671fb9661003c00e016d09e00a400f003804a02480ae3198052010808e0168d322e9840a08a8066067801603682a6547929244f95de44d958a44e954e00a88fe04a8e8a25084ba1bd83fa0cc879a20683d658c86220478506018953e4d68bf9016c052010805a08a8066067801603682a644d958a00a88fe04a8d8a034405b0108b120238066014819e00580da0a9951e4a49136562913a50d804a02b8c66024802a23f84a2250879e02c839e0f98cc61138dd60b78d522c89506016806a008832d02cc02a019819e00580da0a9951e4a488fe250879e128913e5779136562913a51b954e50d86fa4939206064821a08381a25bb834d02bc02a0198016056951e4a480521f0808e23f894102ac02a06782861ba862a1658f7216f8395023c052019802a213804204a8042024806600a886a34c884a012817901cc2c636d406700a909e00a88fe0198d8a08a805200580da565913656284ba3a2913e57791f2010800e437804a0238092531935a4e480aa1e787ae02688ca00983e6490924e45992f60d582c601c89e9026d0de531809a50f939231981be1c7864217d87460e040ab00a80160369576166884a47d409b1fb87de227871d024d08600a408f019802a0148016036959644f91f208a804200390de23f804a1f0957621294c6166806f4e491f5019c042003802a4278161014c09a010d09a00ac01201480f6012809200a819e00580d6019806e0108bf60fc82a644e913644f951e561954e51b950e5779342061808e3318d3e3708bb241b9066355813e0578212) (ReplayFast.packedGroup 6 0x6b857e02f826604494c63a980de236906e2438906257879a025921605791ea1408ac25438005005d07e014801a02694625318ec63a98e7600a801250880de002802e5bc80e6362891608f8046007817200e826600c884a46d80160fa91a246a91ae56f95de4b88ac201c837203f40332aa896100bc04e41f809a022402b006802a42693d900ac01a002801202d87f6042810621288da00a93da41f814e58588b65d48d8a08f81ae0a1875603e80563a58f720da937a4e2937650d954e51b91c656f802e02084be03882ca3a3851a024402b00f907e00c401b002908a424907a014809a01d801a00a8042036806a22e8d3206395ea48996960c8960501ad09200480de002908a014802a03687ce05681ae08280ba008806a023905a35f80b21708fd2215922a48b954e20791f201f83ee612408f424801203787ce01a93b615681ae309800a3dd89ae02c8fd2215922a48b92363d2954e577926605880720bf406b42480120378c26002906e2418f7626b80b1010c076006800a422809a00a909200487ce014907a0558d8a08f80c601180f6212975206b80a60358a161d580fa04b8de637d8cc63d791ee2ec813d00ad092422805241e89e2108401b01d9092422805241e804200a801a24a982900ac02a422909241e809a023807600480420378c260028052362946250f951a3818e220508cc634c815a06b8056054820a01a8f7600889b226d944e028945a46e946e0e9402b422909241e809a023807600480420378c261f3805200288da41b95ea25788ba5d4801a1d5890a5188f5250f951a2778e06050802a3318151023c05222d96da57a946224695da50f811501dd092004908a026805241e800a046803e43c88da0118d8a08f93ca0dd94620d08c260158ea63af8ec630380f60298f7600789b226d811e1ef87aa3f8807605282ae0b892b64b192be43f91c60ee851e00980fd01dc0a218081c6470923219c400b03b808e002804a4269086043816a01d80ea04c886a06b87c223e89424a292864a3954e56294fa47c807e50880de1a3800202b8d8635e876d02bc0de04a9849000c2e2000400b02380ee02b908a424907a014816a51e80ce03c812200280c6518884a22e97522968f4606b815a1d58e06388820a2b680ca050918a0088cc62ec964221891b248d412303b908a424907a033805202380ae22d95ea25880c651896062478f46045c7364fa40f303b908a424907a033805202388da24595ea00288b5033c052051408f03b808e012909a3e582f9012c0ee033907e012408f422808d03bd09e4239096033406301897d1024c1ae59c8802020c2be0b0826101bc06e04588b62588f6e20e869d013c04e05995da22b967d01fc5ca0a4862901dc0620be404b02b8435010c092049401b026807e0128062010807605680ee04880f25a580820068fb505ac09a5dd41630a8850a38282b2498412701893f502cc7ce0378f4238a8c2606b80b2493850221d836e3e2860a48591fa0a48652439945902cc1ae0498f42037815e05892f60b189f20d192c60a480b1058c2c2077415f4bb92fa51b91fe109415b01d80420488361055c09a0558c2e13841570268f5e3ed8c4637941535f98fa201e41434388ddd00ac1ae58a802a0f8823601782ba3dd92fa05089b217490e904fd436218402b00a924d04ec09a3d641374148d323e695f65a58412090413302b8f59023cf96023941904ac2322e541270af82ca4bd411f08f8c263dd89b6015811e47091be4bc92be53e816a05282ea417411f12e87ba0c6973e27c92be461407b06b875d017c2ba01740570ae8efe08d805500ac02a5cf91864af849a052944d00fc07a0468daa00f411b25795ea1f49751044c2b2142837d036c01201180f604896a60d8807502fc84a22080464b640b347f8095022c0525f4405f08d8abd00cc09a445400b02c810e11980be02b80120178052002803203681220228315043c0ae5a440c7014801257a970a25840b311980be02b80120148de201d80420d881520488a0256b403300c804203180b1003c00e055405f003805d041c00e06c41030038181011c00e01140f700383c503cc00e5c340eb003841d00dc00e00d40e70038639036c00e33740d700389d9034c00e5cb40cf00397ed032c00e09240c7003825502fc00e09740bb003824d02dc00e1b540b300393fd02bc00e2c540ab0038b35026c00e2cf40930038b39023c00e2c6407b00386a901dc00e0b4406f00386c901ac00e24e40670039429018c00e1ae405b00386d1014c00e1b7404f00386b1012c00e096404300382d500ec00e073403300382d900ac0ca02e944d007cc0232e4017003826605c970e01881c9003c05a01a800e00c804a010810e0058052036802a007819e00e88fa02f822e3d0913a44d913e0668202553950e56f95de01e910234d823a19a866e27085ca17196ee0138d320898d525a591620318b660c495060ed8e060088329013c57e0ff403b0128042003806a))) (q (q (ReplayFast.packedGroup 4 0x21a80fa01589424a1928e54391f24188df5007c09a018813a08f87c20008d320348dde4b08c7e32d8cb2549884a25092864a3958a54395be53e88f6216866a01780e24ba8a4a0bb934d000c7c221a81ae250928a4a1928e553958a47c800201f80ad005c006426801a5084013001909a026908600a801a01694625318e763af8ec652e80122328006426809a016908600a801a00d87c20189422037813a23f8e7651894c63b18ebe52e801221289424a391f216694fa4a1958a002823e4ed855a1558ea60078d8a01580261a39331004c64a190803a151400700a801a002802e0018012014809a0039422036806d004c006006802e004802a00280160a180220378f724de938a4df954e51b91fe577817e0768b8a01c809222e8d320118135008c0160a1801a00b802a0028006004806602a93aa06b8f5a3318f5e245823e1da8bb239b8f723a9937a4e29436553946e3d2807a09a866e41880920ad9725005c01a01b8007006802e004802a002907e014809a50880de005857e02f80da5a881ae099815a044820a02e8022001964248a922e553946e47c95de0d481da2e280720244007006802e002802a41f8052508809a00580da00496a205680ba008820a) (ReplayFast.packedGroup 2 0x518400b427908e4209096027800d001c00a006802a001909a421809a04e88fe3628012005801e31981021068de23318d323d7886a06b80261e68942008928a029943603083cd009cbe231994525098085008c006421801a426813a002802a23f8d8a0048016007810234c809a018823e)) (q (ReplayFast.packedGroup 1 0x3c2906641a800e424909a421809a04e9462018805a3e58f4204394220008169003c00a001800e0128f4200b400f00280063c2908a014809a) (ReplayFast.packedGroup 0 0x28006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z521:=zu 10 0 [11,2,42] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z530:=zu 10 0 [14,2,42] (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z536:=zl 10 0 [11,8,2,26,42] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z543:=zu 10 1 [11,14,2] (by decide)
  have Z544:=zu 10 1 [11,14,26] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z546:=zu 10 1 [11,2,26] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z564:=zl 10 1 [8,14,2,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z569:=zu 11 0 [10,9,43] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z575:=zu 11 0 [10,27,43] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z585:=zu 11 0 [3,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z595:=zu 11 1 [10,9,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z600:=zu 11 1 [10,3,43] (by decide)
  have Z601:=zu 11 1 [10,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z620:=zu 12 0 [13,14,4] (by decide)
  have Z621:=zu 12 0 [13,14,28] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z626:=zu 12 0 [13,4,28] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z632:=zu 12 0 [14,4,28] (by decide)
  have Z633:=zu 12 0 [14,4,44] (by decide)
  have Z643:=zl 12 0 [13,8,4,28,44] (by decide)
  have Z644:=zl 12 0 [14,8,4,28,44] (by decide)
  have Z646:=zu 12 1 [13,14,4] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z652:=zu 12 1 [13,4,28] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  intro h16 h24 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u25 := (m.pinC 24 0 (by decide))
  have u89 := (m.pinC 24 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u127 := (R u63 (m.sepC 62 (by decide)) 63)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u9 := (m.forcedC 8 0 (by decide))
  have u73 := (m.forcedC 8 1 (by decide))
  have u17 := (m.forcedC 16 0 (by decide))
  have u81 := (m.forcedC 16 1 (by decide))
  have u33 := (m.forcedC 32 0 (by decide))
  have u97 := (m.forcedC 32 1 (by decide))
  have u57 := (m.forcedC 56 0 (by decide))
  have u121 := (m.forcedC 56 1 (by decide))
  have b1 := C4Bank4242223x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have b25 := C4Bank4242223x25 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u25 (@R f) m.upC
  have b41 := C4Bank4242223x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have b49 := C4Bank4242223x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have b65 := C4Bank4242223x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have b89 := C4Bank4242223x89 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u89 (@R f) m.upC
  have b105 := C4Bank4242223x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have b113 := C4Bank4242223x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s652023 := ⟨⟨⟨⟨⟨⟨b1.1.1.1.1.1,(zu 59 1 [57,43,27] (by decide)),b1.1.1.1.1.1,b1.1.1.1.1.1⟩,⟨(R Z643 u9 9),(m.filledC 35 (by decide)),(R Z643 u9 9),(R Z643 u9 9)⟩,(zl 27 1 [26,25,31,19,11] (by decide)),(zu 43 0 [42,35,11] (by decide))⟩,⟨⟨Z180,(m.conC 7 (by decide)),Z180,Z180⟩,(zu 17 0 [19,21,25] (by decide)),(zu 30 0 [28,22,14] (by decide)),(zl 45 0 [44,47,41,61,13] (by decide))⟩,⟨⟨Z298,(zb 20 1 (by decide)),Z298,Z298⟩,(R (zl 20 1 [21,16,28,4,52] (by decide)) u81 81),(zu 35 1 [34,43,3] (by decide)),(R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z483 u9 9),(zb 40 1 (by decide)),(R Z483 u9 9),(R Z483 u9 9)⟩,b89.1.1.1.1.2,(zu 39 1 [38,37,7] (by decide)),(zu 53 0 [49,37,21] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.1.2,(R (R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118) u128 128),b65.1.1.2.1.2,b65.1.1.2.1.2⟩,(zu 13 0 [12,9,45] (by decide)),b89.2.2.2.2.2.1,(zu 43 1 [42,59,11] (by decide))⟩,⟨⟨Z218,(zb 7 3 (by decide)),Z218,Z218⟩,(R (zl 17 1 [16,19,21,1,49] (by decide)) u81 81),(R (R (zl 31 0 [30,29,27,23,15] (by decide)) u16 16) u24 24),(zu 45 1 [37,61,13] (by decide))⟩,⟨⟨Z328,(zb 24 1 (by decide)),Z328,Z328⟩,(R (zl 21 1 [20,23,17,29,53] (by decide)) u118 118),(zu 36 1 [37,38,52] (by decide)),b49.2.1.1.2.2⟩,⟨⟨Z520,(zb 47 3 (by decide)),Z520,Z520⟩,b89.1.2.1.1.2,(zl 39 1 [38,37,35,55,7] (by decide)),(R u63 (zu 54 0 [62,38,22] (by decide)) 63)⟩⟩,⟨⟨⟨b65.1.2.2.2.1,(R u64 (R u63 (zu 63 0 [62,61,47] (by decide)) 63) 64),b65.1.2.2.2.1,b65.1.2.2.2.1⟩,(R (zl 13 1 [12,15,9,5,45] (by decide)) u80 80),(zu 29 0 [21,13,61] (by decide)),b41.2.1.2.2.2⟩,⟨⟨Z256,(zb 11 2 (by decide)),Z256,Z256⟩,(zu 19 0 [18,17,27] (by decide)),(zu 33 0 [37,41,1] (by decide)),(zu 46 0 [42,38,14] (by decide))⟩,⟨⟨Z350,(m.conC 5 (by decide)),Z350,Z350⟩,(zl 22 1 [23,20,18,30,54] (by decide)),(zu 37 1 [36,45,5] (by decide)),(R u116 (zu 51 1 [49,59,35] (by decide)) 116)⟩,⟨⟨Z565,(m.conC 9 (by decide)),Z565,Z565⟩,b89.2.1.1.2.1,(zl 41 0 [43,45,33,57,9] (by decide)),(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u118 118) u128 128)⟩⟩,⟨⟨⟨Z153,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),Z153,Z153⟩,(zu 14 1 [12,10,6] (by decide)),(zu 29 1 [25,21,61] (by decide)),b105.2.2.2.2.2.2⟩,⟨⟨Z282,(zb 14 3 (by decide)),Z282,Z282⟩,(zu 20 0 [21,22,28] (by decide)),(R (zl 34 0 [35,32,42,50,2] (by decide)) u33 33),(R (R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16) u40 40)⟩,⟨⟨Z398,(zb 35 4 (by decide)),Z398,Z398⟩,(zu 23 1 [21,19,7] (by decide)),(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),b113.2.2.1.2.2⟩,⟨⟨Z600,(zb 60 4 (by decide)),Z600,Z600⟩,(zu 27 0 [31,19,11] (by decide)),b41.2.1.2.1.1,(R u63 (zu 58 0 [59,62,42] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.1,(R u63 (zu 60 0 [62,52,28] (by decide)) 63),b65.1.1.1.1.1,b65.1.1.1.1.1⟩,⟨Z648,(m.filledC 55 (by decide)),Z648,Z648⟩,b25.2.2.1.1.1,(zu 43 0 [41,35,11] (by decide))⟩,⟨⟨Z187,(m.conC 9 (by decide)),Z187,Z187⟩,(zu 17 0 [19,25,49] (by decide)),(R u63 (zu 30 0 [26,14,62] (by decide)) 63),(zu 45 1 [44,37,61] (by decide))⟩,⟨⟨Z303,(zb 21 0 (by decide)),Z303,Z303⟩,(zu 21 0 [20,17,53] (by decide)),(R u116 (zu 35 1 [39,51,3] (by decide)) 116),b49.1.1.2.2.2⟩,⟨⟨Z498,(zb 40 5 (by decide)),Z498,Z498⟩,b25.1.1.1.2.2,(zu 39 1 [38,47,55] (by decide)),(zu 54 0 [55,52,38] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.2,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u118 118) u128 128),b65.1.2.1.1.2,b65.1.2.1.1.2⟩,(R (zl 13 0 [12,15,9,5,45] (by decide)) u16 16),(zu 29 0 [28,31,13] (by decide)),(zu 43 1 [41,35,59] (by decide))⟩,⟨⟨b65.2.2.1.2.1,(zb 9 1 (by decide)),b65.2.2.1.2.1,b65.2.2.1.2.1⟩,(zu 18 0 [19,22,26] (by decide)),(R (zl 31 1 [30,29,27,23,63] (by decide)) u128 128),(m.sepC 46 (by decide))⟩,⟨⟨Z332,(zb 24 5 (by decide)),Z332,Z332⟩,(R (zl 21 1 [23,17,29,5,53] (by decide)) u118 118),(R (zl 36 1 [37,32,44,52,4] (by decide)) u97 97),(R u116 b113.2.1.1.1 116)⟩,⟨⟨Z531,(zb 48 1 (by decide)),Z531,Z531⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u57 57),(zu 54 1 [55,50,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.1,(R u64 (R u63 (zu 63 0 [62,59,31] (by decide)) 63) 64),b65.2.1.1.2.1,b65.2.1.1.2.1⟩,(R (zl 13 1 [15,9,5,29,45] (by decide)) u80 80),(zu 29 1 [28,31,13] (by decide)),b41.2.2.2.2.2.1⟩,⟨⟨Z260,(zb 12 2 (by decide)),Z260,Z260⟩,(R (zl 19 0 [18,17,27,3,51] (by decide)) u52 52),(zu 33 1 [35,37,49] (by decide)),(zu 46 1 [47,44,14] (by decide))⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zb 31 3 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(zl 37 1 [36,39,33,45,5] (by decide)),(R u116 (zu 51 1 [55,35,19] (by decide)) 116)⟩,⟨⟨Z575,(zb 57 3 (by decide)),Z575,Z575⟩,b89.2.1.2.2.1,b105.1.1.2.2.1,(R (zl 57 0 [56,61,49,41,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨Z158,(m.conC 0 (by decide)),Z158,Z158⟩,(zu 14 1 [12,30,46] (by decide)),(zl 29 1 [28,31,25,13,61] (by decide)),(zu 45 0 [44,37,61] (by decide))⟩,⟨⟨Z286,(zb 17 4 (by decide)),Z286,Z286⟩,(zu 20 0 [21,4,52] (by decide)),(zu 34 1 [35,38,2] (by decide)),(zu 47 1 [45,43,39] (by decide))⟩,⟨⟨(R Z403 u80 80),(zb 36 4 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,(zu 23 1 [21,7,55] (by decide)),(zu 38 1 [36,46,6] (by decide)),b113.2.2.2.2.2⟩,⟨⟨(R Z614 u80 80),(zb 62 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,(zu 27 1 [26,31,19] (by decide)),b105.1.2.2.1.2,(zu 58 1 [59,42,26] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 60 1 [61,52,28] (by decide)),Z35,Z35⟩,(zu 12 1 [14,4,28] (by decide)),b89.2.1.2.2.2,(zu 43 0 [47,59,11] (by decide))⟩,⟨⟨Z191,(zb 2 0 (by decide)),Z191,Z191⟩,(zu 17 0 [25,1,49] (by decide)),(zu 30 1 [31,26,22] (by decide)),(zu 45 1 [47,41,61] (by decide))⟩,⟨⟨Z307,(zb 21 5 (by decide)),Z307,Z307⟩,(R (zl 21 0 [20,23,17,29,5] (by decide)) u24 24),(zu 36 0 [37,38,44] (by decide)),(R u116 b113.1.1.2.1 116)⟩,⟨⟨Z504,(zb 44 1 (by decide)),Z504,Z504⟩,b25.1.2.1.2.1,(zu 39 1 [37,35,55] (by decide)),(R u63 (zu 54 0 [55,62,22] (by decide)) 63)⟩⟩,⟨⟨⟨Z88,(R u64 (R u63 (zu 62 0 [63,58,46] (by decide)) 63) 64),Z88,Z88⟩,(zu 13 1 [12,9,5] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 43 1 [47,35,11] (by decide))⟩,⟨⟨b65.2.2.2.2.1,(zb 10 0 (by decide)),b65.2.2.2.2.1,b65.2.2.2.2.1⟩,(zu 18 0 [22,26,2] (by decide)),(R (R (zl 31 1 [29,27,23,15,63] (by decide)) u80 80) u128 128),(zu 46 0 [47,42,14] (by decide))⟩,⟨⟨Z340,(zb 26 2 (by decide)),Z340,Z340⟩,(R (zl 22 0 [23,20,18,30,54] (by decide)) u24 24),(zu 37 0 [36,33,53] (by decide)),(R u116 (zu 51 1 [50,55,59] (by decide)) 116)⟩,⟨⟨Z544,(zb 48 5 (by decide)),Z544,Z544⟩,b25.1.2.2.2.2,(R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u121 121),(R (zl 54 1 [55,52,50,62,38] (by decide)) u127 127)⟩⟩,⟨⟨⟨Z139,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),Z139,Z139⟩,(zu 14 0 [12,10,46] (by decide)),(zu 29 1 [28,13,61] (by decide)),b105.2.2.1.1.1⟩,⟨⟨Z264,(zb 13 0 (by decide)),Z264,Z264⟩,(R u116 (zu 19 1 [18,3,51] (by decide)) 116),(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),(zu 46 1 [44,38,14] (by decide))⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(zb 34 1 (by decide)),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(zu 23 1 [22,21,55] (by decide)),(R (zl 37 1 [39,33,45,53,5] (by decide)) u118 118),(R u116 (zl 51 1 [50,49,59,35,19] (by decide)) 116)⟩,⟨⟨(R Z586 u16 16),(zb 58 4 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,(zu 27 0 [26,19,11] (by decide)),b105.1.2.1.2.1,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 2 (by decide)),Z172,Z172⟩,(zu 14 1 [6,30,46] (by decide)),(zu 30 0 [31,28,14] (by decide)),(zu 45 0 [47,41,13] (by decide))⟩,⟨⟨Z290,(zb 18 4 (by decide)),Z290,Z290⟩,(R (zl 20 0 [22,16,28,4,52] (by decide)) u17 17),(R (R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40) u52 52),(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80) u128 128)⟩,⟨⟨Z470,(zb 37 3 (by decide)),Z470,Z470⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(zl 38 1 [39,36,34,46,6] (by decide)),(zu 53 0 [52,37,21] (by decide))⟩,⟨⟨Z620,(m.filledC 7 (by decide)),Z620,Z620⟩,(zu 27 1 [25,31,19] (by decide)),b105.2.1.1.2.1,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.2.1.1,(R u64 (zu 61 0 [63,45,29] (by decide)) 64),b1.1.2.2.1.1,b1.1.2.2.1.1⟩,(R (zl 12 1 [14,8,4,28,44] (by decide)) u73 73),b89.2.2.1.2.2,(zu 43 1 [42,47,59] (by decide))⟩,⟨⟨b1.2.2.1.1.2,(zb 4 5 (by decide)),b1.2.2.1.1.2,b1.2.2.1.1.2⟩,(zu 17 1 [19,21,1] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zu 45 1 [47,61,13] (by decide))⟩,⟨⟨Z314,(zb 22 3 (by decide)),Z314,Z314⟩,(zu 21 1 [20,23,5] (by decide)),(zu 36 0 [38,44,4] (by decide)),b113.1.2.1.2.1⟩,⟨⟨Z512,(m.conC 4 (by decide)),Z512,Z512⟩,b89.1.1.2.1.2,(zu 39 1 [35,47,55] (by decide)),(zu 54 0 [52,38,22] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.1.2,(R u63 (zu 62 0 [60,54,30] (by decide)) 63),b1.2.1.2.1.2,b1.2.1.2.1.2⟩,(zu 13 1 [9,5,29] (by decide)),(zu 29 0 [31,13,61] (by decide)),(zl 43 1 [42,41,47,35,11] (by decide))⟩,⟨⟨Z247,(zb 10 4 (by decide)),Z247,Z247⟩,(zu 18 1 [19,22,26] (by decide)),(zu 33 0 [35,37,1] (by decide)),(R u63 (zu 46 0 [44,38,62] (by decide)) 63)⟩,⟨⟨Z346,(zb 29 0 (by decide)),Z346,Z346⟩,(zl 22 0 [20,18,30,6,54] (by decide)),(R (zl 37 0 [36,39,33,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [50,59,19] (by decide)) 116)⟩,⟨⟨Z548,(m.conC 3 (by decide)),Z548,Z548⟩,b89.1.2.2.1.2,b41.1.1.2.2.2,(R (R (R (zl 55 0 [54,53,51,39,23] (by decide)) u24 24) u40 40) u52 52)⟩⟩,⟨⟨⟨Z148,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),Z148,Z148⟩,(R (zl 14 0 [15,12,10,6,46] (by decide)) u16 16),(zu 29 1 [31,21,13] (by decide)),b105.2.2.2.1.1⟩,⟨⟨Z275,(zb 13 4 (by decide)),Z275,Z275⟩,(R u116 (zu 19 1 [23,3,51] (by decide)) 116),(zu 34 0 [35,38,50] (by decide)),(R (zl 46 1 [47,42,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z389,(zb 35 0 (by decide)),Z389,Z389⟩,(zu 23 1 [22,31,7] (by decide)),(R (zl 38 0 [39,36,34,46,54] (by decide)) u40 40),b49.2.2.1.1⟩,⟨⟨Z593,(m.conC 0 (by decide)),Z593,Z593⟩,(zu 27 0 [25,31,11] (by decide)),(m.sepC 42 (by decide)),(zu 57 1 [61,41,25] (by decide))⟩⟩,⟨⟨⟨Z176,(m.conC 4 (by decide)),Z176,Z176⟩,(R (zl 14 1 [15,12,6,30,46] (by decide)) u80 80),(R u63 (zu 30 0 [31,26,62] (by decide)) 63),(zu 45 0 [41,37,61] (by decide))⟩,⟨⟨Z294,(zb 19 2 (by decide)),Z294,Z294⟩,(zu 20 1 [21,28,4] (by decide)),(R (R (zl 35 0 [33,39,43,51,3] (by decide)) u40 40) u52 52),(R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z476,(zb 38 3 (by decide)),Z476,Z476⟩,b25.1.1.1.1.2,(zl 38 1 [36,34,46,54,6] (by decide)),(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨Z627,(m.filledC 19 (by decide)),Z627,Z627⟩,(zu 27 1 [31,19,11] (by decide)),(m.sepC 43 (by decide)),(zu 59 1 [58,57,27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.1.2,(R u116 (zu 59 1 [51,43,27] (by decide)) 116),b1.1.1.1.1.2,b1.1.1.1.1.2⟩,⟨(R Z644 u9 9),(m.filledC 37 (by decide)),(R Z644 u9 9),(R Z644 u9 9)⟩,(zl 27 1 [26,25,31,19,59] (by decide)),(zu 43 0 [42,59,11] (by decide))⟩,⟨⟨Z182,(zb 1 2 (by decide)),Z182,Z182⟩,(zu 17 0 [19,21,1] (by decide)),(R u63 (zu 30 0 [28,22,62] (by decide)) 63),(zu 45 1 [44,47,37] (by decide))⟩,⟨⟨Z299,(zb 20 2 (by decide)),Z299,Z299⟩,(R (zl 20 1 [22,16,28,4,52] (by decide)) u81 81),(R u116 (zu 35 1 [34,51,3] (by decide)) 116),(m.sepC 49 (by decide))⟩,⟨⟨(R Z484 u9 9),(zb 40 2 (by decide)),(R Z484 u9 9),(R Z484 u9 9)⟩,b89.1.1.1.2.1,(zu 39 1 [38,35,47] (by decide)),(zu 53 0 [61,37,21] (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.1,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u118 118) u128 128),b65.1.1.2.2.1,b65.1.1.2.2.1⟩,(zu 13 0 [12,29,45] (by decide)),b89.2.2.2.2.2.2,(zu 43 1 [41,47,35] (by decide))⟩,⟨⟨b65.2.1.2.2.2,(zb 7 4 (by decide)),b65.2.1.2.2.2,b65.2.1.2.2.2⟩,(R (zl 17 1 [16,19,25,1,49] (by decide)) u81 81),(zu 31 1 [30,29,23] (by decide)),(zl 45 1 [44,47,41,37,13] (by decide))⟩,⟨⟨Z329,(zb 24 2 (by decide)),Z329,Z329⟩,(R (zl 21 1 [20,23,17,5,53] (by decide)) u118 118),(zu 36 1 [37,38,4] (by decide)),(R u116 b113.1.2.2.1 116)⟩,⟨⟨Z521,(m.conC 10 (by decide)),Z521,Z521⟩,b89.1.2.1.2.1,b41.1.1.1.1.1,(zu 54 1 [55,52,38] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.2.2,(R u64 (R u63 (zu 63 0 [62,61,31] (by decide)) 63) 64),b65.1.2.2.2.2,b65.1.2.2.2.2⟩,(R (zl 13 1 [12,15,9,29,45] (by decide)) u80 80),(zl 29 0 [28,31,25,21,61] (by decide)),b41.2.2.1.1.1⟩,⟨⟨Z257,(zb 11 3 (by decide)),Z257,Z257⟩,(zu 19 0 [17,27,3] (by decide)),(zu 33 0 [37,49,1] (by decide)),(R u63 (zu 46 0 [42,62,14] (by decide)) 63)⟩,⟨⟨Z351,(zb 31 0 (by decide)),Z351,Z351⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(zu 37 1 [39,45,5] (by decide)),(R u116 (zu 51 1 [49,59,19] (by decide)) 116)⟩,⟨⟨Z567,(zb 55 4 (by decide)),Z567,Z567⟩,b89.2.1.1.2.2,b105.1.1.1.2.2,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨Z154,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),Z154,Z154⟩,(zu 14 1 [12,10,30] (by decide)),(zu 29 1 [25,13,61] (by decide)),(m.sepC 45 (by decide))⟩,⟨⟨Z283,(zb 14 5 (by decide)),Z283,Z283⟩,(zu 20 0 [21,22,4] (by decide)),(R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33),(zu 47 1 [46,45,43] (by decide))⟩,⟨⟨(R Z400 u80 80),(zb 35 5 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,(zu 23 1 [21,19,55] (by decide)),(zu 38 1 [36,34,54] (by decide)),b113.2.2.2.1.1⟩,⟨⟨Z601,(zb 60 5 (by decide)),Z601,Z601⟩,(zu 27 0 [31,19,59] (by decide)),b41.2.1.2.1.2,(R u63 (zu 58 0 [59,62,26] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.1.2,(R u63 (zu 60 0 [62,44,28] (by decide)) 63),b65.1.1.1.1.2,b65.1.1.1.1.2⟩,⟨Z652,(m.filledC 59 (by decide)),Z652,Z652⟩,b25.2.2.1.1.2,(zu 43 0 [41,59,11] (by decide))⟩,⟨⟨Z188,(m.conC 10 (by decide)),Z188,Z188⟩,(zu 17 0 [19,1,49] (by decide)),(R u63 (zu 30 0 [22,14,62] (by decide)) 63),(zu 45 1 [44,37,13] (by decide))⟩,⟨⟨Z304,(zb 21 1 (by decide)),Z304,Z304⟩,(zu 21 0 [20,29,5] (by decide)),(R u116 (zu 35 1 [43,51,3] (by decide)) 116),b49.1.2.1.2.1⟩,⟨⟨Z499,(zb 41 3 (by decide)),Z499,Z499⟩,b25.1.1.2.1.2,(zu 39 1 [38,47,7] (by decide)),(zu 54 0 [55,52,22] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.2,(R u64 (R u63 (zu 62 0 [63,60,54] (by decide)) 63) 64),b65.1.2.1.2.2,b65.1.2.1.2.2⟩,(R (zl 13 0 [12,15,5,29,45] (by decide)) u16 16),(zu 29 0 [28,21,13] (by decide)),(zu 43 1 [41,35,11] (by decide))⟩,⟨⟨b65.2.2.1.2.2,(zb 9 3 (by decide)),b65.2.2.1.2.2,b65.2.2.1.2.2⟩,(zu 18 0 [19,22,2] (by decide)),(R (R (zl 31 1 [30,29,27,15,63] (by decide)) u80 80) u128 128),(R u63 (zu 46 0 [47,44,62] (by decide)) 63)⟩,⟨⟨Z333,(zb 25 3 (by decide)),Z333,Z333⟩,(m.sepC 22 (by decide)),(R (zl 36 1 [38,32,44,52,4] (by decide)) u97 97),b113.2.1.1.2.2⟩,⟨⟨(R Z536 u9 9),(zb 48 2 (by decide)),(R Z536 u9 9),(R Z536 u9 9)⟩,(m.sepC 26 (by decide)),b105.1.1.1.1.1,(zu 54 1 [55,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.2,(R u64 (R u63 (zu 63 0 [62,55,47] (by decide)) 63) 64),b65.2.1.1.2.2,b65.2.1.1.2.2⟩,(m.sepC 14 (by decide)),(zu 29 1 [28,31,61] (by decide)),b41.2.2.2.2.2.2⟩,⟨⟨Z261,(zb 12 3 (by decide)),Z261,Z261⟩,(R (R (zl 19 0 [18,23,27,3,51] (by decide)) u24 24) u52 52),(zu 33 1 [35,37,1] (by decide)),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨(R (R Z375 u16 16) u40 40),(m.conC 11 (by decide)),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(zu 23 1 [22,21,19] (by decide)),(R (zl 37 1 [36,39,33,53,5] (by decide)) u118 118),(R u116 (zu 51 1 [59,35,19] (by decide)) 116)⟩,⟨⟨Z579,(zb 57 5 (by decide)),Z579,Z579⟩,(zl 26 1 [27,30,18,10,58] (by decide)),b105.1.1.2.2.2,(zu 57 1 [59,61,49] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 0 1 (by decide)),Z159,Z159⟩,(zu 14 1 [10,6,30] (by decide)),(zl 29 1 [28,25,21,13,61] (by decide)),(zu 45 0 [44,37,13] (by decide))⟩,⟨⟨Z287,(zb 17 5 (by decide)),Z287,Z287⟩,(zu 20 0 [22,28,4] (by decide)),(zu 34 1 [38,42,2] (by decide)),(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128)⟩,⟨⟨(R Z404 u80 80),(zb 36 5 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,(zu 23 1 [19,31,7] (by decide)),(zu 38 1 [36,54,6] (by decide)),(R (zl 52 1 [53,54,60,36,20] (by decide)) u118 118)⟩,⟨⟨(R Z616 u80 80),(m.conC 6 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,(zu 27 1 [26,31,11] (by decide)),b105.1.2.2.2.1,(R (R (zl 58 1 [59,56,62,50,42] (by decide)) u121 121) u127 127)⟩⟩⟩,⟨⟨⟨⟨b1.1.1.1.2.2,(zu 60 1 [61,44,28] (by decide)),b1.1.1.1.2.2,b1.1.1.1.2.2⟩,(zu 12 1 [14,4,44] (by decide)),b89.2.2.1.1.1,(zu 43 0 [35,59,11] (by decide))⟩,⟨⟨Z192,(m.conC 6 (by decide)),Z192,Z192⟩,(R (zl 17 0 [16,19,25,1,49] (by decide)) u17 17),(zu 30 1 [31,26,14] (by decide)),(zu 45 1 [47,41,13] (by decide))⟩,⟨⟨Z308,(zb 22 0 (by decide)),Z308,Z308⟩,(R (zl 21 0 [20,23,17,5,53] (by decide)) u24 24),(zu 36 0 [37,38,52] (by decide)),(R u116 b113.1.1.2.2.1 116)⟩,⟨⟨(R Z507 u73 73),(zb 44 5 (by decide)),(R Z507 u73 73),(R Z507 u73 73)⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 54 0 [55,38,22] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.1.1,(R u64 (R u63 (zu 62 0 [63,54,46] (by decide)) 63) 64),b1.2.1.1.1.1,b1.2.1.1.1.1⟩,(zu 13 1 [12,9,45] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 43 1 [47,59,11] (by decide))⟩,⟨⟨b65.2.2.2.2.2.1,(zb 10 1 (by decide)),b65.2.2.2.2.2.1,b65.2.2.2.2.2.1⟩,(zu 18 0 [22,2,50] (by decide)),(m.sepC 33 (by decide)),(R u63 (zu 46 0 [47,38,62] (by decide)) 63)⟩,⟨⟨Z341,(zb 26 3 (by decide)),Z341,Z341⟩,(R (zl 22 0 [23,20,18,6,54] (by decide)) u24 24),(zu 37 0 [36,45,53] (by decide)),(R u116 (zu 51 1 [50,55,35] (by decide)) 116)⟩,⟨⟨Z545,(zb 49 1 (by decide)),Z545,Z545⟩,b25.2.1.1.2.1,(m.sepC 41 (by decide)),(R (zl 54 1 [55,52,50,62,22] (by decide)) u127 127)⟩⟩,⟨⟨⟨Z141,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),Z141,Z141⟩,(zu 14 0 [12,6,46] (by decide)),(zu 29 1 [31,25,21] (by decide)),b105.2.2.1.1.2⟩,⟨⟨Z265,(zb 13 1 (by decide)),Z265,Z265⟩,(zu 19 1 [17,23,3] (by decide)),(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(zb 34 3 (by decide)),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(zu 23 1 [22,19,31] (by decide)),(m.sepC 38 (by decide)),(m.sepC 52 (by decide))⟩,⟨⟨(R Z587 u16 16),(zb 58 5 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,(zu 27 0 [26,19,59] (by decide)),b105.1.2.1.2.2,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z173,(zb 0 3 (by decide)),Z173,Z173⟩,(R (zl 14 1 [15,12,10,6,30] (by decide)) u80 80),(R u63 (zu 30 0 [31,28,62] (by decide)) 63),(zu 45 0 [47,37,61] (by decide))⟩,⟨⟨Z291,(zb 18 5 (by decide)),Z291,Z291⟩,(zu 20 1 [21,22,28] (by decide)),(R (zl 35 0 [34,33,39,43,3] (by decide)) u40 40),(R (R (zl 47 1 [45,43,39,63,15] (by decide)) u80 80) u128 128)⟩,⟨⟨Z471,(zb 37 5 (by decide)),Z471,Z471⟩,(zl 23 1 [22,21,19,7,55] (by decide)),(zl 38 1 [39,36,34,54,6] (by decide)),(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨Z621,(m.filledC 11 (by decide)),Z621,Z621⟩,(zu 27 1 [25,31,11] (by decide)),b105.2.1.1.2.2,(zu 59 0 [57,43,27] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(zu 61 0 [57,45,29] (by decide)),Z61,Z61⟩,(m.sepC 13 (by decide)),b89.2.2.2.1.1,(zu 43 1 [42,47,11] (by decide))⟩,⟨⟨b1.2.2.2.2.1,(zb 7 0 (by decide)),b1.2.2.2.2.1,b1.2.2.2.2.1⟩,(zu 17 1 [19,21,49] (by decide)),(R (zl 30 1 [28,26,22,14,62] (by decide)) u127 127),(zu 45 1 [41,37,61] (by decide))⟩,⟨⟨Z315,(zb 22 4 (by decide)),Z315,Z315⟩,(zu 21 1 [20,29,5] (by decide)),(R (zl 36 0 [37,32,44,52,4] (by decide)) u33 33),b113.1.2.1.2.2⟩,⟨⟨Z517,(zb 47 0 (by decide)),Z517,Z517⟩,b89.1.1.2.2.1,(zu 39 1 [35,47,7] (by decide)),(R u63 (zu 54 0 [50,62,38] (by decide)) 63)⟩⟩,⟨⟨⟨b1.2.1.2.2.1,(R u63 (zl 62 0 [60,58,54,46,30] (by decide)) 63),b1.2.1.2.2.1,b1.2.1.2.2.1⟩,(zu 13 1 [9,29,45] (by decide)),(zu 29 0 [25,21,13] (by decide)),(zl 43 1 [42,41,47,59,11] (by decide))⟩,⟨⟨Z250,(zb 10 5 (by decide)),Z250,Z250⟩,(R (zl 18 1 [19,16,26,2,50] (by decide)) u81 81),(zu 33 0 [35,41,1] (by decide)),(zu 46 0 [44,38,14] (by decide))⟩,⟨⟨Z347,(zb 29 2 (by decide)),Z347,Z347⟩,(zu 22 1 [23,18,6] (by decide)),(R (zl 37 0 [36,39,45,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [49,55,59] (by decide)) 116)⟩,⟨⟨Z557,(zb 55 0 (by decide)),Z557,Z557⟩,b89.1.2.2.2.1,b41.1.2.1.1.1,(R u116 (zu 55 1 [54,51,39] (by decide)) 116)⟩⟩,⟨⟨⟨Z149,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),Z149,Z149⟩,(R (zl 14 0 [15,12,10,30,46] (by decide)) u16 16),(zu 29 1 [31,21,61] (by decide)),b105.2.2.2.1.2⟩,⟨⟨Z276,(zb 14 0 (by decide)),Z276,Z276⟩,(R u116 (zu 19 1 [27,3,51] (by decide)) 116),(zu 34 0 [35,38,2] (by decide)),(R (zl 46 1 [44,42,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z391,(zb 35 1 (by decide)),Z391,Z391⟩,(zu 23 1 [22,31,55] (by decide)),(R (zl 38 0 [39,36,34,46,6] (by decide)) u40 40),b49.2.2.2.2.2⟩,⟨⟨Z594,(m.conC 1 (by decide)),Z594,Z594⟩,(zu 27 0 [25,19,11] (by decide)),b41.2.1.1.1.1,(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨Z177,(zb 0 5 (by decide)),Z177,Z177⟩,(R (zl 14 1 [15,10,6,30,46] (by decide)) u80 80),(zu 30 0 [31,22,14] (by decide)),(zu 45 0 [41,37,13] (by decide))⟩,⟨⟨Z295,(zb 19 3 (by decide)),Z295,Z295⟩,(zu 20 1 [21,4,52] (by decide)),(R u116 (zu 35 1 [34,33,51] (by decide)) 116),b113.1.1.1.1⟩,⟨⟨Z477,(zb 38 4 (by decide)),Z477,Z477⟩,b25.1.1.1.2.1,(zu 39 1 [38,37,35] (by decide)),(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z628,(m.filledC 21 (by decide)),Z628,Z628⟩,(zu 27 1 [31,19,59] (by decide)),(zu 43 0 [42,47,35] (by decide)),(R u116 (zu 59 1 [58,51,27] (by decide)) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1.1.1.1.2.1,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128),b1.1.1.1.2.1,b1.1.1.1.2.1⟩,⟨Z646,(m.filledC 38 (by decide)),Z646,Z646⟩,(zl 27 1 [26,25,19,11,59] (by decide)),(zu 43 0 [41,47,35] (by decide))⟩,⟨⟨Z184,(m.conC 8 (by decide)),Z184,Z184⟩,(zu 17 0 [19,21,49] (by decide)),(R u63 (zu 30 0 [28,14,62] (by decide)) 63),(zu 45 1 [44,47,61] (by decide))⟩,⟨⟨Z300,(zb 20 3 (by decide)),Z300,Z300⟩,(m.sepC 21 (by decide)),(R u116 (zu 35 1 [33,43,51] (by decide)) 116),b49.1.1.2.1⟩,⟨⟨Z496,(zb 40 3 (by decide)),Z496,Z496⟩,(R (R u89 (R (R (zl 24 1 [25,26,28,16,8,56] (by decide)) u73 73) u81 81) 89) u121 121),(zu 39 1 [38,35,55] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨⟨b65.1.1.2.2.2,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128),b65.1.1.2.2.2,b65.1.1.2.2.2⟩,(zu 13 0 [9,29,45] (by decide)),(m.sepC 29 (by decide)),(zu 43 1 [41,47,59] (by decide))⟩,⟨⟨b65.2.2.1.1.1,(zb 7 5 (by decide)),b65.2.2.1.1.1,b65.2.2.1.1.1⟩,(R (zl 17 1 [16,21,25,1,49] (by decide)) u81 81),(zu 31 1 [30,27,23] (by decide)),(zl 45 1 [44,47,41,61,13] (by decide))⟩,⟨⟨Z330,(zb 24 3 (by decide)),Z330,Z330⟩,(R (zl 21 1 [20,23,29,5,53] (by decide)) u118 118),(zu 36 1 [37,44,52] (by decide)),(R u116 b113.1.2.2.2.1 116)⟩,⟨⟨Z529,(zb 47 5 (by decide)),Z529,Z529⟩,b89.1.2.1.2.2,b41.1.1.1.1.2,(zu 54 1 [55,52,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.1,(R u64 (R u63 (zu 63 0 [62,59,55] (by decide)) 63) 64),b65.2.1.1.1.1,b65.2.1.1.1.1⟩,(R (zl 13 1 [12,15,5,29,45] (by decide)) u80 80),(zl 29 0 [28,31,25,13,61] (by decide)),b41.2.2.1.2.1⟩,⟨⟨Z258,(zb 11 5 (by decide)),Z258,Z258⟩,(R (zl 19 0 [18,17,23,27,3] (by decide)) u24 24),(R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33),(R u63 (zu 46 0 [38,62,14] (by decide)) 63)⟩,⟨⟨Z352,(zb 31 1 (by decide)),Z352,Z352⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(zu 37 1 [33,45,5] (by decide)),(R u116 (zu 51 1 [55,59,35] (by decide)) 116)⟩,⟨⟨Z569,(zb 55 5 (by decide)),Z569,Z569⟩,b89.2.1.2.1.1,b105.1.1.2.1.1,(zu 57 0 [59,49,25] (by decide))⟩⟩,⟨⟨⟨Z156,(R u64 (zl 63 0 [61,59,55,47,31] (by decide)) 64),Z156,Z156⟩,(zu 14 1 [12,10,46] (by decide)),(zu 29 1 [21,13,61] (by decide)),(zu 45 0 [44,47,37] (by decide))⟩,⟨⟨Z284,(zb 17 0 (by decide)),Z284,Z284⟩,(zu 20 0 [21,22,52] (by decide)),(zu 34 1 [35,38,42] (by decide)),(zu 47 1 [46,45,39] (by decide))⟩,⟨⟨(R Z401 u80 80),(zb 36 2 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,(zu 23 1 [21,31,7] (by decide)),(zu 38 1 [36,34,6] (by decide)),b113.2.2.2.1.2⟩,⟨⟨(R Z612 u80 80),(zb 61 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,(zu 27 0 [31,11,59] (by decide)),b41.2.1.2.2.1,(R u63 (zu 58 0 [62,42,26] (by decide)) 63)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.1,(R (zl 60 0 [61,56,52,44,28] (by decide)) u57 57),b65.1.1.1.2.1,b65.1.1.1.2.1⟩,⟨Z653,(m.filledC 61 (by decide)),Z653,Z653⟩,b25.2.2.2.2.1,(zu 43 0 [47,35,59] (by decide))⟩,⟨⟨Z189,(zb 1 5 (by decide)),Z189,Z189⟩,(zu 17 0 [21,25,1] (by decide)),(zu 30 1 [31,28,22] (by decide)),(zu 45 1 [44,61,13] (by decide))⟩,⟨⟨Z305,(zb 21 2 (by decide)),Z305,Z305⟩,(zu 21 0 [20,29,53] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),b49.1.2.1.2.2⟩,⟨⟨Z500,(zb 42 0 (by decide)),Z500,Z500⟩,b25.1.1.2.2.2,(zu 39 1 [38,55,7] (by decide)),(R u63 (zu 54 0 [55,50,62] (by decide)) 63)⟩⟩,⟨⟨⟨b65.1.2.2.1.1,(R u64 (R u63 (zu 62 0 [63,60,46] (by decide)) 63) 64),b65.1.2.2.1.1,b65.1.2.2.1.1⟩,(zl 13 0 [12,9,5,29,45] (by decide)),(zu 29 0 [28,21,61] (by decide)),(zu 43 1 [41,59,11] (by decide))⟩,⟨⟨b65.2.2.2.1.1,(zb 9 4 (by decide)),b65.2.2.2.1.1,b65.2.2.2.1.1⟩,(zu 18 0 [19,22,50] (by decide)),(R (R (zl 31 1 [30,29,23,15,63] (by decide)) u80 80) u128 128),(zu 46 0 [47,44,14] (by decide))⟩,⟨⟨Z334,(zb 25 4 (by decide)),Z334,Z334⟩,(zu 22 0 [20,18,30] (by decide)),(m.sepC 37 (by decide)),b113.2.1.2.1⟩,⟨⟨(R Z538 u9 9),(zb 48 3 (by decide)),(R Z538 u9 9),(R Z538 u9 9)⟩,b25.1.2.2.1.2,b105.1.1.1.1.2,(zu 54 1 [52,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.2.1.1,(R u64 (R u63 (zu 63 0 [62,55,31] (by decide)) 63) 64),b65.2.1.2.1.1,b65.2.1.2.1.1⟩,(zu 14 0 [12,10,6] (by decide)),(zu 29 1 [28,21,13] (by decide)),(zl 44 0 [45,46,36,60,12] (by decide))⟩,⟨⟨Z262,(zb 12 4 (by decide)),Z262,Z262⟩,(R (R (zl 19 0 [17,23,27,3,51] (by decide)) u24 24) u52 52),(zu 33 1 [35,41,1] (by decide)),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨(R (R Z376 u24 24) u40 40),(zb 33 3 (by decide)),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(zu 23 1 [22,21,31] (by decide)),(R (zl 37 1 [36,39,45,53,5] (by decide)) u118 118),(R u116 (zl 51 1 [50,49,55,59,19] (by decide)) 116)⟩,⟨⟨Z581,(zb 58 1 (by decide)),Z581,Z581⟩,(m.sepC 27 (by decide)),b105.1.2.1.1.1,(zu 57 1 [59,61,41] (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 1 (by decide)),Z160,Z160⟩,(zu 14 1 [10,6,46] (by decide)),(m.sepC 30 (by decide)),(zu 45 0 [44,61,13] (by decide))⟩,⟨⟨Z288,(zb 18 1 (by decide)),Z288,Z288⟩,(zu 20 0 [22,4,52] (by decide)),(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(R (R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80) u128 128)⟩,⟨⟨(R Z405 u80 80),(zb 37 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,(zu 23 1 [19,31,55] (by decide)),(zu 38 1 [46,54,6] (by decide)),(zu 53 0 [52,55,37] (by decide))⟩,⟨⟨(R Z617 u80 80),(zb 63 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,(zu 27 1 [26,31,59] (by decide)),b105.2.1.1.1.1,(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121) u127 127)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.1,(R (R (zl 60 1 [62,56,52,44,28] (by decide)) u121 121) u127 127),b1.1.2.1.2.1,b1.1.2.1.2.1⟩,(zu 12 1 [14,28,44] (by decide)),b89.2.2.1.1.2,(zl 43 0 [42,41,47,59,11] (by decide))⟩,⟨⟨Z193,(zb 2 2 (by decide)),Z193,Z193⟩,(R (zl 17 0 [16,21,25,1,49] (by decide)) u17 17),(zu 30 1 [31,22,14] (by decide)),(zu 45 1 [47,37,61] (by decide))⟩,⟨⟨Z309,(zb 22 1 (by decide)),Z309,Z309⟩,(R (zl 21 0 [20,23,29,5,53] (by decide)) u24 24),(zu 36 0 [37,38,4] (by decide)),(R u116 b113.1.1.2.2.2 116)⟩,⟨⟨(R Z509 u73 73),(zb 45 3 (by decide)),(R Z509 u73 73),(R Z509 u73 73)⟩,b89.1.1.1.2.2,(zu 39 1 [37,47,7] (by decide)),(R u63 (zu 54 0 [52,62,38] (by decide)) 63)⟩⟩,⟨⟨⟨b1.2.1.1.1.2,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64),b1.2.1.1.1.2,b1.2.1.1.1.2⟩,(zu 13 1 [12,5,29] (by decide)),(zu 29 0 [31,21,13] (by decide)),(zu 43 1 [35,59,11] (by decide))⟩,⟨⟨b65.2.2.2.2.2.2,(zb 10 2 (by decide)),b65.2.2.2.2.2.2,b65.2.2.2.2.2.2⟩,(R (zl 18 0 [19,16,26,2,50] (by decide)) u17 17),(zu 33 0 [35,37,41] (by decide)),(zu 46 0 [47,38,14] (by decide))⟩,⟨⟨Z343,(zb 28 1 (by decide)),Z343,Z343⟩,(R (zl 22 0 [23,20,30,6,54] (by decide)) u24 24),(R (zl 37 0 [36,39,33,45,53] (by decide)) u40 40),(R u116 (zu 51 1 [50,55,19] (by decide)) 116)⟩,⟨⟨Z546,(zb 49 5 (by decide)),Z546,Z546⟩,b25.2.1.2.1.1,b41.1.1.2.1.1,(R (zl 54 1 [52,50,62,38,22] (by decide)) u127 127)⟩⟩,⟨⟨⟨Z146,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),Z146,Z146⟩,(zu 14 0 [10,6,46] (by decide)),(zu 29 1 [31,25,13] (by decide)),b105.2.2.1.2.1⟩,⟨⟨Z266,(zb 13 2 (by decide)),Z266,Z266⟩,(R u116 (zu 19 1 [17,23,51] (by decide)) 116),(m.sepC 34 (by decide)),(R (zl 46 1 [47,44,42,38,62] (by decide)) u127 127)⟩,⟨⟨Z385,(zb 34 4 (by decide)),Z385,Z385⟩,(zu 23 1 [22,19,7] (by decide)),(zu 38 0 [36,34,46] (by decide)),b49.2.1.2.1⟩,⟨⟨(R Z590 u16 16),(zb 59 2 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,(zu 27 0 [26,11,59] (by decide)),b105.1.2.2.1.1,(zu 57 1 [61,49,41] (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 3 (by decide)),Z174,Z174⟩,(R (zl 14 1 [15,12,10,6,46] (by decide)) u80 80),(zu 30 0 [31,26,22] (by decide)),(zu 45 0 [47,37,13] (by decide))⟩,⟨⟨Z292,(zb 19 0 (by decide)),Z292,Z292⟩,(zu 20 1 [21,22,4] (by decide)),(R (R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40) u52 52),b49.1.1.1.1⟩,⟨⟨Z472,(zb 38 0 (by decide)),Z472,Z472⟩,(zl 23 1 [21,19,31,7,55] (by decide)),(zl 38 1 [39,36,46,54,6] (by decide)),(zu 53 0 [55,49,21] (by decide))⟩,⟨⟨Z622,(m.filledC 13 (by decide)),Z622,Z622⟩,(zu 27 1 [25,31,59] (by decide)),b105.2.1.2.2.1,(R (zl 59 0 [58,57,51,43,27] (by decide)) u52 52)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.2,(zl 61 0 [60,57,53,45,29] (by decide)),b65.1.1.1.2.2,b65.1.1.1.2.2⟩,(zu 13 0 [12,9,5] (by decide)),b89.2.2.2.1.2,(zu 43 1 [42,35,59] (by decide))⟩,⟨⟨b1.2.2.2.2.2.1,(zb 7 1 (by decide)),b1.2.2.2.2.2.1,b1.2.2.2.2.2.1⟩,(zu 17 1 [21,25,1] (by decide)),(m.sepC 31 (by decide)),(zu 45 1 [41,37,13] (by decide))⟩,⟨⟨Z319,(zb 22 5 (by decide)),Z319,Z319⟩,(zu 21 1 [17,29,5] (by decide)),(R (zl 36 0 [38,32,44,52,4] (by decide)) u33 33),(m.sepC 50 (by decide))⟩,⟨⟨Z518,(zb 47 1 (by decide)),Z518,Z518⟩,b89.1.1.2.2.2,(zu 39 1 [35,55,7] (by decide)),(R u63 (zu 54 0 [50,62,22] (by decide)) 63)⟩⟩,⟨⟨⟨Z113,(R u64 (R u63 (zu 63 0 [62,61,59] (by decide)) 63) 64),Z113,Z113⟩,(zu 13 1 [5,29,45] (by decide)),(zu 29 0 [25,21,61] (by decide)),(zl 43 1 [42,41,35,59,11] (by decide))⟩,⟨⟨Z251,(zb 11 0 (by decide)),Z251,Z251⟩,(R (zl 18 1 [16,22,26,2,50] (by decide)) u81 81),(zu 33 0 [35,49,1] (by decide)),(R u63 (zu 46 0 [44,62,14] (by decide)) 63)⟩,⟨⟨Z348,(zb 29 3 (by decide)),Z348,Z348⟩,(zu 22 1 [20,6,54] (by decide)),(R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40),(R u116 (zu 51 1 [49,55,35] (by decide)) 116)⟩,⟨⟨(R Z562 u73 73),(zb 55 1 (by decide)),(R Z562 u73 73),(R Z562 u73 73)⟩,b89.1.2.2.2.2,b41.1.2.1.1.2,(R u116 (zu 55 1 [54,51,23] (by decide)) 116)⟩⟩,⟨⟨⟨Z150,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),Z150,Z150⟩,(R (zl 14 0 [15,12,6,30,46] (by decide)) u16 16),(zu 29 1 [31,13,61] (by decide)),b105.2.2.2.2.1⟩,⟨⟨Z277,(zb 14 1 (by decide)),Z277,Z277⟩,(zl 19 1 [18,17,23,27,3] (by decide)),(zu 34 0 [35,50,2] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨Z392,(zb 35 2 (by decide)),Z392,Z392⟩,(zu 23 1 [22,7,55] (by decide)),(R (zl 38 0 [39,36,34,54,6] (by decide)) u40 40),(zl 52 0 [53,54,60,36,20] (by decide))⟩,⟨⟨Z595,(zb 60 2 (by decide)),Z595,Z595⟩,(zu 27 0 [25,19,59] (by decide)),b41.2.1.1.1.2,(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨Z178,(m.conC 5 (by decide)),Z178,Z178⟩,(zl 14 1 [12,10,6,30,46] (by decide)),(R u63 (zu 30 0 [31,22,62] (by decide)) 63),(zu 45 0 [37,61,13] (by decide))⟩,⟨⟨Z296,(zb 19 4 (by decide)),Z296,Z296⟩,(zu 20 1 [22,28,4] (by decide)),(zu 35 1 [34,33,3] (by decide)),b113.1.1.1.2.1⟩,⟨⟨Z478,(zb 38 5 (by decide)),Z478,Z478⟩,(R (R u25 (R (R (zl 24 0 [25,26,28,16,8,56] (by decide)) u9 9) u17 17) 25) u57 57),(zu 39 1 [38,37,47] (by decide)),(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z632,(m.filledC 22 (by decide)),Z632,Z632⟩,(zu 27 1 [31,11,59] (by decide)),(zu 43 0 [42,47,11] (by decide)),(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(m.sepC 60 (by decide)),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z647,(m.filledC 47 (by decide)),Z647,Z647⟩,(m.sepC 28 (by decide)),(zu 43 0 [41,47,11] (by decide))⟩,⟨⟨Z185,(zb 1 3 (by decide)),Z185,Z185⟩,(zu 17 0 [19,25,1] (by decide)),(R u63 (zu 30 0 [26,22,62] (by decide)) 63),(zu 45 1 [44,47,13] (by decide))⟩,⟨⟨Z302,(zb 20 4 (by decide)),Z302,Z302⟩,(zu 21 0 [20,17,29] (by decide)),(R u116 (zu 35 1 [33,51,3] (by decide)) 116),b49.1.1.2.2.1⟩,⟨⟨Z497,(zb 40 4 (by decide)),Z497,Z497⟩,(m.sepC 25 (by decide)),(zu 39 1 [38,35,7] (by decide)),(R u63 (zu 54 0 [55,52,62] (by decide)) 63)⟩⟩,⟨⟨⟨b65.1.2.1.1.1,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u118 118) u128 128),b65.1.2.1.1.1,b65.1.2.1.1.1⟩,(R (zl 13 0 [12,15,9,5,29] (by decide)) u16 16),(zu 29 0 [28,31,21] (by decide)),(zu 43 1 [41,47,11] (by decide))⟩,⟨⟨b65.2.2.1.1.2,(zb 9 0 (by decide)),b65.2.2.1.1.2,b65.2.2.1.1.2⟩,(m.sepC 18 (by decide)),(zu 31 1 [29,27,23] (by decide)),(zl 45 1 [44,41,37,61,13] (by decide))⟩,⟨⟨Z331,(zb 24 4 (by decide)),Z331,Z331⟩,(R (zl 21 1 [20,17,29,5,53] (by decide)) u118 118),(zu 36 1 [37,52,4] (by decide)),(R u116 b113.1.2.2.2.2 116)⟩,⟨⟨Z530,(zb 48 0 (by decide)),Z530,Z530⟩,b89.1.2.2.1.1,b41.1.1.1.2.1,(zu 54 1 [55,50,38] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.2,(R u64 (R u63 (zu 63 0 [62,59,47] (by decide)) 63) 64),b65.2.1.1.1.2,b65.2.1.1.1.2⟩,(zl 13 1 [12,9,5,29,45] (by decide)),(zu 29 1 [28,31,21] (by decide)),b41.2.2.1.2.2⟩,⟨⟨Z259,(zb 12 0 (by decide)),Z259,Z259⟩,(R (R (zl 19 0 [18,17,23,3,51] (by decide)) u24 24) u52 52),(zu 33 1 [35,37,41] (by decide)),(zu 46 1 [47,44,38] (by decide))⟩,⟨⟨Z353,(zb 31 2 (by decide)),Z353,Z353⟩,(zl 22 1 [23,18,30,6,54] (by decide)),(R (zl 37 1 [36,39,33,45,53] (by decide)) u118 118),(R u116 (zu 51 1 [55,59,19] (by decide)) 116)⟩,⟨⟨Z573,(zb 57 0 (by decide)),Z573,Z573⟩,b89.2.1.2.1.2,b105.1.1.2.1.2,(R (zl 57 0 [56,59,61,49,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨Z157,(zb 0 0 (by decide)),Z157,Z157⟩,(zu 14 1 [12,6,46] (by decide)),(zl 29 1 [28,31,25,21,13] (by decide)),(zu 45 0 [44,47,13] (by decide))⟩,⟨⟨Z285,(zb 17 3 (by decide)),Z285,Z285⟩,(zu 20 0 [21,28,4] (by decide)),(zu 34 1 [35,38,50] (by decide)),(zu 47 1 [46,43,39] (by decide))⟩,⟨⟨Z402,(zb 36 3 (by decide)),Z402,Z402⟩,(zu 23 1 [21,31,55] (by decide)),(zu 38 1 [36,46,54] (by decide)),b113.2.2.2.2.1⟩,⟨⟨(R Z613 u80 80),(m.conC 7 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,(zu 27 0 [19,11,59] (by decide)),(zl 42 0 [43,46,34,58,10] (by decide)),(R (zl 58 0 [59,56,50,42,26] (by decide)) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(zu 60 1 [61,52,44] (by decide)),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,(zu 12 1 [13,28,44] (by decide)),(zl 28 0 [29,30,20,12,60] (by decide)),(zu 43 0 [47,35,11] (by decide))⟩,⟨⟨Z190,(m.conC 11 (by decide)),Z190,Z190⟩,(zu 17 0 [21,1,49] (by decide)),(zu 30 1 [31,28,14] (by decide)),(zu 45 1 [47,41,37] (by decide))⟩,⟨⟨Z306,(zb 21 3 (by decide)),Z306,Z306⟩,(zu 21 0 [17,29,53] (by decide)),(m.sepC 36 (by decide)),(R (zl 49 0 [51,53,57,33,17] (by decide)) u52 52)⟩,⟨⟨Z501,(zb 43 0 (by decide)),Z501,Z501⟩,b25.1.2.1.1.1,(zu 39 1 [37,35,47] (by decide)),(R u63 (zu 54 0 [55,62,38] (by decide)) 63)⟩⟩,⟨⟨⟨Z87,(R u64 (R u63 (zu 62 0 [63,58,54] (by decide)) 63) 64),Z87,Z87⟩,(R (zl 13 0 [15,9,5,29,45] (by decide)) u16 16),(zu 29 0 [28,13,61] (by decide)),(zu 43 1 [47,35,59] (by decide))⟩,⟨⟨b65.2.2.2.1.2,(zb 9 5 (by decide)),b65.2.2.2.1.2,b65.2.2.2.1.2⟩,(zu 18 0 [19,26,2] (by decide)),(R (R (zl 31 1 [30,27,23,15,63] (by decide)) u80 80) u128 128),(R u63 (zu 46 0 [47,42,62] (by decide)) 63)⟩,⟨⟨Z335,(zb 26 0 (by decide)),Z335,Z335⟩,(R (zl 22 0 [23,20,18,30,6] (by decide)) u24 24),(zu 37 0 [36,33,45] (by decide)),b113.2.1.2.2.2⟩,⟨⟨Z543,(zb 48 4 (by decide)),Z543,Z543⟩,b25.1.2.2.2.1,b105.1.1.1.2.1,(zu 54 1 [50,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.2.2.1,(R u64 (R u63 (zu 63 0 [62,47,31] (by decide)) 63) 64),b65.2.1.2.2.1,b65.2.1.2.2.1⟩,(zu 14 0 [12,10,30] (by decide)),(zu 29 1 [28,21,61] (by decide)),b105.2.1.2.2.2⟩,⟨⟨Z263,(zb 12 5 (by decide)),Z263,Z263⟩,(R u116 (zu 19 1 [18,17,51] (by decide)) 116),(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(zb 33 5 (by decide)),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(zu 23 1 [22,21,7] (by decide)),(R (zl 37 1 [36,33,45,53,5] (by decide)) u118 118),(R u116 (zl 51 1 [50,49,55,35,19] (by decide)) 116)⟩,⟨⟨Z585,(m.conC 2 (by decide)),Z585,Z585⟩,(zu 27 0 [26,31,19] (by decide)),b105.1.2.1.1.2,(zu 57 1 [59,61,25] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 0 2 (by decide)),Z161,Z161⟩,(zu 14 1 [10,30,46] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 45 0 [47,41,37] (by decide))⟩,⟨⟨Z289,(zb 18 3 (by decide)),Z289,Z289⟩,(R (zl 20 0 [21,16,28,4,52] (by decide)) u17 17),(m.sepC 35 (by decide)),(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80) u128 128)⟩,⟨⟨Z459,(zb 37 2 (by decide)),Z459,Z459⟩,(zu 23 1 [31,7,55] (by decide)),(zl 38 1 [39,36,34,46,54] (by decide)),(zu 53 0 [52,55,21] (by decide))⟩,⟨⟨Z618,(zb 63 3 (by decide)),Z618,Z618⟩,(zu 27 1 [26,11,59] (by decide)),b105.2.1.1.1.2,(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.2,(m.sepC 61 (by decide)),b1.1.2.1.2.2,b1.1.2.1.2.2⟩,(R (zl 12 1 [13,8,4,28,44] (by decide)) u73 73),b89.2.2.1.2.1,(zu 43 1 [42,47,35] (by decide))⟩,⟨⟨Z194,(zb 4 0 (by decide)),Z194,Z194⟩,(zu 17 1 [19,21,25] (by decide)),(zu 30 1 [28,22,14] (by decide)),(zu 45 1 [47,37,13] (by decide))⟩,⟨⟨Z310,(zb 22 2 (by decide)),Z310,Z310⟩,(R (zl 21 0 [23,17,29,5,53] (by decide)) u24 24),(zu 36 0 [37,44,4] (by decide)),b113.1.2.1.1⟩,⟨⟨(R Z510 u73 73),(zb 45 4 (by decide)),(R Z510 u73 73),(R Z510 u73 73)⟩,b89.1.1.2.1.1,(zu 39 1 [37,55,7] (by decide)),(R u63 (zu 54 0 [52,62,22] (by decide)) 63)⟩⟩,⟨⟨⟨b1.2.1.2.1.1,(R u64 (R u63 (zu 62 0 [63,46,30] (by decide)) 63) 64),b1.2.1.2.1.1,b1.2.1.2.1.1⟩,(zu 13 1 [12,29,45] (by decide)),(zu 29 0 [31,21,61] (by decide)),(zl 43 1 [42,41,47,35,59] (by decide))⟩,⟨⟨Z244,(zb 10 3 (by decide)),Z244,Z244⟩,(R (zl 18 0 [16,22,26,2,50] (by decide)) u17 17),(zu 33 0 [35,37,49] (by decide)),(R u63 (zu 46 0 [47,62,14] (by decide)) 63)⟩,⟨⟨Z344,(zb 28 3 (by decide)),Z344,Z344⟩,(R (zl 22 0 [23,18,30,6,54] (by decide)) u24 24),(R (zl 37 0 [36,39,33,45,5] (by decide)) u40 40),(R u116 (zu 51 1 [50,59,35] (by decide)) 116)⟩,⟨⟨Z547,(zb 52 1 (by decide)),Z547,Z547⟩,(zl 26 0 [27,30,18,10,58] (by decide)),b41.1.1.2.2.1,(m.sepC 55 (by decide))⟩⟩,⟨⟨⟨Z147,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),Z147,Z147⟩,(R (zl 14 0 [15,12,10,6,30] (by decide)) u16 16),(zu 29 1 [31,25,61] (by decide)),b105.2.2.1.2.2⟩,⟨⟨Z267,(zb 13 3 (by decide)),Z267,Z267⟩,(R u116 (zu 19 1 [17,3,51] (by decide)) 116),(zu 34 0 [35,38,42] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u127 127)⟩,⟨⟨Z386,(zb 34 5 (by decide)),Z386,Z386⟩,(zu 23 1 [22,19,55] (by decide)),(zu 38 0 [34,46,54] (by decide)),b49.2.1.2.2.2⟩,⟨⟨(R Z591 u16 16),(m.conC 8 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,(zu 27 0 [25,31,19] (by decide)),(zl 41 1 [43,45,33,57,9] (by decide)),(zu 57 1 [61,49,25] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 0 4 (by decide)),Z175,Z175⟩,(R (zl 14 1 [15,12,10,30,46] (by decide)) u80 80),(zu 30 0 [31,26,14] (by decide)),(zu 45 0 [47,61,13] (by decide))⟩,⟨⟨Z293,(zb 19 1 (by decide)),Z293,Z293⟩,(zu 20 1 [21,22,52] (by decide)),(R (R (zl 35 0 [34,39,43,51,3] (by decide)) u40 40) u52 52),b49.1.1.1.2.1⟩,⟨⟨Z474,(zb 38 1 (by decide)),Z474,Z474⟩,b25.1.1.1.1.1,(zl 38 1 [39,34,46,54,6] (by decide)),(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z626,(m.filledC 14 (by decide)),Z626,Z626⟩,(zu 27 1 [25,11,59] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(zu 59 1 [58,57,43] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.1,(zu 61 1 [57,45,29] (by decide)),b65.1.1.2.1.1,b65.1.1.2.1.1⟩,(zu 13 0 [12,9,29] (by decide)),b89.2.2.2.2.1,(zu 43 1 [42,35,11] (by decide))⟩,⟨⟨b1.2.2.2.2.2.2,(zb 7 2 (by decide)),b1.2.2.2.2.2.2,b1.2.2.2.2.2.2⟩,(R (zl 17 1 [16,19,21,25,49] (by decide)) u81 81),(R u64 (zu 31 0 [29,27,63] (by decide)) 64),(zu 45 1 [41,61,13] (by decide))⟩,⟨⟨Z320,(zb 24 0 (by decide)),Z320,Z320⟩,(zl 21 1 [20,23,17,29,5] (by decide)),(zu 36 1 [37,38,44] (by decide)),b49.2.1.1.2.1⟩,⟨⟨Z519,(zb 47 2 (by decide)),Z519,Z519⟩,b89.1.2.1.1.1,(zu 39 1 [47,55,7] (by decide)),(zu 54 0 [50,38,22] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.1.2,(R u64 (R u63 (zu 63 0 [62,61,55] (by decide)) 63) 64),b65.1.2.2.1.2,b65.1.2.2.1.2⟩,(R (zl 13 1 [12,15,9,5,29] (by decide)) u80 80),(zu 29 0 [25,13,61] (by decide)),(m.sepC 44 (by decide))⟩,⟨⟨Z255,(zb 11 1 (by decide)),Z255,Z255⟩,(m.sepC 19 (by decide)),(zu 33 0 [37,41,49] (by decide)),(R u63 (zu 46 0 [42,38,62] (by decide)) 63)⟩,⟨⟨Z349,(zb 29 4 (by decide)),Z349,Z349⟩,(zl 22 1 [23,20,18,30,6] (by decide)),(zu 37 1 [36,33,5] (by decide)),(R u116 (zu 51 1 [49,55,19] (by decide)) 116)⟩,⟨⟨(R Z564 u73 73),(zb 55 2 (by decide)),(R Z564 u73 73),(R Z564 u73 73)⟩,b89.2.1.1.1.2,b41.1.2.1.2.2,(R u116 (zu 55 1 [51,39,23] (by decide)) 116)⟩⟩,⟨⟨⟨Z152,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),Z152,Z152⟩,(R (zl 14 0 [15,10,6,30,46] (by decide)) u16 16),(zu 29 1 [25,21,13] (by decide)),b105.2.2.2.2.2.1⟩,⟨⟨Z281,(zb 14 2 (by decide)),Z281,Z281⟩,(m.sepC 20 (by decide)),(zu 34 0 [38,50,2] (by decide)),(R u64 (zu 47 0 [45,43,63] (by decide)) 64)⟩,⟨⟨Z395,(zb 35 3 (by decide)),Z395,Z395⟩,(zu 23 1 [21,19,31] (by decide)),(R (zl 38 0 [39,36,46,54,6] (by decide)) u40 40),b113.2.2.1.2.1⟩,⟨⟨Z599,(zb 60 3 (by decide)),Z599,Z599⟩,(zu 27 0 [25,11,59] (by decide)),b41.2.1.1.2.2,(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121)⟩⟩,⟨⟨⟨Z179,(zb 1 1 (by decide)),Z179,Z179⟩,(m.sepC 17 (by decide)),(R u63 (zu 30 0 [31,14,62] (by decide)) 63),(zl 45 0 [44,47,41,37,61] (by decide))⟩,⟨⟨Z297,(zb 19 5 (by decide)),Z297,Z297⟩,(zu 20 1 [22,4,52] (by decide)),(R u116 (zu 35 1 [34,43,51] (by decide)) 116),b113.1.1.1.2.2⟩,⟨⟨Z479,(zb 40 0 (by decide)),Z479,Z479⟩,b89.1.1.1.1.1,(zu 39 1 [38,37,55] (by decide)),(zu 53 0 [49,61,21] (by decide))⟩,⟨⟨Z633,(m.filledC 31 (by decide)),Z633,Z633⟩,(zu 27 1 [19,11,59] (by decide)),(zu 43 0 [42,35,59] (by decide)),(R u116 (zu 59 1 [57,51,27] (by decide)) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

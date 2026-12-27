import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s688759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1126030764498567338) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 3244303) (lf 105014031999119) (lf 105014031999119)) (lf 9150418326558640242840) (lf 132506252353681)) (node (node (lf 92918464454791) (lf 17248952529) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981531660455) (lf 3522869) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691372703) (lf 66526963769369)) (node (node (lf 918828891648401546) (lf 68727731871803) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770743847) (lf 3293529) (lf 34637770743847) (lf 34637770743847)) (lf 56630151012359) (lf 123709890928845)) (node (node (lf 30238247673863) (lf 70927023841401) (lf 30238247673863) (lf 30238247673863)) (node (lf 7852171285) (lf 3277179) (lf 7852171285) (lf 7852171285)) (lf 51132458639373) (lf 1892581))) (node (node (node (lf 11074084997) (lf 68726792233005) (lf 11074084997) (lf 11074084997)) (node (lf 6509813777) (lf 3277083) (lf 6509813777) (lf 6509813777)) (lf 16845856939) (lf 7852499029)) (node (node (lf 7379454317793767399558) (lf 139104933028053) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 3522881) (lf 11342749833) (lf 11342749833)) (lf 4362592317) (lf 136903762026649)) (node (node (lf 81604190059559036492267526) (lf 1144052309766652090) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 3514795) (lf 131404458762415) (lf 131404458762415)) (lf 48933166964745) (lf 69825364451407)) (node (node (lf 48929945346057) (lf 70926621089857) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309031) (lf 1179664) (lf 4228309031) (lf 4228309031)) (lf 990904631520952460) (lf 1892455))) (node (node (node (lf 4764852231) (lf 132507192090831) (lf 4764852231) (lf 4764852231)) (node (lf 29139809902597) (lf 3227943) (lf 29139809902597) (lf 29139809902597)) (lf 8389107765) (lf 6376071255)) (node (node (lf 13624254603) (lf 69826975162423) (lf 13624254603) (lf 13624254603)) (node (lf 102816082665643) (lf 3490121) (lf 102816082665643) (lf 102816082665643)) (lf 1153027620231119024) (lf 104576584825608357357895706)) (node (node (lf 113811198828687) (lf 9445872513900345000124) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030849705) (lf 3359083) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 140202833862863)) (node (node (lf 2080595979) (lf 141304224555201) (lf 2080595979) (lf 2080595979)) (lf 35737953558569) (lf 131405532717255) (lf 16711999657))) (node (node (node (lf 22541666164743) (lf 9372026984762366017710) (lf 22541666164743) (lf 22541666164743)) (node (lf 30239724216359) (lf 3440941) (lf 30239724216359) (lf 30239724216359)) (lf 35738356146207) (lf 14430036119)) (node (node (lf 3020038157) (lf 13872528070710259515448) (lf 3020038157) (lf 3020038157)) (node (lf 11068316684945203691532) (lf 3457359) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 125907840344261) (lf 68725718605901)) (node (node (lf 792713258540826760) (lf 115457138711704186097745982) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 450613) (lf 3342709) (lf 450613) (lf 450613)) (lf 129206509478091) (lf 141302345490653)) (node (node (lf 761869) (lf 3350935) (lf 761869) (lf 761869)) (lf 94300641405253634983526424) (lf 114912858316945) (lf 1117024664419893416)))) (node (node (node (node (lf 1138823) (lf 68726792478797) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 3457297) (lf 855771350710796430) (lf 855771350710796430)) (lf 8254906427) (lf 745559)) (node (node (lf 84122371432581) (lf 1153054011731607728) (lf 84122371432581) (lf 84122371432581)) (node (lf 22542605918217) (lf 3211577) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117023) (lf 103972048106303450790821912)) (node (node (lf 25839664226315) (lf 13946306040904549089338) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049810447) (lf 3473755) (lf 61026049810447) (lf 61026049810447)) (lf 12027736550504854511622) (lf 1008927827197329612)) (node (node (lf 100615985504407) (lf 70927023808625) (lf 100615985504407) (lf 100615985504407)) (node (lf 16443187381) (lf 3391869) (lf 16443187381) (lf 16443187381)) (lf 12249124504285601153036) (lf 1876069))) (node (node (node (lf 13221601413) (lf 62129856897071) (lf 13221601413) (lf 13221601413)) (node (lf 794649) (lf 3473693) (lf 794649) (lf 794649)) (lf 35738222026797) (lf 14832836821)) (node (node (lf 2885787659) (lf 139104664461493) (lf 2885787659) (lf 2885787659)) (node (lf 6789194545579406164104) (lf 3260741) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 136903761928345)) (node (node (lf 96216999387275) (lf 114852675792889672658419804) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 3228003) (lf 131403384971407) (lf 131403384971407)) (lf 1477229061188665352) (lf 52232641437727)) (node (node (lf 101715094462613) (lf 141304359002305) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819308727) (lf 1409068) (lf 12819308727) (lf 12819308727)) (lf 43435743043599) (lf 13208400242012120989734))) (node (node (node (lf 10134560903) (lf 132507192058031) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927599102173188) (lf 3375401) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 139100906021037) (lf 7986733143)) (node (node (lf 11476885643) (lf 140204444672231) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 3244363) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 14832853147)) (node (node (lf 1140973577) (lf 2089087) (lf 1140973577) (lf 1140973577)) (node (lf 106114751766697) (lf 3375473) (lf 106114751766697) (lf 106114751766697)) (lf 43435877294091) (lf 122610245034143)) (node (node (lf 10404369013426501148682) (lf 141303419248833) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524279136281) (lf 131405532717199) (lf 16175112361))) (node (node (node (lf 40133315338245) (lf 1974385) (lf 40133315338245) (lf 40133315338245)) (node (lf 56627600613383) (lf 3359023) (lf 56627600613383) (lf 56627600613383)) (lf 69823216705583) (lf 53332287348809)) (node (node (lf 5167489029) (lf 16712130777) (lf 5167489029) (lf 5167489029)) (node (lf 90673421238057828838834188) (lf 3195219) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 125907840311429) (lf 68725987057749)) (node (node (lf 936845489248239752) (lf 141304358887615) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1532085) (lf 3309943) (lf 1532085) (lf 1532085)) (lf 129206375243915) (lf 141302345474265)) (node (node (lf 10478164998019837231116) (lf 3514795) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 101717107875993) (lf 132506252353743) (lf 7315742795)))) (node (node (node (node (lf 4630585349) (lf 62129722662989) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552427150) (lf 3277077) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819341499) (lf 1794263)) (node (node (lf 110511187370117) (lf 68727597867061) (lf 110511187370117) (lf 110511187370117)) (node (lf 1333096278779019300) (lf 3211583) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 105015642808479) (lf 136903762043081)) (node (node (lf 43432789811215) (lf 139105067163867) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142112669538808283150) (lf 3293535) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 118211393151111) (lf 1135030266232471756)) (node (node (lf 118209782161559) (lf 70927023743041) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148056213) (lf 3539325) (lf 12148056213) (lf 12148056213)) (lf 112713566560397) (lf 6778560549))) (node (node (node (lf 7231862348606289805445) (lf 69826438324303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362280977) (lf 3522847) (lf 4362280977) (lf 4362280977)) (lf 8389107771) (lf 14832804037)) (node (node (lf 5033287691) (lf 2023543) (lf 5033287691) (lf 5033287691)) (node (lf 58827026571307) (lf 3227975) (lf 58827026571307) (lf 58827026571307)) (lf 106115557171377) (lf 1794139)) (node (node (lf 113809185431687) (lf 114852565098911132447113276) (lf 113809185431687) (lf 113809185431687)) (node (lf 8781442908838841073806) (lf 3391845) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564270279) (lf 105785658228184424664186910)) (node (node (lf 119309428007063) (lf 141304358904033) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292327) (lf 1671244) (lf 12819292327) (lf 12819292327)) (lf 12322848423038629232654) (lf 1892519))) (node (node (node (lf 11208351879) (lf 140203773485263) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 3506473) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 14967054551)) (node (node (lf 1155085) (lf 140204310323383) (lf 1155085) (lf 1155085)) (node (lf 1053944579064430763) (lf 3375437) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715013) (lf 16846119115)) (node (node (lf 114908697059469) (lf 69827243728991) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607917) (lf 3482023) (lf 132504104607917) (lf 132504104607917)) (lf 58829979639883) (lf 140202699579551)) (node (node (lf 119857371897994) (lf 3187075) (lf 119857371897994) (lf 119857371897994)) (lf 66524279119913) (lf 8781650092566125297862) (lf 16712081609))) (node (node (node (lf 22541666230281) (lf 1657395039200723052) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540137479) (lf 3522863) (lf 56628540137479) (lf 56628540137479)) (lf 69823216672799) (lf 66526426882073)) (node (node (lf 112709673787531) (lf 17249018041) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059277) (lf 3342675) (lf 103915460059277) (lf 103915460059277)) (lf 1630279) (lf 8389402717)) (node (node (lf 46732801122309) (lf 140203773386943) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094107701) (lf 3424633) (lf 4094107701) (lf 4094107701)) (lf 1053962173263995018) (lf 1013431976714764496)) (node (node (lf 34636696870927) (lf 3383707) (lf 34636696870927) (lf 34636696870927)) (lf 136902151184565) (lf 132505178579145) (lf 7181262891)))) (node (node (node (node (lf 4630814725) (lf 62129722466349) (lf 4630814725) (lf 4630814725)) (node (lf 532511) (lf 3326231) (lf 532511) (lf 532511)) (lf 12819325099) (lf 5973385285)) (node (node (lf 110512261243017) (lf 68727329300533) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 3375425) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548590) (lf 136904298930389)) (node (node (lf 25840603750407) (lf 140204578660539) (lf 25840603750407) (lf 25840603750407)) (node (lf 11142328850567594819598) (lf 3408225) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1035945575865442438) (lf 53332690001999)) (node (node (lf 963870386017198214) (lf 70926889590849) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 3441023) (lf 1499191) (lf 1499191)) (lf 990906280989769924) (lf 1876133))) (node (node (node (lf 2617319431) (lf 69826438291503) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 3260709) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 14295802005)) (node (node (lf 80396297311661228071944203) (lf 66528440279127) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 58827831894059) (lf 3375433) (lf 58827831894059) (lf 58827831894059)) (lf 869299194305118384) (lf 6376087627)) (node (node (lf 96217938911371) (lf 139105067049149) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 3424615) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321) (lf 123710025195679)) (node (node (lf 972878684850667668) (lf 141304224751841) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16577388711) (lf 2031736) (lf 16577388711) (lf 16577388711)) (lf 131405666967755) (lf 16712081639))) (node (node (node (lf 7305658333200028598407) (lf 140203773452463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102788) (lf 3309867) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356244527) (lf 14967038151)) (node (node (lf 42334217674763) (lf 66528440393785) (lf 42334217674763) (lf 42334217674763)) (node (lf 1417261) (lf 3490125) (lf 1417261) (lf 1417261)) (lf 55531042021381) (lf 1810525)) (node (node (lf 97316510998665) (lf 69826438225983) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030800529) (lf 3195253) (lf 132503030800529) (lf 132503030800529)) (lf 12175328513094859710474) (lf 1843297)) (node (node (lf 4093861901) (lf 3285391) (lf 4093861901) (lf 4093861901)) (lf 66524816023577) (lf 8781650092566125265038) (lf 1117024664420122824))) (node (node (node (lf 79790579942186610048679940) (lf 16175194289) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 3277107) (lf 96218610196615) (lf 96218610196615)) (lf 106115691405487) (lf 48933972287513)) (node (node (lf 112711552868493) (lf 69827377979483) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 3490135) (lf 846773498580123788) (lf 846773498580123788)) (lf 56630687899719) (lf 8389369933)) (node (node (lf 117110136316053) (lf 9445881521099197104318) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074917) (lf 3162491) (lf 4094074917) (lf 4094074917)) (lf 59928551710789) (lf 1153045214430691536)) (node (node (lf 87421577519247) (lf 3260681) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184553) (lf 132505178579089) (lf 16040943787))))) (node (node (node (node (node (lf 141837671120900) (lf 68727060930667) (lf 141837671120900) (lf 141837671120900)) (node (lf 122606218043535) (lf 3375377) (lf 122606218043535) (lf 122606218043535)) (lf 1531963) (lf 8855446076609906966728)) (node (node (lf 110510650499207) (lf 17248952497) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981128999046) (lf 3424567) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200686117047) (lf 66526426767385)) (node (node (lf 918828891447050372) (lf 69827243630683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 25841409253391) (lf 3342681) (lf 25841409253391) (lf 25841409253391)) (lf 56630687883271) (lf 139103322218709)) (node (node (lf 10256632915856673923078) (lf 70927023841393) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 93091568025198314593222676) (lf 3309947) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12249124504285601153092) (lf 1925349))) (node (node (node (lf 13221568645) (lf 1957999) (lf 13221568645) (lf 13221568645)) (node (lf 6510092319) (lf 3293467) (lf 6510092319) (lf 6510092319)) (lf 16845856923) (lf 7852433477)) (node (node (lf 7379454317793767399556) (lf 139104933028021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416589993) (lf 3547567) (lf 12416589993) (lf 12416589993)) (lf 4362592313) (lf 136904298930377)) (node (node (lf 81605370651179753903570950) (lf 2072701) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 3539297) (lf 131403519221903) (lf 131403519221903)) (lf 48933166948361) (lf 52232909873183)) (node (node (lf 5973155865) (lf 70926084087873) (lf 5973155865) (lf 5973155865)) (node (lf 7986470967) (lf 1245208) (lf 7986470967) (lf 7986470967)) (lf 990906280989720716) (lf 7986864231))) (node (node (node (lf 4765048839) (lf 132507192090799) (lf 4765048839) (lf 4765048839)) (node (lf 55528088969221) (lf 3260711) (lf 55528088969221) (lf 55528088969221)) (lf 8389107757) (lf 5973401671)) (node (node (lf 10403045515) (lf 13798732086666477617206) (lf 10403045515) (lf 10403045515)) (node (lf 96218878664843) (lf 3539273) (lf 96218878664843) (lf 96218878664843)) (lf 1153027620096901296) (lf 14967087323)) (node (node (lf 7600842263877932630150) (lf 1153060609606779068) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751783057) (lf 3391851) (lf 106114751783057) (lf 106114751783057)) (lf 1663051) (lf 123710025097375)) (node (node (lf 3959676955) (lf 141303956250849) (lf 3959676955) (lf 3959676955)) (lf 66524816023607) (lf 113813078204559) (lf 15503794345))) (node (node (node (lf 40133852209159) (lf 8855513644349823500462) (lf 40133852209159) (lf 40133852209159)) (node (lf 25841275035655) (lf 3457325) (lf 25841275035655) (lf 25841275035655)) (lf 69823350956079) (lf 16577650839)) (node (node (lf 5167521805) (lf 13872528070710259286072) (lf 5167521805) (lf 5167521805)) (node (lf 11068532865973856059428) (lf 3490127) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 112713432342661) (lf 6241869901)) (node (node (lf 936828446616682632) (lf 115457138711701987074490430) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 483383) (lf 3211639) (lf 483383) (lf 483383)) (lf 113813212455051) (lf 123710025179345)) (node (node (lf 761917) (lf 3416479) (lf 761917) (lf 761917)) (lf 106115288719529) (lf 123709085573321) (lf 1117024664285675688)))) (node (node (node (node (lf 9262121092) (lf 68726792478765) (lf 9262121092) (lf 9262121092)) (node (lf 999886538786652302) (lf 3490065) (lf 999886538786652302) (lf 999886538786652302)) (lf 3959775259) (lf 185823505596500)) (node (node (lf 92918464454789) (lf 2007157) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174537) (lf 3309881) (lf 31338833174537) (lf 31338833174537)) (lf 105015911243935) (lf 123709622509769)) (node (node (lf 43431850270731) (lf 140204713140459) (lf 43431850270731) (lf 43431850270731)) (node (lf 34637770711055) (lf 3490139) (lf 34637770711055) (lf 34637770711055)) (lf 118211393167559) (lf 1135030266232520916)) (node (node (lf 118208171548823) (lf 70927023808609) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058213) (lf 3416479) (lf 12685058213) (lf 12685058213)) (lf 12249124504285601103884) (lf 7852630117))) (node (node (node (lf 11074183301) (lf 69826572574799) (lf 11074183301) (lf 11074183301)) (node (lf 532497) (lf 3490077) (lf 532497) (lf 532497)) (lf 4362575931) (lf 14564368581)) (node (node (lf 5033271307) (lf 139104664330421) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 3293509) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 9150593986187843240136)) (node (node (lf 113809185431691) (lf 114852675792889672658419772) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746023) (lf 3260771) (lf 131404458746023) (lf 131404458746023)) (lf 1477229061188648968) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 141304358969585) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639143) (lf 1425454) (lf 12416639143) (lf 12416639143)) (lf 52232104534031) (lf 1958119))) (node (node (node (lf 11208302727) (lf 140203907735759) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927599370608644) (lf 3408169) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 106115557138605) (lf 6376054807)) (node (node (lf 13624369291) (lf 140204444672215) (lf 13624369291) (lf 13624369291)) (node (lf 129204227498123) (lf 3260747) (lf 129204227498123) (lf 129204227498123)) (lf 42336097181701) (lf 14967070923)) (node (node (lf 1224988445433233416) (lf 70927023825007) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318390276241) (lf 3408241) (lf 97318390276241) (lf 97318390276241)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 102815008776331) (lf 9482770506747171700960) (lf 102815008776331) (lf 102815008776331)) (lf 35737953542185) (lf 131406606491847) (lf 16711983305))) (node (node (node (lf 22541666164741) (lf 1657395039200723052) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239724199943) (lf 3408175) (lf 30239724199943) (lf 30239724199943)) (lf 69823216705567) (lf 66526963769431)) (node (node (lf 42334217674757) (lf 16712114361) (lf 42334217674757) (lf 42334217674757)) (node (lf 11068532865973856010252) (lf 3227987) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1026937276964864197) (lf 6510321749)) (node (node (lf 1220629) (lf 140204578889919) (lf 1220629) (lf 1220629)) (node (lf 1532087) (lf 3342711) (lf 1532087) (lf 1532087)) (lf 129207314800843) (lf 141302345474257)) (node (node (lf 1302559) (lf 3522821) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 123709085573265) (lf 7315742763)))) (node (node (node (node (lf 4630618117) (lf 62129722662957) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 3293461) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12685107371) (lf 14631485652)) (node (node (lf 92919001391241) (lf 66528306045013) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333088032240467976) (lf 3244351) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 140200551833775) (lf 119311441666201)) (node (node (lf 43433863553039) (lf 139105067163835) (lf 43433863553039) (lf 43433863553039)) (node (lf 11142328850567594852390) (lf 3318163) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1035945575865450695) (lf 1826911)) (node (node (lf 100615985488007) (lf 70927023611969) (lf 100615985488007) (lf 100615985488007)) (node (lf 16443154597) (lf 3359103) (lf 16443154597) (lf 16443154597)) (lf 121509793849485) (lf 13134604257418382180388))) (node (node (node (lf 1105927) (lf 69826438324271) (lf 1105927) (lf 1105927)) (node (lf 6509764625) (lf 3178789) (lf 6509764625) (lf 6509764625)) (lf 35738221977645) (lf 16443482325)) (node (node (lf 2885902347) (lf 69827109511271) (lf 2885902347) (lf 2885902347)) (node (lf 32438613270539) (lf 3260743) (lf 32438613270539) (lf 32438613270539)) (lf 141300197728441) (lf 6376104027)) (node (node (lf 96217938927759) (lf 114852675792886373586534460) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 3424613) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119310502125705) (lf 105785658223678075989245982)) (node (node (lf 119309428007049) (lf 141304358904001) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292311) (lf 1687630) (lf 12819292311) (lf 12819292311)) (lf 12322920480632667160590) (lf 16577847527))) (node (node (node (lf 13355835527) (lf 140203773485231) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 3522857) (lf 99517145063557) (lf 99517145063557)) (lf 1135012671898730676) (lf 14564384967)) (node (node (lf 1140957195) (lf 1117028512710705334) (lf 1140957195) (lf 1140957195)) (node (lf 1053937981860438154) (lf 3391821) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 55531042086981) (lf 14698504347)) (node (node (lf 97316511015049) (lf 69827243728959) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833297) (lf 3506545) (lf 132503030833297) (lf 132503030833297)) (lf 58829174300683) (lf 140202699514015)) (node (node (lf 119859250970779) (lf 3195139) (lf 119859250970779) (lf 119859250970779)) (lf 66524279119897) (lf 8191291231262545068174) (lf 16712081577))) (node (node (node (lf 40133852274697) (lf 202318730371182) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192706764806) (lf 3162419) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216607263) (lf 53332287332425)) (node (node (lf 112711552835723) (lf 9445854497302812229816) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 3391829) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 47834058006599) (lf 68725718556749)) (node (node (lf 10182981059645284720644) (lf 9445881521099734106334) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639461) (lf 3449251) (lf 3825639461) (lf 3825639461)) (lf 1053962173398212746) (lf 1153045214564942040)) (node (node (lf 34636696838159) (lf 3457287) (lf 34636696838159) (lf 34636696838159)) (lf 101716973658265) (lf 114912724066449) (lf 109412288176133265261412394)))) (node (node (node (node (lf 78582687194285503361908741) (lf 68726792429645) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 794655) (lf 3522841) (lf 794655) (lf 794655)) (lf 12819325083) (lf 7852466261)) (node (node (lf 6198790635083801870468) (lf 13724918087123332661300) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 3408193) (lf 101716168335497) (lf 101716168335497)) (lf 9371806279240076607646) (lf 123709622493337)) (node (node (lf 43432789794823) (lf 1144052860663447770) (lf 43432789794823) (lf 43432789794823)) (node (lf 91277957943849737030778894) (lf 3440993) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1646665) (lf 69825498701911)) (node (node (lf 963870386419851398) (lf 70926889525345) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228325431) (lf 3473791) (lf 4228325431) (lf 4228325431)) (lf 8117504253868195217548) (lf 16443547845))) (node (node (node (lf 4764803079) (lf 61029808201775) (lf 4764803079) (lf 4764803079)) (node (lf 29140078370853) (lf 3309861) (lf 29140078370853) (lf 29140078370853)) (lf 8389140541) (lf 16443416725)) (node (node (lf 9597722763) (lf 66528440279095) (lf 9597722763) (lf 9597722763)) (node (lf 58827026554891) (lf 3408201) (lf 58827026554891) (lf 58827026554891)) (lf 9445602264933595545776) (lf 8255168603)) (node (node (lf 113810124955787) (lf 141304224522429) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524526737) (lf 3457383) (lf 97318524526737) (lf 97318524526737)) (lf 13490495625) (lf 123710025162959)) (node (node (lf 972878684850667656) (lf 141304224751809) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16577388695) (lf 2064508) (lf 16577388695) (lf 16577388695)) (lf 114912858300559) (lf 16175128777))) (node (node (node (lf 1122313) (lf 131407143362735) (lf 1122313) (lf 1122313)) (node (lf 1026919682362613892) (lf 3326251) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823350956091) (lf 16577716439)) (node (node (lf 1140957189) (lf 66528440164409) (lf 1140957189) (lf 1140957189)) (node (lf 24741897609229) (lf 3539277) (lf 24741897609229) (lf 24741897609229)) (lf 11953940565910847266820) (lf 53332555817037)) (node (node (lf 114908697043081) (lf 115457138711704186634747998) (lf 114908697043081) (lf 114908697043081)) (node (lf 132504104607889) (lf 3228021) (lf 132504104607889) (lf 132504104607889)) (lf 12175328519691929477130) (lf 6510338137)) (node (node (lf 172045) (lf 3293443) (lf 172045) (lf 172045)) (lf 66524279021593) (lf 8781650092016033906830) (lf 1117024664420122792))) (node (node (node (lf 79791760533807327459983364) (lf 141303419363537) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 3309875) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 66526426865689)) (node (node (lf 112711552835717) (lf 69827377979451) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 3178841) (lf 846771849111306380) (lf 846771849111306380)) (lf 47833655336967) (lf 123709890977997)) (node (node (lf 116558434312324) (lf 9445881518900173848766) (lf 116558434312324) (lf 116558434312324)) (node (lf 7852236853) (lf 3187075) (lf 7852236853) (lf 7852236853)) (lf 42336231399437) (lf 843877)) (node (node (lf 105014032031895) (lf 3293449) (lf 105014032031895) (lf 105014032031895)) (lf 136902151184537) (lf 132506252353737) (lf 16846250187))))) (node (node (node (node (node (lf 1106053) (lf 62129722712141) (lf 1106053) (lf 1106053)) (node (lf 122608365592727) (lf 3408145) (lf 122608365592727) (lf 122608365592727)) (lf 4228358203) (lf 8855378520966094717072)) (node (node (lf 92919001325703) (lf 16174948529) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035927981531652230) (lf 3473719) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691307167) (lf 103971162662587912732344344)) (node (node (lf 918828891648401540) (lf 13946306041455445885018) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770743823) (lf 3359067) (lf 34637770743823) (lf 34637770743823)) (lf 12027664488512367419398) (lf 139103322218701)) (node (node (lf 10256777044238889312262) (lf 70927023841377) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685090997) (lf 3342715) (lf 12685090997) (lf 12685090997)) (lf 12249052438445024641036) (lf 1925351))) (node (node (node (lf 10000375941) (lf 62129856929839) (lf 10000375941) (lf 10000375941)) (node (lf 204817) (lf 3326235) (lf 204817) (lf 204817)) (lf 9224227824150619963546) (lf 5704818709)) (node (node (lf 1138699) (lf 136905641074869) (lf 1138699) (lf 1138699)) (node (lf 11879653513) (lf 3178821) (lf 11879653513) (lf 11879653513)) (lf 4362575929) (lf 123709622395033)) (node (node (lf 81605370723245044522893318) (lf 68727732084829) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015105904807) (lf 3162467) (lf 105015105904807) (lf 105015105904807)) (lf 1477229061188665412) (lf 69825364451359)) (node (node (lf 84628054252196339615170568) (lf 141304359002361) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7986405415) (lf 1294366) (lf 7986405415) (lf 7986405415)) (lf 1695823) (lf 7986798631))) (node (node (node (lf 79187223900077411688054791) (lf 140203907735783) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528894341157) (lf 3309863) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 7986683991)) (node (node (lf 11476787339) (lf 13798705064517816729654) (lf 11476787339) (lf 11476787339)) (node (lf 129204361732267) (lf 3162443) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 14832853195)) (node (node (lf 7600842271574514024582) (lf 1139548161054572732) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132504104607919) (lf 3457387) (lf 132504104607919) (lf 132504104607919)) (lf 50033081294923) (lf 140202833862815)) (node (node (lf 6107160603) (lf 141303956250817) (lf 6107160603) (lf 6107160603)) (lf 31339772715033) (lf 131406606491851) (lf 16712081637))) (node (node (node (lf 40134925950983) (lf 9372026984762097385646) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003282983) (lf 3506477) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 9076798002144061472918)) (node (node (lf 42334217707533) (lf 13872528070710125068344) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 3539279) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 117111478853765) (lf 8389369947)) (node (node (lf 936845489248256140) (lf 141304358985919) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 168229171806260) (lf 3228023) (lf 168229171806260) (lf 168229171806260)) (lf 129207314784459) (lf 141302345490641)) (node (node (lf 4093812749) (lf 3449251) (lf 4093812749) (lf 4093812749)) (lf 106115288719513) (lf 132505178595529) (lf 1925227)))) (node (node (node (node (lf 1089541) (lf 59930564993069) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 3522833) (lf 999903581552459926) (lf 999903581552459926)) (lf 8254873643) (lf 1761493)) (node (node (lf 110510650499205) (lf 68727597867109) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 3359035) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866543) (lf 136904298930391)) (node (node (lf 25839664226311) (lf 140204713140443) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049777679) (lf 3211615) (lf 61026049777679) (lf 61026049777679)) (lf 127007486189767) (lf 1135030266232520908)) (node (node (lf 100615582834823) (lf 70927023808577) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058197) (lf 3441021) (lf 12685058197) (lf 12685058197)) (lf 114912724082885) (lf 7852564549))) (node (node (node (lf 13221666949) (lf 69826572574767) (lf 13221666949) (lf 13221666949)) (node (lf 794641) (lf 3522845) (lf 794641) (lf 794641)) (lf 4094124077) (lf 16443449557)) (node (node (lf 1812062219) (lf 1117027413064843444) (lf 1812062219) (lf 1812062219)) (node (lf 32438747504683) (lf 3342661) (lf 32438747504683) (lf 32438747504683)) (lf 106115691389105) (lf 9150593986187843240088)) (node (node (lf 87420906365063) (lf 114852675792889672658288700) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 3309923) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 13490512069) (lf 69825364353055)) (node (node (lf 101715094462601) (lf 141304358969569) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639127) (lf 1572928) (lf 12416639127) (lf 12416639127)) (lf 52232104501263) (lf 2023655))) (node (node (node (lf 13355786375) (lf 140203907735727) (lf 13355786375) (lf 13355786375)) (node (lf 99517413531813) (lf 3424553) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 7986667591)) (node (node (lf 13624500363) (lf 140204444672183) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 3293515) (lf 102816082649227) (lf 102816082649227)) (lf 55531042054213) (lf 16846151899)) (node (node (lf 79724190736521) (lf 70927023824991) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030833321) (lf 3441009) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060747) (lf 140202699579599)) (node (node (lf 120407194820747) (lf 9482770506747171700928) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023605) (lf 131405532684431) (lf 16711983273))) (node (node (node (lf 40133852209157) (lf 1657395039200723052) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 3440943) (lf 56628540203047) (lf 56628540203047)) (lf 34638307647519) (lf 66526426882121)) (node (node (lf 5167751181) (lf 136905641107641) (lf 5167751181) (lf 5167751181)) (node (lf 103915460059301) (lf 3277139) (lf 103915460059301) (lf 103915460059301)) (lf 1026932878649892996) (lf 68725987057741)) (node (node (lf 3556974613) (lf 140204578824383) (lf 3556974613) (lf 3556974613)) (node (lf 12483739828) (lf 3375481) (lf 12483739828) (lf 12483739828)) (lf 120410416439435) (lf 141302345441489)) (node (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 132505178595473) (lf 8255266891)))) (node (node (node (node (lf 2483200005) (lf 68727060930637) (lf 2483200005) (lf 2483200005)) (node (lf 253977) (lf 3277079) (lf 253977) (lf 253977)) (lf 12685107355) (lf 1744981)) (node (node (lf 110511187435657) (lf 66528306044981) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333096278779019272) (lf 3309887) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 140200551833759) (lf 136903762043033)) (node (node (lf 25840603750411) (lf 139105067032763) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328842320922066958) (lf 3342687) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1035941177416278150) (lf 53332690034767)) (node (node (lf 118208171532423) (lf 70926889590897) (lf 118208171532423) (lf 118208171532423)) (node (lf 16443154581) (lf 3383707) (lf 16443154581) (lf 16443154581)) (lf 121510062301325) (lf 2007269))) (node (node (node (lf 1006706695) (lf 61030076637231) (lf 1006706695) (lf 1006706695)) (node (lf 6510092313) (lf 3195173) (lf 6510092313) (lf 6510092313)) (lf 4362575925) (lf 14832803989)) (node (node (lf 5033385995) (lf 69827109511255) (lf 5033385995) (lf 5033385995)) (node (lf 58827831877675) (lf 3293511) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 8255152219)) (node (node (lf 113810124972175) (lf 139105067245789) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715618958) (lf 3539301) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 13490512009) (lf 123710025195727)) (node (node (lf 828746454143238280) (lf 141304358772929) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16577454263) (lf 1835104) (lf 16577454263) (lf 16577454263)) (lf 12322920488879339945998) (lf 16040911047))) (node (node (node (lf 11208417415) (lf 131407411798191) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 3244331) (lf 99517413499013) (lf 99517413499013)) (lf 1135011022429913260) (lf 16577667287)) (node (node (lf 3020005387) (lf 1144050110474928310) (lf 3020005387) (lf 3020005387)) (node (lf 1053944578930204810) (lf 3440973) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 46734412128261) (lf 16846119067)) (node (node (lf 114908697059465) (lf 69827243532351) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 3539313) (lf 106114751733905) (lf 106114751733905)) (lf 12175328519692063703115) (lf 9371954918371161194702)) (node (node (lf 119859250946186) (lf 3227907) (lf 119859250946186) (lf 119859250946186)) (lf 35737953443865) (lf 8781587041621250719886) (lf 16174882985))) (node (node (node (lf 40134926016521) (lf 202318730371180) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144912193109417990) (lf 3195187) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 96111964126363120197550110) (lf 66526963769429)) (node (node (lf 95117487743109) (lf 2056315) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580123812) (lf 3359063) (lf 846773498580123812) (lf 846773498580123812)) (lf 56630151028807) (lf 6241820749)) (node (node (lf 99516071190661) (lf 9445881521099734106302) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639445) (lf 3473785) (lf 3825639445) (lf 3825639445)) (lf 1679437) (lf 1153045214564942032)) (node (node (lf 52231030431767) (lf 3178761) (lf 52231030431767) (lf 52231030431767)) (lf 136901614280857) (lf 132506252353741) (lf 16846282987)))) (node (node (node (node (lf 9463472261) (lf 68726792429613) (lf 9463472261) (lf 9463472261)) (node (lf 4362330137) (lf 3162395) (lf 4362330137) (lf 4362330137)) (lf 16845889723) (lf 5973385237)) (node (node (lf 7379454313395251101828) (lf 13724936101521842143284) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524455) (lf 3440961) (lf 12416524455) (lf 12416524455)) (lf 1581121) (lf 136903762026697)) (node (node (lf 43433863536647) (lf 1144052860663447738) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318524510351) (lf 3473761) (lf 97318524510351) (lf 97318524510351)) (lf 48933166964805) (lf 69825498701903)) (node (node (lf 1253401) (lf 70926889525313) (lf 1253401) (lf 1253401)) (node (lf 3825655847) (lf 3506559) (lf 3825655847) (lf 3825655847)) (lf 936861435992506508) (lf 16443547813))) (node (node (node (lf 1543626759) (lf 69826438094895) (lf 1543626759) (lf 1543626759)) (node (lf 24741763391493) (lf 3326245) (lf 24741763391493) (lf 24741763391493)) (lf 4094074925) (lf 9003002018649834291348)) (node (node (lf 10403029131) (lf 66528440148023) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380184383498) (lf 3424585) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1153027620231151800) (lf 8255135819)) (node (node (lf 96217938911367) (lf 1153060609606975708) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 3506535) (lf 106114751783081) (lf 106114751783081)) (lf 14564335817) (lf 140202833862871)) (node (node (lf 972878684850651272) (lf 141304224686305) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 2080894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131406606508239) (lf 16175128745))) (node (node (node (lf 22541129293831) (lf 140203773255855) (lf 22541129293831) (lf 22541129293831)) (node (lf 1026919682631049348) (lf 3375405) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356211759) (lf 14967038103)) (node (node (lf 24740152582149) (lf 70926621122649) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403964965) (lf 3359055) (lf 59926403964965) (lf 59926403964965)) (lf 11953940565911115702276) (lf 68725987057755)) (node (node (lf 114910844559501) (lf 115457138711704186634747966) (lf 114910844559501) (lf 114910844559501)) (node (lf 8855301943827497320616) (lf 3277173) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12175328519692063694858) (lf 12987084341976450695256)) (node (node (lf 499733) (lf 3318163) (lf 499733) (lf 499733)) (lf 94298575369917379513745432) (lf 114912858317001) (lf 1080990369708572840))) (node (node (node (lf 79791760605869319544422404) (lf 141303419363505) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 3326259) (lf 100617059360903) (lf 100617059360903)) (lf 140200686117051) (lf 66526963769417)) (node (node (lf 774698310208405636) (lf 68727732002907) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 3211609) (lf 846773498580074636) (lf 846773498580074636)) (lf 56629748359175) (lf 139103322218715)) (node (node (lf 116560313360516) (lf 9408965512754617893054) (lf 116560313360516) (lf 116560313360516)) (node (lf 3557072917) (lf 3219847) (lf 3557072917) (lf 3557072917)) (lf 51132458688525) (lf 876645)) (node (node (lf 122606218076311) (lf 3358987) (lf 122606218076311) (lf 122606218076311)) (lf 136901614182553) (lf 123709085524113) (lf 16846250155))))) (node (node (node (node (node (lf 1138821) (lf 62129722712109) (lf 1138821) (lf 1138821)) (node (lf 122608365592719) (lf 3440913) (lf 122608365592719) (lf 122608365592719)) (lf 4228341803) (lf 712789)) (node (node (lf 110511187370119) (lf 141303419117745) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 3178809) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 103972048137830297584173080)) (node (node (lf 1171471) (lf 13946297033705294348346) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 3391835) (lf 61027123585067) (lf 61027123585067)) (lf 12027736550504451858438) (lf 139103053717709)) (node (node (lf 87421443301511) (lf 70927023841345) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622757) (lf 3375485) (lf 12416622757) (lf 12416622757)) (lf 12249124496039062568972) (lf 15705358564))) (node (node (node (lf 11074117765) (lf 69826572574823) (lf 11074117765) (lf 11074117765)) (node (lf 532505) (lf 3391773) (lf 532505) (lf 532505)) (lf 1548349) (lf 102762974726248130400518164)) (node (node (lf 1006739467) (lf 139104664461525) (lf 1006739467) (lf 1006739467)) (node (lf 12416524425) (lf 3227973) (lf 12416524425) (lf 12416524425)) (lf 11806492703664705601592) (lf 136904298930329)) (node (node (lf 87420906365067) (lf 68727329235005) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 3195235) (lf 131403384971431) (lf 131403384971431)) (lf 1477220814650114056) (lf 69825364418639)) (node (node (lf 84122774184073) (lf 141304359002337) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 1376296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 52232104534087) (lf 6912794663))) (node (node (node (lf 9597689991) (lf 132507192058063) (lf 9597689991) (lf 9597689991)) (node (lf 55528357404677) (lf 3326247) (lf 55528357404677) (lf 55528357404677)) (lf 139101174472891) (lf 6376054855)) (node (node (lf 13624270987) (lf 13798732086115580952630) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 3195211) (lf 102815948431499) (lf 102815948431499)) (lf 46734412161093) (lf 16846135515)) (node (node (lf 1187857) (lf 1153060609204125884) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 3285391) (lf 132503030849681) (lf 132503030849681)) (lf 58829174317131) (lf 140202699612367)) (node (node (lf 3959644171) (lf 141303956119745) (lf 3959644171) (lf 3959644171)) (lf 66524279136297) (lf 122609439694991) (lf 16175112393))) (node (node (node (lf 22541129293829) (lf 9372022478413690945710) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540153895) (lf 3522861) (lf 56628540153895) (lf 56628540153895)) (lf 34638576082975) (lf 1777753)) (node (node (lf 3020005381) (lf 136905775554777) (lf 3020005381) (lf 3020005381)) (node (lf 11068532865973856059404) (lf 3162451) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 117111747289221) (lf 53332555767885)) (node (node (lf 936845489248256136) (lf 141304358887647) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1499317) (lf 3252619) (lf 1499317) (lf 1499317)) (lf 120410282221707) (lf 123709890961617)) (node (node (lf 6241624085) (lf 3482023) (lf 6241624085) (lf 6241624085)) (lf 136902151184567) (lf 114912858284177) (lf 8255283307)))) (node (node (node (node (lf 2483101701) (lf 68727060930661) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459918) (lf 3178773) (lf 999903581552459918) (lf 999903581552459918)) (lf 94905178124558541550600218) (lf 1794261)) (node (node (lf 92919001325701) (lf 68727597867093) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724715757726105608) (lf 3391803) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866527) (lf 123709622509721)) (node (node (lf 43431850270727) (lf 140204713140411) (lf 43431850270727) (lf 43431850270727)) (node (lf 61027123585039) (lf 3244383) (lf 61027123585039) (lf 61027123585039)) (lf 113812943986823) (lf 1135028616763703500)) (node (node (lf 118207768879239) (lf 70927023743073) (lf 118207768879239) (lf 118207768879239)) (node (lf 16443220149) (lf 3473789) (lf 16443220149) (lf 16443220149)) (lf 114912724082829) (lf 7852564517))) (node (node (node (lf 13221798021) (lf 62129856700463) (lf 13221798021) (lf 13221798021)) (node (lf 794689) (lf 3490079) (lf 794689) (lf 794689)) (lf 68723570860077) (lf 14564368533)) (node (node (lf 2885804043) (lf 1135041811574325428) (lf 2885804043) (lf 2885804043)) (node (lf 25841543503883) (lf 3211591) (lf 25841543503883) (lf 25841543503883)) (lf 141300197744817) (lf 9150562459341049888920)) (node (node (lf 96216999387271) (lf 114852675792889672121417788) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 3342691) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 105784551419033653416149022)) (node (node (lf 119307280507017) (lf 141304358969537) (lf 119307280507017) (lf 119307280507017)) (node (lf 16577405111) (lf 1638472) (lf 16577405111) (lf 16577405111)) (lf 12322920488879339946054) (lf 1892551))) (node (node (node (lf 10134610055) (lf 132507191861423) (lf 10134610055) (lf 10134610055)) (node (lf 95119098552453) (lf 3457321) (lf 95119098552453) (lf 95119098552453)) (lf 139101174472877) (lf 103367511432038939215052822)) (node (node (lf 7453250302387237781643) (lf 140204310323415) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 3342667) (lf 129204361715851) (lf 129204361715851)) (lf 46734143692805) (lf 14967070875)) (node (node (lf 97316511015053) (lf 70927023595583) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 3457393) (lf 106114751766673) (lf 106114751766673)) (lf 58829040082955) (lf 122609976598687)) (node (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 131406606491791) (lf 15369576617))) (node (node (node (lf 40134925950981) (lf 202317723713644) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628003266567) (lf 3506479) (lf 56628003266567) (lf 56628003266567)) (lf 69823216672815) (lf 48934106505241)) (node (node (lf 95117487743115) (lf 17249018073) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 3293523) (lf 95119232770189) (lf 95119232770189)) (lf 1026937276696404100) (lf 6510321741)) (node (node (lf 5704425477) (lf 140204310257855) (lf 5704425477) (lf 5704425477)) (node (lf 1482805) (lf 3408249) (lf 1482805) (lf 1482805)) (lf 129206509461643) (lf 9445746397716005191888)) (node (node (lf 4228112399) (lf 3358983) (lf 4228112399) (lf 4228112399)) (lf 106115288703129) (lf 123709085556937) (lf 8255266859)))) (node (node (node (node (lf 4630683653) (lf 68727060930605) (lf 4630683653) (lf 4630683653)) (node (lf 253969) (lf 3293463) (lf 253969) (lf 253969)) (lf 16845873339) (lf 6241853525)) (node (node (lf 110512261177481) (lf 68727329300565) (lf 110512261177481) (lf 110512261177481)) (node (lf 1333096278779002888) (lf 3350935) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 140200551768223) (lf 123709622493385)) (node (node (lf 43433863536651) (lf 140204578791643) (lf 43433863536651) (lf 43433863536651)) (node (lf 11142328850567594852366) (lf 3375457) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1035945575462789254) (lf 69825498701915)) (node (node (lf 118209782210711) (lf 70926889590881) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 3408255) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 121509793800333) (lf 1876165))) (node (node (node (lf 1543577607) (lf 69826438291535) (lf 1543577607) (lf 1543577607)) (node (lf 6510092305) (lf 3227941) (lf 6510092305) (lf 6510092305)) (lf 4362575917) (lf 16443416773)) (node (node (lf 5033517067) (lf 69827109511223) (lf 5033517067) (lf 5033517067)) (node (lf 58826892337163) (lf 3342663) (lf 58826892337163) (lf 58826892337163)) (lf 141300197695665) (lf 6241869851)) (node (node (lf 113811198713999) (lf 139105067245757) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526761) (lf 3359079) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217) (lf 140202833862875)) (node (node (lf 972861642219094152) (lf 141304224751857) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282290327) (lf 1966192) (lf 12282290327) (lf 12282290327)) (lf 12322920488879339913230) (lf 16040911015))) (node (node (node (lf 13355901063) (lf 140203773452495) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631073957) (lf 3260715) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1564735) (lf 14564384919)) (node (node (lf 5167489035) (lf 2039929) (lf 5167489035) (lf 5167489035)) (node (lf 1053944579064422538) (lf 3457357) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 55530505150469) (lf 9224371956933029609626)) (node (node (lf 114910844559503) (lf 69826975096895) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607913) (lf 3178869) (lf 132504104607913) (lf 132504104607913)) (lf 12175256455500821782538) (lf 9371950412022486253726)) (node (node (lf 499739) (lf 3260675) (lf 499739) (lf 499739)) (lf 66524816023593) (lf 8781650092566125297806) (lf 16711753897))) (node (node (node (lf 40134926082057) (lf 17248952559) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 3227955) (lf 100617059377319) (lf 100617059377319)) (lf 96114251527134608856891422) (lf 66526426865737)) (node (node (lf 112709673787525) (lf 69827377979499) (lf 112709673787525) (lf 112709673787525)) (node (lf 792728653582860428) (lf 3424599) (lf 792728653582860428) (lf 792728653582860428)) (lf 43435608825863) (lf 8389369941)) (node (node (lf 117108257235077) (lf 9445881521099733975230) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852204085) (lf 3539321) (lf 7852204085) (lf 7852204085)) (lf 51132458688581) (lf 1153045214564909264)) (node (node (lf 86441664369572064459407374) (lf 3211529) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115288604825) (lf 123709085556881) (lf 16040943819)))) (node (node (node (node (lf 10000343173) (lf 59930162339885) (lf 10000343173) (lf 10000343173)) (node (lf 6509813785) (lf 3244315) (lf 6509813785) (lf 6509813785)) (lf 12550758555) (lf 6241820741)) (node (node (lf 7379454317793297612932) (lf 139104933028069) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 3473729) (lf 11342766217) (lf 11342766217)) (lf 35738356260921) (lf 119311307448473)) (node (node (lf 43433863667727) (lf 1135045110511911098) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 3490145) (lf 97318524477583) (lf 97318524477583)) (lf 40136939708425) (lf 69825498701855)) (node (node (lf 31337759301641) (lf 70926621089889) (lf 31337759301641) (lf 31337759301641)) (node (lf 7986421815) (lf 3539327) (lf 7986421815) (lf 7986421815)) (lf 990906280989769868) (lf 15369543845))) (node (node (node (lf 2617368583) (lf 140203907735787) (lf 2617368583) (lf 2617368583)) (node (lf 55528357437477) (lf 3211559) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 1761367)) (node (node (lf 11476770955) (lf 69826975162455) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380318601226) (lf 3457353) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1153027620231151792) (lf 8255135771)) (node (node (lf 113810124955783) (lf 1153060609606975676) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524493969) (lf 3539303) (lf 97318524493969) (lf 97318524493969)) (lf 14027399305) (lf 123710025162911)) (node (node (lf 1269787) (lf 141304224686273) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 131405666967695) (lf 16711999689))) (node (node (node (lf 40133315338247) (lf 9372026984762366017742) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 3391789) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 16577650887)) (node (node (lf 42332338626565) (lf 13872528070710259515480) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538124849165) (lf 3408207) (lf 33538124849165) (lf 33538124849165)) (lf 117111747322053) (lf 6510321755)) (node (node (lf 114910844559497) (lf 115457138711704186634616894) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855234388183685070992) (lf 3309941) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 499725) (lf 3326211) (lf 499725) (lf 499725)) (lf 94300641436780481776877592) (lf 123709085573325) (lf 1117019166727536808))) (node (node (node (lf 84122371432583) (lf 132507191877809) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 3473717) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 53332287234073)) (node (node (lf 918813498284261508) (lf 68727732002875) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 3277145) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 139103053766861)) (node (node (lf 1237015) (lf 2105473) (lf 1237015) (lf 1237015)) (node (lf 7852171301) (lf 3244411) (lf 7852171301) (lf 7852171301)) (lf 59929625468997) (lf 194620672491620)) (node (node (lf 122606218076303) (lf 3211535) (lf 122606218076303) (lf 122606218076303)) (lf 9150449853405433594024) (lf 132505178546321) (lf 15772246187))))))
set_option maxRecDepth 524288 in
private def p688759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33cc67c844d06da1204260820d04220d140e68047028533e625e848512861b5410580470286001c04e4cf799e630943b987390c2633dc67a81ba99ef33cc0c4820506da113425e4cf58372007c0bc809d0012011c6784cf3888e11ec25e4cf183aa0db4240820899df1834308868f0e7e062c3bb85fb0bd233bc0dd81b9003e02740be8009008e0da40ea820a99df0fbc1f2836d088e11ec25f820d04220d140e58143000a011c0be81b699db05940b48127011533ae38386ff0c25221e0b0888702c5284e0438091001527764ee8a1299d3205c43a4ce78a12000c5578b7d13a532162ee8c8499cb228c228894694fb29f430589e115e129e653c83649887310c5de497b92f62ef24ebc9d706c91f465db87d1175d338e0e584249963049c6584ce190aa2eaa518c9ed1461277e00189e113bd337e27b852890af215c5de449189220db266ec3650efe29e466dcb471655336609a87490bad335e26e852a93cf279c55f49d78006275c53c433386662eaa66ac3bb0331334e417887299a3024c667c33f198d25d64ba8bbc965b178466449db93b62c4c5964ccd8d42228431e4ae196a22b82665c18911a9332609a8162998f04cc0b04cc596e62af23e8c7d50fa22e9c1eb8bb884ef0cdc19a833304ee0b041b64cbb800632ec55248cb91962ef263ec71d12c50f861f08a8786ca31f45434cc397262a625ffcbff02e533061b289e114f90a861a5808b05420b2c17b47118c3a19ac424470d8e22183c3864c4398862222424c84902e532fe5ca8adc997b00ec1494cbb96f6273a65cc4f7196f13cc6094c4b837231a41b383bb189531466288870996b20ac4394ca3994601fc0b442c5858a2eaa659c5d31765311603f8c44995f32bc6344cab99562e8a658c12d0015022e040808a995f18a43094cad92ee25e43d98bce99571a540c581b899532d2c43a4ca7863221c4652ca69172a2d22651c16502d2049c6224ca186860d6c5d58bb7193f20b44364c418f723102421cbb711122eac4218ba6993b2e0c511cb131445326e2fd8bae993310441b64c978cce1a0c3bb85fd175d30f61c28411187932564f88a0299272d8c4624c91974e09dc5d5493791e624dc4ba49d593aa000a647c47d09060db2646cba7049a0bf2641cc8313a9211e42088470f0d2fd64448841108e2fd2512c9e11449322e5b38aea99131f243de8786990f2b745ca8ab8990b157c2cf4c8199022eba639c84518e5320e5b38a1e99031f445dc4b7996f62de22ffc5ff175d1f5e3eb8ba694e729cc1b24bff94222fb64eb8002945f27a45174ae78f8e2fb2424c60b141e2dec57348439092210c5ff4c7f836e0eb40de4c7d96f629ca63dc84910861e1a50ecb7b1439026604c8ba698f32df45864c7792921d5263ac6630cb60832504cb5114112a864f68aa0949f2d4452749d193a22b9c3054c43908a310a639c83f0f0d31c65ca8a688117022c0054c6f943e2d9c53b4c6d96a22d3a425cbb310962eda635c20d041e04b40cc4c69837206f4024819a935726ac5dc4b1f96422c7a633cb4f16a22a7a632cb55052a294e4f68a5298c70f940c88c5a98c324bc4b08c5f970e2e4e5ca8b9298bb1a646254c5b8d1e06e262ccb4b18af2e2c5c44c55811a2eba629c75d18a32d3c5a88b1c989f25dc5de4c4d8e261c7410781351765312e47986330f2a22ba624c6c30c52311e3288612988b02240054c43907e31063e28786987f257c4b087a3118930f61d4836c9877024c5d34c39925a24bc3c5889a986f205443a4c3588ae11945d28133042130ce47987ab0f2a1e1a1d7c3af075225da618c991133a2ef45dd873d184930be25f84c308f612041f8836c985b30b43bb87750dfa1a62616c7390e7e1a64612877898571ddc3ba86c90d3130a63a0885d026e17ac2ec42f385e62ea2606c823105630341994c27969621ca60fc8cd119623241b68613183e1e1a249c8a11146227c309836d10b21cf4465849312f5305e4a088a3183a12362468c169837243460d4c258e061bf43094c238e7a232c4bb4c1d913e307442c88cb12e930863a0885d12f1307e1c687970c79302621b8c09049629cc5bd8a32983b228444f861310b2306e39b89788edf1d042f5876e983306d45d146998d1a1a6260bc49306d9305644f89469827132c2638be180062f843054c118f5e145a607c8cb0cc9303609b8bb298171dd43bc86510e6e1a6634c8612981310d42158364980f04bc094800a980b1f545d34c038f56167c2d187f70f2e1e1a600c7d3174d2ffe3e4878697fb1f2c3df878690b3214c42c87868fa71f4c5dc4bfb911a2392514ca2914c72d445314bf9926623945c48b8b16dd121e2438baa97ef2e2c5694bf58f8e1e1a5f9c8fb125d2fc64448bb697df2edc426888897db1eec3c34beb965a1dfa5e9c6f117a618845738b7b16ad1f5e3eb8bae97d31bec3094be78f161e3c1754be5800627744ed4be397a6000c5f0caed13af2d1c4eb4bdf92e62ef25eec3e307da0db25edc84317552f6658c8a279716289a5ebc9a111c92f5634586970c252f4e36f86eb0c151886310889c97a303bc16182f6979f0eec0c588d2979b19f446f427b974e09ec5d54bcb8bba138c2e8856300152f2633e8524978f031c2b94bc58ba2176406385709787206443a4bc191ca237c1cf88c6977f14ac292803b0a11) (ReplayFast.packedGroup 6 0xa5a04dc08d1742026c5d98d4d17ea0d446a2409b829a02345d086350c5216942d1822b175a0d4469988890f561f543e387871a6e1fe46a7809a9a6f183c30687770eae34dc23d820509020db41f781b88b4702342d14d4d939235161158bac813302645d1408d86a6020c046809500162e8c07782f11a9934ce4d88d3311110bc60938164829b05346ab860106a60bc40b249d990362762178cd5705e203bc6228ba3139235126abc2f10b4727246ad414d85e227245d68d590bea355c023814d0b46167c01180c70015356617889c9175a35746ac822b1742180411382191746357e6518ba49abb007405d814d01fd356e6ab8bac9ab30d4c6abc22b1741320e64181c88127089c1158ba301262e826a9cad716a22e3a560c8f711f2336a4f4c9e9158131be1b28c6f03910bc6178834d1aa61a6c5d18d55844e08545d68ba51a8f332c6a341b5933206d26a9c2f1069a1de43008d431741354623189609a9f008400e82f69a8f2ca44f24ccb87c6332a6a1c217045608945d28bad1746279469b8c7989022ca2398c60b0e6231e45744d3989ea14a2693c81b0e8713242c542f18c1e349c69c80a10c021dd41788743174a08545d142f19a72028430087790c1e1a645d1877506a6351c17e801d029a027c0258d430fbe1e0c44482f11a9b08545d24c878b6e321c2944d4b89ea13cc1948d0b15be2fdc2c442f18e8a219c24284bf05e20cb26a4cbf715750bf605083530c020594023809f000e008417e8d430fbd0ca62da8d1d0b6d0bf63c1888905ee0bf4194844505ad168e07c85a29a8f34e45d18d45844e2eb26a1c7ab111134e634d87790ee6180469c4d418406081419a4d3f9a7a0f941f78b29191e12fa69ec4c30982112c6474d3b8a9215142798be09a732e8410b822b174a33d45d6494192822eea67acd2d0d36183c1a88d37040e081423d8cf107de33d269bc4bf09820f945944d358b462ec2699c7c718e534c619a8baa939f273c0014d2f800e002404f4d2d800e002404e44919756122c2484d2b897e2eb2694c3eb07ea0db2693cbd50bf61de2661c14b141b27b4506433186622eaa641cc83000527664468932914b276445240a39986129a050c0a3000a0282692cb7d15d1276e3bf89db0005330e6618d209a131c4c3b845798af23422691c6830a55291e1c9825a93c327845234d2192c2258c47b88f91a3f22d44598cda9a3b13cc6854d1b85820cb268cc4f30cda239468bc5291a2b279c5ba4c958b6a2b760a58c9515b9344e00e800a9a230214047800a9a1f06e45d14d0d8e861dc2685c5450a8e336e305877f19b62bb2684c4c50aee18f444589329a0f1d144bc4d05905e21ba681c9791779340647587950fbd33fe17e8ba899fb1e9c29441b5974a2edc5d08bad036a25da67dc821087e0baa677c26108de0c6265cc2ad08d20c5a65bc7210a8a16d2595c2af062d2ca6222844b06d92af63fc82d694d3030c0ea49f193ca1134223836d17ba332a4f2c4c3097e11ec5ee4977844a2e8a452cb2b0efd211624083e709811f4e594877e8ec71d0c5d941b5836a0fdc1ab84c30982120423d848906da2ef42268bbb13021f4a0dacbb117422e9c0da8bbb0ec6184439c89f10ee61dd435386a50bd22ee45d7898100ea2ef424488a50daa25e44bb884510fe234c1f284c0914b1a9c5dc8981177a12245d986a5175e199c39c86b10c222e84452820f030e062453481b1020e246425e84c106da112c1a28ba90286038c37c8821014a052c5028a0713c627945698abd0b1632e429449f18e721ac430881b517761b6436386c9114a062453486a707f61ddc4f8836d08f622142604a69977226045de8489195927c60da8bbb114a32dc1f78187174e2e843bb81bd0bf617a402d809d175e2ecc00389f1041e13041a2814293e3038c22b848509122eac5de8113107a26040a58bb91406281467789f113c6222c1c78a6915ba2b4c5c484c3062e0c641a882631752208422182af0b1624c4609894d19f313cc2db4cb787de06ac1c68cf90eed2296106848108f612241b68bbd07de26045dc86a70eee06e41ca8cee8ec72ec40da8bbb174e2e8445287630c261a3c387877291bb0fbc1b6476397422e9c0da8bbb114a1a6c3b987770db217ec2f48baf0ec60efc1f783e507f60db45dc847b13022ef446e84bf082a105c656820c91bb26045de847b174201d40718bb3068a0d4443f8bab175225e40898821088623d4211814b041e08345028a07009e050c4f189e5014a2b4c5c48a4d157a162c2c48931052a151446e8263196e14a23b1c635037206f40c3809d000e1d8c5dc8981177a122465684c1097a105c1a281d50286083a3b1c60d0ec6221424484c0914b1c4c39f87430e8a184c5d98bbd0d3626045dc83fb0ec61de42fd8baf00ea33bc452863b03720624102836d098212f4222834517522eac0728821022620f437c814b140628144f889e315ba2b4c2db85b50b1613dc2798cf78a8a15246094cef91e61ee444288d51997120426047638c6a18cc0dc88f30f72332a0daccef184a06d43bc87750d361ce430941b5836a0fbc1f2836d088e11ec44284be836b17a42fd8cef184a33cc67b869b0ec6184c0da818906da113467cc885098506d66798cf9036a33ec1ca838d128d33ee1b68481098208341088345039a05f4002814299f3)) (q (ReplayFast.packedGroup 6 0x30365d08c0d175523ce4798bb8837b06f45d141bb83762e8a25cc4b9175913062608bac982f2ee45de8bab1776305c5da42f585ea2ea217dc2fb1751251e4a38bba9287250c5dd42f985f22ea260acbb9182a2eea261c4c3175912f625e8bac897712ec5d646058b4a21a428d8575028e1812301c7590b4a15d4434851b0c051f8628d88d710d20a1c3f047e3850e235c28d88690fc50bde17b8ba88a5f14bc5d74097975e2e8404b8ba682b7056c5d0415582aa2e82048cbaf01222e8a0d7c1af174502565d78ba1012a2e8a617cc55174102265d080891745023e5d3808f174505660ac8ba0813302645d74081974202045d3415f82be2e821afc2ff10d2051c14382d906bd0d76143849d05fe0b64434835c84b70a1c12d4259850e0b6412c47df91ae146c14387de8fb70a1c46b88690fb516462c88bb08b1f163c5d845bb8b762eca2b7c56f176515a62b48bb08ae315d42b845738b4a15ca2b3c567176115962b28bb08adb15b45d945639762158c5d9458d8b1a2ec204ec1470a360a1c04e410385b215d408140fd85b2051c07e414385fe16940a3814282c305845d0420f841e2e92109c213174908461088ba482c7058c5d0416782ce2e822ebc5d7176505ee0ce817a89df146c2774691975e1a445dc468d976a1a345dc4195832a2e920cbc1971749062e5d2818b1745113e5dd8bad089e2ea207ccbb1174203e45d4434b97522e9c1a58ba0866f2eac5d48337174d0d465d48bad06a22eda1a7cbad17420d3c5d4433997522eb419c8baa81f72ea407d8bb081eb2e8407a8ba886772ea45d0833b17551d5e2d2894903d61d5a0a2c2ff0b4a07ac0a2416582ca2e820b4c169174130b65dc8ba5185e2eb22f0cbb1174217845d945df97622ed42ef8bb281e72ec40798ba881e32ec40788ba081ef2ec407b8ba08be72ebc5d085f3176117de5d88bb50bee2e822f8cbb7175e17c45d845f597622edc2fa8bb48bf32edc5d085f917611a665dc86991769164e2c98bb08b2f165c5d84703976a1c0c5dd4c25977630945da47678ece2ed237fcbb10dfe2eea37dcbb10df62ed2383cbb10e0e2eea380cbb10e022ed23b0c76117691dae3b58bb48b2b16545d8470597622ed43828bba8e1315d43ac87088e171d64491870a8e1b248c3ac85750e1924ee49d8bba8e9b2ef43a68bb28e772ecc39d8bb48e7b2ef439e8bb48ea32ef43a88ba48e6f2ef439b8bb48ebf1d7c5da4bd18eb2169463b4749974a1d245d9474f974a1d3c5d9475397662ef43a98ba48e972ef43a58ba48407080c5d24745976a2ef43a28ba48ec72ed43b18ba48e7f2e9439f8bb48e732e9439c8bb48ef31de45da47718ee22ed23bbc777176927365d58ba117a22ea2387c9230aea1c3a4e3c92311ae12744a48869139926be5d28bb9177630b45da434597562eb41a28bb6867b0cf45d64343975a2e841a18baa90b72ee45de89af175921565d68bb9138e2ed21abcbad176e0d5c5d3435b976e2e841ad8bac8eab215442d87868413084410486cf0ea92dc658d897996e62dc24b9c979076a25ca106c20d037608440618a12867b2e9c19e8baa9adb1a6c34786129ad701d40388baf0d4b1a945d14d698bc61a946b3c7770ef21cec6124d6586fa05ca49bc447089a0db446689369ac71c1435287789a4b044c65c4add95ba16da19ac32d066a1fe46924d6187e20f9c1b64d258f56217a557c8b51166141c3058d25155d32d64c48cb49abb223c4468d1e9ab726f461287749ab3109c2218cfe9aaf0bdc25a82fa94e3099413189da8ba7158c2e949ed90da278c5aa8cef0f9f27b4538434d8f9e0d326a7c5610ba5353628585d2836f06dc5d14b8996a6282e5908a0a8cf734f447088df07a619ec53e49e390da2d2c4f18b891a8b24bc4998d4391f623e469ec88f112229f2689c0bb1a252fa63808be89a371e0c3c287da99eb17bc3ba87770df62f52678c8dd00aa0822657c225044e08545d08bad174a0d5404b8ca382d203dc658816694fb29f41b248dd8412083c32e81988bf70b0423c832e897f011c062800a869b1f0c3c341b985ce0bac15682b1047608fc66e414d87ca2372050c45708c2026e1048ba4811b05343148635011a17ec300834d1a5a028404d84bf0042002c02481b90f32348225fc08d0bf618041a680a1029a2e843b584bf1946351225fc22b175a0f941f78b2906da12fc20c82f4994718a431a81b90c1e183426082fd076632ba63cc24d072d2af609c81cb0916083a1a6c14d011a18045d0876b069a350a444cd1b1755027e69e8bdd088a11f425f408d813602340498bad1392351c6aa88891745023604d808d029a18a404f8889157a2e841158bad139233d44bb4abd988a03bc651488981360534314860f0c1a2e9410b821917422eb462289c901de1ddc69f816502561d5a04fc09b1746089c10a8bad174a272417e809f1a6e30ba17ec4c318f2130204fc08d0136028417e8165003a027c0248ba3042a2e941138bad139234bc3078cf106d2112c1c384bf090a222455e82f499e310041b58cf085fb2e8c046814d0e02089c5d689c91aba0bf250dc9ed143534de1f38b288383070c0e089d695db2bb43054d33958224ba690c38704b5082e1058ba497eb08345d2497793921dda3eac9811a41026e1a883531ab502360468ba10136021c4bb45a38472) (q (ReplayFast.packedGroup 6 0x30066008bb6980b2ebc6028bb68f7b2e9c3de8bb68b3b16745d845a18b422ec20c6c18d1745063e0c78ba281072ebc0418ba0810f2ebc0438ba2810b2e8c0428ba680ff2e8c03f8ba08397072c5d241cd839a2e92191c3231755170e2e18bb283ff07fc5d245cf8b9e2eca094cbab02522e82097cbab025e2e82098cbb302622e82095cbb302562e822dfc5bf1765049e5d08127174904e65d58139174904f65d5813d174904b65d0812d174904fe5d9813f174904ee5d2813b176504ce5d28bab02662e82450cbb911422eea34fcbaf0d3e2e8a350cbb90d422e8a34dcba30d362ed23a0cbb5177a1d045d9450b9766142c5d7456b8ad62eca2b0cbb30ac22ec22e0c5c1176517162e28bb28b8f171c5d945c98b922eca2dcc5b91765143e5d7850f176514462888bb2826f2ecc5d581371741212e4258bbc909f2ecc5db884f175505065d98bab02822e9209acbb3174204d45d2484d977a2eac4268bb682af055c5d0432186422eaa152c2a5174d054e0a98ba085470a8c5d3433f97562e9c19f8ba086a72ea45d08353176d0d265d48bad06922e9a442c885176d21e643c8bb686832eac5db8341174d0d665db8ba706b22e8243ec87d176d0d1e5d58bb7068e2e821aacbad17420d545d344b7896e2eb225ac4b51759157e5d8855f17651d1e5de874717651cd65d987351769167e2cf8bb08b3316645d8459b8b362ec23b7cbb5177a2e843b78bb298172ef45dc8c0b1769303e5dc8c0f17791dce3b98bb4980f2ed46158bb88eeb1dd45da46a5975e1a945da41ab83562e8a29ec53d175d06ce0d98ba28d272e8c3498bae8d2b2e8c34a8bb88d1f2ed43478ba28d172ed43458bae97ab2ebc5ea8bb48a7314e45d745338a662eba353cbb9176a1a9c5d1469d97721a745d745318a622eba34bcbb50d2e2eba351cbaf176a1a8c5dc46ad833a1d6446b86ac8d571d6428d88d70d5505460a88ba085df0bbc5d440ef975203bc5d0415d82ba2e820a7c14f17411bf65dd86fd176921fe43f8bb68a7f14fc5d745e7975e2e842f38bb28bc72ed45d985e3175d16f62de8bb28bbb2ec45d785dd176517be5d88bb50bde2eba2fecbb5175e17f45d049c9976a326c5db45e5976e2ebc2f28bb28bd32edc5da85e9176518065db8bb50c022e822f5cbb5176617ac5d045ff976e17fc5d045ed976e2e842f68bb292cb25945de48ef91de2ee2255c4ab17591d963b28bb48edb1db45da488191022eda43dc87b176d1da63b48bb4896712cc5d648f191e22ee24b3c967177921de43b8bb693572edc4d58bbc935b2ee45da89ad177926e65dc8bbb13722ed24d3cbbd176a269c5dd49c597722edc4e28bac93872edc5dc89c3176926de5db8bb9136e2eea4d2cbbd177226945dd49bb97722eec4dd8bac93532eb45de89a9177526fe5db8bbb137e2eb24d9cbb7177a26cc5d649b1976e2ef44d88bb4937b2edc5da89bd177527065d68bbb13822ed24dacbad176a27245db4883975a2ed44da8bbc8fb3220c5db46af91ae146c0ce86ae85b3146c46b88690fb1097616c825c820b0b640a38575020903fe2ba814701fd23565d58c071741040616c8575028e040242fc5a510d2252442f4863929223523eec51b10d20a1c3ee45178a36145a289c51b0b4a144a28cc5a50a3114562d2851b0a290bfe17f88690b4a218a432c2ff0b4a2524434886490c30bfc434894910c121665de8859175522be49188ae84af0a1c16c825689db15d428d84ec915b235c45645d58baa2eca60dcbbb177a306c5da432f865e2eaa5fecbb917fa2eba5e2c575178a2eca60fcbb9183e2ef248fc923123d246e491894912352f1e2d28bc690cf0bfc2d2894910cd24764918949123924864a4892092fb25f45de4c2197722ef46118bb4893b2ef45d58bb318422ed2229c923093a114a0e9c1eb03a507460f581d085ab0b6416a42d185fe0b6416842c985922ea2162c2c517510c7618e8baa85970b2c5d442c397520b0c5d542cd859a2eaa167c2cf17550b1e1638ba885a70bfc16c82d285af0bfc16b4945928a2eea49fc93f177524f649e8bba86570cac5d5429d853a2e9a193c32717550c961928baa853f0a7c5d3429985322e9a14dc29b174d09e65d58279174d0a0e1438282863f0c7c5d5428585fe0a1213fc27f175509f613e8baa89370bfc0f5894909350a0614382ff0501234e46b88d2833707ac0cd4199833a066222ac92305b21152246cbbd091a2eaa200c8d7050e067420043ff91ae0a1c24e83fe88932eec2248ba8888b2ea42228bac85832eac1608ba8888f2eec2238bac923324645de4915922a2eea0e7c1cf1749120e5d68483177912b62568bac895312a45d6447d975a11f45de4479975611e45d6447f975a11fc5d54205840a2e924b4c969177908061008ba4840f081c5d244af895e2eb224cc2ff093a252424c4497977a2e9424b8baa891f2ef42478ba489172e942458baa89132eb45d284891779121e5d68487177912165d68ba5090a2eaa240cbad09022e9223dcbad08f62e922e8c5d1176517662ec8bb28bb7176c5d94c29976a2ef45d08bab18522eca274c4e9176113865d884e1175d2f2e5d88bb317962eba26fcbb109be2eba273c4e7176113ae28d857509d513962728bae89c72ec42718bae8a5b14b45d745378a6e2eba4e5c92311ae1d644a488691395) (ReplayFast.packedGroup 6 0x32a26bdcb8b14bd35e61ec87d69aef0abc5384d75936e2fc20bdc63902f535ce33085189ae3089c10c8d6f8e722ed26b6c65d184935ae33387789ad3062c1064d6791ea25126b1c4c50b3135863e78b9e9abf19f434080989ab72fc441f81b49aaf2fc46aac7c90ae935463828d4f98062fc26a6cc25128d351e1268d2e9a831c4c3968c81042134fe389871d0e3e04d42eb4d3782d60e5a697c2c505e934b641e8d509a530e141c582a89a4303d446a4d1b858603bc1794bbd90c623ca5ddcbf117731f1c63d4bb3931a22cc4b14b3b96a22cec3d44baf89e616ba34ec58b098e1a7256bcb5115ad2eae3b58166974b1b3c0ea4ba39166256a53ac0d102c1252649f89470d8e24823f1cb7d14ea0d92167c5d50bae1964608429f853e022c0aa82cf06611a762c585890992342a348c6910d3a184a3f0c8dd12e51d663f187810fc11d5669584c308f22f722d2cbb30eaa2eaa104c9490b4a1d641048ba492e725cc5de420d975e2e8c1068ba4976b2e8c6b68bb4976f35ac5da4bb197462eec5d78bb51ad22eca5d6cbb31776359c5da493797762ef45dc8937175921a65d88bbb176a2e8c6b18bae866b16944348bab12920cd25d4cbb91ac22eb25d3cbb7176a356c5dd4ae79752355c5d645d39762174c5d94a47976e2b9c5d7434d975e0d345d34287850e291a684c2871a4134065d68ba91a6e2ee228dc2870a363402046cbb7175202345da4c7b976e31ec5d54caf974634a45dc484597722e944228bac92ef2edc5d68977176932265d38baf195e2ec2049c093174d27c65d68ba7177627c45d24c739a122ed2423cbb31a9a2eba2bacbb3108e2eda0dacbb719122e9a0a3c1470aea06d45da48dd977a31cc5db419d833a23745d24cf1833a33c45d2449189222e9263ccba718f22ea2671cce3174917ee5d58bad0bf62ea2444c88917512ca65d68b291751027e5d68bbd174e027c5d44d1197522eb45d28d47174d34365d48d55174d341e5d28bb51a0e2ef25d0cba51a822eaa55ecbab157a2e92178cba505e22e8217ecba9175a0bf45d24ccb975a2e946658ba693cb2eb45d289e5174d284e5d78a13174533ce5d68bbb19e62e92651cba51762328c5d0414d974605345d64cf5974634445d34ced97522eb45de8d3f174533ae5da8ba51a1a2eca672cbb11a9e2eca5f4cbb117d22ed246bc86911ae0a1c68d4ce1850e146c0ce8d2e99b30a1c28d81471a5933565d88bb519ea2eba646cc8d175133365dc8ba3199a2eea13bcba9175609dc5d34cd197722eec6728ba898832edc6208bb881172e840458ba6988b2e846228ba2990b2ebc5d98c851761333e5d08ba719da2e92656cbbd11ae2e8c6568ba49823146c60842a197522e9c1508ba099932e845d28cd91765331e5d18d5f174132c60ce8cd499572e8c5d58ba7174233445d24ca197422e946648bb298972e9c5d58ba1199e2e92596cba11756331c5d2492397622ecc5d08b2d174907ae5dc81eb1246312c5d14c9b977232ac5d24c97975a32845d04c8f976233ac5dd4887976e221c5d04c81974232c45d24c43976e310c5dc4c69974607ac6344c7f975a323c5de4c7598ea2e9263bcba1192e2ed25f7cbbd17de2eaa635cc7f1745318e5d18bad18c62ed262ec923177231745da4c5b9746316c5da4c55974206746358ba4986730cc5dc43af875e2ef261acbab186a2e82626cba1189a2e92618cc311769215e42b8bb2987733845d94851976621445de48539756214c5de4bdb97b62eda420cbb310822eda41fcbbd107e2eda48bc917177924464888bba9227244c5dd496d92da2ef2485cbbb12162ef2467c8cf177925ae4b58bbc91a323445de48c9977a23245dc48a7914e2eea473c8e7177122a64548bba913f2ee444f8bba926b24d45dd41f983f22e920fec1fd174907ee0fd8ba4865b0cb45d548cd977223345de419383262e92451cbb911462eea455c8ab177505de0bb8ba282f305e45d1417582ea2e8a0c8c19117452f3e5d18ba511ae2f3a0c3cba3030e2e920d3c1a7174506265d1818917490fa65d383e9174517362e68bb28b97172c5d9450d975e14345d948cb91962ee260ecbbd17762ee45da8c1d175524365de890d177521765d98bab10ba2ef2249cbb9177a2eac5da8493177525c64b88bbc92df25bc5de490f977a243c5dd4495977a12545d248ed91da2ee21f2cbad07ca2e8a1fbcba3175a0fdc5d343eb97720fac5d143ef97460fbc5d643f397460fcc5d343f597720fd45d143fd97722e9c1fe8ba2835b06b45d143f197720fc45d643e797720f9c5d641a983522e8a0d8c1b117450fee5dc8ba307f62eb2601cc03176123a64748bb88f972ee43e58bae854f0a9c5d347c3975e1f0c5d347bf975e1efc5dc47c197721f045d348eb91d62ee23e2cbb70f8a2ee23e3cbb70f8e2eba3dccbb70f722ee23ddcbb70f762eba228cbbb08a22ea2225cba908962eb2226cbbb089a2eb249cc939177512c62588bac8a7714ec5d745358a6a2eba354cbaf17721aa45d14c2b99022eda128cba904a22e9a176c2ed1751095612a8ba88a8315045d747cd974e1f345dc47d78fae2ee2154c2a9174d09365d3824d1751093e5d4824f174d094e1298ba687db2e9c1f68bac87c72eb41f18ba697bb2e9c5ee8bac98472e8c61d8ba087f32ee45d383f917591f265db87c9174d)))) (q (q (ReplayFast.packedGroup 6 0x2a8c00d4a2d954628b2360cb210d81193e590864e95b32c8456c4ae396422b8a515cb2114552c165a88b04808b2d440224af596e62bd2575cb7315d52a065b98a8093df2dcc4f747f397161fca3c9cb8b0f252a365c58a8c8c4f2e2c313440f9716103a57ccb9515f12bce5ca8af295072e545414a7f972a29fa4f9cb9513e502e65ca80b893a72e544e947f396861fca582cb450fe52be65a087f28f532cf43d44af7967e1ea257acb390f512bce59b87a88f272cc43c94af1966a1e4a575cb330f251dfe597877e95d32c9c3bf4a8f964a1dfa360cb0b0d812a3658386c0950b2c243604a83960a1b02327caf90c9d2a0657b864e94ff2bd4327462795e6189a305caf10c1529de575860a93fb2ba4305440f951e103a4f9ca8d081d0e9e54283a693df2a0c1d3438395020e0a4f5ca7f07050d9653b8364817327f405c404593e601124e9c9ef0089006e4f5801a8007274c0014cd7998e03bc6228e10907720ec66b40a3930e028a186c30b061938f640d8e3c926f269449b4e7d934a24f2467c611119d124e4d284929cf726944a14d25907a34926cbcd970bd10a7e0af829e983b269460e4c17934a305a0a3c97f028d388e7118e589c2b385470845fb866e17ea6e6c6551b9936de4dd8db694eb039453a48698bde21a2626c71f1899351e19b8d469ad719f46b54da386d6368a61ac463186931ce38e8c728e231a043884c778d0231da5e6c99f179930261bc8c089cf30f5c5eb4e5d9382399a6e5c5df1b95384e4d48e5c87db26a41f64755867a1d526fdc34b1c2537be1a58dfa9bdb0ce46f64deb867237ba688c3391bd5027e1a4809e935f26e44d74bb193822ec260dc3491a2117c62f88bf0981726b46054843934e306a1a0c3411085346e19d8d1a984326b461049cd867627326b8c22f1ae1359600a8d649863268c618417b805a05ea658c663196139de24283329ceb331c0788c449ce734ac261847b029939c609e800a9cdf06241084e6d8276002a735c5630ba939a636186129ccf392c5d686fd1769399613082949b97392c5f4868f0e761dda467c73d119e372a731cac90ab5398626f86129ba310b46e84e5f84760a5a72ece4f1cb2113463f43ed87da11342238c7f17ba130272dc6d90eb9396669584c1088e053272bc3f7098539562a185889ca71134223836c9ca31d1c3094e4f898634ac1f78c7e9c9b347c4714e4b8ef21dd439a8bb49c93199c33e87769ae715046b981b69c8f2f542a04e458ef21dd4721c73717a9390633386810ef138fe035823d14bd38f626489d91aa6162a71dcd2b09820e1422a836b08010fb62618d2b07da31fa71cc58b1a9214aa71bc4c30982104424d836708a933de2c48cf70b1535164c08d449c6b22dc4714e33898630641c6817c9c6338b407b80f111aa38be62281669c5b05a40b281291889335e41a877f164a2dec5528cd69c5708e40184e298eea1de432886af1c4f183c3ab4e25837a3064694865704f2066a711c47f08f205341b6844d098538863ba87791c3f1cdc5da4ac596f62b1270ec60f0d55386e15888f7106625846b083169c3309941308cdc95532d1c5544e1799de06e26ebc7391bad38460b38e1102d138560418c2f1902002c07781649c27333c6fd8e1181ea3202700ce0d188a059c70081689c1f03d40054e0d81de04ac0b24aef95de182a705c891126538263a085d89c0f0ea4200836909353816609858a9c0703bc700c0f50262002a6ffc5890a92151c4ed4dfd91ea25826fdc16702ca03bc0454df985fa0534222847b1a5537b66f5814d088a37b26fbc763027e17622fdcbdd04f617ea6fac5890b16151c2a484c90996276a6f9c2fd1a0230b26f8c791052d37be6f58ba91a0237b623c8d2a9bd7130c260847f165137a624284c09b930dac1b3847f1b91379e6878c691bcb198c4794de395b6299e5518a669bc308fc52f4ddf84ca0a526eec16902ce02ec08180050289376e023814494bf297c1754d779aee0c5a6ecc7390ee9375e39f86129bab0fc42614dd3885e374615682e699f708ec67d4a7b94f60d926e7c9df159d366e02d8d9a9b9b18443288dcb97be25ec20e891e9a97352c2db4dc988aa12ea569c01d02052afe58c8b1d17162d445698abf0a5213d4279869c94bf0a5c52f8b8b1495371e1e2829494e72dec5394dc5823a273e5bd89ce9b87150c36b4c8b8aba182c6458ac89aef0c641588d769b83343c6dfc17d003f06ec00f8d0e9b7b04ec2eb4dbb8d4e1de26dcc7350c2536d623d8db49b6f130c4228cf3089a0db26dac48106d936ce2c48d0b047e0a5a3fec7fd08420b42526cb7314990b5e20982d68f3f1e7c2774db18ac22002186c107061a175c38989609b5f1e6412d4dad87261e7412e4dab88f211fc1b64331866234c420c82d49b531ff421082d685df0b041778bdd0551369e1088ba50135344e0238d129b4b18dc2774da397ba11fc25d4da183763064317817c9b3f0b0c17c42878f3a0a1a6cec4ef0b4112fe19784bf1a61366e03a80711b331aa40dd4d978bbe365640a88709b271edc1414d9192162ff2606c82d1819363e40d878d1265310e44588e4935726ac6214d8d85ae0bd26c5c5cb00b1362647c892e9b0f323c49e4d858ea6175a6c1c077052e21cc6c0ca4d16e62d326bfcb1d169f2d445a788729afb0bac654ca5f1716) (q (ReplayFast.packedGroup 6 0x25226c4ce75194515a6755859c80a301442b48c2a8be31b746c4456980a23a9c2fc821b043226d42f88ee9180a291c3e387f50fee15a407b80f90e9a020c0b38053009e3bc471b86a5164e3ada778c7051d1538de71b8e071c753bbe41b8bb29ddb23ec4b047e79a3e1fbc3f34eeb82d2059461788d49dd32ee42f84ee78fee166275bceb703753a2e49e89430b3218dc1c788ac8ad317e42b4816885432104523405180a217e410a8e3080a3086c75385f900a2270c10c8bf118821fd43fb82a101ee03e43e28e37042a0fea3e2c7051d150a8610d82190bf201444e18ecd0f8a059212ec7350d31014610d8ea70bf208644da8bf10f56340443387830fbe0a8407b80f101f21d34045816700a2097410a83f684bb38dc382825c854317e410c821b136a2fc43d58ea71a02219c3c187df02d2354415082a71c6d340659f8d0101ee1d340958167009a3b942e2c73b17d21712772c7750b2632ca771c6e51b113b8603f81669aa326f46a84edf91ca35744714edd855e03541734edb911e1bdc4994d4f9a9e2fc276cc89d09ba3b5e5558b5e9d1724f474585989dab24f42cc89470da2248620b89208fcf1f9c1734d759aea353e5ed8c408b47168c67f4c7b8f2e13ba3e2c9c51a9e2fc43e28c4118f61fdc2ce863109de3b4e002800702893b464e28ecd9d9a2fc2767cd751d9b1f142ba4ecb988a05a275fcbed0dd21b745764ebd847a0baa753cebf0bf23a9c75e89b11d931d143ba4ea784323a9a763c509156a2da22b4c5f90ad2291a762c0230042167476282f68ad3020c617853b001615a42ce4ec58ffe3aaa761ccc116d6231a16bc2f705ae33fa760c1351b093afe75385f91d7a26c41138eb09d7b08bc7534ebb8ac60b3a75ccbf1107e291a756c23d052d3a9e2fc89ab13663a9c5f8884b11ba20fc52387971d5a300c2cc80f701e21d342b986110c1e08546228e2f1c42013c3558e331d6f06dc1f7817c9d6b16743628bc702c93ab64d985f91d4e3ab410d8eb09d6718443554eb197d21cf4757c68f0eed3ab610a8ea69d532aa453c4ea79366122469584c1070a17e46518e7513562fc442588dd107e06d45238797080233841b583ad1d4e3aac2ce8ea901f13aae36285729d53344c22a809b0dfe0752753cc030b32344c2b986d301353a9640b8ea3932a21c2750c73d0e6e184a74fc8831c413a765668a589d37113c4a34e9988f222225d1cbe51d2e2fac47c8ba29d2f277c567855a9d2b1f4c28089d49d2738843ba87790e7a18ac3574e9180e6348a747c7790eea1b2c34c4bcb808e2f2a746c32d06661edc42f4e8b9142227c2774e478a16211c328854093d720a44128bea926b1bac36f860a81fb001400480fd0bc204c404081668e9b03dc078800a87e3232c3a689bb12f6391c2e88c7f126a194c1f888f282db08ec0b683cf13d6293c14b4e8990de06e4743ca6716a93946226844706da23345d489bb126e214442b8c33113e1a54350893d1b5b24343094937888e2ea42268c7f126e1a54728485790ae21443c3425d85521e646d6825d089a251a742c4c30982111c1da836c9d070b9417180d5085a275a740c05b02d139fe18c8295149a29b25b2c813047e2d92095c1310256002a730cbe513be2fac481860a9ca3111c226836d119a0fec4dd89370d4239444bd4b378c461372383c707166d391e465874d17bd027e42d809e9b63215434c8b3e9b471cd42af8cb2967f1de459f87769a0305940b485c9191b04c4095859d1797008c0054b958d8632ca5c5c16502d204c40958b7d985e002a5bdc16502d204ac04545c58e76171439a86130c5616625b9c5410f561e5c3ed4b518e7617145a84b67932a203c4468b6590da2bac5a64b5b847200ac14b83bf03792cbe5ad8b2f16ca17442858be90b3e166405d802900152d96597855f0b862f545e58540965f014c0278b2e96b71cec2e3873517d2184c26f8598965f17442af856117aa15043cb84df0f0e2cbc3094b5992fe21d25a3cb470a1e14342858be916b203042af85610b22002c5ea86130f0e00943ca863c96b32fa42eb8b518b321cd47304b478bb2175439a85911c8d1f363e687c10f0d19c63388b45916a238a5a1caef15da2fac1218bec9683167c2eb8b3f8e762fa259ccb390bb2175c287850b0ac6002c5f48b3d89c634d259cc73b0e6a2fa43098b3789be34d259ac5d50abe16445988540966703cc07d800a8f3f00bc3cf4b318d3e1a4c309470b966216742cf84e309c2137c38586c30d8e1744029850d00161e1c0628db09663157c2b085c30b8e2c9c38586131a6a1a4c2708bcb0f0e013c597c7ad0cc92c9e26f869f0a812c962b08bfc964313046808d2a9627282c5a988749623112c64648cf8f0a233a0a3c995028d21a64e08868952f0cf46d14a3d952e28f252dca9714b5286654b8a1895df2c4c5774b0b96262c42580cb1316012b365898acc956b2c4c55a4aab96262aaa4fdcb1313f5285e5898a1695972d1c5654ab3968e2aca51ccb47147127e65a389f894af2d1c52b4a43968e290a3e9cb670fa529de5b38a7686cb2d9c1b249d596ce2752584cb6716c92c1e5b38b5a95632d9c5584aa796ce2a9a51bcb67146d29065b38a4095d32df457449fd96fa27f2001cb7d00052b1e5be8b5895472df45634a3596fa28d2547cb7b151d0e0e55183828037) (ReplayFast.packedGroup 6 0x34963a08b3f1f821dd25d9c7c51f6617d43ec881d9c86335439e8be88f8b01447d985f50fb234941ad8353068e0d6421b84631ef620f45d9881d0e0a1f143ba8d6b131a0f5c38984a715322a745c989791d16258240ec0511a4a0d1c7bd835b06b20d4c7d985f50fb2034440e8fc784322f6a40ec83d103a1dd43bb8be9044e1a3a5d9c0511a4a0d1c7bd883d06b20d4c1ad8fb30bea1f640688c2b19aa20745d94f7b9a4a01440a7835b1f6617d43ec8ee5167e1cd41138bb49ecb13d456e4d259a4a3ecc2fa87d9042e2f6a692cfb30bea1f646928705176608ac7bd80511f6617d43ec80d106ae0d1403a883d0226358a692c22b1eca3dec0288351068a20f42218d249f8b22cc45b82749f871c1459f87750e761cd4309862d0c5624f42cc87fb1da93dee7d987d91ef53f065f485930e76194c2e847c58e0a3a3c3bc87750b321a6401486cd0f893efe6058be90e7a1a343bb4fbd9c421dd43bc873d0d5d3e0611382191f013eee5f28b8317d624247dcc88d1255390e66a8e430ef13a2e47288f5111624f25d9c7050eea1de45ea86cd0d9624f4745879b0b31207621b898108c60f5c2538a9b1af62a645c9871312c62ecc45b81b9103a028c30a8f698432375a6b1c14b0eea1de450387130cce331464a852b0a86358a7b2cfb30fb217d47b24d2581a201441ab834500ea044c0a58a051406281c6bd8c71149a25e44058d2519de3da456e84f51c2e20744528a791f6f08ec1e882969ed301441ab89811f6617d43ec87130e5a1c843938e491ed234f41ed88e49f6b04340848bec8b8b2cfc2e28ee5967e1dd4772865317d13ece028822d045e0d6a7d8c6ff121a24f27d7c92d11c222cc5604fad8d42184a7d5c8f5128539961e38e649f5308441078cad017a1b547d3c42303a93e966da836d031208227d1ce5309793e864e884fb139d324e27a84f319253e7e5b8875c9f1b223440e8f8c98d706dc635819a9f3b35ec4054f9b8cda2d127ccc88f0cee23927cbc49101351f663ec80509f2713d47c94f958e261c843b886671dbd3e4e4598af29f2313cc45a85b712c62b8c5ce4f859f0a29ea7c7c7d510722faa7c6c23f0f253e2e104865104213d662eb820b0422157c7ac4f8980ae0842405c2b110160b9a7b8c8331ee13e1e11f82ea9f0b0abc5f24f4b94ce3d2a7c1c705128d3e063a28eb10ee91fae47b87eb125d3dfe3d882829efb31ec2cc4f758d4a137c7534f239e4633aa7b7c2251ed13c8e2af8bb480a301441158f229bb337645da4f239eea01441128f2300a2085c7b4c5f51ede3da27bdc2251b953de63b187749eef35ec5354f759e46014411589b49ee72a84253418193be06046604f718562202c47b87f28ba7082c108841b0ba53dbe5da86fb1bb13db64058f6b91ee24ba6a8cd5117e1174e10585d303a93da64da85f512ee1de439f8be89ecf22d434246b791f21adc4974ea79bae1dc25a3c8f712c12ce67538272965f2cbc5a38b389b731cec6dc4f65842e3d827b1c6a50ef101c602d8bb700e21de45f4870119aa197432cc6591d6e138c2a04f6199aa1cfc39c8be917aa1de27afc1411b091cce3998a77161d3d7668f88e09eb7082c1088f59883607527abc3bf11c53d5623488fb081d3d4e15783149ea311cc4b14d619aee35843ea4f4798e23d1a7a7c297052a3d3611f8a709e971f3c170828906213d265398a0f02e53d1e5c9831712c20aac47a88009e8b08f411d89d69e87223440e893282df29dc0b789d49e83061c142474f8e9e211a088c107022212441994277892209da79fc8c511ee256a110c221046637e279ec6310b393cee27a84f717d608fc14b8293073a09d279cc23f05253cde3a58751191e184c450893c944b28945674f35892204e41994f338cce06ea2fcc47306310c9624883250bf1123e247849506d93cc612682a885e3238c17885289e5f3a9c13a4f2d852e3cae5268a069e5328f45564f278b5a14a2792c6150c253c8e11680509e43278413a4f1f837a306432b819a9e3b2aac5224f1991223c6275fc4f309ee3afa78dc8b714f53c661e888e497c716dc18a84f3055e2f8a78bc2b111493c560ea809a9e271e6467f4f1183161d3c1084f0f830e002a786c7490e9e184a785c14d09713c260c3809a9e0f26fc782ce591ce63c0e2408e529e0305f400281429dff13142ce4efd9122337647d88f719b93bee22a84b88f0335ec17546e98f061e0443346dd8dd21b743054ef98c5e1aaa6adc9b31ab53bde4df89f09deb0ac418a4ef38f1a2cda774caa915d93b16108841b04153ad653c8a3904913a9e0018a3e9ceb2fec4728beb15562cda680c4f319b517e612682f685e3193446340518bf201441788c2e8fcf25843f38962985f328c0418c2f0e9a32040b242f180a217e473a82f113862f6e5ed8be90d1a1cfc3bb4bdb8ef21dd439c869885e339d476285f900a2328c6c48ee9136a0bc4099848502ca130469580f10e9a0e14045804b080234c4196836b17b60b52178c5f900a239d465182f101e2022c77489b51d4e2fc46808d518f561f7c3c1886685e339d477489b50bf201446c48ec519460bc40b28d51199e04d45e58e3b040e1dd45f8859d0fee3ad2762c5f900a2328c07c82f102ca320409a8bcb1d8a34d2774c5f900a2089c6c44eab883e0b5273ac5f900a208a46c44e3788f6))) (q (ReplayFast.packedGroup 6 0x30943b94475800a0eb407083bf13821d1439f8dd70ec62624612819902ee32d40a683ef036206b45aa8b4d08061de45068a5312f211d403a860502960a5c14a84e7007e042c7a2863d116e222c4704475800e17bc27281010c7a00c44538256832b0a0c1a182211efe12144e084bd077e0cf475581950e261d143b181fd131220ac65a8b551692294c5c98225029a061c201800b059a109447a895b12c222dc23a8a9115261f8c520823b052e0a4402e8fc4832b3dfc24289c1097a0a0c19e8eab0686065455e8f95844a05320cac3ad001604f40c38195041e10046128369071207547c0c6d512813dfe141822d06853dbe5168b549edb204c43a4f2d8ec6083a755c48513763aac785c3fb09793aae1418e71844a0d0a721ca0b16a621ba6a3c89f127d33c61b58369001204e41668f351b260cb25d2c9d514012e86287800a8f6f18cc45642d58cc2066214ec32d1b2639da141c4851ce209de2428133097234ac4d4827717ba0a0c14e809a85070f8c1fb8bdd02661214141829d883e0a7419642838266083c0ce8cf1174201243db816684ef121469589a9137612e4099822104ee0a0c69887f9064e083c04d83ad174a0b54785800903392e961d68485026634c41b482cd080238bc3dbc3350b790a0e13b8485097204cc1d582831efd17ee58f875c864f032475542838012015404d8211083e2e9213bc4851a5626a44dd84b9026631e41968e7707561edc141800500120154025809b0422059c36785bd04123e2c30681d506d2100475b4221890a113c19c8f2d04ee0c9c1968e770f6e31e411084b91a560eac4d48283000a0154025821102ce16f474687831a120bd2110cf2d06720c9c73b8823090a09dc196822112fe21cc5aa8a5304be113c25c83bf052208e417a432785820ce4242844f097234ac0a682ef8452270213bcf2d0672113c242827705822f7425c427784ee0ce42278485065a39dc648827b04f2002c17787870fea351c72142ef84a20bd213bc339089e093c17a8485049e3db400e82ef192217ec012844f05820b14193836d0f0e22a413b42ef86720bbc1964f6d8672113c67f45fb84f60ce415487ab0bf53cb60998339090a113c738cd2b045a270263cc9c11a5512ee5d489bb097509de13b8bdd18f138a63618bd09ac31b142b84c5d8e2e1c6c5774b9d827239c25b8c7d51ac22e7c0338cc2949f019c11e8f2d029527be3ae8b7117f51f163e28a7a924739945d947d992a224a23e2caab09b51ab631486ac8beb0f1c13088b713dd0e9e33588b50e36193c5ce896281470e9c5278e6480a33ecc0288f6f06b617d405189c31f8d1a3611c82fa84bb1dd412e87788b8f1a343bb865b0cba343c62e839511e5028e7d985f50f8a1f642e380a312463a4c69a49239246171c3ec8fb30bea028c3e2859f1a6a3f8457bc7750ef238a43158dd6924701447b78fb30bea171c0518e4b06b61dd410e87628147171c0288f6f06b21f641ad834706a63ecc2fa86d90e0a1bec21b8af71f0226641eb8463107a129c54d8a9d18ae25e47a18f9901461c4c4914af79f6601447b7835b0bea171c37d8be90e76248e1138887976a1dda2e3c0511ede0d643ec835b07ae0d1c1a98fb30bea1f144bf89b1137a118c21c84a715362a744bc8f991246167c69a8543098a3dc47c685c7107a3e5405145c780a23dbc1a38fb3137a26c41ad8353087225fc1ac83d708c6129c2fa87c5124634d42628a9d198a1f642e380771a45171e7d985f50f8a167c2af8563188a2ed43b885c7110d248e0288f6f06b21f644bf8fb3137a0d6c1eb835308720d1c4d88463094e2a744bc8f991f362a6c62b8aa10db23d0c7d78923107a028c3908aed1eda20f46ae88a509ea099457b49239f6601447b7835b0ec221f42fa89230bae3f6e10c8134924701447b7835b044e01447b783471f6626f44d8835b06a610e44bf835907ae118c2538a9b0a863dc42b18c570db23d0c54e8979153231c43ec87c5188a248c4438fdb020e04ac452800d107235da34bcfe50d2e1de23ecc0511ede0d6c7d985f50fb23fa41138f629fd31f640288f6f06b63ecc7f3c70104323f966eb8cd49fc71c843054f6f84563dba7f0c7750ef21b2c5da4fbb9016374c17382af1f753f7e34b8dd69fbb013c0054fdb9f323e6c0e28aec9d5f1cfc7574e6d827e39b27ecc7410ee90716372872503893dbe10b8fb3136a3dba7ebc295052e099411f8bea9fab109c4a34e8b9d16250a7e9c1891ca53a2e4878e8a9fa30abc1884fcf830e2fd2619c695119630ca7e6cc811f9702540b1497d923e25f27e4cd030cb625d27e0c11d04c60c627bdc23f05213bb6277859c885310a453d4e8b829a12f2721cce306d92df627885b6924324f44908946951b020c5be441b883612620e2c8f9038a2a326e6cc81030e082a6b5c195042135a647d88f914f9358e23782611cfd34962348eec97670a5c14a82631e8920ee3498d688f8b20ec3e28fb30bea1f647c048cf9f7e1c147de87791d26183c3168599127a03043fd857290771f147d985f50fb220ec7df48799142251a337c4f30cde14a241dcbb300a20d5c1ad834506a21f1443c8fb30bea1f640688d2510761c144678be8907701d4089814b140e33145268fbd1c42358c30a868307b614ac14b823f003220ea467c8cf0e7a1f7c3bb87831b99) (q (ReplayFast.packedGroup 6 0x1d5c2f54f4b90aa0da40bc838d072a3ff426184bd1fee23cc8008343069e198c4b788170886184c3b987770df617ac0768d051a373a1c17541c180ee01d40e9805b077e06f4145828d00ca01bc0e0836906ce05e41c8838d072a3d2c309863f031e197400580a517ca2a2c53d83df1eee25fc4da89c11106400c21884b91fea126c3b88d1b0bd617dc40b882b0df2278a7fac06f00ca01d444189c1136a400c02d876b200a02ec7404f778eee130c30085eb0bee0d0c1a7811f1d3a20bc40c83151eee3a0a7a5c17f00ea0194037805b0c22066c0278ff50dfa1bec36190050eee130c25e86010bd60d0c1a78457102a341408f8e9d088603b47a58b54a00b26d4441900317553fd65148ff51fee26d442a900302ce05842f585f701a21cb465a86f9102a2d2c5a48bf714fe33da801c343069e3a744168473102e400c7414ff7898612f424d83429feb27043b986cd1281070603b807503a6016c0bf828b051a019403781c094531cdc441877283830efc0de816b038205f4306860f0c2a18d47fa8a291fee18044da87789fef3fdc3b887570256058c0b380d106860d3c74e882d08e6110c17090039eee0c4a7fbc9830bd617dc396875710561be440a877310e621545a58b4918ae2e4c53f8d69125223644ad4a7f8cda13cc45a8a7e9453220c63f8e9f098212f430085f7069e109c37c881501da0bac51481e89feb27043bc87730c0217ac2fb875718fe384c25e8343069e109c08f8e9d105e206407682eb1eee0c520e9c28b00ca01bc03b805b077e0f041eb83cb045e1a9c0dd81bd03a605dc0bc82191b3b06240c38d9c83a3002c0e8818683a701dc02d86a7037a01d40dd806500de3ff47fb836906ce0e341ca817520023fd480181d30316184a801c219030e073400550018d4e26e447987ad0cc6218c3ee8613121a351a7facff508763ff44ce86a70df2205443a8b4b16aa315c3e78219125e375c0c38c810016083c052845717ca29ec47d840d135a125c3bb8313105e17aa7fec6a700a218044e18feb1ada1ddc361870e9fef01dc02d86a7037a05f40128075037601940378ff51fee17ac10c8ffc9fff3dbc43a4ffd8d4e375c0c5818906da100c53d8be501ae15247fd8a41937229027fdc99d0df2205443a85891ff32b645a94ff79fea1a9c0b181071ada267440a887516aa1f3c10c8dd7194204cc3bb882f135a3fc418c4d6d8d4e26e46dd8d6d0eed3fd635385f704323fce753818b17d13fc6232846302653fbe4d68eb118153fb64dc87051b753fae30089c30ef122be4798795115d3fa617582e3125e036420689d69fcb1d2c247820e9f2b0cec5964e0f81de383a7c2c18703f2002c07a81609eff04cc596809b01de03d47874f3b826a083a755cc19037618bc34a86129d3b0ab47c24e85925e39c65318b8e9b3b0db40058403014a275a6cdc5f7134e20747de8c0a9ad71d446b54cd58fe2157474e82be92771b6c30549218bd22e9a473c81910e1217e6b7820a877b0aac13fcb4b1af60b9a110c82d105605020cac485032a111c729844d04420ef449d89a9096a08b409982290312026c10886cf03aa001c06480bd01960cb473b816502c209fc2de80951f4a217c301860d0f0636721dec221032a111c1de814d045a0a0a1dec22904410c9e3fc832687570aac05f80cd05ce20642d04283890a0d0c2604221832a394c22389c105061ce447383ab044208945da43ab890a04cc1a1809b098207541d580c906590886141873f184a27043bc88e70e8a1d8c6eb86150e721c4c11081951ca60ef41cc8447084e12144908f95196a2d245c98b55141a2d2c6bd8a271312038441582250376343c02d816b0296041c087810b013606fc0ea81e919b217bc40c86e305ce0bac11f8f45080e1f9a490c19504420384141873f184a27043bc88e70e8a1d8c41587391bae394c1de8447090a2ea46cd88a111e61eb4490886f16aa2834112814b0376041c29f8cd91e29248640c89210bde1e0c3ee48e7832a394c4e0848511cd2e7645088f28507065472989c1090a0a0c473c3ad031239c4260431f948a3cea141c1951ca627041de844d088e12141088bf50272075437e86d50ee60c7c14143bd867a332a18fc141032a088409980e1020e27047298447090a2edc0a58a0b16a632d45d48845063e0ef4473893c850727042428d07189e0ebc1918e84832b12140ca8cd505062e741084283832a0a0c1a1822101c23dfc24289c1097a0efc19e8eab0e261d1439f8dd70ec626244158cb5184a2d545a48a0d14a62e4c112814d0d36100c7d3805b1f8f06dc31d89469f4f052c14b8295007e042c7a283a1116e258a66ac19505060d0c11080e11efe12144e084bd077e0cf4755800d19aa1d146eb8763131220ac65a861516aa2d245a68a0d14a62e4c4bc8225029a05dc34d8403036e016c048814b052e0a547cd803f021608fc7a28267074222dc730895c99ab0034003819505060d0c11080e11efe12144e084bd077e0cf4755821117ea041c0a08323037e11d44c48cb516962d545a68225144e2fdc5068979029a052c201805b00ba2edc03a8773036e335436c8c2502d620640f485890b1618fc21e85490a8a2f944ef8a7b0c1622dc31188e088eb341c4218fa6832b0a0c1a182211efe12144e084bd067a3aac0ca8475044a3ece0c581b11483) (ReplayFast.packedGroup 6 0x3ddc4178b5516921f3c5c9821b0312394c25e84570912402c1cf8c7ca0170c4c18c8e9d023e0dbc0c48cf306d9402637888171336110c43a8b4b16922d4c6bd8c57197e2e4c58f82eb05c624cc49780d506ee1fbc2068be51706296453d82bf07360e7c4178c7d12121c5435e875d0a4216ba803c3bf00ea074c6528ff715020704146881901da401c6bec99b088635f2803c3bf00ea074c03b8ca51fee0704540828b00ca01bc80281890506394c25e8489131e3f0a802c21b0381400e2638bfe9fc3263c740c21b0911329654081c100ee01d40e9828b00ca01bc02d83bf194a0d0c1a78e81097a3f0c4c7899f133631fc75588a3121a24fa6a4c58b1a9214927e1cf771f7a0dbc22b8b5516921f3c5c9821b091220b418c8313015e3a74001839f13fe258c38e81229f7b086c6da4e8180ea0efc02d80770516074c0e08a81194a055c60c84a9071a3a041b684150436026a740c05b077e01dc03a81d3051607045408ca50952055c7404f7790ea21cc40c882f0bc13a061b58077077e016c0dd8c190c5e3a040e04ebf98b221d2740c38d02fa086c0038da69c673afc3ae4ca59832130c260876f071a115c208816118fe0db4083898f08fe20b4545c319194a21ca540c1c100ee01d40e9828d00ca01bc02d83bf00a20d6c26184c1082234442f68a81183206ec3b7862f071a05846da836d08fe3b4c7194a81877e130c213805b02fe3fdc7fe836f071a11340de86f1104203b433382eb14c2299456c85890b1633dc6fa85490a3e1c645f28a8115160e7c45c83de9a2301dc03a84c10986016c74081670ede3ff41d98201009e0e3478f476f983206ec317838d0bf300940be41c180ee01d40e9828b051a016c1df81c1183206ec31786a7078e0f4480285f90c020d6c74080251c6517e602d807700ea30640dd90050d4e18bc3b7834f1a2233b417e85f91c6617ac0128ed302c11dbe03b805b00ea30640dd90050d4e0194037876f0bd617dc40c8fe116962d546bd87cf1eee400c7de4f778bee20647bb8fbd8506346e74e8e828edf01dc8028bb50d4e18bc03a806500de3ef47e1876f16962d541a18d7b0f9e3a744168d1b062a0c4c800810708ae35bc108500580ee1a9c03a806500de25fc4da876d1382220c2fc88170ede0d0c64b8efb9d3a3bc23b7c5f900ea0194037805b1d02059c01288d5025632048008ca5196917e603b807500b60d3c7008e8102ce335c65a882b01ea041c5aa88d50f9e17e20e0c07700ea074c145828d00b60efc0e0868f0d4e0f1c1e8876f12fe26d43b689c111063bec1a78e8102ce03d40778fdc9df701d4032806f102e401477d8343192e3a74416847316aa1f3c1894efb80ea016c0b3804f03360dac1b383b31df5401603a805b200a04cc1a18166a00b01940378e9d105a3bc4436476f80ee1a6c0d58bb50d4e1a3c03a805b1fee1dbc14190050c020d6c260820102cd401603780651d3a01dc6b7869b176a1a9c03a90050eea3ef437e8fc3102e3bc2802ce9d0bd617dc417881910de3bc65a58d7b1d051dbe03a80771fee0194037805b1de21dbc7de85eb0bee20647f08b550f9e400e8008343090e1302800ce9d023e20bc18a4fe190ea34144ca8e238686388a7decfbd0dfa205c4ca844310ea3a1c8014ef18c020d6c26081670766013c78f476f80ee01d4032806f1eee3f0c5a58d7b0ede2fa43ba8fe10d9a3bc4800842720053bc640b893d0b321e6c778500380ea019403782eb05c6034474e83431d011dbe40c9001084e1dba800c4c31d063a741a14d1b9cba372c40b8d1a9f87262443a8cb51032205c7e14f778bd63ddc7438cb49fef0d3c261844b1ff93dde2fb8ff710320d0c7118d1b88861dba0e0c07700ea074c146806500de016c1df81bd038205d40bb8d1b1ffa0d0c1ad834f1cd217ac2fb882f103203b44378b4b1af60bac1728427087a12f474e8c7f1eee36d2734c7791cd21dda7fbc82d08e617ac2fb811f10323fda7fec4c3098210441d9836c9a3701dc03a81d300b60efc0de81c1004a05dc0ba817f05160a34032806f136a27044418855078e0f4468d90031d0217ac2fb872d196a205437c8b4b16922fdc62b8a7f19ee077c6a24d1b831606246da8dd70c260db40e78403041e29ec0838133026a08845f28cb516aa1f3c18a82af069e1d5e59484b8838301dc03a81d300b60efc0de828d00ca01bc0e0818b030e320400580a517ca1d5c1b78179071a375c30981cd041e12242428ffd136a270442a84af105a0f1c0b3816114f617dc06880ef085a3a944108d1a9ffb130c3b9877706b60d3c6128be90bd620ac40c8443130603b468d886c8eaf061c005818903160efc6da836d0396083c6eb87450c761d5c42a8ff591e636763d688628eaf0f1c1e88d9c838301dc03a81d300b60efc0de828b051a1d5c0e0836f06e20f4442a8ff50ef21ddc31a8e698cba39a27fac8550c0217ac2fb8ff508ae31fc1d9882b06da11e4208811f09860c641a78c7110322d244374ff589820d0c1a78f4b905e20644378b4b1af61dbe07682ea8eaf01dc03a81d300b60efc0de828b051a0e641cd83c710aa3d2c1b68ff5088e2ca4208817d098218d43ab834306b61dbc40b811f105e3fde4378ca506313fd625e8c7f0eae05f27bbc82d0bd617dc08f881919de329443747578c1a183c31a87730ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x1782619c97f04361d7409a812703121c4c38e8c1903762fd442d862f1d6607520c6c8c3061e02e44bf81c100ee01d40e9828b051a019402d83bf01a2063425c8c3301f203d40778a9500163444333900f0375344637784b908ae25fc7de8d1110ea2d545a987cf163e086c3ae84890e361c5c4168319062602bc56c8e049a230da425c845712fe20544d4882d093621cc0c38b5518321f3c1c88313194b0aac17a4c3391860c3c05c897f0382074c145807500ca01bc7e14a8190320b924f9c97f1376216c40b882d07e20b9417583711d39063606884270ede24147bb8b4b1af60bac40c88170e9a06347294905920a2ca2461c30f0172070403b807503a60a34032806f00b60efc1a188c3200a25b67ca848501de3dfc25c8f850edd241607a80ef0ede063400548c392fe230c4398b4b1af624142f09009126f086c0ca49058686206407682eb084e110c10d827691870d0c4bf805b104624142f0813711860582482d009105626a2461c15101a20d0c40c8875169635ec17282ab043639da187c1c100ea074c02d830f068615560b3821b02650c3e0e0807700ea074c187834f0436335a187c0b912fe074c146806500de0c3c4d4885b102e0f1c1e88efb10e90fc61cd839f19de0c4c63e900b12c50c3e0e080b912fe20b44398b53163e2d245c98b550f9e2d2c6bd81d305160a3403a806500de01dc02d83f113760f1c33e83d11d3a0c4c22b830f0dbe1c5c3ae43f190e62d2c62b8d7b00b61bc440b8443201224bc6d08edd05c61034784430f905a25fc4dd83c707a23a7477883131d060c542398469100e20640838cc102c62e143bf874d120e22cc0c3895b0e26084205cc1c100ea074c145828d00ca01bc02d83bf150232946888343069e0fc437886eb0dbe02e44c7882d10e624dc5a482af055a0ac45c98be517da2e0c57689070e36256c1cf88bf03c60784744881317d502e60e983bf00ee01d402d806f00ca0a3414581c1150232946888343069e230c7f083f10de21b7c74083bf084e394c1cc8c3307a2267c74e8ef1126e20a441289eb114a2b345f28b8114f2155406a8905038e0b8452e80b9061e27ca49bcfd310e50fc67f088c300ea074c1df8ca51a220d3c1a18a81038201dc146805b1f5225b4411882d07e212f42138937102e266c43a8b4b1af60bac068821b19410fc61a784a918fe120c098816301a20fc440b8d7c87e331fc45183f1128d25b67d48fe11186329454081c100ee01d40e9805b077e4054439898f133630cc25e8c7f0906228c098893f128e058c4b683f1991e164c1f84131826a04ac09881751e3d30ce49b8e5110a230cc64744e990ae1724274859ca02b01d47f081c100b601dc03780650516074c65283bf1a220d0c461834f051a3f4c15782ad1e11404e64789469e13000c4ff8be516aa1f3c7848a7b07360c6410d81229e132d2c513836f06ea0dc47849011843604d2784c16301a21d340f481bf043636d47844fd396aa1f3c5a58d7b06260c5422b8107097a058c21380d105c13ea6461807503a60efc6528d11069e0d0c54081c100ee0a2c146806500de016c1e3867d07a2267c74e8ef11f5221cc5a58b5516a635ec3e78b1f1d060c4c18a875d102e115c08381ef0e263db625e8fd304213bc64098ef11ed93ea64128829105a3a744cf89eb114a2f9453c80d5085a0b845328b1f0eba086c389813509123ea46504fe180ea074c1df8ca51a220d3c1a18a8103820a2c146806500de206437780ed1b423f845a58875133e2a040e0807503a60efc6528d11069e20640378065051a0d0c37780ed051636847f08b4b10ea266c4168823118601dc49b8e819d0212f27f0c8191af62fdc172858b055e13245f289ea9b4303b440c886f16962d346bd8bf705ca0bac2c582af056210f4264851f17ca3a746d08bea918701d40e983bf194a34441a7834315020704145828d00ca01bc41788c310321bbc0768f4b1a0a10f45a58b4d1af62fdc1728df51d3a13d46d0c39f15e9230e461845703a601d41df8ca51a220d0c540882f03820a2c6d08107063231c45a48fe110e536860e983bf194a344446184a900ea2a040378065051a07041a7900900ee016c0b180f70e9a03c46d0900f8436061a6d0c3bf183206ec317817d06d20e544a38c8f0dfe19440ea821b04152a561b383b31b41230e0378065051a0704540807503a60efc6528d11069e40241a1807700b612f42138e531e96230c0b1876f031a1d32461c10700de019414681c1150201d40e983bf194a34441a79009097a394c1cc8427068620bc145900f10e621bc4c7899f100e204c80882af152a2f9418c8b6917d629b453784f515c6230a808c31514d629b45378d7b15c60b8406a8be516d22fac27a88c395ea16dc32488c2952b01bc032828d03822a0403a81d3077e3294688834f201212f4729898f07320d0c15782ad17ca2a5410d8476a01f0e640e98075077e32946888343150220bc1a781c100ee0a2c032806f00b62d545a487cf197e0c6418a82af055a0ac474e83d104362f9454a839908ee062438e8eab0b6a1ac474b500d8a86033a805c0af0e3e000c4ff8122a00f3a7417182e5085e03644eb4fa386ee0dc44994ca5877e01d40e98077194a3fdc54081c105160a34032806f200e17848048e232016263c10d818909123e8a805c3bf1fee) (q (ReplayFast.packedGroup 6 0x3edc6605057902a1622395c8b50e56258a82ac8b7073a238a829cdb90ee1204e409886ca0a3098c1308a7117ca2fb453c8a5907a20af47a78813149a2d34436504f8e0a270474d504d8ac21662825c36702f231a2824c4c90b05411e1fd81bca08b0ed46ce4e278c1a389a821c87117132e240a5504190e23fe42c5503f8f5e146281ecfc5173540ee4f48a6e9e5f13dc27a8f2ea07313142d05037935a3efa81ac7830f0a1f72633cc6710e101f64e789f500f90cbe3c4877e85db0bb419787ab05b1064638081908def2fa469a419197d21da40c846e58dca1bdc577503387920f4c53d5031971e3f16636886a9dd3203c751cd45171e31b47514deb8efe23ec6604b37911e3ba459b4dbf8e5213cc6434da990aa37aa699cedb1a6536964ca8cd28ae7097c154402f8e0a27042278573005d20762f7881c8ab327544ef8ac90ab2182a631ca4d12f20a547e288e08123138c048854083232ca422584b318c606446df45598ab20712588c6a51426150428687da952f149c29488ad8c3213722e3c6a30bde21541fd877917d21bec2e3439386720b0417942c5951e29c4519902a805f0b141c9802e8f3b0ce41fb824d1b5612e2210c34916210e4e38289c11d36250c210836d072622ac4548cff067236a400380cd0b3e168427785ee8ae73a6c4a1802f1b52001c066859f0b4217bc3cd8da4805f270438289431d360be417d8349050e001c01785a11a6a1b443fd8572858b0ce416282f8897710c42208a7a858b0b1416183671b560ce41b58705138212ec67f8e9b152e1e7414388ad005e183c2d08d350ae715cc2ef502f885610d453d4f6b90063daa731ce951cc540b6401886aa0570a541498373049540a64078874a04f30ec5fe4ce788920db25a7cb4f153d2f063d3804319cd1c2e5768aef15522fb45b484dd09fa1e345e0452f8bba1744385852f0b391c2e2ee85d70ba2167c385850b191d4096415872d0b6d189631280171091408e1eb83d50d4d3e1e4098f86a0431d143b94d0189ea340280fc0f70be62cf280ec9970cd61d723eccb75171e1f6446f4e8591f610bc7428dd284af001c12b8ba1820200c22b7c5d70bb215bc5d0501b9e1a175c2ec856b0a16184a80ccf0d202f08140bc8d0e993b242464e9000a02b1bb4410858aa01f02540c6500b834e18f2325c13b0ada073436b820f08f624722e6c7630eed172e45a864b12c510ce2e585cd201510a62198428a017082c1d9820ea0132bb455484daa00f2bbc5c1500586b6059a800cedd1ba207223c0c2390f013fa610d835b03193f8626d855d158a2a927eecb5f1de12896512855c9fa707247e1c4db154e287a7dec44312653ea61318290987f19cc3348d69187e30e4784cac716c53bf669c82f099bf019466f478b913a2bbc3c6878b0a8a160a77dc12b02c53bc667d8ed197ce226a741c0d102c53a0653d8f4517ca03ac175440586a6101220ccd2b09860ea420c4e51847e207c172455588e2155220cc419093538ce265852a9c0b0e440be47b78f6e0bd266ac0b719a90dd61ba8848870f0e1c1c482f519fe24fc05f8da88f6f24fc4a183930f3a1eda6f2c821088635f24f9c1bf13e51a061ad86670d0219f404a85ff02d2059c6e1c1bd037602ec0128fdc968b2d1430543dd91f635a43f184c7151214ac05683dc960b2244472483190121dfc47b854710622c126d0c8330fa935f64ec892f1dfa24ca688c98b16322c5c62b8b930be224cc6ae89629503208c41e8a8098671bb43ae4a818bda2fc240dc4c90a55202640d88090efd27ce47a8dc280c7018c66f495f87f6130c68781bd00923ff41d9819b071e3792461c3fb098104c61ad81308b63047c6bb455588d629ea0e9c21b05f907061a881318bda3b4205cc351136633b2056c3bf00b601dc037806500ea0a340e981c1017225fc0988051137e0d6c4d989c50dda0f1c33e83d105161d7458c8b1d162e289c6bd8bf718ae2b845c988c30aaa17b44f98a81015a23ec49688d912be115c23584b9120a3e52056ca7314f2283c5f6854901ae1614263851f02e616c405681e89503109c25c821b090927ce41089f3085e29e45f6854901b216224f9c8211fd1155603a805b0aa9230e028839b07e210162f68e0087e320f46928a7917da045c2a485b487372084803428b8e3e1c742f6818d826a059a098c0b912fe07040e9828b051a01d4032806f061e230c098834f1eee2d2c5aa8b491af6315c3e78b93031a26a442d8817078e0f448038e9d0bc20b8c4179001085e0c4c23b8365152506364bf882d07e206341e88e9d06260c542348a7917da045c0538a810bc106364bf882d07e226ec4f98817031a0b8c189831506e2101405389d6831b3a743788fa28263230c05c897f038201d40e9828b00de016c0c68161020e34444398a8b16aa2d245a987cf197e2c7c18a81311376216c23981350e3a16d42db80b70a4238ca098c8c30516344402d807700ea074c0c68161020e070405c897f10e62d543e7831515160e6c1df8131061e0194037867d07a23a746194d11877e016c03b80750516074c0e080b912fe230c0c6816102620c3c146806500de20b441789a910b617841e3867d07a2205461988751d0e401a098c10708ae2a2c416882f18fe120c0984c3392fe12e4222844f16521bc46198b1d18da21cc43a882f102a) (ReplayFast.packedGroup 6 0x25ac6c3432b8f620cac486890b04620cac48789a511e630f46578f83046a1ec2195c231134a351c4798c3d127d08c63d889a511d20cac4798919195e08d44d287b111d20cac4798919195e269411889398bee3efa48cc9a511d20cac4878c4f121e1ec44d2893d1e6e088c382432b934a232c647832b1f62251c49e890f183d23a647487b1134a24e448c8c829273269449c87b11cfa2466486890b8d3208d46af47b1934a24643d8890b065624fc2238e531752120c49c88f29fcb20bc27987190b6d24e664789390ca2313a3d8c7b11a8f26947d886990452357a3d8c7b117f9320e4a08c4f0ca2323a3d8c91900a226943d888f3175240d4487844708fa351c4ba87ab0f0d24664d288cd1196394c80947b1934a0fe447988cb0f9a323c195c90b12790c963d882a884f709341b3836908960d2415487b105b20a143c180091b1901ce13d807300ea017c034805b06560c940df822b07ee36d46aa887d0c1e073c36486d306da0e640c481bb18321a9c0b5817d005a009484080e31232051c40a86f910ea2d2c51381e9084e41ea48cc6b11382210c60d84bd131220b440c842710e62d2c5a68a271af625e40f482e705d61bd41588e9d048b0dcc122487d97422ed430981bd037605dc0c481d103960db22ddc1bd0ee218d4364870e864b01cc03a832510fa01cc02d85bb037921f613d908306561d8c039868f0d4e2ed47f28189030e06c41b6887d045641f44ca8919105a21cc5a58d7b17ee315c843876d1906415e2a1855f01c61be482b5087932a09ec039807500be01a46e58c1b01c61be440a84431dba38f449982eb17ca0dfc51d82489233220c48c8d06a10b0bb4154508380e601d41158d55936a0fdc6da85db86ae13022ddc05b00e62e843b185bb184a176c3b9822b1381176e03987630bb516ee03987630b76176e0d58fe48b77016c0398ba102d60cac13d876300ea017c03481bb0312061c1b685db0c2616ec3b886c5190730442e845bb8d62100c3b185df0bd21be407188151aaa083c2dd90830d8e1dac6818983105a365c5a58a271af608ac60d84431dba320c0f450838bbe17a440a86f90ee625fc36b88f5082e24644168d971696315c497843b20f7110c1a484b88bb71d8c0bb8e6d20f50cae3b1807300b6176c5d0832b176a184c0dd81bd02ee06240c38e6d06da002c0e5907b9aaa083a195c05b00e6176c83d827b0ec6183c19581bf039e1b24369836d031230640dd816b02fa1a9c016802b004a1eac84086f901c6051c84185bf10fa0842841c775104608ac4da8e9f10e621845a587f9144e2b9c22181e8a103177c2cd432b8ec60cac7f2cbf510fb08ac6da432b8c1e016c03985db03120db419581bd02fa01cc02d81bd00561d8c6aa820f0b7e21f42e64d55845611ea43ec073030e062413d87ab00ea016c14282a910fa08ac42a8fe511050cae02d80730bb62e840c385b900ea09ec3b186a706561b1436387670ed232cc1008cad0f5635547f2c8610f060b622dcc7b50a2d0cae03986a703120db483d876321021b5c2dc85c90eea3f94107832b08f5420603987630d4e09ec3fa841d1232083c2df8775065626d483fc7ab10c141ee03985db20f606241b6822b20fb2704679507b80e608ac613c7631b6a39742df82109743062c34781ba8bb701cc03a83248657271c43b427b8ec601cc03a805b028209ec2488f110422083c0c4818706da2af40e7800b176a184c0bb81bd064b08ac1fb427b82821d8c13d8ba1042109ee039807502821d8c02d818b030e09ec19286a71822176c411884f10ba26246138763028201cc02d80750316061c13d832507e641ec00582530656304465985df0bb6213c5da820f0daa1db43b385a503562fdc83e822b1bd941f60718101103200c4262879b0b161be449e507b80e6016c03a87630316061c13d8325176a05040e6820f174308ac242432b98220cac2ed432587e605040de8f0f072205e460886130bb60734195820e84f701cc0c5807507e6016c13d81bd1e1e05e42b6861284f7150c0398187031601d41f981410ec6016c3538bb5035615b42af86d10da61b14005820f04a6121424b8c11131a0cac2ec876d0bd22e8419b82a904f60b643ca893d064a03447fd4ba180b62f0c40c80e516962fdc2c384c517410cae195832105513c3e0de81bb02ea3c3a5dcc21b1771154e5f68553114941e63bf88b719813eb615f8a5b0efd03fe002800901fd357e34a8fac83d71a9c612863503d51e763a0877680ab199c6af81bb05520154176c7b10509094619e83f705520934128879d1b560bb283bcab517ca132c293852b0cda142283ac21b136938961b3838d1c4941ce2ef8770a0e32e2465a506f932a21d2589cb1302952f1606f806702951cee2f1873b0a162dcc46b8bc4977326d45dc506d8a7e1dda829c5e320a541ae5058b531969419e4bf89b5105621c27eac5870b12187c26d4927899208fc40f8af10b160bac44586d9124e3f527b2c0751ec92ee64e48bb920cd41a631184daa0cf0d145f84ecf8bd23b3a832c3bf17651fa64da83571cad16165668aef0dea131c2c585850fd215727aec5e91aad0916122837f1eb9418e33c852aa0c32f9452c505f8df220844974de58df237923dbc351089e2fc43fc87f50f6d417621e82eaa0b7188c30c88dea0b30994538877f00ce))) (q (ReplayFast.packedGroup 6 0x227e028881713821712190c321042a01fa2e9c5e10642013402380490b86174a409c321045201fa3e5c05119ca0844244886109090c863e583210ac608a462247cb8642158c028808b0b8602442f087cb0eb236c23e5c3210ac6089c62243218e9a016c2e1882301221784028859f0db2204c3e580891846227c3808be90e0a2ed40b2863f166a2cfc4f18b951fde300c1908b509807014443087831dd92e564e3896916a3086478849e380a217841a783431b62220c40b844313c6325c6c08e64913f024402885e10e9a167c36c88230f622d4433e889f196608bc0f58f3d1e19227e02887b1104621cc5a68cc509e23bfc29347cb902617843a6859f00b6208c3e587b1012219fc02886d90bc22d423d8c051133e266c4c789a30f62227c42b4b5190e62d345a98cc5163e14a43ae84f10e2632ca3e5c5e101221d342cf87010e9a1f2c63d859c966b17844bf8b3e902717843a68c8c8f97008c2ce4747808e013465945c38e8e170c2af860f0bc21f2c023804d1b4632cc10f8f0c8f971d1c2af86110bc21d342cf822917d11d1e2e1855f0c2202442f08089188a01fc09580f10b722e542cf45c38abe183c30880910bc2170c07b87cb0b86204c3a380f7025603c43a6855f0122178411780510c1e38bc1a188610f0613bc2cc86c30d92086c6e6474781ee04ac3a6855f0c1e184404885e10e8e32cc02b8b35045e3adc35581eb0912084259ac74d01ee04ac2af85e10e8e32cc02b861117d23b9474f896904320842597c051133a2684423c89f0461204e2e182290c1e1784048855f01ee18443e5cbe91ef91ab6439852513d22d4a2e1c55f0c2217842cf8be920223b0a2e0cb57113516961ed8c6510d9165e5778b5f15da295c47d88f7057e21b45a58d7b18ae0b8c499837f113514ee1b5834f16520b1c179452f925e317c4ad450b84c629c44ef88fd0c15137e42d8c7f1a05024629784df012217842858229165d14d67c38e871025142e0a9850a8a5f178429780f70e9a04ac04181668a5f17845c5452d81ce38fa285c4df0bc22a3429a8e6a89bf178426f812b0b9203dc271859c89bf178428587970f96137c296852f0b3a158c54681628a5f02442f0874d0b26020c72385410d5a2fa2296c0910a16137c3cb85e10b32300c2af80c1151a15041148bd48a171eac04885e100a21e1c2b084df1966142c3a680830a5a059c1aa87db0a5e08a45a8452f8d86165c34885408a5b089c048450b8f561e1c2b085e10b3a138c29d8d8689bf178429a850f0a5a14c43a685a4812314bc26f8c8509be02442af85e10e9a143c659860f1e1a086c6d144df8a5e024404a85e11662170c26f86130a1617042c88b350e9e211c10d8b508b8714bc04a85e10a82143c3a68d348a5f02542f0852f166217043a685970a1e15022e0c0910bc23f2a2d2c59d0b821502297c0910bc2157c37d86c30d92175c659850f0e9a167427184e10016169429780ce8123178409580f709c6170c0488eb51661170e09584e301ee17842e1859c9df721b45a58b5518ae1f3c7a18d769d8717840b1452f8b3a1384028852f1966215c3fc87b58f6a218275ac55f0b3939f660c8f1f076e0aa26f3c33f18d3308c0b04c1f84ca0984462496f844607aa460c6dd0c1619cc3ae45b18232098c545449b91f2182c67d8d27118233020f5cc1f03d50eee068810702c507ae208835b069e07ac40b8819043617dc6f343b39f5625820f5c21b03d610441a183fb0d4e379c0af85eb03760ecc33183bb184a394c3b984bd12de126c713836918d10ece208834303d60d541ad85b11bce17ac6828b550f9e2d2c5fb8d7b07f61a9c0af81bb037a17dc479903511461e5431d87870f420d0c1ad882f023e0d541a780ed1cfa184c6128c6914520ecc70b8427097939f631f865d0d3a1b643b94de78d4e0fec6b687790eee1c0c612865b1b82378e45188f28b631a9c1fd80950bfa35b40dd41eb8b6207ac10d83fb0d5202540dd895f115e198c1dd819b009e00240028411069e17f42e3810302c522be479863b115d36ce3f882af0ab5361e2f08efa83d7086c0f54d478376057c3bb41eb8d4e16c420883fb1a8e07ac4578dc1077631a66e08c6902fa00140cd41eb87f616c43538d4708220d3c221835b06aa0d0c30a81eb0ee61de438985eb0bee047c4178d051e9603b437c8b49047e32fc6a54d478c1a22bc3318dc098d306f46878c6902be183473445b187f60d9c2d884bd071e0e3410d86a71bcd257e1fd86a9012a06f22d8c36706d210441a1849b0b62057c10d83fb0d4e1de43bb873d0d86412c30945b188220d0c22b835b06aa0d3c1fd821b0d4e06ec0de8179072a110c73488f30bd617f42fb87ad0fba3d2c6828789047a2d543e785b088230fec2088c1f12bd26961cf829492bf230c261838d134a257a641c817102a03e417c48c191822b02208c411183f086c42a44118822269610d86a68823230c6d583fb0986104463f849b076a3ff44af88f30c7637024b5c2eb1bc6162a49ec26104ca3b0a1bec89d15de2d7a00bc01706fa1e4475a491984d236ca485c60b198208ec7a548e99692341236dc6db0a8a162241ac547106a16d2183c307060a16d2109c51900a6015c10945b1905e16c2195c5e70bae041c6bb8825105227ac3bf8acd198215741308fd084632694118832b1196) (q (ReplayFast.packedGroup 6 0x245c40981cd041e1b3436189448c5b1c7433386950356082440980f90dde18b44c7882b0cfd18b61a98f07136e126469789488b9307043e0871d06ce0da42ec8c810de226142e4800b1e1e061c3338f8b10261d7407c8b1d18da18b44b6c82b1b291f062ec8c810f82172478747c18bb232044b687c1183125b66af874b035625d20e0c5d9190207043a9896d12eb0844117848892db176464087c0922f357c488c61310cb05e40de41c18bb232040e083b187621f060c385c9001507062ec8c8106d20d9c1b787c100163c3c01981870cce357c3548c190d621d240b58dcd042206fc40980d1045e015c377809f03820d3c2b08485131e20b440a887316962d545a98a2717ee1f3c58f81e90b12162c3ae8431098e1c6c3058c13198202c467748139f2a058424c834e8f83176464085c981de17240b045d98b9217623a1c753091e39bc348c48f06da105410745d981ea18b42ec8f9502c204d4417822f0ac237e459486f11336216c0c4871d0376199c33fcd7f0eb9081e4ba820717bd18b61a9822f0bc327146fc45d981ea17240b0822f097236d410085d582ea30622e9c02b19fd1726117834e88c336bc17b409f9802027c1dcc21903d50ec660c81bb0d4205f204fc3b1013e03bc00583fd18460d2c0c3876f03761a9c477822f1859027e1d88c230696027c6408160813f0ee410c809e87730ec42e483fd18460d2c0b08107025632044b781eb0d4e06ec027800b018e2644230872d105a1f043e6886510e63d1c5a443b18b920ff4611834b000a03d412783250552097c14283b907620edc2e9882d003e058447786a7020e13044c784631515174e61183fd0696093c3e680f5003e3aac477891705ee1fe44ba45c987fa174c10c85c88ba7308c1a58f9501de03d40058279030e0aa460c81bb0c5e38122e4c3fd18460d2c208896c8b87061c0c48b29097236d412690848ac310446db430f93721a9c47981bd114622840be428190221d0a12ec25d175a1bf434c41c39376070c1878e530502204c71b4281838626ec49f81c305020c3e40984808503244c5d487fb122226ec4098785026a30b41aa90350bce1d3c3488bbc8387228c4098db4837320b481e8f5081fb3d1468d40918476417202bc04d0436070c2b080f7025603c43a6804d050202442f080570e9203f433f8c450b9103f6028804d0bc20a042b0874d01e203dc09580570ea6263c78686150e921c4c07e80f901a202441148c451b12061c1a187b1105a21cc5a58b5516922d345a98d7b14a62e4c6628979163e1d7436f81e30a6a1f9c234846f0b220c3c4718e4d1166201c0dc45918de23edc2948cc116c224d4310864d1799158602685e10ac2164411480891941164e33e867f03d5164610d804c8ac301340958d8704520a0404885e1188a01fc75d41c3845e013614085e1009a15840e18163188a158c5a041c3844e070a2b0cfdb0385157e412902c838701442f081c30aad156644e824b066328f45b0404d809a1d3407b812b01e20a042f08b50838702443ac80fc809b178414080f70256157c078874d0ba6155c5978b35009a0cc438285c31382070c8268db90c562cfa198c34308e6014441680fd01f21d3401980d10886205c64b8b4b169235ec62b8b931dba202c1758edb0e5615620e1c5e101ee04ac59787050b8627046dc8b3f0c5618b476a404d8bc20a043a680f7025603c459a8b2f0aae157c2e9805101f202447708167009a012c2ea85d90ac216442c98db9066220b40e189c11daa18b459f40fd8bc2278c1aa8b7b10ae03f43a64c7b85ae31963c1878505b1015e02b85d893c708bc4f14b7b8bc203e41a58b7a98bf04dc19f8166980722347a1892b0d6a24225cac9a70e0a1dd24f1c2810bc2278c07b874d01e204ac5a8c219166b37dc3b1805780ae3d624f1c5e113c63f6c0b149e38bc20a945bd47358d063b7a2afc55f0e6a175a44fc32505b11ace35986bb125d0a063d5828090af0d545bd47cb869e38020e1c0510886205c4368b4b16922d346bd8b9312f23b740e145579b62215439a86fb0ee9070e0e1844300a2205c62b8ee308e61a0c3958edb15da2bbc56590330aae3dc476f41c38886070c1568f548b871c144e087748a1313a428485118c8e19344b144e98086010418c4321869e0592140c281045e0c8427481350b8617843b1816301e23d6c140832109d2178409a81630e9a089c0c3428189d204d419085e100a2328c0b183430e9a0a043b18b2f1dca21842578f8919c90a062f0832109d204d40b1874d19460d0c4f185c3012208a40c387b10a220f940a682811b163b12288c187183206ec31786ab1e1a14443e547b187f63aaa2e4c67d0cfe0fec0c38eaa89d3086c27445c586320c5c1328f1689d30c8410c89e300a2215c2e187b1104617842e281691b0e058c1a78343020e17242cf86d917d21c1431f8443102e27b427445c5864208644f1805110ae170c3d888230bc2034407b874d01f204ac0198167113e0d0c4368b4b169235ec62b8b93165e2184239872b0fca17144e0844305d63b6c76e8559847a1562597c74111063b924f1c5e106aa05a43a680fd01f1215e10c85c30bc236c410c8813843e07aa3d8c0510f62174c4c8881310ad174e4bf85e100a236c44ca89890e0a3f62190c3210ba5204e0288991165d174e40987630ba5) (ReplayFast.packedGroup 6 0x40d43d687dd0f121e6467f82f7139a0aac163882f0c5a0bfc22987451a060dbc22b84a71f820c4c1e083b08487208c415848d06650136121822f0099157e7888753041e032c6c283eb8b7232ca026c09f0152016c04a8c4500fe090c07782c907d6157c33280a50d4e26bc32e879d087621cc2318b5516921f3c5508b93094e0f041e58cc114f229ec5678b1516d6295c026867f11f223dc15e855d0ab60c4c13286948cff25844ae86b90c92307c39785ab063119961f5842b08b208bc35389af0cba21cc5a58b4918ae2e4c33f879d1a4a23ec389895d0ee222c436c892f102a2fa40c586650f5e14523cec9ad0e8a1dda33fc6a700ae173440a86f917e626b22afc21904870d3c2088cd6809b157c5a68cc5169232fc5aa87cf1696315c5fb843b08c619fc0268fc117da090c3ce85af0a4e1c9c2678fe28f3b13d4279877f0dca3daa121ccc509a2203c12185270a563b8c57584f30c36182a33fc8150df24124316465d8d4e20bc416865c8abf157c8148873105222921f5c9a30d4e19fa164c33b1c5902861fd80a90f3a0d4c0af809f188a06b4044807f195e0fac16481530142086411789ae8cff25fc4d18dbb18621dda050c3fb195e0efc4ce843b0cfe20bc4398b551542086425381cb014119fe1fd899d00ae205443a8b55154208bc33f479d87f602a40448c45195e0b1c0d680ef05f230f420a82190893320404d42c9858e03bc19d88d5059230f417c42c99112066e6c98332815302a41fd822f03350a1e22482f5050e24fa0e0c8eb127d066e0cd81c106a602a41fa86a70c02270c7f582d71356335c3bb80f51c1e1b0c713818f0c2507061a985ed0382335c10d89c2833702a41fd87c10d4e066c4ce82c900ae17ac40a84ed0cfe2a7c636886d105a26b43ce467f87f610ec4ce86a7077e129c10c84630cbb26b42e642c981521f04353865d059217dc4788778859302a41fd819b133a1f0404f8caf077e10ec37c82c9105636545aa8aa1094e115c2318ff106760b04276867f1d19197605483fb0f8232bc40984ed0ebe0864245865c90271b64164882b01520fec0cd843b133a0efc2e9c463169e129a164c0a907f6066c21d899d0f821a9c04f8caf08060fac1fa83bf135a174c5a58b5517ee315c5298aa1094e086422b87450eee17f42fb8815125e24cc47a8d03189e232432e845d05fe1f94164897502ae0544640881305ed25d620186911d8a338c0c38e0f00160bec409c00d04722d6c148806504ca37d406b8a7117da226453c465d86763dfc55e8133039e3e147ad45d381520fec0cd899d0f82334c2768c370bed13b619d8e2d1a42059a0cdc7c10d4e26e40cd8777148225d40548caf08920fec10c818b036e13b46408ec489db18440038f5b02ae174a0cdc975015232bc22487c113721a9c1fd83eb0e2613b400289b7036e19746b68c25033617ac4098f951bae1d144508991128221cc47a8b49172634b24dbc4ed0f8202a41fd81771ed1204e415882f121e305a276c0a9195e11243e089b909da06a44eb88a10e0626dc4a08c811025275e05484ed07ea05f2276c0a9195e11243e089b90d4e0fec0db865d1ada30942fe85f7182a13b46668f68831f18340c7817d036d25d605483fb195e1f0422480f51c1e08644ba49b793720fd4657817d0c6a18ec6dd89410bd6389c487497593721a9c4d78c81030e3b140db875f1bae18ec4a088138846107404d47c1815208bc1fd47978bce32823c2c8f508461074626896081530ee405445c99d7e24ca0e0c3530bda3b32054c09f03821a9c0dd81871c1e0b5c05485c90cff40d42fe45c98f0a1a9c0dd8187037a2e8465081630a323204187c02d206a150216bc3530c0205a2054c1c10d4e06f40dd81871c1e2ff45d08f950b9219fc3d08189013e20b405485f70bd60b5c6408161069e118c4c8887316922e4c34a830f148222c437bc71312c51a56231882d132221cc5aa87cf1f822d2c62b8bf70df2205421d8df5125e03a447d869485af2ff4353809f000e00340bb81750056375c1b6840314820b5c1a786959306118c416887316962d545fb8c570f9e2a847e0846308761be440a862d094e24cc6fa88990782035c4eb40a9813e061c7078f95105a06243538cd7194226bc0b1834f130610ec0838c8104063fc44398a8b001a05dc0ba877116962d5413082630d2a0db436c8bf718ae1f3c40a862d08060c5c4998df5113229e40548bec8cff061c70781890d4e027c3c388630bb225fc42a89c30cfe26e234ac5f71fe519fe3c487970c5a17dc37b462d887620b423186f9102a21d45a58b5518ae1f3c5508f6b125e129c47d83c1079629e470c8a5715160c4c05782bc8bb31e5447945c983821a9c0dd81871c1e2e8404f89ad0e8a3fdc3b987770db230945f486010bfa205421d899d10ea2d2c62b8933111623cc81a87ad0f0e1e240dd8ff717421d143b98c2508761b645f487770c0220544ce85fd10ea2d2c62b892f16aa2a843e78bf7037a18d430986c90d8e1b142f58f95105e0bfc68384570402123c2538fc106de3c3c1e080a5019e0aac18983b184ca37d40748bed14e223fc53c41c18bb232041d885d919020da41b387c1038206f460c8d5f030e002c07781cd02c2204c1078d71069d07063e0836706d207042ec8c8107220e341ca85c90c5a06ec787818b01de)))) (q (q (ReplayFast.packedGroup 6 0x7a4771858b13b23f0c80043ab9042061c6eb874503fa080c0bc863902ee355422181010df2002c4c1882b10e22d2c6bd8bf707563216806858898eb27047298773040a12f206fc07d07ee06ec2e1882118ea1de445390210ee62724417898301be21c263ac3f70376170c41089b5110621544158ea5169635ec5fb8c3f00321be42c5407d87ee06ec2e18ba1184a31d43b589c9114e20bc0898c8516962d5403e8d7b141a30fc007814a990b3a943eb407d98ea1dac4538113139220bc1fb81bb0b862e840de86350c261b243588dd717d2309441084430db205ac0c38b4b16aa289c6bd8bf7141a1f3c0f48c3f1dba162c0a590010f2201f450f8039146e0c64124845706de083c0be8007028531d61fb8ba1037a18d430986b11bae06ec2e18be9184a208422186d902d625dc3bb897f10aa2cdc5a58a271af62fdc62b81e9187e0b9c2c585891db6276405a840b00323f4a2e1c18907ee0d2459485c3090a12e261fc8171227110c17540df81be2d545068b4b17ee35ec3b182251226044c0a58bc50022003c60d88190b16078c175491381be2d545298b4b1af637b42428819114e08f41758427097a019c1df8eac914f121419e83f7098121e622389c11bae1c0c43c8763088e270423d8d2b1bae1c0c30a87450e2630dc453894312261e1c3d08c3f00a20d141a889c901c6044c41e807502962b7464a8a05141a13cc6bd89271a1530fe6eb87031382111c3b1847b1a5633cc1b58369080230dc4a188f511160efc30a87450e2606544158989196a044c1af8b5516922d345068cbf172625e42db85b512b623943268afb005e0ee4068807502952bee30285450d0a274457d4c379bae1c0c22389c1128d30c64558db4985f12041b5818917ea1b2453441979ca6111c10b822d09021bf43818c251bae065c534cbf514d2084216ec2db05ba162a60fc2ad08b20c5a60bc80d0a8e162260ac5890a8e162c36d84c71a02352c3ad852897e731d462749d389ee01944e94bdb86521ca43918aee979b0d6c0f58db511852ebe1a985ff1c292e8e2f485cc8b2f260c2cb449b91f6126a2c8c67d0b21041633e8c3e8203040400381048e17205c77d451d8a3a1c2a5c5c9811f5d2dee4c08ba2924f2b6c4934b5ba0ca0fda5acc9811a65157e09d855e9623178c588464b8e92192a3ecc9810fb12bde4c08d7c93df265c4f74a9595ee2a525a8c7271f21233e467881c969f00845ad496d930625b25a0c9a91d152cfe4c08ede82db10f40b6418f800a063a3dbc9bf0f6d2cde8338882965f1e3459b43a793160e9a575c9a1178501c62f78070952b3a4c6054a8796b226d2121c82f04852a06221905e94ff039474149e393063daa4ebc82d150126de3938a7e8beb11bc2fa49ab8e0a366a34bc5f30d2d09de1a1827693470ea454a4111822604424bac5ef1ee925be2ef8f228be326142f849399d6238822f0c3510bc123ae4d689388a7703bc29d4393888a0e4a434cd131b85204e2f3900e8b8f171c434448b891633c23e0c5f717b51dee2fe8f628ccb220c7644561800a37322abc5eb1c9512361ab8d5a88c3220c676445390ba3d7a1dcc5ef1ec10ed619c8e988763177c2ab42cb8bce2e2a0a3c5f3185d02a64cb8146814300ac702409f815202841a98c4501de022404f83b1059611821d8c2c705970b2c62042c7876a0be2050c2c712de01340548095058e114c30183b9076205540af809f0142311407780a500b608bc2464509904620bc1618332891b266c42d882b10e62d545a48b53197e2e4c58f848d088a112c59484ab1f4a06247c5860d1b81123638e84b908ae36d4242896106de349434a88f911ee098453d8cc1159a23042ad8bae88a70ee41d882c7015201340aa815f012a028462280ef013e015c229822f10b6266c40a887516a62c7c5a68cc516922e4c5aa87cf14a62d2c62b8a270dda029402d848d0ac212e422b8db5090a20b42de820b034e199434a826504c6098425d8ab517ca142426585268d2b1f3c5298293062608e433fc2ab05e519961b7892f126623ec445839704720a4c14b8261150e0f7a2dec7491abe40622b0cb290956062404d448d90b61bb405281bf019207346af82f9084e112c59484ab125e24cc1cc8189042217c46878dc10e2616f40b586150eba3cd40f4866901d223045768d6917da28f444c82632055114e4b782c6882321d44398815105e015a1dcc0a9009a057c1dc84111bf10ee611782c6876b0e2c17b43b181520b1c026815f014208bc2b042c7815201340aa815f014231140778089012a027c35383b9076226e422982c701920ed422888a311e61eb478987dc876b0db40c4809b1b820ed45ce445388c2114417c43b181520ee402685f70bd605540af8095013e01fc622805b0df220541d8897f10aa26b43b2843b105625b45a58b5516922d3462b8aa11726331449789331ed623ec22982c30c5a115c24884a706de0f046608b61091a1dec27a889b098e149a246c49106de23ec22b84a7078233045b58a79091a229446284c90cbb13cc293462d84220ccc19681891b25123647d84570922129c4b1836f07821c9c53c8d69112e2292229c62d0ef61a521d8c04d0bee205405480a10d4e0ee437c85eb02be027c04a8c4501de029417e899d087621d45a58b5517ee315c3e78aa1125e24cc47a888b11e6) (q (ReplayFast.packedGroup 6 0x11ec2238d8685a7041c40b80e5080621d45a58b551af6315c50687cf19f6052c02e807511ae0b4c21288f51252223c4468df7154a2aac53989cf13d609847a94e3f8e3a265c37688170eba2c6458d8bf712f2305c36d8b3e9c6f305c59f4e059f6a29e2051c261116e11bc0514ad9902e10fc67d8e7112651ea65548e19114a136c45988390b162b643d44df797ee315c2c58929111a136a6e6ce190529209e1728e51047a136c5528a7313a222dc2a586bd12b6209c5474dc38a8236ee3d78d729b7323d45404db187ee11ec19e8de90972272c20989671ced36be5fb8e549b471e0c48d4d9b8a8a15245f04d8b8f5e1f6a6c3c9bb1e1536164bf899f1e1536066818cad189e06dc3d988d30c1a028417d4d7f904620b46814d3380a205dc27287c704ad20865988a131a661a140dd861302ee074240bc821102e01426becf111e4935c667a8a1303a235b604e80470421348600e8d209ab70d7c0ca4d3394262cc40de4d2f883e073c0e58445097a0da40688339176a21f434687710bbe2c0c10881d11a4300845734b03808e050a342c60d0d091a365f487010d0b062c6e044ad9bf20d444c18ded105a1dcc36c8777077e053425684b110e62d54529868501a2038c5f483b9031601d45fa8297083e1a32342c82d13060fec4398b4d12f233145aa8a53141a053420183bf00e2178c6e580751f3620540a58e651bbe0a5c7518109021a41dc1bc8a7a80e320b44c183fb10e62d344bc8b550f9e28345a58bf7029a100c1df8113029633bc02e806700ea01c440a85890b1615142a4854713be2f9459f8b0314f618643428891116a23825d8c9c1089e37b46fc8351069e20b443c8c590a22053425683ef07f63ecc4c48bf50422072c0e781070c262ed43b9870510e62d54506814b00b601d439d853f831e050a288c879105a270425e84570a7e199c5da86a70d4a2edc358898910e62d545a48b4d141a2e4c662814b0a5614a40898109021a372c2888c128a7f27043bb8773184a1c1437e818b1742007c29f8bb11cda33647ad453f8c0a14fa62cc69b0e061dca43cc9c11bae35bc381877910f20534618c947186212f232ec65d138206541af84c11e06130a32ecdd70c2a1c4c4158983102e21c45a58b5516922d346bd8c57141a2e4c662814b0226043c08584431f0e0bac1738c75047a277c5f28aad14b21374771860b080e19742e344078fce22d42038c5912b531d617582e7047a2f9452c8a8111f6316647b82be924f14dc02d8051136a249c0c481ad035e39a42ed84c1097a25dc0468345084e394c3898745022620f4410814b15ba32545028a030a9235ec6388dd319f633bc70b85011d01249e29b89b51d5e014402d8bf50136375c3a28d6f020e185404687790db2309431a88210886343c1df83f707f626040a58a051406281c6bd8bf718ae31c4526897905ce162477180b71232284c09c883d1bbe385a48cc58b1f36304c48c82948a6f14dc4e4892717ea026c6eb87451ade1d7c0468c5907ee176a62cc047020e014402d8cd9013a050c5e5801f02ee052c1a2863d07f62814783888b1302315c37c88211f79249e29b89c9136a014402d8189035a061c2ed84c1097a33641a283511ca6044c0a186f91042052c1078a05140628343898dd70e8a35ec65f89270c2a20f46a5453780b614dc44188550eca083c08390708a6f14dc5fa809b0e8a35bc0838047114e0fdc15284c0914f016c0a58a0b16a632d41fd801f013a14fa29bc18b031206b40c381a7035e229c26084bd084e2ca4729835f102e31d42f78a130a6e1be409c820f1bae1d143af863d1056260c4458d9518b224ca63ac81700b6181404e8be9001a008c81087731056260c6eb886b0c7a2d2c5aa888b1af6315c506892b05ce052c47d88f7015e043c83082be8bb726d42ed48a7813206bc02d83f70312346c0c5860517d231d440b8cc3114e408441781131306410a661c765166e083c5aa81071985346e1a4875690cb184c5da886499e70db40e581cf19ea21f2678c3f7037630643338d6f176a1a9c34d876d114e33b425e8bf504220e340e68f0099db044c4178457091236d44c48cb506de2a2c5aa8b4d141a1f3c4bc814b062e4154034805f1d39333666683f70376170c2ef85e910321d8c0de816b031233b463a877308861be44bf8883150e2d2c5138d7b17ee315c0f482e70b123b8c2058a2519a933b61fb81bb0b86177c2f48819037a05ac5d086d9184a18d43b5870f114e1ac43638a25169621bc672c823105a12246834a258886289c6bd8bf703d2202c76e8589144a4002666c76300fa0fdc0de816b0376170c5d089771cba1ddc3b8881712fe220c42a86d90c6a2fa42218a870c2638f45a58b4d0d62289c6bd8bf718ae25e40f48c3f0b1616244f18edb048a02d406fc0190aba092451b8ac880fb01f41fb8ba1037a178c67586350c261ac40dd85c317621d8c2218977102e173442a897f17d21b640b5834d10ea1f945a58a271af62fdc62b81e9187e162c2c489d91db602d400c8fe080fb0fdc0dd8187174201f406f85ef12ea40fc2a040df87ee06ec0c4807d18ea06f40b585c3030e2e8406f83ab0ee625fc4da888310aa20ac7528b4b144e35ec5fb8c57191a184c4f9c82108861be454081e913e61622646c82102d618540bc817706da110c37c800b157a) (ReplayFast.packedGroup 6 0xcbe17382e301a238aa144c22d00aa11ec6718c45084a073c1a782771dba25e466283551b0a100c1df84b712460cbc17382e301a203b4144816300ae17cc417867d19be3d5c18983a31e890cbe76e8923037e0ac470c829105b608f45fe81e9006e01940b58f49166217d40db81fd19590b06378827708f601546c2822d080612e469583bf07ee272c2088b4b16aa2d4c5138d7b17ee315c5298b1f0582320c34484431e863b741978933125e3b6c49182b1112223d402d8e19084a058414881bf01a207a45fe8d6500660194507874d10262de436d89088d131a2417c80d10de203e470780f50b16162401981871ad6112410881cf0e261d4c309901d0db618545778d9b0976004473246898de224cc497889111ea109467181bf188a3e140b0821101a203e4389875303d21b6c2c5901d0c490cbe2218edd05ce248c068805b02c10b06155841f01361f340c381611c1e0344221881705cd09de23d80551b0a08b4099834304ee12e469583f707f6272c2458c45165a034419782ab0582110c40b8ca905cd0cbe23d836b1cee0cb44b38d930427061c1084055845a11ec201836b084e10545948e530826084c3448877030e015409983431cee0cb41078d931b610156344836b1ca6084c4cb86f116521054213822d08f6100c135820f0e26015402b87531e1a1c34416832f1d4a199c629405588f61054201822d084e0dac5948e5304261a24135820f0e2621dc0c589970de2205c4178ea516962d245a98a271af62fdc62b8cbf17262c7c80e875d0eb6039c1758239047a0fdc1aa80548eb719f404a89970de23d0c40b892f1db63b74388811d17da277c5768aad0d621af426d86130b5e160c27885f3164d09ae4cb86f1102e041c6408135001a20bc7528b4b16aa2d245a98a271af6315c3e78cbf17262c7c76e8edb126624bc388875d189a1c6438a8d3d15de182c5c189df121209ac77a47118eb6265c40b86f1126622447a1892f1db63b742da85b70fda1af473187110f4521de4cb86f1102e11245fa809b001a1c4c0838133026a20bc7528b4b16922d4c5138d7b18ae32fc5c98b1f1dba3b6c499892f1e8616d42db901d0eba22443f686bd1092398c3d1c5c11c991a2620a822d08f61a2404d87a302651a26116847b082a0d6c34484c10f9a2f341fb82130826105c1b58e531652109c0c3887702660a725e6c5ed1fd121de1ad84c1036206a40c387cd132e1bc443b8b1916de2f3433e8f570eba22c4389828b189d2f362ff8167198e32043ddc0290f7635ca43bc1b10352062c028870d01da0d6c4cb86f1102e35ec5fb8c571016162c2c486db1db63d0c2a185790c261b5c3a587130406347c0b385ff0cfa3e7c7ab47a388f608b420a835b0d1213043e683f706d62ca402880ed1ca6084c4cb86f1102e109c201844917ea026c3898107026a1e8c0db8025198e17fc33e875d157e2c6458d806517ee25e467b8df511723d5a3d1c713077e03b44cb86f1102e199c3ae89ef16322c7458b8b1b1af62fdc62b8ae1172625e440586db1db624cc49785c10e9624245988b7f1eae352c3d187d28f9b02240d684488d130dac72980510e1a2ca4076822d06b6084c4cb86f1102e104c20a842708f6100c25989b30d0231343ae8b19163a2c5c6bd8bf718ae2b845c9858b126613144458689026a3cec2f6809b1e1a059c0d7900a8d133d0c40b89330bf326cc028835b0b8204cc43b8e768b8303b440b82e71db63b8c41e87e708de0c1469e8de509fe16da109c22d06d2084c26fc9c51799084e1b58e530de2104c5948415084e08b423d83691336084c09a8f3b00ae026c3a18f0d0e1a061c350832f026a11ec1b583431cee0cb461d8d930f990cbe0768817105a21c45a58bf718ae162c2c48ee30af20c3e0b58a2484270dac729899b0de22ca440b8417082a109c116847b08060da472582130cce357c35486b110ea2d2c5a68b531af6315c6628b1f125e337c3ae8713189a083c26f885b026632046278edd001a23244ea82ff16fe391a109ce4b045a0fec1b58e5313361bc45948817082e1054213847b08060da434285f910b61304141882f10e22d2c62b8933111623cc46481db0e26083c26f821302ae32040a982ff061e06f20edc6f11336205c41788711696315c49789331af63b745a98b1f169232fc513875d0c3617040ed86090d7e1af42da85af023a2ff40738bed13be2bfc34487dd09ea0cba5fec2eb012207a411e8bfe83b7186c4848e4d16fe076c1c08b071da1170640b8edd0efa1f9415887ed11fa202c5fe82e30b5e039c7d0823b0b8139364848b7f17022e0c53b8acb1446190c0e485af03d203b42ad45f987f60da43428e4b06d6394c4cd86f11652205c2098415084e08b423d8403189a20ac4388b4b16aa2d245a98d7b18ae1f3c65f8b1f1dc624cc49789e30eba222c485820f01362f440c386cb1c9a17e425a8ff49c9b186c04a8c450cd2033c57780d11fba1d322fcc6850bf206f2485c61b1056205c0838133190216d42db8cef1dba00343218d69121622647314e4b86d6394c4cd83fb0de22ca440b8415045a11ec1b483551846130442d8c4d105621c45a98b1f0eba199c34281bb037a061c72585f9041e320401590848bf3080c5e881610c1e17e2725c1331956083c0128bd10c1e05f2723c7e51211361e42d8f0a93d7))) (q (ReplayFast.packedGroup 6 0x6dc0838c81026a00b438e8b7d0a810dee20180950c1214140c581870aa6193437780ed10320dec2c58589026a13142a185410bae235c3da464d991e1d3459e460988060da41df83d1078e1a140de81bb14f6061c57786b10c2605dc2a9cc810016072c107447786060824116835508f601546c2827705120c044398b4917262d2c5fb81830cd619d4333834f08060da43898477077e0f441e388db0d0a29ec660895b15de24d435886bd17a2015c07688190b1111de181822d04ee0a2418081830cfa0254104835508f601546c2887316aa294c5a58bf71af619ac33a8667169a0d3c20183690a0a11dc25b81bd037605fc0c382030bea058c068874d004a1bbc40c800b02fa02442c580a50c7229ec4918541155600443d784db0f121f6a282c5e706f617ca23bc713060608b413b82890602060c33e809504120d5423d80551b0a21cc5a48b9316aa294c5a58bf71af619ac33a8667069e100c23b80570dde03b440c85890122162c26288270a820ac415788d70f5e13c4491878700221e243ca87a9127e29e4237878488ef0c0c116827705120c040c1867d012a08241aa847b00aa36144398b5514a62d2c5fb8d7b0cd619d4333834f08060dec2828bd1122a11da282c60d0316196223bce2912850c0e116827705120c040c1867d04120d5423d80551b0a21cc5aa8a5316962fdc6bd866b0cea199c1a7840306d626a448784bd077e0c0c3a8875306f6323c5a0437b8dde03b440c85890db602442c5854915de27444918a7b154a00441308f7b09b50c1e3d688d2860702546568d03189e08443d9815711a6197c5b9430188f620b441789a9121e1d4c6bf4183845a08241aa834f051209dc23d80551b0a21cc5a68b5312f22c7c0c189a9121e12f41df88e311ca22c44458c4f12821c4c72d418390e62d2c6bd840303060984170871d026a015c18180ed1032024453d42e184c209944398b53163e2d245c98b4b1af61d740f186df0dd607847c38e890fce201c1808e1904760b820c1c87316a62c7c5a6897916aa1f3c5298b4b1af6100c15d83d1078e29ec6608b6103060c541898107065e237c181875d03c618840f08f868607313438e8c5d039e35f20c1c40310e62d5452987cf169a25e45a98b1f05760f1c1e88cc1170a29ec55a8a1716922e4c5a58bf705620abc181832f03060dec1838f45052602b423b89350a0a140638e875c88ef182438d890712b50c1e1838cbc8307060c183803705250cbe45a8957065d0dee58f88df15e61dfc4498c5d0eba193c49a430796c225e411f877f11662bd446f85010a0622745e980570c460b72181c2af05560efc4398b4d198a2d245c98b5514a6100c1b487851516109467181cf104202b4149852900823d1215dc8e311ca0a5414888b7001e0dec1bf878f1aee0c4c01a8e9c84130a2413b847b00aa3614116840306d2384c25c882d077e0fdc4398b4b16aa2d245a68b53144e35ec5fb8a530f9e32fc5c98cc512f22c7c10482bb11ca238c44588b3116e0c0c14a8291001e0dec1bf8a8b14f602bc01a8be486070aac23d805504ee08b4709882d1b0a0c043c2842519c6073c6228303026a015c4098f1102c21bbc30980d10eba1854140871318ba2fac10882b11f090c0e709871d0eba1b644a242bb905a21cc5a48b93197e19d433e8813028e1c7415d826306060c042db85b518fa151455742bb8cfa204c4398b49197e2d543e78a53052a0a4400782bb1f822a2c03d80af08ed0aee18283070b6e00ec15d420984120c541898295052211bc01a800f06f619f4409807b022e11de4e789f486f72394471837f116a255c660832f926a1d72104c26304ca09841048a7b19822ad419788e3116a24d43ae871d18ba015c40984c7177d0cbe55a86750cd619f462e8aef0a0e204c0a385450b5d0826197837b11ca199c33e80951026058406882091c1e08ec21e82e08413061c0c7820886f70dec1c0837f052e016c0b080d105c203d470780f9030e1bbc22481bf03d10cbe0838c81026a003438e85b70b6a0aec3ae88e511c61b7c37588950c9a154c57642bb8cea19ac33e8d9b028d0a2613b847b00aa361411684030512041c6408135001a20bc16084b91a560efc1fb89cb08222d545a687cf12f20aec18b83150742099423b8a9115261f8c58488911e32238433588c6857710445a98b1f169a25e45a48b93197e2d545298b4b18ae35ec513800d0de20aac641832f01ea0bcc11c82970522098c13083a3088212ec4fd8be500f60aec33e8bfb1c310e8e499892f112222343f78e18865f20bc37884430e161c44499892f0eba238c35d8719074634f2160c82f0de20d541a78ea50886205c5a58b5516922d4c5138d7b18ae1f3c65f8b93163e3b747a1892f1db61c443ae871d0d761c642858aef062a2e0c158890885131bc413b847b00aa3614116840305820d3c221881708222d2c5a48b53144e35ec5fb8c57197e2e4c58f82890556107c173820f0136039c07687130316015c80e875d105e1d6a144c6f108f601546c2822d05820d3c40b844304ee0d542088b4b18ae24bc47a893311223b6c7a18b53163e2d543e78a531af6289c5a6840306d2109467181cf188a0a2425e8821139619f43ae87130d7608440c581d10c2605dc0de862b065e0ac470c890916fe29dc3e98365117a191c344c82915e9) (q (ReplayFast.packedGroup 6 0x2ca4070805508f61d141018cb5124e06da029c10700aa11ec07e8dd70e8a1d8c6b782030306014c25e8f0b07ee07640db805b05f6052c835892685f7011c02a80e101c637b41dc8cd90285076602a80fd0e8a375c6b78203030611ec02984bd07ee21e478583bf1ce61d8c30a87390e26041c0bb86390c6a1de40ec800b006604f441e82fb196a2d2c5aa8b49169a2fdc5068cbf12f216d41bd854301a2038c2d042fb80a227241a880e300ea293c64a8d3b15b907664c080bb018e031409c8425107a23d448d87831a12168417d86f901c6110c40b835f150214bc4e48b8f116622d456b869c80a7015407e87631bae35bc10181830e8a1ce4389847b12fe26d442a89c10eca1d8411081d902ee18e4029800b0176031c062859b084a1be407188151b2a23d448d8b4b16921f945fb8c5717261624494895b0a8a3572029c107008e014c09e81bb0a820fdc03a8da516aa2d245068cbf029616d406880e30607150c2cd41d9820e06dc687805b008e344c1df83f7096e32d45aa8a0d14a6052c14b80e10725060e0938c81188a05dc0db40fd820e015423d840317ea05fc0c181d9041225fc4da888310aa270411083030266049c6408135188a003426f86670d4a06c425c8355069e1044221881716962d346bd8cc512f217d476e8cdf1e3203f226fc1bd0ee20efc1fb88730bfa17dc5a48b4d136e1be440a8cbf12f217d44f68f99097632dc577430380aa11ec5fa81d9041226d44418221138221544bf81831f9e041c18184b9077e0fdc0d8877110e62d2c5aa8b49169a2fdc5068a53197e25e41bd80d101c2038c2ef85ef00ea0a5c1c9c23905e60e4c062814286f7052c03a85ef0bc61be440a858b0b1215142a38b3f0c322bec32187270b6d0c0e02a89b5110608844e0897f08f62fd40bf8fcf020e0dac25b8303037a1dc402d837b029614dc23bca0b16a6365a1bdc0e101c6346c19c85df0bde0c7666c8b02860712dc02a89b5110608844e0885512fe041c23d836b06d2199c5da86a50eda1ac44398b4b16aa2d245a68d7b17ee315c5068cc504fe0c0c0a5852b01a2038426283390b36159c0a1896e86072edc02f807300d2346c19e89b70886205c76e8edb17c109fe37c80e3102a16242c5814b0996131c02f8073136e366a104c4bd03621dca0ecc18308f62fd40c58fcf020e015420186d9184a2fa413f80e303b2082425e8f0b077e0fdc0d8877705a62e8c4e48351068a01d40a1814b014a281c526892285a701543bb80a907ee038c201881510ea2d2c5aa8d7b17ee315c5068589178a052c02e80750bc615142a4854713aa273c5bf8aa505a62424494888f1bed0b4e40a805507ee038c2568071088631d2104cbe9184a041c4bf89b51106082440a822100b6410a0ecc05508f62fd40c58be9030609fc0718c250db205fc7e78107097234ac1fb83fb035a06c44bf89b511061dac40a822110e62d2c5aa8bf7141a162c5e2814b098a01d42a087af0fb614643cc814102760b4c65281d884ff01540c58be9184a1b64083847b080604cc0938135188a09fc25c8d2b07ee0fec4bf88830ed6331c66b80d1136a0a262218815105e21c45a58b491af6315c65f8b9313da14d449987270b8109fe0ab8209097a06c43bb4209896e1da40de418388f62fd40c5817f1f9e01541b481a90356069c25c84bd20fa25fc4da888310aa060c36c8be90c6a2054309817d0d8e001c006802d084a0aac18e81d9069e325c22180ed04fd076640a8221020e015420180e3028621c46668b4b16aa2d342fa8bf718ae28343e7858902960c5402e807504ca2c4457b8789088212ec70c854f17c9060e02a847b17ea06a425e8855110626d40d5886920fa12e40d38fcf0ee2055c0c1860f02ee18e4736800b018e0314212891b0b42038c30288d700f9060e02a847b17ea06ac3b88157136a220c110897f035241f40d3816b03163f3c1b4861302fa001c0c185df0bde050c19c833d01c2205c03a8cc28307055c083805501c620544388b4b16aa289c5fb8c57141a27cc0a585c3067201d40a185e280ab08b423d840306d201540c1805106b6137c3778f07097234ac4cb83bf07ee26cc10482890e3a1d7458c8b171636315c4f78bf712f20c0c5d78f991eae3e6c4728f19116622dc6858ac1198234f454188090be2076436d4303830608b41ad8f0706d2137c4cb847b00aa12e410480510dde34ac4d982890e3a1d7458d897916322fdc1df8c570886205c07685f11c6d0a2623d8055045a060c1ad84b90bda2f343e681cb026a38ba13bc81700a203b422182e7055626cc4cb86ef0e3a1d7458c8b1d162e315c5708b930bf10826333867d012a204c2ff8167198e320409680250f75060e02a822d08f6100c6c2827703060fec04f89eb1b0e12e422188170de220b41aa887116962d545a48b531af6315c3e78cbf163e278c2f8892f126623d414482090e261d7430d83010556109467181cf03fa311475543019dba0b9c17180e701da0dfc11f8057113638645ab8dc5062908261fd847b0412062c0c385530112083c0e78d5f0c2605dc0de42898de2110c09a871d12161d72104c47b04222fd40a981cf0f61060e13b847b00aa36141168403051208241aa834f060221cc0c18b4b16aa2d2433386750cd619f46bd8bf714a632fc04a830308ee1824282837b0422) (ReplayFast.packedGroup 6 0x320409a8c450306007c0db87b10c2602841fb80250c7e03ec417822101fa270425b82d305e503f607e8e7285a726242218817005627b2110c8831c9e03f60ab877681f718044bb402b8db21be423b402180aa014c0e78bb503f207fc0e581bf020e11ec1b480fd12fe26d444188551382088428283bf00420fdc0708443102e0b4c4368b4b16aa2d245a68a271af62fdc62b8a0d197e25e404882eb1dc63b6c11e837b0ee21b645f481e90c7e2122010c0fd08f6014c0e581cf03fe07e402a8bb50a0a12dc1df89b5110608844e0885512fe105420f810706d60da428182d3004206dc0158e6d1d6e0be465a870101a22d2c5aa8b49169a0bec3b8402b81f600ac179402183fe344c6b8802105e5141600f8d710375140e1fb8d1a85a720540718bb510e22d2c5aa8b49169a2fdc5068cbf12f2052c02d887d036e0efc1bd87710c6a1c3a07ec05500a6073c5da81f903fe10540e58423020e11ec1b484bd0ee60fdc28180fd1bda141407182d3184a2ec46838c27160614fa282c05501fa37b423d8053082a12f41fb81cf176a07fc3bb87731e16107c0e5842306d6372c3828595160612b46c040fd88f6014c20a84bd07ee3c2c2818055039e2ed40ff87771ce6041c0708d5b01fa205c4ca85ef10ea01d45c4450380a607fc02a81cf176a1dcc20a8e7303f2072c1b48ba3068a2c0c0a181b7000a18d40be40fd80a61054739847b097a0fdc02a81cf176a07fc08382d31ab5014e083805508f60dac1b48053084e2ca47298417102e03f46b78bb50d4e1a3c3528fcf17ea05fc0d881af035614140708553098232b44c085650a0608844388b4b16aa2d245fb8a0d04fd140e37c80550d4e260407086a50cce205c1b48d55068a2edc0a58e39140a281c2658d7b18ae33142fa82e7012214a474e8de50a0635122b2c05117d2088436b877510e2031c2c7858d1696002c3c080308aa703f4282836b00a62ca4070847b00aa35bc5fa81af036205fc5da86b11f9e1a943538e53102e105c213810706d225fc4da84b511061da411086d7150e150c0638b4b16aa2d240058d7b17ee315c5068cbf001a0b9c17590571db6052c13f85b3047226dc5db805f0aca0c94305878713be1e2415b8d008a0b015407e868f1ade014c20b836b1ca62ca40838133026a14145f485f71b1212d43ba450588f601546b78bf503621a9c5da881708061be407681d9098232b41aa835b13020a220ecc769166e1b5c6d78b4a81fb015423d80fd06462fd40c581d909672fa423bc5f70ee10c8e6eb82030305076607e8127188a04d4640813306d6014c7298b29020e015423d8bf50316076443481bd02d605dc3098323096a3b2c3b5897f01da205c59b8b4b144e2fdc62b89f286471ddc0ab84c083b30dac59480ed1ca61be420b805508f6100c1fb83fb096632b43bb89810512180207ec36b00a6394c5948817082e109c083805508f6100c1b480e101fa375c7e78bf50316184c35881d90ee61ddc36c8be906462e8c4938d55139201d40a58a05140e289c6bd8bf7149a25e4173858b0b12131c05b8477037a0efc1fd80a9123232b2191c05501fa375c0ec877708f62fd40c5877317d21b6430986b11f9e0dac0298b2901c2394c40b8427020e100c1b482d309820c8c5028a271af62fdc173858908ee06f429b81411cda0d7c04744778fe202dc0b5817d03d2001c0e48a2114ae2b2c15f81430ab90c8e23d810706d6394c59482d3098201543bb87730db2038440b8417084e100c1b4814b00b611dc2f1807d00ba2f1426f89d5143e07240de835f064605ac68181e913063ffa169c0550ee61b6416983fa89bf016c40b85490b122b6c5fb8a2d14ce2d2c17380b303d221d40b58995208d11de30280728727016c03e839309b5076623d805501fa375c5fa817f06d6014c59480e11ca6205c20b8427020e0da44bf89b5096a12cc441885504423a945a58b551692289c6bd8bf718ae283417382eb1db6052c11c800f00b606f40b581d90df209fc16e81e90b12276403e84db016a0e4e02e8cba83b3016c65f818b0c261ac40bf8dd717d23fcc2ef85ef0dae26dc03a805f0a86182c57783250b66277c16c84f5056e1e245f540fd86d6014c59480e11ca6205c213810700aa0da430a80fd12fe26d4259888310aa08847528b4b16aa2d245138d7b17ee315c50682eb1dc6052c007805b037606f40bf8187040605dc31a8e6d00161dc405281d90bde26dc02f8be083b3038413f8c8c81fb0dac0298b2901c2105c729810700aa11ec1b480fd0ec62e8c2e681410b7e178c6728d0300e6260c23b814a81fb0dac0298b2901c2015423d80fd03b218d468781bd040614dc3bb41d986d6014c59480e100aa11ec3b98779040614dc0dd40fd8c2a0dac0298b2901c2394c213810700aa0efc1fb83fb01fa05ac31a8779204207641108cb516962d545a48b4d05f72fdc5068cbf12f20dea0ecc98101c2205c02889c90df201d40a58a05140e289c5fb8c57149a25e40f485891dc602d448c40fd86d6014c59483f707f60384729810700aa03f40a5805b00ea06dc1dc82030df21ddc16989c881fb0dac0298b2907ee0fec1df86150c1a03847298817082e015423d8a05140e282c5fb8a4d12f22d4c07e8bf50ee61ddc65686d917d2260465a85890a8a27242a48075123103f61fd836b00a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e403a8f9b19de16dc07f85b48147014c02a81b10ec61ce4389847b097a0fdc1df80fb04ae00840bf8187035a06a40fe8209022620f40518351196a2d2c5aa8b49169a315c5068cbf172617d42db85b500e20ee403a89b701ff13dc0a581df03c2034c06d8ee913c62dea038c3f701c61be403840a3907a044c4c0847b0806038422188170146044437c8589182e152407f82ab05ce29745308a6318e229342fa8b8f062a276482c40ff86d210946d180fe8413014c02a81b10ec61c4c23d84bd07ee0efc12b898101f6100c6f6834501c2110c40b882b196a2d2c5aa8b491af6315c5068a5317260b9c7d382ab00ea10946dc83b8836311ec25e83f704ae260407d8053004201542018211041e08240bf818b035a06c40d481bf0396073c36c8be9095a074430980e30202110c40b800d0c2a18c4018823905d629845328d7b14c628ac5a58b8f03d224cc4488f490bea21d41a242578042015423d836b06d21d1444186910422083c7858423195903ee010805508f60dac1b4824301f61d1444186911c9d090e1fd822190aa130207dc0530042015423d840306d60da407d8d2b1bf2130421384150826038440b83bf07ee3cb4107809b0e26375c0bf8187035a06a414e81130222028c37c81010b1201c42c58543098a033c0058d33006201d411c8a5e814720f40898051077201d47b280a31d1103fe40b86f901fd04460708adb15aa283453385f502960bac76e805d1e8903fe08080e10b12162c2a184c5019e095c00540fb80a6008402a847b06d60da44da80fb01fe061c08883f71a3612e467980e108263cb410782431ade3a9403e8b4b1af630fc11c82a9064a31941428e8c822303fc0c3818b02fe03ec02a89b51302014c010847b08060da408887631e5a072c0e7841f082a21f40e88bb50c2618b41df800d105a21cc5a58b55169a35ec52985f504420384221881705ce3b74048892300ba3a72110c82d130221cc5aa8a53044201d42728b110f320bd2110cb4f05e9044607f8187031603ec02a89b500a6008423d8cb516aa294c08880e101c611145f484b9077e06c40d482890bde0884753428981c2111406880750b4508862f789751b762c9a088ccb5169a25e45a48cbf16aa28345a58bf71056061c0c583690222083c0e581cf083e21f40e88bb50c2618b41df81a90226052c1bd807509ca370a088ccb5169232fc5aa8a0d16962fdc41587131bae35bc3b287610222052c07e8075098a25d437c88150b15044630a8cb5169a25e45a58bf71302044c087810b0916002c006817717da2f940de8aff148a0efc088888b0c7a13942738f9b0df2205467b411192f2318c47088e500ea3d9a07fc0fb00aa26d44c08053004211ec20183690422026c3898dd70e721d8c6b787650ec2072c20f841510fa20ac0db83bf07ee05dc31c8cb500162d545a48a0d14a632fc5c980ff01c23e9c0a480fc81ff20ac17c80d101fe03f408981111dce3a3207ec5b7029613c403a854081f701544da802108f603ec04d81cb14261d6467a40fb80b62604029802100aa11ec201836b06d205fc0d684b9084e105459484131e5a083c07088170cba090c6eb887119ea026430a8b4b16aa2d2405289b71af6315c50682e71dc6052c577811314b23a343f282be80a7008402a847b0806014c3a2876301f603f44bf89b510aa1d941108e2f02ce05946c48cd7014a072c61180d10df22054221809b150e122c144817f1e962d3408e85f51e89088602a80530ec61d1407e89b510561d9442a897f01f6375c30a8d6f004211ec2018355069e12dc1a18443102e21b45a58b5516922d345138d7b18ae294c77181ff00b602546228e651f6e072c660809b0c1605fc4db41ff8886205c76e81bb037a058c0bf818702d603443a685f501221be463781e881fb03ec02a80531ade1d146eb802108f603f404d81bf039610546228e731e1606dc1a7898102d618d422188170ef2325c2fb8b4b0df203b451381e881fb03ec02a80531ade1d8c3a28dd7004211ec07e8d2b118637e426084271302205c0d681a902ce05843af86010bee03444b686f916962fdc62b85890af2162a07ec05303fa05fc07d80551ade1cfc3b187450e26008423d8403069e0d6c40b882b130603f41fd8f0b0f82104c6ca86f901da2d2c5fb81830b1206f42a18c4502b2033a0c1c36b06d2367445740fd86b6260c1a7881708860d0c1aa8c9716962d245a68d7b18ae32fc5c985f501fa1de436c8be912663d0c2e040fd905617f42fb89b70df23a8a07dc05500a6375c30a8d6f0ec61d1420189c120fa111c4f58e23186e1c0c7398779077e0fdc41e888b0c761dec1a7835b02be17dc0768819131221c40db8b4b16922d340bf8d7b17ee26dc4bc85f50122238466088b30c161b8c34e40538042015423d8211041e062c0e7861300a6270462c405388f600841078055039e072c6228bb501f608440c584b30c26061c0058177082a014c73987730eee0d3c1a1863102ba17ac221803104723d2a029c47b0042083c02a81cf06d2072c622887d07f62ed407d899500560fdc1df8211031612cc3098187001605dc30a841f02fe220c25b8c0d1f0a38bc0b08bab14ea110c2fe88730bd600a431e853516962d245a6888b18ae26dc4bc8b8a8043015408380530396073c20f841503fe07e45da80210266) (q (ReplayFast.packedGroup 6 0x1c24439805716a61c742fd407182be12a46da801d029a01c4309894703160e5460c407182be05740ab84a91b6a12241a7801d029a0a0c011861100a607ec02a8f0f037a0e544a086d10ffa033a02ac35b131e199c01886a90bce17cc65a871d0dde314a018c35b105a263c254845710e61aac5a488a303862e4c4a0871d1bf9008e4e080230062375c039807102ae0154244802080e327047824055938200740a68023050600c46eb80730bd6180441785f70bfa0d541a7815702be20640108ba11a0a115c6da84a9184a184c5a58b5516922d341b787730d6235ec5fb87cf01da1a9c6e88fc100a605fc4db85f519ee29ec37a8aee80a7306410583951f0100c601189c1003a053434d87030ef230c47298481031239640af81ba8047270400e814d0062375c39c87631ade1c0c3bc80231862394c2278481031239640dd801f0a6e075400480531ab6028a029c01d029a00c46b789c11bae1c0c6188e53031206ec24082a51cb100c601189c100e601c400e814d00aa12f46da805313e20cf460d835718b201f407e8667176a1a9c3b38ced1b96042c01881fb0daa05de60c8101872a2502018cbb502160cf400e814d0416061c0d581010222002c1298031072e1e6c27541118ada033c3fe86d6821733d40d781cd041503f602989c1003a05344f88773184a0a945d0407180a6008c038807d8d4a026403e407180a6270460d89f1067a0d5c00e814d00aa12f40118071027601cc30287050ee6199c67686a680e73abc612877480e308046da801d029a33d47878c190cce1a9c352817519da39b202ac9c100a627c419e8c1b06ae316400e814d1ca611340cb84a90312008c6e0877500422fd453486a5020e030c36a8cf519ca33c46e580731032390c0a54053938200740a680530912384c25e80211ca6113c0cb81891ab638845fa887f018611d2029c9c118b200740a6805500a6394c226844f090206245348e5917ea18440e68d5b12420d14780807081f700140be405380aa270400e814d097a36d4242805300461444038839502ea35345d08eaf008e028e04e89c880e3316c6878c1912420c743524055938200740a680211b6a1214226805304160154011851080ab316402a861117423abc4e48cd903a9015661286130daa250a029c9c11b6a11347398485003a05340c58c250eea008c28888848047034407080e3005d008600e814d1ed9007623d80550042014c00e89c120fa111c1fb88791f66084200ec25700a6015420180fb00e225fc4da8855096e028c00e8339105a008c0898cb516962d545a48bf718ae28343e78cbf19de03f406880e302161c4c3b285b50a861d842cf410b80a6100c02a80fb00e225fc4da8855096e028c12b801d067220b40118113196a2d2c5fb8c5716aa28345a48cbf0f9e33bc07e80e3004211ec697820e81fb052c02d8bb700ba01d40338ba101fe2fa42f789750ee21c4c07e40ff8df220542c4854917da2f9453c84bb1c15008e02a807101f6007425b802108f60da43b18f2d0422072c0e7841f10fa34840e8401d814603ec03884b700aa26d44bf825700a6008423d840306d20384221881706be03fc3b18f2d1e22084455e81cf10fa074400e8023150e2d2c6bd8bf718ae0b9c7718cd502161be42c4410b97d225bc84040ff81fe028c40b805301c2110c07d825700aa01c44da8855196a2d2c6bd82eb047a25fc62b8ee31db62d545068b49096e008423d83690396073c43e882100b619740a58211021e042c0bf8bed136e2bb207fc44301f6014c070881704ae015403889b50146215465a8b4b1af60b9c15584b5004211ec10784250e72235c48d40a381f601c425b8055136a25fc12b8053004211ec1b583691a360cf467980e10886205c4168f2d041e026c08987131ade1d8459b8b4b16aa2d246bd8c57141a32fc76e82eb10163b8c0a585b70b6a016c007803b037a0eac74b407181f6095c029802100aa11ec1b5836900e20fec3538f0b0d0a10545948f2d041e03840c181bd00b6249c32e82a480e303ec12b80530042015423d836b06d226040388427082a2ca4796820f0136038440b87131ade05fc0518d55067a20ac752811316962d545a48d7b17ee315c5068cbf1dba0bac4058ee3029616dc2da805b001e00ec03e827f1d2d028e23d802100e2105404d818702fe01541078d6f1bae014c796836b1652205c07080fb0962104c21382570806028c0288927068a1be408081bd022605dc0888c850015028e02a847b004201c420a820f1bae18546b780531e5a0dac594881701c203ec258842704ae26044158cb50cba14d45a5807500ce35ec5fb83b905ce0bac37c82dd09be0e4a038c257130203ec029802100aa11ec20184bd077e0fdc0d887130ec635bc051809b037e01c46f6834501c2110c4158cb516962d545a48a27141a294c5c98fa700b601d40db83b902d61be40f4407188f60084051809b037e014c02a81b10ec6375c30a8713097a0fdc1df80fb04ae100c089883d00e201441a880e30df2110c07f8b91141a28b453387cf178a07a467d8cef1e9103fe40b84430df2038c41e811313022a047a1893311ee2dc4448846f14f235a46f28f6509fe293c3d4407180aa06c43b18257107a014c089871308f612f41fb83bf130232d40388b4b16aa2d245a683b918ae28343e78cbf1726) (ReplayFast.packedGroup 6 0x1ce00a89a9137e0654237846908ae008c4bf89bb004203340808123105a20644388b53163e2d2c5fb8d7b003a0534093818306aa05f403981630bce1c740cbc0ed0dde024436d858b0eba330430c866b0c1501ce09380d1017a1bbc048809b189a162c660818b03121d7430c836d0cd6182c35880728307008c00a897f137e26ec4d48195004203340808123003a053425c81611ca606243b7417d802a26ec4df80230cfa02944d4819508de11a4416810112fe033440c887116a62c7c5a68979198a2d54529817d015a01bc03288e313be0cba0bec67d1f6e14ac2948a7b1982132c263817c824720b440c887116a62c7c5a68cc516aa1f3c5298b4900b602546228c231f6e399433e80a50a5614a440d84cb098e048c2348a7b198205f65f28c5d09f624ec3ae412389d235dc4ea8e9d14020c4c0918cfd14e213cc2d48e6115f104060668021002a26fc0ca89a9137625fc011801d029a0d3c22784b91b6a115c66b86ef0202028c0b08e0f01de061c7878c190c5e04442f38f0d0d5605763088f5a8223180c29e4101905a016c04a8c451846056c33e8603014a21cc5aa8b4d16a61a546628b1f0a5614a43ae84cb0e362f02066c021002a26fc0ca89a9105a26ec4bf8023003a053402b871d02020d3c22780f9028e12e417c8cff0cfa36d412a887319022d345a98161198a2c7c02d8c450eba14ac06686d92071040600a89bf032a26a4011802100ae1c744dd897f003a05340888095028e17cc1aa8101105a21cc5a98b1f169a25e45a48b9316aa1f3c5298b4b1af61d7436f86eb03c2078c7c387e708d211bc17082bb07a233045b0832f113a237a088c015137e06544d480230042015c38e882d137625fc33e887316962d545a48b4d16a635ec52987cf172633144bc8b1f0eba1b7c37581e103c604447c387e708d211bc17082bb015a1642088c02100ae00544df8195135226ec4bf8023003a05341aa8c2302ba058408880f10c22062c7ad86510375057638e867d105a21cc5a98b1f0eba1bac36f8b4d12f22d2465f8b550f9e041c64085b71fca003427a84f715da2f8c521905504e504460108c2306aa015c00a89a91376008c00e814d1f4a05843a680f1030e3c3c77c8c188203199c0dd818b030e1d343268fcc80e72cc448840318daa1b345fa40159e0a0054010c22d0045005600e814d0506008c1aa834f06b600c425e84271ca611341cc8189002a008453487130ea201543a9861300e6343c0dd801f02d618e40af8c4502b211240df80cb0b361bbc40c80ed03d23dbc6824073905e199c350862f0d3e18ac4cf8c1910e6016c044815f188a05645a68b530892331458f80cb0a5634e43ae859b0b0215fc7444021802a00740a68031097a394c1ad8355050624343a58c4f1a06008446888cd026a235c17f4015803a053401884bd1ca606241cc844d084e0d6c1a783550506008c4c7882d002a183c6e0866700e200846178bf5190204d40ab814f02a606fc369871d183205ac016859b0dde03b43ae8bd903d101c638986cf0d961b0c04d844902ae053c0a98c19005a166c377881918a21d7200aca69002a311c6e04015905a263c306861517a204d402b809b0dde206407681bf10e22d2c5138d7b03d202446e882eb002a3d2202acc491a1e18d46e04031869e0d5400e814d091236d4254803102f222ac61883970c5206f4044825900a71e0c4a44031803a0534141835b091220b4011898f1b6a115c1a7835500aa00c436c80530c26323c36486c30d8a2064076856110e22d2c5aa8d7b17ee1f3c6e8858b00e201cc051c2010baa3202039c34f06b62064244898f050620b44388b4b17ee16242c58b53163e2d245c98b550f9e1ac46da836f08ae082c0bf807302021f9415887ed182e0c5c189830d014632ca080c35b131e20b41a7881910e22d4c58f8b4917262d543e78b4d08ae0d5408081c3196617d42788a7b19820e9c566860b0aba135426980b11aed040638e8c7d12c21d7448386450c32401a039c8190b161ac44c78281098e01cc63e80fd182e347c451407387d63322038c095188a054c0ac82810996029406782ab05a20c4c3f28a7080a71b64416898f0c2201cc04a887316922d4c5c98b1f00e2014c07ec71d18fa1d7445886670cfa23ca038c0950c221b64451867d0eba1c74029c70900ad00c602a801d029a0a0c1ad8489105a008c4c784a91b6a115c1a78355006218fc0c58947072a22a46878c190ca21a4c3298089188a054c0ac8873041613bc0658b4b16aa166c6598bf70f9e1bbc40c80ed1f8233da018c01d029a0a0c1ad8489105a008c4c784a91b6a115c1a786130062014c622815302b221cc0e68b49172601c410286cd0202343a038c82d131e044438e83b280a706f41ca89468063184c02a801d029a0a0c1ad8489105a008c4c784a91b6a0d3c3338031012a21cc5a58b5317ee2c7c0388053030e08040fd816301a21d3437788190b121d742a1871d1a7e1b5c65987f50147143443040539832014c0ba8c8080e30814366817680ab36d4244801d029a0a0c011815f014601c410281bb0ca20152051c15f003a0534141835b091220b4011898f095236d41a786d900e6184437f86c7103221c45a98b1f014606f41ca893e81470d6c4c786670eba1c742f386ab038501ce36c882d131e184c0c581bb0cce))) (q (ReplayFast.packedGroup 6 0x12244168015132a02544398b5514a639945a58c57169a05d46118485006e12244168457002a265404a887316aa1f3c0be81a90bd63f0440a805b14a639945a58c5717ee3114052815b1b6a00740a682fd08961d943b68695005609946fa8af701d22f9425d41a9890a122400a8037132a272c0918df882fb00740a68db500e206a40be8166835306ac00e814d1b6a01c41b78485006e12244168457002a26541aa834f1d4a2d245a98b93163e06a402b871d18fa258469288b5116e33046b486dd0cea1d720d4c82d1d4a2d344bc8b4917262d2c62b8bf71af6289c40b89950dda048c53f8e850b1206a42218edb03fe14d440582eb0faa199c59f823d0e3a1c6c1ba8a24835700740a68db500e2121401b8489105a00544ca81ab174221940b38739095e0d541a787750eee205c5f486c90d4a21b41058b4b169a05fc62b81b18bea05d20d5c485006e12244168015132a016c04a8c2310e62d2c5aa8b4d18ae294c732817d095e0d3c757819702ea2fa20cbcdd90ef105d622188170df205d46f2417d806e308c02d8485091220b400a8995012a21cc5aa8a531cca2d2c62b8b4d1b12335c40a8de50df2110c0bacd451166099427c8af480e3049c62280a2806f00740a6835b00e212246da8485006e180466381731a26028a0b9cdb5003a05344da835b09860e343008cc7200a38bc05e817310be343a0b9c205035e1dda038c35b003a053426089b5136600dc0b980710bfd05ce099835b003a053425c8015200a331c66b8e2f00fe308c22a80bf06ce0a72038c01d029a0d6c26089b3136a00dc099868100a212e4377842712fe00542f6887b0e3a39dc698875d04be2c6458b8c5713b201c40bf8189136e2ca440b8b59106e3e4a066c4f515e501c604d8f8b019231140dd4037802a00740a6835b006e205c66b888105f900de038801500a21bb400e814d0d020d6c4c28baf080a1c7441e875d16322c7458b8b1b17ee315c57089e7172625e4066803718fa258445a88b711f223dc6a28427097236d41b783dd167d00de5c9845708de12e421389331a8a2bdc0748891136e34e401b83f0819b2b8441e871d0dda16242c586db1a4e151c26384cb1a021f5468f8d4b023a0c2c59d8dfe80e3005402886ed06b626140108823107a04d45e688130bda311403f8cc701820b3a010c0ed002a110c00e814d00e2130473984571b6a0e341c7836f02060084438812316962d4c0de8bf718ae2c7c333858b1dc61d7438e871b0c4a2892010c015003a053434080230e260a2c38e8021012a311403f81350bda062c0664103802a03b47428443003a05344af807310e204c40818d7b17ee0bac76e858b1a4e0064263810082072c645cb80fc820303b42218a2717ee315c36d893311362d5c5af8a1d13ba07240b981e880e703b42218b4b16922d4c6bd8bf718ae2e4c58f880b1dba16242c58d271dc624cc07e84c70aba226c5838ac880e303b400a8443003a01c40c4836d06de01cc4e2887116962d246bd8bf718ae32fc175880b1dba16242c58ee312661e4400c862311362d5c5af8ac5139e2744555855d023a3f9426d4073803a01c40c4836d06de061c0c58015139601cc389828b0e3a025462281350bda033666380c107d634fa039c01d029a00544e5868101da3a14221875d16322c5c6bd8bf718ae2e4c175858b1db63b8c7a189330faa006413b846f1e922892038c015003a053403884b908aa0e3460c8d0f0112311464084491f1602f40e681651abe272c2f6407181da0054221801d029a115c6da84ab06de01c44e288711696289c6bd8bf718ae0bac2c58ee3126608e43c8888b0c460e5c44d816b16ae07a450e900080e3005400e814d13961a0401080238eba2c647ce8d1080431c4c145871d188a04d42f6820b017a331a00ac01d029a008c00a897f137e26ec4d48195105a00840668101103221c45a98b1f024601cc60c81bb00e2199c6da84af014605d40b086ef020602f43ae8713041501ce0398023002a26fc0ca89a9105a04044bf80cd103221c45a48b9316aa1f3c5a58bf71af600844dd801d03120db407686ef06de37442c4817d095e06a40d5819716fe2e041b28acb116e31f44ae87ed0ab9065e0d48183032e3c6c4ae41ab81622caa0d4c7170d7a25820cbc18312c21c7438d85851025060e3f6890682fb0404066802101da008c00a89bf032a26a4416897f103221c45a58bf70dde162c2c48d7b1ba200740c4836d06de394c0c5817f00e626ec0918b53163e2d340a684b906aa17d453d817d024e060c0de81790c260734626820f032e3c320c1c0a50dde199c3ae8c4d0e3a1c5c38d81cd0b0a2cc20bec36f02fe20b440c8871169a17d453c8a7b0a86061c0918b53163e25e45aa87cf00163c3c00686670eba1c4c626871d0e2e31740fc84c720b6134c2f3832b116632cc452850d0fca2182039c023002a25fc4df89bb1352065401080cd0202048c416881910e22d4c58f8b4d12f22d2c5fb8d7b003a053422b846908de01cc03881891ca612e40be835480e3008c00a897f137e26ec4d48195004203340808123105a20644388b53163e00740a681bb00e2199c0c186ef0a0204d20bec18906da03b437780911e1e162c53d8cc10cce0cbc3ae905b18b901c660c81bb0cce18bc03886130ca229a2038c6ef00e21d74108871d0269) (q (ReplayFast.packedGroup 6 0x38f44178abf17ee32fc6628c151e4e1d7201ec013002a00ec3768037102a008c4ca801d029a00f425e84b913960d541a7834308222d2c5a68b531af62fdc62b8b1f088603b476d8a811e863744405809105d6162c2c48e19047a1af44848b7f154e29dc3e984db203a13e43248688807b004c00a803b0dda00dc40a8023132a00740a68427007a04441aa8343096a10445a58b4d16a6289c6bd8bf718ae2c7c4978933111e224447a84270dda03b422a8edd1ba20bac2c4838d047a1af460c81bd036205fc33385f50eba1c4c6564111807a109c01d8037002a004c40a8023132a00740a680ed08aa0e3460c811102ce063409981f9105e09ac4358e871ba5044600e814d002a00f40118455071a06f43338c19030e0e2c1b3801301da00dc01d84c11396109c3768815132a044409981ab053a070e1de88748357062c192853d179e1aac3018c650c1e1d4c42e897c82230dbc1b3842702220bb4694411181da20544ca8f7716962d345138d7b17ee315c4bc8edd1ba2202c17585891db62a0411e86bd036224241e38b7f11c622f453b403d802600ec01b801d029a0d3c66b8b29120a06240b081bb022204d201dc023003a053401d803d098212e40d58cd716521db40c481ba835700540098023007a1be400e814d0982220c25c803b174200dc40a80ed08aa0e344328c19037a1ce4352876d02ce06340fc81d918ca247201ec037002a004c40a899506aa0d3c1a181ab1106325c4168b4b16aa2d245a68a271af6315c3e78b930df203b42218edd1ba23b6c04882eb1dc608f40d885f508de33bc2e5803d17c106c66378f4903d106ae1a1834f06aa00ec0098023006e00740a684bd084e2e8400a8815132a1be422a838d10ca30640de873902fe1a9443a8b4b169a315c49788f519ca06c4656403b806e00540098815132a016c04a8c23007606bc0d581c3069e0d0c43a8b4b16aa2d3462b8a531cca073c3bb85cd0e8a20bc0ba41cf802a20544ca88751696315c5a68883105a05d20e1c1ab007606240bf8037012a02246408c2300fe311400a8013102a008c00e814d198e335c26080bf017a110c37c8883150e0a747968b4b16922d342fa8c57136e35120d5c03b031205fc01b809501123204611807f188a005400988150046265400e814d02be17ac26084b90386220c3b284270df22d245a6882b136e083c75180c90bea18b201dc0891902008c00e814d042200ec0af8765098100ee00e80891902008c1088dd7029a35bc687817906da0e6461180950ec600dc00980150e8a25b45a58c57169a20ac6228449017a2654663832102ea0d0a009c023003a053400985f71b1200ec0448c4502b2054c0d584490422032c6eb8d6f0e02343c31c859a835700dc00985f71b120d5400a899500ae0d0c417834f102e21b45aa8a530076016c7328fb7012a2d245c98b4b18ae05fc0c581af17d2110c76d84b31d3e3b8c38989b71a4a29f201dc037002617dc6c48355002a265402b8343105e0d3c40b886d16aa1f3c5a58c571692008c00e814d17422fa474f81a908863b6c0b18ee3020e32e4677802d02fe0624101836d0ee20dbc3528a7b136e2bba016c5f702c632045d08be9037630646b78bb5005a2fd4369859a8027015c0118015006e265400e814d0de206a401d805b01120254622807f1846320433e80a50356062c0c4836d06de070c5a58b4d16a6289c6628979163e14ac294875d09e61c4c38e8715041e18940df81cd0c26185428e801303d2109c221834f0971070e6698343053a33a416141ab8cfa265404d821101921c4c3ae8b1d18da334c1a182831cee272c4b341a981e21d340c3812d1b4d05f61278c7a807705f40b08c81001a041c0a3867d006e008c00e814d0972109c59680150de2015c4ca841116962d245a68b531af6315c65f8cc5163e3f943ae87130e2a00ec5948189183206ec534862f1d6500ee33e86f1132a205c76e89331db62cbc576852b179200ec5f6417d802a1bc402b8023006e26541aa834f0686205c221882f10d62d2c5aa8b4d16a6289c6bd8c570f9e331458f8edd125e3d0c76d817d02c6041c640800d058210246bb417d80ae055c2f9867d0eba337c38986bb0e32083c57681bf17da039c5fe4023802a00dc4ca8489090a20b40be8023069e3a945a98b1f0352015c2fb85f30e3a19f4378875c8353008c1a78485006e122441680151d4a2d245c98b4b18ae35ec40b84a906aa36d422b8995003a05340d486ed01da110c771853510160bac4998edb1a3e08e44458c7d061e0e5a0d4c023069e05f42428037091220b400a8ea516922e4c5aa87cf1696315c5fb8b4d06aa115c4ca85fd0bd63f0440b80ed0df205d467b815b8b9617d2011c17d003a05346da807106de121401b8489105a115c00a899502b605840688023102a1be40d485fd0bd62e8443286b110d62d2c5a48b4d17ee2e4c2c4858b0502151c2638d1f0faa34044ae8727158235a41368af48353005400e814d1b6a056c0388161006e115c244848502fa008c37c8815105a26544e580211bf1008e068882d132a015c2fb80f9028e1c7433e86f1102e110c011415b82fa36d41b78485006e12244168457002a265402d8095184621cc5aa8b4916a6294c5c98b1f1cca056c02b85f70e3a31f44b08d25116a23e466088c082b700dc611805b090a) (ReplayFast.packedGroup 6 0x3c342f2856b0a621742080ca0d0296041c08985e51e1a03f4523800d108215ba078c0510cce01c4072881715b62c8c2c4875d0a861c4c38e85e5148e14c442085d080e3039440b8e8500ea38e42658071140a292c0a58e651f6e3812038c0e5102e01d471c84cb09923a146bd8bf719f6162403880fd16461d7438b80f081fb2834529814b1cca3812078c4c700ea1c6c62e8c1314f604347328f2b029501c60728109055e153c0a58e19140628246388b1d06220c544ac875c806f184470e4023802601cc00980231b6a12244e2801d029a00dc6168071072a23cc01e88850cb608b44bb4071938a00740a68023091236d401b8c2d06ae1784009848508ae005464d81bd007a016c445805101ca205c22186f9019e28145018d7b17ee315c63882eb0b1624cc4988019047e26144a580711aed033e0a5822d00e3044c5d14037871a0e3c64d803c8047004c4e2801d029a12f40388367071a0e3c0118c9b006e01ce11686a680e300740a689c5097a178401dc455002900de47987b910c5008e4e2801d029a130401086a7110a1e72010c22d002700740a68013004600841ad89c50981008601b80230026027c00a801d029a00844bf899b1306130425e879d08aa057c1c681bc8043004c04f8015102e21d4009809f00e201cc01b8023002a110c40b801d029a2d2c5aa8b49004235ec5fb8c570f9e2e4c04a895f1dba06ec0c5818906da0dbc48b8f0f071a1ac40e68127097a361c1078855105a1c4c36587490de200ec692893313c6186c18082ab019e034407882eb0b162f9c00c810080e700dc0118013013e005400e814d06aa308c25c81bd071a1152010c013013e01c400a881708862d2c6bd8edd006e008c00e814d004206f40dd818b03120db448b838d0d6212f46c3885500e600ec03780650ce619a45f0402180422d4c58f8b49197e2d2c62b8013013e01c401b8023002a110c40b801d029a016c622807f02a605640af8073097a11541c6838f06ce326c68788f3206a1eb416888630fba1e742af87890de220bc17f892f11ea340c38981fd0eba033c0ed86730a8623fc4808d010b5d01ce5aa8a531696315c009809f00e20054221881710aa216c3788ee313c624cc01d86730cd227f44e88aef15122d5c7eb8fa307be0e7479c889a80432d245c98b5514a62d2c62b8013013e01c401b8023002a110c40b801d029a090c26084b90de2216c22a838d125e20b477189e306de06f4010803b00b6015c33986690e3a35a4577846f1fae0e7c4b14071806e008c009809f002a110c40b801d029a04cc1a18283048612e44bf885b0de211541c6836712be343c0de8187188a308c052829d10ea0aac0648b4b16a631346bd8c57163e0b9c1718ee3125e1d74076823f0ce619a402b882b0b2d00de00988ef006d00ee3788443102e20b44388b4b16a62fdc62b8b1f12661d7438e871b00ae041407683810c4a162a01bc0131abe1ac400a86a70de21aa43338023013e110c40b801d029a130414184bd06aa0d6c22a838f13360dbc2088b4b16aa2d345a98a271af62fdc62b87cf198a2c7c76e892f0eba23d43898d7f006e313c68188c90076015c66f871905fe1f940388dd3055a102407382e31e9a0c4a038c90916fe2e0c4ea816f1446039c0e481e88077266c378881701da1c340d5858b13e601bc0329002806f25540384023802a004c04f8817003a053422b84891b6a12141b780230316040c4c286f1007600dc01e86a900e201441ad89d7004101c63788985102e20b4438807316922d4c02b8b93163e03f201bc01502061bc424489850026008c0c3801d029a36d40388485013e205c4e284af105a008402b874d0e3a00dc0b0403b802a040c3788489130a004c2428db5013e110c40b888b071e24cc01d8b8f105a3f12081c013004608140c5801d029a36d403884850912027c00a8443102e05cc42a86a7130620b4438802b1696315c499888b007b411447940239b6a008c0bc8013003a053401e84af02061a9c6eb8d4682070054009809f102e110c2448db500460e3401d8983090a20b44388b4b18ae3b8c0b586f10206015c082c0ed1449040e00a86f1007a12bc009809f102e12146da8023071a00ec2448983105a21c45a98b1f16922e4c1ca8457003a053438e803701fa366201ec013013e005440b84851b6a008c1c6803b0912260c416887116a62c7c00e814d1ce62154378802100ae1c7401b8f330eb900ee009835b138a39ca01bc485091220f400a86f1130a36d41b784570026027c221881700b6025461180371a0a2d2c5aa8b4916a6315c5298b93163e31f43ae810504c2269201bc0150de212244c284850026027c40b805106b60082011c01d029a36d4038836f090a122422b8013013e005422188171832343c62286670d4e357c4c286f1039a082c38985bd0eba20f458c8b1d18ae31b44998cd3111601444e281028027044401e803b0026008c00a8037132a00740a689cb09820a0c091834e822300ec01e80950cfa0224640803700b6004c0118015132a00740a68111097206ac66b844b0c061d0a0d5c6ed102a03b443a8e3916962d345a984c717ee315c6628b1f0b122a04294875d0d7a169c3238732822300ec01e80950cfa00dc03f8c4500b6004c00a86ed102a008c4ca834f0686057c43a844301da157c5a58b49169a)))) (q (q (ReplayFast.packedGroup 6 0xd24230882d013233d4052805b183625fc0098073002a01f44398b4b16aa2d245a68bf7141a2e4c662805f0296041c08987630142039469380dd102a16242c58457099603c44ef8b1481bb01c400e814d01ba0842078c4c7105a1f5435c872f0c8203ec29440e5802601040898763013233d40388073003a053407985df0ee2108434640a18db21be4839409980e201cc00e814d0b8606ea038c013004601040398015003a053440b844301c201c40dd81bd02fe062c0c4836d06de3c3c0bc80a50c261ac4010807d199a02646d28113132a2d2c5aa8b491af6315c50682eb1016374c76d814b00be003c4ef89cf170a182c51989b701e1026600e814d00e601c40de81bb03120db40bc818b00260384011807d199a375c42a87730eee18145f4407180260054011804100b633d404c80a5014203944c1807081cb004c11680a109120a941214071845a0384221881710ea2d2c5aa8d7b17ee315c506880b0296017c08983b10df22a042c4858b0d7a15740388dce8143004c04c8cf5014a008c00a805b045a03842218817008201cc4ca887516962d545a48b4d1af6315c5068b93198a25e417582e71016052c02f8309060a041c08987630142122444182111b9636e465640a18ec6110c40b8c571db63b8c12280e5020a2c342ef87710db22fa47a1863f0e5e1f52020c0730046004c00a801d029a121419e84c1097225fc21380a1102e038422a838d071e06f4687805b19ea021404c817f031608b40528139150e21544418b4b16aa2d245a68d7b18ae283466282eb05ce3b6c771814b055639dc2dc810b021e010479687630a4e073406584c50c2632cc3b5863c821703944ff81251d1a26dc3f28aed17da00641238d010a4d039600189fd0cda01a2050c33d090a01cc00e814d1a3606246488123037501ce00980e50142008c3ac807281f720b44ca80e30df2033c69384cb098e3ed43ea864715d9033e40a80e3162502860398023003a053406780a1067a03ec0858d1b19220944091ccf502720b0c196410b80e6008c07d80cf003a0534050833d0972109c2608015132a004c333881701c2115443a8b4b16922d346bd8bf718ae33141758edb045a01a46b78bb50d1e220c3b68123035e33d408580c317e9048e358838b071a0dbc6948c19064a09e40bf82d918221e241248a3313a226dc0a09057196503ee07280128143004c05080e5845a1a92050c013045a028206ec1891a3502860398023019e00544ca80130cce00740a68d6f176a1a6c0508da516962d545a68d7b18ae2834662897901ba0db4281836f102e110c0708dd11dba0bac173880b00be01a44ea89cf01ca2dfc51980f19806092206ec36703122fd410881cd1606050c07d8c1881431a6c3478bb51ade033c0398023003a053406e80f118360d2423085c30eda2fd41088c190da604fc0508c1118ca0c9443085d081e32ed43588073004600544ca80130cce205c22180e110ea2d2c5aa8b4d144e35ec62b8a0d198a25e417582e71dba202c76d805f00d227545f68a1f142240046b281e90df2372c441824501c901a603480190a5503965f28e9d147622dc124878f11bd033e011801500e62654009866708ae12246da848509020dbc41680cf102e110c0708871169635ec1758239045a1a9467681051b9612bc0398023002a00740a68bb50d1e177c5f480dd05520c9463282850c96218409f8b3481bb2ed46b78cf50276042a067c481090a36d424480730046005400e814d1652306c1a4824d139635bc5da86a504f633d408580c501760bca039c073002501c600c80708153187c447893280e30374175403b9ada0832011c01d029a008c1a8803b05f9008e00e814d00460d146f4803b804226d2011c013045a00740a68071091226cc2608357097a004c01d838d0046016c5db81bc807700740a68489007612f2011c01300e226cc3a2801d029a12242608357097a01440728023002a0dbc1c680a9140a033c0a58ba110ca30640838cad0daa083a054c0510df21d140728817015235ec62b8dd3150203c447a8cad1a1d033e067814b035e041c1084071802601440728015004602a400e814d00e20d5c01087e9136a176c03e8d55084e332c22b836f020a2814088805b019e052c6b78bb5020e042a088c38d071634a41928f411831017e086805f0295041607286f91c7a205c6bd8bf718ae3b74175880b0b16162476d8ee3003209245198ac5151e273c4e8855d107204345a841039b423e3a038c02100e104060c4836c80e3004c0288015004602a4072881702023a1403889b51746044c41e81030eee272403a814b140a280c6bd8bf718e232fc67d858b0b12349c67784c70a8a352c53d872715dd040e4da8ba300a2004c0728015004602a400e814d0e26375c2218615020627243bc86351a1e06f410281fd124d040e03a8f651c7a325468e8adc8203014437c801480e3014400a86f9002601440728015102e008c0548e8500e203c44488ad881e31a94028866701ca205c5db8e39098e132c5da86b11ade03f45618adb0a521624278854301e2052c08381130bd232ca078c81700a228145038a4d1cca29ec7a48aef09e60412038c0510152039440b8e850cce01c4598869f01e2299c3e78cfb02020174033805101ca33ec3338149020620f471f8cef051a0e6a081c2a1148e) (q (ReplayFast.packedGroup 6 0x30bc1b68b29071a0d7c0de8d0f03162fa40058cd90c0a050424e820f0daa0752005c009091200740a68021110612f43a280730ee630bc1b6838d20da06f2004c0210046004c0208073002a00740a68983001620b4004805b00ea019c02e81bb037a2e840388189000e02941b689df17ca0dbc4328179159e21cc3588739039a2d2c5aa8bf718ae1f3c043881501c61be42c4858b0076041c7368cef003e11a453d403b8a8620b44c1820f08ae007c2f1855d0bae1f9483f401f8df2044c2a3831919de29c425d8d8e801300840208073002600740a680090c22062c5d0873f003e00ec04e8cd9008e3d6a01dc03b003a0084004873f031618445348457029a2e8431f800b008201cc0118013002a171c2f78a130ee2029436c805f020e044c2b1874e80bf20b44c1887316aa294c73287cf141a2d2c62b8a8b02960c5c13280e101b6077c77487eb058900ee00e814d00e60024342836f00421844306800b004600544c180130082017c38790530226033a004c023001620b400a89830042004c0208073003a002401d817f03120db41b7807d08ae0804047881501c61be44388b4b16aa2d345fb8c57141a294c3e785890b16052c2a1810d0226017c2f187770bae12bc25588550f5617d443087e50ff2026414983130472006474e82f480bf038c4168983102a21c45aa8a0d0296044c08686f916962fdc2c480b10b16294c62b8a2700be132c0eb86b713be278c567855c811f2fa43b9877110aa1d642f7407d803a00ec0c4836d06de05fc01080730046004c004800b105a00544c1804100fa083c0df808f10e62d2c5aa8b49169a289c5fb8c57141a294c02f8be90ee61dc442a85df0bea044c4db814b01c2034c06d81e103be3ba44f18a711f260b1202fc81501c61be40678d270b16017c08484cb098e273c5f28bff146607a422184bb04c240aa047c02100e6008c009800900fa083c00e803b03120db41b7817f001620b400a898300820534047810d022602842f187710eee2fa43648855102a038c2dd861303aa21c40d38633017a032c0648dbd16962d545a687ab1af62fdc62b8a530bea21842c587e501320a4c11c8019072e2b9c2138e9d05cd0266071826515ee10c407e84d71c31023e01080730046004c004807d041e00ec005882d002a260c00e814d011e06f450980bd0196026203ec03b004201cc0118013001620b400a8983003a0534083886900fa023c0de8a13018e026604c80e31712365204ccbe912ea17bc2cd408f803a06241b680210046004c039801502f2033c043c5ef1fe501f60398107008200840118013001200544c180cf17d21dcc3ac8854807701cc0098009008200740a6801f037600ec039801d029a343c010802300260024005882d002a260c22b8db506de05e41c683910c2601f4257887316962d545138bf7141a1f3c043814b062e0344070867e810f008c020802110aa01cc00e814d1a1e05ac0dd8013002a041c089820b014206fc0e686c914261dc42ef881501c6162c0f484cb086203f203ec9830ee62fa4364820b020e033a004c02100e600740a68dd70012405c6da40098026002c01087630226375c011801513060104039801d029a021c687801f0376002431c863510d2011c58180c70186027403e83b90ef2038c29b40878026002c0108763022602643898023105a00544c18041003a05340bf8189030e0db4594836f097a21543b08cb5019e2d545a48b4d1666283465f8b930bea052c2da85b71a4a034c06d854314f201f45f684f712e90026009800b00421d8c0898dd70e72008c00a8983008201cc00e814d1a1e06ec04d808f00aa18e40ea800919b202f4065807d07721de407188a680fb1d94067859a801700840208073004600740a684850016037402d8a13010e01f416181390672090c316876311ae3a3206ec1bb174201c40c4813906da21940e68739041d01f600980e1002a205c06e8b55141a052c020801301c2005440b844301ba2d2c6bd82eb047a0b9c057807c81bb008c00a898310e901f62428099020e083c0df801d00160534039820d03120db401080230026061c07080150886205c4c1804116962d245138d7b18ae2e4c17582e71f0e3b8c11c82ab0c5a01f442a84b51db6039440b82e7130620ac08789df17ca182c52c8727080d01f600980e1002a110c40b800b0046260c010804100e60ee43bb8c75021e178a005c485004600544c1802100260104039801d029a01d4005836d00fa205c22180e110ea2d2c5aa8b49144e35ec62b8a0d05d60b9c0a58239047a0aac0578107011e05fc0c38099041e06fc06e829d071a12d40de877319b21b240ea40dd9dc612f442a8edb01ba0396050893303d2222c69b40dd936e043c5f04099802603840108041004600740a6865d0ec5023e687821102f2375a03ec3390ead002e0208073002600740a68189001633640dd400b803a0534039807106ce12040c4801f1b82002c30780471e2901c60dd8f0f0201010600980711836010411688548083004c1168023002601c460d897f06920104039801d029a1184416807d01a2038c43980e516aa2d243e78cbf011e026425c8d1b0322112c0c48dc11a1e183c31c8a690e261d9418185b481330d2422b8db509560c5c126867e811f026404780711cda1d8c06e84211b6901f6011804100e2) (ReplayFast.packedGroup 6 0x1f203dc82b132a21ac5a58c570e5a11ac238807b0c0e01f63798d4480f720ac4ca886b169a25e45a48b931696315c03d86e100fa256c49588b51a7901f6492895311c2237c1e8866d1ad101ee415899510d62d344bc8cc51696315c49789e31a8a23e4680866d1f3602b429440719056205c4ca886b169601cc5a48b93197e315c5fb8d7b0e5a110c01580ed15023b8c76d858b11f61f9c6a584cb08e2046c07f406780aa20ac0028817001200840f5899500be21ac5a48b931696315c1a1872d0982110c10d84571db617f42fb80730fa9017e0108343000a00241fb8c2300be1d546e484c11c4a326202fc02118460fdc002881700aa20ac00481eb132a272c3b685fd0bee06ec07686f9088605fc4358b4b16922fdc62b89b70d3a33dc6a284f5116609c457940558012008402a8c2300be01d462f405f80420154611835507ee001402b8815001207ac4ca8473105a21c45aa8b530f9e2c7c033885702ce041c0958319004e15ca02ac005001200840f5899500aa1f2c2f5806713962c746f68c6d08210156004802103d6001402b8815132a21d45a58b5516922d345a98d7b17ee315c3e78b93198a2c7c033805f08e620b439585b100aa01c436c86ed0de61b845768aef00e6040c2e28713022a1dc46098bed0cce01bc295407389923e32038c473132a20b42d8881510ea2d245c9872b169a25e45aa87cf1696315c5fb8c6d00e21c94039892912661f644a8843f0cee23841e38d6880e722344478aed0b8a04546098bed01d6162a038c473132a20b42d8881510ea2d245c9872b169a33145a58c571ea234944b088b3116e351421f801f14f235a408a8ab317da19dc2678bbe80cf008402b80050012179c2f585930e3e30ca02fc0210686015c0028e2d01a22a0422186f911f623e41738cd50b11015602b8815012a2654239882d10da2d2c5aa8d7b14a61f3c02a8a7f19f6374c00f8119022a017c18982e504c23d1202fc0571af633ec02f80031d3a27dc03d8e6480bf35ec11e8912803f265440a882d10da2d543e78b4b062e0c64677801f04c6386474e84d71f190156416810702560c5c18c801f19720034157826320a2000c4fb807a808300841a780f902d100de01083431c61006e1578f451b663a5c564836514ee10fc1e8817107050016004802103d6006c0338071000a0d3c1ad8037023e1cb4416898908e616c44398a8b16aa2d2413287cf197e2e4c18b801f197216d43958961055e1af402040478cea1b9c3ae4037807600da020c90716fe27543e98a77112613645b2400580820024002805f098500160398071003600240338473008200840f584ab089a113c7298ffd0732001402d803b006e1cb408f807d008e180437e8055110d01f641e8989196a2d545a48a530f9e32fc5c98fb7197216d44b08cc10d7a2e140c1400580120084020806700e6394c255844d1ffa268c3b78005000e05a40b0814500eb086c2f540738012017c72c40718012086c0108c2306aa019c0208009138200dc26184c1089a394c4d18ffd1da61dbc0b0406780120084711805f84362702020c021029a0fdc1f280410112311403f805f068611e446a82cd03360cb202fc02100823114052800903d60fdc02d814d08060efc00d805f131220b44398b5514a6248c14b82390a75017e0108041012a0fdc00d800903d641d410d835b0c02354401b4041829a111c1fb801b00420024020834f00be41d410d82d71c46396420c80f5083a0a1a02fc041029a100c00d8009004207ac4c4803b138200dc6f6872d105611cc08f8cb516aa2d243e78cbf17260c5c2da89610fde02dc35e8183057a017652d8b8480830024020821b07ee011c004802103d6006c4c4814d088e100c1df89c10ef6155c711872d1056047c669847316aa2d245a68a530f9e32fc5c98979062e40944b082af11ea248c4a085211885011e00d8009004207ac83a821b06b6388c300877b1aa2155a020c3ef00420024020907504360d6c7118601184a00dc0b381690d1e063c05d814480831b640a6840307ee006c004802103d6262410d89c1184a1c14711863f01da2064239882d10da2d2c5aa8b491af62fdc3e78cbf012200dc08f90251f82010439681b8808322cc45b8a7b156a1a742834037804217ac72e40238f560bfa00ec8b1189d006e011803b00361bf4514401b8042384c01d802306b600241aa8343069e26a400d8c590eee1dcc30989ab0bfa17ac36c863f01da206408f882f1a0a2d2c5aa8b49169a2fdc3e78cbf198a33dc2c5828104c63f0466f86191a9607d44e9401b8012086c38980230042384c1ad800906aa0d0c1a78741003a1cf408f882f0bee17f430980ed103218544378b4b16aa2d246bd8bf7197e16d441a85b70a8a152427984f709ea34046098cf71b362d0c7c3806f03ce006a011c0090046086c70f40238012008c48680368047384c4d48023095200ec5da86fd128500ee10d800880470084709835b001207ac1aa8343069e26a46bf8c4f1a0622c432a87b311a60e641f284bd084e008c10d86a48047008c01bc21b1769008e307803713561bf407688190aae3a2447482650199008610b8008803f0ac44128316803b220c74f8777002b1cf461240139c320a4a005c81520dd002600e814d0026008c03980410042002424488830e8a12f43b987770982))) (q (ReplayFast.packedGroup 6 0x18045f887ab006d006e004800b20ea00841ad821b0c022fc43d5801f003600de6f686e910ce1fe401b83f71846395c4828168806f0084004800b20ea37b41ad821b0c022fc43d581eb0fbe0254352816702d221a4769814d1a12111417a401b8012007c396800b00a2001437c907500420d6c10d860117e2208c0f5844301da00dc5dc83411c7a006c56f8b9700822e445c78a6715ae0b9c04885890b1602dc2638d4b0faa046c23584711d01010607686f9088638f43968edb1a9607bc3ea401b81da110c37c8d7b17ee315c17382eb182e16247718edb150202dc20682bf047a29544ea8a7700ca046c00d40378016014407680050886002400f872d0df200841ad9075043618045f8882303d611cc08f8e85006e35ec62b82e71dc63b6c4ec87e7173e2e6c3e78ae10632352c1d18c04806f0024239800b00420d6c83a821b0c022fc44118051000a07ac5358b9706323d4412f87a5116e2bdc5c88a6705d6385c11c83f718460aa200fc00b00a2001437c800920ea00841ad821b0c022fc441181eb01723ae4246884d088603b471e811f003e29ac56f8041006e2e445c78a6715ae3744405809119ee386403284f71f8207b40224037823e010407686f9088638f476d89331a961c8c57680430b89007e08f80ed08861be46bd8bf718ae3b741758dd1101616242c58edb150200642a2890916fe275453b8065003719b46df400b800a002401081eb132a006c00f88170886002c01b882f0436220c02a86f901da36545a58b4d1af62fdc62b8edd05d6374440585890b162a044ec893300321514448890916fe28dc4ea87d31d2a0d94124826311762bd202ac5f7127100de010800b000a007c40b801b001207ac4ca803710ea26545a580670077315c5fb8d7b0886205c37c80ed007500de0058005003e110c40b801b001200840f58995006e1be40768875169635ec5fb8c5700770b9c2c48c17150202dc20685451212017415f400b800a007c22188170036002401081eb132a015c076800b0686121c42e813703860cca005c01f0042015c07680050df2110c40b801b001207ac4ca80750076220c3a0888700161ac45a58d7b17ee315c6e88edd1016162454089090aba2b345c1404388da119c69e40418e5233e200fc021069e006c01d846080370014004802103d6006c1a7801f1bda272c02085f7001200840f580050036007c6f689cb069e01042fe805510561cb44ca881510d62d2c5a48b4d17ee32fc5c98cc50086017c0688e0f00661be46fa8cf709ea1cac4db81f32049017e62b8bf700420d3c002800903d6058437c810711aa16dc2da800d09ee13cc2a485451b36304c67b888f0cee3b6c0f2862680872fdc004872d000a00840f5805b188a029437c80430236017c2d785290a4e15143368c1280bf046c37c8bf70b5213cc0e28c130b05010e2db85b509ee13cc2a28c1319ee14ac07486771b35010671684ed01de311200fc01b00aa20ac004872d000a00840f5899508e6007c611804312c22e6c636803b1b2a00842fb80408087008400481eb000a015400d801f18460fdc08f834f10561cb40218b9b15c216d403885490082017c2fb4071801200840f5800500aa20ac0218b9b18da01c4396811f15c216d42db8b9f0f9e23e447b88fb08e6006c4ca807d00e60c6c3d3807b17d501f652c807b959a36542ad4043800a23dc47d8009004207ac02a801b003e047c239882b0e5a26547a8872b116622dc0218ae5197e28c43e78b4900e222943bf8a1513c2296c03d818504e607dc18d80b3057901ee0028009004207ac02a882b132a010c65f8b490036007c611834f0066383c0b4886b102a019e10d85f68087002401081eb00aa20ac3968005132a3d4445b88b308e61cac47c88f711f6006c00f811f0b6e16d403d8a19008629bc6388a2f1692019c038818517d607dc566886b016a20542ad407b800a23e4004802103d623dc02a882b0e5a26547a88d5d116611cc395801b003e308c1fb834f156e1dfc3058789101e01c45a580670a0e13343c98239113d010e4f08a5b00e60c6c021827280e702dc15e4071932a203c4354067804200240f5800500aa006c00f8c2307ee0d3c01984f71c1e05a42fe805f9396074a00fc11f08e620ac39689950b622a2c208826504c22d545a487cf197e2e4c18b85b70b6a349439589610fda02dc15e8a5515620d944ea87d30a0e09042688b668037015441580090e5a001401081eb132a205c02f8473023e21c40dc8e1b16962d545a488b5116622dc6bd87cf197e2e4c18b8319197216dc2da896109d21af46a180670036007c67d843f0afa27b2033c25f055e0014004802103d60fdc1aa8c23055209cc59c8239147e2a8c5748db309ae2d9a02fc055000a002401081eb0686017c01b8e2d01a2019c1fb8c2302ce04bc46a8027004a39f2033c82b102e26544358b4b1af633ec5a48b9318ae2fdc39684430df23b8c76d853505d6162c3f3807b047a136c555855480bf00840028055001207ac02f8067077e0534201821b1056205c4ca886b169a25e45a48b93197e2d4c5a5872d0bfa17dc7cd8f9900e61f5403d8471087e33046b4860b0dc215142da81f10d81019e02a8005001200840f5805f00ce272c3b687650bfa01c42fb407b905626544358b4917262d2c62b872d00f6258c39587d5116e) (q (ReplayFast.packedGroup 6 0x29a009cf450025029e4dc87c0809701440178105013e012c1ae8d89045e17da025c051005e2674082809f102e21d45a68cc516922e4c65f8b551542294c5a58c571af6289c21c8057026604342fb86a7206e20ac0898ee3009614ac2948cdf09e6029c06a810b05ce024438980b30c4a00ac0f440a789e610e440b80fb07820f2c0538713005624bc49986231ad103ee14b8295094e08f41d08f2e814f13cc21c88170782128c07d896111f6039a025c051005e267404f881710ea2d2c62b84390bee40dc771805710561a9c5a48cbf1af6289c02580d50156029c08582e71f0e16cc38980b3056e00ac680861d03d1039e5f28f4501ce0baa089c05700a220ac0178875169232fc5aa8aa1169635ec02d80ad00ca058c25380d10e9a03dc22b845f08b60bac0c38f451a82042a086c22f005d042e05585b5014f02bc05382e6815702ac05b82e6820b08ac01740698d4e26b4810404b80a200bc4ce881710ea2d346628b551542294c21c8037052e0a54253823d047608fc22f845b14f23cbc55488ad0a4d00de4ce882b10e62d346628b4917262d2c62b83c10796128c2528037016219144b14037905600dc30b86871ad22bf44b0872113f900de4f180370c32186c2938933125a13d44078dea806f1a1c6b48afd158e30e2017c00500960414017806900ae00dc38289c10bee1de454a87750ca21abc71388cf1a6900de01b802e80d3085c017c105009601440178069133e262438285f70cc901a60258051032a00bc02b882f000a04141ed868300ee360c6698b55169a294c66289790a5623946f88019021500be0258051032a041407889c100d212243a2802f06be13046958e53075a00c41d7402f93821c14002844f1d3600bc4a184bd07122ccc0188193080101a60288005020a0f6c341804b00ee26244168d8310e62d545a68a53198a25e4748806911ca37c4085c37f0213188c76c410580ba0014082804b137608a43e0410580a2041402589bb02120d7c10b80988213012c4dd844f01e21c148278cd11142085c6da8dd70ee623b425e4105809626ec0028051032a042402b834302161c1408285f70eea3a3c71385990f3e05ec0868d2b021f13042238ba8821b11e423f8dab1752394c4518396821724dc02841098096014410b8194820b211c42c84870462210c60e890f0925040e3d087dc8097001403b8051009603cc4ca868307b602e402b8411105e2d2c5aa8b4d1b06294c66289790082377c295866f1e32239400c8b2f1de639d447e8551154a200c3f982b914e503ce02a800510aa02e410a87c08097017402a8485017217dc1a1813301e6328c3a680f901ee012402584bf08920c9c19641018062313a07ec85501721f0207dc4f516d23cfc18f404184c2371a003c041000e001411280f38bee04cc1a18164800f1c040208dd70e0a03cc5f4863f0df61b64028899d044e08ac0c585f700ae04cc7ad820b04223abc1648163000e02940658497138e205c02d80950b3a20ac43a84c509de2d2c5a6878918ae331449789331dc614ac30d859680831bec3828be9042e086402b85f700a20d0c0b28169020e04a45e5859d0a862f1c3fb87fb0ffe0bdc40b80fb13061cb4415804081f7121c4418fc881e7110c21d83391ab103c61198237000901861318061052900c65fa8031084629a2072c45d0782129a071ce53119a120c62740e1937a3abc612819681b725fc7578197184a261c4cc86a70f39034e30886a70e722902066c40b016631ba05ac0b507960f3460080b506ee0dc406640cf810a061c0dd40cd933a205437c85c8816b0dbc1df800507a60f3c05a80551b6a2154061c4c101770d5405cc225000902d600283cf07a60dbc1df803710aa02d46d5833d098102d600283cf07a630041df800507a600dc42a83cf042e0d54260836f18fe1be440a8983105a40c47d140b189e6190429440a18d4e3faa04ec35b013330b44228e52811f01b471940899056239a043c82f062d01f6483895c80f70cec6cf407581d63af2039c6db2012162a004c01b052e002414a407195562962033c0eb01b22f9202fc09706aa179c0b3813500bb0854002405584520012022c34f0596179c70680f5151a04ac0b340438a1e0662020c8710b6a2b8c5a94037843e0012010c8550d461de200fc8831039006e1e78e5e80170fe442a84c2801308fc70c4005800a007c40b8009001641d4010835b043618045f8882300a207ac37c80ed0036260475c848d1d3e213442588dd023e1e246ee805b188a029401b87130e6e25c438784c10c2a05346a58ae514a6100c7328b5a806f0084004800b00a20d6c10d8601003e41d45f881eb000a205c00d8981109a212c6ee8c45014a016c46e8789023e3ae424680ed0df2208c7248777110e38e46df81b30d62131c60984c115da337c22b903b0b89007e00580210172007c202401b8016014400286f9001241d4010835b043618045f887ab104607ac00d8f5d080a212c4278575088603b42398e850f121f1c01b8167020e04ac2e7800d1c92221c6bb86b114d629b46bd8c5712f2202c0ba83c7167d00de07686f900b60224622807f02560594060803700821c4c3bb8cb30d1e145a020c4731ea225843ea88b3116e23dc44788a515b229e201bcb97173e2e6462b8a531cca05d200fc009001641d4010835b0436) (ReplayFast.packedGroup 6 0x1c2f781bb1742061c7f98519164d035611780f1068602ce0038146814f001c3eb4085810a1d8c0a080070bba029c59285d6814f001c813408581e2015a025ccc10efe13f43d380fa800f012c0028215000d01b60978166809708640034039928624345da402d87e63cc2003c00700b200b41aa8055023d00b602c8085000e0144025822f0bee029c08f80b313420cfc231882d10e62d5455084a7077e0f64036802d0e9a053c0d48187019e35bc762402d80da08bc0038059023e0214028804b014e268419f85f70166118c416887316aa2a8425383bf07b2308c5d083cd00f22d3466287cf1bf6015c0b1802d020e320410183170632003425980391d3901b60038059009608bc053811f010a01444d0833f0bee02cc231882d10e62d5455084a707b20efc61183cd00f22d3466287cf1bf6015c03681630e9a03dc0c380cf1346106c42f406d820e32041008cb9062e0c6400681bb14f60abc5f280398cce13dc01c85288097016402b8085000e01444ce804b045e17dc08f8dfb067e205c2088b4b16aa2d346bd8aa1198a25e403c80d50d060f640318123094e2fec231845914f2330451c8b6b023201b477e411984923a7417140d5810a01444ce804b000e0164117811f067e10445aa8aa100f22d344bc8cc50f9e2d2c62b8d7b00ae20bc2fb8dfb102e308c08489c70e8a04640918edb1dba00d453c8a7b155204942538bfb08ae04a40068c8101aa058a094cbe509ba13dc292412580b208bc2fb80071bf6047c19f805700a220bc025899d08222d2c6bd8b550f9e308c01a8085102e04244e387451dba315c76d8b4d12f22a8403c8119024633141df84a31742004425986b1176900d640b8c1f0776374a008c82f14f229ec4fc8aef09e614a43568011006a2f9401c83188233001c02c8c23023e014419f8411169232fc5a58c5700ae20bc2fb8dfb102e0214333866d09661dc40c58ba10db200bc499892f08063b1469e8119020e1aec2da412391220f345eb4079878611742534035806a004403c404b80a2267402c8057010a001c091882f045e17dc81b8dfb08c6205c4388b551542129c1df82270bee308c353804b17421d34259832302c5048e0038059067e08bc08fc5f71946333c040874c82370cf424283f9044104364078fb882133abc5f48196820b0c64253825f077e0aa2042c007084e0164042800506aa2794177800700b2021400284431bf608a42fb408580b2001c11785f7086e37ea02cc22b017100de09e8279066e00dc13c8187027a021402c8ba10f5e144a03dc6a70ee5012e1fe86a7019d00de1f9802f09222222017c3e907e60db2003c007043200ba003c007005e00dc1eb805113420414025807b016204342fb80b281f73a7418a407b80a2041402b802f006e26840258cd3169a25e4662882f000e0f5c03d80770d06360c472852b06f21e3c00c810880f7109c028810500ae00bc01b89a10096334c5a6897916922e4c00383d7021a1c142fb8d8901660d7407c859f1a6a01ec3338bb511ca1b44445894480f71dc475387130c6e359c696404b820a015c003802f006e0f5c02889a101f601ec082813300ae001c017803707ae01444d0810d0bee3624059833b196a2d545a68a5315423314253845708b6117c0258163022a1d340d48d6f030e3b12025c057005e00dc1eb80511342016c62282971f6e3ab4052804a822b17dc0b1874d0352061c1b4836b07fe06ea03dc10500ae001c017803707ae01444d0807b01f701dc11a86830bee02cc65a882b16aa2d346c18a53198a25e414a8d3919be14ac472905504ea006478e8ef281671d145ca407b884e10dc07c8f9500f63112058c82d0ba5012e11f8cc101f62ab454b402b934e4082003c02f0432012c0828057005e00dc1eb80511342001c2088b55169a294c5508cc512f2129c22c8463005601dc341866f052a238c78c893c80570434017800700a2012c01b89a107ae04142088b551542129c231874508b22d344bc8f9901ca33145a48cbf14a62d2c62b8057105e17dc6c4835d022a377c14a830b016602c42db85b509e60464372802b16d2199c1784119926624bc35e8d3c822b041407c802f000e0144025803713420f5c2088b551542129c2318459169a25e47cc80e5198a2d2465f8a5300ae20bc08685f700b601bc0b181070226238c78c8cc114f22ab451c8bfb09ba092c292829109e624f2089c66d0a4216dc2d986b90e61001e0178227020a04cc08685f7009600bc01b83d700a226846c4833b102e41bc5aa8aa1094e115c003874d035205640c3836906d63b141ff8d6f0375001e028802f006e041408685f71b120cec40b906f16aa294c1eb813302260a5c11c8b4d198a2a8402580571342058c0038c45032e02944e380fb0e8a14a4333877082270144017804b006e26841eb881720de2d5455084a708ae041408685f700b6044c0b1874501ab084c3a640b39006203c70c8ae911222d8c68c88c711c102c605886b30e61012e21d802e806f0144017804b016600dc4ce80d4806f02cc025802f006e0356111821d0bee3fb201bc0b300ae012c028802f01aa088c10e88eb08ca20ac396887316aa2d245a68aa117263314253896312c20f041e580ad006e23ec3f18c930a510356059804b005e10e410e809e8167085c025c02f044e00bc0258105045e))))) (q (q (q (ReplayFast.packedGroup 6 0x592026c0590bfa3baa022c005008a08a46d4404580b20174213834f090a12e414d83bf1a5610c42208005045201642428133069e00144da8129008a20ac4358b49169a25e4152868317f6238c09c87e5009a0aac74642a580b217f470a429b80b204cc5ee83b504f20a6c7078c4a808b01643ac8044854341d4695429d80b204dc2f58dee852719842dc4257902e095a146c0b512c2258c47d839f07c10a2e0c9817b0c150a260c8906280a30b9c09e820900a10a1e40b843914be3784253823b15362a746bd8a4d1016374c6e6428182b2149a01cc76700710216108809b065a1ce404241438a3e050a13fc84f0bd22fc213dc15f027909de1e188b711c23e6c471896312ba186c35d8a77161e1cba139c745134e3164683897b108600c43318612824b269c3a28211024a062c7d98cad121a2192136cbdf12e60c1a135c9c113c9013e107804f17e9038e3518d9101c639ec61288cb184211f463f8ba91bc5038e72980e307ce23345ce8ea080e301c426d426985ce335409e41ad87ea06b47cb425b97262b4212cc5430279095e21c82ea84ab2c1c52a42538d922f52128cbeb09b622cc82d424d831e0512091c18f0e4223e40918a848427084c13481aa848f18640ba89df04262ab432284db111a2382021c6c50d92175c1058cb30866010a055c4851c7502a621c845b08be205c62b80ab0152046640b8d7b01560bac0e980750f221f12055c8171af62fdc0e982e702860d94055815f0231013e0278cb084870da41ff42418412002211bc7b7148d08ce2f186a519d508c62288ce6845b27042f187631ef208ae3bb86fd17a9001e8208006816b02d4003406780ce001a112d015000d011e023800681130224003403b8076001a039c073000d08866ee8006811f023c003407580ea001a10fc81b000d085e14080068427366c003420d97b6001a104cc17000d03fe07f8006840b365400342038b0a001a100cfd5000d07fe24d800683fb25ac00341fb9502001a0fcc73b000d07de3c5800683eb3bc400341f39d02001a0f8c831000d07be53f800683db349c00341eb95ee001a0f3c3f1000d07967fd800683c30e6c00341db9ac2001a0eccd49000d075e575800683ab2b4c00341d399f6001a0e8ccf7000d073e6a58006839b37d400341c99c72001a0e2ce3d000d070e2b88006837f29d400341b99b1e001a0d9c70f000d06be34e80068357342c00341a98652001a0d3c9d9000d066e2bd8006833315dc00341978dea001a0c9c6f3000d06462638006831f151400341858dc6001a0bdc6e1000d036606c800681af035c00341798a9a001a0bac549000d05ce264800682e3152c003416f8a9e001a0afc547000d03ae075800681d303a400341598996001a076c0ed000d054e3768006829f207c003414d9022001a0a5c80d000d05264028006828f206400341458b06001a0a1c587000d05062c58006827f1be4003413d8b12001a09dcc13000d04a640a8006824b083c1088fb3031233ca091c7210d7e258208acb930b9626da084c7210b6900be762802e81f3001c6a28d5319ed03de1bf82ea818f29a4308860f0dfa1abc3b940c593861a9c5d140b3800e13242638cda814f1d8c0a0820e80af2f0c003405181560afa026c0070a8e23dc57c401f800e1a0c2648bfb1a2a348a003c0b3000a048c003801f138208541dc401f8166001402b8051021220bc091804d000e265407b83db003e029c40b844310da14b45a58b55169a35ec62b8a5312f23b7476d8ee3017301843388be0814f02cc09180070172042407b80570bde029c07c834f064205a47698a8d018e031400381230bde167416382f709c2096a05cc0b3017103de0598005000e048c2f78c88816708641138123045602cc00380f9022a015c2f7804d00a204ec7e6812709c603da059c051022a08ac084835d043202ca08ac219000e08ac04b8123016604545f482a3044e2e8208ac123022a1d1400385ef0ee2047e11386a4822b086409181150e0a047c1158109000e17bc02880b30d2e0d7407c8d35024a407c3b88c810251047e10c81150456089c05981230e0a001c2f786a512ea34d408f874c822b001c028804d0246271c7f38051009a001c11589c70246086434b41098246001c084801f0432045209dc007024617bc7e54115822a042409184970e8a04cc10882270246001c352818b0965045610b81090246001c11588830771042608482150256042609181090e0a01440ca813b044e02cc19f81330246001c2f7804d0d4a02547538771022a12441028179036d04ee084805104560652084c109042a04ea036ca8d00d904ee084812b84320012084c12b021202cc11383428257085c0954139916641e2095c2250213001c09185ef009a014400289c70211015e02b80b90456015a094c53902c5049600381230bde013402887451bae271c3834123845203ca08fc2a3019d03f622d8cc081ef235c00385f30ad2407a079c22f000903c610f82230009029e1a780b2810b0b0c0ea404d81e60864115805701ee001c07885f3010a014402682351b120d74053404d80a2001c07885f3046a0132078c22b042e03c407e4085823e0174042411f8432021208cca55057d03ee19e8755098211fc72940d5887e10bc53d4085810a035407e822b01ef089c3e08007012a23c400386a30f7e) (q (ReplayFast.packedGroup 6 0x15c022881715762b7c5b78b9700c6023c15c82c503ce1c9c07c400b80ae020441e805d017600140228817040a2d2c6bd8bf718ae046c06a800b07f2215421380c301da04fc6da82eb000e24cc10b836f0032064412483311135046e05d8817069206040688311001a110c09f87d705d63d0c00389331db60dfc086c2491e52136a040c05d01760014099811b090a060406a8303136a176c0b38ccb17ba020404581cb033903563418057008a205c415886b16962d245a68d7b17ee315c662897900c6067c04782b9058a03546a28193051635a451e89df1982043406c82b304920ba206ac817085e03520c0c305012e059a06ac0d51982019c14581d082b723dc59f413b89b63b5c0fa40df80b601940f782e702820abc09d40b785ce04f405b8fac818b26d416780050542381c261405780ae08bc02a8057827e011422180ed01be205c1838057052604d43b180a50302118c74281b1018a0f5c2538a9b15322a746bd8bf718ae2e4c0e98edd101604f47718edb0a86157464585d71592208c0ad83648363011406f80570526089c0524181860e0b4c427813702ce175c06081d4814b1d8c09a8307000a0b3c4bb816502ce07540608ce10a6632ca02bc307027e011422180ed01be205c14981350302015c742882d06ba327c003816502ce2d2c5aa822703aa02545138d7b18ae2a8405281590322074c77180e50361015e16a8b4b00ad0b5609f8045088603b440b8d7b17ee315c173813d1dc607ec47d8cd480af015c02241818526037c022813f088603b440b800505aa3a144168871000e2d2c5a68d7b17ee315c03a81d31dba202c09e8ee3126615743118ac9159e2c1c1b281810bea07d216ac135060e12141658f2d02ca059c05e81d48527086402e420b849228dc52a40df81be08bc16a40df867a04d43b18307008a037c17082f702ce07540408097017a03046de820b052632ca06fc13f008a03b416a82f3102e0d3c2318c9f105a2d2c5aa80071af62fdc62b8aa103723b7412b880b027a3b8c253837301bd0d3e18382d50697024c1a2433d84320b560028229017600140228307067a01743b1813502ce075404080bd01823cb41058cb309020b52179c4430089093e1868161020e0c44043824f0556041421382f286930c1404b812284cf33f413386791ad1016602c8c4a806b016401a434780b231a2008c0590021027602c809c80bf016402f40a180b20282110c05904410d1602c8c5e86870164707409f80b2027a051c05901450cfe02c8de6867b016442b433b80b22a320c6c05903190a0e02c8282867301647c2433780b23e52197c0591fe10cae02c8f7e82630164098432980b23b02193c0591dc10c8e02c8e0c86430164700431f80b238b218ec0591c210c6e02c8cd6862f01646fd408380b2020a097c059025d0c5602c8ca0826b016409a412d80b204b2188c059190101fe02c807e861f0164622430d80b20d2a185c0590675020602c8080812b016404a409780b2025a184c05918a90c1e02c85ea860b01642fe429f80b20a7a181c0590c010c0602c85fe85f701642f6415580b2055217cc05918510bde02c8cce85eb016465542ed80b2308a045c05901150b9602c833e85c301641ac416380b2058a0b2c05902c90b7602c834e85af016446a42d380b20d1a168c05906a50b3e02c835a859701641a1413380b204ca163c059186905a602c8c76824f0164093415780b2055a0a8c05902a103be02c80ee82430164090416180b205820b3c05902cd03d602c80f4824701640b4404580b2048c04f822700890a6602c808b05860cec1968299139909c602c80950f2d048e022822f00b20b1c0228227024618041a98cd682470164022812308c610ec165813f058e04a4416887516962d545a48c57154224cc49784a700f2350c1eb81150bd637ea091c059008a10ec165813f058e0cec167822719ae18042f58129105621ac5a58b4918da2fdc62b8b93022a048c76d81a713c635145ac8d1f1a022bcc1338271195603440e842cf80b20cec022843b059604fc163845f059a04a411384a319ae21d42f58b4d105625e47cd8ea2859b0164099833b0c0238440b2808d1c1e375c0248c34859701641638045175e17f403681291bf6118c41683d718ce129a164c833168d01b602c833b00d90b1e10c8045800a08a402242c5816a2c120cfc9b70cde067c338404580b20d3c00280450c0226d402e82a5057638440468dd712ee1dd4357829b8c2206ca022c059008a0d3c002805d054a0aec14d81350bd61d8c0b38e0d02ca383c160c0490e8e3d6c369820a85371a0c094813f105621ac5a58b49169a315c6628979034e24cc49789e31dc63b6c47d87351aba34041e4867b0a52067c4db406d80b217f402680ef00da383a07fc05901a2383c01981cc808b015402c8045084e0d3c002805d054a0aec07f8601136a38446fd8d2b17e21eac3ef8ce108f61e0c3cc8d8c81ff016402e82bb069e0a942188441008a0014416812901fe01dc43985a5169a09846628a7314660a6a15dc059069e21546f9429b80ee1a0c1ed801f011e092c6c140ff80b20d3c02e82a5025201144168427000a002c14d868310d62d2c5a68bf718ae33144bc8063011e03fc15cc3c91c6903fe21884bb01fe035c5f2429b80b217ac6f78e0310ad04de02c81370bd6) (ReplayFast.packedGroup 6 0x26e022800b003e118c21c881715362d2c2538c9f0fa101ae04b8305008a002c00f846300ae20f421c881706c200f46bd8bf718ae24cc00c80d10692058c170810710e2329c5aa839d1ee5006617581410f1e188c00c810c807b0114005801f0872205c54d8b4b00f200a664f8c00804b148c1098294803f007c117800a803f015c012802906060b4c035831f015604fc00f89c30d4e02843bb86c30366183471386330266059c18780bd017e06b401e809a815704bc193401f803e009400583d700520c0c169806b063e034402280570872205c05780ab02660c9c0b3805b061e297c05e80bf047a026c22b84a715362a745fb8c57149a25e409e8edb052a3e6c109409b82660ccc196809b076e364a055c057008a002c21c881708ca1cb42538a9b15322a745fb8b9312f204f47778f991f3606aa039c45f01f9011e3378d150ce100a6012801f0052007c0228817001621d45a58c5717ee35ec02b882b087203b409f809103ca07ec10b800705ce0824499817511f6064415f8255113500a60228817001621d45a6897916aa2a845a58c5708720f5c7cd84a708be04fc6a2402580160b94012830300d60bb40b3821902650096035813f00ae20ac022800b040a2d245c98b5515422d2c62b801f0872205c497893311f60094068833f05ea0cbc39684a712c623641464025902e10e41028b4b18ae24cc5fb8d7b042e001c12b805102b20dfc105401f8016007c11a80f1012a04cc01282d30602059a012c01f02a6011401280ed01710096602809705ca015c00f871d02a601140058439102e20ac102822316962d4c09981bf1af62fdc62b8b1f044a1f5c12b901d008e06e400c8072803f0c1400f82d300d60254352831f02ce04cc16b812f004a00a463581b70cc21502035c2270015007e0058045003e0c1421c8057105608145a58b5516922a845c9806b0d4602ac05c86d9032631cc06a84a712c20f0447d811881ab10e422f845b023102e602b882b001601141028b4b18ae2fdc6bd8439102e24bc49988fb00e102ae076804480e301d47c3800700a2188c03840a9974a0482035c0571056002c022801f040a2d545508b4b08720f5c25380ed0151007e00582e50042007c602405585ca04cc0c04021877e35e417283050d4a0c7c4348180803f015c4158045001608145aa8aa10872129c19781808017015409f804500ae002c00f806b01da001403b88171d0a00845c88b8f14ce294c56b89e703a601040a0813d0cde33040c8818f0c15008602288170016007c035805700420b3c4da83031aa2110c07680af1d0a31043f280051dc607ec0558932815f05cc11f81fc8157205c05580b5078a337466084f516c2226c0c8867903b102ae03b883d102e002452f8a4b1492294411d8d7b17ee27a470c81410cde064405981ff1a022bca041c005044233846ed81d502c901ae09f806a8103294c004406b808a205c00f802101da3a14615808117222e3c5c68a5315ae25e40354081808a001401082cf136a002c6158e3b08ae0f6c00f8057102e110c29680ed148e1f9441e8ee312663d0c76d8d5d010219c44718aef15da05a4554871304a21f5412d81408103011402b883d102e2dbc5bb8b6d1af62fdc3e78b93027a35dc2d587e6803f00844da8303004e04fc00f4027859e353a00fc00500160114010802700ee015c17982cf0606205c1ed8683003e2fe44478081125e2e3c5c38b8d13ce25e40318083033e0ae407c813301a20592041c0450016008401380050d06015c40b82f300ee0f6c00f8bf9111e02044978b8f13ce023c0318ae1112226d416783030e5a2fc4411852f18c222dc459846b0aaa330453c81f1041a02bc5f6408191ee23e459f8d011a2d009e4da82cf000a2ee40558c2a8043002c0028057008a205c415820516962d545a68d7b18ae294c3e78cc5004e0bcc03a8edd004201dc337804100360204497828b13be33042348fc0810301dc337881711f635a40f9867919bd008602288170016015c4158205169635ec01382f31dba01d45a6897916aa294c002830501021b640c9817b00420f6c05c408180ba0c140058057105601141028b4b1af6205c1798075004e315c5fb893301021a8c42a877701da375c0a08f870c2a04ea040c0571056002c0228205169a25e400283db0ce22d545298b4b18ae205c49789e31a8a23e447d815b001206842fa406b800a002c1ed806100ae011440b813d028208240c78b3f001201ac123402780ae20ac0058045040a2d346628b5514a62d2c62b8bf7000a205c179805d004e01dc00d866f0102215414180ed027e07ec1df81af04ce0a52040c005001601dc02b882b008a08145a68cc50cde25e440b868305723a8c69c85a500c63c84145402780ba121409982f30596015c415800b008a08145a58c5717ee001440b8305009a059c068813f03f60cec0418141126623ec05e8623033a0e6408c400b80aa02ec0028057008a205c02e8081107a002c18189b505ee03b4221813f1996301460087bd036a1a0c0e287e501aa2fdc62b8ee31db6046c0b38107062204b4013828505520efc39a8b7515c2279c0e780630e4e074208dc0450016110c40b8005010203b409f8057180a300406a8c571dc607140da87e51db63404341883d00b60a9c29485db1572279c22b8b75022a0ae46a240d58d06))) (q (ReplayFast.packedGroup 6 0x654152882d00ee1a0c6c18873169a33144bc852b011e087c47281910ab1011618189ae8017002c03e800105c2011203ec00b0526000418180e105c2089c77b400b8526000405080a7045e002c00082930142029c03e80b501122d245c98b5515422d2c6bd814708c620b407684371ba20bac2538373044e024c1df83e10d4e2e841cf86f7148102d6050809f061a00044dc8d0c814f02ec1fc8db68143002c41680b500fa051c4388b4917262d545508b4b17ee35ec149800101da37440538463044e10dc11782ed05d60b9c253807906e60efc53d8ba1184a02e408a80a10e422bbc068c1970322001a05cc2ed17421a941828ea7037a033c31c85410f861462053c0a7000902d605a8005045e002c05a800508c60a4c186831b05da01f44168001196a2d545a487cf15422e4c127834301ea05440c380b90e261d7c6b787651bae25840dd81b70c7623d41f48231128102e600282111d8a268c24c40b5844e0c341498001089e08a4135407d8526000403e80ab01e60004149807d045202ae18389ae80fb02ac002822f0526002c41680ab000a02d40a382ed026a00043b1830703de00bc612823319d62ed40eb86b116962d545a48d7b17ee2a845c98463000210dc6e882eb1dba0b9c253807906e60ac453d8cc104062e1445a807c805f0bb40c5802f174102d6002830d063608bc18340ab844e02aa056c16f0fe502ae1498001014f02ec17789f081370b8417d8d5681170c1c190406b8292240c0354059830a065c57740138a1e0d0a005c01305ca00040058045845e086c77b402199822d12009c013045e002a00fc18f0305004e0058001126d002e000801f00b20004009814705ca026c0448b4b1af6002c04580a70089002e02c80010026026c0448b4917262d545508b4b17ee35ec415814700160b9405384a7077e0f3401083d907860454176808b02662e840df82e705d60aac11c832518ca0b6474687890922219435880ab12ba22cc0d781971a3e2bbc15a8a7a8157103403540a18002258c4b0840d0141022e000808a814329e40508a390efa1fbc17382e301d60922053c059000210dc00940a1916e33045c28139120e05cc35a824c8137000400983070695022e10c801280d729ec1b28aef16fe06440cb818302890166036829d0002004c02ac219044e00de01b834305e900f621584350271004e17289c1002603ec61e875480170004005801f860626f41a0400b88ae0004172801308ca00a400f800b028e02245a58d7b007a01164dc80ed044e024c17586a707fa034c5d081bd037608e419286130c7606245de403d80020b9422b80130946000417284570026119402a800b005202245a68979198a2d2465f8b4b17ee35ec4158147003e116c1978f9b008a0bac173803d05563a343f28185032e091402bc0730c15011617280d101b203ac0df833f00b61a0c29588e300c6066c4ab80a90b6900f60288141027a29540c8818f14ed00a61728137060e029c1a280bd0115007e00082e508ae1284009c9c1098231e41f18e528017115c172800b089e31e2005c45705ca0cbc23282cd053a0a6402c834304f20cd2000c00b045e04fc022800b003e118c02b883d0872205c014803d000235ec62b80751dba24bc49988f711f6004c54c8a9d18e229347e081f31e8a02d444c8a710521004e0228817001610e40008c57125e23ec00f8d7b1dba00f4014805700d6118c41e84a707ae408c1e581f304c613dc08e8fc1194e29bc18189c315c61ddc38985b6800300f4014805700d60114005801f08c620f421c8817149629ac54d8adf16962e5c7e084a7193e0f5c81183cb015a0c0c4e187770e260b2469281e7000203ac0578012807b00a402b806b008a002c00f8463107a10e440b83610782039413080b115362a6454e83031af62fdc62b8c71149a01d476e892f12663f0467788f711f22fb45f2810716ba3f5c14880df047e181c08a889a8053015c005801f08c6011421c8817007a315c05580a115322a7c5c98c6d013600a2050c04500d600f46bd8bf7102e002c21c8c57126624bc47c80a101d602ac47d801f1dba015c231883d094e02d453c8bed023a02e41f08c01034621c45a68cc500c502e602b800b003e118c41e80450872205c5a88d44814301140058439102e0bac1bf80a08157011440b800b087200f462b892f11f224cc5fb8d7b00d60d8407680a1808a205c0058439003e3b7402b8463107a0bac0f6814102b206441248a33147227444e78b5d023a2d4444d403d80ae01ac022800b003e118c21c881715362d2c5cb803d094e327c05a830305c2300404d83d917222e3c1768a6715ae048c06880450016007c21c88171d0a29cc51981c505d605040ac8248813735140f587271ddd01ae022800b0872205c035809b1af62fdc62b892f126623ec05080ed010f205c03a81d31d52021a050c045102e002c21c806b0136315c499801f1af63b7403a8bf7060a118c02b883d078203941308a99153a31c45268fc119de0c4c4e78107154a021c06882db02c6016c147408782822f9c834406b860a0114005801f08c6015c41e8439102e025c035809b1af62fdc62b892f126623dc47d801901a203ac0b18349020e0b84653887116aa2d243e78aa1197e021c25382db016a078466084e904de1dfc2db88970e4e35a200cc0f70031) (q (ReplayFast.packedGroup 6 0xfe167827e801f002c000800f003e26444c382e11d9d007e00580010262260c010400f800225fc4c4809a801700044c980011316263c0984001811208bc05c808900e6003c005800113720114415887316962d545138d7b1542007c38987210e4e00fc02b809f00f6051c36c843701da129c1738091000e0f04066862503d1015e1138088807f007c38980b90112003c00082c7007e1a9c0c58a40807f034c039801f0e4e1c840058089000202e40078045105626bc1828873169a33141ea8d8300ee0a2411d8056803f002c04480010172003c0228073105626bc1828873169a33145a48b93197e2d545508a5316962fdc4dc803f12c6258445880d3028e089c353807500ce2e0c5b480a9003e100c1b18caf016902a62d784f5118a0f041d284a705220a5416f814280eb01cc00080b9001e0114415800b135e0c144398b49172600fc4b18b4d198a32fc2798645117e16bc66f86ad02ea057c0ac817313b500fe0058089000202e4007804500e620ac4d7830510e62d346628b49197e2d545298b4b17ee35ec231845f08b6034c0a380d5007e019c2148a7b0946042c03a823b05223cbc14b85b700ca02a2033c9af060a2c04033806509ee337c29381910d0d019e0228147135e0c144dc806703a21b6403d8dd70c2a02b4577403f998a13cc2db85af02ea00fc054806f050100fe0af84f3198a019466f803f0a4e191414a81730332066c57a849f016d03564398b4d198a2d2465f8b5514a60f546c1807705120a5411e823f047619bc1098a790b6a16bc521803f09ea09d2069c089001e089c04f40b98432022205ac5d902062312059c2d31ae9022600282290002003c4dd805d013a002c0ca8073000a0aec4d7814701120c145a58b55169a01dc00dcd7b17ee294c662866f0082006c058c28901da374453e80ad830a063c09e40ab85ba26ec053cb21089e130c5d4841d038102364dd82cb010236ac2268dd4810326ec0878c7880e701cc1178073001e0004055821d01010216158814b05cd020618389b90d4e2eb2039c00f00020014114802193760c1c12e400f804208bc007403d860200f2029c2b702f21fca007c0210002003c181805300d7089c07040498606038409982d302ce059403e808d19c20d0c6eb804902ba2e9a028c9bd0606399a023c14f047e2f9c0b98af0807b0b4c5dd400f801600841eb8001001e014c023803d010a03b421b814703ae2d2c5aa8b4d1af62fdc55089790122129c7cd807308ae117c22d8b6114f2295c0358051030a065c305406b9f0e051c0998763060e3c4461287710cce2ed473c86b10c4209a201ec053001e002c01083d7000220b4439846301622d2c5aa8b49169a10ac21a81e303be2fdc5298b9312f2085c7cd803d04ee02048178e1916160524035813d12c205c4397408580a6003c005802107ae01b465a8b4b16aa2fdc5508085094e078c0ef821700790216005802100a601b465a8b5514a6011c185831b07ae000422b808504be0a5402d8337065603bc1a1833904fa0b1c118875f1ade1d947e38dd6807b002c01083d7196a2d344bc8f9b16922e4c5a58bf710560004250843503c6077c050803d11c6258c47086770e420df2042c30b02660cb444482c3010a0c3c19c832a81030a54148806f181101b618581330ec60c1c1918137063a0b041a1400f801600841eb8001060a011c352809500a6020465a8b4b16aa35ec5fb8aa1001e01b40768437028e024403a8f8705ce129c22f845b00e629e45568a57040205d40af82be801f002c0108cb516aa2a845a58bf707ae118c25381e303be02840078789029a05042628d8b0a8102860a4827a801f0284010800b07ae118c65a8b551542129c21a842b105a1f3c7e08b4d12f22d245c98a531c3200f414a82911516258c470895d001e045c2d687270c362bcc73040a18042118c00583d7196a2d5455084a703be078c21a842b169a25e45a58bf7000239e447188b7116a33048178b6103ee188c4498141029200f2040c0950d4a0c1467586fd03f23092029c2190041011e1138021800a08a40108303059e014c005800507b60004076805d014a018403b8683008e01f40838133107a01642348cb91cfe29ac5368a6f04ca35ec6628ae31ba214ac050814b016501661ed8077107a358c34180ed00b229ec11d843d02da22547db8a5f14a2052c4f48d3917d501660768059107a01dc04980a115de064429581c91586052c04040a1831e0422049cadf15ca2fdc529824080fb05940b38ce103a9018618189c100c21a2c39f897680c30c0c6128ba71fbe1de2010c00b000a0f6c0298147000201740ca882d10da2d344bc867116aa294c0308cc516962fdc6bd80ed1ba2024401080770d06023c491800900823a7403580ac8043014c0a3800100ba0654416886d138200141168305004205a472087031bad008602980ed001600141ed8b4d12f219c45a58bf7028e239447180211166050409e86230f1a06aa010c00b000a2d344bc82b907b623943388053028e03b45a58d7b012200040c2819706fa00842168f8680a7000416e844f00fa26fc029821b05fa34ac24283871b69014e000807d137e113c16e800500160c0c63c84c3046e2fc41d487ab08021f7c28d836900a501f600282290016000422782dd000a0f6c4e08c7909860ea4200836f00ba) (ReplayFast.packedGroup 6 0xbc0928c25091e125481083f3022200e2029c0010006006c005874500a2013c113803d00a6015e093831102a205f2029c00105da1d1462c8161005e04941a18c250c26123c0c3890d07e611440bb4051860a08ac016404f8036002c023804b844e000a023c0010e8a125c099821118b20106656818b1b5900f60008e210dfa1c0c7508886805b00041828e4480370004001800b0e8a00b402383030eee1dd401e80410db218a433383d7133210ec0d986110d921b1c357831b102e03b40248457094e0a1c54d8a9d00b601945fb897900360632024c001195a2fd2023c001000626641028b4d12f20f5c5aa8aa100823e640248b49197e294c5a58c5702521d1421d813f094e24bc0d3845711ea011c62782111162041c09a831111c60094006866d0226035c285829480830004020404980021d1424b8133041e1d6402240478002266421d813f125e089c47a8cac808b00043a283050eee094c3ba402d8002002c3a2802d06061ddc3ba8629180a06cc00086290f7a184436386af05da059c0da87c9107e1f844698206805b002c0018999005a10e401b804383ae2d2c5aa8a271af6315c5508079002f10e40948999027e03b40fd8007126607946e882e704ae005c44886bd019a07a2020c745060a047c3bb40378002000c4cc849700520024102402d8002000c00582a50252266418b886b169a25e401b8b5515421f3c5a58c5717ee0c1c21d813f126624bc47a804307b22364176804108ae123c127802d01fe097c27a8af4808300043a280408087000418b8307054a1d1425384570083341c62787b318ca0bfa01bc001062e0c1c3a28999092e04cc01b820f07b21a0c47188b112f6313c42984230daa247a01ec00106062fba012c12910d62d344bc8f99198a2d545298b4b17ee001c0f6813d02b200f43368024807b337c00d4027825221ac5aa8a5316962fdc00381ed027a05640ba824b17ca008603282968037238c0e688b903a1002e10c8002801300ec5a540038002001444180030012008404680e3007a01dc00582dd059e051c00d400b8002220c040848308fa394c5d484c2801300040018883000a017415d8745001e009c40b801f06060c1c024830480070004441805d0e8a007c001803d007e0c0c002800b00ee00240b4848907b6010c16e815701da051c1088d0502fe2d5450d8a53034a377c02081dd1d11010e000800b09121d144418005098231e47298447075a031a01fc00109121d1444186650eee309432b86550201002e182800a807b000405d83ec80170004441800b0dfa1c0c5ea8ea10eed000e00080091106001402e8745091205a40078303060a2654094886b16962d545a68a53198a25e40478063058a007c01383db00ee3e644718bfb0cde34e40208d831162231c6278b63146a23d44fe8ae90006014c1254027800212243a28883000a02ec0618bdd07c6279420a841717e60c2200fc00109120b2c14181331a5608441c283ad0d21003e00084890e8a220c00286650eee18a40d980010d921b1c0278c4e801700044418e44801300044418741060e1dd43bb80090dfa309432b805d0002122409a8ec514d10026000830711061d043ba8777001218a4002816900161abc31f865305f2003c167884b17e1003e000807707b6265409488730b4a2d34131826504c233144bc82f11d8e14a2005c00111060c1c3a087770eea001402e8bd50d1604d40214009800218a4002805f01761abc14d83ec800300040058009001e26344c8898706060114059883d043a0142007c00b0012003c00f883d004d003e0058009104600044bf8989059e0c0c5f8400b800225fc4c9898b130a263c10d809c8013000400780091322261c10c8044801300f4007800b000225fc0138009007e0b3c181809d1856020c055403f801e009c002803d001600fc0a38047009301dc00dc86f16962d5400d8b4c808f003c0048005060a08544d7403f801e0024000897f05ba029a004c00f004e001401e800b0002260c1678303185601dc01f88170886020c076813f00fa02bc0838311001a00246bb8a6b14da35ec5fb8a4d198a074c020866f016100260078027001600f40008983059e25fc6158303007e020c002807d0622003408380ed102e110c09f80af18821f9403b8457129e11bc23484c1077e002452f8093149208ec2db8c71009500fe0008983059e25fc0078005042a37ca013c00112fe02344c18303004d00f60078001007a2644600403d801e00044bf8005017630044c182150131003e00089890606003c01e804900022634002807700162624167803f01060f6c03e80ed020e0c440068057008e25343938059055a32e42168a6b14da35ec2078a4d010a071c7a7404780022634002807707b6015c73f826501da1a0c0058c8709e6016465c842d14d629b453787cf1af633145718047051206a202bc001131a001403b86830016253c2348c8709e60162024c001131226340028981042a018201fc001131a2624167898112fe354411b403d801e00044c4898112fe00f40248001131a0172007c001131a00144c482cf130225fc10a89f080170004005800f003e26444c3822700a1003e007800b000226244c6898100a200fc10a80a4807f00044bf800b131226344c0803f059e003c183844f1a56130c0628bf11b6a11ec42083891291)))) (q (q (ReplayFast.packedGroup 5 0x2a840d3892f1266129c204889108ae00541ae807914f229ec51c8019004e03a406b8bed04963ea200cc0010e8a0c1c010830f00fe157a00ac00117ee04fc185803b01da0c1c12c8452801b10ec4cc82e105ca010c18640078002001c4d3800100a20054016400780020c1400b8003000e012c352800b0e8a1ddc3b889b1133208145aa8aa114a62d2c62b8bf702521b6404a83d708763b6c253892f1266069c22b8409112200641ae8079198229e45568a390042006c188800d09b6092c0a081450522035c0af8a708037006c0b14021826a0c5400dc211030e0d0a00cc00102521b641028b4b18ae24cc5fb8d7b012a04cc18581ef02c6083c03880bd08a6235c0ed40078002005c04b800313320c1410c8745044e1a943bb8771000e123c4b4896507e6028c7878163018202fc400834c800f000418680ed012e0b840038541069a0a8c3e1883b019e06f428c8635026a214480d4007827e04a42628006802f0004011801b1362000c00b83d7003225fc4d3812910d62d545508a531696315c6bd843b027e01e4253893308b2224453d80211dba2ecc03280e68043000400d89a712fe26c4094801910d62d2c62b8003087604fc499889100462d54550801700f20f5c253845914f228e40d3822714a6022c01280e901ae092c0108bec8047000400d89b10006005c4bf89a7025221ac5a5800b00021d1409984970422083c11381870c5a03241878167067200ec18340178002006c4d88003004600644bf89a7025221ac5aa8aa11696315c6bd8a2700161d1421d8079002e0c5c3b6822700ae0d1c01b8343091e0fcc067403785da0d1c108820f01de0ce2011c001003626c400c89a70016000c01b8001092e015401440198002002c00d89a7136204a44bf8003054a10ec09f80ed004600641028b4b16aa35ec5fb8c57154237444998079010d006615280ed000604fc21d8129040a2d2c6bd8bf718ae0064499402380020c143a28497026601341078167017a0cea00dc0030036002c0118031860601aa011c0010006013c00d800b0e8a01444d08873169a25e45aa8aa1044e00f4183802307ae007422b8041086e129a00ec00107ae1d1462c803d0072055400e802b0dfa30940c58ba1006229a41d78242803b00043338bb511c6243400e404180020f5c4d0887316aa2a843e78a5316962fdc22b848f094e3f041b781e303be10ac05082171c320c641898295022e0af403790608073000402082108047000400d800300161d14028804f044e00f418389a110e62d5455087cf169635ec1768053028e03b421b82eb047200e4083810518ca115c011827280730004176803d0e8a) (q (ReplayFast.packedGroup 4 0x2a845a58bf700d21b643a280ed0282064400d8a410c7e062c00b81af181e00cc3d08514803700046bd814701da024421b8c57133a00ec07289331ba229cc5ab81f4802f21bc7fc81d0801b001c60080010016001c001800d002b0c1c008c79d044e1a9a006c0010016001c001804b013e0ff4353806905da2e840de81470db218d4612816b01da10dc309899d0d6221c45a58a271af6315c01d81e91ba2021464e81fa800f000c006800b0062000400b8003002200541ae8007134221cc5a68979001600344d38227007a00740208306802b000400b80070022000c4d08873169a25e46628b5514a6002c1eb800d134e011c185868300ee051c73c821f11c616941448fb719fa22741d28f0905e10046000800b0e8a005c170830d028e001c4378b4d198a2d5455087cf16962fdc6bd800313420b9400689a7086e03b41138edd00f2374401e8c59060e055c01c80ad005e115c2478c2506de00ac33380d100210036000800b0e8a000c4cc8007002e10ec09f800d07ae00544d8830305a20b4c3bb87751c92205c076862917f206cc44886110d621b2436386af0092115c253828715362a6454e805b00ca01bc6bd8c5718e225e401a8edd1f76238c45d81f2802b001c0018017001600341eb813f087626640948205044e2d2c5aa8c5714a6) (ReplayFast.packedGroup 3 0x3c3a284970266083c0018823133a005c00d8009060e0ca436980cb11ae070a004c001028e0024837401b8002005c0068005133a00540078497005200240eb40178002003c3a28497001a04cc1078003104626b435380691a0e301c02286c9084632bc48f80dd206a0a7a00ac001001e1d14006849702660844107800300da0c2c284830f0671004600089a70079003e095800d8002000c10a8745044e220c00f882f060e002e007803e800f00040018823060e0ca43ce8c0b0d8a1a62001c0010006001c005800d06060042006c0010016001c00180150002003400180070096027c0a3800b0d4e1e74182886f16aa))) (q (ReplayFast.packedGroup 2 0x340028009001e000c41783070022208c1948543000e03b40f24007800200340018009105e0c1c0088823001e04d47048005002610ec0034013802609c2003c00f000600244178007001a0014183831707ae004409480db10ea00645aa84571ee50026000800f001a000c411849704e6000400a800d000a) (q (ReplayFast.packedGroup 1 0x208c00389b1060600243a287750eee002c75788870d4e1b1c136400b800e0c0c00482270015002610c8001000e0c0c4d8800310460b3c5f840078002) (ReplayFast.packedGroup 0 0x608bc0004003800a08a4000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688759 : (runProg 6 (evenMask 217) (s688759,get4 s688759 0) p688759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  intro h14 h16 h24 h40 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2731 u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,Z3385,Z767,Z767⟩,Z1444,Z2076⟩,⟨⟨Z173,(R u116 Z2883 116),Z173,Z173⟩,⟨(R Z984 u81 81),Z3570,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1585,Z2242⟩,⟨⟨(R Z297 u78 78),Z3115,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1159,Z3730,Z1159,Z1159⟩,Z1784,Z2366⟩,⟨⟨Z520,Z3265,Z520,Z520⟩,⟨(R u25 Z1298 25),Z3870,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1942,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 Z786 16),Z3446,(R u16 Z786 16),(R u16 Z786 16)⟩,(R u89 Z1491 89),(R u41 Z2123 41)⟩,⟨⟨Z192,Z2984,Z192,Z192⟩,⟨(R u116 Z1031 116),Z3619,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u16 Z1609 16),Z2265⟩,⟨⟨Z321,(R Z3157 u121 121),Z321,Z321⟩,⟨Z1183,Z3763,Z1183,Z1183⟩,Z1827,Z2396⟩,⟨⟨Z574,Z3282,Z574,Z574⟩,⟨(R u25 Z1352 25),Z3893,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1975 u118 118),Z2575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z897,Z3501,Z897,Z897⟩,(R u14 Z1519 14),(R u41 Z2171 41)⟩,⟨⟨(R u65 Z227 65),Z3017,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1070,Z3658,Z1070,Z1070⟩,(R Z1657 u80 80),Z2300⟩,⟨⟨Z346,Z3207,Z346,Z346⟩,⟨Z1234,Z3801,Z1234,Z1234⟩,Z1866,Z2416⟩,⟨⟨(R u14 Z620 14),Z3306,(R u14 Z620 14),(R u14 Z620 14)⟩,Z1399,Z2015,(R u116 Z2663 116)⟩⟩,⟨⟨⟨Z149,Z2835,Z149,Z149⟩,⟨Z941,Z3530,Z941,Z941⟩,Z1561,(R u105 Z2211 105)⟩,⟨⟨(R u14 Z261 14),(R Z3074 u52 52),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1116 u24 24),Z3684,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1750,Z2337⟩,⟨⟨(R Z400 u80 80),Z3235,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u25 Z1256 25),Z3849,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1900,Z2464⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z3328,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,Z1418,Z2060,(R u116 Z2679 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z3395,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u25 Z1460 25),(R u41 Z2090 41)⟩,⟨⟨Z178,(R Z2890 u118 118),Z178,Z178⟩,⟨Z992,Z3582,Z992,Z992⟩,Z1589,Z2247⟩,⟨⟨Z303,(R Z3131 u57 57),Z303,Z303⟩,⟨Z1164,Z3738,Z1164,Z1164⟩,(R Z1791 u33 33),(R Z2377 u78 78)⟩,⟨⟨Z544,Z3269,Z544,Z544⟩,⟨(R u89 Z1318 89),Z3874,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1948 u40 40),Z2522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u16 (R u14 Z790 14) 16),Z3455,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,Z1502,(R u105 Z2144 105)⟩,⟨⟨(R u1 Z200 1),Z2990,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1036,Z3637,Z1036,Z1036⟩,Z1634,Z2269⟩,⟨⟨Z329,Z3179,Z329,Z329⟩,⟨Z1190,Z3769,Z1190,Z1190⟩,(R (R Z1843 u40 40) u52 52),Z2400⟩,⟨⟨Z594,Z3294,Z594,Z594⟩,⟨(R u89 Z1368 89),Z3902,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1990,(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z907 u17 17),Z3508,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1535,(R u41 Z2182 41)⟩,⟨⟨(R u65 Z237 65),Z3030,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1077,Z3665,Z1077,Z1077⟩,Z1724,(R u105 Z2309 105)⟩,⟨⟨(R u16 Z358 16),Z3211,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1238,Z3826,Z1238,Z1238⟩,Z1875,Z2423⟩,⟨⟨(R Z644 u9 9),Z3310,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1404,Z2019,(R u116 Z2667 116)⟩⟩,⟨⟨⟨Z154,Z2840,Z154,Z154⟩,⟨Z946,Z3536,Z946,Z946⟩,Z1568,Z2228⟩,⟨⟨(R u14 Z265 14),(R u116 Z3086 116),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1120,Z3699,Z1120,Z1120⟩,Z1757,Z2341⟩,⟨⟨(R Z405 u80 80),Z3246,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u89 Z1273 89),Z3856,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1907,Z2473⟩,⟨⟨(R u14 Z696 14),Z3337,(R u14 Z696 14),(R u14 Z696 14)⟩,Z1428,Z2064,(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z775 u80 80),Z3417,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1474 89),(R u105 Z2106 105)⟩,⟨⟨Z182,Z2959,Z182,Z182⟩,⟨(R (R Z1011 u24 24) u52 52),Z3608,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1596,Z2257⟩,⟨⟨Z309,Z3139,Z309,Z309⟩,⟨(R Z1169 u24 24),Z3755,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1809,(R Z2381 u78 78)⟩,⟨⟨Z548,Z3273,Z548,Z548⟩,⟨(R u89 Z1322 89),Z3879,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1957,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z87,Z2801,Z87,Z87⟩,⟨(R u16 Z794 16),Z3467,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u14 Z1510 14),(R u105 Z2148 105)⟩,⟨⟨(R u1 Z207 1),Z2999,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1046,Z3645,Z1046,Z1046⟩,Z1643,Z2276⟩,⟨⟨Z333,Z3183,Z333,Z333⟩,⟨Z1197,Z3776,Z1197,Z1197⟩,(R u116 Z1852 116),Z2405⟩,⟨⟨Z601,Z3298,Z601,Z601⟩,⟨(R u89 Z1378 89),Z3908,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1999 u40 40),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z3514,Z922,Z922⟩,Z1544,(R u105 Z2197 105)⟩,⟨⟨Z247,Z3043,Z247,Z247⟩,⟨(R Z1090 u81 81),Z3671,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1728,(R u105 Z2319 105)⟩,⟨⟨Z383,Z3223,Z383,Z383⟩,⟨Z1242,Z3830,Z1242,Z1242⟩,Z1885,Z2427⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3318,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,Z1409,Z2024,(R u116 Z2671 116)⟩⟩,⟨⟨⟨Z158,(R (R Z2864 u24 24) u40 40),Z158,Z158⟩,⟨Z956,Z3543,Z956,Z956⟩,Z1572,Z2233⟩,⟨⟨Z277,(R u116 Z3096 116),Z277,Z277⟩,⟨Z1129,Z3706,Z1129,Z1129⟩,Z1765,(R u14 Z2345 14)⟩,⟨⟨Z479,Z3257,Z479,Z479⟩,⟨(R u25 Z1289 25),Z3860,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1922 u97 97),(R Z2483 u80 80)⟩,⟨⟨Z738,Z3341,Z738,Z738⟩,Z1433,Z2068,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 (R u14 Z780 14) 16),Z3430,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,(R u89 Z1484 89),(R u41 Z2119 41)⟩,⟨⟨Z187,Z2964,Z187,Z187⟩,⟨Z1018,Z3614,Z1018,Z1018⟩,Z1601,Z2261⟩,⟨⟨Z317,Z3147,Z317,Z317⟩,⟨(R Z1173 u24 24),Z3759,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1817 u97 97),Z2387⟩,⟨⟨(R Z562 u73 73),Z3277,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1341,Z3883,Z1341,Z1341⟩,(R Z1971 u118 118),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2805,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z3493,Z883,Z883⟩,Z1515,(R u105 Z2152 105)⟩,⟨⟨Z218,Z3007,Z218,Z218⟩,⟨Z1057,Z3652,Z1057,Z1057⟩,(R Z1653 u80 80),(R u41 Z2287 41)⟩,⟨⟨Z340,Z3194,Z340,Z340⟩,⟨Z1229,Z3787,Z1229,Z1229⟩,Z1859,Z2412⟩,⟨⟨(R Z614 u80 80),Z3302,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u89 Z1382 89),Z3914,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2006,(R u116 Z2659 116)⟩⟩,⟨⟨⟨Z139,Z2831,Z139,Z139⟩,⟨(R Z932 u81 81),Z3524,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1555,(R u105 Z2207 105)⟩,⟨⟨Z257,Z3056,Z257,Z257⟩,⟨Z1095,Z3677,Z1095,Z1095⟩,Z1732,Z2329⟩,⟨⟨Z391,Z3231,Z391,Z391⟩,⟨Z1246,Z3843,Z1246,Z1246⟩,(R Z1894 u33 33),Z2435⟩,⟨⟨(R u14 Z679 14),Z3324,(R u14 Z679 14),(R u14 Z679 14)⟩,Z1413,Z2028,(R u116 Z2675 116)⟩⟩,⟨⟨⟨Z162,(R u116 Z2873 116),Z162,Z162⟩,⟨Z968,Z3559,Z968,Z968⟩,Z1581,Z2238⟩,⟨⟨Z289,Z3108,Z289,Z289⟩,⟨(R Z1145 u118 118),Z3722,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1773,(R u14 Z2349 14)⟩,⟨⟨Z501,Z3261,Z501,Z501⟩,⟨(R u25 Z1293 25),Z3865,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1930,(R Z2487 u80 80)⟩,⟨⟨Z761,Z3355,Z761,Z761⟩,Z1438,Z2072,(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2736,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z768,Z3392,Z768,Z768⟩,Z1447,Z2077⟩,⟨⟨Z174,(R u116 Z2884 116),Z174,Z174⟩,⟨(R Z986 u81 81),Z3575,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1586,Z2243⟩,⟨⟨(R Z298 u78 78),Z3119,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1160,Z3732,Z1160,Z1160⟩,Z1785,Z2367⟩,⟨⟨(R Z533 u9 9),Z3266,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1314,Z3871,Z1314,Z1314⟩,(R Z1945 u40 40),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 Z787 16),Z3447,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u89 Z1492 89),(R u41 Z2125 41)⟩,⟨⟨Z193,Z2985,Z193,Z193⟩,⟨(R u116 Z1033 116),Z3620,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u16 Z1612 16),Z2266⟩,⟨⟨Z322,Z3158,Z322,Z322⟩,⟨Z1184,Z3764,Z1184,Z1184⟩,Z1833,Z2397⟩,⟨⟨(R u16 Z584 16),Z3284,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u25 Z1354 25),Z3896,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1976 u118 118),(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z899,Z3503,Z899,Z899⟩,(R u14 Z1520 14),(R u41 Z2172 41)⟩,⟨⟨(R u65 Z231 65),(R Z3022 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1071,Z3660,Z1071,Z1071⟩,(R Z1658 u80 80),(R u105 Z2303 105)⟩,⟨⟨Z349,(R Z3208 u118 118),Z349,Z349⟩,⟨Z1235,Z3803,Z1235,Z1235⟩,Z1871,Z2417⟩,⟨⟨(R u14 Z621 14),Z3307,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1401,Z2016,(R u116 Z2664 116)⟩⟩,⟨⟨⟨Z150,Z2836,Z150,Z150⟩,⟨Z942,Z3531,Z942,Z942⟩,Z1562,(R u105 Z2212 105)⟩,⟨⟨(R u14 Z262 14),(R Z3077 u52 52),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1117 u24 24),Z3686,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1751,(R u14 Z2338 14)⟩,⟨⟨(R Z401 u80 80),Z3236,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u25 Z1261 25),Z3852,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1901,Z2466⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z3331,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,Z1425,Z2061,(R u116 Z2680 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2743,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z772 u80 80),Z3397,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u25 Z1464 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z179,Z2946,Z179,Z179⟩,⟨Z997,Z3586,Z997,Z997⟩,Z1593,Z2254⟩,⟨⟨Z304,Z3133,Z304,Z304⟩,⟨Z1165,Z3739,Z1165,Z1165⟩,Z1796,(R Z2378 u78 78)⟩,⟨⟨Z545,Z3270,Z545,Z545⟩,⟨(R u89 Z1319 89),Z3875,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1950 u40 40),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z3456,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,(R u14 Z1503 14),(R u105 Z2145 105)⟩,⟨⟨(R u1 Z201 1),Z2991,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,Z3639,Z1042,Z1042⟩,Z1636,Z2270⟩,⟨⟨Z330,Z3180,Z330,Z330⟩,⟨Z1192,Z3771,Z1192,Z1192⟩,(R (R Z1844 u40 40) u52 52),Z2401⟩,⟨⟨Z595,Z3295,Z595,Z595⟩,⟨(R u89 Z1369 89),Z3903,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1992,(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z908 u17 17),Z3509,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1537,(R u41 Z2183 41)⟩,⟨⟨(R u65 Z238 65),Z3031,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1078,Z3666,Z1078,Z1078⟩,Z1725,(R u105 Z2313 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3213,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1239,Z3827,Z1239,Z1239⟩,Z1879,Z2424⟩,⟨⟨Z658,Z3311,Z658,Z658⟩,Z1405,Z2020,(R u116 Z2668 116)⟩⟩,⟨⟨⟨Z155,(R (R Z2861 u40 40) u52 52),Z155,Z155⟩,⟨Z953,Z3538,Z953,Z953⟩,Z1569,Z2229⟩,⟨⟨Z266,(R u116 Z3093 116),Z266,Z266⟩,⟨(R Z1121 u24 24),Z3701,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1759 u97 97),(R u14 Z2342 14)⟩,⟨⟨Z459,Z3250,Z459,Z459⟩,⟨(R u89 Z1277 89),Z3857,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1911,Z2475⟩,⟨⟨Z724,Z3338,Z724,Z724⟩,Z1430,Z2065,(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,Z3418,Z776,Z776⟩,(R u89 Z1478 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z184,Z2960,Z184,Z184⟩,⟨(R (R Z1012 u24 24) u52 52),Z3609,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1597,Z2258⟩,⟨⟨Z310,Z3140,Z310,Z310⟩,⟨(R Z1170 u24 24),Z3756,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1812 u97 97),Z2382⟩,⟨⟨Z555,Z3274,Z555,Z555⟩,⟨(R u89 Z1323 89),Z3880,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1959,(R Z2548 u52 52)⟩⟩,⟨⟨⟨Z88,Z2802,Z88,Z88⟩,⟨(R u16 Z795 16),Z3488,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1511,(R u105 Z2149 105)⟩,⟨⟨(R u1 Z211 1),Z3004,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1050,Z3647,Z1050,Z1050⟩,Z1645,(R u41 Z2277 41)⟩,⟨⟨Z334,Z3184,Z334,Z334⟩,⟨Z1198,Z3778,Z1198,Z1198⟩,Z1853,Z2408⟩,⟨⟨Z611,Z3299,Z611,Z611⟩,⟨(R u89 Z1379 89),Z3909,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z2000 u40 40),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,Z3515,Z923,Z923⟩,(R Z1549 u78 78),(R u105 Z2198 105)⟩,⟨⟨(R u14 Z249 14),(R Z3049 u121 121),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1091 u81 81),Z3672,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1729,(R u105 Z2320 105)⟩,⟨⟨Z385,Z3224,Z385,Z385⟩,⟨Z1243,Z3831,Z1243,Z1243⟩,Z1887,Z2428⟩,⟨⟨(R (R Z667 u73 73) u78 78),Z3319,(R (R Z667 u73 73) u78 78),(R (R Z667 u73 73) u78 78)⟩,Z1410,Z2025,(R u116 Z2672 116)⟩⟩,⟨⟨⟨Z159,(R (R (R Z2865 u24 24) u40 40) u52 52),Z159,Z159⟩,⟨(R Z960 u17 17),Z3553,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1573,Z2234⟩,⟨⟨Z283,Z3101,Z283,Z283⟩,⟨Z1142,Z3708,Z1142,Z1142⟩,Z1770,Z2346⟩,⟨⟨(R Z483 u9 9),Z3258,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u25 Z1290 25),Z3861,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1923 u97 97),(R Z2484 u80 80)⟩,⟨⟨Z741,Z3345,Z741,Z741⟩,Z1434,Z2069,Z2705⟩⟩⟩,⟨⟨⟨⟨Z61,Z2751,Z61,Z61⟩,⟨(R u16 (R u14 Z781 14) 16),Z3439,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,(R u89 Z1485 89),(R u41 Z2120 41)⟩,⟨⟨Z188,(R Z2970 u57 57),Z188,Z188⟩,⟨Z1023,Z3615,Z1023,Z1023⟩,Z1605,Z2262⟩,⟨⟨Z318,(R Z3152 u121 121),Z318,Z318⟩,⟨Z1174,Z3760,Z1174,Z1174⟩,Z1818,Z2388⟩,⟨⟨(R Z564 u73 73),Z3278,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1342 25),Z3884,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1972,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2806,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z894,Z3495,Z894,Z894⟩,(R u14 Z1516 14),(R u105 Z2153 105)⟩,⟨⟨(R u65 Z221 65),Z3008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1058,Z3653,Z1058,Z1058⟩,Z1654,(R u41 Z2288 41)⟩,⟨⟨Z341,Z3200,Z341,Z341⟩,⟨Z1230,Z3789,Z1230,Z1230⟩,(R u116 Z1860 116),Z2413⟩,⟨⟨(R Z616 u80 80),Z3303,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u89 Z1383 89),Z3915,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2007,(R u116 Z2660 116)⟩⟩,⟨⟨⟨Z141,Z2832,Z141,Z141⟩,⟨(R Z933 u81 81),Z3525,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1557,(R u105 Z2208 105)⟩,⟨⟨(R u14 Z258 14),Z3062,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1101,Z3679,Z1101,Z1101⟩,(R Z1736 u33 33),Z2331⟩,⟨⟨Z392,Z3232,Z392,Z392⟩,⟨Z1247,Z3845,Z1247,Z1247⟩,(R Z1896 u33 33),(R u16 Z2442 16)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3325,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,Z1414,Z2029,(R u116 Z2676 116)⟩⟩,⟨⟨⟨Z163,Z2874,Z163,Z163⟩,⟨Z969,Z3560,Z969,Z969⟩,Z1582,Z2239⟩,⟨⟨Z292,Z3109,Z292,Z292⟩,⟨(R Z1146 u118 118),Z3725,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1774,Z2357⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3262,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,⟨(R u25 Z1295 25),Z3866,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1931,(R u49 Z2490 49)⟩,⟨⟨Z762,Z3357,Z762,Z762⟩,Z1439,Z2073,(R u113 Z2724 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z769,Z3393,Z769,Z769⟩,(R u25 Z1448 25),Z2079⟩,⟨⟨Z175,(R u116 Z2885 116),Z175,Z175⟩,⟨(R Z988 u81 81),Z3577,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1587,Z2245⟩,⟨⟨(R Z299 u78 78),(R Z3126 u57 57),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1162,Z3733,Z1162,Z1162⟩,(R Z1787 u33 33),Z2369⟩,⟨⟨(R Z536 u9 9),Z3267,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1315 89),Z3872,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1946 u40 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2791,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z3449,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,Z1497,(R u41 Z2126 41)⟩,⟨⟨Z194,Z2988,Z194,Z194⟩,⟨(R u116 Z1034 116),Z3632,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u16 Z1618 16),Z2267⟩,⟨⟨Z326,Z3164,Z326,Z326⟩,⟨Z1185,Z3765,Z1185,Z1185⟩,(R (R Z1839 u40 40) u52 52),Z2398⟩,⟨⟨Z589,Z3291,Z589,Z589⟩,⟨(R u25 Z1356 25),Z3898,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1977,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z113,Z2818,Z113,Z113⟩,⟨Z901,Z3505,Z901,Z901⟩,Z1528,(R u41 Z2173 41)⟩,⟨⟨(R u65 Z232 65),(R Z3023 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1072,Z3661,Z1072,Z1072⟩,Z1712,(R u105 Z2307 105)⟩,⟨⟨Z352,(R Z3209 u118 118),Z352,Z352⟩,⟨Z1236,Z3806,Z1236,Z1236⟩,Z1873,Z2418⟩,⟨⟨(R u14 Z622 14),Z3308,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1402,Z2017,(R u116 Z2665 116)⟩⟩,⟨⟨⟨Z151,Z2838,Z151,Z151⟩,⟨Z943,Z3533,Z943,Z943⟩,Z1563,Z2221⟩,⟨⟨Z263,(R Z3078 u52 52),Z263,Z263⟩,⟨(R Z1118 u24 24),Z3688,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1753,(R u14 Z2339 14)⟩,⟨⟨(R Z403 u80 80),Z3241,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3853,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1905,Z2469⟩,⟨⟨(R u14 Z688 14),Z3333,(R u14 Z688 14),(R u14 Z688 14)⟩,Z1426,Z2062,Z2681⟩⟩⟩,⟨⟨⟨⟨Z35,Z2744,Z35,Z35⟩,⟨(R Z773 u80 80),Z3399,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u25 Z1465 25),(R u105 Z2101 105)⟩,⟨⟨Z180,Z2957,Z180,Z180⟩,⟨Z1003,Z3589,Z1003,Z1003⟩,Z1594,Z2255⟩,⟨⟨Z306,Z3134,Z306,Z306⟩,⟨Z1167,Z3752,Z1167,Z1167⟩,Z1797,(R Z2379 u78 78)⟩,⟨⟨Z546,Z3271,Z546,Z546⟩,⟨(R u89 Z1320 89),Z3876,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1951,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z3458,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,(R u14 Z1508 14),(R u105 Z2146 105)⟩,⟨⟨(R u1 Z205 1),(R Z2996 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1044,Z3641,Z1044,Z1044⟩,Z1637,Z2272⟩,⟨⟨Z331,Z3181,Z331,Z331⟩,⟨Z1195,Z3773,Z1195,Z1195⟩,(R u116 Z1847 116),Z2402⟩,⟨⟨Z599,Z3296,Z599,Z599⟩,⟨(R u89 Z1370 89),Z3904,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1995,(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z920,Z3510,Z920,Z920⟩,Z1539,(R u41 Z2184 41)⟩,⟨⟨(R u65 Z239 65),Z3032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,Z3668,Z1082,Z1082⟩,Z1726,(R u105 Z2314 105)⟩,⟨⟨Z380,Z3214,Z380,Z380⟩,⟨Z1240,Z3828,Z1240,Z1240⟩,Z1880,Z2425⟩,⟨⟨Z659,Z3312,Z659,Z659⟩,Z1407,Z2022,(R u116 Z2669 116)⟩⟩,⟨⟨⟨Z156,(R (R Z2862 u24 24) u52 52),Z156,Z156⟩,⟨Z954,Z3539,Z954,Z954⟩,Z1570,Z2231⟩,⟨⟨(R u14 Z267 14),Z3094,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1126,Z3703,Z1126,Z1126⟩,(R Z1761 u97 97),Z2343⟩,⟨⟨(R u14 Z471 14),Z3252,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3858,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1912,Z2478⟩,⟨⟨(R u16 Z730 16),Z3339,(R u16 Z730 16),(R u16 Z730 16)⟩,Z1431,Z2066,(R u49 Z2698 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2748,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 (R u14 Z778 14) 16),Z3427,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,(R u89 Z1479 89),Z2117⟩,⟨⟨Z185,Z2961,Z185,Z185⟩,⟨(R (R Z1014 u24 24) u52 52),Z3611,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1598,Z2259⟩,⟨⟨Z314,Z3141,Z314,Z314⟩,⟨(R Z1171 u24 24),Z3757,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1814 u97 97),Z2384⟩,⟨⟨Z556,Z3275,Z556,Z556⟩,⟨(R u89 Z1324 89),Z3881,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1965,(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2803,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z796 16),Z3489,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u14 Z1512 14),(R u105 Z2150 105)⟩,⟨⟨(R u1 Z212 1),Z3005,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1051,Z3649,Z1051,Z1051⟩,Z1647,(R u41 Z2282 41)⟩,⟨⟨Z335,Z3190,Z335,Z335⟩,⟨Z1199,Z3783,Z1199,Z1199⟩,(R u116 Z1854 116),Z2410⟩,⟨⟨(R Z612 u80 80),Z3300,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u89 Z1380 89),Z3910,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z2001 u40 40),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z3521,Z926,Z926⟩,(R Z1551 u78 78),(R u105 Z2199 105)⟩,⟨⟨(R u14 Z255 14),(R Z3051 u121 121),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1093 u81 81),Z3674,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1730,(R u105 Z2321 105)⟩,⟨⟨Z386,Z3227,Z386,Z386⟩,⟨Z1244,Z3832,Z1244,Z1244⟩,(R Z1892 u33 33),Z2429⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3321,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,Z1411,Z2026,(R u116 Z2673 116)⟩⟩,⟨⟨⟨Z160,(R (R (R Z2866 u24 24) u40 40) u52 52),Z160,Z160⟩,⟨(R Z962 u17 17),Z3555,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1574,Z2235⟩,⟨⟨Z285,Z3105,Z285,Z285⟩,⟨(R Z1143 u118 118),Z3716,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1771,(R u14 Z2347 14)⟩,⟨⟨Z499,Z3259,Z499,Z499⟩,⟨(R u25 Z1291 25),Z3862,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1924,(R Z2485 u80 80)⟩,⟨⟨Z743,Z3351,Z743,Z743⟩,Z1436,Z2070,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z2752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 Z783 16),Z3441,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u89 Z1486 89),(R u41 Z2121 41)⟩,⟨⟨Z190,(R Z2971 u57 57),Z190,Z190⟩,⟨(R u116 Z1024 116),Z3616,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1606,Z2263⟩,⟨⟨Z319,(R Z3153 u121 121),Z319,Z319⟩,⟨Z1177,Z3761,Z1177,Z1177⟩,Z1820,Z2390⟩,⟨⟨Z565,Z3279,Z565,Z565⟩,⟨(R u25 Z1343 25),Z3885,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1973 u118 118),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2807,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z895,Z3496,Z895,Z895⟩,(R u14 Z1517 14),Z2169⟩,⟨⟨(R u65 Z225 65),Z3009,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1067 u17 17),Z3654,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1655 u80 80),(R u41 Z2293 41)⟩,⟨⟨Z343,(R Z3205 u118 118),Z343,Z343⟩,⟨Z1232,Z3791,Z1232,Z1232⟩,(R u116 Z1861 116),Z2414⟩,⟨⟨(R Z617 u80 80),Z3304,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1392,Z3916,Z1392,Z1392⟩,Z2011,(R u116 Z2661 116)⟩⟩,⟨⟨⟨Z147,Z2833,Z147,Z147⟩,⟨(R Z934 u81 81),Z3527,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1558,(R u105 Z2209 105)⟩,⟨⟨Z259,Z3064,Z259,Z259⟩,⟨Z1102,Z3680,Z1102,Z1102⟩,(R Z1737 u33 33),Z2332⟩,⟨⟨Z395,Z3233,Z395,Z395⟩,⟨Z1249,Z3847,Z1249,Z1249⟩,(R Z1897 u33 33),(R Z2456 u40 40)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3326,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,Z1415,Z2057,(R u116 Z2677 116)⟩⟩,⟨⟨⟨Z165,Z2875,Z165,Z165⟩,⟨Z979,Z3561,Z979,Z979⟩,Z1583,Z2240⟩,⟨⟨(R Z294 u78 78),Z3113,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u118 118),Z3726,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1775,Z2358⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3263,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,⟨(R u25 Z1296 25),Z3868,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1933,(R u49 Z2491 49)⟩,⟨⟨Z763,Z3361,Z763,Z763⟩,Z1440,Z2074,(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,Z3394,Z770,Z770⟩,(R u25 Z1458 25),(R u41 Z2085 41)⟩,⟨⟨Z176,Z2886,Z176,Z176⟩,⟨Z989,Z3581,Z989,Z989⟩,Z1588,Z2246⟩,⟨⟨Z300,(R Z3130 u57 57),Z300,Z300⟩,⟨Z1163,Z3735,Z1163,Z1163⟩,(R Z1789 u33 33),Z2372⟩,⟨⟨Z543,Z3268,Z543,Z543⟩,⟨(R u89 Z1316 89),Z3873,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1947 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z3452,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,Z1500,Z2143⟩,⟨⟨(R u1 Z195 1),Z2989,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u116 Z1035 116),Z3635,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z1628 u24 24),Z2268⟩,⟨⟨Z328,Z3177,Z328,Z328⟩,⟨Z1187,Z3767,Z1187,Z1187⟩,(R (R Z1841 u40 40) u52 52),Z2399⟩,⟨⟨Z593,Z3293,Z593,Z593⟩,⟨Z1366,Z3901,Z1366,Z1366⟩,Z1988,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2819,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z902,Z3506,Z902,Z902⟩,Z1530,(R u41 Z2181 41)⟩,⟨⟨(R u65 Z233 65),(R Z3025 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1076,Z3663,Z1076,Z1076⟩,Z1723,(R u105 Z2308 105)⟩,⟨⟨Z353,(R Z3210 u118 118),Z353,Z353⟩,⟨Z1237,Z3823,Z1237,Z1237⟩,Z1874,Z2422⟩,⟨⟨(R u14 Z626 14),Z3309,(R u14 Z626 14),(R u14 Z626 14)⟩,Z1403,Z2018,(R u116 Z2666 116)⟩⟩,⟨⟨⟨Z153,Z2839,Z153,Z153⟩,⟨Z945,Z3534,Z945,Z945⟩,Z1567,Z2223⟩,⟨⟨(R u14 Z264 14),Z3081,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1119 u24 24),Z3697,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1756,Z2340⟩,⟨⟨(R Z404 u80 80),Z3245,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u89 Z1272 89),Z3854,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1906,Z2472⟩,⟨⟨(R u14 Z690 14),Z3335,(R u14 Z690 14),(R u14 Z690 14)⟩,Z1427,Z2063,(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2745,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z3412,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1471,(R u105 Z2102 105)⟩,⟨⟨Z181,Z2958,Z181,Z181⟩,⟨(R Z1010 u24 24),Z3591,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1595,Z2256⟩,⟨⟨Z307,Z3135,Z307,Z307⟩,⟨Z1168,Z3753,Z1168,Z1168⟩,Z1798,(R Z2380 u78 78)⟩,⟨⟨Z547,Z3272,Z547,Z547⟩,⟨(R u89 Z1321 89),Z3877,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1954,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z3465,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,Z1509,(R u105 Z2147 105)⟩,⟨⟨(R u1 Z206 1),(R Z2997 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1045,Z3644,Z1045,Z1045⟩,Z1641,Z2273⟩,⟨⟨Z332,Z3182,Z332,Z332⟩,⟨Z1196,Z3774,Z1196,Z1196⟩,Z1848,Z2404⟩,⟨⟨Z600,Z3297,Z600,Z600⟩,⟨(R u89 Z1371 89),Z3907,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R Z1998 u40 40),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z921,Z3512,Z921,Z921⟩,Z1541,Z2195⟩,⟨⟨Z244,Z3042,Z244,Z244⟩,⟨Z1084,Z3670,Z1084,Z1084⟩,Z1727,(R u105 Z2315 105)⟩,⟨⟨Z382,Z3221,Z382,Z382⟩,⟨Z1241,Z3829,Z1241,Z1241⟩,Z1881,Z2426⟩,⟨⟨Z660,Z3317,Z660,Z660⟩,Z1408,Z2023,(R u116 Z2670 116)⟩⟩,⟨⟨⟨Z157,(R (R (R Z2863 u24 24) u40 40) u52 52),Z157,Z157⟩,⟨Z955,Z3542,Z955,Z955⟩,Z1571,Z2232⟩,⟨⟨Z276,(R u116 Z3095 116),Z276,Z276⟩,⟨Z1127,Z3704,Z1127,Z1127⟩,(R Z1762 u97 97),(R u14 Z2344 14)⟩,⟨⟨(R u14 Z477 14),Z3256,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1288,Z3859,Z1288,Z1288⟩,Z1913,Z2482⟩,⟨⟨(R u16 Z732 16),Z3340,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1432,Z2067,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 (R u14 Z779 14) 16),Z3428,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,(R u89 Z1480 89),(R u41 Z2118 41)⟩,⟨⟨Z186,Z2963,Z186,Z186⟩,⟨(R (R Z1015 u24 24) u52 52),Z3613,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1599,Z2260⟩,⟨⟨Z316,Z3145,Z316,Z316⟩,⟨(R Z1172 u24 24),Z3758,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1815 u97 97),Z2385⟩,⟨⟨Z557,Z3276,Z557,Z557⟩,⟨Z1340,Z3882,Z1340,Z1340⟩,Z1968,(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2804,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u16 Z797 16),Z3491,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u14 Z1514 14),(R u105 Z2151 105)⟩,⟨⟨(R u1 Z213 1),Z3006,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1052,Z3651,Z1052,Z1052⟩,Z1650,(R u41 Z2283 41)⟩,⟨⟨Z336,Z3191,Z336,Z336⟩,⟨Z1228,Z3784,Z1228,Z1228⟩,Z1857,Z2411⟩,⟨⟨(R Z613 u80 80),Z3301,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u89 Z1381 89),Z3911,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2002 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z931 u81 81),Z3522,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1553,(R u105 Z2200 105)⟩,⟨⟨(R u14 Z256 14),Z3052,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1094 u81 81),Z3675,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1731,Z2326⟩,⟨⟨Z389,Z3230,Z389,Z389⟩,⟨Z1245,Z3842,Z1245,Z1245⟩,(R Z1893 u33 33),Z2434⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z3323,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,Z1412,Z2027,(R u116 Z2674 116)⟩⟩,⟨⟨⟨Z161,(R u116 Z2871 116),Z161,Z161⟩,⟨Z967,Z3557,Z967,Z967⟩,Z1576,Z2237⟩,⟨⟨Z286,Z3107,Z286,Z286⟩,⟨(R Z1144 u118 118),Z3719,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1772,(R u14 Z2348 14)⟩,⟨⟨Z500,Z3260,Z500,Z500⟩,⟨(R u25 Z1292 25),Z3864,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1929,(R Z2486 u80 80)⟩,⟨⟨Z750,Z3352,Z750,Z750⟩,Z1437,Z2071,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u16 Z784 16),Z3445,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u89 Z1490 89),(R u41 Z2122 41)⟩,⟨⟨Z191,Z2983,Z191,Z191⟩,⟨(R u116 Z1025 116),Z3617,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1607,Z2264⟩,⟨⟨Z320,(R Z3156 u121 121),Z320,Z320⟩,⟨Z1180,Z3762,Z1180,Z1180⟩,Z1822,Z2392⟩,⟨⟨Z573,Z3281,Z573,Z573⟩,⟨(R u25 Z1345 25),Z3886,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1974 u118 118),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2815,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z896,Z3500,Z896,Z896⟩,Z1518,Z2170⟩,⟨⟨(R u65 Z226 65),Z3016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u17 17),Z3656,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1656 u80 80),(R u41 Z2295 41)⟩,⟨⟨Z344,(R Z3206 u118 118),Z344,Z344⟩,⟨Z1233,Z3792,Z1233,Z1233⟩,(R u116 Z1863 116),Z2415⟩,⟨⟨Z618,Z3305,Z618,Z618⟩,Z1394,Z2013,(R u116 Z2662 116)⟩⟩,⟨⟨⟨Z148,Z2834,Z148,Z148⟩,⟨Z936,Z3528,Z936,Z936⟩,Z1560,(R u105 Z2210 105)⟩,⟨⟨Z260,(R Z3073 u52 52),Z260,Z260⟩,⟨Z1112,Z3682,Z1112,Z1112⟩,Z1749,(R u14 Z2333 14)⟩,⟨⟨Z398,Z3234,Z398,Z398⟩,⟨Z1250,Z3848,Z1250,Z1250⟩,Z1899,Z2463⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3327,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,Z1417,Z2058,(R u116 Z2678 116)⟩⟩,⟨⟨⟨Z172,Z2876,Z172,Z172⟩,⟨Z980,Z3568,Z980,Z980⟩,Z1584,Z2241⟩,⟨⟨(R Z295 u78 78),Z3114,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,Z3729,Z1148,Z1148⟩,Z1782,Z2363⟩,⟨⟨Z512,Z3264,Z512,Z512⟩,⟨(R u25 Z1297 25),Z3869,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1941,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z765,Z3384,Z765,Z765⟩,Z1442,Z2075,(R u113 Z2726 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688759 ok688759)

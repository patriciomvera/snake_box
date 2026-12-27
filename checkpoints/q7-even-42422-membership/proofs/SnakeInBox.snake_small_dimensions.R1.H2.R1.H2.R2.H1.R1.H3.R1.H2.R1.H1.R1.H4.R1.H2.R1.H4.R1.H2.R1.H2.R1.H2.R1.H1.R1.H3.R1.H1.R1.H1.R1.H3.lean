import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s700403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040911015) (lf 57349) (lf 57349)) (node (lf 119307280507029) (lf 70926889525345) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766673) (lf 3457393) (lf 106114751766673) (lf 106114751766673)) (lf 58829174300683)) (node (node (lf 40133852274697) (lf 62129856897071) (lf 40133852274697) (lf 40133852274697)) (node (lf 999903581552427150) (lf 3391755) (lf 999903581552427150) (lf 999903581552427150)) (lf 66524279136297) (lf 8781650092566125297862)) (node (node (lf 81000833945388945089052676) (lf 136355885383860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100616656707719) (lf 3457325) (lf 100616656707719) (lf 100616656707719)) (lf 68723570810909) (lf 66526963769417)) (node (node (lf 1140973581) (lf 68727732084829) (lf 1140973581) (lf 1140973581)) (node (lf 33538124849165) (lf 3375437) (lf 33538124849165) (lf 33538124849165)) (lf 55531042054213) (lf 140202833862863))) (node (node (node (lf 78582687194285503361908741) (lf 57731139051561) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1270046982634954762) (lf 141304358904001) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 168229171806260) (lf 3342711) (lf 168229171806260) (lf 168229171806260)) (lf 42336231399437)) (node (node (lf 110511187370117) (lf 132507192058031) (lf 110511187370117) (lf 110511187370117)) (node (lf 6510092317) (lf 3277077) (lf 6510092317) (lf 6510092317)) (lf 106115288719513) (lf 123709085556937)) (node (node (lf 112711552835717) (lf 136905775440055) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999397) (lf 3473717) (lf 57728185999397) (lf 57728185999397)) (lf 69823216705583) (lf 2056413)) (node (node (lf 936845489248256140) (lf 141304224768221) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 96768634470540) (lf 3293523) (lf 96768634470540) (lf 96768634470540)) (lf 1630279) (lf 141302345490653))) (node (node (node (lf 4764803079) (lf 8255266859) (lf 4764803079) (lf 4764803079)) (node (lf 6241361933) (lf 9482770504547611443392) (lf 6241361933) (lf 6241361933)) (node (lf 12416622757) (lf 3375485) (lf 12416622757) (lf 12416622757)) (lf 936861435992506508)) (node (node (lf 5033385995) (lf 13577380161132323242088) (lf 5033385995) (lf 5033385995)) (node (lf 10773348927599102173188) (lf 3522847) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9150418326558640242840) (lf 6241853525)) (node (node (lf 43432789811215) (lf 113643749955258445950943288) (lf 43432789811215) (lf 43432789811215)) (node (lf 828755251310133384) (lf 3244351) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 99516071190661) (lf 69826975096895) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943849737030778894) (lf 3293535) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 127007083520135) (lf 876647))) (node (node (node (lf 13356032135) (lf 68727060930661) (lf 13356032135) (lf 13356032135)) (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (node (lf 12819308727) (lf 1245208) (lf 12819308727) (lf 12819308727)) (lf 12322920488879339945998)) (node (node (lf 24740152582155) (lf 68727597867109) (lf 24740152582155) (lf 24740152582155)) (node (lf 30239724216359) (lf 3309863) (lf 30239724216359) (lf 30239724216359)) (lf 16845856923) (lf 5839052823)) (node (node (lf 96216999387271) (lf 2056315) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361732267) (lf 3227975) (lf 129204361732267) (lf 129204361732267)) (lf 8657575997) (lf 53332690001999)) (node (node (lf 100615985488007) (lf 9445881518900173848766) (lf 100615985488007) (lf 100615985488007)) (node (lf 8781505959783715651726) (lf 3391845) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101532526851584983048) (lf 16443547813)))) (node (node (node (node (lf 1106053) (lf 1108016365720617126) (lf 1106053) (lf 1106053)) (node (lf 101715094446217) (lf 70926621089857) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 3178869) (lf 132504104607913) (lf 132504104607913)) (lf 13893214411)) (node (node (lf 79791760533807327459983364) (lf 69826438324303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6509813789) (lf 3244301) (lf 6509813789) (lf 6509813789)) (lf 66524816023605) (lf 8781650092566125265038)) (node (node (lf 112709673787531) (lf 69827109511255) (lf 112709673787531) (lf 112709673787531)) (node (lf 819750800968704134) (lf 3408175) (lf 819750800968704134) (lf 819750800968704134)) (lf 95509714816837451367415836) (lf 103971162662587912732344344)) (node (node (lf 97316511015053) (lf 68727731888189) (lf 97316511015053) (lf 97316511015053)) (node (lf 11068316684945203691532) (lf 3490125) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 46734412128261) (lf 14966972575))) (node (node (node (lf 13221568645) (lf 66527500509225) (lf 13221568645) (lf 13221568645)) (node (lf 10671595675) (lf 141304224751809) (lf 10671595675) (lf 10671595675)) (node (lf 12483739828) (lf 3449251) (lf 12483739828) (lf 12483739828)) (lf 59929625468997)) (node (node (lf 110512261177481) (lf 140203773485263) (lf 110512261177481) (lf 110512261177481)) (node (lf 6510092305) (lf 3227927) (lf 6510092305) (lf 6510092305)) (lf 136901614297241) (lf 123709085556881)) (node (node (lf 7527046280383705464964) (lf 139654554501302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940896786378440740) (lf 3473719) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216672799) (lf 1826971)) (node (node (lf 15944596496389) (lf 139105000128732) (lf 15944596496389) (lf 15944596496389)) (node (lf 34637770743847) (lf 3473749) (lf 34637770743847) (lf 34637770743847)) (lf 56630687899719) (lf 123709890961617))) (node (node (node (lf 2617434119) (lf 16040943819) (lf 2617434119) (lf 2617434119)) (node (lf 86322065875085) (lf 3195139) (lf 86322065875085) (lf 86322065875085)) (node (lf 16443154597) (lf 3473789) (lf 16443154597) (lf 16443154597)) (lf 1695823)) (node (node (lf 10403029131) (lf 1657395039200706664) (lf 10403029131) (lf 10403029131)) (node (lf 125905692598437) (lf 3293473) (lf 125905692598437) (lf 125905692598437)) (lf 8254890043) (lf 6241820741)) (node (node (lf 43433863536651) (lf 113643749955257345633878072) (lf 43433863536651) (lf 43433863536651)) (node (lf 32438747504683) (lf 3440961) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866527) (lf 15101305037)) (node (node (lf 1237015) (lf 115457138711704186634616894) (lf 1237015) (lf 1237015)) (node (lf 131404458762415) (lf 3408225) (lf 131404458762415) (lf 131404458762415)) (lf 1646665) (lf 1925351))) (node (node (node (lf 22541129293831) (lf 68727060930605) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421577519247) (lf 3514795) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292327) (lf 1409068) (lf 12819292327) (lf 12819292327)) (lf 114912858300559)) (node (node (lf 42334217674763) (lf 66528306044981) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628540153895) (lf 3424553) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311931) (lf 53332287348809)) (node (node (lf 113811198713999) (lf 69827243630651) (lf 113811198713999) (lf 113811198713999)) (node (lf 102816082649227) (lf 3375433) (lf 102816082649227) (lf 102816082649227)) (lf 141300197744817) (lf 53332689936415)) (node (node (lf 3825410071) (lf 70927023841393) (lf 3825410071) (lf 3825410071)) (node (lf 106114751783085) (lf 3424615) (lf 106114751783085) (lf 106114751783085)) (lf 110514274869385) (lf 7449944167)))) (node (node (node (node (lf 1089541) (lf 66527500755017) (lf 1089541) (lf 1089541)) (node (lf 972861642219094152) (lf 141304359002361) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8855301943827497320616) (lf 3309941) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 13758980235)) (node (node (lf 110510650499207) (lf 69826438291503) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362330129) (lf 3260687) (lf 4362330129) (lf 4362330129)) (lf 35737953443865) (lf 132505178595533)) (node (node (lf 86321394720901) (lf 66528440148023) (lf 86321394720901) (lf 86321394720901)) (node (lf 1384489) (lf 3522863) (lf 1384489) (lf 1384489)) (lf 69823350956091) (lf 123709622395033)) (node (node (lf 114910844559503) (lf 68727329235005) (lf 114910844559503) (lf 114910844559503)) (node (lf 90673421238057828838834188) (lf 3440975) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 11953940565911115702276) (lf 1843297))) (node (node (node (lf 11074183301) (lf 7449976939) (lf 11074183301) (lf 11074183301)) (node (lf 102815008776331) (lf 141303956250849) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639445) (lf 3162491) (lf 3825639445) (lf 3825639445)) (lf 12249052438445024641036)) (node (node (lf 7379454317793297612932) (lf 131407143362735) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 29140078370853) (lf 3522841) (lf 29140078370853) (lf 29140078370853)) (lf 101716973658265) (lf 132505178546321)) (node (node (lf 1171471) (lf 66528440393785) (lf 1171471) (lf 1171471)) (node (lf 10920940896786378424328) (lf 3326265) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 96114251522628260181950494) (lf 1126021967398912154)) (node (node (lf 29139004465157) (lf 70927023824991) (lf 29139004465157) (lf 29139004465157)) (node (lf 34637770711055) (lf 3490135) (lf 34637770711055) (lf 34637770711055)) (lf 47834057990151) (lf 9445746397716005191888))) (node (node (node (lf 10134560903) (lf 15772246187) (lf 10134560903) (lf 10134560903)) (node (lf 86321998758028) (lf 3260675) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228325431) (lf 3383707) (lf 4228325431) (lf 4228325431)) (lf 52232104534031)) (node (node (lf 11476787339) (lf 141303419117745) (lf 11476787339) (lf 11476787339)) (node (lf 99517413499013) (lf 3227941) (lf 99517413499013) (lf 99517413499013)) (lf 8254873643) (lf 102762974726248130400518164)) (node (node (lf 43433863667727) (lf 141303956283609) (lf 43433863667727) (lf 43433863667727)) (node (lf 58827831877675) (lf 3547567) (lf 58827831877675) (lf 58827831877675)) (lf 140200551768223) (lf 14832738461)) (node (node (lf 10256632915856673923078) (lf 141304358985919) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015105904783) (lf 3514795) (lf 105015105904783) (lf 105015105904783)) (lf 57730333745223) (lf 7852597349))) (node (node (node (lf 40134925950983) (lf 59930162339885) (lf 40134925950983) (lf 40134925950983)) (node (lf 122608365592731) (lf 3408135) (lf 122608365592731) (lf 122608365592731)) (node (lf 16577388711) (lf 1671244) (lf 16577388711) (lf 16577388711)) (lf 131405666967695)) (node (node (lf 24740957921293) (lf 13724936103172250566708) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628003266567) (lf 3195179) (lf 56628003266567) (lf 56628003266567)) (lf 35738221977645) (lf 48934106505241)) (node (node (lf 96217938911367) (lf 17114833147) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944578930204810) (lf 3490121) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 140750441922744) (lf 69825364418591)) (node (node (lf 31337759285257) (lf 70927023808609) (lf 31337759285257) (lf 31337759285257)) (node (lf 97318524493969) (lf 3359083) (lf 97318524493969) (lf 97318524493969)) (lf 936859236700815496) (lf 7449927751)))) (node (node (node (node (lf 4630618117) (lf 62129454227529) (lf 4630618117) (lf 4630618117)) (node (lf 1269787) (lf 141304358969585) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 3228023) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1053955576194228362)) (node (node (lf 84122371432581) (lf 132507192090831) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362313753) (lf 3457297) (lf 4362313753) (lf 4362313753)) (lf 94298575369917379513745432) (lf 114912858284177)) (node (node (lf 112710479126669) (lf 13798705064517816729654) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833174537) (lf 3277107) (lf 31338833174537) (lf 31338833174537)) (lf 35738356146207) (lf 123159866572952)) (node (node (lf 114910844559497) (lf 114852675792889672658288700) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390243469) (lf 3162451) (lf 97318390243469) (lf 97318390243469)) (lf 125907840311429) (lf 6510321753))) (node (node (node (lf 1105927) (lf 8255299691) (lf 1105927) (lf 1105927)) (node (lf 4093878299) (lf 9482770506747171700960) (lf 4093878299) (lf 4093878299)) (node (lf 3557072917) (lf 3244411) (lf 3557072917) (lf 3557072917)) (lf 12249124504285601103884)) (node (node (lf 5033271307) (lf 8855513644349823500462) (lf 5033271307) (lf 5033271307)) (node (lf 55528894308389) (lf 3293467) (lf 55528894308389) (lf 55528894308389)) (lf 136902151184553) (lf 8855378520966094717072)) (node (node (lf 17043571204103) (lf 66528306077753) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716168319113) (lf 3244349) (lf 101716168319113) (lf 101716168319113)) (lf 106115691372719) (lf 53332555767837)) (node (node (lf 10182981059645284720644) (lf 69827243728959) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11142328850567594852390) (lf 3342681) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12027736550504451858438) (lf 1153045214564909264))) (node (node (node (lf 11208351879) (lf 62129722712109) (lf 11208351879) (lf 11208351879)) (node (lf 120956816359564) (lf 3326211) (lf 120956816359564) (lf 120956816359564)) (node (lf 7986470967) (lf 3506559) (lf 7986470967) (lf 7986470967)) (lf 61029271330831)) (node (node (lf 13624500363) (lf 1153054011731607728) (lf 13624500363) (lf 13624500363)) (node (lf 1026915284316102788) (lf 3162407) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819325083) (lf 6376054855)) (node (node (lf 87420906365067) (lf 9445854497302812229816) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380184383498) (lf 3293509) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 35738356260921) (lf 139103322218653)) (node (node (lf 10256777044239291965446) (lf 140204310257855) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131403384938639) (lf 3228003) (lf 131403384938639) (lf 131403384938639)) (lf 48933166948361) (lf 7852564517))) (node (node (node (lf 22541666164741) (lf 62129856929871) (lf 22541666164741) (lf 22541666164741)) (node (lf 855771350710796430) (lf 3211529) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953558569) (lf 2031736) (lf 35737953558569) (lf 35737953558569)) (lf 131405532717199)) (node (node (lf 42333143932933) (lf 139104933028021) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 3326251) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 68723839311917) (lf 53332287332377)) (node (node (lf 6420178585566483398790) (lf 17114816699) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 24741897609229) (lf 3244363) (lf 24741897609229) (lf 24741897609229)) (lf 1613893) (lf 12913288357382309134366)) (node (node (lf 5973155865) (lf 70927023611969) (lf 5973155865) (lf 5973155865)) (node (lf 132503030849681) (lf 3285391) (lf 132503030849681) (lf 132503030849681)) (lf 1663051) (lf 6912794663))))) (node (node (node (node (node (lf 90117) (lf 16577781959) (lf 90117) (lf 90117)) (node (lf 101715094462601) (lf 70926889525313) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 3482023) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635018)) (node (node (lf 40134926016521) (lf 69826572574799) (lf 40134926016521) (lf 40134926016521)) (node (lf 2080612377) (lf 3490059) (lf 2080612377) (lf 2080612377)) (lf 66524279136281) (lf 8191291231262545068174)) (node (node (lf 81000834017453136196747268) (lf 138554908639412) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617059360903) (lf 3506477) (lf 100617059360903) (lf 100617059360903)) (lf 68723570745373) (lf 53332287234073)) (node (node (lf 1140973577) (lf 68727732084797) (lf 1140973577) (lf 1140973577)) (node (lf 59927477723173) (lf 3391821) (lf 59927477723173) (lf 59927477723173)) (lf 46734143692805) (lf 123710025097375))) (node (node (node (lf 9463472261) (lf 66528037642313) (lf 9463472261) (lf 9463472261)) (node (lf 1270046982769172490) (lf 141304358772929) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 1499317) (lf 3375481) (lf 1499317) (lf 1499317)) (lf 59929625469003)) (node (node (lf 110512261111941) (lf 140203907735759) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362280977) (lf 3293461) (lf 4362280977) (lf 4362280977)) (lf 136902151184567) (lf 132505178579145)) (node (node (lf 112711552966797) (lf 139654621749478) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 3522869) (lf 57727112224777) (lf 57727112224777)) (lf 69823216705567) (lf 1810587)) (node (node (lf 936845489248256136) (lf 140754468946164) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 95119165653132) (lf 3342675) (lf 95119165653132) (lf 95119165653132)) (lf 47834058006599) (lf 123710025179345))) (node (node (node (lf 1543626759) (lf 7181262891) (lf 1543626759) (lf 1543626759)) (node (lf 6241624093) (lf 9482761497348356702400) (lf 6241624093) (lf 6241624093)) (node (lf 12416622741) (lf 3391869) (lf 12416622741) (lf 12416622741)) (lf 990906280989769868)) (node (node (lf 5033517067) (lf 1657386792662171752) (lf 5033517067) (lf 5033517067)) (node (lf 10773348927599370608644) (lf 3211553) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1531963) (lf 5973385285)) (node (node (lf 43433863553039) (lf 113643749955258445950812216) (lf 43433863553039) (lf 43433863553039)) (node (lf 828759099802173576) (lf 3350935) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200686117023) (lf 51132995575837)) (node (node (lf 99516339626117) (lf 69826438225983) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524510351) (lf 3318163) (lf 97318524510351) (lf 97318524510351)) (lf 113263121064070) (lf 194620672491620))) (node (node (node (lf 7305658333200028598407) (lf 62129722662989) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 52228882915343) (lf 3424517) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416639143) (lf 1277980) (lf 12416639143) (lf 12416639143)) (lf 12322920488879339913230)) (node (node (lf 42332338626571) (lf 68727597867093) (lf 42332338626571) (lf 42332338626571)) (node (lf 25841275035655) (lf 3326247) (lf 25841275035655) (lf 25841275035655)) (lf 1126004372998013082) (lf 7986667543)) (node (node (lf 113809185431687) (lf 69827377979499) (lf 113809185431687) (lf 113809185431687)) (node (lf 102815948431499) (lf 3260743) (lf 102815948431499) (lf 102815948431499)) (lf 11806492703664705601592) (lf 69825498701911)) (node (node (lf 100065759912070) (lf 9408965512754617893054) (lf 100065759912070) (lf 100065759912070)) (node (lf 8781505959783715618958) (lf 3424613) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12101532535098123534344) (lf 15369543845)))) (node (node (node (node (lf 1138821) (lf 66528037642343) (lf 1138821) (lf 1138821)) (node (lf 119307280490633) (lf 70926620958785) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030800529) (lf 3195253) (lf 132503030800529) (lf 132503030800529)) (lf 129206509478091)) (node (node (lf 79791760605869319544422404) (lf 69826438324271) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2080579601) (lf 3326221) (lf 2080579601) (lf 2080579601)) (lf 31339638497305) (lf 8781650092016033906830)) (node (node (lf 95118293049483) (lf 69827109511223) (lf 95118293049483) (lf 95118293049483)) (node (lf 1035927981531660455) (lf 3440943) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1564735) (lf 103972048137830297584173080)) (node (node (lf 114908697059469) (lf 70926889361469) (lf 114908697059469) (lf 114908697059469)) (node (lf 11068532865973856059428) (lf 3539277) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 55530505150469) (lf 17114587295))) (node (node (node (lf 10000375941) (lf 108807456308923179341512744) (lf 10000375941) (lf 10000375941)) (node (lf 102814874558603) (lf 141304224686305) (lf 102814874558603) (lf 102814874558603)) (node (lf 1482805) (lf 3473785) (lf 1482805) (lf 1482805)) (lf 51132458639373)) (node (node (lf 110512261243017) (lf 140203773485231) (lf 110512261243017) (lf 110512261243017)) (node (lf 10625756948515482959888) (lf 3277079) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 106115288703145) (lf 132505178579089)) (node (node (lf 7527046286980976582794) (lf 2039929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940888539839889416) (lf 3522871) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823216607263) (lf 2056395)) (node (node (lf 29139004497941) (lf 140754468896988) (lf 29139004497941) (lf 29139004497941)) (node (lf 25841409253391) (lf 3359063) (lf 25841409253391) (lf 25841409253391)) (lf 47833655336967) (lf 141302345474265))) (node (node (node (lf 4765048839) (lf 16040943787) (lf 4765048839) (lf 4765048839)) (node (lf 121506572230805) (lf 3219847) (lf 121506572230805) (lf 121506572230805)) (node (lf 16443154581) (lf 3506557) (lf 16443154581) (lf 16443154581)) (lf 52232104534087)) (node (node (lf 11476770955) (lf 141303419363537) (lf 11476770955) (lf 11476770955)) (node (lf 99517145063557) (lf 3326241) (lf 99517145063557) (lf 99517145063557)) (lf 4228341803) (lf 7852499029)) (node (node (lf 25840603750407) (lf 136905775554777) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841543503883) (lf 3473729) (lf 25841543503883) (lf 25841543503883)) (lf 105015642808479) (lf 16980386013)) (node (node (lf 30238247673863) (lf 115457138711704186097745982) (lf 30238247673863) (lf 30238247673863)) (node (lf 131403519221903) (lf 3440993) (lf 131403519221903) (lf 131403519221903)) (lf 48933166964805) (lf 15705358564))) (node (node (node (lf 40133315338247) (lf 62129722466349) (lf 40133315338247) (lf 40133315338247)) (node (lf 105014032031895) (lf 3547567) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819292311) (lf 1425454) (lf 12819292311) (lf 12819292311)) (lf 131405666967751)) (node (node (lf 15944059559941) (lf 68727329300565) (lf 15944059559941) (lf 15944059559941)) (node (lf 56627600613383) (lf 3457321) (lf 56627600613383) (lf 56627600613383)) (lf 33539064438813) (lf 66526963769431)) (node (node (lf 96217938911371) (lf 1702428837122228282) (lf 96217938911371) (lf 96217938911371)) (node (lf 837765199746654346) (lf 3408201) (lf 837765199746654346) (lf 837765199746654346)) (lf 141300197695665) (lf 69825498701855)) (node (node (lf 31337759301641) (lf 70927023841377) (lf 31337759301641) (lf 31337759301641)) (node (lf 97318524526737) (lf 3457383) (lf 97318524526737) (lf 97318524526737)) (lf 119310502125705) (lf 7047274567)))) (node (node (node (node (lf 2483101701) (lf 66527500754985) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850667668) (lf 141304359002353) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8855234388183685070992) (lf 3342709) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243915)) (node (node (lf 92919001325703) (lf 61029808201775) (lf 92919001325703) (lf 92919001325703)) (node (lf 6509813777) (lf 3375377) (lf 6509813777) (lf 6509813777)) (lf 66524816023593) (lf 114912858316945)) (node (node (lf 95117487743109) (lf 69826975162455) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174565) (lf 3162419) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211759) (lf 136904298930329)) (node (node (lf 97316510998665) (lf 68726792364093) (lf 97316510998665) (lf 97316510998665)) (node (lf 11068532865973856010252) (lf 3457359) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 125907840344261) (lf 53332690051161))) (node (node (node (lf 13221666949) (lf 8255283307) (lf 13221666949) (lf 13221666949)) (node (lf 10671579275) (lf 141303956250817) (lf 10671579275) (lf 10671579275)) (node (lf 7852204085) (lf 3187075) (lf 7852204085) (lf 7852204085)) (lf 12249124496039062568972)) (node (node (lf 1138699) (lf 140203773255855) (lf 1138699) (lf 1138699)) (node (lf 24741763391493) (lf 3162395) (lf 24741763391493) (lf 24741763391493)) (lf 136901614280873) (lf 132506252353681)) (node (node (lf 17043571204107) (lf 66528440295481) (lf 17043571204107) (lf 17043571204107)) (node (lf 92919941079177) (lf 3359035) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405487) (lf 1810525)) (node (node (lf 46732801122309) (lf 70927023595583) (lf 46732801122309) (lf 46732801122309)) (node (lf 61026049777679) (lf 3178841) (lf 61026049777679) (lf 61026049777679)) (lf 56630151012359) (lf 1013431976714764496))) (node (node (node (lf 11208302727) (lf 1126030764498567338) (lf 11208302727) (lf 11208302727)) (node (lf 990878240020267148) (lf 3285391) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655847) (lf 3408255) (lf 3825655847) (lf 3825655847)) (lf 61028197556239)) (node (node (lf 13624270987) (lf 140753663541456) (lf 13624270987) (lf 13624270987)) (node (lf 125906229502117) (lf 3260709) (lf 125906229502117) (lf 125906229502117)) (lf 8254873627) (lf 6376071255)) (node (node (lf 81604190059559036492267526) (lf 136905641107641) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 58826892337163) (lf 3178821) (lf 58826892337163) (lf 58826892337163)) (lf 9371810785588751548590) (lf 16980353181)) (node (node (lf 10256777031044749778950) (lf 141304358887647) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 131404458746027) (lf 3539297) (lf 131404458746027) (lf 131404458746027)) (lf 48933166964745) (lf 7047258181))) (node (node (node (lf 13745036271621) (lf 68726792233005) (lf 13745036271621) (lf 13745036271621)) (node (lf 105014031999119) (lf 3424519) (lf 105014031999119) (lf 105014031999119)) (node (lf 16577388695) (lf 1687630) (lf 16577388695) (lf 16577388695)) (lf 131405532717255)) (node (node (lf 42333143965709) (lf 13724918087123332661300) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628540137479) (lf 3244331) (lf 56628540137479) (lf 56628540137479)) (lf 35738221977629) (lf 66526426882073)) (node (node (lf 113810124955783) (lf 140204713140411) (lf 113810124955783) (lf 113810124955783)) (node (lf 1053944579064422538) (lf 3539273) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140750441922736) (lf 69825364353055)) (node (node (lf 48929945329673) (lf 70927023808577) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030849705) (lf 3391851) (lf 132503030849705) (lf 132503030849705)) (lf 972888033719779464) (lf 7449927719)))) (node (node (node (node (lf 2483200005) (lf 62129454227497) (lf 2483200005) (lf 2483200005)) (node (lf 32437673631771) (lf 141304358969569) (lf 32437673631771) (lf 32437673631771)) (node (lf 450613) (lf 3252619) (lf 450613) (lf 450613)) (lf 1679437)) (node (node (lf 92918464454789) (lf 132507192090799) (lf 92918464454789) (lf 92918464454789)) (node (lf 6509797401) (lf 3490065) (lf 6509797401) (lf 6509797401)) (lf 94300641436780481776877592) (lf 132506252353743)) (node (node (lf 112711552868493) (lf 13798732086115580952630) (lf 112711552868493) (lf 112711552868493)) (node (lf 57728185999399) (lf 3309875) (lf 57728185999399) (lf 57728185999399)) (lf 69823350956079) (lf 136354006106264)) (node (node (lf 792713258540826760) (lf 114852675792889672121417788) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 792728653582860428) (lf 3195219) (lf 792728653582860428) (lf 792728653582860428)) (lf 125358017413317) (lf 8657838169))) (node (node (node (lf 1006706695) (lf 7449960523) (lf 1006706695) (lf 1006706695)) (node (lf 1946329101) (lf 9482770506747171700928) (lf 1946329101) (lf 1946329101)) (node (lf 7852171301) (lf 3277179) (lf 7852171301) (lf 7852171301)) (lf 121509793849485)) (node (node (lf 2885804043) (lf 9372022478413690945710) (lf 2885804043) (lf 2885804043)) (node (lf 55528088969221) (lf 3326235) (lf 55528088969221) (lf 55528088969221)) (lf 136902151184537) (lf 8855446076609906966672)) (node (node (lf 25839664226311) (lf 66528305946681) (lf 25839664226311) (lf 25839664226311)) (node (lf 6789194545579406164104) (lf 3277117) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 10182981059645553156100) (lf 69827243663455) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11142328842320922066958) (lf 3211615) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12027736550504854511622) (lf 1153045214430691536))) (node (node (node (lf 13355835527) (lf 68726792478797) (lf 13355835527) (lf 13355835527)) (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 3691307031) (lf 3539327) (lf 3691307031) (lf 3691307031)) (lf 12322920488879339946054)) (node (node (lf 7453250302387237781643) (lf 1153054011731607728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026919682362613892) (lf 3211559) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16845889723) (lf 7986733143)) (node (node (lf 96216999387275) (lf 1121531563521802424) (lf 96216999387275) (lf 96216999387275)) (node (lf 10994736881380318601226) (lf 3342661) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 4362592317) (lf 139103053652125)) (node (node (lf 87421443301511) (lf 9445881521099734106334) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010555477762724118670) (lf 3260771) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57729259970569) (lf 6778560549))) (node (node (node (lf 40133852209157) (lf 62129856929839) (lf 40133852209157) (lf 40133852209157)) (node (lf 999886538786652302) (lf 3260681) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953558553) (lf 2064508) (lf 35737953558553) (lf 35737953558553)) (lf 131406606491847)) (node (node (lf 42334217674757) (lf 136905641205941) (lf 42334217674757) (lf 42334217674757)) (node (lf 100617059377319) (lf 3375405) (lf 100617059377319) (lf 100617059377319)) (lf 68723839311901) (lf 66526426865737)) (node (node (lf 7600842263877932630150) (lf 1144052860663447738) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403964965) (lf 3260747) (lf 59926403964965) (lf 59926403964965)) (lf 46734412161093) (lf 15101321423)) (node (node (lf 84628054252196339615170568) (lf 70926889590897) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 3375473) (lf 106114751766697) (lf 106114751766697)) (lf 58829174317131) (lf 108203214782563847118569510))))) (node (node (node (node (node (lf 90119) (lf 16577781927) (lf 90119) (lf 90119)) (node (lf 119307280507017) (lf 70926889394241) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833297) (lf 3506545) (lf 132503030833297) (lf 132503030833297)) (lf 1486246156249423882)) (node (node (lf 40134926082057) (lf 69826572574767) (lf 40134926082057) (lf 40134926082057)) (node (lf 2080612369) (lf 3522827) (lf 2080612369) (lf 2080612369)) (lf 35737953542185) (lf 8781587041621250719886)) (node (node (lf 86321394720907) (lf 2023543) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875364007) (lf 3522861) (lf 127005875364007) (lf 127005875364007)) (lf 95507501207548606221221916) (lf 66526963769369)) (node (node (lf 1140957193) (lf 68727732019293) (lf 1140957193) (lf 1140957193)) (node (lf 59926403915789) (lf 3440973) (lf 59926403915789) (lf 59926403915789)) (lf 55530236715013) (lf 140202833862815))) (node (node (node (lf 10000343173) (lf 66528037642281) (lf 10000343173) (lf 10000343173)) (node (lf 87421711769739) (lf 141304224751857) (lf 87421711769739) (lf 87421711769739)) (node (lf 1532085) (lf 3408249) (lf 1532085) (lf 1532085)) (lf 51132458688525)) (node (node (lf 92919001391241) (lf 140203907735727) (lf 92919001391241) (lf 92919001391241)) (node (lf 6509764625) (lf 3326229) (lf 6509764625) (lf 6509764625)) (lf 101717107875993) (lf 114912724066449)) (node (node (lf 6346382602072256233604) (lf 139654621749430) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 3359031) (lf 57728185999369) (lf 57728185999369)) (lf 34638307647519) (lf 1827019)) (node (node (lf 936845489248239752) (lf 1153060609606975708) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96768634421388) (lf 3391829) (lf 96768634421388) (lf 96768634421388)) (lf 56630151028807) (lf 141302345490649))) (node (node (node (lf 2617368583) (lf 109412288176133265261412394) (lf 2617368583) (lf 2617368583)) (node (lf 33537050976269) (lf 3162371) (lf 33537050976269) (lf 33537050976269)) (node (lf 16443187381) (lf 3416479) (lf 16443187381) (lf 16443187381)) (lf 990904631520952460)) (node (node (lf 80396297311661228071944203) (lf 1657395039200723052) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 99517413531813) (lf 3244321) (lf 99517413531813) (lf 99517413531813)) (lf 4228358203) (lf 7852466261)) (node (node (lf 25840603750411) (lf 113643491687329514818043960) (lf 25840603750411) (lf 25840603750411)) (node (lf 828759099802157192) (lf 3375425) (lf 828759099802157192) (lf 828759099802157192)) (lf 105015911243935) (lf 68725718556701)) (node (node (lf 98966248267908) (lf 115457138711704186634747998) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015240155303) (lf 3342687) (lf 105015240155303) (lf 105015240155303)) (lf 126457260597382) (lf 1892581))) (node (node (node (lf 1122313) (lf 62129722662957) (lf 1122313) (lf 1122313)) (node (lf 34636696838159) (lf 3449251) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639127) (lf 1294366) (lf 12416639127) (lf 12416639127)) (lf 100949364644899552838074382)) (node (node (lf 24740957888523) (lf 68727597867061) (lf 24740957888523) (lf 24740957888523)) (node (lf 56628003282983) (lf 3375401) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026797) (lf 103367511432038939215052822)) (node (node (lf 96217938927759) (lf 69827377979451) (lf 96217938927759) (lf 96217938927759)) (node (lf 129205167038635) (lf 3293511) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389105) (lf 53332690001951)) (node (node (lf 100066162565254) (lf 2105473) (lf 100066162565254) (lf 100066162565254)) (node (lf 8781505959233624260750) (lf 3539301) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12101532535098123517960) (lf 134155788124324)))) (node (node (node (node (lf 1138823) (lf 62129454243913) (lf 1138823) (lf 1138823)) (node (lf 119309428007061) (lf 70926084087873) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607889) (lf 3228021) (lf 132504104607889) (lf 132504104607889)) (lf 113813212455051)) (node (node (lf 84122371432583) (lf 61030076637231) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362330137) (lf 3211535) (lf 4362330137) (lf 4362330137)) (lf 66524279119913) (lf 114912858317001)) (node (node (lf 112710479093899) (lf 66528440279127) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035927981128999046) (lf 3457327) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356244527) (lf 103972048106303450790821912)) (node (node (lf 97316511015049) (lf 68727329366109) (lf 97316511015049) (lf 97316511015049)) (node (lf 11068532857727317475340) (lf 3359055) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 55531042021381) (lf 140202699514015))) (node (node (node (lf 11074117765) (lf 108807751456828358694338600) (lf 11074117765) (lf 11074117765)) (node (lf 10537361547) (lf 141304224686273) (lf 10537361547) (lf 10537361547)) (node (lf 4094107701) (lf 3506553) (lf 4094107701) (lf 4094107701)) (lf 59928551661581)) (node (node (lf 7379382255801213173892) (lf 131407411798191) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10625756967207314882584) (lf 3293463) (lf 10625756967207314882584) (lf 10625756967207314882584)) (lf 106115288703129) (lf 132506252353737)) (node (node (lf 7527046286980775231620) (lf 66528440393833) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 89464347826474012186542088) (lf 3178809) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96111964126363120197550110) (lf 1663131)) (node (node (lf 46731190542357) (lf 2089087) (lf 46731190542357) (lf 46731190542357)) (node (lf 34637770743823) (lf 3424599) (lf 34637770743823) (lf 34637770743823)) (lf 56629748359175) (lf 141302345474257))) (node (node (node (lf 79187223900077411688054791) (lf 16846250187) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 121506572230797) (lf 3227907) (lf 121506572230797) (lf 121506572230797)) (node (lf 1098979476296204436) (lf 3539325) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 61028197556295)) (node (node (lf 13624254603) (lf 141303419363505) (lf 13624254603) (lf 13624254603)) (node (lf 125906229469349) (lf 3178789) (lf 125906229469349) (lf 125906229469349)) (lf 8254906427) (lf 7852433477)) (node (node (lf 43432789794823) (lf 141303956299993) (lf 43432789794823) (lf 43432789794823)) (node (lf 58827026571307) (lf 3506497) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833775) (lf 15101304989)) (node (node (lf 47832447049751) (lf 115457138711701987074490430) (lf 47832447049751) (lf 47832447049751)) (node (lf 96218744414351) (lf 3473761) (lf 96218744414351) (lf 96218744414351)) (lf 57729259987013) (lf 1876069))) (node (node (node (lf 22541666164743) (lf 68726792429645) (lf 22541666164743) (lf 22541666164743)) (node (lf 122606218076311) (lf 3358983) (lf 122606218076311) (lf 122606218076311)) (node (lf 16577454263) (lf 1572928) (lf 16577454263) (lf 16577454263)) (lf 114912858267791)) (node (node (lf 24740152582149) (lf 68727329300533) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239724199943) (lf 3506473) (lf 30239724199943) (lf 30239724199943)) (lf 68723570860077) (lf 53332287348761)) (node (node (lf 113810124955787) (lf 1702429936633856058) (lf 113810124955787) (lf 113810124955787)) (node (lf 1053944579064430763) (lf 3424585) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115624272048) (lf 69825364418639)) (node (node (lf 48929945346057) (lf 70927023841345) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030849709) (lf 3178857) (lf 132503030849709) (lf 132503030849709)) (lf 972891882211819716) (lf 7047274535)))) (node (node (node (node (lf 4630585349) (lf 57731273269289) (lf 4630585349) (lf 4630585349)) (node (lf 972878684850667656) (lf 141304359002337) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8855301943827497320592) (lf 3162487) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15772278987)) (node (node (lf 110511187370119) (lf 69826438094895) (lf 110511187370119) (lf 110511187370119)) (node (lf 6510092319) (lf 3408145) (lf 6510092319) (lf 6510092319)) (lf 66524816023577) (lf 123709085573321)) (node (node (lf 112709673787525) (lf 69826975162423) (lf 112709673787525) (lf 112709673787525)) (node (lf 22542605918217) (lf 3195187) (lf 22542605918217) (lf 22542605918217)) (lf 35738356211743) (lf 136903761928345)) (node (node (lf 114908697043081) (lf 114852675792889672658419804) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318390292621) (lf 3490127) (lf 97318390292621) (lf 97318390292621)) (lf 112713432342661) (lf 6510338141))) (node (node (node (lf 13221798021) (lf 7315742795) (lf 13221798021) (lf 13221798021)) (node (lf 12550660251) (lf 141303956119745) (lf 12550660251) (lf 12550660251)) (node (lf 4094074917) (lf 3195259) (lf 4094074917) (lf 4094074917)) (lf 12249124504285601153036)) (node (node (lf 1006739467) (lf 9372026984762366017742) (lf 1006739467) (lf 1006739467)) (node (lf 55528357437477) (lf 3244315) (lf 55528357437477) (lf 55528357437477)) (lf 136901614280857) (lf 8855446076609906966728)) (node (node (lf 25839664226315) (lf 66528440164409) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716705222823) (lf 3391803) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405471) (lf 53332555767885)) (node (node (lf 10182836931263069331460) (lf 69827243729007) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 61027123585039) (lf 3211609) (lf 61027123585039) (lf 61027123585039)) (lf 56630687883271) (lf 1153045214564942040))) (node (node (node (lf 13355786375) (lf 68727060930667) (lf 13355786375) (lf 13355786375)) (node (lf 120956816408724) (lf 3293443) (lf 120956816408724) (lf 120956816408724)) (node (lf 7986421815) (lf 3441023) (lf 7986421815) (lf 7986421815)) (lf 61029271330887)) (node (node (lf 11476885643) (lf 140753663541424) (lf 11476885643) (lf 11476885643)) (node (lf 125905692565637) (lf 3309861) (lf 125905692565637) (lf 125905692565637)) (lf 94905178124558541550600218) (lf 5973401671)) (node (node (lf 81605370651179753903570950) (lf 1153058410315284696) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 32438747488267) (lf 3227973) (lf 32438747488267) (lf 32438747488267)) (lf 9371806279240076607646) (lf 139103322218701)) (node (node (lf 10256777044239291973655) (lf 141304358887615) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 131403384971407) (lf 3162467) (lf 131403384971407) (lf 131403384971407)) (lf 57729259986953) (lf 7852630117))) (node (node (node (lf 22541129293829) (lf 1957999) (lf 22541129293829) (lf 22541129293829)) (node (lf 122606218043535) (lf 3522823) (lf 122606218043535) (lf 122606218043535)) (node (lf 9076653869361651826838) (lf 1835104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 113813078204559)) (node (node (lf 42334217707533) (lf 13724936101521842143284) (lf 42334217707533) (lf 42334217707533)) (node (lf 10846928735012546469894) (lf 3260715) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 68723839311925) (lf 53332287332425)) (node (node (lf 113811198697607) (lf 16980599019) (lf 113811198697607) (lf 113811198697607)) (node (lf 1417261) (lf 3162443) (lf 1417261) (lf 1417261)) (lf 1153027620231119024) (lf 12913153249393488019486)) (node (node (lf 3825410057) (lf 70927023743073) (lf 3825410057) (lf 3825410057)) (node (lf 106114751783057) (lf 3457387) (lf 106114751783057) (lf 106114751783057)) (lf 972891882211819656) (lf 7986798663)))) (node (node (node (node (lf 4630683653) (lf 66527500738633) (lf 4630683653) (lf 4630683653)) (node (lf 1270031589472165898) (lf 141304358969537) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 483381) (lf 3277175) (lf 483381) (lf 483381)) (lf 51132458688581)) (node (node (lf 110510650499205) (lf 140203907735783) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362313745) (lf 3522833) (lf 4362313745) (lf 4362313745)) (lf 94300641405253634983526424) (lf 123709085573265)) (node (node (lf 95118293049477) (lf 140204444672231) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241161) (lf 3326259) (lf 57727112241161) (lf 57727112241161)) (lf 69823350956063) (lf 1827037)) (node (node (lf 936828446616682632) (lf 114852565098911132447113276) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 96768634470564) (lf 3227987) (lf 96768634470564) (lf 96768634470564)) (lf 125357748953220) (lf 12987084341976450695256))) (node (node (node (lf 1543577607) (lf 7449960491) (lf 1543577607) (lf 1543577607)) (node (lf 4093878293) (lf 9482770506747171569856) (lf 4093878293) (lf 4093878293)) (node (lf 7852171285) (lf 3309947) (lf 7852171285) (lf 7852171285)) (lf 990906280989769924)) (node (node (lf 5033287691) (lf 1974385) (lf 5033287691) (lf 5033287691)) (node (lf 55528894341157) (lf 3391773) (lf 55528894341157) (lf 55528894341157)) (lf 136901614182553) (lf 712789)) (node (node (lf 43431850270727) (lf 70926621024313) (lf 43431850270727) (lf 43431850270727)) (node (lf 828759099802173604) (lf 3309885) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117047) (lf 53332555702301)) (node (node (lf 86321931657349) (lf 69827243532351) (lf 86321931657349) (lf 86321931657349)) (node (lf 11142328850567594852366) (lf 3244383) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 127007486189767) (lf 843877))) (node (node (node (lf 11208417415) (lf 68726792478765) (lf 11208417415) (lf 11208417415)) (node (lf 4228112399) (lf 3375365) (lf 4228112399) (lf 4228112399)) (node (lf 7986405415) (lf 3178881) (lf 7986405415) (lf 7986405415)) (lf 12322848423038629232654)) (node (node (lf 1155085) (lf 140753663295664) (lf 1155085) (lf 1155085)) (node (lf 1026919682631049348) (lf 3227943) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12550758555) (lf 6376054807)) (node (node (lf 113809185431691) (lf 1153058410315055288) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816082665643) (lf 3162439) (lf 102816082665643) (lf 102816082665643)) (lf 4362592313) (lf 1135030266232406172)) (node (node (lf 100615985504407) (lf 9445881521099733975230) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 3309923) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532535098123534404) (lf 107598678076773038304034852))) (node (node (node (lf 40134925950981) (lf 69826572574823) (lf 40134925950981) (lf 40134925950981)) (node (lf 999903581552459926) (lf 3293449) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524816023607) (lf 2080894) (lf 66524816023607) (lf 66524816023607)) (lf 122609439662223)) (node (node (lf 42334217805837) (lf 139104664461493) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218610196615) (lf 3391789) (lf 96218610196615) (lf 96218610196615)) (lf 33538661785629) (lf 48933972287513)) (node (node (lf 7600842271574514024582) (lf 2072701) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538124898317) (lf 3293515) (lf 33538124898317) (lf 33538124898317)) (lf 55530505183301) (lf 17114603743)) (node (node (lf 84122774184073) (lf 70926889590881) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318390276241) (lf 3408241) (lf 97318390276241) (lf 97318390276241)) (lf 43435877294091) (lf 16577847527))))) (node (node (node (node (node (lf 141837671120900) (lf 15503777959) (lf 141837671120900) (lf 141837671120900)) (node (lf 119309428007063) (lf 70926621089889) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751733905) (lf 3539313) (lf 106114751733905) (lf 106114751733905)) (lf 1486246156383641610)) (node (node (lf 79790579942186610048679940) (lf 62129856700463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362330141) (lf 3178765) (lf 4362330141) (lf 4362330141)) (lf 35737953542169) (lf 8781650092566125297806)) (node (node (lf 95117487743115) (lf 69827109511271) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005338427527) (lf 3359023) (lf 127005338427527) (lf 127005338427527)) (lf 95509714830349899919687708) (lf 66526426767385)) (node (node (lf 1224988445433233416) (lf 68727732019261) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59927477723149) (lf 3457357) (lf 59927477723149) (lf 59927477723149)) (lf 55531042086981) (lf 17114587343))) (node (node (node (lf 11074084997) (lf 62129453998121) (lf 11074084997) (lf 11074084997)) (node (lf 102815008792731) (lf 141304224751841) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532087) (lf 3424633) (lf 1532087) (lf 1532087)) (lf 59928551710733)) (node (node (lf 110511187435657) (lf 132507191861423) (lf 110511187435657) (lf 110511187435657)) (node (lf 6510092313) (lf 3211543) (lf 6510092313) (lf 6510092313)) (lf 136901614297257) (lf 132506252353741)) (node (node (lf 7526974222789667537028) (lf 136356019617974) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920724715757726105608) (lf 3424567) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216672815) (lf 2056415)) (node (node (lf 1220629) (lf 140754468946140) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 3424597) (lf 1433647) (lf 1433647)) (lf 43435608825863) (lf 141302345490641))) (node (node (node (lf 4764852231) (lf 16846282987) (lf 4764852231) (lf 4764852231)) (node (lf 85837127663780156267462668) (lf 3187075) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12148056213) (lf 3441021) (lf 12148056213) (lf 12148056213)) (lf 990906280989720716)) (node (node (lf 9597722763) (lf 1657395039200723048) (lf 9597722763) (lf 9597722763)) (node (lf 95119098552453) (lf 3277089) (lf 95119098552453) (lf 95119098552453)) (lf 4094124075) (lf 5973385237)) (node (node (lf 43432789794827) (lf 113643749955258445145505848) (lf 43432789794827) (lf 43432789794827)) (node (lf 1400875) (lf 3408193) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 68725718491165)) (node (node (lf 98966516703364) (lf 115457138711704186634747966) (lf 98966516703364) (lf 98966516703364)) (node (lf 97318524477583) (lf 3375457) (lf 97318524477583) (lf 97318524477583)) (lf 126457663250566) (lf 1925349))) (node (node (node (lf 13745036271623) (lf 68727060930637) (lf 13745036271623) (lf 13745036271623)) (node (lf 86441664369572064459407374) (lf 3482023) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16577405111) (lf 1376296) (lf 16577405111) (lf 16577405111)) (lf 131405666967755)) (node (node (lf 42333143932939) (lf 66528306045013) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239321546759) (lf 3408169) (lf 30239321546759) (lf 30239321546759)) (lf 35738222026781) (lf 1777753)) (node (node (lf 113810124972175) (lf 68727732002875) (lf 113810124972175) (lf 113810124972175)) (node (lf 129204227498123) (lf 3342663) (lf 129204227498123) (lf 129204227498123)) (lf 141300197744825) (lf 69825498701903)) (node (node (lf 1253401) (lf 70927023841401) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 3359079) (lf 97318524526761) (lf 97318524526761)) (lf 119310502125765) (lf 1892455)))) (node (node (node (node (lf 9262121092) (lf 62129454243881) (lf 9262121092) (lf 9262121092)) (node (lf 828746454143238280) (lf 116061638501487749844697152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084346957107568115856) (lf 3277173) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15772262603)) (node (node (lf 92918464454791) (lf 69826438291535) (lf 92918464454791) (lf 92918464454791)) (node (lf 6509813785) (lf 3244303) (lf 6509813785) (lf 6509813785)) (lf 66524279119897) (lf 123709085573325)) (node (node (lf 112711552835723) (lf 66528440279095) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035927981531652230) (lf 3506479) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244511) (lf 136904298930377)) (node (node (lf 114908697059465) (lf 68727329366077) (lf 114908697059465) (lf 114908697059465)) (node (lf 11068532865973856059404) (lf 3408207) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 11953940565910847266820) (lf 1144037465621381278))) (node (node (node (lf 13221601413) (lf 1925227) (lf 13221601413) (lf 13221601413)) (node (lf 12550643867) (lf 141304224555201) (lf 12550643867) (lf 12550643867)) (node (lf 3825639461) (lf 3539321) (lf 3825639461) (lf 3825639461)) (lf 12249124504285601153092)) (node (node (lf 7379454313395251101828) (lf 140203773452495) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1351717) (lf 3326231) (lf 1351717) (lf 1351717)) (lf 136902151184565) (lf 123709085524113)) (node (node (lf 7527046286980976582788) (lf 66528440393817) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10920940896786378440712) (lf 3211577) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 96114251527134608856891422) (lf 2056347)) (node (node (lf 46732801155093) (lf 70927023825007) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585067) (lf 3473751) (lf 61027123585067) (lf 61027123585067)) (lf 56630687948871) (lf 141302345441489))) (node (node (node (lf 9597689991) (lf 16846250155) (lf 9597689991) (lf 9597689991)) (node (lf 121506572181645) (lf 3252619) (lf 121506572181645) (lf 121506572181645)) (node (lf 1499191) (lf 3359103) (lf 1499191) (lf 1499191)) (lf 43435743043599)) (node (node (lf 10403045515) (lf 132507191877809) (lf 10403045515) (lf 10403045515)) (node (lf 125905424130181) (lf 3195173) (lf 125905424130181) (lf 125905424130181)) (lf 3959775259) (lf 5704818709)) (node (node (lf 43433863536647) (lf 136905775325369) (lf 43433863536647) (lf 43433863536647)) (node (lf 32438613270539) (lf 3522881) (lf 32438613270539) (lf 32438613270539)) (lf 140200551833759) (lf 16980353229)) (node (node (lf 47832446984199) (lf 141304358985951) (lf 47832446984199) (lf 47832446984199)) (node (lf 131403384971431) (lf 3490145) (lf 131403384971431) (lf 131403384971431)) (lf 40136939708425) (lf 7315726437))) (node (node (node (lf 40133852209159) (lf 68726792429613) (lf 40133852209159) (lf 40133852209159)) (node (lf 105014032031887) (lf 3383707) (lf 105014032031887) (lf 105014032031887)) (node (lf 12282290327) (lf 1638472) (lf 12282290327) (lf 12282290327)) (lf 131406606508239)) (node (node (lf 42332338626565) (lf 68727329169461) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540203047) (lf 3522857) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860061) (lf 66526426882121)) (node (node (lf 113811198697611) (lf 140204713140459) (lf 113811198697611) (lf 113811198697611)) (node (lf 1053937981860438154) (lf 3457353) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1153027620231119024) (lf 52232641437727)) (node (node (lf 48932092846103) (lf 70927023808625) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783081) (lf 3211625) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608) (lf 7986864231)))) (node (node (node (node (lf 2483134469) (lf 66528037642341) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850651272) (lf 141304359002305) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8855301943827497287824) (lf 3211639) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13893197963)) (node (node (lf 110512261111943) (lf 140203907735787) (lf 110512261111943) (lf 110512261111943)) (node (lf 1946361873) (lf 3440913) (lf 1946361873) (lf 1946361873)) (lf 66524279021593) (lf 132505178595529)) (node (node (lf 95118293082253) (lf 69826975031351) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 3227955) (lf 57727112241189) (lf 57727112241189)) (lf 69823350956087) (lf 136354476007624)) (node (node (lf 114910844559501) (lf 114852675792889672658419772) (lf 114910844559501) (lf 114910844559501)) (node (lf 95119232770189) (lf 3539279) (lf 95119232770189) (lf 95119232770189)) (lf 125907571875973) (lf 6510338137))) (node (node (node (lf 7231862348606289805445) (lf 7315742763) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1286173) (lf 141303419248833) (lf 1286173) (lf 1286173)) (node (lf 7852236853) (lf 3219847) (lf 7852236853) (lf 7852236853)) (lf 100344827939107644646129676)) (node (node (lf 2885787659) (lf 9372026984762366017710) (lf 2885787659) (lf 2885787659)) (node (lf 29139809902597) (lf 3277083) (lf 29139809902597) (lf 29139809902597)) (lf 106115288604825) (lf 8265082710607389065360)) (node (node (lf 43431850270731) (lf 66528306077785) (lf 43431850270731) (lf 43431850270731)) (node (lf 101716168335497) (lf 3178813) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117051) (lf 68725987057749)) (node (node (lf 10182981059645553180693) (lf 69827243728991) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11142112669538808283150) (lf 3293529) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12027664488512367419398) (lf 1153045214564942032))) (node (node (node (lf 10134610055) (lf 62129722712141) (lf 10134610055) (lf 10134610055)) (node (lf 120956816408716) (lf 3318163) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228309031) (lf 3473791) (lf 4228309031) (lf 4228309031)) (lf 52232104501263)) (node (node (lf 13624369291) (lf 132507124760752) (lf 13624369291) (lf 13624369291)) (node (lf 125906229436549) (lf 3326245) (lf 125906229436549) (lf 125906229436549)) (lf 12819325099) (lf 7986683991)) (node (node (lf 81605370723245044522893318) (lf 1153058410315284664) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 58827026554891) (lf 3260741) (lf 58827026554891) (lf 58827026554891)) (lf 1581121) (lf 123709890863261)) (node (node (lf 10256777044238889312262) (lf 140204310388927) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 131404458746023) (lf 3195235) (lf 131404458746023) (lf 131404458746023)) (lf 57730333745221) (lf 7852564549))) (node (node (node (lf 40133315338245) (lf 69826572574827) (lf 40133315338245) (lf 40133315338245)) (node (lf 122608365592727) (lf 3178761) (lf 122608365592727) (lf 122608365592727)) (node (lf 1515577) (lf 1966192) (lf 1515577) (lf 1515577)) (lf 131406606491851)) (node (node (lf 24740957888517) (lf 139104933028069) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912192706764806) (lf 3309867) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738221912093) (lf 66526963769429)) (node (node (lf 113811198828687) (lf 16980598971) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124898341) (lf 3195211) (lf 33538124898341) (lf 33538124898341)) (lf 140750441873584) (lf 12913288357932668993566)) (node (node (lf 5972893705) (lf 70927023743041) (lf 5972893705) (lf 5972893705)) (node (lf 132504104607919) (lf 3506539) (lf 132504104607919) (lf 132504104607919)) (lf 972891882211803272) (lf 7986798631)))) (node (node (node (node (lf 4630814725) (lf 66527500738601) (lf 4630814725) (lf 4630814725)) (node (lf 1270046982769180699) (lf 141304358904033) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 483383) (lf 3309943) (lf 483383) (lf 483383)) (lf 59928551710789)) (node (node (lf 92919001325701) (lf 132507192058063) (lf 92919001325701) (lf 92919001325701)) (node (lf 6509797393) (lf 3178773) (lf 6509797393) (lf 6509797393)) (lf 106115288719529) (lf 132505178595473)) (node (node (lf 112710479093893) (lf 140204444672183) (lf 112710479093893) (lf 112710479093893)) (node (lf 31338833158153) (lf 3424565) (lf 31338833158153) (lf 31338833158153)) (lf 34638576082975) (lf 1810635)) (node (node (lf 7674638247921714299016) (lf 114852675792886373586534460) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 792728653582860428) (lf 3277139) (lf 792728653582860428) (lf 792728653582860428)) (lf 125358017388676) (lf 123710025212113))) (node (node (node (lf 2617319431) (lf 8255266891) (lf 2617319431) (lf 2617319431)) (node (lf 4093878285) (lf 9482770506746634698944) (lf 4093878285) (lf 4093878285)) (node (lf 93091568025198314593222676) (lf 3342715) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8117504253868195217548)) (node (node (lf 2885902347) (lf 13577380161132323242088) (lf 2885902347) (lf 2885902347)) (node (lf 55528357404677) (lf 3490079) (lf 55528357404677) (lf 55528357404677)) (lf 9150449853405433594024) (lf 22683500628)) (node (node (lf 25840603766799) (lf 113643749955258445950943320) (lf 25840603766799) (lf 25840603766799)) (node (lf 792726454291169416) (lf 3211583) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691307167) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 69826975227999) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567594819598) (lf 3277151) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 113812943986823) (lf 876645))) (node (node (node (lf 13355901063) (lf 59930564993069) (lf 13355901063) (lf 13355901063)) (node (lf 6375596047) (lf 3391749) (lf 6375596047) (lf 6375596047)) (node (lf 93696104730989123407757334) (lf 1179664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12322920480632667160590)) (node (node (lf 15944059559947) (lf 2007157) (lf 15944059559947) (lf 15944059559947)) (node (lf 1368103) (lf 3260711) (lf 1368103) (lf 1368103)) (lf 16845856939) (lf 7986667591)) (node (node (lf 87420906365063) (lf 1153058410180837560) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218878664843) (lf 3211591) (lf 96218878664843) (lf 96218878664843)) (lf 4362575929) (lf 1826911)) (node (node (lf 100615582834823) (lf 9445881521099197104318) (lf 100615582834823) (lf 100615582834823)) (node (lf 8781442908838841073806) (lf 3342691) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12101460469257547055112) (lf 16443547845))) (node (node (node (lf 22541666230281) (lf 62129856897103) (lf 22541666230281) (lf 22541666230281)) (node (lf 999903581552459918) (lf 3326217) (lf 999903581552459918) (lf 999903581552459918)) (lf 31339772715033) (lf 131405532684431)) (node (node (lf 80999653353768227677749252) (lf 138555110105316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338443943) (lf 3440941) (lf 127005338443943) (lf 127005338443943)) (lf 68723570810925) (lf 66526426865689)) (node (node (lf 1187857) (lf 68727732084845) (lf 1187857) (lf 1187857)) (node (lf 59927477723179) (lf 3342667) (lf 59927477723179) (lf 59927477723179)) (lf 42336097181701) (lf 15101321375)) (node (node (lf 101715094462613) (lf 70926889590849) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 3441009) (lf 132503030833321) (lf 132503030833321)) (lf 58829040082955) (lf 16040911047))))))
set_option maxRecDepth 524288 in
private def p700403 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c413f857507ee05ea4d8c0f30a1614fc2a18c6b18fa050c44a89e7030e31e45498a9512be29bc53088df160e2e345c18c430aee0ef41df840305c631a44398503069618e44ce8ccb136237362d186629b9712b4100844b0ae2150c4af8c7d13ce31e26e4c27d0a7614d42a1842918fa12b44f38c790e26084c225895e9b8f12b42144dc58a6a089c13e4dc38bfa332a6e0c53b0ae9083e3a5820f0efe1eda107c74b041e12b4250842912ee269a107c69b0d5a1d2c6df8dc10e261e8c10781db03ba170c21485710aee14fc2a188cf061224944d589a7101223f44ba87ca841f36fc6e1820f1b8a112c4d54dc5885214ec2ba827d05020fdc1148233038e00240bd4dc38ae214fc4d3872f04f6013c0bd800b015d37063a5877f0f6936fe29a85709b7b06840d281591a2536ee0cd88d103392a8e04a80a1001d295e52b8aa29b7316ec0038b5f186e29226dbc4291b5f36bc63d4d318d1a34c26dacc7b18fa25c44d34b1d963a1afc52d8ba29b672c642104db1885236be47c89aa9a8b0fcc6a24dad93c231f2651cca3084136ae162844c9b5308c42714d6b82b235aa560ca6b158129660038a5b14b1369e0f182789b4b1f0c52d8bde915f22bc63e4da394962d7a6d0c8010f95367e2a584289b3b10843e18b191b372fe45ed4d9982ce1e243434d779af604025b7cd77160d299e5338b6e949f10845278b169b2f15443c682809947001c6518b1887c30f846354d95844a094a6c9c887118d36460528d6987e236225eec6931b1d295652a8bc317b932fe65f8c669727300c5c9423b9ad208ea6c7c167033936260b2819a949f293c61c896c847708ec6c44d3b933234ec4cf4d8d9796362e6148b6c9b13069c06e825984b2318a17dc3e707c60f8417d835d085135e62c880071af22d4a348c69118e51d4e3a98c629a3f1d9c4e6449d893a2cb62108d1f1659361e6278b449a4b34940dc4d69847635a26c2c42114b62c726c1c6c70dd623765cc81b88d631ac446e4d81978e35fe6288b8c9afb01041954d7b800e2a1c6bccc33148935de6288b449aeb23e44d14d7399fa2312600ca67180223226b8c883118d35866b0808d03490d861b08c6a9adf1a0c6394cf5811a33d26b6c885118935ae0af800e9a27023c6894d6998c6069c06e872304a1359e4ee89df0ffa323a6b2c3bf118a358e5838c5117f535860d081a502b233d26afc2b511e535761fa840d080e31ac63b8c67110a356e41288c09ab3237463b48d391a631da6abcc3d15732f0c55c4d558d5a31ba6a9c6e70e0e1ee43578c6e9aa304c40a881a107f231aa6a7ca6f1525353660b89189a5f088469786be9a97319c17d8c6a9a930b8c1db4d4788e6078a526ca4d000d351645288d49a8714dc29e84289a830b141d24d3f945a237269ec5e50bbe1fac2dd4d3b906625b2696cd2d149934e644c889f0f952aee52d8aba9a6f2cdc2844d3598362e72699cb8d18a22da2698c6090c85225e44e889699bb31a466e8c669a5f2e74696cc1b156930c66198c309a572a1c0804d298d6231ba693cb13084134965508d239946001a55fca69157d2e6635f8a9f18662e62690c21108ca085a68fcc331625226e450889b0f952ace6198ab2815702ac6334d1d986e2eea68dcbcd1533300c54c4b4f94d62d3a575cc0315d534664ae8c789a2f291c5cc86be912f225c3e54d1598a22c1a689c09b001d344655a8d0f98362c5a686cc031801228e63988a318ed342e13e827f02be078a684c213042e01440f24a19943231e25e7cbd1179d341e6008c0316953416603832f15df29ac5774c419336272c6208c4f98a2313a681cc451885027604e8c6e9a03232467fc79d19fb30046018bcc99f7258467cc9dd18f933de3af876704fe059c6394cf58132003a679c9c913961fbc48c4cf1968e158a677c0a518cd1f564cc899b0faa23ca676c5170ac533ae41388c899d3142c28e8c6502ca0a02673c5950bed253e4ee894f0f693396501874b18f5338e2b985770a6a14ec257842899c31dfc66fc74b0f6d337616383a499b7044c08a8c6910d631c266cc781116605a434e86888a9b0e6c63445478a8e1532668c97119a1335e357875919213356357870f0be9331e27b8cc705862c4c669cc33159933463be89de999f083c630454d8a9a10a20d4c1a9035a3292666c22d04a5332e2bf857b194b001c65286be99931df43db4cc789e6139c2104cc582c2056c0074cc386aa05141de4cc187fe237265fc40b11b9236e45288da997b23844a44b0198062c022e0c5f70bea164c2ca87cb0b82003a65dc99f1292310c6228c248a8315046354cb9988a2e0a65bc3bb062a0e3265ac9651335236646c8c7699670d1c1c74cb197ba1f0a657c3490779325639f8c9519262e646198c08995b1f543ec839299572b54654c00714ae2952653cc95000e32965cf8ca397f229424edc9db18f9328624f84ab0851327e44e88da993b226c6354abd988a2af2490c95f12ba23e44908428993712cc2538428992f208c64b4c99941220944a44c979412252264ac7390d7d324e36588f499231c3c51387ba873f041c1af839e991f11cc4934c8d88962402645c8230e0224fa17fcc6705fe31aa644c47709260d061a08c66990f208c38085dc990b1a942c98646990721ac4644c81929224fc22a891a98ff17942ee80410b75) (ReplayFast.packedGroup 6 0x155c4d688bd147528f64be89ad0aae1e444958a3c99c3319463d8ce118e90fde6358c6d07ee31da1f7c3ef18d90fd66368c5f07ea31aa50ecc7918fa28746364a3598da31e451a8c74881331b463b840918cd103663b8c5f081a31b2456c8ad11621f2a13cc2810e5209e208bcc5f022e31a24afca1111f2257a72fcbcb1cbb30a46134e5b90d221ac3adcc7b0eb631c24a7c74d12f2253a13ec27d042a0a040678aa287df319c1f78c6a9cb3020c03f8c6f0e231c446304e578d2a1c3c3dc4e558e961eea729c439037139460a18dd8960f2c1c3314e4f895e128c214439b8a1614ec29f842918d6111c1de83470735373e48489070b721afc6e78b5e9ae327bc6b84e4d896206fc10b4e4b91c6238462e4cdf9456337a341c131028231cc30486829c930b941718a549c8f18343414b11918229846038ddb14d729ac5884e458c161a0a108c21118c1390e6028a9b97a22a6a621ce3d128224fc24786ff163929864608bfd14c2310c720c99b133e38fe4b28e3d91c6239458e4a6f818e29ba71dc6a10e921eda71ccda700ba09e271bc29705320a0c62f8c6d18ca101c0548e35834a04546b581a2963b2c742104e3398c200341458c6502d6369a718c42909ae15b2717cd63077938b60278e2b81a2003a714c343067a009c16e4e27871e0e4c1a4834d05620ad46ce4dc78942371a712c50b0a32388e13c8c649c430e8426e8250824f008c0934e1f82d608c42a2827e97072e0c63545738aee328429b8572956329ac5584e1d9462257a60acc3318292e7e5cf86be9c372dc44cd4e1988820b6a13dc27b18c9385e13e8c649c2b28dc3dc4d4f93ce353a055c0ab18c1384e0ac81a09ba721b46e94d619ac23192525ca4b14922c5400382b7084134b66968222814b0a6414e8c61014a317a708c46d101102b600580ac9c1f266c706cb87180631225b8c96313c129a65348b709a23108468882229c0b0a641418e049c171a6c660420f93fe083a704c51b1395381e35f8dcf15b5370624f8dc09c0b31946e48c6c9a3b1afc3bb8d1d1735380e2d288110bc538064368dff8afa18e2056c00d015937f63318d330bc537ee2d285a3171a283c5c78cb90c6937e665c8b6a971b19845c6866299a7334c60a43e384ea09dc1f14df78aee12b46a185729beb168c65249a5934a31ea323c64718e137ce3ff85ec9be30f8c6354a45948a001a5b7cb6f077902c6005800d016137be005800d015d367e63585451b3d37b62b98c6c9bd712a425a84289bd3316c6f3c187153b29ac54e4de58b461bbc48485e11632251a2a5c54b18d5378e5b485de8147028c04b800e9bc3108c213846105f60dca1efc3df18d5377e4af8c789baf28dc5188c6d092a31e21f2c3e518d532ae65582c294a7045c5294d2d9a5a001a6e9c8e1133d294e35984050341277652989dc9b0f361c2b14dd183b21afc5538dcf986e2e6a52ac7c314aa001a6c3cd871a9d372e3af87b29b631c1c40e85e495c7112416d4a5b94b62b8a6d2cda5155d366e21081d9162a30dc5534d4f939627344b18c5d9212241c4f04bdb8b4a2e362d18a0e97070d741ed4b6d8b461bbc4a485e31633299c6154b138cc22c1e0c38d4f17190fb61f68c768427084c10b805114df008c0074a6588ee124c24a8c6718c2085c528c093013e003a523c21318c11e0e3c187b2941f17ec4f0c6bf0f86366c5cf49df8f0a277a4d9c887118526c64ef8c7c874b0e94634498b90e621b416146ad8ff21fb42f1420f98ca31c43c88c7718be31b41078dcb1b9e374c63586ad0e1e1dfc63787b70d3631cc6718c6118da31dc467898b18fa150c4ef89e10e5e247c6e8498b8102050c63b8c6d080631a407a8187152e29945b68a9514c22e0c57e8a9314de2c1c2048c6712561b9c44a8dd91bb62f6c23b848b08422c4c58c8a4714a631745288a0f13160c8418985e5077e15ec4d989b0931721cc1c9838d13160d2c2b886390a1615fc1df82e3000d2f6e0a18c6d18ee1024633840318d203d40c38a9314de2c1c44a8ddb1bb22a545308afd12562f6c21082b11bba31ec6d88dd69bbb21cc27f83929bb70b8429383be97b722540a18c7718da100c63480f5030e2a5c5328ae9152a29845c18a9314de2c1c2048c6716262c645238a5318ba283c4398bdb136626c42bd87410c712f6e5ed8a51077a0efc1a5834d05c60b9400387c3057e20841984dd9869214841de4dd78ae2254c4d54db18a7614d46d846ad98ee1ab46324dd586960ef26e9c53f07ee15ca356c77f0e361ab43db4dd184fa09fc02b81e29b97372c3da8dcf98c21d3414b8c629b971dfc6324dc98aee15cc29a8ca097b32f6c47a8a53181d27765ed87c293630fdc2018c6b18d2050c44a80f510e6061c5498a9514de29845c68afd1706198c33085a70b4617f466586bf0c722e7c4c58a5307262944159800692bb2f643e145758f0631ca107c20f096e10242bb420f98e2083c63d877f12ba1ed43db871318f2279c63e854313621cbc4ef89dd113a233c49384a10ae926c63898c7913ce31f42a1877f1b92081c2b8495d8efe083c63d87330e9a1c843918c631b9207746e5871309761ee44d8842912ba14d42ba88cf12be277c48187c51251372e63c89e718fa150c6b349b1841e31ec6e48dcb095a076c6338c5f0f72085c356869b00ca02bc6378c730016)) (q (ReplayFast.packedGroup 6 0x31f463a8a1518f528ce63c8c77146631b2518cc7718f228c463a4a2598ee31e45128c7a942331f463c8a1118f528a663c8c7b145231b250bcc6d18fa285c63d4a1398ee31f45098c7a945b31dc63d8a2d18d9288663b8c7d144231b250fcc7718fa287c63a4a2b98ee31d45158c7a945f31b463d8a2f18e928de6368c75146e31da511cc6d18ea288c63e497d92563232491c92b135a248a47fc97d125623fa38dc92b0b92079c38d4557925625f445e85570f22290a16ec37505b904be1ba823702fe186c0974cc598d6331462f441986ea0c440bf88bd0aae1062095c23706ea186c0bf812a9253336c62f48b58c9222f44d688b4917326b449445c58b9217122e3c6490b8d0e9e1d388bd0c9222e245bc3a7117a26b445b490392fa240a480c92b12011a163428c7299a331ec63e8cd118e90f761ee8c6a8b8331bc2e08c7091770e9c32489ad117525ee4be89ad12f5278e4f18c7c84ab0954631425184a2318a129c25318c5095e12b8c6286e30dd41b8436d874e0dd41b6436586ca31a21b0c36118d10f561ea8c6a87a70f4c63543c3878631aa1b3c36718d10d7e634835f18d50da61b48c6a86c70d8c634436b874e0dd41b5436f874e0dd41b74373874e0dca4d4c9a918f5268e4d18c7a87b30f6463543d787ae31aa1e6c3cd18d50f3e1e78c6a86670ccc6334337866e319a17ecc6b05fa319a186c31106190f1e1e38c6a860f0c1c63543c5878a31aa187c3a7061d0c161828c6a86030c046334303860631aa19ac33518cd15561d3825b135a1552185c311074e0c2a184c3a706220c22493c92b124d079612d81e483c7079c0f1454798fa151c63544c192560c440f384c0897f24ac1888557097d0d76635835d18d125e64bc8c7c92ef25dc63d422f845e318a11ac23518c914f6636853d18f909c61388c648acb159463643d187a231aa29bcc6d0a6e31f2299cc6b0a6631b229ccc6d0a7231aa13bc27718c927564ea8c7c84e709cc632426f84de31922b4c56918d9159e2b38c6c8aa70e9c2ab89ad0aa5154663e8c650aa231aa2a5c54b18c9152663e854918c91516632854518d5150e6368c650a8631f22a0cc6d0a8231f229fcc6d18ca14fc635453b98da14ec632453598da14d463246818d0231ca344c68918e51a2e3458c7299b331d463e8c5f18d6336463945998b3231c22c9cc710b2631ba2cdc5c90c36166a2cacc710b2a31ba2cbc59718dd28e64be892b0f2226b445e8a38948324ac45e8791135a155c5204345868a319a4acc95918f1085e10b8c60842b0854630456d8ada31b24adc95b18f1255e4ab8c7892ab255463c45f38be631ba490cc79124231ea2f8c5f118dd17de2fb8c6e8beb17d46374cd598f231bc62f8cd518e917b62f68c6e873b0e7463443a3874631a24d5c9ab18f5269e4d38c7a87430e8463445778aee31b22b8c57118d915be2b78c6c8d73192445e85c90c3605fc35c46b58f22192430d88bd0b921ad235bc79102fe186c2e486490d6d17a62f48c6e812f31bc04b8c66815331bc62f80a918cd06560ca8c5e831f063c62f43398672319a050cc6f01423182104c20918c108161028c60814f31bc62f80a718c1027604e8c5e8133317c04c8c60813f319c04f8c608327064c62f40ab815631ba04dcc670136317a047cc5f011e319a0ccc19918bd104e1d388bd02fe0c441ba841288230c442ab83a706ea22f420842db86220b6a16cc31106ea0b62334c66918e5184e3098c708c33192430d86188c231844638460f8c1e31c230bc61718e51836638860d18e502be0bf85c9062202ba096c375046e186c0964125846e0dd40bf812482530dd430d817f025105e61d3825b02fe05e20bdc3a70c9205fc0bd419b8336317a13fc27f18c90a061408c64833b067462f41a38346317a343c68718e5167e30d859e838f08dc0e341c583ce07122cec5c90b390e561ca8c6887330e64634411d98d204746314117822e318a08dcc7118be046c63443fd98d2319c1fe8c5e87cf31ac63483e718cd100e6348c6d080631da200cc6d18be100463443e998d231b41f48c6a824331a40908c708227317c0898c6887d731a462f83eb18d505f61d3864904b605f220ac3a7117a155c0bf83750829103e1d38557062205fc1ba840e882f0e9c188817f117a155c20b41a18342317a0cfc19f18bd06960d28c5e99c731e46328ce318d9047e638811f18c51a4e6388c5f0d2631ca347cc7118ea1a3c639410f98e2043c634410998e2042462f411598e2045462f46a598de317c3528c708d5331c463a86a918bd1a8e63b8c6f0d4631c2353cc7118ee1a9c63a46ab98ee317c3558c708eb71d6c631463b8c7631c23accc6318f61d6463a474b98f61d2c63a47a98f5231d23a7cc710e9e31ea3a4cc710e9231d23d0c7a118e91eb63d68c748eab31c463a875518f51d4e3a98c7a8ea331c43a88c628eaf31c4631875718e91d764be82370f22186c3ae477d98fa1df463a479f8f3e31d23d1c7a318e91e3e3248791135a096c3c7478998ca1e24639478d98e631f43c68c648f1731f43c58c6484eb09d4632478598ea31f43c28c648aeb31d42ba8c648eff31943bf8c748f771eec63a47b38f6631d23d8c7b118e91ee63dc8c74873f31ac62f839f18d1235e46b8c7691ab235463b4a3f92fa1e442ab88bd135a28fa51dc97d1256) (ReplayFast.packedGroup 6 0x36ee6368dbf18c936de6328c711c6a317a6d7cc611b8e31b2528cc6114a2319a6cccc6d18fa37dc630478398ea31943c18c729b2f31c47228c729b2b37cc63740b1862217240f380b09b230c442e4817f1bdd363e6388c751c7631ba6a0cc691a82319a17dcc6918d60bec6334d899b5e31e26bacc7318fa31ac6cb8c649a27317c6898c6699eb317c67a8c609a6331c46378d3118e535ae6328d9518c535a662f8c671b7a31926b3cdb718f124ae63e892b1acd358662f8c651b3231ca6aecc611ac2317a6a3c1e71a8d35566308c6b18ce317c6c88c649a8b31dc6358c7d1a8a319a358cc7718be1ac46374d5398be31946c78c729aa3319c6358c5f1ad231926a1cc5f18d636246324bdd98e231cc62f8bdd18c934fe63c8d7518f534a66368d5d18bd348663b8dbb18bd342662f8d6b18c9096e630825b1a11342e63b8d5118bd339e6388ce718dd33de6368d4318f933be62f8d5318e9236e63e8c6b11b631da674cd2118c1339663b8c7b1a7e31b266dcc5f03ce342c6324cd798d633a462f4ccd98be33dc6324cc999ca31d2457c8af18e522c663988b118d5227663b889d18f9228663b88a118d522a663988a918f922ae63588ab18f9327664e8c76913331cc44c8c7692eb25d463d496f98f625bc63e424b8496318a0e1c1c318c5275e4eb8c7c923b31f448e8c78844f318c1138c648453318c1148c649297252c63c48fb91f631e247ec8fd18f523de63c88f718f509a61348c6484db09b4632426b84d631921edc3db18d5247e63c891f18f907860f08c6491f331e447c8c7a837b31840de8c62837f318c0df8c60838307046304c8f9256323a0edcc6103b631920fec1fd18c1077663081dd18c9129663384a518c119fe33f8c728cf719ec639466b8cd631ca2decc6f0b7a31ca4b8cc7d12e231ea459cc7318d622cc63e49d993b231f24b9cc7d12e631ea2a7cc7d0a9e31924a9c95318f1128663684a118c112de6308c6d096e319a253cc79094e319a254cc7909523182259cc790966319a256cc61095a31b2258cc610962319a25acc79096a318225ecc7918ce12f4630420384063182257cc79095e31b2251cc79094631b20ffc1ff18c1081e1038c60897731e463084bb18d932fe63c8c6f18f6318c62f8cd718e91c566378c790e2a318216ac2d518d10b2663482c918cd0b3e1678c6685a70b4c63442cd859a319a168c2d118d117be2f78c6e867b0cf4633433f867e319a19dc33b18cd0b1663382c518d10b1e63482c718cd0d0e1a18c6685970b2c63344ab98ce12ac636449f98da127c6334ca198ce32846364c9b98f2326c6334c9f98c233bc62f44b998f2319c25c8c6c935b31dc64f8c7c8cfb31dc65f8c5e8c83190463846458c8a31c20efc1df18c10246637809118bd0256637809518c1024e630809318cd0236630808d18bd08ae1158c62846308c4632423384663192112cc63044a31921e5c3cb18d519d633a8c728ce319f4639415b98d6056c62f416198d6058462f416398e6058c62f415d98e6057462f46498ce231ca0bacc7302ea31aa0b7cc6b02de31ca0accc5f02b231920b5cc6b02d631920b8cc6b02e231920afcc5f02be31920b9cc7302e631920b6cc6502da31ca0b2cc6518d6059462f45c38c9217242e14925925626b4492478198ea31f43c08c728c2b1854639460b98e6182c63846738ce631ca33bc67718e519e633c8c728ccf199c63945bf98de16fc639416998e631ac0b48c5e913f31cc44f8c769147228c63e48a798e631dc4538c6a82ef31cc635817718c9059e6398c5f02ce3192452cc7d18d6229463b41918322317a1e4c3c918d506360c68c5e87e331ac63383f118bd10166348c5f080a31da1fdcc6918da0fec63343ed98d20fb463543f398d631dc1f98c66881731dc633840b18bd23364668c7687f331ac63b83f918bd101e6368c5f080e319a1ffcc6918ee0ffc633456b8ad631b23a6cc750e9a318a304cc710c1231ca3c3cc7d0f0e31ca3bdcc730ef631d2116c22d18c532466668c628c87190c638463d8c7a31c231fc63f18e132166378c5f190a31c2646cc7518f231bc6488c7a8f6f31f46648c748f6b1ed463a47918f6e31d2106c20d18c1082e1058c608e2331bc3888c748403080463045eb8bd631ba389cc7918ea1c4c63045e78bce31ba387cc6f18ea1c3c63c47198f22079c2e487188e2f1e442e4892b0e2d25464a88c78929b253463c412398c631c40918c688233318c638811918bd062e0c58c5e872f0e5c634410b98d2042c631410798d2041c62f424f849e318a126c24d18c5065e0cb8c5e84930924631411198c6044462f41898312317a082cc63020a317a086cc71021a318a336c66d18e5233e4678c768d3331bc62f869918e51a5663a8c730d2a31ba337c66f18e51a366388c6f0d1a31ca350cc7118ea1a8463746af98ea31bc3578c5e948731d46aa8c768d2f31dc637869718e51a4663b869118e11a6e63b8c750d3631ca359cc7718ea1acc62f469d98ea31cc34e8c5e91a331dc6948c5e8d3f31dc62f869f18e522f64688c768d771e440bf861b0c9222f435d49cf939e31f23d2c7a518e927464e88c7c8f4f1e9c63a47af8f5e31d2465c8cb18ed26864d08c7a8f571eac63a49d393a631f250ccc77143231f250dcc7918ea286c63e4a2798f231ec5138c74942b))) (q (q (ReplayFast.packedGroup 6 0x2ba2785c5f50bee1ffc3f187ca9e0f190c323885101b20dcc26e8253074a00c47724b0d98062c3272dca191cb53b66157854c8c17182c4294ed382620ecc343875f139537be3998ed3145a26ac6f7839d074200b41888ed9073a1ccc51689ab074200b41888edb994228b42bb4def8e663b4c51689a7135637bc77b800b01963b5618883a49da71ccc39d873f1da60e841d28def1daa3c1c1b987c710a2190c32286a3006a3b6a783c00b01b2190c32286a31dcb1f8c2ce4ed9884a37bc399839d07420b247698a2d1356269c26d856f120212e2769c73b0e7e048a6f7cdef0e66212c769873b0e7e048c76c88cb0c86036476a83729db337bc4258ed30e761cfc09187331dca3b641b94ee589ae37b2769c733145a33944d38ef70016032c06c8ed3074a1cf41648ee49bdf3c1c78587330e761cfc7758123074a0b146f74f0b9e0e1cec39f8f0982460e82783ca2d11a93b4e77b80d50216095a1e9c36105fa0d741e98ca1067a0b1416484291da61f2a782c4490fc20b72780c5331e013c0e34487250d093c0629c84289dff15046f84efd87be37c426b83709df7042c77cc0d107413bde42784df06e53bd61b083a09de73bcc1638eed001d3bce1d28ef1821604740074eef86ba0e5c650833a9ddb042c7704eeb823a3372774c7291c4529be0278a6e9dcf0dd43f0833c9dcb19142ce86a29c2303741d04de1838e333a233c2fd11361f2c6f0804f00b60d0c23388089bc30f7c6f08e11072e0cf2771c90113513b861af83a09dbf048466e43118fc20c4276ec7e1062200d439586449db70b6c22382530e5a3b6a708c3a507420b1416382c906ba0d841af8429001e1f2c6a583431c5a01547084ed7938a26044a14def85923b5c6f788d70d463b641b988511db716743224ed981aa095a6f7c4271bdd3b5e6508ed589ba095a716c3dd1c5a37c2769c7fd06863b4602884749d9f10844b58b17183630e2766c1410cc13b2e38a82149d931a3c763c86711893b1638a85f49d8720041864ec1895e23e45148dde9d7f16fc2fa4ebd8f1235ba75dc86d0fae267a75cca191ab13ade4f28d589d6b167c2f84eb391461a22758c05f1add3abe3c686869d5b219c434811a9d5702144138331118e2ba46148bfe9d53311457e4ea786963922752ca251ab13a8e37387010bed39d615482a1052a39d40d24ea1850e1dfa74cc2a905420a9c14a808d1d313a7e3898dde9d3b08941284e9b8af218e274cce6f1ab93a5e16f83be9d2b047c0074e938af218f2748c2c506793a3e5358c5a9d1b1c0438280aa9d17096406482549d13089412a4e8792e2268a63cc05d061d0f661ec8c7905220a8c14e87591d0b06fc741c22904a93a063af87b49cdb0b14736467d8cfa05fa73fc3451cfb014c1874e7b8d2e356263cc2a907b119f647e8c7c87b331e41ec867c9cf31114224833c9cef1d7c3b98d0905010f661ec8c9f054e28aa1ecc3d91c9939d60d181111a11393e3af87670ed6059c34343d998f219f45158e4f07b139ce37387010be90f6663c88d707b231e42118801061e01640d14e718e4e26a21eccc7911ae0f640d14e6f820a04440074e6d86c20e7263cc6b3054231e2704c8951c1139ae2228449067539563c5828098f31acc72a8c79020a04440078e4d00ba0a9c734c4b11ccf06fc6674c799caa39942218c789ccb094439182589cc71c5c10b4e61888a31f272dc89711a9396639982589caf089413f4e558d66393e1538c9e9c9b0cfc22083429c8f110c223833c9c8b044c6624e3b9456356271cc2c5068938de46888d69c6b028c1a24e33914e235a718c8f51a2e3022714c9f3120e2732710c69f11ad2fae6018beb0ff5387e45288d49c3b168c32d4c758c7215ec63a4bd997b21f0a70cc84517fa31145f94b8798062e1a613cc271852315270ac7ad0345384e0898d13001e0bf419f4deb9022251a6ebc0dd033531f64d18721135531ee0d3844c962b30dc58a842098f3111c1a24c758c7218d42be8a0e98e7284c6a24c6f8ffa22e2635c44b0389319606e80f501e21d6c12b4c639bda15dc2998ca0915b31cc4568c6a84f309e4632495f98f231ec4af8c7c98c3396c631494f98c631e463e894f18e909f66378c6104fa319266fce5918e931de63a8c7918e6395c6374c6d98f6395463a4c6998f2393c636439b98ca31a41cd8c6c98cf318c6308e4d18cd31c663b8c7519be31ea341c68318e12b8e6388e4718e50c461888ae29b970c4470c4dc598ee375c63a489b98ee226c6354d3998c237ac63c4c5f98ee31e470e8c7494a731dc6368e1518e9028e63780a318cd186e6338c6f1c6e31c2052c0a518cd17266e58c74846f318c6368dc518c9083e63a8c6318d2317c5298c7682ff31cc69c8c76824f08dc0bf861b024d079e0bf861b041e31d2056c1e702fe1724056489798fa225c63b421384263182705cc691c42318a6d3c1e71b4e3192702c1e71c7231926cfcd9f18c936ae6338dab18d136a66d48c6497072e0c634457398da31f42b98c669bef38146334cc198ee319c6608c689be731dc6348c6718e6382c63a4de198d2378463349df98ca31d44ef8c7c9bdf38c463643e398ca0f8c6354dc998d6387c6324dc798ca384c62f4dc198da31946e08c669b7f31b46328dc918cd2a8e6378aa318c136f663581e71c650dd61ba8e2918cd) (ReplayFast.packedGroup 6 0x31145384021988a00825d3cc51174d2e966288ba4965331445944b1f98a22c7a541cc511505298e6288a62908b2fcc4224bab97ee21125d4cbf510892e9e5f888448ff72fa43fd4ba597ce1fea3eecbe10fb92e8e5f287dc973b2f8c3ee47c397be1f0a5cdcbd70f852cd65ea87c28dcb2ec43724b33975e1b92595cbad0dc92ca65d586e48da32e943684b2797521b42592cba70da11afe5d186be96472e7435f4b2197361afa26acb3509a92c7e59984d488bf2cac22f4b179652117a542cb2708bd2a0e592845e887f2c8c21f4a81964210fa53acb1f087d108658b8420818b2a140624a7395060312538ca810189013653a804c94db29cc0264a6394da013252fca710099008652f802094bb29740104a4994c60082003ca49000d3b6e1ff842507b23b6a82fcca10aed41766ae810719ea3eea1cdc5350735361e4f68d869f8b279c7e24ed387623b4a76bc9e71dad119e00684669ff721b47fd4f278f8a3c9a4a7c77d129d3f5e4378fd6a0b728444d34e51912a3942764cec90d35384e1f88e1283cf27940f34fc7817a3f1a7dfcfbf1f753a461f38e909e2b28a42bb4ee7944e3c526ebc0f51bad33363b58ccc9cdb0f9c7364d0b8282342a73cce791dcd335e28d8cd68b931d9c2e44d838e0a360a677c70519dd330e28f8cc29917281c6454cc7886a331a64cc49319314166517901ca0af1a3c80c50558d2a3d8a829ca171b31414650b857298c70fbc6314fbd87fa3ef27d3c3fd1f4d413e1f48f7c9ee70fa47b9504d87ea3dca825ca351ee53d7650e8f5ca0930fec2b95047944e3382822c3fb1b7d410e08c8bdc9aeb05dc6ba504194361eda668ca1519a140fe1f68d589d330fcc6ac4ce5880633921cfc3eb073d39d61508ea09ca73a6473a401b8036394a664ca0d199140f629f83e0a07735740848cf4a07308a4129502f894214ec8174f358ebe1d9c79a503785620e2a81ac6630dca2e446148baca06705c4007503182e6003a74ac10d1d2940be0ee8474a05b138412b502b837a094a814ce3d1291409e29f81771be1409612c8257037a08940074375896e0dd4811c1bf04b140860b6800ea03f23944a1501d8e963d8280dc2e1065d40663a48f60a02f2de4302501585660e32809c2e31a453d4e2758f52a0230ac4198500f8e661e72806c2dd067d402e230825704b213642218428a01312dc2bb50078b1e25b46188b5295e330dc578500598ba251a801c6e70e021ee2800c59f0bdd3ffe37387050f753ff603c82b31e793fee2be8dd31c1a18e27fcc2551fef1cbc4d24ff58b4e178a7f9c6391bf217927f8c1c504a1370e31a8dc30c713fbe2bd85e49c83279c7204fed8aee3ec46f64feb9216251a7f4cfe5022a04246628fe799ea068a7f2c1a50342056c67a4fe3855e00da7f0c71b0f753f7e6d185871b9d3f7610682589553306c5544b7598662dd27edc74d0f213f6604982fd06853f5e47082b5103e0e4c3ee8aff18522f8a7eac50304ad3f4e1a689631116272c74783bc9fa316542f84da38f8616e46d18bd697db16e417b8b6517862b82415c7eb0f8620ac5ea8c3317d93f3e17282e11b393f362d085f096af2fe45ab4fcb9bb6389a7e4c6090d013f1e0a081391e9f3d3c3034fc5932a24c44e44fc391c62dc27e0c96113353eee0d18fbb03493efe048809d1a12003c08381a09f7b35a47d38fbb822634227d5cfb719ea068c7d581a49f73044c0074fb7820e05740d04ba197421afa7dac8e5133d3ece3c086889f63118426084250aa93ebe66586389f5b041c7d5c11302c6003a7d4c6350bfa17ec52a4fa7834606840838d129f4b38f44cf4fa38aee36bc29a8dec9f433c7c2b64f9f8ada14d429d8429037e23fc2264f9d880614fc2b68daf06ba0e827cdc1bd04a13e661ae8dae9f2f08347cac74d04a93df62bb8f7d1b5d3e4e471858e9f2312dc1a14f8f8e4609427c6c96d13293e2e2ba81730d113e263b18cca9f0f089c6504f85903e32f27c1c6350c7217ec2fe857d0afe295278cc7db1e313e06303896313293dfe4828d189efb14cc6f64e9185fe3a427bdc8b912ad3de629f8dec9eef1a6c45388d89eeb2e2c582cb5116093dce6f68f718a6631a42bb4f6f856a208479e4f6d85ca0cba7b5c1a50346031c096800902f93da6027817c9e7b3cf41c94f2d9e5a0ef27b3c74d1ecb1dfc3c84f638e9a3d863bd87909ebf1d343dd4f5d9bda3d6e67b84af0aed3d6638785f69eaf1b3c00e81ba9eab13b47a9c349071d37761588ddc96372c6c2104f518bda17dc02a85c69e9f29645bf4f4d8452385a7a5ccf70ae1346e0a18767030e346c3ce4f498e3a1ca412a4f47837e291a7a2c4d90aaa08a27a1c25704aa00ac0e24f41845e095a6fdcdfb0cc53cfe011812c9e7b0cc457ecafd188a2b9a79dc47f065d349e6198d269e73053c522cc3314893cde2fc87309e6b150c6d64f338c0e34d635f8d3516f13cc64b68c31153d3cbe1a686069e5b0efc1a68ea69e57291c0e38f29842a00945234f278e2a3c5c4018d189e4b05b43434f238e261eea78fc5351e3d3c862838d0f8842343c59c4f1f8a7610a278ec2291e253c5e2f68f170be93c6e31a8639141e0ad478cc7d306613c5e014859e9e2b254c3a5897713493c4e12b8255005631aa788c6a31ab13c3e42784df06d937be1548dee9e1b11dc1a14ae99852)) (q (ReplayFast.packedGroup 6 0x32746e39104a1bb1d243c850bd8eae191a6e3c6ab21ce40ec6e390bd02ca068414c8118a1a7076417c8adf1555371e35590e71b6e046c6e381a11a123f2486e8646a17b42f428d86ab21ce434c4f9903b0e0e327414c81191c76447c27c8562a23f2d2472e8b451a2a42f428d86ab21ce434c4f981a11c7635a40988d0902ce3e14008911b912a3cb2872ca3319c536061a282c71a11327664e86ab21ca43b264ed0e70d5643946db8d8102ca14fc0d081090236421c02980511be20f6c7118c9d222f13741b84d818d56439c81d90bd13e23604887c29b023136066db903b0e0635a40d080b10262059c7e48767112a190432385f90e6619846c0879ca07740ec6db470d976a1c32873c6ab221e439c88250ef8eaa269a873d0ef0d56445c873911aa23b223c714511b8d5643bc88b9112a233339c6625117a1821aac877910f050e445a2e0c0d30b81445e3ab8e13034a0684048817d019e095a887d0f70d5643bc8879112a22b25944e550e7822a421c66290e6906731744208832a22706940d09111813a331285cd0b90429443e87b910e97c72f8c0bf510f851243bc88786ab034a0684048817d01a62f0a887c6ab1c2544364b581d7155e30fa885c221221316e45b18ab6a20f18245f951038e5a094a877d0ef0d56440c882ca371ab1440e87786ab050e0a3408c8757034a068467a80d30c85440604681a29bd72e8462e8deb196143fe4a48e4b128d43f61a580e5071d43ee4718745133d43e647a859116b23042877d0ef21ef0a2408c483390660e3a877c6ab21de068287ac3a505aa05fa879c2c7068943be85e86ab21de0a3c0d28fe521d6026406986410b3a1f1c3e288bb11ad43c6004800b02f943be355815d051e43aa876ca331ab143ae67a81a4a1d3348c39b8b9ea1cf02440d150e58d56394a871c2b307254036726900ca1c30d3452a4aa5954a308286fc7850f21437601490caa1b7143c28a90d99b0a308448d50c385c2430a86bc027074943560b38eaea17b1aac85e8d591ca6287a869c4950926327c6db50d189f213dc3ad50cf8e0a029c75150cd8b26432e38f8640a1930d341c550c79146235a862c8391335430e172891a82b706940d0815b1a2543061438118a17f0acc19850bd8d5642ee5108d58a173084425681c6a16f0d241a68d9ca16b2d5c6d950b390d227ec46250b1944615ca857c77d0f6142b651187b6a1572df457b50a98a662e0a853ca5916fe1812852c95d0b662932851c91f1a31428637385eea13f02043839098a13b20946b8509b8e4a1e42768c05900ae11d2307c0531da1170630785c0a133208c2f24fc9809e3f2284bc3db07c2200445a509591ee1672849c88110f632c2848c8fd0f95423e4b989a6a11b1ce435f508b8d1a164c31e4be18d1a2f82092c009001a0492844c009001a04943498163011e068a843c1150212003a842c8c31c4e420e5828c06915322bc45487caa1032e8460f8918a0ff0e341c580e509d6328a83ec065034941ee1df832f15d22c2a61bc865056a30da83cc16302ba003a83bccfd118d41d63668590a0e718243215071903220344ee506f90b241b643d88c4a0cb12e45148d191d82377c83288f708e220141878e7d00120b741a2506b83be41a67a08428a0cf096412b81bf045610a21bac33d0fc60dd2832ce791bbd418e3bd86091add41863a487ba9f9300a40074ee58e3a35ba709c1a1034a058c0ae8da1813a003a628c1a1034a05746894c358ce618f40178593186931164fd886111c230de4608b9d17fd30d63ff85bf0f96003c42380c90e6130ce1a283430fc63682614c4b90689306e15780310662306623b8216981b1dec60686090e92190c31e80c7005e003a606c05b1f91302e4f28a3510462322601c6090ef61a1a5fcc6f317ef24244a34bf597422e7c65882bb1a452fce3a4864297e31dec34486870b7e1834007874917d316543234be78c121902087c10f0242003a01ac0351dc92f9602c83428c17182432086430b2a164c38e87210d02016c2de800f0f9603443054be38b2617c25f0c5bf0c121a125efc591123630545a94bd7943a15ba5eacca10ad92f463068bc38ea2190a183c3a51b5e372c0de8e0a860b0c1c182800f05a210a2233c3ff08cd253e50d894e87a70fa41e94b43820e384a0f3c9fb03cd2cc65a18b3095972d0c5654a8b96862a2a53fcb4314fd2a965a18aa495af2d0c56b4af996862be2557cb43155d2e865e18ba097832f0c5e04bb797862eda5becbc316f92d965e18b6496b32f0c5ac4ac997862b2253ecbc314f92ab65e18aac96f72fe45bd4b6397f22d8a569cbf915a52a465fc8a9094f72fe453d4af597f22bd256fcbf915bd257660d895c9647306c591442198361082526cc1b14992ec660d8c18975f306c6064b6198362d825aacc1b16a92b4660d8ad095bb306c56e4b9b986e2e6a590cc371641001e61b8006975b30dc61a4b77986e302a5aecc3716ed2b3e61b8ace966b30cc59a4b5198662d7256ccc3315b1117e5a8845e887f2d4421f40c596a20312026cb5100991b965e886e494e72f445394b8997a22e225cacbd117292ea66018ba88ff730a43fd4b9d98522e72595cc2916552c966148b24950b30a45424a75985229d2536cc2914d929266148a48908b311442247dd988a1f72368cc450da1135662284d494e3) (q (ReplayFast.packedGroup 6 0x46fe1498f1ea37b0a4c1528fa2a3773a5481251b99432387a8dbc5a50b4e32c415a83310656114c17c51b58e9e26aa8d9c2b5065546c655d8b7e84e332741548c9d04e228cc15291af897615da8d6cd9f02d60f828d5c6e7042946a60df8250a34f29448d2c00f037a085a8d1c6911c6546863a89024923f1f1468c891f1bbd467e374915d8dea2e7a73fc52b077d247e3f0891f1cfd450669a860484e332741548270a0eb0abc1d24f9d92122722180c5490a9e10a2138c301193a09c40408083052645726f7c2c5067509c618082710d221c0464e8293054a0a7c7d1812313ca28847ce8767112a37bc0a1879d17a62f3454e8b9314ce198c33085a720ea20a42f28187003202e408150759a8212dc7d04d7ba28241d2233cd411dda0e9477583a10592003c1b0835d08ce10a2081cd7b020546762858cf7112a2732873c94721ce178a8cdd12d05f14666198919795d22a5a8cacad716b5464e23b856ca323003c52890f2a31f149c2908db2860332741548300a31b16942ee518b845209fa180cc9d053e0c028c4ca5b05f1459e0f28ccea2a32d6457043018602327414982a522a2459a8c3c1bd230b15b412882271b5d45ae0de8258a2cf14fc8b3916ca2a309c43488c9d05260a947d18a210ece457c4fe83010e02050c44a91511052020c6fe85a30b4e45ac5e98bcb14d62a7472e8e511bb6061c07080ed19522c6c8a1c8e5228545ae041814305260a948af89fd0e021e748ab916b030e03840768a58a2d70a941498a93152e345472e916aa2a312dc8a880650ada3c7c0df8e69230709ac1285151896e22540a1876713fa1c048c1879d17a62f3454e8b93030e198c07080ed0b4e45d43b389fd1fa645428c1c4b70e6646042b650e98b46169c8745181a0463c7a8bfca211bd945f652c82b50f8545ee25b856c860332741548c9d054a0c028bcc5411bd945de4858b1a86033274180829f1d2a0a4c891c53f03b6448a8b9c02d06890c0613880dd0d221c0464e8143060220a4041818715262a5c54c8d151b1639745e685e30b460a4c8b5c82902861c048af89fd1f4628848aac767112a39443ce8ddb22ae38f46c29143891a2522653c6630776168c1a58ca6860332741498300a2430d344ee4301993a0a7c8aa4271993a0a948b59143060209c48b9882922421c047ce8c9d028637bc0418fa313ca28843b388950f3a0e945e983a1055e2bbc535834706620ef423b91758a1615b28b5cc9d22e60a7c8b5517384e2327414f8122a2e3076c13c4271993a448414f827122df08a48b6c75104ad45266c59148a2d718245e1514782fe451c0b9867902da19042cc800ea28f451c2cc878904fe0a04112916383b6003a897c75104b109c664e829f054a450c8908e9503b609c429f912382e245a2138c0dd2286448464e82a51f4628848af89fd0602020c414870104e2050c3b388951af3061c5898a97153217e46c58bcd0bca1e742bc912284e332741529121053e3a540ed91431f4628848af830102e645a42b38f1f1cce06fc02a8d790d0a1a2431d827104a935e678f842b0a160374041870110ea05fc3e68d79030e2a4c54b8d151b1637646ed83bd077e36cc1a686ad13b935e678f842b0a160a7c74a803901ba27f404188290e0204d46bc8bcd14ce17948b18a45225e2d4c35e8590a2c71c044148bcd14ce17945e38c4f13fa160c6a7876322c545a67119167844e45966d7856c9af327f441487010a163c7c2158d790f3a1d8c8b28ca914b21afc471912f16d6299c6818c2b127e241c4db8cb110ba2652897c00716be32a441485e30bca44bc2dd8c2f1846241c3fc8aef189e271c197896509022c6a8b2c8290566458c5b58b731d522bbc198832b09020b941d58389071a13b442e8d9ca2c70acc41485e30bca160c5cf8b630b761f0448387f906562b945758d1518560ee46f5893f0692120471e4d7990521c043ca87371a9e314c62d8c551d522bbc6c585e522c60acc6bc516386560eac1c48993071945860ed8e22a2bf28b47d14301a286448464e8301054a457614f84b70246456e6a08fa0a2b3239485dc96512c63672813cea907250c068a19121193a0a9418084b722990dd64539026860344848a190bb13e23274152829f22aa12dc38083010ece22540a188d717a2294404f83750e661e745e68b930cc217e4320859d0c271f1c3e288ba86eb12dc32186470c260dd440088baa2af1cdc35f4bd1868a0d0c40088bb109200d4320430186022f445284301896e235c1808899186619e43205155896e3a540ed809322490c0625b88d7068a0d0c0bf87e3059e0b3432086770c1a003c0ed8301050214d42145153945a36fa8a8ca4d16f21d9c44a86050cc1453e1a683baa29b14fc2b6514b944215ca8a4c5e50af2451e3a88646a28b1f5c83a5143855232728a0cb57173d44fe17e81711be144f63b18b1ca277089c21451398502136413d484d909a44de4be89a8a26b362c32391338af21792898cdb315a60b02897c007148a2d7c5a985bb0f7a241c83a893ea197432c323512d800e2b6a895c5a313c144a641f899aa24f392c4a451258e2e0852891c7330c7944861498c9ca1cf1b7c48d4c9d8d56439c64e8dc69067272c41989cc9b8f36dc048809d210e34240d04be38b7e2f8a64ed0e70d5632746e38a31223f1d247b24dc78d56) (ReplayFast.packedGroup 6 0x61c330866300ea429c8f3834b063a0eea4c6cfd7112a1d9c0a1873724b61484293925d00ea3094754885d18ba25fc8e48943128e263440991d8a3931cdc0a18767112a49746128ea910ba317403a8c2b18462e4c62791f90cc627142d7898523b130965c78c2518a64724331525d830e2c1c54a8a93152e373c7548c4f1cba3b5c4e2898513020e4c190893ea4b747c46a78075056629766278a5ca4b3017c02d829304f1495e3049246a4a7494c15492558542046242ec34d10ba0e3a929c271081a15a49258e95052605cc15281db0f120a02911c88b2445494661389c8a49f238c368524d856a0e4a925c271053e1032924c34b195147ae58291eaa48f1e243435245a48a3cb4448888b137e26ec65889991952311c1a58e5d076e24fc18d8942a48b2c245858d031cba26644db893f064a250a5e8c32b10262772138c2710d4e2f446ac52438f0a4372920c711015617d2567cacf15b50b9e69382e7148948fe2ce863c993b1eac10882150886071a525ca4b15b52f461388a37193a0a441388a3717a20a8c64e523d838a40e291cc00706aa2c52783c963106e266a5e8c2710d4e2f443a4923d24712f461388bd10d4e48f43ab8123242e3c1c1d0523d84e228dc14e8c9c97a309c43538c9d247a2f4450f922f247e0a143ab90aca47f09c491e8bd1143e48b291ec2710d4e327491e922f247e0a2c7be523f84e248b491ec2710d4e327451b923b85220a7415187572473485491bc757246a08a40b58171001e3a5481552358eae1e94114827b0402076c919ce9504a548c63048686a45f0a4414e87571ec92f4613886a717a23562916c6a7223d48462ba8790a3473aa45844bd184e21a9c5e888d6a2372d3c2b14bd1a23609c464e8a37053a1d5c151829124221a9c8d18613245a212445d880117a2033408f8a5120192f4613886a72422327451b8291053a0a8c3ab911b2346184c91685f9028621d451584f90a3627945e88477096212942b18429168a089c6bf82530cc208342e44bd1993a09c451b8291053a0a8c88d91a30d4e48443ab8bd101264092916c643244318f4017859ca34709c43ab86a702fe15d430486430c7a3a543f181732441446e1388c9d146e0a743ab8a2b09f2146c1488a3113ca484435380831052124c2b18b45169234545748e5d06620cbc15982b505c2468c9168143223548b63c186e7128e252430489091c9638f4912888b1bb1468e9088271146220a464e8083146e124c4f2851b145613e42b18b4915d20cc415a82b3168a34545a388751e5a050c8d1522b94b2072c6c25229996232f640e8cbca44f003c52882cf06894896098813f0aea1a1a911c34d10ba258c42252218c8635bc74a805500c20cfa90fc48908fa24cc85d89c6a43b0cfc1a28463061d486e3bd8680a3473274908808306620ad4159832f04e21a9c8d188d70a360b8c43a8f2d026a0eac52c91ef16fe21744b18603108948664b1899aa42309c43538c9d24220a4414e82a30eae485e38892158efe1eca909c963139544b689682f6981b3034601521184e21a9c882520f850a0a2c3ab920d8e221eea905ccdf20c148263bf8d8ea40f02cc52c4ce9842233a40f2520582ee3aba5e1c77916462ef2138cc9d178609c43518d59055228828eac0ed19452f0e13886a317863274154829f054a0a4c46b86a31136164c8ea43dd87c201641ee5203895a475e0df844ca3ab47548eb85f6a40301947e64be798ba25025e1cbe7193a2f0c13886a3055233925f3cbc304e21a8c46b8be71096327414f8f08a3ff11dc4a34be797ce09c435188d71ab2327445d87ff23ba28f414982a5053e47548eb85f4a3fb1c7432151fb8a4213564b284d49f2302ac7c850138e66095a497c92f09fe0df46d99013077525fe246831f1b660e241a58d22925f27c43ce86eb0dee376c8f0892f1c8225fc79651e78a4e14848f391e111ca47e46d985af13b947e644a8d151afe198c3308da3214e0b941a583baa3ef14ac4e651f59b0a455a0e6c9dd23e607346d951f393ba2dc46d9890b139147c67968e8f1a9d47be198832f23db0ad472451eb94d60e2418a83b69b3b23946ce51e99a4e2a7c0dc51e7933226e449f497f937225fc35f8941091a3612497c9c5125e26628f2c2b30562328a8f1c2b319514786470886f133d477e098813f1e231e243444bc3978632741388f1123bb0aa451951db8ea234c28ecc89502861d9c4f880691c4e2bec57f8b031afe313c72e8bcf0f3a198c39b91c99b9e3b5c4e28325130224fa8b4c22504ad2f0e64e82710d4635645e18f9f855228b25e1c2710d46356451e88d710ea27c464e91c917ce1d9c0a1829f05260a948ea91d70bee17d467385930b421ffc16c8663117635fc4248bc71f3e2f0c80786429f3f3a540ed805b1f3e159c8b451d78ea208a412a81bf041a3e825e1ce730ffe22ec4248bc2a3ab2a8c086822504a206fc1048fa097cf09c435188d717ce32728e9c31f12852f9e152829f17cd474610382030bed473e1a683b8a39b204c5b84be782fe164c3518be31d2a2f9a5f1c6a3012a2f8a8e5c4b7068a0d0c2b6880108d222ec18787c70012017473482dca39309c43518d59147a235c64e82a5015612dc1a1880105260a7c2b68f1f0a76399c0ed830ea38f0aa48de51c59b3e0bea8e1c91912c627128e0c3470741))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c0108271223e48bc91090c10819490e4ee8c1ca45f1d248205221804219f4353922f2512490c138867d0d4e00841fb929521364882921ce9324854a5633e8748a48719f438786a7004241828dfc077195140163aa8db49d27401433e86a7004209c4749840d02320a1c9214e93a52a401433e86a7004246fc469867d0d4e008491788a5028609c443a867d0d4e008406e84091052020c3a48e92a53732a461e8cb1253325b494bc8e1132d4a56802867d0042363e3be8d8ea00b19f43538021200a4a4e3aa92918f224a3639389a6a45b1d547b050058cfa1a9c01088d313ce19f4353802101ba09c4916840d080a0fe4205811909ee146c2498563168e2d247548e5d10ba3a846c7900310524012916d22d25124a34948827110ea19f4353802101ba100c20483f7024a020c41481430eae3a4e0c387910f762a5c3af86e71b162c4c2f285f91d254a3633e80210d4e483c904522d90ea043c74a850325124a3491692918cfa1a9c010922ea45b0374138840907ee020c4148143030e2a545498a971d523454574885d1ca2376c9168b070b4a3f2c43789dd1b664a3e158848d066148b633e80210ee648b2946ce950cfa00841429208a51704ec09a8d22a51319f40109056a50f0b948405285854210327cfc733134d19f6138867d1f3d32ce65983e4a507076c0b88278a503397493fc8df129119f6138867d14e149f64a489431022246a93dc249199d46fe4518691237d19f6154867ca4e325844d351bf8042234a33ec2a50cf9263678e89aa8cfb26341388409004219f493891bf24f31d3c6da501b8902406a93bc28104fe1cbc49551bf828603740418187152e39745498c4f112a1d9c14f875b134e26ac4b088df24ee12ec47c91bf0ae149de380882913e225244e5847724eb142c2b852739e3e10a40ee8278a44300844698613244149c64c68021053e1d6c4d38971131a0a7c3ad802113563a5433e8293012a076c93086a311a6184c4be8901095a333a33ec2930cf949be2c88b5324db345c2d58a44a4d31ccc4d5467d931a1a441388021053e3a540ed817324da15c478f867d11a52636152827108122634201802124d20a4c04180dd0286061c5498c4f1afe345493784bb0ae2142c2a18f1f112a1d9c4f58e510856376c33189cd162a35362d285a31a9949be04180dd0286061c54c8bcd152e39746c58ae9152634544fe87011052380c2f185a322aa150c2b884771b5e0cbc198894709860b8415890d8a2ab27f40a1915482f3031c0bc526d9b5e15941138e22a4d7089c12a526985260a7c74a81db02e64962933cf1f0ae149663c48be1845209ea4c6c293054a0a7c74a8be10d46047c13884090806008406e88d324ce1d4493089fd012a184c16c92690af223fc90182291e3e496473985f5131a083412a52698be218f43ff884911752f860b98be0a4cf150c932c78b0452498e7a6805704fd498625d81db012a3b2a5f1c78b1e992f865f18be0a4bf031c0bd523b9cba251a612cea910b9008613888bd00420fdc1fc8c25247549763ab9214a4932b7c17c523592c622244e54e8584f23a146cf4fd7842209e40df8d9e97ef1bbc5fb4c9d91c61bec4a44c2584e2008453ac3f914e30aa41fb41b19b3e388a010c2710042046c201829d0245008613888bd13ca03745388a371462287c515851b09f23f5c44a80210816064c08c8115210e124c01c8563168e2d145a48ea91a2a21746128ddb077e0ef46ec82e5069647947e5886f1e5a27746d988e5036229d2612c0dd09f2279428d84930ac62d1c754885d16922ba45a28039112a052464e8829184a0acc15a8ca91c9232c4893c5a5224d47e63af87b30dce40164a488e3200932760a882991939449e4838ba4993b076c64e92168043225427c851b13ca03740a1840f053a1d5c74a91f91fa60a8c049924924b600842b18b4516922d2c6bf8c4f1cba2a6433189cd030e174c2ea912680430a440ed803908ee085491a80590041496e2d189090cc62734929cb9518b149261489216a3f300e414e87570286225427c851b13ca1dcc3b685c90dce0a8c049871103b648d402c80210ac62d1c5a28b4916963aa468a8e5d153221741de8cbd030e0d2c6f5807711c632a44a18c89920e32c2010c51b08ee122423e8c89199e0abc0d391f91d520e241a583491b0a2c6c35f8ca90b0601dc01051f98286225454a8b09030e39441de807723cf492458d5005997a40128eecd4f206b22446584fd794e209c445e88cd181929c61388a711f3f49542064d79974230f44b54c2587120eac1944a719f3e494c0a18271117a279406e91dd14e21c041548a2108121d9c44a8083105235e2538c2a924a609c445e89e501ba28842b584090ad20a7c74a9259054a025473985f10af20a4c4c6c095007222543b3814303b6333c0d3898d09fe13b4538879d17922f4c5e68bc7249e29ac54e8b93189e376c0c386610cc636cc58d8d8500ea373c6918ba1138a18042d78987130647643e14a7189da13fc0a18767053e225439b8993132226247eb8075184a476492d85271b662c6c6c28d23155a2ae45d0834b03a2087c484903514e216bc30087c2a3b3207c8e4c2b50fb93f5e0c38b071526373c62789c4931b22543b381431fae26343ce8bc917a62f345e38bcb1d52340c9278a6b153a2e4c72e885d24b6) (ReplayFast.packedGroup 6 0x84c0668d6f0b422f44032813104fe3c7c215850b04f6072409d813501ea1f344f2873321361a9e54186a70dee1204170890b1a9e2a1462a4bd18dd62f42857c24d0496089c8c28daf04d6291a84dc763027604d409880f513ca09ec13f81c90a163c7c2158fc38f2e2a0a6c3c13b026a04c407a89e50e661b9c38f87231ade09ec13f85a10392142c78f842b17a22fc60c18a8297a324243b186e518b22732541c6a709020b844858b1715062a145758c2318aa406c4098fc28d4f21cc35384ed163636cc8f28ca91742162431c8b8b160a2bbc1c6834d07562f42353ce41189a2c141c98f5523c91a4638790ae8b83124419840358e4a190a010d2d5006a008451892d684e3112c4ac4021804200d435392d52135008613892d908161704414840d09260fe420280350d4e00844f28a1f1456146c27c8563168e2d2472e8c9d25aa190c32385f90af2488c4378691112a47e46c345c1806a1a9c01085c125aa2fc491ec7911a171ca412b4bf184e24b6420680350d4e170496a82992419170613892d9081a102c24983f9080a00d4353802113ca233450f8a2b0a3613e42b18b47168a34546bf8c4f0b821d5c32186470bf248f42bc8595244621bc5f888951a161dcc96089cd223a19944848da28b8309c496c840d25aa0a642e04bf1a0f22fc22e0c0350d4e008432180a70e221704690529b90ba3d541c7834b25354b66972802125aa4b9c96c52eb8dce172291ec595242e1dfc91e84250846154c11486111c2e09fc974c057001d4b9e14892c2a2171b7c88552e5853a4b62971c80706814b8664e8bf7173d4b7e43a88d2a5b74b6c16152dd9ade40860b99020a5b72ab456a52d9a5aa00d451b92d78d4e426e010909b0c851a4634892d5806a1d22956c19d037a41e2925c32f06620b9415a8cb08b33144c17083be806b00d42cc8a1324f11aae4d38973125d166601082710b32103435582a1052a0a9c956924a8b330aa42cc52d3860236b2942d2bb204610a22ccc599006a008451082a525094b461138c68a53b0d2c1db5285a53a0a4c14f90230f16150c4d88dad205a10a42398be2a207408c7a549d78e4226c22ccc2710b32103415382710b321034467802113ae1d443218647052a440a4ebc271250a166615485988d471bd45d04599854a09c401a8897119e233401086a309764a7432186470fbe16644ab86110e4a1cb44eb800f05264b360ed8e168d471a8c13884090106100c01a88a51146050c467887500421c0441489fd053e1d4432186470bf215e42f28b7316d2299c54e8d7f1856061c32f80ed01c2168c2d285a71a4630745cf92c791c63202642c461097d29d605387150bed1a8e53a92c70d4600849668c8511a64b4432186470b2a0a546848d210122003c06b8256a5a34b343a852cf91262772642d2cd258e00d401088970ea23212966c2a114e94b2e68480a703394b265cf806700e6348a963c2a914e94b168d48300a197319c1808e1694eb00d451086a30042234c44b8593219500d6138803514e94b0e1148256a56b04f46524035804209c401a840d0d564ad2762c0a71d894b060a782e3077d4ad614a82a705424ad492552bf837a40e295ac271006a4ad295ec18d25663422930c2b50651492e32191030c8d455614982a5053e49848d04035855200d28a7c4e5163500d601a924b00420a4c152829f0eb6408c4d38f1f205a24be6d78570806b0aa401a924b00420a7c15284bb05261d4481192669093240c6ef4035806a09c442482a90e02050c44a87670806102404188291bfa168c497818715262a5c54c8d151cba2f348aa492f90521c040a188950ece020c6fe85a313d6038407690e9229e24ba424c6a3006a492c01082710552100c204829f253a191c32185950b260b6447f8293054a480c469884911761ff4400902f08524aee1138256925f27ac3b3818501c224ba95ccda9085141ce2d08662806b00d4348c0210d2241ca95bc2b5066100d601a8271256b4ab42065147844a09ea6d0c0911b4100d69258691006a234a866c4d90aa500d6154871f249643340bf86910042190401a87df05260a9414f914724063c7a866c69121993f0e4a18fc3138d433686688d2a55f2df465850cd8d220084866817ea497492c5198271117a008415492af0c8e190c14a82a70542440a8e4c82123914ace0de8210a55f492c51992ad85421d42925d24b147a09c445e8021255a0a5415382a10eb64abc67a819d2563057c81252af8042003481251038c2233d40ce8d090066440a956c2a924952f760328bdca5573424954c1db04f54a9e6738d089ce71c140538e72a49709c401088bd2496190c206829f254b1cb412b529d853e1d428efc14323bd1356290834909da1352925d24b0ea147664b28b1c90df238443791d89d1f22547288e8f254524be0768143112a4a745e98c2f189a316c951892f0a4e0b8483d492fa53e2b9468a892ea547148488a529d828622545778a6b06620cbc7288ddb2539453e0a18895091a12049528a6b25463944409881f063636cc8a789dca54b12045e98c5b0f3a1bdc49a92950a422732951c0ed028622545778a6b1ca236cc69182e306564a861bc83baa53f0cc4197929d85c6479294ac48d16394a262d186f10bc54886483890b05f143064b189969d271d243d8467d86923f3a010ce930cfa)) (q (ReplayFast.packedGroup 6 0x208c71a518782ca0fa429f920102ca05ac0b8800f07d214fc21384250ada37b45148a2f09820a7c7789186a40345948fcc2a5215f28bc6f6503398d228a42b74a83a38a32846d5475d854a0c1c0108a2d0e2e1d7481983f713ca2a0c900871d052614fc8fc90af2135480638087330ece1e745e58e5d179232e443980f50c7218d42be857b0bf631748e582932299472e23b84b71052251a541ca8320670aa41528021145a1d748198403060e1c5c38089e50e66472c3b38143112a1e745e68b9314ce198433185fd0b46169c66591f1096e0a4c8fcd0af234947c641480830bc9472e8198307004228b43ae84030e2e0a4c85791a50ace1e2484dce17259a07fc6195033945a0c1c380802113ca1ccc43980f521360a94819509b8ece050c44a879d17922f4c5e68cb9153a2e4c31c81870b9e198a819c021145a1d743998293060e1c5c84d856b081215a441490330496291c134826d1b0d426e183909b11ad40ce07a88730e0227940418ff30afa15ec8198891111632c44ee91470f3a2f245e98ea915de3d546ee901b1b65451e3b18ba0a1370084516875d0e660a4c38b8875119a05fc44f90af0f9a40cc25b856d1e3e14ec1668c671cfa0cf2819c0f510e61c044f2882901063fcc2bf90330f3a2f245e98ea919722bbc54e8f551bba18d480d81871b6602f409d8d22a06703d414989e50ebe426c7a8d1f9030d0c1e15483069c671bdc6524307854a0084516875d060e0fdc71988d71142226c149853f1ea21c749724f518a7e42bc7a892ef0b2e40060b5903295070fdc719430785520c1a540c16d228d0c1e0108a2d15060a4c540840311ae184c152830695030a9454043078eba472c85791a50ace12dc18392ef1de20474537805b2001472e44a81430ece279439986e70f3a23fc38e8bd3179a2f1c5358b93189e198c95191cb040e159c7a651cb912a15b42858f1f139a10ac0df8dab120e242c4848b1b25822d942dc4a81804228b43ae8a8313ca0a4c8f88a81081202ac8e588d6a3e31d9c4f280210e66050c44a8a2d10e603d4900879d0dce1d742b5856711ae42bc97786131e2e09440de82090b3e17da78bc0c724be3a3e004812895031d9c3998143112a21cc07a92010f3a1bdc3738e8f05261d749788a8123e21f3478b81bd037e167c78f871d1e9a07f42fb4f1781ea1d9c10b8065160e168478b4a818dee1bac373875d0a16149c94a92ef25ea069c35f8e3d1b0a0ac454052f584a2031c10952ef8e3a09fa8f8cd4f23e2316c03a8de6a4032f245e98bcd19722a745c98639030e198c2bc920095070a941498a830bce4bb620188d6a48b076c03151a58ada3c7c0df82510216084a8cccaeb1855463e03a82b32332061a58bcaeb162d2a0627f8ddd16022a0272fc79d1cbe3e1257fd2f51635179e2f38021145a2a0c4f288d70ad610242b492ef0f122bfa65bd01b253d2bfe3ae8aff25e209fc966816d1546469257fc0f510e61d7439986e7231e1c8438f8f4d02e605b434081c9001e16f400887cb105e214c1a3836b098632dc470881f056a0e3457f8b03160239745e78c49127e1e748e9c9b7132932de07a887325da061c0348cb7112232c45ac91d30f3a2f247548cb91bba18e47c989bea3a71d8c8e988e3174132de65b876323a6392c71e848105c2376c2938b0d162d474e4df91d309fe4912976c873152a47e49768cb91122238c31c8cb125eb2d642c752f38f1209fa978c24b044a2a8c10b45e7804228b454189e511ae15ac20485690bce1e2413e8d8703b605b40078aa30b2e17da977c131231f1e246c345e78f8e1f3407a88730eba1ccc37387890e421c7c3918f4d0d0209fc9668f25039208040ee85e70262003c1b78251002200b427187e50852237c21592ed030e01a44dfd2ef1122222c4ee918f25de224444589dd137e1e745e48bcb1d524b547aa8db2937f224444589dd248a26fc4dd84ed132a36cc626848105c2117a977d2d70a42149c58d8ca90696474c65bc79d17922f4c7548a6b196d0c5618a83baa3a727044de8995189a311c5828e5d23a60e3296bcf2d16122c2c5878ea91a06397496a8bcf1eaa26546d9879d12c64b5a976c873152a2a648fc8d03179a26544dd879c9507008451688cd113205fc14982a515054b662bc85f695071d743c48a8325b205cc0b68ef1074a0b5400752d9a5b242bc13f827b1e3e076c0df8c32a5b31c7c3918d6f04f616fc785c20118673bc41284a8398662a0c7854c338f1212dc055834518660b342f88f1f0cfe361a785c0f50f121d743e6873325b242bc973818700ca17dc2fa8f0b0fbe19fc9018f1f04fd4b9e4398875152a2a4c7548cb91a2a37747aa86391bb636142bc85ed0cfe09fc28583bf077a0b941a687c2a5b303d43ae887513ca1ccc373872323f2061c032806900ea4b6428592e59e9a081c2b652d990e621d44f28f2d16122c2c5878ea91972340c72e8bcf1bba3d5431c86350f3a15e43b185f10cfe09ec0e492d5163636cc71e8ca9132a17fc96bc9b713ba204c49f52d589020b84542c90b150947e64398a9515262a647548cb91a0634545e68ddd1eaa18e46ed879d16361d8c5d08e3d0b1226544de8f2c95071e2443a8131150612dc0558345059a3c7c6c3c72304fd2a0e098875d0f9a27946c390af04f609fc0e4850b0ace3c7c0df8251042e) (ReplayFast.packedGroup 6 0x27dc9aac77d0f6906c62428479010602140328477052a06c4150822926b64d5466781db26bb39bc128535787260e2c4cd80e926ad4d56032808500fa01c41148083037e06f49aa8d091c4649646cf86b5033a068c2088116a6b70a8414a822901061d449acc11904ad4d5e2688ca2a6ab07740ed9328a6a71e2c180827ea69f0fac6a1534d942236d27dcc1071f714d260ed8269001e044c0cd41b1852a1214249847906320c7c041807100fa021403282a103614ce60b28d431c46041c089916295f7059c13f41b188ee4d24114933903624d343a9871d26864d3c57d840526a3066c7cd8d08a69f08a4285851b17c649940ee932904a14d3623b8229269a06c257dca05004213e443991e707162bec5818d15179e0ee41db879d0ebe19649a1869f1aa54d361149347266a4d144fc875f0f121e745e98a6b0a364d2a0d8c3f902ca350c73781db1cce06c29a5c89523ce0ee29a4c0210e661cf439d8a2504524a349a2534784521e2c9a2c257268739bc08892aaa3cf0d248f3534191ee269299fc1190c121a4c32153398dd24ce299ec1191906045a99dca11211e359a99cc6e70dea085410b86bf037e06f452c8d850166130c99bc00f03be10a299ac11704ad4cce99987210e3a33e2999c2530e5e1ca467c533193364cbe5808c48a65b1d4c4d3532b8ed61da44515329837e06f4214800f098602cc6514d018e6631846804d6b99ea056408c9329060206fc6b55329844a388c0fe8d6b8ea235aa993c6c90d7d4c963549323942a1eda855c8430c0e42ac1ad53218dd61afa98fce8904254c7634d8c70a637208c641531990d6231298bc97119f14c563bf827aa62709742b1531197fa3aa41c7530f88122352985c885110605da941c84b1cd946de29f83f50add46b69448ba11b932b848db452d830e0cc41978045026e479422b890b13990b4e941877f0a5a19bc1fa82d3261603c4941853f145e0fbc8d68825050204c40bb83cb19a235c46038a9d030e337c8c3452da50614fc517857108ca14b4004877f03c6081c8c3452d8cde0fd4169930b250614fc517857108ee0fbc8d688251b921d7c3c2857504da27bc4418d71180e2fec5778c4f052e36bc0ed84c3001e0da42718961138a272c485852d167e2d0458a8add05620cc4194806924413726941853f145e15c4232866f07de46b4987800d1b92078c6d7530f88ca003c0b881db04fe13043a584451fed4c363bf8280a6174a0c3ac853f145e15c498582290eb23c4c4d5530b8a7e36bc984c227260a0952983c75304a94c160de81ff2002388a941c66f07ea0a7c33782d307ea0a943a99282a60704c40c352838a7e4b0c941822904aa00ac0df812902d6032c13f92730e4e138a941d2c30a7e4a0c74a530192461ff43e48e6d07c94bfe1148c64a5fb05dc14052fb90ca206c46452f990ee216446252f788e2201445c52f59e262692978c57504fd4bbe35c85750f69366e3bf87b488b7116c0248d9aa40312ec2b851ad945214fc8d69184a3f308d427151bd846a09fa8d6c66f07ea28a429f857109760a94514853f0ae23b9c3bf91878e961ed28c2cc690ae1445e4bb84e2a143109c212800d02d60da48d68ec307b5372e5268a8e950733e44d887fd124d24a60338073195119be1f1853f215e15b433789291506372c1408465054a36bc0ed84dd201b0f6c761903c9b971ca4541c53f215e0f8c54182a522c92a0e29f892904fe388c2b6846507c619bc6f68a29215e109426081ff053e3d22494c53f1bda28a43378a1713ca0b4c1f190af026205dc0b8816b0ece4274441800f054a301c5fd8c0524022a746bf8bcf0cc6168414f8227037a461474a825518ca29bc01786bb0e66061c3ce8083214119be29f856d07c642bc15284b687c714fc16981650ada37b450b892904f2127c25b8ca102ca14fc1f184dd07b60bf40f143e382ca09fc6d38e0507c6002402883db1096068c33788b50f8a4032494c53f1bda285c514856d02ca42bc1698dcb125237c44258e6d04fe388c2328a8306e245940068da69507119429f81651be2212c212836909823f9c67a81db040e19bc0cd800f116a045401787ff0d6a17ca494cdcb0a7e37b4514882505a6285c4f2856d02ca42bc2318a83061a1f244038e6d1b4e388c6668daf040e080c1b4819b001e044408a802f12521cf42f988c90e0233fa736c0d5222d372e29f856d02ca0f6c81e846310020c34541c05d04f10b4e29f83e9230e2a0c16983db207a20048578e6d0ada37b42318a17061a002402e80530502068c33790970f8e372c1ce4e6da30e0fa4169903d10ea14fc54183db237a27945148825118e301c57782df0ada11dc19482af07390b4e1f4853f06ba45948fc82d30f8a14fc1f4835d150645948c3856d1bda28bc7368dcb074a0a6c08b52b9817a2962736c11321ae066a169c36106ba461c1f4853f05a610a42b6846504f10b4e3e582d3074a15b46f68daf145e0a6c15281169507461c1f4853f150639b41af800f07a644fa736ca8307d214fc1ed903d1a960bfc17e800f1dde1f2c4238e6d25713bbe164839c95070fa4163839d0a7e0b1c97280231dde352c977802b06ba0d841e784290f9623f45414eef87d23bbc1ed52e587d20e928c3c17102d6003c8c392e4a5df0bfc1f4833ea5cb0b1c1f483a5073a008c1e68eeea52b))) (q (q (ReplayFast.packedGroup 6 0x20c0d884772695077e042808303620c9418c831f00ca11dc0ef8ccf042a1c4c240848d21de468c9a5c40d0aed468e03280850106333c10a90ef26fa02140328083199e0854877807100fa468c34e86a90f4621ac9c58bfd180e3aa4535934b271e46dc2a191e720fe2f8a9a5c6a910d61a749bd91b723ce4d2c83f93818a163d328d1c08521de1c4c041807100fa4e1c9c0938517fa301c1fa8ea914d6479c44291a307760ee49c681310a164c32877c0850e26020c038807d13ca28dc3d787a5145e288c8778869270a0fd42b48d2923ce22145fe8c071d5229ac83f83b90a563d329c2d0ef010601c403e806520fa068c0158cc520f234249c68d631ae143be042808300ca10047d5907d034641746b88883022604c46038cc51cff29ac73f41df810a020c0d8832506320c7c032847703be1c4c1008481091a43bc4f28a370f561ebc5178a23270a100483e81a30226041c9745385810601c403e8869270a4e541fa8d2923ce22142958c0714d60ee29cac08300ca068c02b81e5272311ac2b65385810601949c2816507ea068a9c2c07100fa479c4429385118143be04282010e26020c032937d21de46dc9c886b3081a15bc13981a2a72301f403891e7010a1dfc389808327221e449c3874b0e9a4e044349393a10641fa9c8d1e70d3a1aa43d4888710d6230c9c2cbfd1d5241fc74150ef810602149be81c900e201f4032938521de4e1c34e86a910d64e2c6038a6b271f4e341fa85410add4e368f38151110e0eea9c5c9b326f14e1e3db874b0e9a21a44fd850319d6420c9c453858d6610342b781a308d6015c8b350ef810a020c038807d26f64e045fe8bfb1d52468c4418773267a4e143a487910e4e4e1c43490eea713020c038807d07260e2c06e91e707ea41f29c2c86b270a1d2c3c893879e9215dc83f91e707e94e169c285031e923f6a9c2c86b13de0e4c53080e927071d0465251a39ec2416482b874d10d2468a9c0c9ef119235c4435886924594df62008576a6f74dec9bcc3f51ef9468e28180fd0725077e042808303620c9418f807100fa019423b821703be06f40e091a30aee0fd4206840126fe1a74354888710d603f44618bfd1d520e4c1c684fd0ae2479c67b93791e3d4dee442852b0d3a1aa40a8886b26f9468e04280830362019423b821703be00ac0e081bd03920c9418c831f00e201f451b8a2f144628d4240848d26f6468c83e869d0d521dcc6b888670e8e2ff45fd8cb91a064cf46e1823f1c814dee0ee8f1f0efe10a411a84c304fe2c6c098816502ce4c2c6548d71180e29ac1dd834b080215b20efc085010606c40328477042e0c9418f807100fa077c0ed8d09001e02cc654937b085606fc3bf823304fe150c29f9381146e28bc51a8569110a12040d1819b16361aa406e810709d642cc4398e14a70315dc3da87b9081a10043a587490d3a220c435850313d203f470a88c0a6f7076c00781dd1e3e10a411893678efe09fa0efc083036211dc192831926ce077c215848d146a4dec9bfd3750f754dee51a86b30d3a1aa42b8850b19ee11ac44184290a6605442bb83bf080234544358bfb11854d9e04280830362019423b8217064a0c7c2278481146a4d9c9bd537d9186358c1df537b8aee15c41fa840d080233dc0e38f5f26f3221434e86a902a221ac6ed8d6311854d9e51a8425037e112c9bb85770ae24db44ac937907ea10044ec88690a061ed43dc87490d3a47ae07e89b31c2b420c1c941df810a06c40328477042e0c9418c831f03be109421181bf08960724041807100fa01940f2805726ce1d2c3a4871d1c2a1ee42bb85710d661a741fa84010a16219c4d9815123ce140c07e91eb180d385651b8a23234638529b3d32926ce4db451b8a352346068c0cd869d0d5203743b98d710e8e219c5fe8bfb19724cf46e151a387ea10048f388850a5621a48d1907ea6db15dc2b8855507e94d9e51787b50e4e26920efc085010606c4032847726ce1d3499b932903be28bc12b87bb032e15da994c77d14461ed20efc08500ca01f40388083063e06c49b38477042e4cdc3a6936d13d24ca40ef8e6f04ad4ca6994842904ae017402b84c301ba046408b8b1b10ce32a46758bfd1d520e341a3834b07ea14cc1ed536d81061acc2068a3720fa093c3dd536788ee071c10b51a3a3460ee299ec6ef0b46242459441b1864a0c6423b8479092612140d8933d010a0194389821701060854038807d26ee4db422581c126f24d9c14381db0466003a9bcca271d3d4d9e9b384fb26ee280c389874710ce23245fe8c071a0629ac143899b0efe076c684800f04fe02cc2858ca9163625942688a1b0aa21ee41dc88870d394dde38986b314624d849bac71d0f714db604280650e26085c0e3802b01060854038807d26ce4db434e82870e261dfc0ee842909862c6c65480e70bfa4dc49b9ca27230d4dc6501874710ce232431a936f971230129b6d3670e260674098936b1406219c4648c0714d60a1c3bf8d5302ca1ee44438a1b26c60efa9b5ca2726d31d2c79153678e261aa414393658e9248529b1c51d0a3605929adca270eaa3c8a99ec085010611dc0d8806509261c4c10a8217037e06f499b874d26c24d6c192831f267a4d7a99bc22d045e4cda99ec0dd0232045c99e886b17fa3aa42af8392a6c31acc51887baa6bf1d3412b535b93ca) (ReplayFast.packedGroup 6 0x41f61fa89e500ca21d4877869302d241f40cd50efa72e220c50b507d831603741fa886b11922ff4754838d068e0a2481e497f83be020c0d8806512fe0fd4743d07d034605946628289022125fe0ef8085010606c44bf840120ba41f4144811692ff39fc4f281df010a020c0d8832506320c7c038807d00ca11dc4bf8a17143a21a4240848d1192479c5fe8c071d5229ac9d1907f0232067409883bb110e41e40de8e6292ff39fc4f281df010606c4192831900e201f40328885118e2ff46038bfb1d5229ac6278e8708a243bc514848d23ce0ee41dd8521026210840ce8b3901ba141c4bf50ef80fa01c4041831903be39fc4f28885064a231c6038a6b17f6313c2288e8717fa340c754831f10d228e4877842d27420e2c1c9873b273d43be0d8831f010a126c9c48b2f09da2c52228c45108aa376c1dc8d1f27522732743c1df1cfe27941928885118e2fec6278c0714d62ff475481b106320c7c041807100fa021403290ef1452120424691e70772142c74350ef918e2ff46818ea900ca1cfc4348503272e266c99990fd071613448b04e87910a27945148481091a479c97d83b920fe0eec295852110b221ac0988d85033a30fc3e1908712d6241c0ed89c50ebe0a0273fc1df010606c4192831900e201f423b90ef0aee0fd42008e7f1d0e1cfc39c910313ea2214463939317f60d2c1a4834d189e32a46918c3d173e25ac3b189c508aa244c1218241210a21946585103836211dc0ef939b1cfd3a1e9c591031cfe020c0d884771d0e15dc1fa90ef03be0214192831f00ca49dc93a88850ae2100467b853d276a067406e93ab10d228042818e15119149d693b938b21de077c0d8832508ee49d446389f514024eb29dac16720f2058c9d9c1c122cd49d6041938b03be0194042807d00e20c640d88e8708ee15dc1fa8e7f2206100493a834b069245829d6c571275733dc47c91b4a2c3001c5468ca9180e29ac8b08b1b08a20efc1448154a2c32ff455e842b086210b48b0939d8512059a8b0c19d01ba421c123821905123c7c8b05277a20639fc04181b108ee15dc20083f521de077c1928319063e01c403e84810e02123450391e725f649dc9c9c8c724eb301c535927507714bee432939325f549de43d8881110a479c503909313ba32a46d980e509d60e245818bcf0f3a0a243af81670a8649da9c5d0ef03be020c0d884770aee100403e8071063e0fd473f873d06320c94999888527354cce07e886b11862ff45ff8ea919720e341c9863906960d3427e857d0b9e32a48f393331961440e73f8083036211dc2bb840107ea43bc0ef832506320c7c038807d110e440c435873d01fa3fe44d984fd17fa2ffc7548cb9071a3e0c8f385a5266711543fd5103a206142c0d8808308ee15dc1fa90ef110e0c940ef8e7f06324ccc09883bf1a2a2fec9c588c6a66706c423b8e870aee020c877807d00e20c7c19281df080239fc9cb808500ca067408a908726664e5614481daa66711dc66781c7089646d28f5c42308d63782881c1b108ee15c27fcc86b23d539fe04181b108ee3a1c2bb840107ea43bc0ef8085064a0c640328ff90232067488181311cfe221c4638c0714d649d41df4e7f82620464821907902c606f46679167273a11cc235886911924ccc60388851cfd3fe604181b108ee3a1c2bb840107ea43bc0ef8085064a0c6418f807100fa01944358571272a3fe4500873b19d62ff45ff8ea91972340c9d093a308aa4eac06e838d0c720d2c1a6857d0b9e32a465890930ff54e5628588871366301c53583bf026205440ce8f1f234339bc0ed8e669ff306c423b8085010643bc743857708020fd42b8850b10d6077c18f807100fa01947fc8ccf1cce06f467b8f1f20f227d4442876b033a33ac06e8bfd17f63aa46278393071a2734216845523cd3fe623587532342085c12a84d908523fe438b88f8a3431d4c0df842909b6269a743c083036211dc74383f50aed3a1e9ca8477010606c40428e8726fa43bc0ef83250632468434985710aee11ac0cb93ab275a10a426c93b18ea6095a9d7c5f901b54eb63a99022a757142c43581df010a020c0d88319063e01c403e8a010e7633ac5fe8c0717f63aa46818a6b189e4e849d18455274e22146ed89cd07724ea605d876b000e2a340aa53a799ee4e960df8f8f20454e8e8f3838b071a13b40748ca2a74310cc216899ea3434df435a88870232440c9bd8c0714d646842b8539f869635da8d0c50b077e05440ed91a0a73b1d6c2b88257204611ac26c8428a20727d4500875b22054e6e14493998a8615c29cbc73f10d2280428188c917fa2fec7548d03189e0e4c1c5899f13360394219884109a232a461e8af716360d6c2288455110e347c4b6539588ee020c0d8937d03be43bc192831900e201f49ca91b70ae2150c4fa9386a72b0a240ef538b93ea0a242a14e87a1de077c042808303620c9418c807100fa019423b8ccf042a1b9c2bb83f5080215c49c589f5140e280467b88f91d0d4e3e31c8df90bb94e2e285937b180e2fec6028a6b189e2f3c9c381bf19ee3c7c442876b077e0ee43ce89cb017605441a4834d19521a4c61e873b12d54e1e9bd93850856142c6038bfb14d6313c1448543110a0efc1dc80bb23ce001c22a8a8d139a1d9c0aa538585123c7a9bdc8c9118e21ac4438692a3470efc6b188c6a1df)) (q (ReplayFast.packedGroup 6 0x4d5c3e091ff13e222ec516873b081a1fc43ce8bc91a062f1c62789b5203e3f144398117074a0e84715869f112a3bb423383d1092e33d4690501f9c6e47fc4da802126ae1f044f888bb145a1cec20687f10f3a2f246818bcb1cba32e480f91f30d3e392c42d888b107618d40b480dd034147ce4448e4aa03f21d42068021132a2524439811711ae234434f8829112a119a71bc1cd1756142c010840d0f824d5c8ff89f1117628b439d87f10f3a2f2c72e8bc7189e077c4e689c910ea20e44b28e370f86361480f81cd23fe22ec51687c1004210349ab89f10e761fc43ce8bc7189e2eac28589c912ca077c4e688391796397443a8e370f8636142b38bc91a06123424793a1193e308c439869f112a43ba71bc8e1127e207471b41cd91762eac2b3850b004210343e0935723fe27c4516873b0fe21e745e58e5d178e313c0ef844f0836107c48589cd051e308c468869f112a14cc21481bf039a120464f8fd922cd073662789c9139a20e44a18cbd11c647cc0e6933c97570a3c5d5538d8af6493a5d4c96310b62ea29c4d37b0f86258c5d4c5fb11122ea2715c1a50342013c0138e2aa70f068c0d080911cdd464e7098e6f0122058c0d14fdf9116353a5d5c40d00424d5c3e081df23fe27c445d8a2d0e761fc43ce8bc91a0615b423b8bcb1cba32e45e78c2311a21a7c7ef8daf096e472c26188291212242c64e8949141e2dc44728d8508421f0c9bd8b39111218d48ac8bab06fa14127efd1931979308e4f8873b0f3a2f1c6278bcd14ce2e4c5e48cb9270a04c49958fdf034a3f940328c9f014e22544148c230afa17927efc1310e7627c406e8e6f022e00e40b088731f0614ac44a86350c72347c33185fb12123f7a9c2c1a1020a3f9a995c15d20f2044487547f18e0a1fc28accdd3133645644cf48bb881a22ec6f64fed93e22f245e38d03189e267c72589cc9177142c8ff9357081a15dc23088bb270a10a42998fed10ea22549c34fed881a15dc7f6828f096d3fb6206857708ee00849ab932b23fe1f047f6938927161fc638080a711a206943f881a2a71727c43ce8e5f178e2f2c6278e5d1a9e238c4a4538990521ac29c2c40d0aee0a3c25648bb88c2398420684290a66136c4d189010f8e1f146ac88d511761a7a995c7330e76269c2bb89ab1bda136c22284611b5e130465051ff881a28841478d9898472e4c5338fef17191f06206876b0ed24cac510938683bf0a3c9ab840d0f82241c0ef47c1851e10340ef828f26ae10343e08701014e23440d181a505121fc638088d11cde016c73947c1a6ae27c401087c1178e308c3f8882b8e761e723f8c40d145a15dc9c291fe8f834d5c4f8828f189e1f045169379112247da3e0d35713e2008439d879d189e4d5c4f8828f081a2f345e58a671cba1f0434f882b139a1fa444887f102d2068c03285e3014d20ae34f840d0a1614ac0b488a71fca0f840658fe68f83313c6bf89f1111e273429485230f8224fc71e85af1652099433147c18f821ef440988111056327c46886630262068a9c3c69f11b14e1640886b0a6f721b442d87c2a6af1034519828f235d3cde4b08f36a66712ec2b74e87881a3a1a97dc1511e5949d62918b1aa1db100c743c69f21d939fe3599104864b100c0efca211b3106c623b8065010a01f40388083063e06c40ef8e7f13ca0c940108a2d081a2884519873b09021c04246897f0f3a2f245e68bc71d5232e46818b93189e49d4743869f24ee43bc2b682890a7d49de439927709da36cc69185fd01d218d293bc87326ad3a1e04180651d0d49d60108faf20fa458634f8faaa0fb22549518db31a4605242fe86609f5f21cc9d1497f8ed61d9c34f845182ce068a192ce7f13ca077c0d8832506320c7c041807100fa25fc83e8faf08024dec5fe8c0717f63aa46818a6b189e114450b8a1d10d2120424693a323ce1a4c1c58887271a13b41dc84c58a5e10845a0445193ca221422884c5091a479c1dc83bb0a4236cc6918149016a49d434944c593ca22142288a2922c221a493b838b07720eec21684c5016a328a93bd1e706964e84522873f0e7634aa7d7c47700ca02140418319064a06c473f89e520fa3ebc0cd856d0262142c8d18885110e33dc29e93b49f5f41f473f81df010a020c0d88325063201c4032847701ba15b493b811b022e044c08391eb001e3ebc373939504293ebe39e856d0a1627949c292fb1192301c6028a6b179e0a243ce85430ec622141df83b901762e247d752fb884a15b428589e510ce285c4428555118e076c6038ccf14d6111c1dc8347073949de06e907d12fe39fc4f281df03620c9418c831f010601c403e937b17fa301c5fd8ea914d6313c8b08481091a4e1c8f3811924eb21ac1c6516193ca28a450e8869110a11441c68393085a479a83ec083036211dc1fa914d08ee01940428083036201f4038831f064a077c73f897f20fa0a248775103998a05849d950ef87ea045c877507d87ea2794032847720fa440c35a886b02d223240cd8bfd17f6301406e8e6f1d52313c5e7838d22460d1c2b6850b0a8214e4299876b0852399c0df805d042e0f7c3738875115a1e744e589cd0f9a1cec39a884118ba28a2881c3f5023243be0cd8d43198a05840de8ccf2722459a83ec9e520fa231c5fe8ea921de1a4c9cb828905a543be1fa886b01fa0e4c281828907c5) (q (ReplayFast.packedGroup 6 0x1a5c69090c70d2e34846ac9405146e4ed467282a51f7d339634b8d211ab2501451b93b525da226467293ff05ae3eac3c4897b860e25ec00785bf03b605cc6b794078e5a09ea4bdc16d0c2e25ea339c7891d7e17d40b6867312f708cc398827f0a6a25eaa02cd21280a1a5c7298fab0e220a7496b4ebf801e2a8c75f54059a421a5c14c82a32325500e83c94019b42068a9ffc6971a4235645198e5314614ff61a38ed8a7f7185c79253f782da395a962d2c504fd34862018405055234829f4c1fd04a134862018d21080a0a74388869725af1dec9f250f58aea1ee2690c4030546101246bc9090dba273216bc2d71a4243d446b829f0225235e16b90f51a421a5c46b829f080943d616b8d2100123bc487a81bd276a47ce1148250a1eb34849da91f291af43d446b52bf87fe3baa8f9c6970b2e0a94690467b8cf619fc8f9514f80123bc43a992c28c2b13c48a742d7a7d21a5c9fb859705ae18540158a70a3e709ec235827e97e311ac0f14a718ea63a0a30ac69727d24fdc2cb82d70ea64afc34b8d2127d24fdc1528597801202747378d5285af0b5c69093f727d20a940de85970d2e0a94114871505523e8c510875d04a90b5e6908a711a420b5c37382a50b2d17b65cf8b570b1d165e9f493f70bda16f40058697154606f42cb42d7a7d24fdc69085ed0b7a002c34b82a5154606f416b85978bee4acc0178615081f09a412842d79a424fa48f982a5037a4fdc207871504520b5c2cb48d39e9a081c2b845978d2e234c51085e704a90b5e9fb8d210042398c8f9878927d217b42d08875114605fc33f8597081e00445f887e505ae3c7c8c54bf18f9a103c07a88730e76237c114827b04fe07242858f1f085623ec5e892d7027604d45f851f39a4217b42de800b0012028c8f988a702fe0b3c90e93fb081547ce34b8d2127d200248f98e6f27f6235a8f9c6971a424fdc9fc91f327f70aa420453f9881635a29fbd3b51a414fd65d08c3ca7e743f47a982228c2b1a5c2cb817f0f961e2430a8686a7d34fa404e8d210d2e0a849f85027855e409a9f8c1af081a11429f4c29f1a41398e4f289eb1cc5348634b800b1a4205fc2cb8f030bda19fc00493e9013a06740d18e6f053210329f4c697001634840bf859727d23c0a9f2c74d0f653c0e55187110bed348634b93e51e06348434b800b00124fc455185f7006600bc674829d27d546c68d88606a7e30a8c78153eb8e9a40e29f3c2230b1e2d5455a4f039a421a5c2f685bd001202742fb859700661f2c30a877b1ac21ee46748a370c2a0a346b04d218e2217b42f586970012234c51b8f0305320a3473781671a413c0e34b88d30e220a8c51b45ed8d2e17b49f38f030e221dec9f586810c2a1f2c9f285970be20a8c04e53eb9e061a5c2f6871102fe165c2f8809d27d30a8c51b829720a93c0e34b8f0302fe165c2f880a1054a02729a0ca2526813c0e34b93e927d63c0a9f6c033004a17c29f4c69727d217c415280a0a7d31a5c9f7868127ce165c30a87caa7cf4fb434b93e90be2227c9f3802f00664fc43c486810e3e1cb414f8252a7e34ed49f353eda7ce4fb49f7d3b50f114fb634b889f27ce1a249f5d3b502cd4f9e34b889f0bda1c443bd868927ca4f9c1468166a7cf1c4434b889f27cd4fa644f86970142027415293e785464f9651b88d2a7c71cf472c53e193ca234a2f6c5f5005217b29efce5d16914f761718328a7b71cbc4d34839907225aa9ecc0091cde40aa9ebc6e90d7d39960de80091cde39929eace6f03394f4e37a86e923b233cc3ea8b77182d4f462bd857d13c14f3e27d93cd822e0e829e5ce0321cd4f260388ff4a78f196c33080470b714f1647a922115b230229e1c5bf1e054ab605385bf19d239bc95653c1a0f206729dfcba1277b30f44b653bb9bba32b447953b981ba06729dbcb1b23ca32a407d8392a2c310148b04eed9dda33d29dac29527254ece27a8b1aa75b13d465153ab81c632a29d4c8e512913f1e70086390c6a15ec2bf8d4f10763f1a9d1c1bf1e014e7e38b80aaa73714e42b653579bda15dc23093569a5f02fc2678d2ea72f0ad4438838c9c6f21d444a8e36a72b1d4c4d55393852606ba93ac52924e94e462d085f28e1b2c84386519f9a46467a9c6c56f0a6614e47608428a6af135c2aa52e98afe17928ffc447038d47ce34b88d68fc71f8c2cf514b88e222e2798cf31003542ae31a838f203f030c8554fc591462352218c43111b9398e4518e378d2e234a611c40922952eae2208445073a0e944d180cb1ded06be14481ae92671f8448046b1881a1ac245dc151077d1fc6439850322b11f0610c8f368933103437387050e02029c46883d1834a07c60d181df842e0854063802b25d107364858e3c835f4d5c8ff89f10f82077c2068021117628b439d87f10f3a2f245e38bcb189e39745d5850b0ace07341e889cb12ca258c0f890ff0932234440e88291a9e1f0c2bd8d85249e069c0d78c9f1cc51266010840d0f824d5c8ff88bb145a1fc40ef849883e3073445d8a2d23fe008420687c126ae27c439d87f10f3a2f1c6278bab0a160f4471b8909179a299c5e481df126607c424cc28f184507c64e5896312ca0084468849923b23614233857b0f8636c40f8924e8933340c218842d1ba64e346a7446792ca476458a857b165e17940d8849887a338dc5d5850b0042) (ReplayFast.packedGroup 6 0xa2c884946d28d61d7c148852b28de231c4118827146a12ec68c8905139a316c54e818701da0fec2bb546fa8d61d7c8848003110a14ac09f8bfd180e2fec54e8a6b189e061c1de83bf1396273407780ed0032005ca30884109a21174322835915e610844ae881910c223b43ee546d8dce1c4ca388710a8d74424142828b0526221409f946b28da51bc373871328e3208c4638c0717fe2a746c5818700324262a37c13f110a0a4c142910928d60a2ca369469052214ac3d987b5145e28d441188c7180e2fec5ff8a9d189e362c0c380ef0032005c3479099188a1dcc37d8d4ea8d351a43ac546d93ca27bc4f4871328d951ae142828b05261c44a3589e513d251b63ac87b4a8d70a4c145871122120a441428885027e1f3c3dc87b3145e51a63ab886701de519e46294659c86061a3e7d10900020a4c442852b027e1a8434a80ef0ee62c4c0c38b070bf62a4c54d8d15189e30141df89cd118e2314a3086df0f9e368a884c291050a0a2c0008293110a14ac09f8065030a01d403b8015096e1c4410a946528ce1a5488494690f6a1ccc3ac886713d24dbe462936f0c7151a63b989e5145e28d443388c517fa2fec65c8d7f189e18e495489cd0e82373a884c13f05260a2c1428291030a005403b871100ca01d425b821528ca519c00887a70aee0fec88489ef1d3e346478292f70681442609f829300060a2c142829100ca01d403b801528ca12dc3888215030a519c3d3857707f621ac34a877303920004442852b118a301c5fd8ac114d635fc6278267077e394495489cd0442518436f9108a8cf0724442852b26fe27945178a3510ce23145fe8c0717f632e45608a6b189e18e41de87330e821ecc3af8267139a242469754658e2212dc10a87570d421ecc39485f528c7017c74a82568dc71b8c0eb54618fda1fdc46389cd28bf313c5fd52a5972a198a84ac90513c521363e3884c8c8b0374142875b212a4a943225095a12a0a143ad80dd28be1f7c4be8258a8bf0a143ad945f1351425684a82850eb6455606e8256a12b0a143ad9461135203748aa872d0c8a42540198258a8c30a143ad828528bf0374a2e515581ba0a448aa8932a8bb1cbc12b545b8b4e16948cd54598af21912a2bd0a30851513e441944e8d231a8450d87490d2151565228a770115514e32386430b2a184400754518a1e14546d9544f8ee63b32a26c8231f211d163a28ba0a897120c2478b1aa893169c6fe544790c239046248d0d102e27ec45f54458f8625946c24d7b91c635eaa21c76f0b4637f2a20c2c9120550fe1de83bf06b22bcc4ae82f1149950f64e6943b98ae50e668688c49c3743ec70d543795ea36caa1acadb05ed50ce4fd88231b25503e16f833a92671d54517940f126530066008c48a8632e84a17cc1f123550b635085f4a857215443b88c0a8532fe45cf542795d239741979221128150963bd87b2a84717842f194218d861642830c70f0d4228d4830541f87d20d742a6541d966a39245669400a8231d243da4edd904a38f44a049339266504476e541b9c862322a0cc7490f65505e4a088e30e1150561fd83a0907b0edc1df883d06b1504e0108885110e288c82b54118eaa28bc4d589a709be10a422488fd074a0fa477b800b01b2190c322859d0d41503e4d589a71dba3bdc00580d90c86191435087df0b393b765178755134e26ac1d083a31dba0feaa06c4ef0a022c6a499c4231e020fa42138755145e40cc1d289331355502e27384f3163550263f5804114a95016780856ca433215490c5017a14a405a862ca3918c520c641890c4a8030cbc195842f05854fee40d886111914fbe0a0813f1165255647b8954a6632b4c6d94db98ff2012c6dc531f8042208c5cf8ba116ae348c60f85910b5a1f5c640460b8d1a182c34352e787f63502954c8830ee6198a46ec6cf003a2372926c49309221c4a923c8652499474e5908bb50e1546063c287b4a25716948954be9822a1a945f450c78db61fbc4f04fc380ca178c6d04f7b93fa1bac3ce4e6384d64c1a6abcc2b1892474c49f4ce592ca13b49988f5497e3487402e833e937f12bc47d8f7a8d4f339416b8021053e2264149869705ae40841838ce5053e0a941548bf11cc60084439873b1f4603d43c4822904f609fc3438d6f0392076c0ee850b0aca150c78f887502fe227c2d0800f117210ac0df87cd0166355c373871517a21a9c03a8069030629644df8f5191c61afa353c73b01ea1a9c7a84d5790ea1cec152829301ea346410b8bd100ca1a9c97381868d4f1cec07a813b1f861a9a5f8c2d720421d4c3c4822904fe25ee12a81bf1e3d226630b872d0e3e04a412b467792da355c9f945e795022fc49fb4307860e0b5c9da90210d2e229c78882d70b7e003c45393b50d2e4fbc9fd430785ae4ed481086970cee003418390c7081a0a9c15080a727a90c1e16b93b5204219dc0068697053e0a9415485e71466288406683072049179e9da8697248e4ed433b88cd054a179c154915e8ce7136c39845e78d2e0b5c9da8789119a22644518ce512f6394c14f8a330bce4fdc54086730ace460451ec1fd263d25ee34b8715147a25ea75ec73b10e618e233bd3b505ae1a5c00785bf280a2334a008ebd280a1cb433b93b505ae003c15292a8a80b1a5c16b93c3001d4ffe0538450a5db39bc0d050c78346464c14d80a699cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c38882850eae1ecc148949b011628d4a4a8729028252842d092a91afe2fec84e84b728c60852a50ca37255d527e3fc804b1b4508ae1158250a93b0fa42b6549b85260a1414587111a5e0504148874d2652022c551822d015601948aa8e8b037e08247808571030e28dc51a8a9b180a4272a4cc9e5146e220c46254978e9a4ca2a4ac7111a5d524e31986350d92163aa48c963138d3b363b988890bf63b32a29c8210afa0ad44388ba30c72524c1c952af87ee290c6ac4a49856615fc52450358d9a163a752d2af0c0d1f8e2bf857b1e5a2e8481a46138d363a9216dc48b05720cc2045d4530fc6022c010852b027e0a4c1458285052228dca4787731f96100c9ab857707420e74256811d05b6184c46a4fcb912a020c07a818716262c1c54a8a93152e2a742fe85fb0b4e168c2d28ea9197234546bf8ccb1ca2376c8f29491104221c47e58c751746524e39988df132226aaa48cf2d171a1f0c52481b31b094a969528b0ea91f1a6c7b15035911640d2a46c3bf1116181a41acb7d17421d0c2bd86390c6220d430354618afa21c43194be7857a10ec5f3545381160a4c1458291201328dc20490088fdb1fb43fc85e0a82f00c419d541599522bda63bc77b18ed38be5218e2ea5f31d1c439899a8fe31d1c3f8510989fa0e4a3f1c2850fc541be36686c3127d1f8e14987e29c5f28dc2048d588fc7022c521828b05221c4451b8f5e830b1d34906408b830a0a44145910913de0a4c442808b1c5e1a5435087e3118a4274433886b07f628bc8044e2f81160a4c14581850e220a44142910913de221432287e3118a514c3ac88670ead1f8e442852b027e301c5fd8a6b1afe0efc02592a88c8b1c4496b408b85260a2c0c2871105220a1488489ef110a14ac09f808b016619144638bfd180e2fec65c8a6b1afe0ef406180b7289e1a54a4394250e661d5c3e7c8670c6919165518711104a12dc8d382150012017c02e92410be60d043f186a081170614145910913de1f3c442852b027e32a45228a771c5e0efc8d18b0f1a2a202c412881715362fec0458cb1030e2314837885710aa1912717c7cf19520a44145910913de2214295813f05be5054a0b8825102e513465883fb069a38bc97c54178f9e505452c8bb916ce06141488285051644244f78293110a14ac09f88c717fa301c5fd8bff1a1a340c5608a6b1afe313c72e83bd290216e4954948728c2242c2299417291151862958885221227bca4087cf28c244b2a40c9090ee22732a30c7cf000e2a9c5268ab514b22d9c6918ca905260a2c0c2871105220a1488489ef110a14ac09f81d70b724aa434a948728c24a8ca3bc22104cd518657b89ef0ebe1ecc5cf87330eae238c43389951aae210426886c3196230dc1ac541585260a2c0c28711050a44244f788850a565204697c69525ad0616148828b221227bc3e788850a5604fc41191a3118e2ff46038bff197229ac6c58e5d077a34bca0a818500d6020ca4694771a46523c89694610ee22e7c66586fb0bb9523e229948917ee1bec5cf5477896e019416f834b28ed523641189ef0ff2173c2e99489225a0bdc061835714b618cc43187c2a913242c2298946a82b34bc295813f110a44244f78823118e301c53583bd17fe362c5fd8c4f1afe2a748d182910f9e061c07180f5282a32a452c8b6729121fe4a468cb10afa426437d86d50d7d52364f788431082513c4e389090b75522652c89ef1046231c5ff8d8b0bc2178c2bd946b8dde1afaa0ac0dd110a27bc41188c7180e29ac1de834723460b8ca0a4d2f8a5604fc442910913de208c4638c0714d60ef45fd8d7f153a0a143e782932912061c69792a90b4e51aa697c52b110a27bc41188c7180e29ac1de80b70eae2ffc6c58bfb189e2b048d1868f291a2734a30890b1212523c6dc80490bc6099c37d8d2ea91f02dc0818349069a520c896548d8ebe1dc43d98db929171b9c2f1548985260a143ab852b027e221488489ef1046231c6038a6b077a0d1c5ff8e5d17f635fc8d182910f9e01ac041948b28d61a3c82c948906960d241a68ca91962241ca3082ef0ebe1dc471e87b30dce24faa35d44f018651aaa45c08300d614ac09f8885221227bc41188c7180e29ac1de8bff1cba2fec6bf91a305220a143e782930f7e522ca2780c3214d522e3de83470d1e41644709489069644b44858453128152261fd8f08a90f28bc82a5485902e2194460548385c60b847248ca91a4636cc57b848d06b247bc4328ae917fe2302a40c77328c151fe4b589c6a8fb512c65882ef0fee2c6c4728940a8f71d5451789aaa8f31fdc4a3510985164422a3bc3fb068551d63478790a8e72e6ca1a546f8d5a178c5cd8b5f0b7544261429108a8d7210c853510985261d3488454698afa18ba884c2930e2651a414991090e2606fc1488a35097634642b8846d11721f144818e9ea8d3096412a80c904260a4425d510985264422946c759134d44263ac8713144e4a343da47cf85260a14a3587cf13ca27a43ac928c8f9f51ac3af910905220a1414582930a5604fca3787cf110a51b40019469241a28bc51a945317fa301c5fd8a9d14d6313c0c383bd077e272c4e692a301da006400b94611082392c1ac8af312ba218440b87dca8a7483451a8a2f118e2314859882510ce048c25b80ab2482514ca38c05f042951be09f88850526) (ReplayFast.packedGroup 6 0x4fc04582850606318c51b8c89146a208c6d589e5145e21a44648c0715820a2c25b81410ee64e8c03286830a163c040df8e6704aa072410c82668d070fbc2b6460f85220a4c09f808b050a0c0c6d583ef051612dc06e80f50eae408ca0244ad8eae1a3c96b86e7213218242bc863e860736ac6448083027e022c148828505160a4c1818423095a06fc30787130d0620a43a68f7d20463a2c1fb80dd2746415c09480090046459a307c28b050a0c0c0df8291095a108c12d43dd8d1e1eca181c291027e022c78083dd0ae21a0c6d58c89052628dc517886918162fec6278c07153a2ff465c8bff146a3f744f28083050a0a2c181825704aa03740d381bd030e050412e81330272097c3bd92d70d1e292444c8fc714b21cc43a089611f3a1afa181c22d060606f41098258860708bc214822d266e003c10a860f0606013c98046839b560a446448293146e28bc4348c0b17fe362c6038a9d146a208c7ee80830dce1e943d791f10bc615e42d086830e5a39ac0c380dd01ea18fa735c131028235ba341cc8905220a4c51b8dab145e21a46058bff1b1628d441180830dce178c2d087af0f4a0a2c6038a9d1fba0a1412b825501ba06f40c3813102821a0c44c8d6e87bb0a44142828b052636bc1ee822f1f2d0f76148828b097636ac644808305260f7406e8e6b146e28bc434902d1816097ca324e6b81ba32244148083027e022c148828b1efa0fdc735930327470504a328d70a6070a4c914c77b0f6940b609f8291051612ec4f78c89105211dc6d5808310d223246038bfb17fe2a745778c4f1cba061c1988c9d04ba04cc09c82b50566353c654887d10ee32c2735c13f13de32244148dab01060a1414987330eae1d646308e6a87bb3224148828b097620a409f808b1e0236ac041828505260f747be83f713de40b439987570eb2318407a8e6b91922ff46038bfb19722a746278e6aa05b04fc148828b0976022c1428f0107ba3df41fb89ef191220a46d784c3094211dc6d58083052640b412c90670f6a06f4007875f0ef600e40a088831ae2301c5fd8bff134e2a745778c4f1cba061c1988c9d01c20ad491443dd99120a4414584bb105236bc26184a108ee36ac041813f01160a1414989e5146e28bc2b588691816301c5fd8bff153a2bbc6278e5d065e0cc464e82df056a3f7412b825920ce13740de800f07ba0f6c01c8875026205d40c3877301c248a6a528d4e9fbb36ac1488c89052628dc517886918162fec6278c07153a2ff465c8083027e0a14399875701ea39ae0c3825d04be3f1a6d5c28505261d341488293027e022c145904f145e28dc1428fdd10ce0fa46448e8f01ba042c77892290ace3c040df930314a20bf47358daaa6070a141458291027e022c747810b052632248278a2f146e3f7443380dd24523c040df82550e5a159c10987af0f4a1b9c51a88230106302c6038bff153a362c0c385e3026205042d08d6ea453413c51a8a3710460fa42b68477096e36bc041835d1816301c54e8aef030e0cbc09882df07b53a3e1f48e8e9fbb0fa43ab81231d1f095c8118f01198715b46d784dd074104fe6448291050a0a2c1498a2327461d343db813f19860c9435c81232046096467b820d0ae1330e148829314460a2c6cc813f02820a149d1874d0f6e1c4c3738c891d1e1ae407a83f71846020c4148187152a2a4c54b8a9d1d5232e468a8ae91b16514c80d928f279247c42f1857b0b4644ac35f8ccb111a330c6c24e8f85260a4451182850e9a00846da8c8905260a2c9d1871310460a44511813f02820a143a686e710d227ec4648c0717fe2a745358e5d1d1e061ca0d80dd1fba15c2747c9fb010601ac03b8c63096e221c2b8850b19ee0efc1de842b06960d348f38ca908a60bbc914413f85164e8c149829114460a143a687b70d364c0c631813f20ae412407a87131912208c9f78c07153a061c03284b70ae233dc29e81bf20463a2c7479166a7df4fbca275303850a0a441498a2305164e8c3a687b70d36415c9f78c890e26208c981944f919227ec6da53ef90ce36d2981c2930522288c145828527461d343db869b1912020c38988230efa1b9c6038bff153a362c2f185a128364c0c9f7818722aa08bc4975303a60626c2a0dc293050a0a2c3a682910a8233dc09f902301ba061a981c72f0e564554981868aa7470a441498285292d483e4fd88c89d9b506c0c34c8985223224149828b050a1c44a4b4c89a9360a44142828b0526022ca509463274641548278141110652a423b8daf0976130c4f78825213a2ff46038bfb1d522a745778d7f189e513c9548c890d42483a644c7730282022c07a94ab1d9a17f429694a700d232a461e8af712d60d6c4e29397191152a6149829101160a14145949b28c64e8c3888217037e3c042b854638e22528a9d1d46305260a4404594a105160a14a4d8a35292a220c3b98141145e27943888825213a2ff46038bfb17fe3aa454e8aef1afe313c72e944f1d9a4aa42fe94a7295252aca56806900960cbc23b821727465272a56c00719522d7c65885b911c2242436a893ea95703bc03a8186a953220c3b989070b5e273428585290a46527423b8edca94f03d40c38ddd00ea01a40038ca916be49d4a4089cd120e16e2a31c2930d420a2c388949b28c617d2a52c52923c9528e1f784b718ce5012a31c2930d42)) (q (ReplayFast.packedGroup 6 0x219c3a388c917fa2af4a508246900f28bc2b847cf885e2f9a334d4a905990b3e39187b2859b020404194bd1a5a0b3404080650cd2085a166d4bd059a52dc16785750102020c0328713104652cc0ee81db040e10a49a9829d1b7627eca5f8885118e2ff47548cb91a0653043d787cf0d021714403834306820fec15780f10a0621a41c947cf8bf2182407987470f9d53064fd82cd010601ac03b9057208a03cc3a388670a0643f47fd899f072632a421d8ad5058152fe511897913bd52f62ba808100ca1d34a5e94bf1f2e40c2a5fc20104a952f603280810aea52f47ca81ff0cd152f613d92b3204152dea5b80810d3615d49f28f95041a19a2a5dc48923cd52e65c58b87169e31242b1847d22b152de0408083053a52c651b84b71e3e3856204856e9a5b0a7425b46698aea020403286690e9a40c40de81dd03b6003c339c673085119a62ba86690e9634b43da829d145d34b604085751a5919a604085750cd234b610094b28cd3019404081a7059e0b342ba808300d601dc10a81dd03b610a40e380310cd21ecc38f868125c61712334c4c30aea1a3c34d874701e6219c70a827f0cd252c439087ad136227a44428ec917fa2af4754829d208a140c87e8d2d048d52c6347869b10ce1d1c3da89e50e6225844bc88851d922ff4681899b09f652862818e8387f615b2167c0650102020c74194b129420b342ba82cf043208d4391872d085207746678215034e071c3898033006200ac33394b50e8e03cc0f394b70c924d4c14054b78f2221d414e8a37215a208c46388b717fa212c55e83a30a06091aa5ac68f0c7d0b3e032808101063a0ca588575059e52ce70b9353853a3c7a816c0f30e910b3e032808101063a0ca5882cf042e071c041808100ca085c01881db03ba0b343339027861e0d0270ac29d0a69199e4008340859f01940408e8303b62fc40ee8429010652c4a5082cd0aea1c4c33387490e3e1c843d487ab03ce35bc810827312563854187902702fe0b3c1a05027a05a22da70ac0f310ea020c0328801113e0d044118867055e0b1c46385031c292fc63ff85c48ccf020438981dd0852076c03280831d0652c4a5082cd0aea19cc00790270e62199c33c879126a609fc29a8a3b02fe227c46682cf17e1409e04085750e2621d4166808300ca211c26d897904fe279c3248791053a28dc2b68823116e0fec463880101e2140c4348bfd204e0d02339c16d0c2e19cc13f54b18aea1d34114903103ba076c2148f95040208a42ba8783234e199c33993f6a063333c540827b037a40c2a50c0811d0615d43a594a103ba076c2148dbb053a40941138f950056003c06694af92ee1cc26ddca2f1b75529e3e288b6a94302040328e83199e5284a5794a7204152bea50857504f652a614e8228a94315d478f90590c920a02741c0830102129425b84292942408474194a7853a06f2a50c575010244e40ff8081010612dc741ce83053a3e52741c29d044d0b362ba808102ee0b346cf828104fe077411a8428859b05dc2ba80810106019425882cd1cce0a0414e853e859b020404184b102ee15d403281db1d0652a438982cd001e0b2ca50868b10ea229c459882313de529c5fe88c6a94f15d40bb808100ca020c0ed8e83295212c4166800f05960f5c8c594a11ade1a3c34588a704fe1cbc3d787a9115a080465c94a701e604ac43580370af21f7c31c874713490b360408065010615d40ed8e83295208042588177046609fc29f83d7059a22b434387a9053a09521ebd4a107ae1a2aa54c4b102ee085c8b1844729421a2c11983d704fd3a0e040808309620194741861722c53a0e2fc808103b6020c258842b02ee15d403287130402185c304872d001e09fc165850b0a7e1544a5089f307ae1a2434d8e83294f0f9c1a24e8382ee020c035808100ee019498d886b01ea2ff46038ea919722d3c31994610af200dc0958e8309f2158c1c7839308fa0b0456694a5948a0d3c69343d787ae0f2419d5163842e08540e09162a943171417f83409d071d64a4d8e82a277367c140827f03ba44eaa4dc1bf1b3e518e3c4918a8c1f21f4307544f8dee2e826cec9471286205c6ce541b938a241c48485b8a80b348c30089dca7df241c48589090b762d7c5b28007162a1614658887712d2272a17dc2c505923c0417d539b871a0e3c21a82c085f722b417d538d87f60d12738c71d1ce14ca63e1930392163612980c35b15f21f0a816c84b09c53f76271834706820abc1c64fc78e3a269a7ceca2907de4e32758c869118936ae50e8ec11e9532263c087b891331d2c994460f9016231a256c82316ca32a42bf85e121321bbc2dd4303a72628da149ca350aed0a161a18fd91a960a14a02428b8a8215b2142c345088e459a0a0c0ab068904fe149828b050a0a4409f808b0606318c25b84ad00ca1a0c7808c670f561ebc0a08898895b12b43078291052604fc04582850606318c51b8c89146a208c6d589e5145e21a44648bfb189e301c54e8bfd19720fbc14584b7030e4e8c12e825f1f8e1ccc2b68f01037e408c7458a5104261ebc44c4e6b87de4e6a256c291052604fc04582850606318c51b8c89146a208c6d589e5145e21a44648bff1b160a2c3ab81410d1e22640328a51021a12b244ccc63096e1a0c29c8f01037e319c733825522ce1e9402b872d1d61050630782910526) (ReplayFast.packedGroup 6 0x67e1fe819e909312f463382151a3211cc45c87c5109134fe17282e112312cc614a825a8dc7231446393fb10aa1b8a545c98913951b8e40787c284b706bc2008407081a0fd412d89e5146a28a450e876b10d214ac4428d3f1cca2a2c41394c517fa301c5fd8bff180a3aa45608aef14d635fc6278d8b179e4a8c4e68d630dc62aec35e86e9122e1b7ca61879d0bc61cec032811927812aee8ab86bf0dea1e72371cb310dc6051452c82b300fa0cac19882e10756126c27f838a8dc72aec557852b1bb60ef41a582210dc6099a6b1c14b05c6468a545c1af04b612ec69f8e65081a10045148869143a28d44f283f5080e1c54053821503922a2c34c9079033a041475f4a8b910a14ac3b58151151623146b18dd89a7f096c1448a3493b30374098819c84b706bc206840104b621a443589d905121aa49b449d9835e103412d840110d221ac630811908eb51744d3425b897611d412d89710ae234fc67b425b93b206bc203840d0e2a209c373825b08ea0fd4200876b13ea14ac44288c517f60a246278d011eff49c44e54d79883e245c6bc4dab88d20c2a4ecc1af081a12ec12d847507ea36ac3b589f5110a23145fd8c4f1efe47da12dc475035e0fd425d871326d206640cb821520c211cc3a581e50f6a15c44ec8555084a096c8355061897633f63898d1888eb12ec67e84750e2a346483484bb0e2a029c10a8d1908e6079402b800d001206bc20094cb0d5e4184096819ca0d311d49b684bb0e2a029c10a8cfd08e6079400481c7097611d438a80a7042a11cc0f2800d001233f421484c3035e103450081c907ea101c7a5876b0a562a2c34c8ebe88eb33f40d783f5081a101c25d8827298e28044648bfb189e533ca6986e7035e101c2068827298e28044648c05179e2fec6278d7f180e29ac67e84bb29a21ccc39f873b023241a439d86e729aa082c100844f035e103450083f5080212ec39b873f037a04649e0876902a2221c96986610cc62e7c2d28b7b2102535c8ce84750775535e421834b0c094f0634993c0a9ab06bc2068a0129aa1cfc39d873302320962a6ac4bb29a353443ce54d3835e101c2068827298e28044648bfb189e33f41fa84bb1a32533ea6794d18ed63d2aa67c90514023d2c29588851399531e67e94c72995533610a81990f71532e38981af09761d343dd8199032e085468c906b08e60792a63c71319fa12ec68c8f2b08e6096e795825b038e00240f24cfd897633f42b8536d89761c54053821699fb108c21281af07ea155467e819903264db414493a6a6db1c4c9bf4cfd89764db43898cfca6db06bc1fa8423084a155420684070976280414481bf1cce459c10b805f00ae1b9c38a88271e9223245fe8c0519722f3c756879d0ed24db49d380dd032e18d42fc8d6ea6db1d4499f4ead8e661cec08c902299fb085c0f8c44b1bbd06be25d8577097615b450e94c7035e07c49b68423084a12ec2aa910303363ab4a6381f1084612ec50e84250aaa440c0cd8a35051228d450e876b13ca531c0d781f126da12ec0df8e671cde046410b805d0e761b9c38a83430f3a33f467554c783e233d48d78a35051206fc082822d04a1442e22a832e835f12ec0d7829283e312ec0f8856c917711bc1a1447585be11d20f8d1af143a28a451a830313ca12ec2858f0111761c540538215039211ac21484c309ae442ca6494c70d3207c470954c990d2219c08d83a0a98f1dac1448a8aa217531c7c84a8b82a222144628c0717f62b045358d7f189e099c1df92c1255219844e680c105ca442a45dd1af143a0c0c78088850a1628d43b58a2913ca22eca628c0717f630145358d7f189e2f3c4e68a8b02a2376ca6186f50e6e1e72545c76b110a53146028bcf051239945fd8c4f1396258c4e68c0714d62ff465c8ea9299241e467a938501661a4c39d88670f3a1ba437a86bf16462a2c5bc86070c6a18bc00c857d199603fc0a587e2a9933d143b58e6520f24e140cd869301ba1cec3ce8ddd1c021ba437a91d9122a2dc27a2c2891cca045c83c819a917746bc78088bb0976327c10a846b1e89531e02e81e49e8b0794758c05d068522ee51a8a1d060622143b58a2913ca12ec3738f450f3a2f4c5e68a6b1a1a531464f8343068a0b7c45d8eb1193e0b1c83c819b020e045c00791ff00ba333a45dc8850a1622eaa62c827118d3d1651a8a1d06062214285876b1452279425d87330e6e1cfc39d94b31cca046467a90eb001e095c0cd86931e8a01642278343104e231c5fd8d7f189e2734a61c82702a24b4c94391a2a98317e430494bf82a219829b6c423084a12ec8298a2926d93dd61c98f750c71515e0df83012315436617082e521b144c61c0832892bf257ca2b44398c0e2df4849401d803a10e43ed9130a97b24741874ff98d7e36141588ff9296f206c4078a0ea96b17ec4468660a96708b40828256a9630ebc1d68660a9530ed432d529d8d321a1c0988f2d10f6220484987c316fa361430382e125390d4659a83511a4d52868388db2a71b1aa4917535388ee255a969c8870b461d8433151b58a3e2c6a8cdc32b07720acc8f3507fa3ce41fa696c38b072602dc8f3919a97cf28448da48078f0a4b4a334c2c527190b36040808300ca0b3410c8669096e3c7ca588229046a1c8c396842903ba08546678713034e071c019802b104652d4079880703ce))) (q (q (ReplayFast.packedGroup 6 0x11bc0f25109897a327c1fe90f2a20f15b471c8f1ea1ef289c3898959042e23e40e34dff8fea1b7c4f04b2790c637fa0d6c57b0dfa06b4593507fa0fe42265148c7ca0ff23e478f828f04b540664fa876b13b52f760b488ad07ea37c24edc885287647da401d1e520fd1e1e2be857b299d1a4e78c858e8b270ac4884421b8cea086c87b85928437164c08a907904361a4c92b460d8e7e209c94785e31b0a304c8468c930dbe322a2c9c593004219d4306882704361a4c80c80092112059c5ee88030e060a9c0d0819d080200a43c3829b29ce23245ff8d8b0bc616847884787804228043c348038132354a3c3c02113ca27d43c3860912e21a044ed88030b894376380870304b5422633a9019051e0a24732504390d2232280cd07904361a4c91886930c1247f2772c2b318a300641c946758d2619d48834c0390f621544604ae38f021ffa306c6930c1a101c6018ae3267e42248434c038c1a1a4c08c933e97e73bdc2a64be78f924872306c60d054e0a541508c9f20852b8e349811b07fa3142458c16907e2068a457c96d132d1ffe50a87550f21183630686758d26086c08a90791805183633a86931a2618345f946758d26086c304921b0d26067433a8bf28e331c1c87f467985be0d0231dc8192339182e4ad8d19120628a22cec4b90685086e31d88af0c761c642c980210cf2086c41388230c161ff440086931f4e2b8c2ce9255116118ee38c8593004222c433c821b104e208c30587fd10021a4c3ff8fa70c763b94571c407097239e44ad47ff8b26008445886790436209c34987fe8e33164c01088b10cf2086c41386930e321c7431d87ff82ce41e408a8295267d1c662c98021116219e410d88270c161ffc40088af0b3a421c08c808f21ba018c14a871903b522c630587ff0d26418c3a488afa0f204542ce463b8b26008433c821b104e182c3ff869315c635bc689863b0339067e08d819e8cf3182c457869300422f9c4f489f72031086e10d87490b3a182c3ff821b0d2647ea10dc21b0c161ffc40086930cf2059c81d88b1210e064c92248b184361a4c33c81670c161ffc6a98cf50f122b8a33cc02110ea182c458821b0b26231c6028bcf17fe362c5fd8c4f180e2bbc91688af0d2614ac3b58b31139a1c043ce8289052a1ccc08c933f1ac619e40ce806519ea426494785e301664fba33cc6790c854cfe2038c50a45b086c34991490236182c3ff933f29d20a1c91654e98d26059c2ba8d5315c633d299fc60b04361a4c8a4811b0ffe0a540b38d5319ea3b94571514988023eaa10dc21b267e0a3c10d933f023221d42c98693208601943818021118e45245ff54e780423184323533f82321d5c2cec60b0f8a164c34986470c8619e40ce80290b3948b63ab933e84370a6410d51fba0c6045483c421ba9ce0a6c30588af116221d42c9869329d2180c10d9019945e48b210dc0210a0621a44608bfd17f62ffc7548c4f1cba43f410d4603946a406210dc21b0a0600844348d030a561c1ca4090fb173e2e845bd944b0c06488c87f421b8a06086c1a491faa9d30a6c30587ff0d26059c83154e78d26046c141829902ce5372a72c7490c8d538ea6f85bb29c31b6436f89cca9bf012c02383bea9bb10040d054d985ca0ca2890c3bf077a0b9489050dd8d26101c0d290872112046a85cc2f914b61f0a772c2950f112f9e0108a07140227d45f388f71151341e3af8d6e93ab341c460467f809e01546b7460b8cfe182c304869313aa013c02a906329b235ba4eac67f0c121a4c84386430e920a6c3a8467f8c1618242c98693013233d4046907902122fc477286428c1718242c986930042182c08a9087023241e4a6e89d521724404831877b0e92017c86e83f50cfe22da86ec0210c7a16743e388b70792537a85cc60b29ba275408a90790232042484386090b261a4c15080211fce0fd445b87c70b3a18f438e872305124aaa4eac11520f2046484386090b261a4c3c38d6f00be275415090b90e2e096c2a1828093ab421c08a90790c121a4c3c38d6f00be04643a490dd215a2754a6fc28705015376305811929ba0a643a4877b0b261a4c3d9871b146a4372a6ed10f0c155176463923f0bb94e764118c87118e48fe5348c048cff1f1c91f460b8c121a4c32187490ea24e74349819c8b271a4c305860928ba16fc2de867f210e190c32087230b2a164c00787cb1096036a682c825092e341446054db908225b2a2ec69329b641e4a2e54db813a3f42a6cc28f0f11517630486931ade1e243bd828f28b93db64078f6c8ce310041b1854c8c171824338860b0d261a142df90870c8519c638e8670a9ab0b8c65246718c161a4c918460b8d2641e404e81150b2a17c433886750c15521692390832909490e921891aa9a70ad41c554d181ee3ff2a67cba12125532e5d08c1e94e729cc58154c79b0a30faa2ed45d1a621824a638693210e04642df90631ade0a243c44c27984e2732a2ed4c70d26182438e87230d0e35bc2df90870c8216542c9800f115a517406d54c7814e1a4c83c85950be241e42ca81150d2619d432052c7996227745d08c1d258d530e41288c117fa301c6818a6b23c23cb2a2ec6410b2600843058d6f1152212c3ff88b6a783333c8b3846f06754da643583eb022e3bb40cd52719fb2421a8cec80d196141ae1f89069993e066a830c44b1205) (ReplayFast.packedGroup 6 0x301c5a782870ac608c471253518976280c10d886719d6301c5a782a126f943de0f28cf51a720d8c7acc10707413d066848e2299130d8c08383eb074131f676183e083cb31f469c84bb03ca10146448f4105423d62188c39d0622268a7acc117044e4d427a0cc7d09760a54644c1e526ed0d969da8a3083cb31f425d90f70e260794501836504361a74433943b1e824df45a58d0d1eb223044428a1b19113d661b2821b03ca219c63e84bb140638e487b869d28763d049be8b4b1a1a33ac3898f5919aa16fc7dc8d53033a33a40199078a6fb12ec27d8a030e2611dc2b182870a364a9e50d90f49e8343dc1b2869d1b531c4c96b436598fa079487b8e391a7236a41b2811b0d5250ec0ce8f4118371aa482084bb0a36220c501847709f6158c5a58d0d298a306a1b2cc7d097607945018d3908ee4a9c27d874706ca220c7638c07169e158c143850b0a3653aa953cda918fa34e408b8f409b5343dc3a68c7d097634e46d482870a8a53aa6d4c73306ca220c63e84bb03ca13ec50190f71c7211dc28d8563169634347508ec7298a046c0ce8c1b8e2612ec14392a686cb31f425d81e509f6280c87b87131c7234e4261847714364df45fe8c071972340c5778b4f0ac60a1c28587850f721abc354882710ce266c4cf8961136233e448e94eb0a260e9c41783651b5206440c58d09183615326d4c4c3227236a40ed8fb9001e0e8c60dc011055e306c194807105ca3e0c0738e491a4623b46d954eb87d608d499c537d98fa12ec0f28a0321ee38e49be943b0d5e1aa44338ceaa8770fac7f28e459c8a068a9bec8871d423b1c9174ea1a98a1aba0f2d0f70e264dcc63e90f70e2612a49be80091d4208440f2877e9d434df487b8c7d09763a840de4f59904e1abc7ac537d98fa50ec9be8d3921ee12d40e387591e8150ee9be8c7d21ee12ec3a58ea104b14df663e84bb022e34e487b81131f720a1c68481db0efe44e290dc6991aa513864b084e109b633344e5506d90ae41b287bd0f718fa34e408b84bb052a089c128825703fe06f4684871d227143de63e82a109753ac667392ca98fb486c7588c7c9143229445088b89ce3240c9b94c7d98fa1c4c10a821703b607747dc8e71246243dc3e387c91172256c68c844b1206289a918c4050d66069287bcc7d0e26085c10a81db1f724df490d934f1ce248c43f381dd1c722214413943b0d521a74a758d090336100428d89f7118e2fec62794e921ee4dcc48294ed8ebe2732a74c51b110a209c4fb88c7180e29ac9608bfd1a0632e43a3886709f63e0c4cd80f912ca53a2a75d37d0e2638e400881c100621dfc21484c326e60e9420094e993d2146c4138885118e2ff46038cb91a0629ac5a792c10a36209c27d874710ce39d42b1899f1f0623b423c80e7194550ee71c882703b63ee49a7888503ba1c4c82e8d53208e067420089e909f604c4684827526c6231c8d1801103821ecc5fe8c0705c20b8c87684290e6632e46818a6b10ce39d426183bd133e3e0c4768db3016e348a9bec6af259600cc53a523183ba1c4c71c87cb117234644f28a351462289c27d895b11be23ec3ef81c7001643b43a38867133e31246868ceb0d5e3c0a876c6a926c939d627d88850a361d1c4338ceb17fa301c6818a6b169e48644cd856312ca11e42428db31f9e2bd48d183b901760d62738cc7d0e26486c71c8a1b0f0a4df43da87b90e661d2c3a486b30d5e219c27d8a0319d637865fe8d03133e237c74f4c7da43648c46848c7d29d6378263ed2311a12486c212842329de31f466781db001e041c119819b29da09fc73a840098fb53bc211842521da48c4684921b089650ec63e9163020e53b41198e7104fd31f63b38e390dce1c54100827929da046c39e8c7d13ea220c4139077a0ee1e7263eca2518f950ee87694ef0ece108c21292311a12486c71c873f13d653a4007916303b61b9c38a827929da1e7408d8bcd1a1a50eca79c883104e53c643388bea9df48c4684921b29de53a48b154efa462342490d94ef29d6333aa77c78b040253c2876d2311a12486c876878d29de53c614082a10a8553be90d92311a1253ae0ed94e9001d43b690d92311a1243b46f081db03ba003c214810704620d8c30b80daa1db486c9188d09084a108c21594eb001e458c01c81db0dce1c546678789034e4aac140821929da0374150821b0e7a38e487684011e2a14fc4fa888510ce53145fe8c07180a2af465c8a6b179e091c31a86390f3a13bc2bd87630d7e332c6c280bd1bb553b69a7819b0aa61002a75d23124363424a74c10703360a8420054cf8aa609faa1dc4050542495e5198fa2a463044c92b819b246215b478f8273266f07046675257880248c6150921aa45b221ca62521b9cca045c916819d2436101492b923125864cdc38a871d0e461d4435a903127df08041285337842e08540df824b03b6077400784290e3e0d8c06d52578e2608549af9245842e06fc99b5231a4360a54200522da4360fac20081171a120a5483c8d090e26085402b817d019e4d7a90dc11703363994684825b2436015c10a82950e25486e73281170336003c06893cca3fb24144ad519d946244263598d589d630a1c12d4e39a33a045c8848107001e12f464f83fd1c723ac46f04e39897a38e28fdc8df1bbd467688484bd193e0ff40cd8d0916621c4c10a80570686)) (q (ReplayFast.packedGroup 6 0x4c6a905c6a124154a4e3509292988b205c6224c0b981628da8cec40b233906b63a181ac8c1f27bc30752f98a064be271bc8851c6d4df607a93b8a4f328a493c521993d248629bbc4f9279d4d1e412944ca67b27a4a1553258eda4cf296ac52725a94c3e3a99346a58b1d5499243e387ea0f8a739c7011ce547ae23091eaa52b209494a4f618d1e3d82912c1432449485e3509216a1b7147486d50cf8e02433a606c68f18194aae3a487b69e6b1da479a4cc994123322902c40324ad2b8e3478ae28ce3041c33851ff82ee526a0efca6f03bd464e34c91928b2f1a642cb51fb8d324ffa850c545214146be354911ea1bf1abc90650a99446437a831c00925553b5634e8f609b33288c6cc4e39916648121bac3f706e938be1f490a89c3b1a3c83146038d1e180a0adc3f102b5384e34c8e129b8f1a946e341e793fa079a598d3931c5d23de519930e86cb00c48ff422d8afa20842f24209a07e079435982a72099079611681e506ca08b42029109166207960f2822d080a082467a8107013238e482e8d0924ae1acc47b82a1142308949f48e2291ef495c150822527d209ec5088a47037e0e841b1842908da3b544ad43678a7e5272116c22b166206bc0f280a7045623dc35a8367045a066471c820919ea041c05980651c3a28fc1508d6aa34b21d44438eaf86be0f8270eca01104e287444188c7180e2fec6028d7f189e2f3c596c7670ada142c78f853f139610ac9518f5912c60b8458d8d8516fa2aec3028e1c91ef0d9c116822b03ca06bc0c78199014e082467a81071c72086c75788f7165a0894128820b23492cb647b8a1d1402219c6758bff1b162fec6278c0714d62bbc5fe8d030e76209c0598065046615b42858f1f0a7e22143c4827b03fa2cb47ac82e505c60b84a068b651952538c2bf85e09eb329ac577832b27fa0ee2795c3470a992cb6215899b133e259446f844d055e0cac19882e1165a126a47bca3f0f1a23dc15082249d5f2cc41154367845607940d78199235e0a540f280a7045633d40d78199235e0d9c1af80d506c6063c08388f70f121ad415081e5035e06648d7818f041233d408393e904a235ac711820b1a3211b42a948f791ee09ea712c8c9118e219c443821a9423082c38e8c90924307741128e22845b08b41b3c1e5035e06647ac8cf4845b08ac0f281af0332082478a8e39031e33d4083809906be0d8c06a822d14222cc449085530846077413d8ed506ce082c1508f48924333d40838e2311ef0a849f44367845607940d7820919ea2cc406a8363031e10a40ee8e2308da256a116c1e519ea03541b181af041208ac0c78e25085208b41b3895908da11cc5988e2286cf08b40f28cf506c60d9c10488f712421f2a116c1e5041633d406a822b035e06641048f15020e08b2712c1e519ea035411581af0332082478a81071e56082c116c2a104a108ae0f281af0332082467a81070e2608ac757822d144e0e841b18e251e5723e46ef4e25885219d60ee8f2a845b07941158eaf035e1aa434e818f0332029c71c8827011a33d4032874710ce08b44f28a3514361e9c27d888329e62ff46038bfb17fe340c5a78c4f1b16266c4cf921912ca19d41af8e750a16367c2b1842b08f236146098e250f7a1694479857b0bc138966cf842b12ca142c2b184791b0a30846d98e2513ba24642be85a30bc139d614083e107b607747614e2592ca142c6cf8563139a10ac23c876d1b66476447589dc8ceb209c73a87bd29d108b60d786a910ce0794104871304563abc3a381991c72029c2bb8a0309f633ac5fe8d0323f6267a115c1e519ea041c12d8287045a4d7a0d7c1e519ea19d411681af03ca33d40838e390cea08ac7128eaf0a32332405392c5031a3be2962c71327ca1d7c3bd888702a253146038bfb14d635fc1de8661068e4eba757ccf5020e0264684822527d24c52712c67503ca33d408380991d5e34241128e2527d24a1e3c4827a9c4b19d40f28cf51d5e089404c8d09020e38943af8767258938960f280a7035e38e433a8cc919ea041c1158887298a30145e78bfb189e301c5358aef1d5e089404c8d09104e023403290f70f3a1ba437a8251037e07f47128e230602347c9bb82e1250d4dde19583b926a30abc1a383a2a1ef1ccc8124eaf852a06ba33ac1af054219d2644c78d04fe035c7578bf197e235ba33ace3903ca01940538cf5035e041c1158cc921ee4d440598713208e322495384fb298a146c6038bfb14d62d3c627856308f212146c28db316362dfc5e28c2115ea19d49bb896306b2181c30283b905ca53a29bbc9cb138e1b6c69f87750ca20efa9a8ccc909ce0a843899047191253145fe8bfb1a06313c95392a312ca1d7c3d987331336219c3a452a794361e143dc495f9422257a87bc287035d20f6171883c98071c4c3dc41af880206bc82e467598062ffc6c58bfb1afe301c5358bfd1a0632e427d88270a3643dc33a92c11a464a9c9a8865b0bc21db42c186bea6a316942d187c30e8a4862953cd8b104e161443082bb0bc217945ce85a30d8a1afa87bc82710ce1d1ca348e7499131c4c4438885254d300e4138c0327f6531444089dc84570fac7f242098976079487b8405033238e40538cf5040634e4644818d020e08241159351050e0a848234cc993ca28346648f22a6a312ec69c8477140613ec9a88887298a) (q (ReplayFast.packedGroup 6 0xd1c1dd82e3276204c406e8ef10246061c0b994ab0106198c33094b50bfa29340038c3916be25aca0d49a1826214d41b1856d097612dc4128ded13ca19bc8298885118e301c54e823509be26841d08f0904aa03747788a6f041a061c0b9805b01061aec2fa52bb945248021b1c2350a6a53ec9668363053e3bc439092baa97b1d44a5e54fb8e4e0d8a833cef120cd53e64f28a0724010e567788f9a86c708d429a84e3072a0d8c14f825704a206f4007871d259953de44288c68cdb17dc33685f2a9eb1c7412b487390ea22144d8486990e621a401040af815e013c140520b88260b4a816c04f02f52ee67d18403209e1ed439987b90aca2ee48168daf044e426a5dcc88513d212ec41288c717fe39746c58c0715de2a746d784c308ee1c2434a905701062fdc43381872036471c1988a61026a04ec256843516351c2644289e9097620944638bff1cba301c5358a9d17fa32e46d784c308ee050c0c38ddb00d201d4041920b10ce18d431c85fd0bf6296465490ff17722c6c361870911ca24244a054e18efe221451785710a16461c37387130e22337c4f78825298a301c5fd8bff153a313c6c581870bca178c0a181350276415ca708ccaa30f28bc8c354eb9066242426594eb13890ab61c9838f056632a40038af715860ab497c896529d7258c1ad549ba9e6526c51b94eaa9370194a7a8a23146a1e9c13f8e170262526ca32909ca9eb53aca79c77f1c2d53ae10185709c2b28dc70a549b8156081403284b71d061ae43a494eb10d2379ca4d9181110e050c4f494669bcf1e9c9d7827f180e04c46f354ef8286221c411850b0a863c7c4f78d710856468c6038bff153a29ac72e8187077a522403b806b23cd530e114877f297a385c7338f1ea97b076c8dd4673a7ce12dc10a81db03ba15d4a6194bd0e9a319c1148673234d52f625b8215220e1a3c34d886b0aea085c0d394bd29d61ed4281874718162ff455e8ea91972091c1c78635099e46c480f54bd896e0854883868f0d3621ac10b81a703b60774399874b0f5a0d94a4d872123622ff4a7790b3118a27a4a5e8d18a9df21d4442854313bd46c62818abd1d5232e4123885d21fa18d48d893f2a98715d49f384b7042e069c8838a5320b21ee43d993e510d227945118a350e661d242818c0b10463fec5fe8bff157a3aa465c8d031cba091ca6186390c6a486487d87cf018252b600f860705822b445bc53e7896e08540ed81dd042e4f9c2ba869527ca0d949208341068a16f418783eea7cf4f9c90b84b7042a4f9ca758217034e441c0ed877f0f6a279451b8a23146a220c8598bfd157a32e468187c118ce08a4a5690248f8321cc281874725f2091c3e08634a9d728bc3da82770ae14f9e25b8215220e076c0ee82170e9a1d2c3a488730efe0d9439093e70f5a290ca4d8887028653bc5fe8c0729d63aa454e94c30026061aa77c8c5216627a42a18cf9297b52f41a054eba7ce1eb4a4d81431486221c25b8215220e085c391877f0e921d2c439874d0a061ccc0d381db17fa301c55e8ea919722a745358247298643f431c818727e61f6ca2a8ab5007e2b441df82c10a1610ac13f81c729d3002c0bd53e7896e085c3bf91070e921d2c439874d0a061ccc0d38a530f72279451a93af17fa2af47548cb91a06091ca61838f0c7218d487d8dd30182133c00f93e6a9b3142c2b48f1f0a7e111c4428e970675441e25b83fb220d530e25b821503b621a41c985030e9a319c11490250efe52b678f81df04fd526e29f83ef096e15baa4cc825217d51a635c8bb38e12345c5d954538e5e09521c3c631070e18baa26c37906f618e2a15c3490a1a0ef29e9cba11c62307c15894d912354cce0ed87531cde40928e3c2e510260cba87ac85f0bf618d273dc5a700e2298a738cb8d0ede2e82690c40d04b63c7c99943d5880a23447df42919a4239ea104c1e50412100c1ea8e7121ea0a4466050f58412100c14e81e49ce3082420182a903c90f560f282d585521c4a104c1e5041239c41ea82d49ce33e8c04593931b310b560f291c703ca0b5414e82911c231d348c042d585aa121446a81e50412022c28d829d1ce2384427a85629d731a6c87a4e1196962a645a28d1503ca022c43a8f67291e290c0a18083077a061c1a38e109ce31d646cd4cc18e9a366a48fc8951a3d1ade0ed8ef085ab0ffc46a8cc10856082416a83ff03ca022c25e8021123e34646ef87fd1cfa0b240bf914b068602ac35b877f1ce139f619e834508e239f248fc3ff03ca0f568e3871285ab12f41ff81e500423ae446a8e5b11460b2419e8141123e1adc3894209a7a60fb421582092772226c09f8f73053a0b5415193fe85ab0f540b8816b1de2003c16a854ca7ff1dfc89d53d387da471c1044141897a0502306c7010c193f2e0a18fca825f1c049e9412b8256002c0974b11904a2c423f1c57d0fc54ff643494c2a63f172c98f53fb9716514a958c9e72959487e3a892b094c327a45304e6b893e39aa6cec9fb1b393b764fd8edc9c37279c70d493d927a487a644c16d19114f3e34a8f029aaf279c6ab515993ce456272fc9fd1cbd496e3b6925aa7730fb446a53b593d253ca355ca170d551d763ae8a32a1ff279c87f4c35809e2f92335c66b1869292603e8a48a73b281c9ce53afa932288a4dfc423137d35ee3eb8d7a97a327c45e8531b9412) (ReplayFast.packedGroup 6 0x37b423b84b7147220947128bfd180e2af47548d0315de360ca648ff90a06478487e8fdd133e266c87d8cb7069a23944b080651f9e138c0cd83290432037479882469ff30e847dc811303b608d47a04fdd8a0643f41c78cb701ba01940cd4d83868e1374711820303b6066c7dc80dd0a0621a41c743e38a6a53e404a816507ea0f8c2b68ded096e12ec51c8825214233d46a180dd1b060d1c1ae850310d23c261c790831191360e29a8427207a0f6c4e98ec31a43076c1404c6593fa21a487d90fd06de053c652436f8f2e27f4434873f133e23948f0899b21f643f43308663107e405c6c185af06dd2c5e34f93f0840702641018f4094c7237c510802101fa10344348393055e16bc0b2903d0fca226a2d7c0fd10d20e3c87d88951066149c1d68e3d0fe216bc33149cf946634824bcc1a723611aee1c98593048e0acc692436f92da30e461d8c3d16462dec55c86d50446196c12380fd0c090c8e362888310d204c40b28d090cc2198c6ed90fd00221b548ec8ff911da405a04ac29f0129043650e9200812b25e435d83230042025411a8535297a53e470b8e23021a1e2c1b78a39097615b445e84130c0306f4800436fa97a388c01085711f46104c0b893051d2a0942086c535297a388c0988e170ebe008426182d324161d6c63287c9110e15b4829825504ae209423b909d021a3a548c78bfd180e2fec01c8ea9153a29ac6bf8c4f030e376c331866101060dbc2718961138a506c4838b5f162a001c158834b0c020e344328b9a86df137c1b749798646025411a8535096e0a7ca5e856d1c460fbc45e89790eb61f2412b810d12ee138c1b7c36f0f8e44da4bcc29f046a12dc19194bd0a6a388c01086bb0ada0fbc4438e1729f2025443488c517fa3aa44bc871d04ae037474a872700b23f724bcc75f110e04c443488c517f635fc3318c4f180e2a7425b857100ca294405581870166034496985a70b4a03b42718d2312c2273c60e89c51396448c22c8918917b09445378cce8f9314d495d46bb864608d429a829f0cd919be37382168cdb52f43c48e168647025411a853509860a7c337909b04fe385c96681c9064605dc9fb9021002206f4128825514de00bc01686bb0f9211dc25d820713fa25e47d18a63162e288433688bc94c704c443480f5104a23246038a9d030e19b6041866c92f319bc29a8095053e08d484d827f064605dc81081bd04aa4b3470b93f704a229bc01686bb0f9212ec23b856b02ee40840e48a6312f224aa531c413162e00442618a6311792c5e41482d694c7104ca0448bd962e53eca7e47c98ada15c420988bd0eba288235dc427096e1c84271836f0f92409a191c2350a6a426c966827f053e025419184b70ada0fbc78b817b04ae034435d4323846a14d484d92cd1c2e09fc14f8095064606f40ff8201001e15b42b881df02d6104c45e8a210eba095a191c2350a6a426c70b92cd04fe0a7c128825524be0c8c103856d07861aee39084e286470a7c11a8251012a14d484d827f018e04a40178011259a497c53782551c2e0724098866f0e7621a407a81df08ee12ec4fe86bb222e1d9c1918f09030e2a545498a97153232e45748bcd0c7218d47bd8f19141e38cc17585b314c53c263b3873b10d203d4034808329fe1bac71993911e1153fe3b389fd0e7621a43ce8e5f17922f2c65c8e5d21ea3ea440990fe86471d9c4fe873b10d203d437b879d0e422f245e98bcb09c63aa465c8a9d1cba0d1c87a818721fe0c8c1c646bb81ea209435d88c90ec22ff46038bff19722a7472e86390c6a061c03487971c661b344a4509b853e025411a853529ea426c7a44f098c6a3c2432e4f1b82861cec43480f5030e2a5454b8a991d5232e45748bcd1bba3dec35f8d850902471c78d54fd81ea0cbc947929f066204d415a81871f9e2a542ff9222a9f703d45738aed1d522a6c6ee8187289f4a2c6d94b1785c2242c2938b172035502604182d6a76321a427f8ddd265f4cbc4cf538b9972340c31c899511c2163a8a7cfcf065d448e25b856d0ae228e4204511787ee28847d146bb8d7620947518d00a13706f409487270196138a337c535046a025414f9307037a4ec409480cb222d0d8e13f875304aa095c0de80c702510c96375944e863b258497c430782ee229c81e4095853e08d433780210a6a0d8c6f68a2d0ada426ca7a8ef103b6388c02d8131224600e406e875f0e760c944f284bb096e4e2c414881f10260c1c04a889529f652ac0c3914f063a1e745e98bcd14d62e4c1dd86630cc252d40619408a9f71cec5498a991afe2f3433194b51ef6368a9c5c53506c615b411a909b0ebe37b43378a2d00421cec19289e5097612dc23b84c301ba3bc401c81db2246388c0988a6f00b605cc44a938b15262a5c54c8d151afe39745e68ddb0cc61e747bd87010dee38f46e78940a7172254010873b13ca52ac0c38083229e1e749c58bcd178e2f2c2938b93189e39748a1907ca29f008437386eb0dee17cc2bc8e330c621984784cd7f170138ce2fe8ca493431cec5fd8c051afe2f3c330879d1ef617f4719466f8a6a0d8c6f6856d097608d43378a39053e1e2c84d466f853e08d429a84270cde388c0ed8753229e419c007466f8a6a0d8c2b6823521361d7c25d84b7104a37b44f2866f20a622144638bfb189e35fc6038a6b153a130c09889a109c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1004694850301fa4c42270c867261604c4101803d01e605ec4628673180e2a740c38083279d0c8e29a8e1703fe15c42b6803d0a6a385c10087b3032228dc511930b13ca07fc6dd81fd034e4b341018425038e002c191868f0d4205ec1f483ef01e221a40418de6864706440988203007a03cc43388c517fa301c55e8cb91a062a743e08187220e0fa4041817b0d29080e01e8535044e1dfc11b827f0e9a3e5412b81ff0402077a04ac1cd1a124d9a01ec535012a00f411381cd1a123d0413f81db1cde53d20e6c1111f3500f604a85350986109401e8021081a273c39e915f0ada37b44fe8477096e288419182030ece1e745e58e5d09c20f5441491cb17ee07344a444e1807a0254206915f084a273c4fe85350ada0c8c010873d1bda288410187670f3a2f2475484b708ee397c68184c30a0621a41f1899e840714d404a803d081a15b434f8b17040608c40b38fe687c721a401080fd0a060e3c1a38a2113fa1cf43b3879d17922f345e38cb91a062e4c62786390af2298a191c6e70e02029c46881a31aba3424015802f23a2084201ec0950a6a130ca7c83e3007a12ec0f287c9021a15b428188690e7e221420388c517fa301c5fd8c051d52340c5358d7f179e48644cd899f12c20c8c192875f0f3a1b141b7834723f10dbe87e838f071603dc07e843b056a086c4798fcf18123ce41dd43258a6a46f2191c73f0a06059c3b383230f3900f61f1853529f20254261836f064a101c200882509c2231c01e8bfd180e2fec37386f70dd61c047548cb915de35fc05386e510b221cc2db8b4115060a0410881311a12059c019876720e617ba541c4c3014e21cc2db81db1506339c39e80fd10d618e42bc91d096831c0405386e7042e08540ed8a830066433a439c4c310e52a0e684800f046209fa42cc325012a101c1f1836f09c200f437586f709862164439c48d09022c7242cc09507c60dbc270803d0e02029c1928407104a14d4a7c88c7180e2bbc5fe8cb91d521bac37b86e70802130c21285b710b215ac10b821504ea067401581c68b6f1a642db86a490b30dbc4bb8fc68dcb0dbc29a8427142e25cc3c58a828b6f209439e80fd10d618d42c986390bfa2e8468b8cb716362d4c00a82e124c2163a270c535110a221c50b89730f1a21ca01ec095064a101c412840106de0f8c29a94f9118e2ffc6028e5d179e00f450b89730ae211dc4a38949120a237c67c89a50ebe403a01ec4c3007a13842dac2e105ca20944638c05179e2fec6278bfd1d521e7412187390482491c842883310b20ea47e782b1071100f641288c7180a2f3c5ff8e5d180e29ac5778bfd1d52130c297848d09023614609803d077229dc49f84e10f3a090c6498241248d138611a8ccc807b130c41288c7180e2bbc5358bff1cba30145e7852f090212346c28c3f16362d945568bfb189e2ff465c834d0696138453b803d0dca16d48f2832b03622d0484685b70ece1e725a0c76312d627122dac5b51af900f60e885b5007a0caa53bc90913822d02372cbcf127e2e943e188e7228e1e74372908c8b6b304c72e82b50f86241c3fd893f0b6616d447a8c9504361b34a2644e1868e231c5fd8c4f09c114be4a38949065e0ca44858013176210ec3ec8f2d077200ec8f3432586de0f8c29a94f9012a130c829856d110a11dc25b8825118e2ff46038bfb17fe301455e8ea915de29ac6bf8c4f1b1639745e783250a5e25244a3890b14ee0cbc1948013176210ec8d18b1b017600ec6544a77868e14d41f1809520a62214a7c83a909c313848fc452f910a20944638bfb189e35fc37b870123f61d9c29782e307560ea43318dcf1a3d14be38091fb104a231c5fd8d7f180e29ac577832f0652004c29792c12346022405d8a768a5f0eb4a588663008214ba192c32507760ee419783290a4e00ec0098bb10e0247ec044814914ef291453b4bb19292251c21d8909138236145a0d08d0f390c9617182e505c22d0458d8d8516ca0c944a38909211a1e743b39147043647ec2bd8c7e96832d045d889490e02029c0cd80dd22e23ee415884fd07112ec621b843d08760cc4032819b01ba0e240898fb90236076c39e8f410432091a5a0c1311a12059c00887670cc61984297879d1292251c39c88e90dbe50145cf452f8dee1bac3808e331b8d0dbe1f1853529f202542618c65026234240b38011110e3f8c2b68ded08ee12dc51c88251c4a301c5ff8a6b1cba0dbc1de83bb08ae0b942978b3f16822c545d888e522862504375891a86df20947128c05179e2ffc72e8bfb189e35fc6038aef17fa340c7548abd00221cfc1a394c906de044c2a682af06620ca417182e11ff21404a068a7d195202241ab8701197a3f3a7fcc99f1336239447088411f9d0dbe41288870e7e140c9fe836f133e1e744a3876108b238f27f1c8870e7e101c20090b30a0621a45fe8c0717f6301455e8ea91a0629ac6bf8c4f179e43f44cd90fb06de1e743b3876129aa2e841dd8c3d1b070d344b64c658e7e0f8c29a94f9012a130c6c184070802209428188691c4a2ff45fd8c05157a3aa46818d7f189e2f3c7f1834709ba0e3c13f80f701fa1d7c10d8f7b0f3a221c6324fe38e7e14d4a7c80951b061004434850307c6101c4128e2517fa340c4cd896123f13f7644087fa9e630e3c1c580dd1fc5360e39f83e30a6a53e404a84c30ada) (ReplayFast.packedGroup 6 0x7242e18709105e0d3441f90f5077a0ee476988591add1c2620689f5110a100443588c5180a2f3c5fd8c4f180e29ac5ff850b080e1c2483f8d6f25aa168458d8d8517a22df435f86070b12161c05e8f2c8e131d9c68f89cb0f3a25ac36b86c327e9170e435863913ea2c9c2bd85c31a3e16dc87a8c5d11f1170e5f88d6086db029c67a818d03262c9c2bf80b301b60d1c1b683b9105e39222dbc7671a3e1e7448286e70e0225622cdc03d1b5e46dc2068543110a00dc4fa8f1f0a16100420385b70b86029c67a818d032653141198bfb189e1c2413b87270b36291a384c88513ea200c3b38f7e8b87085c22589aa8b6f1b9401e8daf236e10342a18885006e27d478f8401080e1b9c2e180a70e2a20944638bfd180a32e45e787090b6e076c139826b2666067406e90870e7a21ac31a879d0bf21d9c72787311ade211c42cc5bd116d16de66785b703823422384c2770e4e2162372cf1f0a8600f46d78037033221cc38482770dca0852439c199007a36bc8db840d0a86221401b89f51e3e1004399874f0e4221ac4628c05179e21cc10b844b134521ce20689f50dce1e743b385c30d311c260cc819703223c7c2a18401007a36bc8db80370b6e09ac3729163042e112c4d2872b1e1e036a372c197204610344fa84070dce170c38a86990d4a20946b887670e7a33fa2e1c71720fd00de51785c3006e150c30845c3945e3e8a01bca2f007a36bc01b91b70efe1c2434e86b3110e1aa43578407080206440cb8199104e21ac30889b30a163c7c3a58bfd180e2fec5ff842b20461ed47548cb914d603f43898f53258216dc0e4932525aa370c58d8743174116de667827b08963fda01bc77f145e00f46d785b7208a15c478f803701ba03d43728755204500de51787090b8600f46d785711e3e16dc6df83ef208a10243e491870dce1c4c3d494ef20ae1eac01b826b0e5e2166667859b8896269201bc7ab07de00f46d7827b03b608047ca812b1006003c1658037089a1f7c2cd48038c2e036c78787308f572944102823304f5170e517803d1b5e15c478f85b704de1eac2e187c98e2202ac9f345c38b6e28bc8228dbf07de102401e8daf0ae23c7c13787ab0b8605b438486b90eaa1ed437394ef0e251c263a587908b8709cc78f803d1b5e29448b18ccf0dce1c4c38881c129de40822dbca2f007a36bc2db9398838f00240e345b78e1228bc01e8daf0ae23c7c29f85c304de1eaca7085b708961d2c4d545b7948e333c98e85b70e211f060df88bc8f57037437291a88e1328bc30885c304f61d2c9ed45c3945e3c7c7d1853f0a7600f46d781db04d61d2c18487b50f221c4c3888201124a3e5437294e1263a233c2e189a7135620244ba90908dcb037407880f31265184601e892e864b1d2490b42358e8e219c31a85fd1a4632a46d9940d1f69080e281886921fa085410b819d0392076c0d380dd210e4b542c987471a22091a01ec03d0efe0c9411a820287871ccc3a383c28ad70484018854c89c312dc74144bb8e920f0e35487b2840700f43bf8202864717e431f42038262080c01e85350986385c0e48323078612ec4f28a37144628d4517930b09c205940ac8d0902ce33d4008856b0dce1c4410388230ada101c2008e250a0621a45fe8bff1d52362c72e92d521fa4f248a188028ad7085c3d98477096e3a8435786a9104a2fec5ff93250e8e219c72e92d5162232745d0940c89c300f429a8e17078612ec51b8a23261628bc51a89e506464b34098820309c215b423b84b7040e20943d988c717fa301c5fd8bff19722a745778d7f1cba15ac06e80f101e61a3c350808306620abc2a6941f01a205ea2b5c825030e020c35086950e8e219c31c86350bf643fc36194690daa1db433144e1807a28dc511930b145e279429a8e1703924b3409882030ad6138410b87b300ca18440c3949b15363014764461181e203cc74183e90d1e1a842dbcd91205913862b5803d146e288c9858a2f146a279409882030a6a109437387110f5e208c4638bfd180e2fec5ff8ea91972340c54e8d8b09c216dc0c385e501ba03c42bc83e90c7e18440bd86088b6f337c03582cd00ee3a0c1f793250a0621a487e90fb194913863a380f310ce18d431c81870afe15ec03582cd264a38ca25dc571040e1ed21e1c3230a6a385c9668131040600f426187330e961d2427080f309760f0c2b8920108ee12dc10387b90b6e3ae4521840307ee20a4041817b030e02cc54b8ae9196d16de01e87b903ce12dc10180f30986219c41288c917fa301c7548cb91a062a7431a94ab030e01a404186950bfa17ec5268a4518722d4c2db896d132a238c9c545b790ce00f425b820301e62ee4384850305590f0e3a4874b0262279451b8a230786219c985806528cd12ee01e85351c2e1d24101832309c203cc3a58733026215b46f684b70976279451b8a230f5a2094433930b118e2ff46038cb9153a18e40c3857901064742270c03d0e921d2c3998131040614d4261816502b2059c67a84e10ada37b425b84bb13ca288c3d68d5d20ba037451b85af8a06219c44388c517fa2fec7548d031afe313c5889485133e1db42d744e183220f0c2b882070f710f0e2b587ab042d0c8e29a8e17259a080c01e842503fe08040fe856d0ae236ec4f28a37144628d4191874910ce071c390800b0066138c1a383c309c2)) (q (ReplayFast.packedGroup 6 0x2f3c42e90fd0c6a18e4700899f0b6e15ec30388f3175e2de20e0c0fd006e140c01e81c103ba10a4215836d146623145fe8bfb1d5232e46818d7f0726217487e86350c72267c3ed801f0d9a23cc6048c1116ea291468b8b590c0e053c969858e86db00f40e081dd085210ac0ed803714720db43af897f0ece029c67a81670d3e35740668bf11c9d0db601e8daf006e28e424c80fd19ca140c3ce8bc9178e3aa465c8d03189e0e4c31c90fb23c2267c6a7801f07c6149c8f491b0838300f46d7856d01fa00dc281803d1b5e142c78f842b038228cc4628bfd157a3aa465c8d03072618e44cf82af0fb6237c366844d11e6069c604824715664fca0e0c037007a36bc51c849903820b463ce8bc9184a3fb20e0c75f12fe1d9c67a81670d3e09ec0648d5c806f00f46d7803706da27945168a29142e0b4c442892305a214bc43588c5180a2f3c39c85ab199e08542e186e71e3e15a43848e670382066c39e812d01921e743af827a8b5716ac01b836d145a0b4c50b88850a5e2794168886b118a2fec6278c0714d62ff465c8ea9124628a401e81dd266610a407e873d08563d4c31a8a770ad231945e88c39187610845bd890b1a3e271c64ac83f0c0d2f465a08bd122ee271a632c0bd1ba92f465a089cb0ece1d8c41a91fa968320fc4b54a778a5e0b44491933301fa00dc1b68a2d05a6285c44289e510d623145fe8cb90e7a18e431a8ea91ea600f40ee8429039216ac5148c05179e2ffc6d7856d080e4b5453b8233199a2d0253bc42b0392221443588c517fe4b546d98b1b104a17e40ed8739180a2f3c72e8c0714d6003c8b180110dce1e743af8ccd0ece451c134857b20de161c34c929d120e35bc4ee85bd105e22da2d5c03706da27945168a29142e0b4c49182d10a5e1ce4442886b118a30145e78bff1cba2ff465c8ea9007a36bc28585210a4e16ac2e1856d080e209453b45c3806e0db44f28a2d1452285c169892305a214bc39c888510d623146028bcf007a36bc2e1856c94ef0774999842901fa1cf42c991630c722c6c6c286e714ee1e7483791468b87333c10a86e717621cf42e1879d05021d9c0b34bb1837a08a47a045ab86da285c51682d30a4e1484285803713ca28a449182d10a5e1ce4442886b118a30145e78bfd19723aa400581591506101c2d58bb1033a1a643b38b4126662ee61128f40968303f439e859316812ec600680dd1cde032439e8593199a2d0631c8d850f3a1b0c9904a83807a45922d5c36d145228b441180370e0202cc0068a1705a6149c29088850a5e2794168886b118a30145e78bff1cba362c6038aef124616ac0d8807d00e2251c52c89c114ee340408290248b571c0494785e50bc62c6c6c2857f0af616aa39cc88510d623145ff8d8b180e29ac5778065014e33d464f89a3251e406c38080b30bca178c116857f0af61ce42908b1b1b0a16ae65485ab0d7d1ce6a6f8f2d149a2a3c6fa81548a5f0b44491836d145a0b4c50b8a2913ca00dc01e8daf080241742b6850b1e3e1ce49998117037e399c9f1852e8e73142c82e873d0a5e1c240cd8fb9020e076c8b18ccf088e4a5439c87170d311ce637388850ece41da297c88500ca029c67a8c9f1346065438086b5016653146038bff180a3d646c58bcf0bca178c3ce857f0ec636e2168c92306da28b41698a17110a28a44f28037007a36bc10d87670e7214bc200811b1b8e15b41d083a50e02208c78f82c505a253146848bff180a066c6c58bcf00ca33d43ce85e501b21ccca2c47399246183608c85b58eb64b0a297c36d145a0b4c50b80371246086c3b38a2913ca00f46d7860d014e371c35284071506221441288c7180a2f3c5ff8e5d17f6313c6038a6b15de2ff4754879d0e72090412192471066148429385b50a5e12346c28c1314ee23d449f460d86da28b41698a17006e248c10d8767110a28a44f287011046231c5fe8c0717f62ffc6028ea915de29ac6278d8b1cba2f3c3ce87390482090c5a092471066148429385b50a5e06c43064b419246086c1b68a2d05a6285c51489e5006e2d043b38701110a208c4638c05179e1e7439c8bff1cba2fec6bf8c0714d604c4684866325a600442d285a7173e329c56f948905ed2d064918c9f080e0db45148037007a36bc939819b02121c5c8b14a838dce08540ed90871d61248e01b8923053e2a0a58bc23304fd18f62ca863c9507077401e88590851298e0169202924700dc14f8922939f0ef406e80f12381268e41288230155248e49188591e3d25d65af94e2924b09ec38e82548f8309bc3e04923924624947a6492fa04205cc08f902492471ca41b68a2d05a6285c514803d1b5e388c49287c108521e2438e825724be22f476889230f8a3b8a492c29f006d0db601e8daf06da15c245ec72f0e4e385a1b6c0371f460db478f829f10b121ce6c48f1e90b308a40df93069007241c2dd4023804604a2372c143030d0db601e8daf06da15c22e1c75f0e521c9438e8e231e8206440c4818d199e00cc31f873d10d6166e6b9879c86db00f46d791b7081a150c442803713ea3c7c2858401080e1b942cd87330ea61d3c391871d0e3e21ac07e9063118a2ff46038ea9197229ac7a9863906da170c384c273266e34222e1c401081a21ac2a189f5236e22144628bfd197218d431c8c05179e2fec6278c0714d63c7c215850b04f6) (ReplayFast.packedGroup 6 0xf46d785710ada28e4203840107ea20947128bfd17fe30147548cb91a062f3c384850301fa43ec97c91e11ea621742c983930c723f3c159896d18722d54591895d0b1e3dec2d486db1fb91c261f18043006e080c01e8daf0ae228e45f1809583ba076c2148e6f037e47ca021c203007a36bc2b683e3006e0634433820313f6101c20083f50e12288c694888517fa301c5fd8bff157a3aa46818a6b189e02543a380fd0a0643f47a990fb0b260e4c159873925aa149c6ed88d70086329239ccd1123d2091a04ac22901291c2601e8daf040615c2168c74d2049063610182d10d5240ec384818d261a0f8c16886a92076101c412803713f6086c1fa8887080221a44608c0715de1c24032901b251e029c5fd8c4f17fa340c0e494bd040a1d2428190fb097642b43af932525462c72384c3e305a21aa481d8407104a00dc4fd821b07ea221c20088691182301c5358bfd1a062fec101803d1b5e1d2485694c3089a140c87d819d026237646ed80330392077413a84290f6610ac3888b1b264a2e82019c6a9033a34243a48ccf0efe00cc70b872d0c7d0b46101803d1b5e0b44a5e85c38b862ec466745c381322ee467a42d18436080c01b83e313f600f46d7873f089a0b4404c80a719ea023464f89a31a121c042e181dd0e1230145e7879d0ebe2c5a384d22d07ea4034821835e8b871c044fd8e23050203543af879d179a343491683f5236e40f451c89d2889b421c0ed815f04f10b46168820315050b4601b873f0436080c1f189fb080e10041fa882510d2140c44388bf17fa301c5ff8c05157a3aa46818a6b1b162f3c87e899b23c243ec168819d026234240088fe3099a3cb2168c21b03221a94380879d27921d7c3b0827f173e086469180f70d75080e01b83e313f6150c29f888504060b442008197216630145e7844d04361aa435287670e121c0439f879c889b0b4420082030a7e0f8c2a18885006e42cc5fd8c4f17fa340c7548869032e101c78f850b13f600f46d785c30e761c2407e8503290a21741c9899f21f6317415788df1a3e25e42264709a74a3c7a2e1c2d10802080c29f83e30a86221401b90b317f6313c6038a6b17fa340c65c8bff080e20940cb8f1f0a1627ec357869d2582170c3a690228b8721a407e87470b86370c218c8d725a90b46101803d1b5e3c7c24c842b0a7e0f8c2a188850a1600dc4fd8709033603748d082d110ce1d1c21886af0d3a208c45f8bfd17f62ffc65c8c4f0c6a18e459385fb0af631746a7912b138e1db45b891d905de1fea168c0dd110a27ec10d86a90236371c3b387010e7e21a428182d08e13080c78f842b0a7e0f8c2a188850a1600dc4fd8065014e327c4d194c5180e2fec6028aef189e2f3c80d870904361aa43b38d1f254624246c28aba8e130f8c4d18c9f00ca14fc2a18885006e27ec05394c5180e2bbc80d8bfd1a062ffc10181951e3e10c438485c31f461eb48114709993e14fc1f18543110a142c01b89fb014e53146038a6b040610c434e92c110ce268c0328aef20362ff46818cb919ea02cc0ca808d0a7600f46d785770f4e1eb43d78f5920ce0f0c1728f8322b203e4654940c8863150c01b83e314723e8a101c03d1b5e3c7c24c82030e12068a101c7f1007a36bc78f8499085614fc1f18543110a142c01b89fb080e10048598bfb180a313c5e7820304361d9c68f89cb254624244858d8523b2455c37b879c840722148598bff1cba2fec6278bfd1a063aa455e8869104a27ec39d8739033a4df467291a10a0643ec101948510ba0e4c6a786e721fe0acc3b38763086246c23f8c03d1b5e3c7c24c853f07c6150c442803713f61fc40d1877f0ad2101c20087910f722094434874d0e921c8c38888c104f62ff45ff81c91a064b542e147f18a7e0f8c2a18885006e27ec03280a7193e268ca628bfd180e2ffc6818aef20361c242b484011eca1d343a485c38a0621a43a385c30fe11c261f189a3193e019429f8543110a00dc4fd80a7298a301c577901b17fa340c5ff803d1b5e3c7c24c903b20ba4e1443387f10e8e140c2e1ce41120e0b942d487fa8933056467a870887c712642a1853f07c616ae01e8daf146e4d2a24cc03d1b5e10342b643e3807a36bc206917507c5119e64f834506ca333a1f1c03707c621a48b0876713d6225401e8daf0932008439d879d178e313c951840d1a3e241c485937b1b0a2a0c2158f1e87c700f46d78499081a008401b846707c62a0c2858f1f085614bc0b3869f270914be39d89eb0ece22543ce8bc917a62f345e38cb91a0629ac5c98c4f2546347c4e5852f1212241c48589630c7236cc8ec858713b914be07d88950ece1cec4f58d1f1212242c72084ff06fa41f41de80450771119e01b80210e7600f46d78499081a27ac1ea91610ece22543ce8bc9179a2f1c5e58cb914ce313c72e852f01ba45d468f89cb1212242c4b1856d074a3c7c162842b1052119c87f452f972622543b3873b0c6a18e470085fb0af615fc8958d4f18ba37ec0a783b11f5220445f543e3806e008439d840d13d6070443a88951c4107060e08fa2844700dc07e8ce50a0600f46d7936d06da231474382231d5232e41c990fd0c72380400f857b0371088e5e48c530b6d06e607e8503157a340c4cf88f3181230445598a57044606e4123436d81fa140c5fe8bfb180a3aa465c8d03189e))) (q (q (ReplayFast.packedGroup 6 0x2a4c65c8d15291a18d20f8cccb0c7237e469e41c18e7603d4434879d17922f4c5e38cb9153a313c31c8e01030e15fc2bd813b195205fe7ef91dc825f00dc02180210212079c0e081f1025e03d44348ce502fe00f46d782030dee0a7c3cb831f0612019478d4203806e010c010810903ce07040f8812f04060c7e35380428613085c10a81bf05b30774214420381ea050c44a87670f3a2f245e98bcd178e3aa454e8a6b1726313c6ee81872956376c034907c825f1c0409741f18086008401b810903ce03d443481c119ca05fc51b8eb9028622543bf87b91486020c0c38a9515263aa465c8d151afe377431c8e011bb615ec6fd8b1b0eda2e820e0c17f0086008407a80370e661cec3a38741146e3d7c75c87b51486050c44a875f0106061c5898b07152a2a742fd8ea927f644aa0bfc021006e05fc399873b0e8e1dfc51b822912f6234a0bfc043004203d401b88690212079c672817f146e070447293b083831c4401086e701ea21a466f88291fe615ec2bf877f03722dcc5c585e30c6a16842fc81c1030e04c40a1869b1add0706414886900422a5454b8ae920362c6c8f48ba10b46170ca47417f8042079c07a86e7025e05fc5828a6b038201a403a802101ea377437381830d4e2254a7f8ddb063e3eba0e0ca9d030e050c353417f80421b9c0978bd30f3a1d9c353412f81ea21a4672882901063fcc2bf812f152a2b9c0c3901b251e513a097c0f510d2020c4148ff30afe15f46728ea91972377431a812f03722f4c0bf879c83732a7457781872036513a0bfc57b010620a43b1914719962c6c09d901b232e061a097c0f5026a0d2c2ff81871f9e2a4c54c8d15179a0edc1dd89c30f3904260108043006e00f46d79205146621a407a81090a16150c78f853f0a7610ac09786e70e261c5439d89eb19ca06e404180db037e3d24114825504a21c7c39081c12406237c47d894b03e205fc10188530f961f9c1b58129004600247338309039220242d0836d1972340c16c86390c6a38044ca81350bfe15ec0c387c319622dc454c8d85228e245c599436d952a2dac5e481870bbe1e7409d81351f110dae4f5873b0166031c34585a105b22a545b58bc9030e177c3ce813b1f110b6665c8d030c6a38044ca883f1d49080e065836a83e31d9c7e541c1805a0b643e289be837328cc2048dbe825f042478f8a33007a36bc0f88a33007a36bc084854319c6102490280430a7e14ec285802101ea00dc52382171bbe09ac03288df025e3e5412889eb0426364468c8e37120a22e47938697028637a468f412f804203d443485030e8e06e454a8a931d5232e46818d15072618e44cf899d003e0ad44f589af025e3cb20dcc187053e04be0a18eb8821328cc30840db853e1c4a04ac7131b35010e01e8daf008604bc04a840d146615ba04ac12f007a36bc04a89e50ae1025604a836d025e00dc02181e510d235b40864095808607941b6849b038204bc01b80950a0621a401e8daf17fa301c5fd843d1d5232e46818a6b189e029c87e821503ba10a42159163046605642b8810d04fe28d4442875f0e4a1cfc10192a3133e4864362836f068e036c06e8109072618e4656801f0371126e097803d1b5e1266203856c887b010c0f2836d012a00dc434850317fa3aa487e812f007a36bc2b8810d146a10f4101807d00e2467a21ec827180e2bbc5fe8d03008607941b68037012a140c4348a35143a1cfc90c899f04061bd43748b211a2e2e845978c0924964e8424d845307c746cc479436d825e00f46d78222838304bc04a80370086079401e8daf0dce1c4c0e089e514662874101822387ea15b2101c73f0a0621a444288c517fa301465c8d03179e267c3ce87670ec6086c2e180fd087a237431c41c18c2204be04a80370086079401e8daf0a16150c78f853f08560f8c2d4812f1bbe1c54111873f13d621a444288c506da2fec602821b189e2f3c2db412f812a00dc1f1873f0a8627ac021820303b600f46d78f1f093214fc0f28869146615a444281c10436421c3b3812f033516a604a803707c61cfc2a189eb008614fc0f2850310d2237c4cf822318922214a1c43e38086080c13b803d1b5e14fc2a181e5006e025428188690b5628d438989e9110a23141e18de08407010c01e8daf07c615a410187130efe5332101c0370086079443480950a86080c11189e90a7e22144628bfd034e1cfc2d4821b0b8703f48d845a9812a00dc39f83e30ad2010c0f288690a7e3c7c10182230a8627a444288c5180a2f3c5fd8c4f0896142c01e8daf0ece04bc2db8eca87c7010c0f2803710d214fc111854313d222144628c05179e025401e8daf1f4628d439f81c104361d9c09791ab0f39088e021840d24ad04be29f8543112a025401b873f13d63c7c215850b00860794281886900ca029c64f8223104e26cc5fe8c0717f630146818aef189e2f3c68f879d025e0b848854223812a00dc39f854313d614fc02181e510d2008420681c0840700f46d78f1f093210ac29f85430a16010c0f28037012a140c434936d199e291c67a8c9f0dce1c4c4f5873f046609ec3af87890f3a22545e48bcd1a0634344cf922d11be00845198222812b00f46d780951e3e06fc1018e6719ea041474e420383b609ac9ae4095807a025401e8daf0b85063632b85e28087063401b80430e760f8c433820313f6) (ReplayFast.packedGroup 6 0x21a428180f111922ff46038bff157a3aa465c8d03153a362c1c790fb030e178c2f28131017614bc023868b19961d1c97c86350b461aec269901e8243006c0218083013e036c412803713f61b9c02786a7026213843a482050cda504c810868f0c125314090863f17fe15e4364cd8b21311a9e01e8daf06ce1a2e00d80430106027c06d8825006e27ec373804f0cda1a2c43380f30e8e3fcc270857f119204ec09a8bfd180e29646548cb91a062bbc5bf86352036181ca0691288d173874a0985a1298a48fc2f1466d810620944fd86e72866221c0a18bfd180e2ffc270946d1a062a745778d8b1cba061c80d85e30bca4f24701914301be090411f85a3000e32a46bd8c17163626644b28c808cd322144fd80f30e8e1384700857f0af64a2c6a786d9173d138643380f31d99081601e8daf06cd006e102803d1b5e1a0c021804f0036071e14f87108037036c38b80db013e208c102803713f6010c373804f007a36bc3bf801b28662ff46038bff1d52340c54e8d8b1cba071c21484e1085621a428180f11ea643f41c9838f10ba07042e18a4d148a0dbc61c8acd0c234a6416041c78846077470b8281046640b40bd81c7199d006e125910701b6027c411803713f6010c373804f10d2140c07888c917fa301c5ff8abd1d52340c54e8d8b1cba0e4c1c790fd10ba43ec0e085c3149a348c55a8aa127e6006c123874720ae288c3e7836e8b8701dc00f85e486df32a48f38ad512160b043ec893e840b027c01b80db13f6010c373804f0a16150c78f853f0856221410288690a0603c44628bfd1d520e4c157829f0e2253bc08490570ad200f46d7831f868a092e3bf8a5102da1eaa102cf1f0a86036c04f8037007a36bc82283fb058a28e43bf866914a21eac06880c70a99036e02180db009d080e01e8daf1d05013e04f8043006e00f46d7831f10d2013c3738203049608144f485c30e761844114866d03ba08042148f4904a20dbc2b8812912a2298a336c2291c463d34985875f0b35184651c85708b87080c24d804e840b092c101804f063e027c0218037007a36bc5f181dd03b6080410284290ada0434114878b04aa09448c5836f0e4204a4016920311fe1f1464789e30796104c813424b840652f41258be2878f007c1e345b78d9216ae471899e8b534c7c93686df16a64514645458792124762297c181248e0e4c1c7801f017649ba1e3c0ed07250b2e3bf8f4c849700f41258429297a080c027809f008600dc6d7856d0ae2126c51c894d04521d448178e230cda095c02c925f078d092ea5e803d1b5e06fc73382cb14de44ba101c03d1b5e3c7c0df8203049652f4165424b809e3c7c0df843d006e0c7c434809f0a8627a429f8885118a30145e786e70e761e743b3824a887b08a47ca424b863e010c07a804f006e21a404f854313d214fc44288c5180a2f3c6038a6b17fa340c65c8ea91a1a3c7c28586e70e761e7431a86390ec6319412588df0d9a480c59182af16f23cbc1c6424b93d21b9c4ca89630c0e2de4591857b0b0e1c544ae880b1aad013e021809f063e00dc434803d1b5e0c24032804f0a863c7c29f89e9110a06fc52394bd04d603d412a8251118a1ccc0118bfd180e02cc7548cb91a062a7457786390c6a061c0a1813b04960abc00f920314b2237c5bf8f80849701941c6834d0756181c5bc8a4d0afe162c055895d101e0caa027c03d1b5e0c2418f8043009e52f40fe824a86df089412880c704fd092e1148f4904a2462c0638022809f00f46d78309148e3ca40df8429009e0db40078921018e092a1b6c43d0611092e38e9024809f291c1408e1703be013c1259024863f010c01e8daf063e15b41fd836d09360c241b782d11e521dfc057c0af04f90b460ed82d089371dfc7a68395845208047ca436d807a36bc18f857113ca15b41fd949d0086027c1b6810d110a0e5438a8083298a08a46038a9d0936076c785449b8452388c7a681310e3a45540c34395863e00f46d78309072a076c21ec04f0452388a1cac03d1b5e0c7c1b78309072a003c11293e929ea385a1cac22907290dbe0858ef103be084c0ed82491c450db604f803d1b5e0c7c2b8803714720db421481dd17c50db604f803d1b5e0c7c2b88037147206fc932822918650dae7789024863f00f46d7831e813f00f46d7809f080615dc51b8043053e027c201803d1b5e15b418fcf1f037e09dc10182cb8452249213bc1db04d630ca101c2730f81027e01e8daf013e14fc1fb856c83e31b9c3ce409f807a36bc04f8543144215c2097cc3f12d9027e097809f2011070609d806b030d042607a87471ff621a47548cb91a0643f41c9885d0c7218d487d801f05822b345ba8b35148a345c30388910276496a04fc043053e04bc084809f273e008401b8109013e1b9c09784091f4621a401e8daf03e2080c2158e690ada09dc285852f0381080e01e8daf1f4107c6204803d1b5e07c47338fa083e31024084803d1b5e07740ed8429001e0b2c38b8e348383042402182251502080412a87170d2e1d7204fc12f08123e8c0218021006e04240f380f510d21cec672803d1b5e0c240328a51013e02ac74680b3044a346c8108a830a163c7c3c4842b037e09440e080cd03e2238c2bd86391fe632e4408836d06d616844658d6e83e31d8c8a38b2316422c6c5bc8b5f03e204ec1768187152a)) (q (ReplayFast.packedGroup 6 0x108461885291216272441c89cc807b00f43a980ea8407241467c40eb803606e412d80eb007b00f41028898807b006c01e820305121df2101c03d0e3a006c0dc80eb04b500f64b88a170406081401e4203840608e40dc905319ee006c12d81bf0e2e1d64856819704b108e650b8711265a0816144801a840706e400d825b142e33e44d887fd124e12842b841b9827e006a09cc34d10f60ef2099d279011625dc1f48f012065043609c813319510426514857081d7285c35589a7135633dca2988fd12f9037e8118e8b042502be9d3856c813f1504a4e404f856645f2021cfcf065500f63a589a6806f219c4fd8cea803700f46d7831d0036150c511857080370c7404f80430212006c0278037007a36bc4f48203110a02bc032808300ea01a410a810d03ba002c059842914b232a42158b7f0dc61dfc1198bfd180e32e46818a6b055a219c07987470c6a18e407581312042376c06f80f18a422c6a075c5790bf222144f4827f0a16037c34a86070d0e20bc6ca88b681bf1d1c0a185fb077e376c724940d1d7502be04f8203110a00dc4f4831d0086042400d804f007a081405781c903ba10a421580df0a1609cc075886701e61d1c4628bfd180e2ffc65c8d03153a2bbc53586350c72061c2fc85790276050c07886950f721a1c2b48a351b2a209496a88b7105e212c0dc832b07720abc00f91e7073903c6079888513d2219c4628c07153a061c0a1813b0e8e2ff465c8635017a18e45778d03157a0b642bf823914b248645bf860681d7142c44287490f6a1ecc2b48a350d1e42740a18c07153a29ac4e7818681bf00f405781dd085210ac0e4831d0036027c02182050406221401b89e90212013c13e827f04320b3c41394c517fa301c5fd8bff157a32e46818a9d15de0b643a487b50f6628d434792d502864c940c380f101be03ac120823f288e4864724912728390b66413886701e61d1c2708e010c72070409a857f0af629146548d25159a091c281940d05c25002167c31d0036010c102827d04fe080c16c81430d2a0b3a0dcc0f305ca456427781b90b163f3a16cc31d013e010c1018885006e27a4027832510ce03cca33427d813e00dc4f4813104fa00f418e809f0086042400d804f006e36bc2b88a35104a1384156c6a126c909f601e8daf0036077c09880af03ba080c08481db08520c7404f8043040a221401b89e9009e209ca6284e1180e1d2454e87b3030e1a3c078817b1b22034410b8447074502be00d8043040a042401e8daf1e520854057801b007a36bc523831d013e010c1028203110a00dc4f48109009e142c78f842b088e112c13e8569146a20944638bfd180e2af465c8a9d14d60ab40c383bd01ba03c479542ad813e042418e8a35104a006c01e8daf148e069c10a8043009e00dc098814304f60f7410c82330e462a8c3d9868f10ce03cc31c82470afe13bc0dc427d93d21ed46ef87490e46209413d813109c1080e18e801b007a36bc29f827d00ca080ca4e427d821a05ac11993668407010c02780f1006e21a410182ad180e2a740c381090086013c078803710d2140c10182ad17fa3aa41c982b3071e02ec13e42ad813e00dc4f4831d021223244628825110628d463b427d8a7e0814098827f043200f41018daf003609f40ee8429063a027c021804f01e200dc281886913d204245fe8bfb157a3aa46818c4f0726491c15782ad146a43ec16c8869071e27a4441813d14b232a435f8af70eda53aa156c043009e03c401b850310d2080c04f89e9063a042400d92090f720ab409e8694840714fc04f803713d20c7402181090036013c01e8daf0106209c1018429293a21a428180f111922ff46038bfb157a3aa46818a9d07260e3c0c382af056602ec098930d0392081413f82190ae228d487d829f05b30f744cf824711be31ea14fd3252569081618e877e840700f46d7801b009e108c33a410d842a458c16c4109809e010c0849045021a0a7c51a410d8086013c14f810d01ba042410181c7a5ce3c7a086c09f038e04241fd8d99110a043452880b300ca41144f280430036013c01b87c91046231c5fe8c0717f62ffc65c8a9d189e362c0e08187028615d41ee82051c02080c43386390a1615fc2698a591789080e084820289a715ec41188851a9e1dd436986690bc5081602181c7028615d400d820487bb1ccc3a383dc821b441c084c043013e071c00d804f006e00f46d788690a0603c4084821503920774214842b22c602cc18e87c90ce60434a19814313f62ff46038bfb1d52340c54e839310ba3d5487d81870382004c52c8a45187e1afc56693250c210c76021829f009d043600d81090086013c078809f0f9219cc3bf8a350f6a1ee435c87488213010c02780f1006e140c434809f038e00f46d78065053e042451a810d13d222144628bfd180e3a7c6818a9d11be061c4cf81430e8e180a086c1090a860432084c0430156013c04f803700ca0a7c078850310d2071c00d89fb134623245fe8c0717fe3aa46818a9d1cba0e4c1c7885d030e0eb409881430aea04242a18a230502415c18e892a821315d428188691a0643ec3e78109040b1a3ca0c41c7807a36bc0abc53f0d0504860038b210dde170a00dc043009e006c0e340db800e29646548a8d0f86424c43f81568037027c06d801b104a00dc4fd80430dce013c041829f0242) (q (ReplayFast.packedGroup 6 0x72445f8bfd17f632e4681932518ea370c72085a5120e0bcc5d24089807a006c0dc825b0112327c0a288b1218a1a720a2c1b90112327c20384b7007a086c433801b04b627ec2958885118a301c6028a6b179e093c99f81a3026241e41df802d281d022601e801b0372096c4fd88250112452434e824f14722f348278d0d1c49022600d81b904b6209401e821b10ce27ec4648bfd180e2fec5ff8c051d5232e46818a6b189e362c5e7824f029614ac44294811ac602241b487330e761d045cf8ba116c60b740bf91210ebe05143d98ccb1a461b9c03e8d3c85bb15f4437408993f6209410d886711922fec62788850a5652046028bcf180e29ac5fe8ea9014e022416e937d0ed60c4480c8ddd13960e8e48591d886d314ac41289fb110a358c43388c917f6313ca408bff1cba301c5358bfd1a0632e46868369074626544cf8d57136e13fc37d8941090247621d1c8e111c62e7c89081451996348c07d863886d314ac41289fb110a358c43388c917f6313ca408bff1b162ff468191f72546272c483890b1c8213fc1b28db323b205145b18d230df6160c63f424f8372086c01e801b0d321a7486e876b1055052e0dc816907ea086c01e8fe5270a037497c85030e8e259485540898436219c41280a713f614ac44288c117fa301c7548aef14d60b740ce937d1bba3d541b2814b028a02241dc838d05c24792044c21b1d52377405383ab049e001c8f38a790112406a127cea90e220acc194839308ee140c10b824f28490d964fd8867104a22144608c0714d62ff41de83bf1bb604e41718fcf23ce162c43742dd910a20940989079077a0efc09c8dd900220d2c1719483000e29e40444241837212dc20383d0847306e4200811b034906ce412888313f621a44608bfd180e2fec5ff8d7f189e39740d9421383720fd47f441b394d61dcc2958151258247dc951948113963f4c1de8ddb120e38fc1a580eb0cca373c6d192b10b1a21ba075c34b23ca535c8538b7908422c8c27f848d036610fa01ec01b0372096c01e8213048203ac200840d04720a160a88773104a22144f7852b1ac6231c8d18c0717f60b945358c4f077a04e46ec948113960d2c14242398482006c0dc825b01d610344128213007a22144f784010a56086c11c886b0ed623144ed8d6317fa301c5fd8c051212241c7548a6b189e2f3c4e58311173e0b740a28dd485bb21ac16e8d23108203ec80a43118dee1cd43ce42dd90d60a141a484c9071e0ee41c580fb23d90a16412896b187229344ae8b2311ce163461b40eb848200f400d82130a5603ac0dc825b050a15dc4f28303145e2214412876b118e358c6038bfb17fe30145608a6b1afe313c6c58bcf23ee5204483890b05ba086c8c990dd0f3a1cd45cf8b6318fe15f466589dd028a0d5c1de42dd8a561dac4e58151077a198406184d1168230e461e8aa91572075ca3b428581d6006c2bb8289145d090607581b9080e15b414282410372327c203821301d600f400d825b0622464c3c782dd199e0d942aa84691f210d963a994b309b2136c12b87310232213430c42dd862203ac0dc801b1cca101c1428241193e084c01e846b0aaa0d1421284d7279a0b747c887c518f10c4600d8285048206e464f840701d6119c235834506ca459c02e8f90850b06e420380eb145e15da120c1b9080e00f400d82130a5603ac12d9393140e1dac86e888510460904261856d09b2135c14288bf180e2fec6028a6b189e2f3c8fb948113961e74483890b05121ccc99a8257023239bc39a80390d7e2c8c52d8c3905ee473c4b5428585120a1216cc9dd187625aa142d3cd10d631849ac4241842600f400d81b9193e101c075856d0aaa11a41a142138372084c64f83f501d60a1400d4213803600f40dc9379145e1dac18189e507ea03ac12d88250ada142c78085390856084c053831d2206066c0d180dd0d32220c1448117037e399c9b48e6f042e072445f80390dce1d4c5fe8c0717f6301412a8ea91582313c5e782191a3e52044e5879d04ce242c39a81470d7e29646c282b309920e4a109c1b900364de45178213051203ac0dc83f51dda43ba109c1b926f228bc00d80eb07ea15b4780830304b6209401e876b13ca0a240dc801b21ba096c68081bf20463a2c38b821281d706e46d784b7094203ac04c8cf5011a09041fa8533198a0da463e83da848306e40758cf50166006c12d84b7014e20a40328daf098611dc01e82d913de2214a628c0715de32dc19882af0ce103ae6d784b7007a06e400d8241080203ac181939324624de46f693570226136c18840eb848236bc26184b7007a006c0dc825b13de20940758a2f0472413c3b988830a5605446b88c0717f629ac6bf8c4f077a19844e5884101862d041ac832595f230fa075c01b051203aa18ec6a51fd10906075801b04820a2425b82d9003606e412d8825007a27bc6d784c308ee28bc86f8ed526f21dcc4418151245a14ac6038bfb17fe2bbc5358d7f189e39741de92a913960d2c4b08cb7134a174c93f42d9803606e4167c303272609f62069108848303ac00d82890e9508e60dc869d20b103ae3a980ea845f05148f2832907560e32075cdaf098612dc01e801b0372096c4bb822f04ae4cd406e8119134e27941818a2f0ace2094435876b09c623241a38bfd17f63aa4627838d071e0ac42838b39166e) (ReplayFast.packedGroup 6 0x54404f803d10d2096c4fd88c517f635fc3308c0715de2ff465c8ea901ba39bc537811903be3d5401c805904821cec2fe89a108ee4d1c31c8015196d03063a690ac815f027c01e801b0372096c4fd876921ba34042f2879d0af21cec31f409f8372100404f80c1022e4e1413290ea813f02240dc84011b32006c14481b90802022404f84b7193e091204fc1b9011210046cc801b015e1a9486e809f0436221c3b4811b007a096c4fd94c5180a2f3c3ce87331d5a095c67b8cc2815f027c04481b90802366401e801b04b627ec39d8239078203040578477096e38945ff8c0502fa39745e7888710f61a6486e8c9d0f3a472c7c290c6815f06e408b8401015d0f060dc84010112006c12d8825096e09161a282c519ee15b20bec01b013e06e4122869902a202242008d990ed208e401e873b04b627ec6038bfb180a29ac6bf8bcf296a198c330879d1ef60c4414486e70d7e2c8408b8af916be066c132817d0072015c2dc82150ff236bc26183dd077509960dc811708023be2122c239011206e42008d9900361ad47a24239811206e42008d99007a1cec433809f0036096c4fd8065014e33d464f89a321ba1ad40598ceb17fe30146c58bcf0bca178c3ce857f0eca097c13087871b72468a06fc911128d027e00d8089037210046cc82890372100404f8f99279903060dc8401011208146cc4089807a006c0dc825b01be1004060904f14720514354801b0372096c01e80df0182413c51c8401028a1abc41187ad0112220c3b989fb10ce22fc5fe8bfb17fe32e46bf8c4f1b1608e412280dd1f72045c01c87471f06370c2d29481264a099495442459a0632e40dc8401007a006c12d8e8f03361d1c0988cc50cc6198400885a70b4617f47198ccb1b86238c37d90fb048a1b4211cccb900361dcc01e81b904b6019467a819501663a3c3a38239029a0f042f185e10dde332a1e0c14d0e8e32e432785a3199618ba11cc6630cc2169c2d18ccb1b86179407c86fb1c6505167f2943b020e33d2060c0df0112220c00d8773007a06e412d89fb0a5605440758c9f0182272c62b8b931a1a198c2d081450472219c45f88230d5e490211cc1b90d5208e20a2c089007a006c0dc825b01be03ac25b8401028903060dc801b04b600f404480df01d6327c25b81510802220c3b980c118ae2e4c33083c10bfa08e40a286a88783006c0dc825b007a022444180c118ae34341e8877302a22e4c330866318b629ac4b189650a56037c20089fb088e0f741e082df0ff24d1c65888bf16fa11aa223caf315ee25745be87eb29e21812060c03d12c6259400d81b904b6022406f80eb02a214ac441877313f647dca408907121603045cb8d7f158229ac5fd83d113ba1f0c5558a5b15f2111c0eb82f704ce0f0405f8358888f00f44b1801b0372096c04488830ee627ec8fb8907018235fc5fd83d10f862be44ee8ab7172e29ac560896501be03ac64f81510a56100401c80051f720d640d283c105be01249a38267117e0884433836985121aa2060c01b0372096c04488830ee600f44fd91f71216241c295948112c6259406f80eb02a2198c3308469155e111c5878d15157e2fec1b483d11b46075c658882304ce2df445f80c108d7219c3024469807a006c0dc825b12c60224441877313f647dc72589070a56520406f80eb193e12dc2008b670f861afc430881707a22ff41b485b90b021f74225c2af0689111e52d8af907ba0f0402582f687bb030c1ac43d193f6218440b88be86d306e400d825b007a022406f80eb193e12dc20080390b4e3ee40d286af028b28e42bb40eb82a214ac441877313f620946b191a31c4a0b941708c0717f629ac6bf8c4f077a198c33092a32902272c41f80c306b22bcc5b08421149a25742dc82b70b0a311206fc0891106006c3b9803d0372096c4fd886901be14ac0a888c513b63f4c5fe8c0717f62424483890b1d5229ac6bf8c4f077a0efc6ec86630cc2272ca6f8e3f028a03ac1b28ddd09fe1894588414585be0d2c01e801b0372096c25b8407193e0cec17b912d055e2b6c5ae8b9b29ae162c62240df811200f400d81b904b60fd406f82131fca03740a58145096e327c0d18161198a093e016802b2781052e0dc83f51fca4e140b08e6e828b220c43489fb104a22fc5fe8ea91bba2fec6278d0319721dcc281874721f652141c9863910660da4159858f16b249d206fc1b907ea00f4044801b04b6051406f84771b5e130c0a58a391ef9052e441886913f6209445f8bff1cba2fec6278bfd0ee61abc3548bf7193a0b746a783690a5213fc58e40df811200f400d81b904b605141fa814b14721ebc3d386af0f5a1aa4127856d1e0206fc06f4369910627ec41288bf17f6313c5fe8d030ee60da44e694811a9e242c1e84369910627ec41288bf17fa340c3b985230a520da435e83d18e8239021b4c88313f6209445f8bff1cba2fec6278bfd1a060da41e889c5132e242471e43d1930226e44a0893f091a1bbc8ec4369910627ec41288bf17fe39746c58bfd1a064864720912b0dde2fdc0d885e2849f220c43489fb104a22fc5fe82dd17f6313c6bf8d0319723aa43b98503078603f497c90fb0c7225944198dfb0afe14a40a68234829706e49bc414598c606e464f84b7007a21a404488830036096c4fd8a390f5e1abc35494a3042a208c07e87470a06))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c43480890036096c4fd814b040a232441182890d5d08164fd8bfd06d205f66818cb91d52140c434874701fa05f20a5c0c1007a027c057850310d2022400d81b904b627ec109874701fa052c41188c917fa3aa465c8d0302fb0e3c31a90f525f2030c268896d064a0d6a0a5c1b907ea3f9410980c1015e027c044803d0036096c05381a302c23314008802d0056052c25b93c0829703f43a3850310d227ec41288c917fa3aa465c8d03248e0e3c31c90f525f243ec2689006818300f404f80af0a0621a4044801b0372096c4fd821b01fa052c41280c107ea1504459816907c20d1c78440c18296027c05781b9043603f401e87470a0621a4044801b04b627ec0608205144605f401b8bfd1d5232e46818f5321fa217431a92f912da181c5be8c3c82fb1e0438887b8829702bc00d81b9096e101c64f80c1267e068c83c8163049d0306144869c815f08e404481b9015e0fd47be8a230296006c3b480c10d6a099422340c1807a006c0dc825b13f605f4412809f10d202bc4648c05179e301c5778bfd197203040a3814d01120fd47be8a230ed204c42a080a7063a066c39d831101ba15b47bd86bf0c7211dc52c8015293105f604480af0a8205f2060c0c1047302240dc80af02d20fd44598eff05be3df4511801b02961a6486e854107c200f410d873b0472027c434825b13f623245fe8c0717fe30146818aef1cba2f3c3ce875f0eca11ac47186bf051612dc24091ca851702240dc80af07ea0a2a240c9051262278c197884f09be01c403e920706e111ae4fd8995191611a64b09094818302bc04481b907ea3df45118541007a027c434801b04b627ec3b480c1088e1cec0be882511922ff45fd8c051a0635fc5e78f7b06222c8c61c824110f217ec3304447803602240dc80af07ea3df451187690a8200f404f886904b627ec18e882321ba05f44648bff180a362c72e8bcf191625243ce845503621cdc70185e30b4650c2060c01b011206e405783f51efa288c3b480c104cb06e404480af07ea3df4511801b063a437412d8823023200f4471809f10d227ec4648d0117fa2ffc602916b1d52362c72e8bcf198a1e740cd899100ca33d42f285e3016616a400f8c508183006c0dc825b007a238c4708089015e0fd47be8a230ed2052c2a0809f10d227ec39d86b502fa20944648bfd180a32e45e78f7b1a2e03045a986350c5e03ec2c7417d83720fd48bd40c18372022405783f51efa288c0a586b5014e00f439d801b04b6238c4708769013e21a44fd8a0f101621fc45f8c0717f630145778d7f179e198c3ce85b30ff21b9c49d8e3329460acc19440af807a027c4348089003606e412d89fb015e03044438151118a2ff45fd8c051a0635fc5e7817d0d4a1abc39d876906221e7433186611ef652d45918c39048223845078265126e0f02132c5250a3e38f2120c869132a267c276896c82fb027c057803d10d2006c0dc825b13f6030444388c517fe39746c58bfb1afe2ff468181510112208c122817d0a4a147c71e82650ebe1da451186a904820f4437386fb0f6a1afc3998d8509fe267a1e8ce3d1292450c0d88d850bca15ec35f4265803600f40dc825b13f603044438151013e21a44628bfb1afe30145e7824502fa147c2928e3d10462ffc72e80890cc6169413290dd0f3a320439b94ca84cb0304057801b02a2221c04f803d10d206e412d89fb118a2fec6bf86630b4a1984122882317fe39745fe808914461aa412094b505ba283c37d92c6848b1dbc6e6417d813e02bc01e8869003606e412d89fb0182221c4628c0714d62ff40a8808902fa437437d8a230d522e7c12082dd224105f604f801b01820544057803d10d206e412d89fb110e23146038a6b077a0d241a58823234604e46028bcf17fe39745fd8d7f17fa02240be8a230d5209048a182dd1f9d09060dc84070ae505f63b486b50f3a198430287371a690306057809f007a21a4044801b0372096c4fd821b0d3208e434e873b21ba23245fe8c0717fe301465c8d0314d6362c72e8bcf0f3a1d9412f8261027209141e092c711c22c9c2be8dd307021f72057c09f007a21a4044801b0372096c4fd80c1015e086c39d817d047223245fe8c0717fe30145358d8b1cba2f3c3ce876504be098409c8241048a099420382dd258e0f0644087f9234509960dc932b270909162f18c870af600543c3857d0d7e468c7968a7f007e021a120c1b9015e029c12085bf27aa39bc83c81bd04b21c8c0e64241807a006c0dc825b13f6022404f80c1015e08e443488c9180e29ac0be821b0e7630145e7879d04be09848c9840717fe39748a182450ebe09043404245827221d445491a3077a1f3433e4241837202bc053801b007a096c4fd809f0112030410d873b10d208e44648bfd197217e431785790be108e600d81b904b620944118407232505f604480c10372006c12d86e721ba4ab473940af8112030404f803d10d2006c0dc825b13f6221c0a88769118a2fec6bf86630cc2168405784071ce605f20f8c83f13c105f641285f9110e21a44fd88c5180a2f3c3ce8d010e76046432140af803602240608769110e054404f803d10d206e412d89fb118a2fec6bf86610bf230145e78bff1b1602bc08c817d0e7607c2057c0890182006c0dc825b034a019405389a3015d05f60dc9385003602240608769110e) (ReplayFast.packedGroup 6 0xb241a242139c261a647db8113280507a683c81a2837316fc0f141b3803628742b88c69095e089c1288da7001207120ccc3bf09960eea0c9cb570e061be45fd8d7f180e29ac5fe8cb900da01e47198d230292198432f87930b721ef4172858f077602dc318414b90d62e7c5d08b57029617eca5b924a829718d431780fb0d2503069e9841b1c6102be3a886a502322fec6bf80af033a04c468486610b2a0c8a057c11922d2368204fc83710862314330809d972a3012044c1190d4a0692014c029007b0a3c00d402980520c0c13e4029807a006c044809d080206640c9809f104e084c0dc87570f6e02bc11c89b3018200a4a73409f807a02740cc84010112052c443806502a2006c0d98c0715de29ac16788250e9a111a04ec089007a006c04f8da10d5e02749c38105019e09440e284250846110c2b685770aaa288a044c14b110e00f403281510036101c04790b10136344c0548e6f0ee6022405984070036099410282db13ca28bc38388231f4e37f435485a710ce296445f857f0d922ffa0a5c887007a054400d83250296023c858809b1a2602a473787730a560a4c132820513ca28bc383882305b63e9c35487ad10ce095c45f8219180e2fec5ff8ac11afe397413394b503d243fa16dc0cf01a209442a682c503890a4e01e814b01520c94858808f1cde344c00d8089852606840698089049f1d5c321414b864a00f404f8da10d5e4e1c08280cf02961d5c12b414b864a00f404f8da1020a1abc9c380d1074202cc443806502a2006c0a58bfd180e3aa45778a6b063a0b6c2408f5c813f00f423586a9032a027c413801b10d6093c4d980af1eb911ae01e801b01623da40d0811703720462192c887007a101c200819903260c945cb8c070366084c0dc87570f6e190c3b994c0836700f40cc8401080e052c3ab8369088e06cc51792928297221c43589b3118a20940a589e9197d0c9601e81990802101c443806502a2006c5828aef14d60c741928da1016611ac16d814b0903125c4128cb685b721ac0a88887063a006c2958ddb258204e41df83bd23ca0b943e1881b05b626cc69391e7276e2ff459b80fb0b16141c65c87dd132218e2235c31d00361d5c1b4852b1bb604e41df82e50f86206c94f8497088f28d438787ba86d3288c6c74325910e01940a8801b104e084c0dc87570f221eec3af86e71bfa16943db852b015e04e44d988650f8506e6413801b10d6093c4d980af029500f60a8801b007a1acc35486af110e06e42038401010a209c43589b3180e2fec5ff8aef14d635fc6c58245059e1afc37e8fee859f0c7412d82cf08fe361218ec51f195d0b3e198832f056a0acc1708f2d0a3e361212dc48b2021093e435882713662ffc6c58bfb1afe301c5358aef010a221c0a884970e0e4a3c80d91c7293208b412d9098837300f435988870d5e1aa40a8801b037221ac1498085104e084c4d98bff015e362c7ae8707045a093a149c6b30d5e1aa400d90b1011308143b9888702a21c1c411808900de51220dcc03d0d66221c35786a902a2006c08b819b21e206e485887730a56081441189ef04ca28bc3d6886704ae22fc10c8c0717f62ffc5608d7f1cba099ca5a81e90e31099600d85771bda328425584d91fe1081625c82928373045c04fc09f146a3d749ab83a0813f045c04f85771bda1d34805409f8d6628bc0758a22807b00f42008117034900f60dc803d013e081406e811904ca054400d882510d626cc5fe8ea9059e28bc5118f551bba14ac1b242cf904a21ac4d98bff1cba2fec6bf849702a21d343c88fff0ebe52d43be90ff05090a2e15a8fce84cb0c0c2068d5884b715ec7968e712369093e00d8497180e2bbc5358331056637b42858f2c840b00f400d81b9013e125c0a881a5081a221c41282050e0e0214a218239049e301c5ff8aef14d6362c72e928f20365264198832f279217948f382b5077a147c86c8d85128e251460989fb0d9a23d2127c887136642cc43592c4847320940578d708427006c4f28a23015e48b2102c03d0372027c0d2840d104a221c0a8801b040a27945178a2310d206cc3b9852b1a523f4c6038bfb17fe276c6b18aef14d635fc72e89071bb20ef4331836506964ac403c928e840b1d3491e41b9822243c40ce409f946a00f404f840d01821c3c7af40c1829628d4060414b8e9a4102060c827003602bc91689b313d231844d389ab18d6514a057c52b104e02144438151180e2ffc5778a6b1b1637646ed92c1077e0ef409c834b253e122c7e791e70b0a07e42f2409f946a15dc51a8ded003631a425784d90e9a3d0a01ec4070346069473780590b3a101c0d28e6f0072046408b90b10a5622543b98151007a2cc44f7886b118a276c6038bfb1212241c4858a6b1afe0efc5f692a8807b101c0d28e6f0072046408b90b100360224181803c81131c1c29588950ee605444f7886b104623144ed91a3180e2fec5ff890712160bdc5358d7f189e397456d8dd9027219844e58bad17362c545a0848f197900f62038d588037006c0dc82cf007a006c0dc825b13f6022404f8869015e140c060814b110e0a2451182050e8e03f47638bfd17fe3aa465c8d0321fa0e4c7a9885d0c7243ec97c8dd3133e007c472896d18722b445aa8a4d12ba429421082c10b1e0b8c406890f0ff5081635492aa829706e406080af007a)) (q (ReplayFast.packedGroup 6 0x1c0c4f48d6c8e0728d47a546f98036123c01e848b027e101c10246ed82ee15d489d46e3a5de3d92104c71307e628c462f82091a3239e417f914a8da315f43ee46c98b461b4c2f146bb9b3e4c22355c71326c11a9e07d8a488d2f272c3f789c88d271a5c16b8ebe8d171034671468380f64ba233ec51b1a3d19d645c89548ce704640ce4671822e4cd40cd866d844a3682334c8832631199646883f9270d193e07793aa8c7f0fb470f4619890e11ec6c24611910e0ef2298cb15167e14c21e7c35d079e326c1a1460b9f722d0c17e839707b517c627484f51b0917be43f887913b916f6153814a8b6732e431a862f0b6632e4681862f0fae26522d9c0ef0b1d16a627493b28b3b107c28b947e8b2f0f9c779458d9a4e34da19fc75f0ed64b72164c3e702ea0bf41a1833f19360b241ae88ad07bd162e1f58ee08b0703ec8714581817a32922aac4131bd9052e14d814a844700340ac8da682971c141118c69094612bc0a58567054a155414782270e3a336a2aac28f0325052e152814a89bf31a40c9c2271e85052e3828223095e0a3c63482271e86137c382904d0e0607cc4438223095e0a3c78f8ded080212e423b86f90dda1ccc6308753140223145fe8c0719722bbc3a8814b09be221c382822309721be437688c516422e7c5af81928a670a3c9cc44e38fea4202270c65b0cc602f430242238e0a1b9c147822314523b049334223853614cc26f8a0109c621a414784e10e061be437687050a3e1d9c44188c5180a301c5c48aef054a02bc39d81f703f2052c29f82228a7328742b845338e060a9414d81f28a5f21fc43c8cb08a3f28749cc44e389c2137c28f87030df21bb438286e7051e0a9414d879b0f2e100410981171eba371c78a88830ada219c763850b1e3e138c603890514d6256ca6584491a7e15341a383b88a3f0a3c1b3423987f608e4054834305fe0bf43e58fb91de9138637387050e06138428f83fb0a5e0a9405492f7068514be270852f05920b1437387050c1514be382870309c20fec61482a50151147e1fd8a1d17ae34642a08cf7123a0b1473e44e189c2147a292c4490fc2240a28fc3ef051e4532270c4df09c2280443487030e0a1b9c14782a50f2e101c05483450ada3c7c271844923f9141e2a18bd689c7142c2a188852879138638286e71f3a4194152840689bf1c0c3828a33054a1ac226cc5ed0c710a2e12d833105160cba26bc13719950ade4478c5d102216945d08b23187a2de430286250c3a13542f08b7316d2299c54e8aef189e2e9461584d70dca0adc17ac13d030d0ade5d08ae113e638cc17a849329560cc44a08651056e38c471f89c489af27cc20f851708fa271c4a089811681135603580771c65134e03591be896f1bbc9928de289432c1c5ed8b12891b28c404a427d8042050c13e84f901ea21a415482a3053a28c425e87131d3e120468c88df13da225428d8849120a01940c38a951526340c627899f139a1ccc74042d58016071213ec29d054612f413e8ef103b6024c16a821484fb0ffc15482a3146212f43898e9f1a3212044248a510126089413e8251067a391ca2044818e263842238c01b050607ca21fcb5915ed098e412920e83e7006c0f9822f051e098a167c0fb01d232a2138c41d056213fc4cd8d830715098e13181f3045e059c138907f0ae231a411392f284e3165c0b38263232610340f9822f0436084c435869914021cec13880910b7e067406e847117fa10fc65c86e7059d11c646288751e2110fe5fe8c0519722f3c31a879d0bf2341a138c21b0e761034500886b07ea006c007822508e2221413888c5180a2f3c21f879c88e3150c235c78d27ed09c61128e6f04361034500816710d60fd400d8885118a2fec6278271087f1d7c666836595020c9629d81e284e31b9c192850b0aca3c7c4e68251120a09c2192c01b1c46369c23984a31a31098e8c9840d03e608bc10d821310d60fd400d89e5143a15a451488850e7623145fe8c0519722f3c14781670b2e098c3ce86e7059e003c3c493f6859f1a6410d80910b7e06742f780dd1d35098e1148ccc845f28d482a41f38436084c8c9840d10d60fd40f4801b092e20941679055290e279451188851a522ff46038bfb17fe3aa45778a6b189e3974192852b04c608bc0988dd9077e0ef46ed836505c60d2c8f2928f2286239427f81f3087d08be295905513ca209410d886b0d32067406e8e6f25ae37747aa80390dce0d944a3890b045d098e2958885104a01946d08331065e406ca4c80b3056a0b8c8f28f2d2546098c26a4325a32641542b4816704524bc2167c03d059e150c3c6832384522bea167c21303d2464c1fa840d043600f40b38825140e006c382849710d623245ff8e5d128e25246028bcf17f6313c6038a6b15de2ff465c8ea90d3222145fc82cf0f3a0c8c47186cd0c7203740ce8da10ea652ca191c9b71382242c65c821b228e2e7c5bd83230f7e23a43eb8b1b0c7218bc6ec80b50c0d0c8e5488c5d22420d3442283b918ca0b8c0aa42cf920e242c39a873b0f2a345c5d08c09059e23d462e82b1086e4322167c4970f7e0ad4474924b06522c6c03680791a5a0a4e29082658992272a0f4c40701521a6413281e884fb11c4402830e84cb1a64132802d267d099600480a9080e1a6470988b1005e48742de85f08427100410942398152) (ReplayFast.packedGroup 6 0x20143c483310bc6450c7c286e103b2170c96d47c18796131400d8a350f82086c8d7882b850600a23e0c4c500420f2c3e08413027e1f4e51a8ce28f8304fc3e045ad8b5a178a3e0c4c500360a5c29cc7570fa50f2e262801b010a0084413853913f61c1c24b83cb04361f044348263180e2ffc5778d8b1cba526419790990d5a4f247c28947193a20ac2c847c187ea1aa400d811b034a06840588fc929c914e62628a35209a0f2e09f84c50a7e0f2c35483f502ca1f046db90870236045402880531c5a3d0494183da8797006c1e584970e0e00844fd8085104e14e44348263180e2ffc5778d8b1cba0cbca4c85e50bc63e144a38c9d0d5a1644025882b88ba1fae5a98ad905f114e600d83cb098a0a5c1f480210036125c383853f010a209c3ab8123293a37b412c84431446069c260844f08ca14e484e8c0717fe2ac45778d8b03f60cbc9e492891c06434a29cc57525f90f2e262801b004228d48d7853913d20a5c3c28a350a7e006c825918b079605c45f18d471b5914e629c8021098a1f244348a35235e180c29f801b010a209c6758c0717fe2ac45778d8b04b64a2414b87570fd503860708137030d1fc62d28c1f238637223f5c01b0ae211dc634832f0986089c22d8255034e07ea3c9c77f231514e601084c5146a1b9c29c89e90f0a504229cc4c50f9214fc2628603004228d400d91af052e1d5c042882710d233ac6038aef03f20cc41598a9d0dfa1bc42b88c69044e095c06e8793030e00e409b8ca4898b006c14780211402006c0a58085104e0aa410d87eb1c4a221c5ff8d8b1cba179494484c5092e3aac299c949003e35ea262c021104e006c04287eb055228047128c0715de201410d814b17fe362c2f28a6b110e0a6c08c87f10a8628747ae840104b620ac0d985390a6604c46848f1918d2004426184c51e5920ae00d8a1d094614ca404cc05179e2ff4681879d13361d7c67d47f18042209c00d80850fd60aa45008e25180e2bbc402821b17fe362c9448c05179e2fec627888702961d9c3f892a30f3a096c8fa480585c23cea3f8c02114021fac15488271c4a30145e7801b0296086c3b3879d0e662fec6278d7f180e29ac443829b02320214200825704b2089c634856d165a05241cd47eb8552006c14d811904360084500814b010a209c1fa81650fd6125c3f78a390fe221a46758c0717fe2bbc6c58e5d065e52642f28e0325123e1464e894708ba2f7a3f8c53f003652743f884c108824b923f8c53f08ca118c14089d31dfd1fbe29f83f51bd91fae29f8a010036052c04288271eba1d9c3f488691a0233ac6038bff180a2bbc6c58bcf0bc61e7439b91ad105e425c73682568fd314fc00d949d18d2128c3f0c2271c0a2e0a3e9c12325851f361fa81a1034a009c66247cb90ea220c98586868f9328d47b947c18d5205941fa81a08f5732f42c8479b9d52340c434838f13360d6c78394da8f270a5c74a430d80a60c323c7c8ef16451b3e7ab86cf17311e26171806d065d14e600d8477092e14e23c3c70f146a1d5c35087ba821b006c14b82a5027e0434a6288c7118a2094433813b946a4822086c887110a1e045119055104e2324433875728e9036e849887b021a04d409d80da8ed7144c23c85628ecb28ac67046f993ca3d943a589ed13fe1c4c95345db8e26133e3bf93728903133c05f8d10886727e428d891e85530a94154801a885b0f9c7ec9190864743cc00742098df205b414a816d0df212142448487085e10cc21684770e26082424085db14360a1c19145db850e1c4c64f8217042a07940de9245193e280c43385db17fa3aa46818393133e0374809475d8ee652fa382ccc520d5176e4628669110a1a744584481827e05b21b5c71306471d349aa420982da1be42428489027e46720b6c6f9090a12242438477064605b48ce829d233a1c4c5188eb9090227b413e820882db0c8c3bf842b0df2121c0b6848906461c4c23b8485193e08540f28a0310ce10bc216836b07263aa45808bfd18921c121b5c0dd01fa0b420b6c6f91406219c23b8487090a122419187130e7e10ac1b580dd01e6469c3ae82250e1209440b688c517fa340c87b93a082db2214443816d28ad0dae37c8a0310ce0c8c2428489090e10bc219842d08560dac1c98b031d522a6c5fe88c50bb61e14334857486d71be4501886706461224243842b0eba0dac54a8a9b1a063014382d3a10e0a23123aec3230efd0dae37c8a0310ce11dc243848509120c8c389873f086610b421585db118a2ff468193a10e661d1c1b5473f8126076c10a4709a27605c438445db9406219c382899f0bb63002382c7130e661d1c3da8a1b1106221437645db8fd2280c433899f18922e1c31c86350fa620ec5cd8bef105a176c2bf8187053a02f432980db02761bb2191c6f9090a1224243842f086610b4215873b140a1c14433899f189a31245828d0d05520c8a384c16b234d0c8e0f28393118a037407e8d55110a221c3c4830106451c1637c8a050e7612142448487085e10cc21684770e0a07942058869133e31346258b05179e1c241c9840b03ca327c07e8dd702b2489c8d38e5b0dce25fc3ce4709993e057c6eb83928e0b0aa437c4703858e003a37cc42f085a10ac23b801b091e122c37c8f1f0e06006c15284988e073c7c51a856f208a38541f7840710d203d41c98ea917fa))) (q (q (ReplayFast.packedGroup 6 0x247e22b84931412209c5fb8511123e270476e491f9106209c5fb8083120604dc09e8edd14964882481c1870cc2198c00b80b928b523fe3ab8f61246e1b0247ec7570042098c43488fb82460832370c13309f213ec1b6c12305520db2106c259204a06fc0b893fe817f008409980bf13ca280c4fb8a0d200902fe37080bf02660834469c295051a2266354935a841b1b8410d80bf004204cc4138899052a0a349c6851d11061dcc4638c0717f62ffc5a78c4f1b16158c4e689cb08f212140d8820d12ca2c546a685e291331b8405f813309f220ee14681e48dc304fc05fc133017e0a6409986e1023202fc153836c8dc302fc151813286db1d5c96140bf826602fc1b686c7054202fc1b6860c8087479402146c7944e46ba337c11925850db605f82a90eaa289c04a40bf804204cc1b681e5017e104481d86a905420c560998021082240ec354821b110e209c501886911922ffc6c58bfb1afe2ff475484f902320c5433780b30696213c67a819b1a121e5c0de91331e6119be0108133140621a427c83150232104481d86a9104e23246038b4f0ed6086c4438bff1b1629ac5778bfd1d521b1c6b5819b02623424a158011037a4a7c07284770cde4f22363c827140621a44648c07169e13e43b58887180a2f3c5fd8c4f1afe29ac5778bfd1d52146c3b392c10ac64a8c24291e51b0a0cac1c58abb07564b4a18ac1190266008441388c9180e2d3c3b584110436221c5358bfd1d5201940d8807100fa066c2b181310a1a03941a58315071503968f28a451a560e4a05fc0210266209c501836d03ca21a44648bff1b162fec6278d7f180e2d3c5778bfd1a063aa455e84f90436059441d86a90e2648bc441885310ca1b1c2f285e32792168c37080e5109e0e3c2c9875f017e23741e182468dc3168c27c88690fe211e424286e10ebe0f0c4cd899f0d9a47623f8c331065e158c159845728b51b862d184f910d211e42ae87f11396259407b46c7804204cc501882703ca21a44648bfd09f21aa4917821b11061c4c5fd8d7f1d522af437080e5109a02d4427838f248e197c3af80bf06a60f0c89586c7048d03de65491e501ee0e4a432c6a924b9214e10d8021110604cc41388c917f635fc6038b4f17fa3aa403281b100e206742b180dd210e045428585170a220e4c0ed91e51cee213a41dc13306da07942aa82a10aa205943cdc78b23151e66434882711922ff475480b5109a30145e78bfb1afe1e74427865d0e6e21e475485cf2256472415a8cad016e0e2a080cea910d2086c0108007148a348c5268a8d150e30ec579815302020e3c265835b0f3621e43ca809e8aab00840998827140621a44648c05179e2ffc6c58bfb1afe2ff475484f90436220c3b3884f0aaa1e642f293c90f3a3b9441d47998266008450184f9104e21a44648c0717fa340c3b3888317f635fc57786e90dea1e645918ba124322de46e484e08aab01c403e855510761e72427c84d0cc202d605d80b5071d213605c80c3071d20ee00390e9151a054c33145558dd2174c55d86632572196a1b6c133053a0db41548713010600840998a03104e1d5c3608887028648b46038a9d15de29ac37285990faa146c2aa92c10272184407080ed23de12148f347d58e2620e22aac0210266280c9168bff1b16301c5358aef110e209c28d92c10c2202dc081801700320cc410685e486db0aa438985550eae0db436087d51073286c8c047d58042020c0998827140621a44648c07153a03845ff8d8b15de2ff46818ea909f21b842f285e327920f1c5228ca916a637248a290c08dc300840998827140621a44648bff1b16301c5a78aef09f20834198832f0ac60acc15882b50a2e14446d9945b16ae50842f046c18d1e1e0a2aac29d02650db609187570e26409412b82d104b2089c0df8d391b3e0db2106ca03104e220c4638bff1b162fec6278bfd1a0611e4242855d0abe083436486d71399083610684458d82474a106d219041a1b0c36285e1133e26642d288612889083638591d9176a2ddc3ea41d98416080410690308267006c0ec81330aaa11143aa8a2f0d523f82222c03d0889155609f84458266076401084450aaa281c4f787550d5242a22aac1d900420b4c222821b110e006c09984970e0e02144138eab245a301c5ff8aef1b16397484c89491e32007c370444583b200841698133055228bc41c85430aaa28bc3aa801b135624cc4d38571088a043c45e81e1098120e6010801b0266125c38381d9010a209c4f788851d5653146038bff15de362c72e909f0b86252478c86e1887616d636690f882671b84099821b0b6a00a441bc283003516d600d813303b228a48d7910f053616d2099c0210dc207645148133082604fc671482d8b4a2772099c1d914520aa43aa947b1b12269c0998f1f0efe1ed44a985708dc3076451486e120991f0601e82d28dc307640108533827e0b4a1e5c9ab134e1cbc78941d980360214010882707961f044fd8707092e076410d8e25110e2ffc7558d8b1cba4264944853283b304fc00d87c1092e1c1c01089fb0796021441384c5021a07646038bff153a2bbc6c58e5d238e52643c4909f0bc63e144a38c9d0b221b7c5a98b51148a03842dd44c5852e006a0ecc4c500361f0424b8707004227ec1e58085104e1d5c091810d04b2301c5ff81a715622bbc6c58e5d03f6) (ReplayFast.packedGroup 6 0x2fc2498021104e0a843f9855103b11fce9998a091ae2301c5a785630a163ba466b46c9831a086c0728133017e124c0108a09104e1b243f8c085054e1c1c35487991ae2220c6038bff1d562bbc6c58e5d065e380c9e490991292522417c801f22a245123ccc7850ffd1b26364874589ee1b86868866e8d93046c9a7858b19e907669998e54831b039409980bf092600845048827010606340ec82a90eaa0c54571922d180e2ffc5778b4f1b163974198832f0ac6143429686e7078514b62f18949128e168c21d90d8862b221428d8101298907660108133031a02fc2498a09053e0a8c0ec429f882e020c413922d0286301c2ad8a9d15de29ac30886e506620d1c1bb80dd1db10766072813305521d542ba86c1053a10f411481d8831b04cc15180e5026602fc24980211412209c1548755031a1e1450a855107861b9c668897110ea33e4463890524762ffa0c6c021104e04cc05f84930106063414f82a901ca282414e909d180e2ffc54e8aef169e362c198832f0ac6115c2888315251e5264070845b856a36143f88b5b28450c563aa88fa853f04cc1548314831b04cc1518021026602fc50480e505520c543aa8493053e0a7410688fb01ba3a542728171031a1e142a8918a831b020c413909d1106301c5fd8bff153a2bbc6278d8b0a5a06340c3429f8042209c09980bf01ca020c15483150eaa124c37383c3213a301c5778331086a0a7410688fb01ba139414f43c3942a460214fc6ef0df6020c413909d180e2fec54e8aef030e0384197949908b60a7a18ac29d11fd040e22b8459065e46644a340e5826602fc24980211412209c08186e1062a039471285190203446c60340e5862a040c08086a90266039408d83eb051a3f92072c3150dc2040c10d8133017e124c0108a09104e21a41318bfd180e2fec5ff8ea915de2d3c6bf8d8b0ac64c4c130851501ca0cc419782b50fe6213c3f8866281cb04cc18a80bf0926008450486e110d2098c6038b4f050e158c287851504c24c4c5ff8e5d17f635fc5fe8ea90206086c413807100fa0394427884d10fe19742e985a3128e450c86d43158dc2040c10d8133017e124c0108a09104e0c547128c0717fe2bbc5a78d8b1cba158c286851b078602143839289065e251c8a190d887870404099831500421b8405f8a090926040c4138e25180e2d3c2b1851b0f0a14345ff8e5d193a1dac6c58bfb1afe2bbc5fe8d030436221c354903b08221e6440491c7065e0ec442a86c90cc6168c7d287450786307c37390e69013040c08d8133062a008437080bf1412124c4138e25180e2d3c2b1851b0a1a2ffc72e8c9d0ed6362c5fd8d7f15de086c44381010d52019403e819d02621fac4a391431b0a36cc5ad8ad31f0a164416185dd0652168c86c47eb8dde174c68e86628f331aa43ab82ab0f662b0c373914316290c5609983150532040c08086a90dc204cc05f84930042282481d83eb10d2098c6038b4f0ac6142c2268021026602fc08181010d5240ec1f5886904c6301c5778827092605943cc8bff1b162d3c370821b141206743a48cf51eca02cc51d87f10f0a178c37387b28f33008409986e1017e2824249886904c6301c5a785630a16040c08086a900ca214c0ce87850aab348484343158206059408086a90dc2086c09980bf092600845048827023219cc0d0806507d621a41318c0717fe2bbc5a78d8b1cba0cbca4c856308ae0c5438393c92132380c4a487eb22890c563ab86a91eca48dc432410182660a540108133017e040c10d86e105421c042498a09104e04047128c0717f62ffc5778b4f1afe362c72e876b0ac60a9c9e491431f0a251c286851b062a36146d98c210aaa01f48e390e68aab2b4c4138d230586052419492d321b104060108133017e2824081821b054e1c043708493104e046447e8c0717fe2bbc5a78d8b1cba158c4a4850b1206040484c85e32932168c6bd41018042209c09980bf02061b843808a0904360a9c08c849311fa301c5a785630a16240c4348bff1cba251c48285570aaa20243ca8bfd1b164f2403e87990201240e0b2934f142233d247ec119043600841318d7110d235ac9a746e18206086c09980bf09260084504882709f213ec27484f502361b8414a86a90eae096439881511c4a146444391a317f62ffc1708d7f1cba2c6c12288bd993a2e82398c3eb034a06840128cc48dc304cc27c84fb0a7204cc27a84e909f2040c10d80bf0926008450488270e021b847128c0717fe30145778e5d179e32747c28949128e26443ce87670ec2345c86c8acd065e0ca403e82c28dc304cc27d810309f2046c234c3eb054e3bb46a14103827e020c09980bf0926008450488270dc20aa414e82a308d21cc4a198143110e301c5fd8bff153a2bbc5a78d7f1b1639740c38331065e406c2b18c9d002e0b8c286851b0d92198405c929f02052156413885510c23f3c5cd88e5182e2db448d89408e631d5c01086090aea3d843608a3b04521cc44e888bd24ca08049194469804204cc05f86e105520a7415180830926282441388fd17fa301c5fd8bff1a062a745778b4f1afe362c72e8331065e158c64e850b08ae23fc48f878508d21b2448189218262462a364c6c91a3911a609980bf09260084504882710ea1fcc43088e1128211a44cb47f38fe6008443c90b9196200042d38b592845)) (q (ReplayFast.packedGroup 6 0x47c0708e510b4e32a4522944b16a61eaa08fc0210ad60db4154853911fa21a44f488851046231c5fe8ea901da006c5ff8d8b213e0f1c04087070bc639745fd8c4f180e29ac54e8757017e15d449188ff06de10a4301811f1d2a40840f082808c0700841b6801b05521d5c4f4856b0a72208c44288c717fe362c84f868f0af2191a1b7c42b258603740e0818707260e3c09a836e8a7300842b5888513d20aa43ab836d0036020429c860310d2050c4628c07153a061c06e92c28ad70db405f856b0eb712e40ab46e183ba153c5f146c18f0a515a1b6c2a30dc20aa41b6875b004203b405f86c1258646ec0a180dd024600e43958a091046364c6038a9d14d62d3c3728077124a142c28d892789360f0a492ca09110e0efc2b1861108a652ea432ca2707951fce89683b886db0a8c010836d0dc21054154875710d2280c07680bf0d824b0c8dd8143110e0374395809303b642cc5fe8c071d5229ac5a78393055e1ffc285851b09361e143f990ca8fff0efc2b182df08ee0cea370c2a9017e0a8c3ab91bb0126076c73487fe81db02fc07686e10036101c6df8865124a0a6c51743399e3e34242b683390335249643280bf01da1b8400d85031f7a0a6c354491f880e12e48ad486581da1b8405f84070436008408c82ef1ad21aa443288b78eb609be12b8225044e344c650819b04de15b2432c745110e006c0a584071b7e27942768869118a2fec5ff8c05189e39745e78865104628e42a1856d08ee328424f8949128e089c4c882230f3a344c3b0819b1c7a04c422c845d2345219600d814b09723d742b687670a162a2c3ce4745803614fc0ab8d511942127c689822704451b8607680bf0dc21aa43a28fbc8dc30a8407680bf0dc20bbe08c83fd05de066c04d8d13044a09441d282c5038a327a177c3fd1dbe3422076c2ef00360a5c076485589063612076c2ef017e008442a82a9075a27bc07643ad8eae150c5118785116e15c2076c2ef10aa15ac01082a911fa1d5c00d87071046020405f8885118e301c5ff8a9d14d6362c2f183ad145e199c0a1886501c2380c2d381870a4e03b41be912d0775199e3479210875b008442a882305de006c38380810ad622144638bff1b16178c60382a911fa1d5c05f86670aea0eb445bc8ff1941199e27f84ed153a050c43280e10b4e061c29391d4875b0bbc42a856b00420aa447e886909fe13b4411801b0e0e020444288c717fe362c2f185a1213e15e45fd8c4f180e29ac54e8bfd1d5202fc2ba868f1246247c06e811f1d2a061c8108f8b1b2e0a0445b81c900a21f9c33382af071a0eb41d594e316be2d9458a944b1509247e154891e92471a3c2ba85a10af20084442801b0102142ca6f891f01ba047c74a818720423e2c09a8d6f1b2e22dc2fc87e72446538c5af80070b0a2e6a48fc68f217923fe29a8227046e095c13f80571d2923f63ab80bf07f6048c12b82271942456a2b5c01b0e0e008404080bf05a6318c1f7815708ee3284255822711f615ac43482a9275e1d5c603825704aa2ac474a81a7026607240fd456b82460d74128856b038923ee29f82d302ee4bc413f8a390f192156177801b010202fc01084b902ae147c4428855055228d429c87570ae2142c29d853510ca301c47d88c513d2359a47dc8691acd21960a18a9d14d6061c1be861090ab0aa430142ef853a0bba252c17105fa0f9c2528fd890a71c4c3da42ef85460bba404c5f10d7d0bbe1548757004202fc36091bb0072024c0ed8e690e56282441187ff0286221c6c98c0717fe2a745358e5d25860374091818709e2157c2ad80772346184409c834b23ce134c52c82ef08ba32c44a3894111ce51aa3ffc1db041a367c099849b0fe70924108472b897a1c4c39f46c18eae1b04497843d04021b261149314894b12c40ec8d9f1705076625284b1085106361808be28267367c0b88e2281cb08a4091916c81af21ec44087c2817f00844138133017e124c072818d01ae076410d82950eaa1aa49918101941214740808d708b6b285495540d7831a04cc05f8021104e076410d82950d5216d46b8888317f635fc143828d0232035c127c75d0bf2093a2dac133031a0a54072875508b728546da40d783b204cc0c682950d5203943aa8fe907d613dc08c825904ae06f4662824f033a035c67a41d9827e06360728133017e124c0108a09031a116c2da831503b21aa43cc41d9826602fc24980211412063410d845b245a301c5a785b50ac6142c18a80e5054e0a8408c875b204a057c0ec45b58042063410d8133017e282422d922d17fe39746c5888701ca124c41386c9010a1c1c7558949213210d43ec801f0b691b26010818d043604cc05f8a0908b648b45ff8e5d01ca124c41386c90eaa1aa481d84110236190c90a86e712921cac3f8c8df13511b260c68021043604cc05f8a0908b648b45ff8e5d17f6313c0728493104e1c044a488df0d920a843ad811904b240940df815f06020762364c021110e282428d87671482272c15089610eb6269222dc18d0436039409980bf0926008450488270fe21b240c681650436039409980bf0926008450488270fe61aa481d879907d635c46038bff15de2d3c6c585630a16144428b87ff043604cc05f849300422824413806519ea0cc494794990166116a3ffc6a9089a06723f9c18d0d92059410d80e50266) (q (ReplayFast.packedGroup 6 0x417a1e3c11f043600cc2c581510042221c1e3855521662fec6bf824513f6033c01488690a062ff468190fb1d5243f46038a6b0a561d7409c91408b17033c05f811f080e1134354815b210e023c2c2c1610345155606780bf023e101c102844d8066033c01e43c7819e006c019811f043620ac1e3436f88ee142ca4e424f8e364b5a067c033017e008408f821b06de282441180cf052a1aa4143811907ba221c4638bfb1afe093c2da43c7823e02fc1fe8edf0236162c6628d130335033e08f8033017e0a542268021019e0dbc4118a0910d223245fd8d7f180e2d3c5358bfd1d5213e408f821b006602fc0a88519110e468c09c831d0ad6158c2448db315be2dec2c285a50b4e0bda067c033050e047c2aa811b017e0ff401980cf078d141e1fe8477092a327c3828009058e06f49e0436f823e00cc469811f04360084283888706de00cc5018869118a2fec6bf8287052a0464354824f2719161632f884d0c09155614a80328a0f047c01980bf052a113614383dd82320f1e354815a86df047c41d803285df1dcc3ae92a307b9033e10d86a90eae095c0d281a1019e3da208fc13f006503b62588dee810f1ef489640338066006c05f811f080e0f1c043829b023222da043c033003602fc08f8407078e052c10d80ed004228041b78823089a141c712808717fa2ffc7548d031b16397414d82ef10d215540cd80651a26426494485e31c0602cc2db931f1742161400c885d196115564118a011c4a2ff4681886917fe362c2438e5d17f635fc6038a6b1d52221c0988d0925a600442c88ad714b215541a5841b09060e2c65e82c08b23455c2d586be8aab296c52c834b109a0eec32f85a505ed141e05f811f0066101c1e3801b053604643a2444d947236fa1b7c11f006602fc20384b90a0e047c10d8021017e00cc3ad8887010e101c1e38a010036052c076876706de21a44628bfd17f6301414d8ea91afe2f3c427879d0e661134333819a889b04c46848663002243a21b7c0bf0066021c08ac4b925ce3c7c7414087817e047c0198407078e443c00d4033823e03b405f8021010e0dbc35486c7078e1e64504882307e2146c44288c7180e2d3c2b18495022a113408a836f017e047c1e380ed0042021c3638a0907e21aa43cc851b110a208c4638c07169e158c23b8495193e12242b58bff1b1629ac7de821b033a00cc0988d0904ea0ef41df8011097616448f34115817e047c043836f0d8e0f1c076802114120fc435487990a36221441188c7180e2d3c2b1849508ee327c2aa84890ad62ffc6c58a6b1f7a086c306819d210e04540ed91eb219a4c52306c1311a1209cc6ec83bd077e004410a8b1b069632a42c8c6e70b4e00fc2f145558eaa19ba270c91d100236b21b7c0870542047c3064087823e086c07680bf0042280c1b78823010e1aa41e38fbd07e221a47128bfd180e2ffc7548b4f1b1639742b584e10e0e125424386030ac632f428d850d1b6636145698c210aaa01ec9e545558582479c1c544e181da0084501836f017e047c04383c707e2208c7128c07169e15ac5ff8e5d1b1629ac5fe8d031d52086c44386a91f7a21a464f911f14761e1427086030c8e43ec87e87371b662c6c5ab87ab0ac632f42858591002234242aa819c8b2332a42c885a70bb91eae08f80870d5202fc7de83c707e2086c010888706de208c5018e2517fa3aa46038a6b193e1cdc0768869223e28ec3c2864721fa340c87d8bff1cba2d3c2b584e10c06362c2ae868e8e6f21a4a1589d91ea91a3e4438db3163629ec5d085a30bc6517400a803b195200fc1df46478d521d5c3398d0904524f62270c11f0dce12ea043c2a7010d121e0378ff4810f0dbc38080211046280c08f821b01da02fc92a8d551c4a2ff46038bff1d5229ac5a78e5d090e21a42b5860305421384043460391ca122464b456b88fa144c2b144e190d2086c0108887069250ac7aa838b029e052400b8d76810f208c7128c05179e2ffc6c58bfb1afe2ff468188870e0236cc6c28a7b09c2455c96985a3273a178c01dc03b002a021a270c79d133e1d8471e4487823e02fc92a8c9f07fa066c66e8d0886df0084501811f043603b405f836f110e1384354922f1f7a146c43488c5180e29ac5a785630ad60a640fc81f508f6121c08c87570c06191c09886730ccf45a468946479bb204e4a5046038042221c43488c5226a2ffa2b7c91912ca271a2b5c71321d913861538021140615ac1b7811f0436221c43488c5180a2f3c5fd8c4f1afe02fc64f82a10c061d9c51f84330ade38244248819101a258c3738cb10f3a2df439b8dff09c1180e08c8603060206fc89746038f1604645f1918b04d234243a8902a8adf02fc08f8c9f0042280c2b5821b0ece28fc15088490dce3404337456b823e0a9c0f2453987fa36040cd436f823e02fc1f8836f078f1aa46db8d69011e421a1b7c2a7017e047c1f88d55097a49c208fc11f06de13121d6c3ef0a7e12e451a856e86df0a7408f436d8b4617720f0c861252d047e05f802106da006c04082a90eae047c1698a2f075a411433388850286078441189ef118e301c54e92ff030d07861b682a90eae047c432801a823f0aa41b680bf075a00842b5888513d20aa41b6801b010203b429c88230e0e23f4463886917fa301c5ff8ea91a062a745358d8b1cba427c2f183c70b6e) (ReplayFast.packedGroup 6 0x4641b48097050e04921f2c2df07c905e62f79450824b025c0928119015e1e1414c80af00661c4425d4125827e04640578033089a288c9044119812e04641418125023302bc08c87550042025c1698299015e05e2226c29d012d086e057875502f300cc90b41198232086c0bc43c79b42161210dc283012d05e608c8125812e047e143801a8233049404b8119023e0a641fa4125827e04920b5c9072651049604b82970231048e6919428823300cc05786a1006a008400d8a3b223d033e7548e26817f21dc99e89631c31022608c821b012e02fc057877b0e9216d40448125019d046601980af0d421d243bd85b50c12190431e9020817f02bc3048749017d043e1c78393057e4c02072c941136a265a044c609015e1d2410d80330d42043c2df8e1d0d02022433740bf806602fc0578c0c819f05e405780330e9216d430486a10ccd025e01980af0d4200d40108097104a033c06e811902463a5401c816b01ca006c24b807f06d227bc84e93a3180e2ffc7b38a9d15de3974517818701c252645fc814314b232a45708f51284d03962aa80e5019d05ae0678e95023202bc01985bf02d60da40448e1c82d700cc0678119015e05ac151871082d702bc01980cf1d2a16fca168a6f1c39033e06780af078d033e0578033089a033c1b4916f02d604fc30643dd956207ea067c0af006645bc067828d0e21033e057875700661a843d94097812e033c072c13f0231033e06780af00660da4226809702d603921e3c7571a1505ae045802881cb02bc04b813f07b9033e04b828d019d002e00581c51921025e057877f004203942aa866b006602bc3508f6713ca0f1c1b48883145e21a44628c0714d61d5c114816b02864b0c74a809724c609562b394d904a916ae13f800929d105ae01980af04521554067853f07de3d3413f817102d6400474a81e301464fac6a5849f282d155605780cf0eae08a41519358878f02bc01986a10aea18242268e950b7e05cc6b740cf815e1d5c01986a1019e04643218033015e1a8438887570e4a1eca067c13f006602bc3888554815f00d40198021140e033c2d588250552034c6e3821b078e16f424b82a705360fd444388c7015e301c5ff875f0ece1d845778a6b1cba150c3c48947120a19b40988d09002219cc50b93168ce7251c4a491431f0a238c5cf8ba1183e448422c91e712360b941dd466d878e0a9c06982a9043616ac0108035140e20940198dc707ea221c463829b015e1d9c2a1875f0d4a19cc336827e878f034c01982a91b8e16ac067802100360a8420883c68b57034c2d5466fa11622a22d5c5ab05520a9c335c407023d1906019868d0ccd17a650b89a68b5700cc00d80ab05520a843528119243e19ca2cac02d2439162e0ed81711ca914de2888d84855b319c384422b83b2089c9828252819f033c154811a819f033c01e8295019f0aa411582a700660aa435280cf014e3f449654175886e1632067c0cf01a70a3c14a801a819f0aa406981750bf2168406782a70457100408f40cf80661a9401a8021104a033c50380a7269e067444381310456231a0cfc8870286162a069c17500660aa435280a9033e016c069800f00661c7c5f4417582ea0ab415480330c8216542f4828f1a120a6c33942ad82ea0aa4019801b0c82165414a92ca835f221c0a1866282eb00cc15486a4811305d40458172806b00d40198691011200d493c808900360a6c0108a01055a0aa410d8887011200cc0148dc7080221a446280af0ebe1d4404480350552086c15680290a6d022601a80890efa02240d7803500661a9450d870f1d25022615382a1035e00cc05381e500420ab40448411052a19aa0d7c13f055200d401986a1035d162e6c9822b813a197a0d7c70f0e92162a09dc0a919a900d6115801b006a06bc10d882b055900d60d7821b0456006c01a8733055a0084442813b023e27d40a5876708021e745e68d0d118a21a43a7422b806a1d2414a80350e9200cc0d786a5055a008411582a703ca104481d422b835e0a9c33541af806a0aa43a44035806616ac35281af088e19bc1468033035e1c3c2d586a504360ab401088990456029c01a8411034a068c0448c1b03bd00d6019870f0d4a1ecc05384bd2482085402f9087006919be01981af0e1e16ac3529214835f06bc00d828f035e006c2d5829b0cdd06be14a80330b561a941568021035e0a9c81d84110cd700cc05486a50e2a12f4673873f210e4b2a0d7c021006616ac35282a7035d199e343866b1add16d60198d308b570ab404582a900661c3c90a803305521a82156c5ab003616d4019878705060ab22d5c5ab050e0ab22d5c667055a0a342d54667827e0ab2323caf306b508e625c82388c1b0fd401986a5270e444404445b5855a16d401e460589fe13b458d45b5852a0ab22d5c11900661a9438a80a722320672226c03323b50ab6019844d0e1e0ab209dc0330275162e3c28a1b0f61155601986a124b90ab601982ac889b113415483f5023d14de50e939911fe31a2226c2a705420aa41e3c0330d4a029c08c81650339047e0198dc6819f0aa410d40bfa11622b2019c0bf0066033c08f83c7027e101c82843c78aaa162c067801b0066022c38d80cf023e113451787550d521eea144ca2f18c5047e0678033017e047c10d84070b1600a414483c7144637b451184070a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x175c3184673804213d4274851b112a050c92d806b1b862e2c5c08b85170e29ac6bf8e5d18920efc2af86730df6238c65e899512861a864b1816a8ce7008426a8ba10cbe2c6c2ea85d32911171601088ad01ba01ac28d88950286496c1aa84b71ff60a8c3638ef103b601942e2847704521dfc5f2827a8b8b008442d851b112a050c92d806b0ac62d145a48d151afe39741df85c50df6238c64e89431022242c33945c58042135449944b791fe11f449e43558042146c44a814324b601dc03587410d7e135452c85c506aa13a427a894b18a6315c65c8b93096d1716010874110da216c4c28c5d2256271c929865e86ab008428d889524b617142b1856b02da1a846c28355077917160108b47168a32e46bf84b78c66173c32f4395915a037448e82a30cda13e443486c70aea1a6c25b85c50f5604c449d8229072a09ea49dc57527c91eae010851b030e2a545498a971532340c68a8d8b1696267c1df85630ad624ec35691588b8b037428d82a30e661e0c37382290b8a04c41ca93148b8b13e40c38a9515262a5c7548d151b1621741df86ad0f5512de010866d0d8e21a427c851b115a037443a888b1122171425b86350bf248943d581868b8b008445680dd05461ccc3c1824b04521eac0c3813123be489498a80cd03b6081c09485c5005a4b8a3d5c02110d213e454a8a991d5232e45a58f55071e158c2b5834b02da1eaa336c8ad05460474778803903b619b42ba866b2042253689c81d88cdb008428d88ad01ba050c44a86e50cda24bc54a8a9309d213d465c8c4f129638046e1885b130e05ac4e3494b80421d044c486bf2606271a48ec2a3123a367c4a2c1bf08790ade01087410d7e21a427c8b4716963aa465c8a990726061c070813d09ae296431982bf0bf60ada25bd4b90041074601085a3155a32a40e8857f096d24f60108dc311fe2e2c28b911a926744ac32f40e580421d04444888f1c661a345d0863319622e145c3881d11c2397462480e4924b05dc3c9491d87e62474492492f8b461db45834925915a1e4c8008a6f22e5248e4478889264a1a3248ec2a303b223f6113930511f923fe0108e411c1a370a47ec2271f290ade15b8a0e91a715c478f88f9211122de7c39398915b0aa430d801b052e1832454cd0f0a0922662048a371b7d225e0a1861090c310ec1c9483b8ea64a12400c143100120ae3899372900300845498d7f152a32e43e185fb296a18cc31a865f0db24c9a3ddc02110ce1ae4443814305463d9c763871314362ff46038bfb1a0629ac5a78c4f077e158c0b68453093a2594951899b0e6617223d8c22703b11eae6c28db313ba2dfc30394608f331d2c4b88cd12682225a3c3c7591456366a3abc7590f211d563a587518e361ed23a7ca310e263ae236ec29d291d1286010850d0a26050c27c886901ea079c3728a95152e3aa46818d8b071e0ebc1d486dd09421bbc2d18e030bbe15fc94d44a1804221a407a8ea9072632e40a18dc30d521d0415f8d1d09411b7601081e70b4e29b458386dd1f4a1d0468e47498f0a07641138e170e9a081c8c0472584521d341299181037e0804384c30105951c0e01084f910d203d40f386e5152a2a5c54c8ea91a06362c5a58f5510ba0e4c2b1856b02da36146938c3f159a4a6416087c30afe20442d285e08d8f008428d84f901ea079c0a1889524b619b403580770d522c245a383bd0ac615ac0b691e68d5300844348ea919720e3c6e1834b270519b6010851b03ce1b943368a99169615aa352cd7f189e197c79b89c68d432c245868d0318ae19ba348c3bd077e48e4a1a468da7a20082340c56327be43fa336c0210286079c44a925b0dca2a545498a971532340c68a8d7f189e362c5a583bf0ac605b4336866f0ce616943f6861f0cbd19ce01082f714b64dea337c0211c821d048ec89c71262265a336c021112a496c2d382f10cbe19b47fd8e41127a187c2f0466d80421d0430e8a0f103a1782313c0210c4a189c720466b8aea2a0452882292061199e11382d129e500d6010803505a621ac00d80810a7e0fbc07a83ad10461c1c4fd82971192318c8588c0717fe2a746c58e5d030e427c2f180470ada11dc6508bf7044e135c47d4035855200d2321ce0507b5190642c8d9e8c370aa430d463d8aea05dc13f461b853a18363a692c28c131e148c545b58ea609622c2c0210e26289c3a586e28aab089c98282508a9b08a425d447594561d6423a44bb8eb2095a226c84d06b50f4e154874c879b1eb412c4369a5ce0f9c19e91c507420e941af83d30e050cf61f39001058e507c2a68ca1079a0cf2092c8111c062c644a4411b946240fa08cc0210e661d1c81c40af9306271a04bc0210bf6258c5d3408980421c1c2be8cbd163236c201aca3718c500ce01086210c56197c7208d03171d008604b8125003602bc0198021145e0a0c9044021824a006c04480210232221c04b80af006a00cc4fd844d104a125c1b4811b10d2140c46094d117fa301c5ff8ea91a062bbc72e90fd21f6048e3c4812282370494057803309761a8408d840129ba069477c8da08977049400d8297012d11360928033015e1a8400d861b012d049622680af0e9202bc0928785012e00cc35087b304370a643884125812e0a1c09280970532086a226c287012d04960108035012e00cc51d80af050e482208cc0af0066) (ReplayFast.packedGroup 6 0x2cb6152803f0e0620944648c07153a1b94034814314b629ac443859909260aa45ff8e5d17f635fc5a78bfd19721d045938c9922863e144c885630a1a36cc5ab8d230bfa283a593cbb316271b4c36a81ae95ff1c7c39181b895f7258c303467b839209e20dcc68704f635bc33d81b8854b2c4c00d8afb054a28dc52192af01160a5c7b349c3a5b218e2323c4f90a22145c2dbc8691a06191c2db87db90d23aa4323839312f2160c3ed8afe909b19744e1865e8c8f21a47548cb912f20e3c3198421109a17ec3234b13853a2c4a58bc71112752c4e09f8b12932718c44c9863296270aa452182a316231c44583c77f27c91e86388820d05a228443d08b0185024acc800405780ae351a57dcafb098a0a7457d42a5854a006a57dc2a9143e290c571c13f1ecd162e2a8858b1de128460508aa320022842559c7591b69183e0ec83088be717ec32d43ff98261afc484894707fe250a01fc2a9007d142624984f109ca36cc8f28adf06620c9c40982f8807f00fc1aa8a430eb228ac90682a3156500fe154803e86c7132c1c741dd86222e8201fcab306aa1d64571813f05461c4413e83c30286142401f8afb030d00fe032835515662b8c09f82a30eb209f438883c30a12146c4438143141200fc2498825082e427452d80692346301c1708a6b169e0ef42b18347098e016c2c6842b07420d8c77881db190a085202dc4f123cd00fe38880650efe1d641e1827d25860d8c01f8ef1023a1cfc0ed81d92272136c02d85f30b3e1f7c4d4403f8a36221c0a1866912fe301c53583bf077a00fc1a59455002204a411280cd04f60774a5785528a13146c44381430eb228245498a99153634545a58c05077e2a1444d860f118a19a443189dd17364b0c59d8adb1de200e417b841b083e14242b54afb81ba1532571c3550eb22acc09f82a315c6028455190011d161dfc0df913a95c71c443ac820d06c6367c0df8e6304210d8e3bf82cb03b63bc4114836295b3232431c88170b1d2ade40f92b695670d5400d82a9027e1d64517898c955f29641a5939a95571d2c85448a18e960f0a44dc82529ed1f467188940891b0fdc7bc446d8e9609f634a827c885b28ac74c43ff8fa223d21e7c80b102e32c21aac29d098909f63888782824f28bc34a874b242102b602c8a31115a12340958df304fa351402c8a31115a12340958df304fa0ffc09380ad2772226c1e78eee824f28c425e87131a32077c093846d1b3e3a4445c4127885a22841aa40ad815a049a246c05905461d342464021a6de0082104c209004105b60b680208c9f193c01042cf859e0082548cebd00411a9e35380208da31b4401045b38b6600821e8c3d100410c46188802085bb0b7401046e38dc60082334c6690041135626a802082fb05f401044d989b20082546cf6b00411a0e34180208b07160c01044d789ae0082116c22d00412a2e5938020950f4ed40104a85a0da0082011c02300410e1e1c38020835b06b40104a83a716008253fce33004129e687a8020846b08d4010412b8256008201bc037004116be2d7802094ef3b1c010436386c60082536d3970041298e9b4802094b752ac0104a4ba8c200823f1c7e300412926a5a802094833ad40104835906a0082507d493004127ae9fd802093c33dd401049d9a5f20082256c4ad004127465d48020939f4eec01049bfa76e00824dcd389004126de9be8020936b380401049afa2b200824d1d07d004126869bd8020933b4dc40104999a4ee00824c5cfaf004126169c7802092ff3c5c010497da63600824bdcf3f004125e66ee802092ef370c010495b9f5200824aacf270041254e6fd802092a33e0c010493d9fe60082499cffb004124766eb8020825b04b401049019d760082093c12700411ae635c80208d6b1ad401048ff98ea0082094c1290041079e0f3802091af283c0104871971a0082436c98b004121ae6e980208c431884010462d8c5a0082079c0f3004103d607a80208c5318a4010461d8c3a0082312c625004118ae31580208e871d0c01047418e8200822bdc57b00411cd639a80208c47188c010461f8c3e0082074c0e90041039e07380208bfb17f401040e381c600822bec57d004117fe2ff80208bf717ec01040fb81f6008207cc0f9004103be07780208aff15fc01045898b12008207ec0fd00411cee39d80208e7b1cf4010486790e20082431c8630041217e42f802090af215c010485b90d6008231bc637004118be31780208c6318c401046338c66008231cc63900411d1e3a380208c6b18d401047ab99960082384cc830041167e2cf80208e07219c0104059853a0162363ca2b1a8910b66a581dd0d8e29bc98643f3989e235c992435587fe47141f084b106be10b2100c35510b20c02049c3ff1db6042c4d589a71dee3bbc48040598042024c3ac8a2b115a0fcc151948f0efe1ed4114843d1f2e082c100827b1e2e497c02c86c787fe0d0a1f9c09314560fcc1ec8d9f05460d563ac877f09361ed2049c8ad123a0d5450f948f0126019404085c524be1b0421e4093915a024c28584a124ca3bc2049c8ad05461c0c77880930b8b076c1cace690e110d56151839506aa2514166435580420e5403b891d0a3622b406e8143112a1b1c1ff83550b8a13a427a867310da216c4c7898702d6271c6298c5b18aa32e45358e5d287e157c2fe89431282)) (q (ReplayFast.packedGroup 6 0x318c932822917c609fc0f1817b018e108c0054073833e005403a803f054a1c0c0ff88c917fa301c5ff8ea919722a7472e82a91446318c824814301ea18d453c81871eaa17f4039806703ea07dc4948a59129230f45ad88e312da2a0a0ffc7031016205c1548a2318c641240a1888701ea29dc5fe8c0719722a7431a8a79030e17f44948cb0833f0a8c00ac13f0029027647185b2802b0a9400d8075007e0054399873b0e8e1c4413e86a114ee2ff4754822b0139005600d80150552067a00ac01b053a0a9400d803f0e0600544648bfd1d520aa438880750dfe027605587110c1e089c00d87030f0a152404e90cb0c1a09fc3a680f509f225fc20a839304a60abc0ff8344802b0aa4152801b00ea00fc381880b0b160a741e9892d0d4229dc5fe8c0717f6340c5a78c4f002a02bc67689ae815f156c0574015854a006c01f80750552162c14e86a114ee2ffc72e8c07169e2ff465c83d3125a02ac388860f0986202c00a8785013a183407a84f914f215ac6ce46a1910e220c04e43d380ea02ac15487110036162c14e860f09860a9440b8015007e1c0c1e98a7717fa2ffc6818e5d133e26544a184f909ea1dfc350860d8c1e089c30686b72195162e1548711054a006c03a80ab007e1c0c23b89390e7e08541e98a7717fa340c4cf84fb09f2109e77882d0813b1c4404e43d385521c4403a82a5110e220c04e829d0035005609f8014835f21e42fd865e802b005407980dd00ea02ac373860f084e0f4c94240158dce0a9400d8075015600fc38182a9002a1a5413e8733035e23245fe8cb9138506be34a86e7126e17dc49d857909f618e4706899e802b0a9400d803f0e0600544648bfb1afe0aa43738075035e1ccc3a08747164e0274115ca3b1b3506be152801b007e1c0c00a88c917f635fc5fe8cb905521b9c03a8639165e0a7400d86ff013b1d340d7401585521b9c1528075007e24dc00a822b0e661d043a38bb30daa1b4c43f81af110629dc04e865a835f02ac3078c67035d08ae00d87030c6a32e45c38bfd189223144cf8887110613ec27c858b0c19005649b82a5102e202c373801b00ea02ac01f87030bf6277461d80150e821b0c0108639053a220c5c3860f1892130c7c64015854a205c40585fb13ba30ec59a8b530f862b5c57c85fd126e0aa4373801b00ea02ac01f870311ae005439987470c1e130c35d8b0510fe0d6c37f80ab0c1e089c3c2854904fe0ab4800822b00224e6c2c5487f910e2c4c04e8a768d771b9c0558b97164e1d1c3078c670e661c0c60388c5110606be3c286bb05590056152801b00ea02ac01f829d0c1e130c11381af153a005437fca3b19810056261803f054a1c0c3c2896d0a9209fc4ca81311892061c5c38d0d0c72005456c41af8e06301c62688c5132a220c4b64075807e0a9438188251192301c5ff8ab115de39740d7849700fe0cc419786ff22863e144a488e30f4204fc03a47a181c603bc07a80f305862b3456a8a4514ae0124097c1bb03f501d601f82a5104a1bfc154870311922ffc72e81af092e25244718f8500fe04bc6038aef153a2ff465c818705460a5c098905514462fe40dc85f90c6601d42f641b98aea1a5411481b88dff04fc09781af0b7a15d434a86e7052e4f9222bc695162d06be09f812f0552006c0cfc27d053a1d32097c2a5007e1c0c41288c9180e2bbc097801b092e01fc19882af035e037407a819f25c90d8653f82eb11ad067e0d780f501de038c152803f0e0620944648c0715de04bc00d849700fe0cc45ff8e5d0f123db43278a5915aa2d9c0cf91431f0a0b0a0cfc2a50dfe1bcc53f85b9033d06be097803f054a0aa438188251192301c54e801b00fe04fc24b8bff1cba2bbc5fe8cb900d2061c14b8131028604dc29f81af0e820d845fc860886c314fc412801b092e0cbc16f83310d7e2964a4c801f05760fa43198ded1be20f6c46b8a2306c21f9c45a41af825e006c03f82a5007e1c0c41288c9180e2a740c3813700d22bbc24b832f17fe39745fe8cb90c7218d403a8f190bf6066452c94790f8504be01f82a505521c0c41288c917fe39745fd8d7f180e2d3c5778bfd1d52124c151813f025e03d427c8b2d035e491c1c785630e82132c2db845908ae251c1978bb303061b4c36a865d0cc617ec2fe887f260104be01f82a5055204bc14e8a3b0e22330217ac0ef01c6146c0a185632582166427493ac825f00fc15487110f0a04bc2a882f5035e1ccc3a391810b161e8217ac71101ba03cc50882d1160106be24982a5007e1c0c41288c917fe39746038aef153a2ff465c86390c6a17f403a80690332296464c8f8516b63e4a034c06905e901d603a801f0661066636185fd14b229fc5ad86d70b1e23844a0412f892600fc15282a90e0620944648bff1cba2fec6bf8143110e2cb409787410c4a2c9c0cf8661128e1b7c68e412f965a038c152803f0e0620944648c07153a050c52d8a6b110e166424982a917fe39745fd8d7f025e32647c2894711c6050c0cc8a490db634720ccc8e3110e050c7248dff033206bc36d8e3c825f2fec6bf8bfd1a0632e401f82a50e062cbc593862f11c617ec4cf899509d217c40974b2d854a00fc38188251192301c54e814314b6221c24982a917fe39745fd8d7f17fa32e43728069165a008431a85fd14b22d6c5978c991f0a3e4a597c6c3164d) (ReplayFast.packedGroup 6 0x1f22043c08b0a99019e154800b00ce0024079870f018d019e00480f30016021c033808b05520436518810c80cf021c00480f500160aa403340ab896a34e46cf8554810f002407980ef00161c0c04381150116221428d88c5180e2fec5358b4f1afe313c05582a30552060422b8599077e4b0417a82e50c9e05b460f8b1b0456268a055c087022a022c00480f301ba002c154870f054612f405582d1042904561548114807f1c5425e803f02810456043800901e60374005870f054604fc16881150a8a367c69c8f46822b1c3c50886671a72055a043c2a90016002406e80f501e6021c0458885022a1c0c4628bfb189e35fc6038a6b01de1c3c51a90551ebe050c6ed81ff0a163c7c30883bf258210ac91c82e50c9e268c60b8b1b04571db42b741ff946a03cc00d80dd0ae212bc634822722aa09443cf85ab0389021e00480f500160fa404341f78ea64d320e3c7530bd1067e3e2867482f70b241f3832280130aa409f8009001604a638784ce801b0034094416f8e1e525a086ca431ecd02862fc863480ff28c47b340098552002c0048355148628c4571400985520d54005870f027e028c086807f00121c0c44188c5180e2fec54e8a6b169e35fc62780690142050c28d86e50b320efc52d831905ca158c27484f50be22c6c08cc9a316ce32a43b685b90bfa197a050c00900160d54151813f02321dfc3878157154608940509001227606fc7ca41578612085c2a2877f0c02462a08cc4b51a72367c47e410d80161c3c03f80090e060d5409f82a3097a02ac3508215118a1dfc3a68c07055a1f5453581430a360efc16f8343068210541cc82d081e313e41c9409d8e1e34ba03fc2a906aa5254151800986aa002c00d809d00fe0aa41178009021a050ca32400980160aa41aa870f0012031e09f80a38e9a20e2004c355013a006c03f82a900161f241178a350e06220c3348bfd180e2fec7548cb9153a313c034818701c204fc0988f670012160c923838f14b229345ad8af3141e17ec328835b09964452004c53f0f9228d400d8571094631a41138dbd04fe369c3cf800902523f5204ec00b0972027409f851e813b002c25c809d11060aa43878a351bbe318c0a1808b14ee301c54e8a6b030e01942b8850b1e3e0efc2248678813b0d5400582a9045d021e154904a80eb2ebc57940738efe1ee2033ca43023500fe2928dde801700fc005813f03cd01760b78eae801704fc00580f301ea037403a82a5007e067c1fd904500ba28e40e3856d1942089c3a6915480bb0aa403940158aa22492005c015052e00fc033873b001615d4399822920aa005403a82a50e06021c51d809d118a301c54e8a6b018e04c40dc92f104f6185c78f853b0ad2028c0f1805d1c99031e1148575030e019412a92f11e9a05cc0f184231e85021e01f80670e76002c3998695002a0a8c85440678016005403a803f054a1c0c043819f013a23145fe8c0717fe0aa465c8a9d14d6397431a85f9037204c40bb9021030e004403381f503ee031c49485ff01860ef41dd81570a4e202c40b9472818f031c4a389491216241c47280f10d21031e40583cf0bfe210c1de83bb0a4e44b204ec875261622141f7853f18c640f447d84dd17a9021e00a82a300160aa4511905480e7288c824400b827e067c03a82a5007e002c4418a77180e29ac03987330e8e021c06e80f5030245541fd8227023232841cd856c810f067c01f80730e8e1d0439982a50016220c53b8bff1cba301c54e8bfd19722fec00a8075013a021c0ab81870262050c0ff83ef0a7e39ac2b68ca1044e369c6de8257001204a2043c7bf010d027601f80730e820a94005888314ee2ffc72e8bfb189e301c54e8bfd1972067c00a80751016205c04383cf18ba1f0c5d086f30eda353c4e28ed7099a05b442a40879afe220c381882f0bf6025c3198347010e0fbc29f90970262400433080110eda17b2043c14314920d5c0c3876d259101ce152803f0016220c53b8bfd033e005403a8297018e01cc5ac809d010e03d4327803902f6165a043c88314ee2ffc72e8c07153a2ff465c8703004218d42fe8157030e050c09e83ef0a7e32a42c4856d174211dc5fc4073802a0a5c152803f0016220c53b8bfd1a0632e45fd819f00ea2cf4039822b01ba03d4043833d03fd021e0cf801501ea03bc07180dd00ea05ec01c8086845700fc152819f0016220c53b8bfb17fa32e46818b3d00e62bdc0638015052e2ffc72e8c07153a3aa403a8703004218d42fe8157030e04c40a1813d07de14fc0ff856d08ee328487f84c303320d6c00f838c83ff14fc1f783671942127c3f0415783ea07dc87f40c7802a0a5c152803f0016220c53b8c07153a2ff46818cb91d522fec0cf80750e06031c06e80f502ae193c01c836902f703d41fd80dd052e071c2b68ca1093e12ac1138da704a20b540bd409d9a0600fc152870312c617ec04e899482af2cf403983ce818f205c40580210c6a17ec2fe83cf0f8624a457c81870262050c09e83ef0a7e055c6548ca1093e007c261822706b6190c1c6835c810f067c03a83fb054a0f3c57b803f0016220c53b8bff1cba301c53580150286071c2b68ca109860d6444b83bb0a4e021ca3e407391061c0c4b185fb2432025c4ca8635098e239407a80f30a09002e0cf801500ea00fc2a180730e661cec3a38a230f0a))) (q (q (ReplayFast.packedGroup 6 0x146c1de824b02720d2c6548c3d04aa479c30a84890ac50956485859c8497146c0048823002a2824456829d05520a8c032822f180e29ac0c18885077a468c5ff8e5d169e2fec03b806b0eb21dfc77881db1cd20b3435c87b30dce522411481750ac6122434885a5120e1a920bac55f098e05d464b422f8e12231c77888850b89081e0258a090012208c09f88ad040e092c15482a3045604c453781871c8608ba125c207001204fc04082a9045640040de843c845f1c2446383e71de221d417e817101da4712115c77f128a44ea103c29d0095036e14089711255012e1548015098a04fc00d8009145e1d643bf8750806b28bc6df4015809604fc00a80dd0c35005600488230e0627ec02588c917fe362c6038b4f15de2a7400a81c1006a020c249832f1eda406c0c386e5076204d42b18067895a16a201ac00910461c0c4fd804b1192301c54e80150382019c09f829d169e2ff465c8ea9055200d445680db030e1b9409881350c120c0421584b10cd6076c77884f91eaa0e3c2b5885d1636479c5be81ff8afe0502097c2270c1d036e09f806700960aa414e803500ca0e540c1800900ee019409f88ad006a012c15489fb10461c0c464829d00ce301c54e801503822ffc72e8bfb1afe2d3c5fe8ea903b63bc427c80f1082a0e3c2b582af068a0d2c8f384770962134c30182bd193a0b3429787ea802b04fc02582a913f60024411870311920a746038a9d006a1e142a880150106036a00ac13f006a154402582a913f60024411870311920a746038a9d0f0a005406dc921030d005609f8009115a00d42a8806700960aa44fd88230e06232414e8bff1cba362c6038b4f17fa340c65c8ea90f0a01ac03b82cb03b63bc43a684f901e20e3c00a86b90f661b9c30180db08fa529456682c10afa21ac525874106da135206dccbd128e158c16084cb08b24cc2033c2a3009704fc02580dd1159012e004801b0e0e020409f80350a861c0c4fd882311920aa46038bff14461e1414b8a9d1562362c72e8187213e1a0c2f181310af609fc14081c900964a2c55088b7092e450c097404b808e288c004801b0e0e318c24b8947120a1b7c6d684d7116500d638189fb0012208c03380db147628e400d80810e0e012c09f88ad01ba00d44428c0b17fa301c5fd8bff19722a746278d8b1cba07040c3909f0d06178c09a857d0af64a2c6548a59038e4a8c6a7944b0a4e25240fbc8e51b65071e36c8581264e18d201ac009006a0d9a0a0c6070c65036e38189fb0012208c06d801b11920aa46038bff153a2bbc6c5813f053a3d9c35c81f70106124c1978141062a3db480d82e309d213d40e3414181b6006c0fb8493028107de00480db00360aa409f882313f60a747b386b90e0623245fe8ea900ce22b406e866b03ee076c778874d01e2105437182af063d07de06d801b03ee11f409f816d001222b406e882313f60a74154870311922ffc6c58bfb189e2ff465c8ea900ce15d40bb866b03b63bc43a684f901e21b8c1c782af0dce092c2ae85c323160f5c2fc863514961d041608acd1a2e349c1a8890912ca21f44e341f781b6006c09f8009115a037441189fb053a1c0c4648bff1cba2fec6278c07169e2a745fe8cb90552019c5fb8141110a146c0e0856309d213e427a894b1de225dc0ed866a82830024411870313f6036c00d88c917fe397464e8bf7027e0a741548bfb189e08a43a686e31eca1b9c35c90ff164618f443b8963177a142c08ac7751395036e151804b001204fc45680dd0e0e020438189fb1046318c8228885118a2ff46038bff1d522a746c58e5d1eaa061c0e086830bc6050c09a8ca914b2512c5b38bf71006251a025c4970095019e38189fb0012208c23b813f06aa019c51d8a390ace006c040870700963284456822701ba302c6038bff153a362c72e8187213e178c5fb8131008e0452033c355027e11dc38189fb0012208c033801b1192301c5ff8a9d15de362c154814101060cbc06d83151eda406c17184e909ea0a7c0e3cb1b095a193c09a818681b7251406d416f8e9a1b8a0abc57d0585050609f8009115a037403381d9098612c423b882313f61c0c00d88c917fe39745fb8bfb189e301c5a7835501b6146c2b184f909ea19b4442894b0ce60b3206dc0090dda367c35c8f5f040e0b2a033c2a308ee012c15481408097002404089fb01121c1c381882319d6301c5fd8bff153a2ac45778d8b1cba0cbc198909f0d06178c5fb8c9d2286522402586ad0f4247640c3806701b621dc85c4141827e0d54004808108ee1c0c4fd88231b7e318c65088ad0aca221411380dd118a301c5ff8a9d1b1639740e08187213e2fdc098811589ae4bc2033c0090102178c3418703065e0cc402587a1030e135ca378db9017602f45d3405784fe015c70b400980120a92005c01b0ea62632004c0090016019c08a814102ae28344b881c682af25c43ac905a828300242628a0d022a1d2c033811500164d32094c70f02521d2c82d412992e631a44af41158012280c50081150016019c0b741158012280c26240c7887e163a043c38f203e18d2033c067001600244f489f5011604a2033c00913ee27a429940098016019c043800901e607da043c0c705520024079806701ba021a063c0c70552002c38a800901e6019c06e8a270eb2342c3da40c78552002407a800b0546) (ReplayFast.packedGroup 6 0x178a049c125000201dc0048059010604843728a971cba00540198a1f092620a409f80930eb226ac1e188df0dce2522092c059000201dc00480831052124c09086e5152e2ba419782e3238e406c1988e5d1b162a5465c80150066287c09f89ff0be213a44d0852d12a21b9c3999180824300540198a1f0dba01da025c015027e1d92019c00100b201dc24980091052020c4f9851b0066050c44a804b01ba04842b18b451692345457483bd26a20cc2090c0590002002441480770066050c041851b0926225483d82e30096193c06e82e1053a00542d484748097002441481430106146c249889520f60b844f9925b053a1b945498a97153234545748e5d16960ef41988563098e0c8a019c13f00ee0a7401980dd0546042c0259021037a4faa019c0150d3604fc0048059010601dc24989f30002146c14e82a302161d940258131030e2a5c54c80330241012e2ba8be0806713a427a89f309260024414808315d2362c72e8331065e406c8e38bf705c617c46d98b6715a616ec2f0857d0599000602c8077092604fc00a8093063e049402589e51456287c106810b0efe00040c0803316924e042b14001802a024c09f820d0096287c51589e5024a016400080768217076c213404b802a18fc09f801501260c7c085812500b201dc24989f300960cf406e818105a200cc5a4856302e3142c165403381de038c004882901062ba46c58e5d065e2fdc0b8945b0bc218b40198889111e1a320b8c41b083e05c219ec015027e0164049831f009601dc4f9810b024a0006249800901060004173cb49152e158c0c3850b02621e4a000c9f309260024414808315d23974198832f17ee327400082e711ca0ae41b0833d0b4e04f40348a93153235fc5a5884d0ac50cf641489f30926397464e8bf71c0e509a173c00103a2002441489f30926397464e8bf701062ba419783311b160b9c002806902e22a6428881219696158a000c1d1001220a44f984931cba32740418ae9065e0cc46c58001000615fc3f682f902422b6a173c00914fe092c09b945b1952178456a8156849700240c38a93153235fc5a585630a2221346d985a524910746004882913e6124c72e8c9d17ee020c574832f1216145c17489410ac623845a28b4b16e2313c54c89c9138e19640c34125863e024c00a805900ee04fc0e88a2b143e0494106c31f027e024c12541d1802a18fc00a813f021601dc18f809300b2012c092c12501ba1d341064171801220a40418ae91b163974198832f05ce2b34161857d11c217844a0890b28b5012e3ac804b134e3bc40b881db0e5e1c9c13d41258ab615842498009010604fc27a84e9067a31545c28a9700d2061c09b83410be22c6c0e88ca90afe264c5d08e3d0bf61bec3a08125136a1f0a1a0c1370012242c1a0857f1326194c32889cc868300244148ca91a462b541a08aeb18564b821a0c0091052020c198832f10da0b0c17489510afa1d046f28b9e867b15842498009105239745fb8c9d101215840048829092639745fb808315d20cbc2ad890b05d225044c78991130623fc5c58b81153a313c0c380af0cb22722191c4350b1a22f458d431f854601da17ac69b049d0a5e6d6822900ad042e1f68f7681270a7403bc13f002a006c51b84030aee01dc14b8ded1e3e14d422083a5073a042c1b9884b11a901de00a8403027e28dc7bc4059827e005400488ad05ea01644ff89f3012604ac1518076812704fc17a8009002a01644f989ff13ca22b4363829d0eb2024a17ac13f002a226216aca1f291d0b362bf82c28593173c31942ad8af62c8a12ac3f722f108be1818c62840f36cc6c289dd134201ae2fd863480971d641064015802a037409f88ac802b005402582a9053a1d6422d806b0096081c20b829d05520a8c09f84930012020c5048823062a226c14f8c0717fe2a745778d8b030e07041988f6d203604c409a82af095a18541d285751de2076c5f04207802a012c14e82a90eb20a8c09f82070aa2249a103c00900d6020c1038187153630141174207802a012c14e82a90eb20a8c09f806b092600240418a091046081c4be8c0717f62ffc5778b4f189e39741978331008a092c35c8137054a220c12a42a5892614248f285110ac5092e8ff843c840f0054025829d05520a8c09f824b1106081a125c04b00d6124c0048083104608bc6038aef06620cbc5ff8e5d1b162fec6278b4f053a04fc15182a9002a1d64504824b0d72095415282650ac6142c24d921484cb156c21a82650b190a9600485c90cae522a12ac5171216522497589cc8497012c151813f053a0aa400a8206845f012c151813f053a0aa400a806b213a081e42c86ec80d7012c50480150012208c103813f115a0a7415482a30efe1d6403b88850a3601ac4638bfd180e3aa454e8b4f030e1b94098818303b63bc442d8415045e0e4c2b182af08ee0d1452881fd1d1108be00488230096282409f82a90546081c14e88ad002a01dc442851b118e2fec6278bff1cba01ac6038a9d0dca08043bf81870262060c0ed8ef110b604d40e08d8b17fa32e42af861509e213942568ca91b0a1ef4483857f182625046498638840311f4485894117ee251c4e686c516462ef43ba4183929a19aa03bca15040101ae0048823002a2824456829d05520a8c032822f17f6313c6038b4f14d6060c03b806b110a)) (q (ReplayFast.packedGroup 6 0x16409f800b0096150c3cc400b9452002a025c001001a28a409f8ce3009603d4004801b010201641fb90470d36050c0c38a9d08122a5475489eb152e2ba4070848b0b260ac427e81ab10be0e2419386a71d4d038602c8001001a28a409f8ce307ee411c34d81430012006c040804b01ea22544978409030e2a4c68a8ddb1ca22a7454a8ea913d62a646c28c130d7e23c40d6408ba67614f4251810880b300040068a29009604fc671920b0972234a006c2a900b200040068a1d098a006c7ae813f0a861e147b388cf052d01de7548869069a217444685fb1312211202cc2a90002003450e84c5001204fc7b386b901c100361548001001a28cc262804b10d203d4004801b0102016403b808b1ece1a6c0a18895030e24bc54a8a93152e2a747548d151b1627ac4bc8f551bb62c6c6c28ba1100215ec37e85a50bbd01de1fb904a80b300045198c6301162262006c4c5009621a407a80090036020400089e9055228d40068ceb180e04fc54e8f67030e1ae409880591e3e14fc25784130aed0036262804b01ea002400d808113d20aa40008a3510d2318c0458885115a3d9c46286b9180e15d454e81870262462c78f853b04523e5413d81c3001a078a025c2a90012006c0408001146a012c09f87c919c6100c41384c51ece1ae4070888502421c0c03b89e9118611dc0b6847f180e2fec5ff857114d6313c6c5850b024a03bc0fc81810bc60ef41e094df247225d2092c009110a1c0c4618bff1b162fec6278c07153a2ff465c89e90102061c0e081f9026a179434185e30af64a2c52c81c7254636ca090c13f0012000451a8ce3080613147b386b90aea15343ac8ef110e605cc8c540e18aea28d47b3801b0a864e6402c84af18d205cc32482371a8e201a03bc001146a04fc67184030e0600242628f670d72012c41387c90036020444289e911863aac6038bfb17fe2bbc5358c4f1b163db43c4832f00ee038c077864f000e2b545af80e10a163c7ca71842b02ae1782070c009000228d47b386b90aea006c2b88059094631a40b981e3046d01de004804b000228d409f8ce30806209c3e48703110a230c5ff8d8b180e2bbc54e8bfd197213147b386b90aea006c0408187026204d41d580591e3e10ac03b87330f6a1b9c2f28683045a187405f941c80ef002454586390afe32aa02cca350ae24b44978404b80020fec102403383b6333c124928680030aa40004015a8b6178a000c13f002a002402c80831052000407a80330f0a287c070804b092601dc1aa87590eae0f0c34d86e702861b945498a971afe2ba46c58ab7024a47c42f1857b1a3a2924895407780b2012c24980e10066000407a80091052020c09f801503ce0a7407984a105a9012e00d804b001200cc09f8015143e1e143aa404b80b2125c004870701c200cc00080f51052020c09f801510d2079c1aa804b0286061c54a8a971d522ba46c58e5d1eaa01da070c015006604fc452855119a2016400a813f000200cc070849301ea002404181e709f20a741738059000200240418015027e00cc070849301ea13e441488691e7a0acc0f3829d05aa3dbc4528a1f0aa2277c4b087851b5a24145748d8b1cba0cbc0928c9d128e0d8437391810e66383c31a40e1943e0952019c059000203d400488290106005401980e1092627cc28d829d01e628aca478143112a1b948c78a93152e34545748ab71e5903ce43484f91e7a3dbc2b182b1168e2d247548ae910ba3d548a740e18066016400080f5001220a4041813f002a006c51b849706aa03cc07087590efe1e4434d8143112a061c54a8a93152e3aa468a8ae91bb639448e3828b10be389a070c0f300b2006c24b8033000203d40048829010621a47fe80e1028622540c3892f152a2a5c3548ae90f1103861aa80e081e7006c1aa8059092e04fc00a8a370066000407a80091052020c079877f0eae1a6c0a18895030e2a4c54b8d1515d2376c728833104b62adc8e38d8507062002079c01b06aa0024383803300b2000407a8829010604fc0f384ed01c2050c44a8187125e2a4c54b8d151b1639746ed83d081c3006c00a82f5001101a680d929f0bfe0a2a024c57f0bc100ce0198049053a1d6409f801514560a8c6cd86410935012600a8033145604fc246403380b2000407a80091052020c09f886903ce0d5401980f3092613e479e804916922a5c2b1806901c2145c28891e4809301640008009010603cc24980f510d220a427c8f3d05620acc7b78355006604fc0f38ae91b1639740e8832f024a32741b08121030e092c54985a7009235fc2f089230cbd048602c83550066362c09280f3000213e407a81d115d20024041849310d220a479e813f03ce04f409b84b7056e0a92079c13f002a28dc2464033827e079c000886900b203d400488290106005445381770aea1a6c34486870b4217e4019849309f203cc3c187330f2618d4285911b171503ce00486e70bc6362c1734033914e1a6c2ba81770d0e0fdc29f830725e221447364001802a04fc019800101e6037450f8f671982024e3d492c280ef0cc4296832e8097287c3c2869b1fb50006000804b002a00cc50f813f0e960832000c093000201dc0048059010604843728a99169604fc24989ff053a0a8c2b1810b02e1083610683c2812701dc2b08092841b1ea46da4125801220a404186ef0b46) (q (ReplayFast.packedGroup 6 0x5cc0b3869d0aea068c0d08fb902f70144a03867e82e7208c38387030e8e220c45f8bfd17f62ffc6818d8b1cba21ac4cf899b243243ec4b287191c9644ac2418c430bc607ac992412b80021abc02c8107078e3ee2011c0010802006c011812b0e76052c0b9811702f64e4c9e683a507aa06041a382af1c5628cc34f8767112a1e745e98bcd178e2f2c57789d1189e397495181ad092e0214414832d2286397c7e741ad8002100408b83a5257e4b9c19c417b800205cc08b801b0256052c39d8023110a1c0c0bd81811472061c0d594c5104e02146038bff180a2bbc6c58bcf0d06178c2f2822d0f3a1b642bd8767228e2e7c56a8b6328020b9417185ba8357000408b891e830f0004442801b0296100470987670b3506060008117080215dc6f68f1f08820e920bdc0d3025505de00080dd1f7200e44a84173825605c614d801a82570004200812b022e05c435993cd1c560e920b8c001004604ac09e81170802006c442815701ea04fc24b816fa0ea3aaa0abc001027a221408b8401005214ac109869d298a06940d08c07026241e453583bd004e3caa09ec001022e10040778029208a3ef43d6826e825700042008e7f000220dc09f840101ea13bc280802300362214381812b010a53146828bff05c2362c6938acd027904fe00084010fa504f641380850e0e125c044868305863aaa095c001080220dc07a87030046221400d820501de1c1c41188bf17fa2ffc65c8d031b1639742438683025604de2418fea825713bca06823501ce32a2090c001146a1c3c357937e81df000434e8fa71f5a4cfa011c0010802006c07781170046059429f83670e8a06843f4819b1bda047451c8665119602c41d083a51be20d741828463061904760008401022e05940cd806503420d9c23b853f1bda1fa43a2801b01ea02b410787a70f5a1c1c54382812072301c0e481a707b9008e06980230f9103c60008117080215dc6f68f012016110c7c74023800203bc08b840100461acc3e683a48047000420080ef022e02b43b9801b004601640428707092e20940448883150e2fec5ff8c4f1cba03c464e8d4e815b00040b4869d0341016600086af2225008e00080ef022e1004631815b0606008c11c82050d6a02b2011c00101de318c18187030802006c51c802300b21dcc4418707104622fc5fd8bff189e397407889cb139a258c4b2890b0e32123c45440f181de142c2918529293a22a423b93a881df006c077829b0f9103be0008837080214fc2b680f108ee37b427785010e8e006c14d80010a7e0594200801b146e1c0c41280ef110622fc5fd8bff1cba03d43838cbd128e05ac4178097068e425a07ac0010d5e3efa078c00102ca328471782fd066e3ee46a840ef8002209400d84970802084c0b4869d0e0e02140d081a301ba3ee449e80530af237c41ed8bdd10ea0e5c45f87e525022ffa056c001097205a417d839f1a2605ea041c3031bd9016600080a90d5e39140d24023800205a434e8fa68017340c7e0400185520002004c86901e100060008009027e28c409b871301dd00260008137027e00243ea83550e99002600480ad104e016442d8083026e002c07a89f719d60a745fe8c0702423aa454e8aef169e13e44bc8187248e02d40118f5510ba07043b580428047002c14e874d00160024056805913ee0a7408e8137024213e442d8ceb17fa3aa407a8083180e2a740c38131071e0d1c20c80010e2604fc09587a70d7244ec8ff8157084a12d40ed83091cea3644135802304a504ae00081370e2604fc90a40ad800204dc09f80590016186c09580ad0e9a1f52056c059001604fc30d812b000204dc389813d015a1e1a09ec00b027a146c09f8137000212f438980590012186c09580f510b610544fb8121110a13e446287bb17fa19ac75480f10e9a0abc51e8344828708244e589cd12ca115424e413d8016016409f813700021c4c30d84bd03be04ac11541358a161e4a08ec001026e1c4c09f816f001102b609f800b015a002202cc001026e1c4c02c8a31027e03be1aa8cc08157205441080ab1e0e1f0a055c815104226e2040c7410d7d016609e813f000204dc38980ab023a0d54085812102e601646038a9d026a03740b880ef0016280c02c8c07169e1dac5fd8c4f14d61c0c00480010a36221418a81810412359404083bd05ca0b8c4b292a32472271c60b86db123104d609f800901061b940c3857502622f8208ec0ab000204dc389813f027a002c08e810b02e6048427a84e9026a03740a181718dc20c043338428828701646038a6b01ba002c20b8009104e020c28d88851eb206041708080826b000409f871302e60024413800b0106280c02c8c0717f62ffc2af855b153a2bbc5358c4f1b160cbc7b6829f0382061c17083b3026204d42f885a902e22d9c654830129c6012208ec001026e050a055c001026e1c4c09f8355021605cc6cf817120023ca408e80aa82e712d47a34171827e1e4a0abc0010e2604fc8ff86ed096a291a0a1c13f0012002c27d8584827b002c09f861b026e000439583551de102b64f680ac826f0a8c0054125885e0d2424e41218002289c004875901c61ae479140e3944e1d64389922881c30e3c31a8a7908990206071842116362bcc41e864e80b3002c0048703140633aa025c34d27350036514898d0035002e1548001001a) (ReplayFast.packedGroup 6 0x3e9a19ec0011f790246000809082c700040b141618002058219cc0011aa5059e000816682bf00040af433780023422199c00119990236000808c82230004088432d800233d208bc001022d0c8e00083fc863f00041f5430d8002101a047c001011d029e00080a6815300040544309800239ba183c00119b50c16000869c8607000435742fb80021a6217ac0010d650bce00088d085df000434f418f8002063a0cac00103290b9e0008cd885b700046b442cd8002355215cc0011ab90ade0008c9e8557000468942a980020fc2152c00108150676000819c834300040d042a38002100214fc00119890576000815c853b000465f429780020fe2107c001041d09be000840484d70004206425580020fd20b4c00102d105960008164849700046a1423b8002335a11cc00119dd03fe00080fe82ab00040aa41598002056211bc001055506460008190831700040c541078002041a0cbc001032d06260008188820b000408241538002054a04cc0010131026e000809a833700040cd41a38002068a089c0010225069600081a4846b00041cf422b8002009c0f282990045070e0008d1306be0fac0e183da841b12cc6cf41578002009c0ab81e483cf15ec37e85e480f701ec0378ca883870ccc1cf41ad8c0e18bc2be80af8af623ca044cc210f862464a4840278002008c04480270e7606b408b80af080a0f5438081c30a360a9c8b08767112a1e745e48bc71796340c62783f31cba10cc0b68e0925464474485868d03ce21ac6a7816b091232749278829034e327c70581d90a71079e3b3911d0d1a32e4380873b09ea261c8ec88ff0476493a057c001011206b408b80270e76008c38181c3110a23145fe8c0717f630146868d03169e313c5e782a701d607ac38088230f3a355c3b188e30d7e02bc2b58e40815f02bc48585f081d7146c39d87670866079c88e890b01d507ae00080a72435079e39d8767086638241888f7b0745070e0008089035a045c0138469004506b601182a1004f000404481c3022e06b4202820f246234240138001022e0e920d6c023035a146c0e180890e0628ec44281d1104623045fe8c0717f6340c5a78c4f03ce158c2b584890cde0fcc0c341e7804602240e181ad1476074428d81e7030d074600086af1ecd06b600081c3022e022401183eb02ca0164095820f11061c0c41188bf17fa2fec5ff8d03189e39740e883f303ce071c44188230e0606b20f3c88310461c0c45f8bfb07e62ffc72e8c4f0abe3274404890b015e25020e8c00110461c0c08b80890046142c2ad85170a2215744818bf70e0e39043018d850101071e23e84890cdd070e000808900460a640e186b3080a41720e1c0010046071c28d84fb03861d1c0448703104622144648bfd180e2fec6818b4f133e266c2b1856b1c7e124c1f9869d1f79071e000802309f6070c3a3808907d6071c14c905d0d661a743818823110622fc5fe8bfb1972340c1f990fb10d648647208e1b18ba44ac5d282e905e6355406e8976838f00041f5802309f6070c3a380890a2e071c38188230532157482e88c90d3a2ffc4418e5d17ee29820e3c00102ca0fac3598fbb03423ee43bf805119ad070e000808900460f5435780f10e063ef428d8885092620940d6c9d50ac50226069808882db222c90940eb89ea26ba044c00101d61acc2028089022e083c0b68efb21d506ae00093cc82db00040b6808901d6045c918820f080a06ac0d68f6921e202c416d41ad800241e401281728357000404480eb022e1acc39881738002045c3a6825882db000404480eb022e48c4011828d014d03ae00080230a3a1c0c51d808902ae05b44118173110a22fc6038bfb14d635fc62781870ee6054407589db223a29249548d650c22242ca6f82ef05ee2b74579418780021a747b141738002008c51d808902ae05b441181170e0614740958773110622fc5fe8bfb17fe340c62783f31b1639744e589cd12c625944858e4b02e6353c5d091d90da216a430182b910d61b9c38287330f6a1ca49ec41738002045c37d8c9d07a2141a0b6c0010e9a437a0abc28d004504ae000811707d602b2078c00107d604aa044c2870047000400d8401004603c439d814b02ae045c044816d030228cc3818173110a061c0d594c5104e02145fe8c0717fe30146818d8b179e48644cd85e30bca1e7436c89bd0d1a0b947ac4173800210040b287e8811300040ab8117003603c40a5873b080205b40c08a39035a0f549e683a5092e02144148347055e38ac044869f0ece1e745e98bcd178e2f2c5778b9314ce27446278e5d065a1a0c2438e03228604dc4d190b882db034c078415780360a6c078413d82da4ea208ed325251207ac5fc40f18002100400d8173022e03c408e80f5027e060409e8a37092e22140b740f1800205cc2008157146e4f349ab80f082af00040b981170802006c38181570f9204ac056870710461dcc44188bf17f62ffc6278e5d03861d040e383f31396353c5d08965289632f20e3c00102e6055c2008117015a220c3e4812b10461c0c45f8bff1cba006c383850b0a4614a4a4e847717f240a20e1c001080205cc08b80ad11061f2409588230e0622fc5ff8e5d17f6313c5fe8d030046006c435899f2432238c6a7836f0e3105ce0008173080239fa0e0c6f1288505ce00080230802006c41b80f5027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125ca4c870705ba2fe41f38039065e51bc6dc83530bfe02fa0a0c141054205c40a0c7470046140c07e802710d20c140ae814102ce15d4115848f0a36339424c874f0926158c5a38b4516923aa465c8d03189e25e487e885d0c6a43ec2fc86071e661a1c5bc88750862108224cc023004e05740a082990455123e1828297114e02b40d18687019a25ea115c57502ce0c1400d826b14a606840d1897b019a02c42f58d6e82bb0c143a380230a0603f401388690282059c0ae822b19ca22142088d6d004206840d18bfd180e0a644bd80a7157a3aa45a780b30afe15ec4bc876b0e7108ae0ae81410aea009c011830510d20a642478bfd19d608ac13e448f8e8e008c28180fd10d23aa465c8d03071e18d44ec8965203d08ae0118869118a1c7c3e5415d8282009c01187470a0603f4434801b02ba339444288c500422ff45ff8ea91972340c2c1897921fa217431a899f0c0e1b345bc8b7f175e108491592d5139d05760b383050a7e095497881a1034603244bd4141850e20da08dc2c115a22bca013c22b091e009c044c2ef054a0d92013c023004e126428d822b091e059c0ae808910d235b44428a3f17fa301c7548cb914d62d3c1538563056e11dc0a0803305f6046c424925904524fba08dc51b004621a46b68c07169e158c104873b17fa340c4cd8965133e2214411856b23c2238c89e811a893308ac247816702ba009c15382cd056e0c2401981db03b212c41138132806700cc184448f81a60572115c15d0542009a0aec0270112008c434830502ba15d411583250a360d9420182a51ada22145fe8c071d5232e45358b4f0282158a201c2b7011e179c1554141841211dc0b38869033a122c06e8309001221741c7803900660d2c23d861923ce2dfc00f814086cb059c0b1808f07f508ae0ae81670aea0c14011822b054a0b6c0d1897b011e02a40668bf11e4908ae3a3802301fa009c04488690456146c6b6888517fa301c0108ea91972340c5a7890121fa002442e86350ac610bca56422b860a009c052843482bb0c141158365054a058c04782ab061205740d04163834a068c0b1830886cb008c013822b064a1474182808910d235b44428bfd180e2fec7548a6b169e313c1468563030e0adc1048a3b091612740a1845304be3592192c305055202b421a808f061108ae14380278112008c434801b03d20c341158027060a0bbc39d814b064a059c6df8a390eb622144628bfd180e301465c8d0314d62f3c4cd879d0ebe1d8c4de8119011e0aac1b293f6864b08ac01ec027007a0c12115c01b05360c3400d8023060a100c41b857502ce068c4bd808f01924bc4192827a82af0c34102411b804621a445f945f1a9d022601184f90036140c013830502961cec177830d03e621a404481671b7e28e425c875b0ada2214285853b118a2ff46038c05197229ac5e7879d0ebe1d8c08c808f0556078c54041198336247418486390c6a00e463287aa8113008c27c801b0a06009c1478304804f0c34201810506120aac0b181a28047008c01381e5054e022204ec117034100ee01d848c8113022417a8027146209bc6ac40898046046c28d802703ca221404e8a77180e2fec5ff8aef169e313c6c584990922158c08c8827010a20149448f6d0be2202404486fd04590466011811b110a027453b8c07169e146c01381e5093212442b1822b02ae045c1818119033a123c1fa411989ea146c4428a77180e29ac9608bfb189e35fc3818131066e35942cc801105ca17c408c85a88933008c08d851b110a027453b822b180e055c535811706d20aac247c22526bd0da6191819b02620cdc30882c71e5505be18180a903490276115811702362214011851b004e0794182816f0922055c0b3819d00ca027418a8827298a02c46038bfb17fe2bbc5358c4f1b163db440285f116ce538c1f385e10de215f4044416f86460da415581a48237009c0b782f5023505be18f815702ca03c411581170256066c0b7803a858b266c4cb8081087636120b7c023004e0794248888302dd08d635682e90dfa476201dc1650556070c6cf82c504690006000803a891b00046a8448b80021cda241c001093111fe000874488eb000429c4471800241a2234c0010d1d04ee000813a88cf000423842138002084a22dc0010d1507a600081e888af000430542238002088a0a2c0010289114600087ee83e700040f9444d800219c2224c0010e09110600086aa887f00043324029800200a221ec001151910d600088b0884f00048ce441980023ee20f2c00103c9105e000846687ab00041ea441580021ac2209c0011c49073600081cc881b00047a0440b80024cca204c0012461101e000906a880b0004531440380024cfa200c00127f10ff600093d887f7000497643f980024e1a1fbc00123250fd60008da087e300049ea43ef800239921f6c00123f50fae000845087d300049bb43e780023f0a1eec00126690f5e00092ca87a7000476243d180024c3a1e7c00126890f1e00093488783000453a43bb80024d821d9c00120c50eae000934e8747000495e439f80024d8a1cec00126710e6e0009342873300048b0439780023a1a1cac0011da90dce000907882b700040ad436f800243521b6c00122010da60008fb686cf00047d5435d80023f921abc00120990d560008fba86a3000482e43418002) (ReplayFast.packedGroup 6 0x2d472087410102476456b8a591b0a0784074834f05820e4205ac86909da02d20a0c3030152068a05ec30d0036009c01188690ee602f441b8029045e412c05788830e0e208c45f8bfd17f62ffc6818d7f1b163974243811d0d0604dc7208741010229fc52c80bf828e198205ec30d0036009c01188690a0613b427f8205005208bc44180af0e0e208c45f8bfd17f62ffc65c8d8b1cba121c08e8137016b18146c282cf010225da057c30300b20fe4088829e80ab2934547815480a7258c47191cd21fd009e013802310d2050405f873b02fe014c27c82a700aa034c03480bd090a11e40d88333067e340c4cd80af0dd21bd48ec40af80a6009c05e848508f2008c43480bf0e7613e402a814102fe0a9c069806903620ccc19f8d03133625946c28c1316fe2c6c4cf8ea90b0632e40d6851b015e2dcc6c58a6b17961e748a389bb0af623ac796862f016a2bea057c22d015e179219fc1ad0a36008c27c886915ce2c245b58bc918a60cfc6268b0506ea1ba437a879723b205b434b8cf31c4e305c60f82cf17360b8c8d94375804621a42c1873b0f3a17942f187630af61f8c35f80b5008e296219fcbc90e76008c434899b12ca361458d833f0dd21e5c55d433f97922dac3ce85e50af6451a199c02310d2205441083212176266c6268b05216e0e2a05ec053028205fc01380bf0e76008c27c82a701a601a428d816700aa0bbc4348563168e2d347548cb91a062f3c4cd8963017a0ccc11587630dd21e72199c4f910d2158c5a38ea90b062d2457480f301d247ba115c06500e226dc1c7863906961eaa05ec02310d202fc39d805309f22d1c681899b12c6009c7548583169a2f3c5a28d15197205040bf82a701a601a428d8055102a208465880bd0f3a1ba435140bd904220546588b7d0ec626ec3468f2d0c5e02f430341ad8a36008c27c873b10d21c0424988290ac632ec5a38b4911c2340c259406985de0a5c1ae83eb020a0cb202ac0bf00a60a9c0bf814101a607ac08280550e2a1a4a02ac023004e050405f873b02fe014c27c80d3054e07ac0b3843f0a36124c24c8cf080a705fc17780bf0e760504013802310d2006c9c9814b03e609ac1cb8167010a20a40d0816307f60374088805300aa24f41ba857b19ca01a431a8b8b19722c144bc81ac80d3125c2fc833f0f3a2f4c5778068835b2b9c5e4901b227a1e720bfc0bf0e760504013802310d205fc11584f9054e0b5c4138ceb17fa301c65c8d0315de29ac5a7899b243225940d68885062a1dac28d84850362361458d815d16fe0014171860706560ee41bc8634835b009c05f822b004605040bf82a705ae209c4348ceb17fe397427c8bfd1a061cec90c8333133625944cf8ea90b0630145e78c07169e32e404380e907be158c1e28517137a01c40d6879d14b223bc9eb43df804e02fc1158023028205fc15382d7104e21a46758bff1cba13e45fe8d030e7648641998cb91d52121423c81ac878b009c05f822b004605040bf82a705ae209c4348ceb17fe397427c8bfd1a061cec90c8333180e2d3c5778cb91d520cc42b182b10a2e06b2199c701092643fa16bc16705f60fdc20880a707e216fc0ed8063078a518a115c027004602fc39d814110d2006c0a581f3104e33ac0428bfd180e2ffc6028d0315de362c5e7825b0bca1e742bd8763228e08ac40291d90c0a266a115c0bf0e76006c0a58027004621a40a081f319d630145e7879d02fe14fc12a833308a2089c51c8c690ad905fe06980bf8282009c011822b017e0f7c24d848f09f2146c2498563168e2d145a48c4f1cba0b5c4148c9d17ee0b745908ba117761dd40bf42d78aea059c1828f6707ee233416b8689095a13162f593e4891f126c182801b049e07ca05fc22b0aea0c140a080bf091e3d9c51d871327c9123e01180bf09f205040138491091e104418a83f6891f009c05f8491004613e4115814110d2123c6758c07169e158c2858924891f0c147b38a3b0e1e4b5a05fc027004608ac182814110d2006c0f98827017e33ac042888517fa301c5ff8aef1b16397421884971a0a1c1c16e8bf70f1251bc2f292230bfe1eaa218ca351ecd08ae0a08305004e008c11584f90a3a123c1ef849b0862124c2b18b47168a2d247548d03189e3974a4a882905ba32745fb84b30e662e840bf875f0f661b9c4a390ff121621743139222896720a472e8bf7193a2ba401188691336267c720896316e2392c170901b1bd622442e987fa895b0dcc250c305033a4f0c184449b860a28c47b14499804621a4681899b12c6009c75485831972050406e8309071e18d401c834b1e9d0f7e182829702d2229c0b180ad020a0c24029805507be3bf44288684891f08ac0a08431030e28ec24741ad804613e4434899b133e48644b28b1b1a4e2df4604808701d206b2247c3051b5110c6146822a87cf0e3c31a80c3260108ae013822b04d628dc1cb8f77010728dc135801b01063ec42bb422b8036009c2338085004621a44138ceb17fa301c5fd8ea91972340c5778a6b189e096c05f852b110a20146b1822b0b06479c4c5838f07720ad40748e492446189490c422b910a14ac011886909da18146c2815d131202043b889ca82bb0b3c31a802118ca15fc65440bf804e008c4348ceb17fe39746c58c0715de2ff4413801b010a05041828255015a412c0b181050612)) (q (ReplayFast.packedGroup 6 0xfe015873b0046005427c803f004e0a9c0698165014e1d9c4348a3f110629dc0638bfd17f6301406e80fd1a06313c5e7899f0f3a237c37386c5008e1c3436b8fd71a3e142c8c5871d04da094c9828dde808f008c434801509f21cec5fe8d03133e266c6028bcf180e2d3c013876709263dec2b185171c7d00fe00a802b055200fc1798e52807f02a4154802700561d9c39d8023002a13e44348a3f110629dc14a8bfd180a059448e82a71d5232e46818bcf152200fc0048f7b0622240400f84d880570c0c0238297015e02f4053871106ba068c0b2829f02c200ac67440bd85320052023c015004602f418184f9004e220c53b8bfd180e2fec5a78c4f023a1c3c02380a70242031c39987410b92054c2b189cb08f225943ed415389f2145c28887da818f009c4418015004629dc5fe8d0319723aa427c88691336267c4b280c68243008c00a84f901fa26dc1cf829f0ac606f460c40c78b06491c01080e10d9a031a023c11d0e1e02f4011801509f221a4013888314ee2ff4754858317f635fc6038b4f060612442b1828d0a2e144409087330e8217243ed884f0c4a196c33080470247372c0a94121802a008c27c8027110602f453b8c07169e12442b185110a2e0e7c5fd8d7f15de2ff46818ea9060621a490c899b137a213c090812301ba067403285c1065e096c15a91e505d642ea091c86914ee2ff4681899f00421b343ed412190d2203c40d9301206e42ea08ec0271106005401180bd14ee301c5a78bfd060613e42498a3b104a158c080864701fa3d9a05ec015055202d414380ae816b0aa40b28140802b0054091939304d602f405a90e4817b005400d812304d6048205ac027002a1d9c39d801b02961e745e58e5d179a299c5e48d0319722f1c05e802310d220a408e81372286121c05a8e408247009c0aa801482434e4c179829b035902c62be82b513c101ce00d8029087a02c47b4897b0341005600a8a3700a70bd41358d58802b02f400d8027004621a44418a7717fa301c5ff8ea91a062bbc5358d8b002a06642c181cb00a6209c0429289100a096c039899b010229646c28521258101ce042928910d225948ec89bf0dfa4f22029c02310d202f4013888314ee2ff475480150332072c2c18bff1cba301c577801b0606014c3998741088e125c412812280a704841818199002a014c3878a3500e5072e074834b071d014e0138883017a008c53b8bff1cba006c412849717f2301c5778bfd1a0621a44cd899f24324784720896500a60a2c0f692d4824300540138883017a008c53b8bfb189e1dcc0148151254603f43a385af0241066600a8027110602f40118a7717fe362c6038aef17fa32e45fd801b09fe066441380852512201405a82e32792053c3c481ef1cf5066601380150046140c01484ff09da220c05e8a7717fe39745fd8c4f180e2bbc5fe8d0319723aa400d83030862125c4128bf90332252c04085271b09066600d80bd092e1e2401184ff09da009c0cc838101f60ca417089988333006c05e84970f12009c01188690c6a18e453c90ff051601e40cc41ad87f2056419b83f50222069200ac255035a0054825801b017a02140138883004629dc5ff8d8b104e4a2472e88690e0e04dc5308e031a0a121c8c48080802b005429f8165035a09540138883017a008c53b8bfd1a0632e400d88690606016405781a301ba1d1c4ec83f5012218e44cf896501921b346d3844f0fb5005605e80271106008c53b8bfd1d5221a40d6858304aa2fec6bf8773109e072c825801b017a021441380271106008c53b8bff1cba362c4348707026e005468241cb84aa006c14180ae835b09540138883017a008c53b8bff1cba362c5fe8cb917f6006c28184ff015e412c4138707090e047409b80b4817b006c013802310d20c3405e873b0ece052c3ce8bc9179a2f1c65c8d031726313c0d6939303c2072c118899f11be081425c88f7146637046378956840b008c434873b1336258c4cf8027112a1d9c8f088e5045e238c07d912b1a9e081433142318396009c18680bd0ece1cec00d814b0f3a2f345c981ad272607845e38c4f179232e4011886909fe36fc519822f070208c4470881d0da108c60138895004621a43b3873b0f3a2f1c5e48cb9179a2e4c62784ff045e0df404b92a3179639740b589c51a3e260c293893f102242ea117c027112a1d9c39d802310d22a444da857f0af6353c4a982058a4e053c4d141cb804e0c3405e87670e76006c0a5879d179a2e4c0d6939303c2299c5e48d0319722f2c5e3802310d208144cd899f12c60a6c6318a3323c2238c725912b0396037423f41cb9cba009c011886903962044243811d12ed072e4d788ff12a2072c59542058a7e059418685031b7e11fc0828309055644fc46581a283c30bcc05482db034604c40b28337112a00bc7e68662835b009c05e81558ece1cec00d814b0f3a2f346868669004502f618680bd05ea441205ec02702aa225405e830d0036008c53b8bfd1d52340c0d68147040906b61868869015205bc0a080dd066e0044088802d0a061d1c614839323c200844cf90fb087605fe16091950b1d055605e830d003605941d6853f0282051c17a8a371c2a068c6e08ca1011e0aac1188da6828f1c1c013802310d2220c41188bf17fa2fec5ff8ea91972340c6c58e5d090e04743418137027a) (ReplayFast.packedGroup 6 0x1d47548cb91a06266c4cf896312ca007c06e80fb033a05bc09882a51aca23146038bfb14d62d3c6bf86110ac60de4104898b1b0a537c17887c30cc623ac3b691d8803f218400f40758152008c00a800f0a36009c44a84f910d22c245a38bfd0ac635b423b82a502820d0c0988e96807f02a41818023002a003c28d8027112a13e4434841b005a3aa465c8d03133e007c06e816f033a0a9409888c51aca301c229911a803f0e4c31c87d90d9a007c0bf402d8046005400784f910d22d1c5fe856b005735b4213400f8046005427c802710d200ac01f873b0ece003c03a802d017a03a409081351d52340c4cd899f12c625940aa8563090a36146d989bf18262bd41ad838b056a0c8447986bd0dea2aec6c693c882ab008c434801509f200fc39d81351a06266c09080bd004e00ac15080d302ca0a9c3b38b4b169a34345e786690f3a0a5c37486f5123a476404c842b1b3d04d60908075005a0054011800f004e00fc3b3873b005613e45a38bc918a6158c3ce84850dd21bd48ec869721022722090c023017a03a403a802d002a003c013803f0ece1cec01584f910d2106c20f84790ac62d1c5a28b4d1d52340c6278bcf133e48d43ce86e90dea345c55d8c0915f223cc1ad94d2817b01d401680150046003c01f873b004e00ac27c886902aa02f46818cb5026902f60118027002a00ac01f800f00ea00b40aa87670e7621a45e48c5302421e7424286e90dea02f48ec869711fd055639d84f910d2107c23c8563168e3aa465c8d0301c22a444cf8af30af62ebc4e74075807e009c01580150046034c0b282a70a1601d40aa80dd0132092c4db86b5052d02661968099044a103413f81fd0e3a3a220aac0150a22145c011800f007e1cec01384f9026a1574090413590d23aa465c8979286e0382090c02310d2003c00a802b004e13e401f873b01621d9c5738bc90f3a1ba437a80bd152218d42bf85d90bae032e1b0832e817b00fc01586f50dd20054011800f0e7613e44348b8b170e2c14624897923b2266a03ac03f05420052007c03f002a0aa403a800f005a12f405e82cd1fb20a8418440bd81a600fa016c027007e1d9c39d802b0046005427c88690e021e745e48bc71972340c627899b133e478491a911d11c626bc6588b71264a073c1678950801f01d415b82a9007e1cec00a80230a160e7c28e851708e204840d180bd097a3f641a183451a960bfc016800f1e0a032c45c83e11196255a05ec027007e1d9c39d802b0046005427c88690e021e745e48bc71a06390433d932480eb00fc1538014807f01d417a8297017a0d7407283090e8e00fc518871326ea1102072c16106d900fe015803f10520054249807505ea0a5c05e835d01ba008c01384f910d202c4072816506da068c1848065065a3cf406480cb0566046c2858563168e2d2465c8d0315d2397431a90fb065e2fdc1b0411b82ca0f841ed8e2308de3b0a072c0270046005427c88690a3a1dcc2b18b47168a2d2465c8c4f1cba18d488e8c9d17ee235a05ec07505ea005405e80e5051a01fa072c03f017a00ac0428015092201d414b82f50046009c27c88690e0e20a408d816503420fec06e80391e7a3ff41588135096e02040728a59028e158c3408b4506a6025a0a3c5170a6d04d69448b1917f101d600a8023007e009c01584f910d2220c6758c0717f62d3c6278155028e056c03a81950e8204d42b18237090a11e45618b15164225943b689ca832b00fc015814700ea056c0aa802310d200546758c07169e2ff468184f91336259409a8563046e121423c8ac9163504d60b2813480eb00ac0118869002a33ac5fe8d0319723aa44138027110613e407e87470b2626744ec8a8b00420e3c53c899f0bfa25942bd835b00ea23ca0adc02310d200546758bfb189e35fc6038b4f17fa3aa4013888309f214743b985631396213c242847912ca26fc2d3814d0cc5051e0aa802310d200546758bff1cba301c5a78bfd1a06209c27c8493028e2fdc2b185171c821d1c0408acb046d05560118869002a33ac5ff8d8b180e2d3c5778bfd1a06209c013888309f212440428eab0ac60cbc944825b056a145c28882c5046a42ea01fc015055200fc17a804702aa0adc0d1828702c9055600a803f05ea0a64023403f8046005427c8027110629dc6038bfb169e313c01f81210e821d1c0a9851d0ee6158c4e589cd0412050c23e858682a70adc166830903b639a46cf82ca828f009c4418023002a29dc5fd8c4f17fa340c27c88690a3a52040e381008243009c4418023002a29dc5fd8c4f180e2d3c5fe8d03005613e4434899b133e259406380dd080e0b341cf87730ac627344988142807f009c4418023002a29dc5fe8ea90056046c01f81470e661d1c023811d032a45a4155411d82ca0aa427c8869091a24741848009071e0bf41578347067608341ed403f804e00ac08d81651106008c00a8a7717fe362c6038b4f17fa340c27c88691336267c90c896511be00fc05e8047018e0374246808f0556089408e850b1b3e158c215847b03f22c6c6d982cf20e2121a08ecda71c4609fc25384730f4e1e8c4ac411b851a0052063c86909f229dc5fe8d03133e32e47548a8b00420024070857f0876046a023c2a902b6041418482ab02c2068a01fc015051a051a015c01500560a9c06980a702ca00fc14b82f30345))) (q (q (ReplayFast.packedGroup 6 0x12740a1834508a6314c62d82af1d5229ac04bc009077e01d6098891c8087009c01587670e76003c011801509f21c043ce8bc9179a2f1c65c8d031726313c102402d80460054007851b09f2301c016911a807f0bcc1528e52805b00ac00a8027001e146c01182a70ece22544348bfd17f630146818c4f179e03ac0a1402b805a00ac3a3874100460054007851b004e225427c8869007e010c5a38b4516963aa468a8d7f1a1a160c0e592c11ada348c17a8b9f0eda168c1f9866302a201fa021c02d00561d1c3998023002a003c28d8027112a13e4434856309261244220922d02b62ff460382371d5229ac561858303964b04003403f805a00ac3a0873300460054007851b004e225427c8869017a3aa42c181cb007e2d145a58d15189e34349608d6d1a462e7c3b689cd12121c3c1dd403f860600b4015874700460054007851b09f2158c0aa84770922493420880a707f2077c0d2402d80561d040118015001e146c013889509f221a4016803f168e2d145a48b4b1d52340c6bf8c4f1cba34346b682f5084e0fcc5cf804300ea23944cb8963012e002406e86250eba100204bc2bd0f9e01de40889dc80eb02046278741002a003c28d8027112a008c27c886923b236144cb89c70692025c72540438e660054007851b004e225423e890b138e27344c085c90dce250a01fc027005a00ac3a3874100460054007851b112a13e44348563041200fc0218427118a2ff45fd8bff1afe362c03a862b0c4a1d749118077056e127438984c30c1d01de0fa81f90bbe179440c912a80eb3aa4104886900ee3d546c28db3093a020483881f52511010e01f8015004613e4007851b0ac611dc016802b0e8e21a424a82b7008635b417a82a5034a068c61a83088087082400a800f0a36009c44a802309f221a45fe8bfb1a06313c1f9866e807f005401184f9001e146c2b1802700561d1c44a886908fa05fc23d8453084e0c246b281510e5500b6181802b0e8e1d040118015001e146c013889509f221a403a8ea9005a2d145a58d7f189e34346b682a5084e05bc0d680dd06121dcc3ae9481072600e441982bf14fd00b601680751d5202a4181802b0e66008c00a800f0a36009c44a84f910d2158c0868209118a301c5fd8a6b189e122c6c280810eda2734484870f093a1ecc146877e805b0c0c0158747004e003c44a802310d200b45a28b4b189e34346b682a5084e06b4485877323ed00b6054802b0e8e008c00a800f0a3613e42b1856b02fe11dc23d813b0e1e51c4184402b80460054007851b004e225427c8869007e00ac01680431d52340c2c181cb1336267c4b18965026a2d145a48b4b1a2a2ba496089bf14b2479410488ed015639241944135804621a400a84f90086340c4cd8965001e3aa40e5802d0056009c01f851b112a158c249924d090a26fc17185a7029e4b046b28b0f05ea28c45ca87b90ebe198a021c02d0056009c01f8023002a003c28d889509f221a45738b09168e2e3c5fe8c532582158c6b68493249a12140d882f514620ccc3dc875f02da4a8c4d1800301f602c4021402d8056009c01f8023002a003c28d889509f221a420d84790ed60b8418a8b47168a2d245a582f51d5232e46818d1515d2160c0e5899b133e4b046ed89631a4632a452c8131181e02ac925832904560ad435e83f311e500ae0138015001e146c01184f910d200b4681819502c22d145a58c4f1a1a04d40154161804600fc0168ea9197221a400a84f91a06267c4cd816101f606544b28963001e072c013851b112a158c1048db31a46053c0cc849d084e07e4462907117fe362c2434199804e0054007851b112a008c27c886924b639020b0c023002a13e44348393087605820cac02310d2005427c802d1a06267c65c8ea9004e00fc007851b112a106c0b080dd01fa05fc5a28b4b189e34346b682f5084e10048f088e30ee6353a0bfc023002a003c28d8027112a13e443485630ad611dc23d8453084e0adc3898d65042a05441684161804621a400a84f9001e072c013851b112a0e4c4da86390afe15ec1608acd15a6345c5228c0f029e496c479402d804e00fc0118015001e146c27c8869168e2ff4629802d0ac635b410482f5054a109c09a8495189a312415b8b05170e069406e8023002a003c27c886919ca349c5668933072618e42bf82c082ab0c0c0118015001e146c27c80270ac611dc2498491249a28c405383d3042a255402f85c6826b39044d7876d22390436011800f06060a946ac80a9002a146c27c856308ee37140a081a50e22077a01fc30300460054007851b004e225427c8869007e02f47548cb91a06072c4cd899f12ca04d409080dd01fa04342b184770922493424280a7042a085c4df8421039206f40a792c1156a0f5c58782210ee62afc133410d804621a400a84f9001e02f475481cb0b06146c0138895168a2d2c68a8d0d258235b44df88e511da4bec086412190d2160c4bc90b5024104d60118869002a13e401f80bd1a06267c0078ea90396160c65c83030a36009c44a84790ed60b845a28b491a2a2ba49608ddb077229140988b53024203741bc819d00ca0c9a090c639195a40d205ec30300460054007851b09f221a45a38bfd0ac635b423b84930922493451880a70bee085c74f87df20c100fe1818023002a003c28d8027112a13e443480a9007e) (ReplayFast.packedGroup 6 0x537c3d5404b802a27343ce8311120e24245d08b9f15aa2d8c63f857d0d1a18ac02540ef801e04dc011830d1b7e28bc00a850b0a4215b423b8ca1093e2fe44a48947044e27046d3831100722e7c691803b086e072a04dc02302ce026c15383050681026e191802302ce03bc08b819b0556026c11282511a820712077c29b01dd070e15282ef1ab104d617a813482df2e844858614826b0a946ac40238046003c06980e3854a0bd471d402d822e0692011c023002a14ac0078885038607b40b7885b01a61d640f788c5180e2fec5ff8a6b169e313c6c58e5d005a1d7c3b9877104be038c1828d65285604e441187b30dce52240fe8489084204d461c947e83fb158c4a384f1026900b600a816f10b607b4069800f13b624140168713097a289c68c402d802a008c0f6816f01a607bc42d89db110a23145fd8c4f180e29ac5fe8ea9038614aca408e29121600b42af8489126a07f40a881610c2107f600a888510b623146038a6b17fa3aa415b830503f20d246ec838f026226da0fcc90b10460054442885b118a2ffc6c58bfb189e301c5358b1b026a29f45b2813929c631fc000c0010bc500b642d89db121622144628bfb189e14ac7149481104635fc6038b4f14d62ff465c8bff01a6158c27884e502da18541828b6529c600b437392d6805b242c6c2802c83df05bc42d81c303da0054442852b001e1d643888303053a1ecc3af949502a219a44ed8d6517fa301c5fd8907121624245358d7f027202fc95494df293e373c8968817057e239c2c487dc82df070c0f682b7002a22142958323022e07940cd813102de208c4638c0714d60ef41a381aa82df070c069816e83db0a3401141e186060c2408885bf095a29043e394a682df045c191816e838f0c141b3414390ae050a0e1c287004504ce2df8418807b0bd46ac402b89723c52011c015106e00a401e4015801e0aa400a802302660f6401581651b3e070c0e381cf881609e20e3c0230552003c00a82a10265070e00780230552005415381328343367c0b28d4b0852089c702419988ee056a0bfc9610fe1056e15483ef1fb20c242244133a726454a011c0150552003c011802b02ca0b4c023815b0d6a0a9c054824b08160c247348133049a3a120adc00f00560b4c0118015054e059415482b70496102c18480331cd21ec4099403b801e36141ff402b81a60052011c02305420052011c015001e1f0200ac00f02b600ec0078289002a00ac4418669180e2fec5a78c4f02fe289c0cc81650386158c01187590342071c3af918b0a8a152c6b341c7801e289c4e6890526a5070e0cc800f02fe289c01d828909ee1d644d581a182ca23e46cf87928333003c0bf8a2700760a24015866917f6313c6038b4f110600543b989cd120a06642b1828d08ee33f20ccc02b1106005401d800f051219a45fd8c4f0ee6272c4b0817f144e13dc946417f8076003c144802b0cd2301c5a78bfd1d52216c00a82a902fe158c23b8495056e06640b2891d08960e4a0b0c00f139a272c26881608333003c144803b005619a46038b4f002a05fc2b18495056e11f4244847717f6313c5fe8ea91106216c1548773050e27344e5816109a20e3c1c580dd055e0cec09d82fd278105866d9816115a61efc420838f032b0e2c07d82c082ff00ec0078289005619a45ff8e5d1b162fec6278d7f17fa32e4441885b002a0aa427b80af10460fcc0b6877302a612543838c97026e251c2438615120e0b3c4a886cb174105b627284f1001e27344e5890b0c2a05842fd865b1742169c2bd82cf0c6505864858ece817f17f405f402b801e0a2418281690055056e17a842c82ab1b5c2e881f10cb5050e58d8421174230e42bd8743168218ba09ac907163605ac5b2857d18fd00ee0078289026a045c3ac825902760a3401d413b837a112209ac00f05120436143829901d7129420c82cc817b139c279816a8087309c4a3402d801e362c72e85dd0af60ffa00ac2a9001e142c857851d002a009617a8764802b142c00782a9215e14741cf80150f26008e14c85da802b003c154850b215e157400782a90a1642bc28e80b510460054013866917fe39746c58bfb1afe2ff465c8ea91106216c0118511073e2fdc0218393071e00b41a3873307c20f6c84b884705fa20bc05e8153061240e44d4848d004a31aa05ec7430f9e02ae0a386be80870aa406e80e901f6247420380650e0e17944a384870c4227040918660805b038431c82ad15e500ae1548047014a068a013c2a9015a0c1431e843501920aaa011c00f0552142c857851d073e005427b8792802b142c15490af0a160aa41cf851d0386115c246400f804621a4013801509f2003c44a851b00561cec3b380d318820a9c1508965005a010c3b58563090a00fc6d9833303620cfc75485830396348c04bc5a7029e4a949604043805a008c00a84f910d2003c28d802b0e76009c44a8767168e2d145a68ea91a0634546278bcf0b06072c4cf92c10cfa1e7469186d70d8a2e7a01fc0a708ee124c38a8217042a06f40ed8337061206740cd841105e500b60158015004e003c28d802309f20a9c44a8869056e00b46b682a5007e010c05584bd06860d142b182df055e2d1c5a28ea91a2a025a055c0270056003c0118869002a00b46b6873b0a3613e401f8043054a0a9c15b88950ece31044b284770412)) (q (ReplayFast.packedGroup 6 0x18d436687d711ad07a6015885b002a2094007801b092e20dc0f480850e0e33ac6038bff15de362c72e825b156e42645fc81f9835a25220f4d48701c700a412a80ae81130c0c80e404b802a209400d8bff1cba04dc24b894917f200ac42d80fd17fa3aa42c9800f0e8638c401d84eb248d00ae00782a3009628b401593930aee37b429f8bab1e3d012e00a801b092e003c412804b00ea052c04482d3110a231c5ff8d8b1cba2fe44a480e3010a08b47559099087606b62bd8e3081c70054412801b092e003c0258075029602241698885118e2ffc72e8947180e2bbc3c48c05179e2fec6bf82a304261d9c188879d0e6611346e781310cc50226007804b01a601d608b82a3145e42bc3ac900b0aed012e00d829b0057003c15190af145e15dc00d801508c239842604023a4a2251a00ac00f004600ac02580e3002a28941528075056e12f42058ccf068a06f4782939480eb003c01582a50046454c00a82a7006b0bd48234015802a003c01582a50046454c28d80350096038c04488950ece0a9c15b840b022606b40f48563168e2d145a68ea91a2a35fc62783f3179e10cc88e8e09062207744858ae1187a07e44b587bf149201d441941f9912a07e20f4c035004600ac152804b01121d9c00780e322a613c427281e91216242458d81dd178e313c00780230056012c07182a522a613c427281e902d62424089803501121d9c00a88950a362f245e68cb9172605b20b5c85f10ce05aa0f4c02300560a940079153006a012c00a8089054e102c08981ad0e021d9c44a851b0866010c62a8c5718b2204440e8e5d17262f3c4a1879d0622324c6048e31166a168c2f941ad856e11dc8924161854a1004092c1a302be0c22089c2f30359038e152915307b2045c775833708e2066c15582251fe1012e01a800f00560a9401182a122a500d600780e30057008c00a800f110a012c01a802b0a36044c15082a7056e079425e840b10b619a410a8ccf17fa301c5fd8715037a3aa45a78c4f0d6a0cdc33e89b702c2158c1c7839308aa04920b0c0150096003c01180350056044c15082a7056e079425e840b042a1c5435a8ccf037a0cdc4db8669180a2f3c3b386e70f3a1cd45fd8c4f1c12221433e8bff1b1635fc6038a6b17fa32e442d851b09e213940b0834d027220fc1dc81490cb618cc22e85cd08d105864b58d79298d044e011800f022608ac00781130eb200d443241198eb23c72089c015001e00d4015804b022619a45fd8c4f180e2d3c5fe8ea910b6146c44280fd09ee3d4c1c98563085e0a6424e871308aa53b49b94113801e008c08981170a99044e01a81e50646003c5138df6806b012c00a88850226216c4628bfd180e2fec5ff8c051d5232e45358b4f1afe313c6c58bcf006a146c08c8767054e19f471483111216242411088230e0205b40e58563091211a459081611bb22b6c0f442218cfa242448587670622146c714820d0ac6122449a879d16421afc5af8d85278e0d24312838e8233008c08c800f044208ae3ac82290efe0f3a110c00f02321d6400a80350a36008c44281130096216c4628bfb189e35fc6038b4f092a158c0ae8193041a1d7c11484bb1e8606242128423299d083627284f10a36003c7148e09139a242c48482058c2a36145b28c3f16824f1a0aec88510b623146038b4f0a3612542b184e509e22ffc72e8d8b14d62ff465c800f0e0e208c64b8137090e18546c2815d0d960ffa0c9c303035900d608c8015110a044c025885b118a30145e78bfb189e301c5358023001e006c18680350ece16f4188879d0e66064c2858f1f1a3e10ac485890712122e845708b1b03f30d246ec81e98772053c17b4193861a006c2b68ca10956064a08cc015110a044c025885b118a2fec6038b4f17fa3aa4011800f01fa3d4c08c851b053213dc15083930ac615ac2178b1b0e9607a41f98ba103df1d0c2bd802083d31c4418192148233006c18681188227008c19181e90226045c0f6c1ed08e1044e0f4801b054200540f4801b0a36008c1918351056e012c07a88231ae2301c53583690832044c0c581db0efe006c140913923d6154a0f4c32300960054011800f03d2146c153829901ea045c41184bb1ae2089460382ab14d60da20f4c3230096008c007833d006a1ad405481e9022e066c0f6ceeb066d07a61918023001e046614d80348097008c00781670096026c08c81e9081649620f4c2a10035046600780230096026c153802b861a00aa04dc305208d012e011800f0096006c15b81190542102c0f091250232008c025801b002a146c442809b10b623146038b4f0542003c20581e10e02208c5ff8e5d08ee07642b18bf7128e130c278890703f1078615b816707da07ac0198309066a16fc031411980460054442804b0036026c42d82b702ce003c2ba8305136e1d2c13e897d17fa301c5fd8ea919722d3c6278119038b08a41e741198a36003c27b8f53072643f41c785630ad610bc1a68b1b1b0a20d461f890928fd026e00d816706460d4423883050542045a025c04b054e012c14c8015004615d41828403049e026a077c5ff1089026e0b3830503c20672025c0150136216c0118167110a003c18681e91b7e1c1c4118a2f118a2ff46038bfb17fe30147548cb914d6313c6c58e5d179e1a0c14d80ef00961e543b1811900ca0aac84c85e30166) (q (ReplayFast.packedGroup 6 0x9e20a3c2b51c61050e01287670622220c00a88250056124c64c89471216241c4848b2100962d7c2b193c7028623a446b4137822e0eaa093c025054e00aa080c02b05420092068c0d30049012e00a802b092613c4272803a804b003c068802501a2003c0258759002a00ac2498825020206ac28d8885062a53146038bff14d639745fb8147258204dc11b8ac515922aa40e992d50c2a049a09bc015110a53145ff8e5d1b162fec6278c0714d600ac24983150a36209400780850e0e057409b8eab0bc605d413286570c2106ae08080d1001e012c0b281ab038a102c36441d784223a2419641c5802a00ac4128d7117fe39746c58c0715de220c249800f010a1c1c7559099045a0cbc9e48c99128e10ec2bd93c483570344080800f0096051e3ac8575038a0c14127410181a2003c0258759005600540c981010822049e11483dc82030c0c068804b1622005401588250096003c3ac80d1020235c45ff8e5d17f6313c6bf8c07169e2ff465c888301e2216c181849317f2051c2b184f109ca049c2e486e7026e326401d82290d961b3425d80dd0c71049e01584e509e2003c09341478096003c3ac80d102ca0c0c7b2850b022a48520a1c0ab005504563d2918a820305940c9827d124a06e41e484a101cb185c1fa40d1801e012c3ac8147002a0344414802b01ca14740258493001e221418a88c71ac60a346038bfb15822bbc5358d7f189e52040808411050a1394182816300ca0cb40598cb6820314740078759002a045c1ee8259043206f4080877302a2292470482670b3213248864101860a1dec1b987b304160672068c00f00961d64181814301a200ac00a80e50096003c208828507ed0346072804b001e045c0808a2b04de083c1488409035603447b44101801e012c3ac83dd043200ac00a80e50a3a124c4128885022a1dcc0a88d712346301c5fd8d6302020b845608a6b1afe313c1468267077a02fc524948103ae131c1ac8af1154d0396007804b0eb203940a3c2f5028728ac94840e5802a00ac0a3814310521474249870910b62ff46038bfb17fe32e45a78d7f189e39742b18bf701ca1dcc441816c81cb00ac0a38015092614740a188290e12301c5a7856309ca2bbc5fe8cb91d520c140b481ad01ca292c80f8a6c835b0e044db8065066103960158147002a050c414870917fe39745fe8cb910b603940b7c6fb0af63264365863881cb00ac00a84930a3a20a43848c07169e158c2788bff1cba2fdc0b7802b002a124c00787d0815b0c1405680e50611051e015800f00961d6418f811704b20a340de829f0742066c1af832c828700ac28e804b002a124c00780af01e20a5c412811511061dcc6b8810117f613c42728d7f189e5204093d11d139a272c4858204822b012c181802b051a1912077ca2b01c31d2c1ca40bd90ce0ad4656857d1745012e007804b01de0092043c2971ab1012e00a802b0926003c412812701de02f402580fd09ee216c4be8bfd180e2ffc7548cb9169e39742c9856317ee051c28b8511182636cc57a808701c21d0c35f4087a48e216c2ba83050e961ecc3738c991926021a05ec0ef024e0054412802b0926003c44294c50a360c545fe8c0717f62ffc27384f3048608fc65c8aef189e39745458bf7017a08040d6940b1f9e2f040a18114809703bc0938015104a00ac249817b1ae22ff46038cb9169e012c2b18243047e2a2c05e404b802a00ac41280ef02f635c46038aef00960c7c249850b03d20b7c197806507560e7408383c70efe08ea05ec015104a00ac2498d7117fe39745fb8bfd1972003c2798243047e01ac05e894712821bec71841e9863e05941ed835f261a0cb41e3839c835b0cbc194807d198d05ee18f81650aea0c14056835502f61062093c015104a00ac249800f0606012c38880a701de11b46b88bfd180e3aa465c8b4f024e03c407e84f710b6164c2c19247071e158c28b8511028e36cc5ad8af5141e17f42fd835a824f005401588251ae2301c5a78bfd1972124c28d8563048608fc035812710c6270a035c85700d5049e093802b002a124c28d88251ae2301c5a7856309e6139c4428a6b25822ffc72e8bfb189e2bbc7e780bd065e0ca48d189cd1282004c0a4876d0d8a3292093c02b0a36005424988251ae2301c5a78563047e090c5ff8e5d17fa32e464c894712162424a058ba10d9a239c31c8857017903be143802a80970a64015c00f009600ac1358a2d272603bc2bb8ded1e3e110c53840ef82e2012a015c01b0096052c0158015092e003c412885b1192301c5ff8aef1b1639745fc894901de0214116825b035a4262077c01b0056012c0a58015104a0a6c24b885b11922ffc72e894717f230145e78bfb1afe301c577800f03e6220c147876705a60c440ee87891b9e196c2fd8a7f00f2492a025c04b05ea09ac0078a2f1ab1012e0078a2f0056005400d8497104a216c0f482d3110a23046038bff15de362c72e8bf9009607440428707045a096c0fc909880970054412801b092e00ac42d800f03d20b4c44288c117fe39745fc8c0715de1e246c58bfd19723aa407e8f530b26012c04287070d0632dc145880523ce050c077404b802a00ac42d8825001e07a41698885118228bc00d812700961dfc11c404b805603f400a88250036125c5ff8e5d17f22ff465c885b1292251c02589070c72) (ReplayFast.packedGroup 6 0x35fc6278d8b017e27344e58905050e0a74413810902960534222814302d7130c69c8d18829b169c0a692a8829700943b980bf002a003428e93c9029613942b187ab036217920a5c025002a4f243b980bf001a147400787ab0bca01f40d88a4d1952158c61c861516821174898863282870094007897701f60b3c61e8b410c5e15ec6524109802a209c01288830ee6168c12286d71226196ca2e814d0c3a18844a840e1851a0036084801b001a052c0128767001e008c51480e108b6049c3348c05179e1e743998bfb189e220c2858f1f139623e44b089a48213006c006814b004a1d9c00780231452038422d81270cd230145e7879d0e660a6c08484af09bd049e1518ce2801b003c0118a2901c2116c00a82d3004a006c09f904710b619a41818bfd180e2ffc04288271d522bbc6c59289100a096c0f381010eb20032080c0fd1ea62c72070c0d300360094011800f00560346141802881130a8c514803c80ab0c0c3a58c8c805728a412a8f71215d009600780250056015406982a10111026e0f284f70113102c0b3925880c715e4010405580560a9c012402b804a008c007809b051a00aa025c34d10be0e3a021c85b19d500ae182936a804b008c00a800f00360e5c5148025104e0214015885b19d62ff46038bfb17fe30147548ab115de29ac6278d8b179e096c01d814b0d0608b42f285e306ae15ec442828f100a010c23b85710a163cb4a6f805523ce03a41c683130771010e00a801b0046003c514814b05360d5c402828f110a096c42d8f6d0f12010c3b186cf1ba207ea021c023001e28a41ab801b029600543ce862b1c4e0a4c790403b94520382015c023001e00ac007802314520a8c0698ce280570a8c51483050aee31b47738c68804b003c0118a2903e605c40444023802a00ac2498025038a146c0118767112a012c38088290086242c483890900c607a44a480d10ac62d1c5a28b49169a3aa468a8d7f15d22f3c960831100762e7c94788e900fa21c40a48d2281a3018c012804b0e0200ac0e2851b00461d9c44a8015092620a40218909121613c4272861502d607745e48bcd178e32e45c98c4f02d9018e00a804b1052009438081c5004622543b38101028600ac28d8493001e045c13783a1074a0d1c157806317a630bc62d879d12923824399817e80c72bbc5358331077a0194098819a8097040400780d10056005401282a70816050c08982f3014e012c37383a3042a08440ce8443097e09242308e22809703440a183d5038a008c44a80250ece00ac28d80150926003c031804b03d207c44a48043024e158c5a38b45169a3aa468a8d7f189e2f3c9608e090622077461e803b1b9e10745a0865a824f00ac0e2851b004a008c3b38895002a124c0f88043120e03440a183d500c6012c0f48949001e13c427281271b0a239c1ff41f181a2050c1ea804b00c607140118895004a1d9c015851b002a124c409881f024e158c5a28b4d1a2a35fc6278bcf258210cc704831103e2373c32d412789e2139430a8d8516ca07743e18bcd0bf62e4c9e3404b80c6008c01581c50a36005401284930d7a24242198c5b18aa2d3c72e804b0ac5018e0e28023112a00943b3802b0a360054249800f08360b8448584330086316c62a8c591026207c5358e5d179e0ee44a18311069a2f62011c0d10202050c0e2802b001e059c17781270816008c3af8a81050244e413d832d0aa60ce4230927a8047050c0688063024e0e6400a8829004a1c0417781670056071428d8493040a008c0f4894903fa158c5a38b49169a3aa45748bcf062200ec158928f11d201946f589b710be0e4a0fec02500c61c0400a802b092620a40e28143024e0e6428d8205004607a44a389071292003c27884e50c2a36145b281dd18262f4c5e68b4f14ce07f463f87bf0af623d2011c2050286018c0938399002a20a401287010056071428d8493001e24245fb8043004630bc4458b4f0ac613c42728ece840b050c03181270732005441480250e0200ac0e2851b0926003c20f82e11216251c0218023185e222c4488aef06520ad416c406382860bbc06881670202071400a800f024e029c0f5840b07e216fc03182051b560c2c711846324f50816177889f278500ee0158015038a124c007803b1c620d2443394d2828700ac0e2851b002a00942498825110a231c6038bfb17fe30145a78c4f1cba2f3c2b181430e0232644a38437121608143b38e090622132401d4205802a20940158493004a071444288c717fe39740a18701128e241c485851b180e2d3c2b18c99086e2fdc6028bcf1b16081458d8b6503ba451c2bd8c7e840b03440b3802b004a005441281c5110a231c249851b180e2d3c2b18bfb189e049c00782a1081613244e5875f17c1050e01580150926071428d8025104a22144638c07169e158c5fd8c4f1afe049c00780d10542102c05382010ece3824264814308660834373890b0b1a4acc10a842b066e12fc2308278828700ac00a8493038a146c0128825110a231c6038b4f0ac6034409382a104021d9c5fd8c4f1c1213246028bcf17fe39746bf800f1932251c21b890b02861632100c1eb05ae045a0fcc3110f3a0774399861504b238c42b180dd168e3aa465641e9985e30b45a78bcf0ac6077430a41c582020344093800f0357102c320815c82eb15f42ee415d82ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4640ae817f0006316c68f89cb12322d042d28b970cb5000e2728aef14d64b040d6800300fa4a7a0d6c61500b632a40a483bc82ff003c01180e1002a003402480250ece025415388590232361461f8a571b6602ac0f286bd0b461d4c0db92c301ba0c2401c817f0cb62e3c5cb8b91197229ac3538a4b2242067e0a48ca882ff02ac0118015001a01240128767054e079400785fd168232a48f28e0900fa15fc52e415d801e008c0708015001a01240128767012a0a9c42c8119184202ac04c8a2503ca208440a87c3069a217c2fd815d1232347c6298c5718b221145c98bcf12c2196c7cf85d10f3905760f285a30ea6196c9618b8f172e03747548a6b071a0c5c1dc4119801a0124153800f01c2102c6cf815c8213003c01180e1002a003402480250ece025415382a10ac6216420580ab03ca113c0848429044e0734206854505c204640b58b8b17a6316c68f89cb122a2e5c0b8832f20f62b940a78d1507720d341be837f12a21cd46bc41718156008c00a800d009200943b382a703ca01c403e81710f3a1bd42ec8a7f070d05c601280490ece003c39a8b9f1af2348c0a48a4882d72bbc535816b0651046600a80e1089e003c011800d009200943b38095054e0a842b188590852102c11381cd081a151417084db021202ac04c8a2503ca208440a8119029a05c45cb8bd318b6272c7cf879d02ab1bd40aa417195de29ac0b6c32702d70ddc1dc414d902a2084170807100fa17540a58b9714d616641dc814921c1052e331865b029217ec52a41198156005440a882105c2008c0068049004a025415381e501c2347c62d8a6b08be4b041dc81d3069a3692084c44f015600540068049004a1d9c04a82a701c2003c2d186e9122e20ec68f830918aa315c62c80391b162e4c5e7865b0f3a17f42fd861d0bbe177403e8821102a2952055c00d00920a9c0118715014e038400782a10156102c254821481570264179800d00920a9c01183c10e2a029c0078a2501c20a8420592b3033e167a04cc023002a00340248025054e079405586b5013210447294099802a02ac413802500921ad404a87670046003415381e50cd22fec62789cb1a3e2ffc6c58d7f180e2d3c5778bfd19723aa4150885b01c2003c0b2810908ee121423c81b10232048c0a584d107160e3c15789b70132367c47c91d68297361461f8c2116820532091c5a30dd2178a08cc55f0019042600a80ab104e009402486b5012a1d9c011800d054e07943348bfb189e272c68f8d7f180e2d3c5778bfd1972216c0078563035a13c427281091b0a30fc6108b410cb6168c0a641098092008c00a800d004a1d9c04a82a703ca216c3348bfd197202ac4138bfb189e347c6bf8c07169e2bbc22e8915122e0cbc47f807100fa1cd45908a7f182e0532055c095004a01243b38023002a003415381e50cd22fec62789cb1a3e35fc6038b4f17fa32e400780e10542102c42d80a70e2a4acc10a833708ee34e42b184c3044e13c47118545082224740558d85187e2d0432d86350dbe1cd427140ab8092008c00a800d004a1d9c04a82a703ca19a4070800f0542102c38a80a725660cdc10a8d39044e388c2a284c3180e2d3c23b856317f6313c4e58d1f14d62bbc22e891507720d341bb896b065230e440d895c812b0034024809505420384006839f0a16003c0e74095801a0a9c024c0e1001a00940118015001e289c01a8883208e0c0c41388c717fa301c55e8ea9169e01243af876d012a02ac0f2885310b61ccc3ac84f701fa158c1c78593004211e424088dd048d02ae04a802500921db400a800d001e038401180351106411c1818827118e2ffc6c58bfb189e301c5778491010a079c08c832f1642258460b89c708ba1fdc48c409580921d7c011800f1056042401280490eda0054006800f01c2008c01a8883208e0c0c41388c717fe362c2488eab010a079c15880aa80930054006800f01c2008c01a80251106411c1818827118e2ffc6c58bfb189e35fc6038b4f15de2ff465c8a27009227344e5890512c2048c42d81190e26052c04a8c3d183e05340b58b40829b196c2d2891908f211742b18329065e0e04164414b804a003c0708023006a220c00a90470606209c4638bfb189e01244e68bff1b1635fc2d186d71226196c9e4945d0bfa17ec2bf857d14a9046651382990eb204644d24123804a003c0708023006a220c00a800d208e0c0c41388c717f6313c02489cd180e2d3c57781e509223aac0428563065e0a6422e826480930054006800f01c2008c01a80251106411c1818827118e2ffc6c58bfb1afe301c5778bfd19723aa428d85170a22042442d814b0092025430a8b1b0aba213c2c182b10652516c198866300e2048a04ac035208e0c0c4138bb7012a01c42d393c90bc215ec3854095806a216c8238303144e0b3c4bb8733012901266c585a30cc6196c2fe814d024601f4024414d8bf6168c6c58071279201142f086d7065e15f430e86210ff615641f3414b904e231c5ff8d8b17f635fc6038aef09223aac04281e7065e0acc15a82b125120d846d986610cb62b7c02285a505f10426006839f0a16003c070802303ca0a643ac83dd0e52462a070c0d30046003c070810902871d2c2204109802a003401180e103ca1c4c0078a27004a1dcc28e888310b619a45fe8c0717f62ffc65c8aef169e) (ReplayFast.packedGroup 6 0x20469d408993fe098428a86610c4a3e92043c28d056e27fc3818823117e2ff414384f91d520e4c15780870986076419d8d4b05fa10a40df93c0810f0a3427c870313fe208c45f8bff1b162fec6bf8c07169e2ff475480c70e82021c2b1820908fa36146d9808114f60002043c38f04c2097405f8663013e091433085a50b4e043c53f400190461bbc2d1824500025172041c00f00aa0a3403ac117027605ca039c951121a25da02ac287001d00ee3818d5a8057003c1818287051a0612014cb4b1a1a29da012c5fb12d900560be8bfc801f003400d800f002a00ec015812900a6021401282a304d6209c42d88c317fa301c5ff8ea915de362c40281e70052096c94490470202013e0cb854c8053006c0428151005203f40e08593020100960068a231eb642ba00ac00d001e288c00d8015027e150c024804f10d2114417a83050606021441388c317fa301c5ff8ea915de362c402825b2512079c0808f5d0322065c96181b30f52128c851401580360094182801501a20952012c00d001e006c82082830e9900560068f5d001f0034511802500aa1e142a18073001e37b40c8918a801f003451180550f0a1144012805300e60bd400d8015010a20a400782390a86125c03a82a3032203f442d8281136607246038ab115de07ec7b68805047a421203ac00d0a8642ba039c00d15550056181801480ab003400d800f144603440114053801a0c3482840158e960052012c00d001e288c00d80250f0a08e402482f5060627ec3818823117e301c5ff8aef1b163974228804f092e021464e89472512380c4029430809f0034511830d1b7d012600685430f0a288c00d90a9001a1c8c390803580ae33e2012c00d1446014c381800f13f6006c01a8707104622fc5fe8bfb17fe32e46bf8d8b0d06121c012802902a21d1c122897701ce29640d487ab249e1afa011c00d004500d6007883701c500960068a230047150412a8dec802b0034856400f801a0c1451187810f72006c38d800d14460c143c087910036119c0b38afe801b00344f28015001e008c4fb89ed05ea021c44a80ee804700540078025004622540274025802a003c43a800d13ca27bc13582f511b1005600689e513f227c44fa939308b5003e0068015001e27dc4f68143051a00d2007c025002a003c00689e5009e012402a826b05ea116c20a8073011101560248015009e006c012800f001a279403a885b00aa021441388c317fa301c5ff8ea915de362c12d88052512079c08087590795015600a804900a901d600a8049003600344f282a300ea0a0c6714049801a2794024404f801a2794015804993d2014a012c00d13ca00944fb8134804b055c00ac00d13e627bc17a826b1d6d003e006800f002a008c4fb89ed01dd005600689e5001e27bc4f989e7004a09ac00a8ded0aee020c7308f1e804b09ac7bb4015801e003400a802313ee27b415286128047003c006839713d200ea00ac00d13ca27bc0e1400f801a27e400689f113ea0e5a006c00f004a00340708049002a225415381b70355005604a802500921d9c070800d002a003c15380ab036e216408c8097002a008c012800d00921d9c04a800f0132289405581b701c20a9c42c8119009e07940aa8d1f139602ec0d88479090a02c43fb85a51226052c5858b0f15d2362c5ca832b0bc2196c159857b14fd02c600a8023004a00340248767012a003c04c8a25015606dc07082a710b2046402781e502aa347c4e580bb036202c40678d8d0245052e3fb85a50772466c8f38aed0afe29a42f040cf829600540118025001a01243b38095001e026451280ab036e038415388590232013c0f281551a3e272c05d81b108f202c40918d33019d02c60a58095004a01243b38015001a008c15381e5015606dc00780e110b2046402781551396347c23c84851232305c60f8b15059e25a45cd8ba110ce1cd405840cf8b461ba4091865b0f3a2dac3128623019d052e006855f009d02ee4828479090a11dc15381e51042205405d8d1916122c3c3738ea9172a2f3c3ce855f02961cd40a7887082ab06c423c848518a6316c7548aef14d64b042af80bb23360c4c0aa82e5021105561a4834d06963f3c43389be82130e2c1c4885f017b219c1678cb08177208440a831b216e0ee2027c1b7001e008c0708015001a01240128767012a0a9c42c8119015607940848b47168a2d245a68b4f1d5234546bf8c4f15d2362c5e78d1f13964b040ae804f0296053405e87f707720efc19483490176479205ec919182e307c167804b017a2e6a0a6c5a30dd2196c2ee861d0f39052e410881502aa1e7439a90810b46196c0a586230b05013e0128095002a04245a28d15036e003c01180e1001a01243b382a710b204649608c4f1a3e2d2457480ab03ca166422e891502920ee41a6814d009e0ca20a6c821029a32c48f1832682bb009404a801502122d1468a81b7001e008c070800d00920a9c42c81192582313c68f8b4915d2079427884e502da18546c281ad02fe30840ae82b31a7e0ca20b6c095004a01243b38109168a313c4e58d1f169a2f3c5a48ae91afe34545a38cb9036e003c01180e1002a003415388590232079422e891702e205b20dbc00d05420122084c0ab004600540068049004a1d9c04a82a703ca03840078563054213c42728859021218546c28c3f1842)) (q (ReplayFast.packedGroup 6 0x26416f809e805b00340158a1f001e020c28c8055142a279418183f914ee301c5a7828d0e22029c01681a509f2077c23b85628107003402a802b142a287c38189e5001e02bc41188bf17fa301c5fd8ea915de2d3c6bf8083092604d427c8563051a03140564135801a00ac50f800f0106124c02a80af1046279450a8703117e301c5778117051a05143d6808722d60a7a043c11703360194196833106be3b62041c00d00aa02bc0158a1f142a003c19280470f5a020c043828d01ba04ec12c412b85ea31c2094c00d09261e14450800d0dce251c4b8820280d7003424988231412231c6038b4f14d62bbc5fe8cb90a160c042b192c10856090c11f84e700d62a2c7e783bf07720cbc0a4835900fa505206dc00d01b5046619b818b19b9038e3a580e2821f00340b2855105561234184811705fa44fc1ed88ab06e1040600687850aa2059406d40ff801a1d2c3db40e3801a0c0c3db40c58a2a143c130855b04ba213c33185830b4e516c8f28328807b00343ac811704b206f43be829f0f6a082c0cd402b80561d2c01e40a58bfa031204bc047012e0a7c0c5916a812f0034203810506120bf41ed8df11156423c1b8409588ae066a01ec00d1b6900ae006800f00561e1401e80e305ea1ee43c88095014a3d9c41487330dce124c4ff84fb0e461c8438d835110d203f4076850b0ac603cc5a38b4900ca01c465c8e5d012e0faa076c00d1256385a071c00f092627fc381882500762ff46038ea915de2d3c07680a501c603fc27c85830396158c2b5850d253e021403882371a462b1a07fc00d01c6003c05280ed022e1c94077c00d13fe00ec5ff8e5d1b16301c577882509261c1c0428eab0d0608b43018f6d20360b0c66990e681c70034412800f13fe00ec5ff8e5d0926301c5a780a5193a03b45fd8d7f15de2ff468187030f0a13ec3a385631336142c4b080e319f20a04482813102ce0cdc4a380e100221bbc3f580e729aa0cba052c00d014903b6006800f13fe00ec5fe8d030e061e142a8816504fe0a04071822881d700343c2855102ca0a0400789ff00762ffc72e8d8b104a1c0c249817b02161c1c0428eab0d064f2411689470c06341470182c308ba2b3c17c40e3801a27fc27d874713362584495403d801a00ac3c2803d05ea26b43dc879101d603b400682db135a1c8c38d83b3056e038c0d140ed801a1e142a881651b0d03ae17a82db028202a405a815f01c7165419b403d801a00ac00789ff0e0600f427c809301c625f45fe8c0717fe2af47548d03169e362c72e81cb0ad600240758563092a0adc2e2822906121d3423883fd066d03ae006801d0a16143401082b70b8a1d24184822908e20d143a683370062094a010c8230e0e1a0c2438603194500761828364801313e438189ff0e8e03f4010899f1ea60e3c004801d11ca120412340e3801a003c052c78506063d9c10d87b88127003400784f90e061e144ff855102ca02d4013827f104629dc5fe8c0717fe3aa40be8b4f1cba054c11284950e0e0aac2b18603128e247422c83630a6100f6006870300561e1400789ff067a03d41828823117e2ff46038bfb17fe340c5a78d7f1b16397401e80a50126125438380730ac6180c24389470d0615ac285850d120a36cc6c28cf91a4625840a485fd1336198432f86d90101024e0068117067a1e1415b80930c1901ce411870313fe22fc5ff8e5d022e362c6038a6b17fa32e43838c97090e251c341899100e6156c1b482ab0166293454480fe814b0034007802b01ea208c38189ff067a22fc5ff8e5d007a301c5a78a6b17fa340c65c830509f61d1c4cf899b12c2029423b849512620adc071850b06020da4076817705be16943fd40e3801a1e144958416814b003419e83050f0a158c28580a513be33e449587fd05020e9c0af8337058e2f9a01ec00d0f0a27fc2a8816501d609fc24a8707128e24143978cf8805700ac01e4095801a0bd446d402b801e0254249802b105227fc38188bf180e2fec5ff8a6b169e35fc72e8c9d050e03bc07185190ac6061c0a882450b322022077c00f0e0627fc41488bf180e2d3c143849317fe397464e8bfb1afe2ff427c82dd0ac64c4c13081870cc6169443840e3801a003c04a870313fe00ac41488bf180e2d3c143849317fe397464e8bfb1afe04ac0718563262609842878515048a198c5d08edd0b4a50ba071c00f0056025438189ff105222fc603828702560a342498bff1cba32745fd8d7f15de038c07080ef020220244148703117e2ffc72e8c9d17f635fc5fe8cb908ba0ba44a3894111c2235c31785cb0cbe097c32d4101822e0cbc0328173033606f414f40ef8dde168c3b7945d0c42196a071c00d0e66264464c86e726a903864148703117e2ffc72e8c9d1b16301c5778bfd197200844da86350afe034437785d90195034641493c9012d033e4c880810dde3262063c703117e301c5778bfd197200844da86350afe17f41618ca9017f01c41984095812a00f205dc99f1336238c9df40ab933e25dc1768e3c812b003c04a8519050e0a340c38151015502c604487ff055e0022055c00f0e0627fc4628c0714d60ef41df82df056e2d3c04c809f9e1a158a04cc34707d1025604a82f51d31025e0398946812b00ac0078083050e0c94146808701ba0fbc2244089801a27fc0448563041211f46c28e3d187e) (q (ReplayFast.packedGroup 6 0x21a427c85190ac62d1c5a28ea905ba34542c18f2d02a20b52008c017000220a40078007050e27fc14680210822146408b8d6300560c14008402b801a27fc01d8c07169e124c28c856309ea13a45ff8e5d17f635fc5358151048a166404f83be802327fc01d8c07169e124c2b18bff1b162bbc4148011033a01941968f6d203602cc033401193fe00ec6038b4f0926158c5ff8e5d14d62ff465c870302620dcc2cc83bd002216a42f88ca9019e030c05b8634804300340078007000227fc01d8c07169e0a345fd8d7f15de2ff475480170e0620a42498287063e13e42b1850b018a1e04182816905ce22cc00ec687003a0194196832f01b20f9200ec3f1136e01846594001801e001c14389ff002e0a9415483230e06208c28c84f911862ff46038bfb1972340c5358b4f1afe158c2b5820900020c140a88245063a0efc0448d85010202aa000c51909f227fc38188231186301c5a78563041215ac14682b717fe362c5fd8d7f14d62ff46818cb91d52122c6c28db3163629ec00e815100020efc0408089015500760068b7f187e1c0c41188c317fa3aa40e58c0714d6340c65c801d02620dcc09c83bf00224a6465482f10f85007638181cb07e226dc01c885d03fe348a00bc00d002e28540714017801a0c0c003800f0042005c388802b0f0a1ee43d98a1f160e27fc01d8c07169e2bbc5fe8d03197220943818733014e124c27d90fb0ac6266c4cf886b0a161334472801d082215ac6c28db316b62b4c018802d066e00442c782c30c7218bc19480e70bf63922016c02d033900c60b38339005b0a040ed8418803b029c0b2831f136e0072015c00d002e1c440078303050e00c200bc00d001e008424989ff0606001c014802b1ece287c381882500762ff46038bfb19722bbc5358b4f1afe00b42088117002e158c02c8131076206740328d0480b30034014830300563d9c50f8007001e00840168411022e27fc01d8c07169e124c4128bfd19722bbc5358bfb1afe005c2b1850b00e614342b58bff1cba1e149f286e700b225244a381af0dbe38f2039c00d02ce11ac1fa819c802f0034016878906063d9c50f800f09d213d403980ad033a01941fa8f6d100a0cc405982250b52095c6548733002e0aec10340ad801a003c09883370b3200442d48bc1195217f432f86610db21dda039c30302ce06e4072819c805b00342a88165005900a614c800e804300840148063801a1c4418180318efa4f92014c007054a003c4ff80290056003c24a8021000e0c8c27c89ff0ac6142c016818900610166373813d128e25246c288e11c7a24343e14031801a02a4016833702be059c3c2830304522f8c9f5830727da00c423292e30b8d00b600683031ece1e1408a93e480570a340074021800e003c4ff830305321c4419180fd01520a9400ec5f70e8e1c0c0314007801a003c01589e5142a287c381802d00b2208c45f8bfd180e3aa45778b4f003a124c0108073010602b427c81cb0b0615ac2b182370a1a2b0c94f8071000d02b604c810b06a21eb43d781d68133003436081bd066d020e24988230e0622fc6038b4f15de2ff475480ef010a13e40e58805253e14342b14073801a00840158a1f001e007424980591046279450a8703117e301c5a78aef17fa340c75484fb0e8e15ac2b1899f0a1a239458d807321fa4a7c03880f680e700340158a1513ca287c3818059104622fc5fe8d03001e13ec3a3899f11ca00846038b4f003a15ac24985630a1a36cc569886b05322bbc0e380e101f2039c16180bf1a450086006802b143e003c00e849300b2208c4f28a150e0622fc6038b4f17fa3aa401687850aa20594140827f03920084075822509f2160c2b1807303b60cb4184824a80e700344118703117e2ffc72e8493193a362c6038ab10e0e02143018d0503f61ab408181bb154a439a010c00d0f0a05942a8828104fe0a640ed8e7501aa0cb40d183c702fa0c1200ec00d00b200b40158a1f142a2794007808301320074010807302be0cdc18481bd079a0b6a039c00d056e1e1423881a307361ebc097402190461c0c45f8bff1cba362c6038b4f17fa3aa424a807309f2072c2b585630a1a0082039c49510461c0c45f8bff1cba362c6038b4f067a045c039856b0ac6143401080b3055604640cd4099801a00ac50f800f0106016441189e5142a1c0c45f8c07169e2ff46818ea9157a00b43c284fb0ad6002419e87af05320464238809908320c04258873e81330adc238828104fe024e08383c6810700340158a1f142a00b43c2800f0aa20594049827f021a045c11282ab09190166006802d0056285450f870313ca003c0c980f509f61d1c07e8059010600ec5fe8c071d5232e46818b4f1ea6267c2b581208107064c07a80fd001e1d1c27d870314ee2ff47548cb91a06007c4cf4059801a0c0c3c2855102ca016413f81a301920fd2016c00d0056285450f870313ca003c0418519005a208c45f8c0717f62ffc5358b4f1afe397414680990926158c27c84e909ea071c0a882451aca166404fd0d91db90266006800f0056279450f80830a3200b44118a150e0622fc6038b4f051a2fec6bf8a6b17fa340c7548055056e026427c809f02a20914a1580b0813f0c140b14099801a003c01589e5143e020c28c802d1046285438188bf180e2d3c14682b714d6071c0a886111aca) (ReplayFast.packedGroup 6 0x1e0428c882312fa2ff46038bff1d52340c5a78d8b1cba072c2b1856b091200c42be91e111c21ccc3a086d10f660afc373893f0bca177402086df194900c638180d715ae36141a481951ea900ae00683050f02286c6014029801a285407f401380020024443802300360a1ca4a800d0e06008c0f280010012221c0e38323104a006c249830519921e0428c887b110233ac5fe8c0717fe32e45778b4f1cba158c64e84e909ea004c2be8cbd11c21b9c37789410da21ecc86c8733065e26d4317807101722fd2009c87b01ae3f3c56b800f865e0ca400982c2801300ac0078008803b07640ad400f8046006c0188a09005600dc42d800109f2003c249801d292a098c5fe8c071a062d3c2b1850f0a2a00a42db91e10c5621ba00ec00d0062003c41280230036124c01b84f9141200ac42d800110ea25f45fe8c071d52340c16e8aef169e158c28580290f020c140b4801d05cd00a650488790bde00a2007c00d006e008c00d84f900622824015885b00020c941548879015e208c4be8bfd180e2ffc6818b4f1cba066464e85630a1e00a400785ef0dde4fd494c4031804600ac01840458c3a197201ec2cf19520d3c1c74037801a008c18f802b006e285401e40378046079400d831f005601d424980f1104600dc6038aef010e0a7c0de81728057047c011c00d0002008c0158a2308a2221c182804880570034011800110ea00ac443830502ce3ecc2d0802d0532011402783f70b7e104418480a90339013e42d88230e0e25f45fe8bff1d52362c2ee85e30d0615f4042806f01ae424c1678ad7155d01160068299000221d4011802b110e059c1828fb30f0a045c0ce84c50002008c0158887060a0a64127802c807703f442d874721f618dc8f0858f16b2424a016c00d000221d4182836f0e3e4102015c00d00461e142a8816504fe0a641144023801a0004141828d1446008c4438781060a3f6a014c00d0a1e30eca2888e5115d003e5048cbd0c0605e2003d071187625b2000c00d001e0004016800705ea00a403f4007801a00b4000800f000e0c140278029808a4a9a003c00d005a000400387d50e9a003401d800f0002001c0f2885b005a1c4c9538303104e230c6038b4f17fa32e43ea87330f0a03f431c857b26e60034754885b01fa164c27b8d03140605f43b5899f1ea6349c60489ce800f00340168001143600a40038759045225c497a4007801a00a40168785005600340008a1b005a00a40e8803b104e0214381800f140623146038aef09223db4051800d007602145ff8d8b03ce4a245fd8d7f005a1b9c003822d02923474438404f801a0c1450d8f6280770004213800d005a000450d800f00760c149538f67008b0a64389403b801a00b4000800f0076079425e87130faa0adc10b803110b61ccc3a581a701fa13dc50188c517fa2af47548d0302fa091c7a9804b0cee276201dc00d0002286c0148ab3000200b4014803b001a326c2a4894e80770034007803b09f2216c50188c517fa3aa4000802d0f0a00a450d8f67009e072c5ff8d8b180e2d3c53581d100ae015428583010ac610ac0fa847b000e2034022813910ba0d340a780fb0fe5011642d90710c7636cc1a48f5528560ee402282ce80af00340514055801a1e1450d8f6700b208a47a6918b060e064445d404f801a154402c811c8077003401687850002286c191803b009e045c02a84a719361524113827f0446015c19b8cf9058e2fca02cc2ab031e395a02ac00d022e0cf43c28475011e0aac0c7822504fe09ec2a781e2809f00341918001143637da01dc00d06461e142a8816504fe025411982aa8063003450d836a805b003402a80011436003c146836a802f06bc4b6401191ae175c3174007a5121b9c24387ab0bc90006006800100221e14095800100120034003800f005a00c42088017105228244638bff1cba00440008a1501fe04a40358304806300340088001142a0402016c00d0002285400380110f0a00b40278756805b00340088785000e0a94191885b002e208c4618bff1b16301c5a78a6b17fa3aa40078a090552000450a84f701fa0a6487e856b1ea603fc182819101b6142c180874b08560f0c37381ef08d100460078001050e00260068a151565000600680010012004450f82f51ecd004600880090002003c4ff8017000e00b404184110132045c9f5402d801a00240008785005715440b2918a80230024000800f13fe005c00382a505520c8c381882309f223045fe8c0717fe3aa45a78d8b1cba072c008800d01321e14114874d0736094a008c00d13fe15ac41184950e0e1a0c2b186030a1a36146d98b1b1842348c03d85ad21cd002600680010f0a003c4ff8017000e13ec3a38009092620a40088a1f05ea09bc14b8791200621a407e8cbb11ca1c8c39080ed0a16158c0798b47168a2d24032807100fa3aa46818d151cba122c87e929b128e243c4df4011802e003c0038001001220a4249874709f627fc381803b05322ff46038d0315de2d3c435899b133e158c26688e50a160044208856b1b662c6c5698021018e03e40738d2305864f72010c00d0f0a0c14018832d011a3222008c00d19721d1c18f817d01fa0c140508e38801313ec4ff82a505520c8c381882311822ff46038abd1d52340c5a7856b00110006006800f13fe005c00382870002124c008826f052e)))) (q (q (ReplayFast.packedGroup 6 0x34344628887004600c201ac001003600d4020c0d3007b000400680130e760f4201ac001002a004c50681e5000e010c6028bcf17fe362c5fe8cb9104e1ad400d885b004e1ba4011802908220ae4015c0dd061200e44bb4029801a008c00d8030804f00049e4879d0ec2004402c8976800f004c000801b056e12f40038715004d001e00680130002006c15b84bd00521b9c003873b01a60f42014c0130002009e10b80d3002f004c00681bd0f160cdca2b4007802a00040068013000e079442d8a0d00361ad40238887118a30145e78bff1b162ff465c82b70f3a034c3b0801107a200040098015001a15ec5d08c3d03ca216c5068887118a2fec6bf8c0714d62ff46818ea90d6a13e4245899b03961eac2d3814f002d00462ee864b0c5d001e00a80130002079442d8a0d00361ad40238887118a2ff465c880d1032001c37486f50021001e000800d0026005440681e510b6283400d86b5008e221c4628c05179e2fec6bf8c0714d62ff46818cb9056e1e7406987610dc223fc06e89b7026250ac41d84f91336001c2fd802b035d001e0068006803700541508000802b006c009c00d004e00a40098a2104d63f12009c001001a005401a8497004600a43c680270a86059c14081c90b7a2094503803d10b60a6c46481f3180e2ffc0428ab115de362c72e81fb0026096c19781e70bc6251c0dd845d0ff21b7c54f8c15123500f6006802300521e34013854302ce0a041518041022e066c2b6805108ca078a01ac00d004600a43c680270a86059c13f8a1d0082089c8c24029801a008c0138543006a003400080150052125c01385bd104a281c02a885b11922ffc72e894911be00f450b9269001a000400a80550052125c4128a0710b623246038aef004e008c01e82d30f12285c2de8bff1cba251c4828949002630145e78bfd19723aa42a1879d0ebe1d8479a8cf912de0e9c3f3806114b20d2c0748a6d12b5018635f86cd11ce18bc2fd87c2807b000401e8029140e16f400a8497104a015442d88c917fe39744a48c0715de004c6028bcf17fa32e439d8f8511c61e743b086bf173e13645ab80e90b1e2964317806d019500f6000800d0052281c2de8015092e209402a885b11922ffc72e8949128e301c57780131b162ff475480850246380c24381e7156e0cbc12d845d1236305c60f8b77162a23d4276803c80ab00040068029140e00544128041092e009c01185bd0302285c39d870300c21ad402a8887136601ac6038bff0ec22bbc72e89471292450c7c288e3001f1afc5d08ad7183e430c0074061804e0a8c08b8023013a0d5486b8336806b09ac8bf4029801a000401180270a8616f450e8061082a01040148357110e00d4031806b0ebe15c403384a3060d00d6006804100461e2c01a406b8002280467f8a76806b00340138a1d006a019e011822880c700344b84061801a009c0118a1d00c2116a01ac00d0046009c2a1803480c300340008015010a009c0118a1d024e16f442d882700520d5c4d98bfd17fe32e46c585e30bca1a0c243822d024616944ad805981d21eaa02bc65906ee0eda02ac00d0046154408b8023002a059418f819b07ea02441af82250235014e1d4810880930a5c8dc4015800200340118027002a1e340b3829b0091013e000800d13fa1cec4cf886b133623944718ba1187a2b54160838b0692536a024c00d061a150c13f822717a9005600680010b7a008c0138053061a010400a89fd0e7601246028bcf0f3a1d7c2a1856d1942127c113830680930034000802700a6308c3818049110e0c3400a89fd118901260068027061a008c2a18165008200dc2b989d31be2120c25581a080830a6c000403b8cc629244164037801a0aa40b2855104fe0894113810e805f000443485910b06072c52c402d80021cec2ee862f0b46169453f88eb196100ae2e6862e8053000400687330e76022a013c2a70001008e0698000804300044118a07128e25243fa8e310af6321a00ac00d1eb900264b68c390f1e1082000c00d00120bd40008a1f25bd004e03c90be80130004011801b0012004c443830502ce0054010802708220db41fd4027801a008400480010026221c0b383050f0a008c15b818303b60fc2010c00d002a000443a80090026221c182836f0bf2008c014802d003603f4010802708220fb2013c00d0046006c00980090002221c0168305005221d41b785f9002a03f401082b706720334096802f1e050086411899c802b003401180010026221c182802910ea00240b38fb30036009c0108015060213ec4a24027826607aa00ac0090002004c443802d0046006c182833d092600a438186f919d60084603850b2235004e0068009000221d42a88cd1001a004c01b8023003600243c2855102ca09fc0008875140600ac0138015060a1cb41b74015801a216c00a8262806f003400480318aa205943cd4027801a00ac011801b1406004c004855102a602d4013801512f900ae00680090f0a1544011816504fe1c8c3ea4013801a00243c280230aa20594140827f000205ec18f91a5065a0f1a004c02300360004004888710f614641828cc900521c0c00984f9005600c424984110ac62d1c5a58ea91972340c68685830396010c1fb80fd0076491c21c40318046006c1438063001a008c0008009110e00ac18280290036004c27c87031992) (ReplayFast.packedGroup 6 0x5c1cd82508077000400a80130036034c0278a050062007c02384f9168e1dac016876110d22c6c55c8aad1742087c0ea857b00aa00ec65482cf23ce17f453981ca8077000406980470062169c03882e314bd00b60008015001a007c00d80d3009e21a427c8a05008e00f4018803b0292053c01686bd0dd21e745e48bd31d52340c5a78583133e1dac6548c3d182209c46af898a805b004c00080150062007c02483490a1a107420f803b029e052400d80d3009e21a427c8a05008e00f43d58055195229345228a59156a2a7c55d86bf043a06d45e48bd3179a2f1c5e586f5164a2c7c7548cb9169e299c4b3898b0ac60c840164055802a000400f801b01a6013c43484f9008e00f407d82b313c1012600a8001001a00c401d814f0292007c00d80d3009e21a427c8a05008e00f43d580491d5232e468185830c5e266c65485fb2779012600a8001006200ec0a781490f56007c00d80d3009e21a427c8a05008e00f45a38bc90ed62aec8f28a5901f6278201dc001002a007c00d80d3009e21a427c8a05008e00f40188055009214341a4803b0dd21e745e48bd31d5229ac5a7838b076e0c4c2b1403b802a0004018801f00aa01241a4850d0036034c027886909f22814023803d00763aa4681858303960e2c4cd82b512ce39241db8b0f172a2f3c008915d0f3900ee00a80010062007c02a80490692143400d80d3009e13e45028047007a2c245a38b6b171e2f24a1583b71a92158c524879d11260c64189831b02121a3458185e11712193401d40558002005400f801b01a6013c43484f9140a011c01e8031090a0ac402a86e90b461e745e48bd3179a3aa45a78b930716158c1d7866280ab0054000801f0036034c027886909f22814023803d006201547548d03009a267a02ac015000200340698047003e0ac400d804f10d2281401e8031171e2f24524879d0dea2e7c5918011187220842be88ed04822e74623404980020054006801f0036034c027886909f22814023803d00620154681899b00921ba43ce8bd3179a2d3c5c9876b1492293a024c015001a000400f801b01a6013c27c8869007a281402a8d031336011c01880490a260b843b58b45169a34545e783b70f3a536c37a93f4809300540008013003e006c069804f09f200c443480551d52072c5028047163636144df8aad1576169c03882e30091015600a8001003e006c069804f09f22814023803d00622d1c5e4876b0f3a36143748aba809f004c00683d0809b000400a800d10d2281413888ef27e901260ea804d17a5011e00680130036005c3708031000e286415b84bd054a333c1a1878b03b60c3c270830904e611c201dc01f0cba172c2d385a50c6202f43174035801a001c6394031801a001c024401f8002004c011801b002e045c00383d504de07941288225065a0f1c38b821080232924967803a801f207403b40078026003400080070e761cf40184007801a004c011801b07a2000400a8a0d0052221c007885b118a301c5a78a6b15de2ff46818cb91d52004400384f9133e072c2b588e5003e124c41285630a1a26fc09082e3029e4a84194401f802a00040098007001e13e45068029110e216c4628bfd1a06301c5a7856b0036008c00880a7003e1b9c375860f09863e9200fc0150002003c42d84f9141a00a444388c517fa340c4cf80111d5232e400f80fb000e01ac3b0804e801f0034009800f003600c601183d0801f004c0068011014e006c08b8023002e003c373821104ee0944134879a801f004c00a8001001a001c00d8023141a00440538137110e29dc6038031104a124c5ff8e5d15de3e144a4806b2286251c4718761001d00c60098117064607b200cc00d002615440b283ab063e0e7404982808023004c00a80010d6a006c0118029002e006400887330e763a2419680210822049415c40218026005c744832d0816333c93581d880230054000800d0026006442d801b0046005c00388230052283444388c7180a2f3c5ff8d8b17fa340c65c8ea90e021e74013875f0ec2004415b857f0042102c7348ccf060207641138e168043005427c804e8033006c0118017022e39640008015000e1c044118a0d0052221c4638bff1cba008c35a801b067a124c4a38c99022e30145e78d8b180e29ac577879d0ebe1d8400c803110c6215c01a81310b320104172802108760ca2020c00d248500d6009800d28ae16d2018c015000200340038701141a208c0148887118e30145e7879d0ec22ffc72e8493128e32646c593c917f635fc5fe8cb901a200442bd857d0f5618845d08e310292197c60f841b0b4a246a00cc0150002001c3808a0d104600a444388c7180a2f3c3ce876117fe362c01186b5067a4f242498e5d17f635fc6038aef17fa32e43819143193a32f40708011173e00643d5862115a6052432f82c30b9e0cc2004c583109e2962003c001003601040098015000200d438a80a7000e006c0f2885b141a011c011805509f200c44438411007e23145fe8c0717f63aa465c8d03169e35fc4cf876b0ac61434090891d026201643b0800880b30004009879d0cc61b1436a870c8063003401840558026102c00b821080130054009800d007e029c27c899b133e1dac2b1850d0242247419b81bd001201462fd834d0c5e15e479840478002004c00a800d0036079442d8a0d179a)) (q (ReplayFast.packedGroup 6 0x2f4c5e68bcb19722bbc5338e5d279203441c082cf06520b8430a4009800200540028029004a003c4148493003e1c04505879d004e156c3b0800905c20b8c30a8003059e195401d8984801300545358aef000a00a4012800f1052124c00f816b00ae0ca2002c001002a00a4012800f1052124c00f87011416001439d80110012107428683490ac62d1c5a48ea91b1639742c181cb07164f244a48ca9056a304464940098012011c5e94011802a000400287350052009400788290926007c3808a0b10be219c3148623225617745b98b69169e35fc2b1879529521972004c0150002001439a8029004a003c4148493003e1c045058009168e2d247548d8b1cba160c0e593c9128e348c5cf85a3121a24442ee862b1c4d002600a8001000a00a4012800f1052124c3808a0b0ac600843ca8b73172e00242d1814d0bba0ed40224009800200540068025001e124c3808829141600846178949128e2dcc9e48b97000a007c3ca80290ad61cd439d8ba10d7e307c58d891b11d2224c0608afd0011001600a8001001a00a4012800f1052124c00f87011416001420f850d0ac62d245a68b4f15d2362c72e8bcf004e251c4a4879d10d2217c4338761018201042bd918c800b00040098023003600443af876100562f4c00e8b4f08160014010402b8002004c006801500221d843af80230052009400788290926007c3808a0b003600b4205804910be219c0028b45169234545748d8b1cba251c4a480c10af617742d286550cae166402040058002005400f886710be008c0148025001e20a42498701141615ac2b1850b0502385c0988219000a2dcc5cb8c2f128e010444985a50cbe187c2ee4005802a00a4012800f1052124c00f8aef0056001401a402b802a2bbc5828029004a003c4148493003e00ac1c2837b014a4792024c027008f2d3c0104027802a0004012800f10521c04505801f16e62e2c01340218002005400f800f004a282c2498563005215ac4148b0515de072c010803580e232da016c001002a00443b08029004a003c4148493003e1c045058869197638f42b58b47169232e46c580268023000400a8029004a003c4148493003e1c04505879d17922f4c5e68ea915de2d3c5c98a670ad6158c9e4802110ce00ac15891e51b660524008402b86520b940294021839647941c583a90651007600a8001004a1c040078829179a299c9e48a0b003e00a45e98b4f0ad62f2c72e8bc91d5221a48a181cb137d003e00080d30002004c00784c3056e009400d87170c1d003e0008015003e006c00784f90059003e000801b001e1ccc39d80d30041003e000801d0056007c00d800f10d200b60698030801f00040078761005900ae0068013000e0a9415b801b026205442388017061204440ed8e69199e0c040ec82270819003e0008015001a004c00382a5003600b43b4800f07b2102c0c6400f8026000400a800d005a1da400e8007054a0adc0128701141600d401e8c4d1892311c5a78b871cba15ac0158e3d008e252493e800f1839011e00a80130002001c152847102b2006c00b80250e2e299201ec0150002003450580ba806b000400a801b002e007c0128a0b111a0d3401a8e3d133e31346248b05170e012c0288337123900d600080151416144c5b7856a805b000400a801d00360a5401680318ea60082016c01500020094505801f0e021e745e98b4f0ad62f345c98bc91a0647844cf801103ed007600a801f003a13e401a401d80020054009801b004a1c04505802d007a1e745e58e5d179a2e4c5e48d030062011c2d1803500aa0124261801c80ab00540008025141617ec418865a8093000400680150e02282c4cf899b11ca25b461c8c3b0842003c23e80de808f000400a8013004a1c04505802d007a1e745e48cb9006200ac06982cc8057006c015403d80020054009800d000e0a9400d801f0e661cec50983d90a8e025a018c00d000e007c4348c72805b000400d875f0ed200da012c00d0026000400d80071432034c00b8025014e1c5417982170bea084425a8d3903b60c04113830907e2171c1298275113a275a012c001002a007c00d80d3009e21a427c8a05008e00f4018802d0f2e1d84012850d069201240a4814f0ca2196432b87ab0c5e2e2c5c28a6b169e362c1dc85630632177a024c001002a00c400f80250692143401687970036034c027886909f22814023803d00923aa465c8d030b06072c1c5899b056a259c72483b716162c346c58b4b179a158c19080268093000400a8031003e00941a4850d005a1e5c00d80d3009e13e4502804716122d1c5b583b7077a158c18c831b0caa178a012c001002a00b43b08797003e006c069804f09f2281402380310092169c03880250ed62d145a48d151b16177c01d814f0b3100ee44688930d19009600a8001001a007c018801b01a600f4023804f005a1d8401d8ea91a0613e45028869133e01344cd8cb9163636145d08c3f0af60092024c001002a003400f801b01a6013c27c8869007a281401d8d03133600c475481cb008e160c65c802d0ec232a43d58c3d004b0094317403b80020054006802d0ec2007c00d80d3009e21a427c8a05008e00f40188b470ed600ec0a4814f0ca21eac317805517162e1c6548b05189230f41388b1a807700ec0098001001a034c215802d0ebe006c3708429044e) (q (ReplayFast.packedGroup 6 0x8c0274001804e0004012806700764f82000c0010046014402c800300c6015402b8005003601a401b807b00fa023c675801100722ff40058052800b01540318059063e006402e804a8007008c02880010006006c00780090002008c00d800f0006001c411803300de00846038bff15de362c0028065006a012c84c85e3005602cc2bf86d900ee0cba002c0030002008c00d800f00de2ffc72e8bfd1972001c01980211046216c0288005005601244a3891d0db6023400640058002008c00d800f0062004400180010046006c007806f17fe397400380330042208c00b80050db6251c23b80750089003e00b8117010e003c009807f00ea011a009c05900a2462a007c11700b2012c112808300e5001e0288bcd1a1a001c0378009807a010404483f100c2022a003cbcd1a1a005c08b80871046104c2da400380460052000c001179a343401180810036001c001805b010e02240828084800702040038043002500060118003000200a2001c0810022000a000c0010036001a000c0590102000401e805b00f2021c0248067010a033403540018012020400a8043180e216c5fe8ea90396160c5778d03104e003c017802d133e00340008d17009a296460482e300e20f8a00ac01b0027014402c8012801f0164028800f0036004e01d8067003a00fc009801f0095004e02883f100be01b2001c0150026000c04d408f8026000c1008014811b05bc00a408b8006004c0f040698026000c0344089802a004c00182d6810f004c00181ea80bb000c02e40858006004c349408380264fa2040c01303c901fe009827680fb004c205407b80261012000cabb00010036001800d178501e6009800307d901de0018db880eb1c5c000407380062a02037c97d002901b6001925880d7000c7924067800600344514063801a000c45940618026076a02dc0130e290166006878a80af000c0068d7480ab00342a84053801a26c2028c00302cd012e009832c8093104400a404780260842022c013042d010600980a6807f000c0068eb2807b000c17d403b80060bba01cc0150aae000201ac013056d00ce3808000805f1bd4000402d8dd20002015c4930029009e39d8000804b0004506801480431e74000401f8006185a00ec0030d0d004627c8014801f004c00180150002008c150804f0f3a003c0b381e50052216c2088043104e2ff45ff8ea91a06362c0e58583133e001435e86d90bc60194038891d195230444e7400f802a000401182a1000f004c0068003097a0adc0b380170066333c8c1879a800b0034001885b17861de42bd8bbb177e2d740028bfd1d5232e468181cb0c5e32544cd4005950a41c438440038002000c39d80d30011000e00a8001003e000c27c82950011000e00a8013000200340028bd3169e2f246818ea9178e001c00182f3014e0094505801b003e004414a856b02260584004800f007e21a44cf899b0ac6072c47289610f1608a4285850d137e385c0768e3d0b620724466876113c624143738b288023001c001801b052e008c0894005802a007c0118009001e13e43738004801f004c003800305e6029c00d80170422076c184840f07e100160098001002a001400f80251416008c0048869000e000c17980a7003605842498113052e1e7465d876111c62384007850d0ac62d1c5a28b491d52345472e848b128e2234863400f8002004c00a801f001221a4003801b0006044c14b82f3014e05840128a0b001e38f2002c013002a000400f80251416008c0048869000e000c17980a700360584409881f000a1bac37b8ea3126e235c2bc899f1c1a18ba002c013000200540128a0b00460024003800305e6029c00d81610926044c14b801f0f3a1d84002850d0692158c5a38b451d52340c68a848b005e19646a440058002004c00a801f001221a4003801b0006044c14b82f3014e05840128a0b000a003e289856b168e2d147548d031a2a00f4017834d029e3522002c0150002007c0048869004a282c71e932f00090026006801300360f42002c001002a004c001800705e6029c00d816102260a5c0128813003e389c06e83d7103e124c00b8a0b1c7a267c6248c47170e397402880411285000e00a8001004a282c00f8701001e124c4148029000a139427880030012217c433838306fe3f3c1948ae515da34545e7879d00220edc32c83b8800700745e58002803b00540008735003e001427884f900520094007882909261c045058ae91cba251c4a4801d05c224440a38328803b000400a8025001e124c3808829141639744a48d8b0e6a007c00284f109ca13e430a8d85003a2e82001c0150002004439a8733003e001427884f9004a003c41484930e02282c00d8295002e096406e83090072000c5b98b8b185e251c4a48021122238c41168a4b00fa29fa010c0150002009400784930e0220a45058733000a006c14a801704b200440018c2f12922dcc00f879509e2139427c8d8503f2007660985a302ea324a008c0150ab60012001c01514d62bbc00d8309007200140148025001e20a4249801f00060b8480d816b065201f44468893056a0ddc658819f076d000e00a8aef160a006c184803901ba007c00284f109ca00a4012800f1052124c0018db3111a224c4ee8ab714da01f402d4009800200540028029004a003c4148493003e1c0450580091792) (ReplayFast.packedGroup 0 0x10036))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700403 : (runProg 6 (evenMask 217) (s700403,get4 s700403 0) p700403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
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
  intro h16 h24 h40 h94 h109 h116 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2614 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z595,Z3278,Z595,Z595⟩,⟨Z1241,Z3829,Z1241,Z1241⟩,Z1887⟩,⟨⟨Z159,Z2794,Z159,Z159⟩,⟨(R Z775 u80 80),Z3363,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1403,Z2024⟩,⟨⟨Z269,(R (R Z2996 u106 106) u121 121),Z269,Z269⟩,⟨Z970,Z3531,Z970,Z970⟩,Z1519,Z2240⟩,⟨⟨(R u16 Z355 16),Z3164,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1112,Z3671,Z1112,Z1112⟩,Z1726,Z2416⟩⟩,⟨⟨⟨Z61,Z2644,Z61,Z61⟩,⟨(R (R Z643 u9 9) u45 45),Z3299,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3857,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1931⟩,⟨⟨Z182,Z2820,Z182,Z182⟩,⟨(R u16 Z793 16),Z3417,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1426,Z2067⟩,⟨⟨Z292,Z3034,Z292,Z292⟩,⟨Z1004,Z3568,Z1004,Z1004⟩,Z1568,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨(R Z403 u80 80),Z3187,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3704,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1765,Z2464⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2699 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u16 Z686 16),Z3315,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u89 Z1316 89),Z3873,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1973 u118 118)⟩,⟨⟨(R u1 Z212 1),(R Z2862 u24 24),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z907 u17 17),Z3467,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1444,(R u41 Z2118 41)⟩,⟨⟨Z309,Z3074,Z309,Z309⟩,⟨(R Z1039 u116 116),Z3609,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1588,Z2346⟩,⟨⟨Z499,Z3230,Z499,Z499⟩,⟨Z1174,Z3755,Z1174,Z1174⟩,Z1801,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u16 Z734 16),Z3331,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u89 Z1368 89),Z3896,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R Z2001 u40 40)⟩,⟨⟨Z250,Z2957,Z250,Z250⟩,⟨Z941,Z3505,Z941,Z941⟩,(R u89 Z1492 89),(R u41 Z2185 41)⟩,⟨⟨Z332,Z3105,Z332,Z332⟩,⟨Z1072,Z3645,Z1072,Z1072⟩,(R u16 Z1622 16),Z2387⟩,⟨⟨Z555,Z3262,Z555,Z555⟩,⟨Z1198,Z3776,Z1198,Z1198⟩,(R Z1841 u40 40),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2626 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z605,Z3282,Z605,Z605⟩,⟨Z1245,Z3842,Z1245,Z1245⟩,(R u109 Z1899 109)⟩,⟨⟨Z163,Z2801,Z163,Z163⟩,⟨(R u16 Z781 16),Z3375,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1407,Z2028⟩,⟨⟨Z277,Z3005,Z277,Z277⟩,⟨(R Z983 u81 81),Z3538,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1525,Z2245⟩,⟨⟨Z382,Z3168,Z382,Z382⟩,⟨(R Z1116 u24 24),Z3677,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1730,(R u109 Z2423 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2648,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u109 Z648 109),Z3303,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3861,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1941⟩,⟨⟨Z186,Z2827,Z186,Z186⟩,⟨(R u16 Z797 16),Z3425,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1430,Z2071⟩,⟨⟨Z296,(R (R Z3051 u107 107) u121 121),Z296,Z296⟩,⟨(R Z1011 u24 24),Z3577,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1572,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z470,(R (R Z3209 u94 94) u118 118),Z470,Z470⟩,⟨Z1159,Z3712,Z1159,Z1159⟩,Z1773,Z2472⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2719 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z702,Z3319,Z702,Z702⟩,⟨(R u89 Z1323 89),Z3877,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1977⟩,⟨⟨(R u65 Z225 65),(R (R Z2866 u24 24) u40 40),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z922,Z3473,Z922,Z922⟩,(R u25 Z1454 25),(R u41 Z2122 41)⟩,⟨⟨Z316,Z3078,Z316,Z316⟩,⟨Z1044,Z3616,Z1044,Z1044⟩,Z1595,(R u109 Z2357 109)⟩,⟨⟨Z512,Z3234,Z512,Z512⟩,⟨Z1183,Z3759,Z1183,Z1183⟩,Z1818,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z147,Z2749,Z147,Z147⟩,⟨Z761,Z3337,Z761,Z761⟩,⟨(R u89 Z1378 89),Z3902,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2007⟩,⟨⟨Z257,Z2961,Z257,Z257⟩,⟨Z945,Z3510,Z945,Z945⟩,Z1504,Z2228⟩,⟨⟨Z336,Z3120,Z336,Z336⟩,⟨Z1082,Z3652,Z1082,Z1082⟩,Z1641,Z2391⟩,⟨⟨(R u16 Z571 16),Z3266,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1229,Z3787,Z1229,Z1229⟩,Z1848,(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2636,Z35,Z35⟩,⟨(R Z613 u80 80),Z3291,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1249,Z3848,Z1249,Z1249⟩,(R u109 Z1906 109)⟩,⟨⟨Z174,Z2805,Z174,Z174⟩,⟨(R u16 Z785 16),Z3386,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1411,Z2059⟩,⟨⟨Z284,Z3009,Z284,Z284⟩,⟨Z989,Z3543,Z989,Z989⟩,Z1557,Z2267⟩,⟨⟨Z389,Z3177,Z389,Z389⟩,⟨Z1120,Z3683,Z1120,Z1120⟩,(R Z1737 u33 33),Z2435⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2682 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z658,Z3307,Z658,Z658⟩,⟨(R u25 Z1291 25),Z3865,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z191,Z2832,Z191,Z191⟩,⟨Z894,Z3439,Z894,Z894⟩,Z1434,Z2075⟩,⟨⟨Z300,Z3056,Z300,Z300⟩,⟨(R Z1015 u24 24),Z3587,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1579,(R u109 Z2326 109)⟩,⟨⟨Z476,Z3214,Z476,Z476⟩,⟨Z1165,Z3722,Z1165,Z1165⟩,Z1783,Z2482⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2726 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3323,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u25 Z1342 25),Z3881,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1992⟩,⟨⟨(R u65 Z232 65),Z2886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z926,Z3491,Z926,Z926⟩,(R u25 Z1465 25),Z2143⟩,⟨⟨Z320,Z3090,Z320,Z320⟩,⟨Z1051,Z3620,Z1051,Z1051⟩,Z1599,(R u109 Z2364 109)⟩,⟨⟨(R Z533 u9 9),Z3241,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1188,Z3763,Z1188,Z1188⟩,Z1826,(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z151,Z2753,Z151,Z151⟩,⟨Z766,Z3342,Z766,Z766⟩,⟨(R u89 Z1382 89),Z3908,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2013⟩,⟨⟨Z261,(R Z2968 u57 57),Z261,Z261⟩,⟨Z955,Z3519,Z955,Z955⟩,Z1511,Z2232⟩,⟨⟨Z343,(R u109 Z3134 109),Z343,Z343⟩,⟨(R Z1093 u81 81),Z3658,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1655 u80 80) u94 94),Z2401⟩,⟨⟨Z579,Z3270,Z579,Z579⟩,⟨Z1233,Z3801,Z1233,Z1233⟩,(R Z1867 u116 116),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2640,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z618,Z3295,Z618,Z618⟩,⟨Z1253,Z3853,Z1253,Z1253⟩,(R Z1920 u97 97)⟩,⟨⟨Z178,Z2816,Z178,Z178⟩,⟨(R u16 Z789 16),Z3395,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1415,Z2063⟩,⟨⟨Z288,(R Z3023 u57 57),Z288,Z288⟩,⟨Z997,Z3559,Z997,Z997⟩,Z1561,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z398,Z3181,Z398,Z398⟩,⟨Z1133,Z3697,Z1133,Z1133⟩,Z1757,(R u16 Z2448 16)⟩⟩,⟨⟨⟨Z88,(R u49 Z2692 49),Z88,Z88⟩,⟨(R u16 Z674 16),Z3311,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u25 Z1296 25),Z3869,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1950 u40 40)⟩,⟨⟨(R u1 Z201 1),Z2836,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z898,Z3447,Z898,Z898⟩,Z1438,Z2079⟩,⟨⟨Z305,Z3067,Z305,Z305⟩,⟨Z1029,Z3601,Z1029,Z1029⟩,Z1584,Z2342⟩,⟨⟨(R Z483 u9 9),Z3224,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1170 u24 24),Z3732,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1789 u33 33),(R Z2486 u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3327,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u25 Z1354 25),Z3885,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1997⟩,⟨⟨(R u65 Z239 65),(R Z2890 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z932 u81 81),Z3498,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u89 Z1485 89),(R u41 Z2181 41)⟩,⟨⟨Z328,Z3101,Z328,Z328⟩,⟨(R Z1067 u17 17),Z3639,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1607,Z2371⟩,⟨⟨(R Z538 u9 9),Z3256,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1193,Z3769,Z1193,Z1193⟩,Z1833,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z155,Z2790,Z155,Z155⟩,⟨(R Z771 u80 80),Z3352,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1399,Z3914,Z1399,Z1399⟩,Z2019⟩,⟨⟨Z265,Z2985,Z265,Z265⟩,⟨(R Z962 u17 17),Z3525,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1515,Z2236⟩,⟨⟨Z347,(R u109 Z3147 109),Z347,Z347⟩,⟨Z1101,Z3665,Z1101,Z1101⟩,Z1712,(R Z2408 u45 45)⟩,⟨⟨(R u16 Z584 16),Z3274,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1237,Z3823,Z1237,Z1237⟩,Z1871,(R u49 Z2591 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2615 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z599,Z3279,Z599,Z599⟩,⟨Z1242,Z3830,Z1242,Z1242⟩,(R (R Z1893 u33 33) u45 45)⟩,⟨⟨Z160,Z2795,Z160,Z160⟩,⟨(R u16 Z778 16),Z3368,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1404,Z2025⟩,⟨⟨Z272,(R (R Z2997 u106 106) u121 121),Z272,Z272⟩,⟨Z979,Z3533,Z979,Z979⟩,Z1520,Z2241⟩,⟨⟨(R u16 Z358 16),Z3165,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1113,Z3672,Z1113,Z1113⟩,Z1727,Z2417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z644 u9 9) u45 45),Z3300,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u89 Z1272 89),Z3858,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1932⟩,⟨⟨Z183,Z2821,Z183,Z183⟩,⟨(R u16 Z794 16),Z3418,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1427,Z2068⟩,⟨⟨Z293,(R (R Z3046 u107 107) u121 121),Z293,Z293⟩,⟨Z1005,Z3570,Z1005,Z1005⟩,Z1569,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨(R Z404 u80 80),(R (R Z3206 u94 94) u118 118),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3706,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1770,Z2466⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2700 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u16 Z687 16),Z3316,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u89 Z1317 89),Z3874,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1974 u118 118)⟩,⟨⟨(R u1 Z213 1),(R (R Z2863 u24 24) u40 40),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z908 u17 17),Z3470,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1447,(R u41 Z2119 41)⟩,⟨⟨Z310,Z3075,Z310,Z310⟩,⟨(R Z1040 u116 116),Z3613,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1589,Z2347⟩,⟨⟨Z502,Z3231,Z502,Z502⟩,⟨Z1177,Z3756,Z1177,Z1177⟩,(R (R Z1813 u97 97) u107 107),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z139,Z2746,Z139,Z139⟩,⟨Z739,Z3332,Z739,Z739⟩,⟨(R u89 Z1369 89),Z3897,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R Z2002 u40 40)⟩,⟨⟨Z251,Z2958,Z251,Z251⟩,⟨Z942,Z3506,Z942,Z942⟩,(R Z1497 u94 94),(R u41 Z2186 41)⟩,⟨⟨Z333,Z3107,Z333,Z333⟩,⟨Z1076,Z3647,Z1076,Z1076⟩,(R Z1628 u24 24),Z2388⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3263,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,⟨Z1199,Z3778,Z1199,Z1199⟩,(R Z1843 u40 40),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z606,Z3283,Z606,Z606⟩,⟨Z1246,Z3843,Z1246,Z1246⟩,Z1900⟩,⟨⟨Z165,Z2802,Z165,Z165⟩,⟨(R u16 Z782 16),Z3380,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1408,Z2029⟩,⟨⟨Z281,Z3006,Z281,Z281⟩,⟨(R Z984 u81 81),Z3539,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1553,Z2246⟩,⟨⟨Z383,Z3174,Z383,Z383⟩,⟨(R Z1117 u24 24),Z3679,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1731,(R u109 Z2424 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z652,Z3304,Z652,Z652⟩,⟨Z1288,Z3862,Z1288,Z1288⟩,Z1942⟩,⟨⟨Z187,Z2828,Z187,Z187⟩,⟨(R u16 Z799 16),Z3427,(R u16 Z799 16),(R u16 Z799 16)⟩,Z1431,Z2072⟩,⟨⟨Z297,Z3052,Z297,Z297⟩,⟨(R Z1012 u24 24),Z3579,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1573,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z471,(R (R Z3210 u94 94) u118 118),Z471,Z471⟩,⟨Z1160,Z3716,Z1160,Z1160⟩,Z1774,Z2473⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2720 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z704,Z3320,Z704,Z704⟩,⟨(R u89 Z1324 89),Z3878,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1988⟩,⟨⟨(R u65 Z226 65),Z2874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z923,Z3475,Z923,Z923⟩,(R u25 Z1458 25),(R u41 Z2123 41)⟩,⟨⟨Z317,Z3081,Z317,Z317⟩,⟨Z1045,Z3617,Z1045,Z1045⟩,Z1596,(R u109 Z2358 109)⟩,⟨⟨Z520,Z3235,Z520,Z520⟩,⟨Z1184,Z3760,Z1184,Z1184⟩,Z1820,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z148,Z2750,Z148,Z148⟩,⟨Z762,Z3339,Z762,Z762⟩,⟨(R u89 Z1379 89),Z3903,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2009⟩,⟨⟨Z258,Z2963,Z258,Z258⟩,⟨Z946,Z3512,Z946,Z946⟩,Z1508,Z2229⟩,⟨⟨Z340,(R (R Z3130 u45 45) u57 57),Z340,Z340⟩,⟨(R Z1089 u81 81),Z3653,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1650,Z2392⟩,⟨⟨Z573,Z3267,Z573,Z573⟩,⟨Z1230,Z3789,Z1230,Z1230⟩,Z1853,(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z614 u80 80),Z3292,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1250,Z3849,Z1250,Z1250⟩,Z1907⟩,⟨⟨Z175,Z2806,Z175,Z175⟩,⟨(R u16 Z786 16),Z3392,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1412,Z2060⟩,⟨⟨Z285,Z3016,Z285,Z285⟩,⟨Z991,Z3553,Z991,Z991⟩,Z1558,Z2268⟩,⟨⟨Z391,Z3178,Z391,Z391⟩,⟨(R Z1121 u24 24),Z3684,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1750,Z2436⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2686 49),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u109 Z659 109),Z3308,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u25 Z1292 25),Z3866,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1947 u40 40)⟩,⟨⟨Z194,Z2833,Z194,Z194⟩,⟨Z895,Z3441,Z895,Z895⟩,Z1435,Z2076⟩,⟨⟨Z302,Z3061,Z302,Z302⟩,⟨Z1018,Z3589,Z1018,Z1018⟩,Z1581,Z2329⟩,⟨⟨Z479,Z3221,Z479,Z479⟩,⟨Z1167,Z3725,Z1167,Z1167⟩,Z1784,(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2731 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z719 u80 80),Z3324,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u25 Z1343 25),Z3882,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1993⟩,⟨⟨(R u65 Z233 65),(R (R Z2887 u116 116) u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z927,Z3493,Z927,Z927⟩,(R u25 Z1466 25),(R u41 Z2171 41)⟩,⟨⟨Z321,Z3094,Z321,Z321⟩,⟨Z1052,Z3632,Z1052,Z1052⟩,Z1601,(R u109 Z2365 109)⟩,⟨⟨(R Z534 u9 9),Z3245,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1189,Z3764,Z1189,Z1189⟩,Z1827,(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z152,Z2754,Z152,Z152⟩,⟨Z767,Z3343,Z767,Z767⟩,⟨(R u89 Z1383 89),Z3909,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2015⟩,⟨⟨Z262,(R Z2970 u57 57),Z262,Z262⟩,⟨Z956,Z3521,Z956,Z956⟩,Z1512,Z2233⟩,⟨⟨Z344,Z3135,Z344,Z344⟩,⟨(R Z1094 u81 81),Z3660,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1656 u80 80) u94 94),Z2402⟩,⟨⟨Z580,Z3271,Z580,Z580⟩,⟨Z1234,Z3803,Z1234,Z1234⟩,(R Z1868 u116 116),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z621,Z3296,Z621,Z621⟩,⟨(R u25 Z1256 25),Z3854,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1924⟩,⟨⟨Z179,Z2817,Z179,Z179⟩,⟨(R u16 Z790 16),Z3397,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1417,Z2064⟩,⟨⟨Z289,(R Z3025 u57 57),Z289,Z289⟩,⟨Z998,Z3560,Z998,Z998⟩,Z1562,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨(R Z400 u80 80),Z3182,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1142 u94 94),Z3699,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R (R Z1759 u97 97) u106 106),(R u16 Z2454 16)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2693 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z682 16),Z3312,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u25 Z1297 25),Z3870,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1959⟩,⟨⟨(R u1 Z206 1),Z2839,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z899,Z3449,Z899,Z899⟩,Z1439,Z2080⟩,⟨⟨Z306,Z3068,Z306,Z306⟩,⟨Z1036,Z3602,Z1036,Z1036⟩,Z1585,Z2343⟩,⟨⟨(R Z484 u9 9),Z3225,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1171 u24 24),Z3752,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1791 u33 33),(R Z2487 u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z724,Z3328,Z724,Z724⟩,⟨(R u25 Z1355 25),Z3886,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z1998 u40 40)⟩,⟨⟨Z244,(R Z2891 u116 116),Z244,Z244⟩,⟨(R Z933 u81 81),Z3500,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1486 89),(R u41 Z2182 41)⟩,⟨⟨Z329,(R Z3102 u116 116),Z329,Z329⟩,⟨(R Z1068 u17 17),Z3641,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R u16 Z1609 16),Z2375⟩,⟨⟨Z543,Z3258,Z543,Z543⟩,⟨Z1195,Z3771,Z1195,Z1195⟩,Z1834,(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z156,Z2791,Z156,Z156⟩,⟨(R Z772 u80 80),Z3355,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1400,Z3915,Z1400,Z1400⟩,Z2020⟩,⟨⟨Z266,Z2987,Z266,Z266⟩,⟨Z967,Z3527,Z967,Z967⟩,Z1516,Z2237⟩,⟨⟨Z349,(R Z3153 u121 121),Z349,Z349⟩,⟨Z1102,Z3666,Z1102,Z1102⟩,Z1723,(R u109 Z2410 109)⟩,⟨⟨Z589,Z3275,Z589,Z589⟩,⟨Z1238,Z3826,Z1238,Z1238⟩,Z1874,Z2600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2616 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z600,Z3280,Z600,Z600⟩,⟨Z1243,Z3831,Z1243,Z1243⟩,(R (R Z1896 u33 33) u45 45)⟩,⟨⟨Z161,Z2796,Z161,Z161⟩,⟨(R u16 Z779 16),Z3370,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1405,Z2026⟩,⟨⟨Z275,Z2999,Z275,Z275⟩,⟨Z980,Z3534,Z980,Z980⟩,Z1521,Z2242⟩,⟨⟨(R u16 Z364 16),Z3166,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1114,Z3674,Z1114,Z1114⟩,Z1728,Z2418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2646,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z646,Z3301,Z646,Z646⟩,⟨(R u89 Z1273 89),Z3859,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1933⟩,⟨⟨Z184,Z2822,Z184,Z184⟩,⟨(R u16 Z795 16),Z3420,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1428,Z2069⟩,⟨⟨Z294,(R (R Z3048 u107 107) u121 121),Z294,Z294⟩,⟨Z1009,Z3572,Z1009,Z1009⟩,Z1570,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨(R Z405 u80 80),(R Z3207 u94 94),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3708,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1771,Z2467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2705,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z688,Z3317,Z688,Z688⟩,⟨(R u89 Z1318 89),Z3875,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1975 u118 118)⟩,⟨⟨Z218,(R (R Z2864 u24 24) u40 40),Z218,Z218⟩,⟨Z920,Z3471,Z920,Z920⟩,(R u25 Z1448 25),(R u41 Z2120 41)⟩,⟨⟨Z314,Z3076,Z314,Z314⟩,⟨(R Z1041 u116 116),Z3614,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1593,Z2348⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3232,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,⟨Z1179,Z3757,Z1179,Z1179⟩,(R (R Z1815 u97 97) u107 107),(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z141,Z2747,Z141,Z141⟩,⟨Z741,Z3333,Z741,Z741⟩,⟨(R u89 Z1370 89),Z3898,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2003⟩,⟨⟨Z255,Z2959,Z255,Z255⟩,⟨Z943,Z3508,Z943,Z943⟩,Z1502,Z2195⟩,⟨⟨Z334,Z3109,Z334,Z334⟩,⟨Z1077,Z3649,Z1077,Z1077⟩,Z1637,Z2389⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3264,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,⟨Z1200,Z3783,Z1200,Z1200⟩,(R Z1844 u40 40),(R (R Z2574 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2634,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z607,Z3284,Z607,Z607⟩,⟨Z1247,Z3845,Z1247,Z1247⟩,Z1901⟩,⟨⟨Z172,Z2803,Z172,Z172⟩,⟨(R u16 Z783 16),Z3384,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1409,Z2057⟩,⟨⟨Z282,Z3007,Z282,Z282⟩,⟨(R Z986 u81 81),Z3540,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1555,Z2247⟩,⟨⟨Z385,Z3175,Z385,Z385⟩,⟨(R Z1118 u24 24),Z3680,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1732,Z2428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u109 Z653 109),Z3305,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u25 Z1289 25),Z3863,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1943⟩,⟨⟨Z189,Z2829,Z189,Z189⟩,⟨(R u16 Z800 16),Z3428,(R u16 Z800 16),(R u16 Z800 16)⟩,Z1432,Z2073⟩,⟨⟨Z298,Z3054,Z298,Z298⟩,⟨Z1013,Z3581,Z1013,Z1013⟩,Z1574,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z472,Z3211,Z472,Z472⟩,⟨Z1162,Z3719,Z1162,Z1162⟩,Z1775,Z2475⟩⟩,⟨⟨⟨Z113,(R u113 Z2724 113),Z113,Z113⟩,⟨Z706,Z3321,Z706,Z706⟩,⟨(R Z1340 u94 94),Z3879,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z1989⟩,⟨⟨(R u65 Z227 65),Z2875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z924,Z3488,Z924,Z924⟩,(R u25 Z1460 25),(R u41 Z2125 41)⟩,⟨⟨Z318,Z3084,Z318,Z318⟩,⟨Z1046,Z3618,Z1046,Z1046⟩,Z1597,(R u109 Z2359 109)⟩,⟨⟨Z531,Z3236,Z531,Z531⟩,⟨Z1186,Z3761,Z1186,Z1186⟩,Z1821,Z2522⟩⟩,⟨⟨⟨Z149,Z2751,Z149,Z149⟩,⟨Z763,Z3340,Z763,Z763⟩,⟨(R u89 Z1380 89),Z3904,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2010⟩,⟨⟨Z259,Z2964,Z259,Z259⟩,⟨Z953,Z3514,Z953,Z953⟩,Z1509,Z2230⟩,⟨⟨Z341,(R (R Z3131 u45 45) u57 57),Z341,Z341⟩,⟨(R Z1090 u81 81),Z3654,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R (R Z1653 u80 80) u94 94),Z2399⟩,⟨⟨Z574,Z3268,Z574,Z574⟩,⟨Z1231,Z3793,Z1231,Z1231⟩,(R Z1865 u116 116),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2638,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z616 u80 80),Z3293,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1251,Z3850,Z1251,Z1251⟩,(R u109 Z1911 109)⟩,⟨⟨Z176,Z2807,Z176,Z176⟩,⟨(R u16 Z787 16),Z3393,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1413,Z2061⟩,⟨⟨Z286,Z3017,Z286,Z286⟩,⟨Z992,Z3555,Z992,Z992⟩,Z1559,Z2269⟩,⟨⟨Z392,Z3179,Z392,Z392⟩,⟨Z1124,Z3686,Z1124,Z1124⟩,Z1751,(R u16 Z2439 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2687 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u109 Z660 109),Z3309,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u25 Z1293 25),Z3867,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R Z1948 u40 40)⟩,⟨⟨(R u1 Z195 1),Z2834,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z896,Z3445,Z896,Z896⟩,Z1436,Z2077⟩,⟨⟨Z303,Z3062,Z303,Z303⟩,⟨Z1020,Z3591,Z1020,Z1020⟩,Z1582,Z2340⟩,⟨⟨(R Z480 u9 9),Z3222,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1168,Z3726,Z1168,Z1168⟩,Z1785,(R Z2484 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2736,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z3325,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u25 Z1345 25),Z3883,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1994⟩,⟨⟨(R u65 Z237 65),(R (R Z2888 u116 116) u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z928,Z3495,Z928,Z928⟩,Z1471,(R u41 Z2172 41)⟩,⟨⟨Z322,(R Z3099 u116 116),Z322,Z322⟩,⟨Z1056,Z3635,Z1056,Z1056⟩,Z1605,Z2369⟩,⟨⟨(R Z535 u9 9),Z3246,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1190,Z3765,Z1190,Z1190⟩,Z1828,(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z153,Z2787,Z153,Z153⟩,⟨Z768,Z3349,Z768,Z768⟩,⟨Z1392,Z3910,Z1392,Z1392⟩,Z2016⟩,⟨⟨Z263,(R Z2971 u57 57),Z263,Z263⟩,⟨(R Z957 u17 17),Z3522,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1513,Z2234⟩,⟨⟨Z345,(R u109 Z3139 109),Z345,Z345⟩,⟨Z1095,Z3661,Z1095,Z1095⟩,(R Z1657 u80 80),(R Z2404 u45 45)⟩,⟨⟨(R u16 Z582 16),Z3272,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1235,Z3806,Z1235,Z1235⟩,(R Z1869 u116 116),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z640 u9 9) u45 45),Z3297,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u25 Z1257 25),Z3855,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1929⟩,⟨⟨Z180,Z2818,Z180,Z180⟩,⟨(R u16 Z791 16),Z3399,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1418,Z2065⟩,⟨⟨Z290,Z3030,Z290,Z290⟩,⟨Z999,Z3561,Z999,Z999⟩,Z1563,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨(R Z401 u80 80),Z3183,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3701,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R (R Z1762 u97 97) u106 106),(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2694 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u16 Z683 16),Z3313,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u25 Z1298 25),Z3871,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1971 u118 118)⟩,⟨⟨(R u1 Z207 1),Z2840,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z901,Z3452,Z901,Z901⟩,Z1440,(R u41 Z2085 41)⟩,⟨⟨Z307,Z3070,Z307,Z307⟩,⟨(R Z1037 u116 116),Z3603,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1586,Z2344⟩,⟨⟨Z496,Z3227,Z496,Z496⟩,⟨(R Z1172 u24 24),Z3753,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1797,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2743,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z732 16),Z3329,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u25 Z1356 25),Z3887,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1999 u40 40)⟩,⟨⟨Z247,(R (R Z2892 u116 116) u118 118),Z247,Z247⟩,⟨(R Z934 u81 81),Z3501,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1490 89),(R u41 Z2183 41)⟩,⟨⟨Z330,(R Z3103 u116 116),Z330,Z330⟩,⟨Z1070,Z3642,Z1070,Z1070⟩,(R u16 Z1612 16),(R Z2381 u106 106)⟩,⟨⟨Z544,Z3260,Z544,Z544⟩,⟨Z1196,Z3773,Z1196,Z1196⟩,(R Z1839 u40 40),Z2548⟩⟩,⟨⟨⟨Z157,Z2792,Z157,Z157⟩,⟨(R Z773 u80 80),Z3357,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1401,Z3916,Z1401,Z1401⟩,Z2021⟩,⟨⟨Z267,Z2990,Z267,Z267⟩,⟨Z968,Z3528,Z968,Z968⟩,Z1517,Z2238⟩,⟨⟨Z352,Z3158,Z352,Z352⟩,⟨Z1103,Z3668,Z1103,Z1103⟩,Z1724,(R u109 Z2411 109)⟩,⟨⟨Z593,Z3276,Z593,Z593⟩,⟨Z1239,Z3827,Z1239,Z1239⟩,Z1875,(R u113 Z2612 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2617 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z601,Z3281,Z601,Z601⟩,⟨Z1244,Z3832,Z1244,Z1244⟩,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z162,Z2797,Z162,Z162⟩,⟨(R u16 Z780 16),Z3372,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1406,Z2027⟩,⟨⟨Z276,Z3004,Z276,Z276⟩,⟨Z981,Z3536,Z981,Z981⟩,Z1523,Z2243⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3167,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1115,Z3675,Z1115,Z1115⟩,Z1729,(R u109 Z2422 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z647,Z3302,Z647,Z647⟩,⟨(R u89 Z1277 89),Z3860,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1934⟩,⟨⟨Z185,Z2823,Z185,Z185⟩,⟨(R u16 Z796 16),Z3424,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1429,Z2070⟩,⟨⟨Z295,(R (R Z3049 u107 107) u121 121),Z295,Z295⟩,⟨(R Z1010 u24 24),Z3575,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1571,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z459,(R (R Z3208 u94 94) u118 118),Z459,Z459⟩,⟨Z1148,Z3710,Z1148,Z1148⟩,Z1772,Z2469⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2718 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z696,Z3318,Z696,Z696⟩,⟨(R u89 Z1322 89),Z3876,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1976 u118 118)⟩,⟨⟨(R u65 Z221 65),(R (R Z2865 u24 24) u40 40),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z921,Z3472,Z921,Z921⟩,(R u25 Z1452 25),(R u41 Z2121 41)⟩,⟨⟨Z315,Z3077,Z315,Z315⟩,⟨Z1042,Z3615,Z1042,Z1042⟩,Z1594,Z2349⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3233,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1180,Z3758,Z1180,Z1180⟩,(R (R Z1817 u97 97) u107 107),(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z146,Z2748,Z146,Z146⟩,⟨Z750,Z3335,Z750,Z750⟩,⟨(R u89 Z1371 89),Z3901,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2006⟩,⟨⟨Z256,Z2960,Z256,Z256⟩,⟨Z944,Z3509,Z944,Z944⟩,Z1503,Z2223⟩,⟨⟨Z335,Z3114,Z335,Z335⟩,⟨Z1078,Z3651,Z1078,Z1078⟩,Z1639,Z2390⟩,⟨⟨Z565,Z3265,Z565,Z565⟩,⟨Z1228,Z3784,Z1228,Z1228⟩,Z1846,Z2575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2635,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z612 u80 80),Z3290,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1248,Z3847,Z1248,Z1248⟩,(R u109 Z1905 109)⟩,⟨⟨Z173,Z2804,Z173,Z173⟩,⟨(R u16 Z784 16),Z3385,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1410,Z2058⟩,⟨⟨Z283,Z3008,Z283,Z283⟩,⟨(R Z988 u81 81),Z3542,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1556,Z2266⟩,⟨⟨Z386,Z3176,Z386,Z386⟩,⟨(R Z1119 u24 24),Z3682,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1736 u33 33),(R Z2433 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2681,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u109 Z654 109),Z3306,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u25 Z1290 25),Z3864,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1945 u40 40)⟩,⟨⟨Z190,Z2830,Z190,Z190⟩,⟨Z883,Z3430,Z883,Z883⟩,Z1433,Z2074⟩,⟨⟨Z299,Z3055,Z299,Z299⟩,⟨(R Z1014 u24 24),Z3582,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1576,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z475,Z3213,Z475,Z475⟩,⟨Z1163,Z3721,Z1163,Z1163⟩,Z1782,Z2478⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2725 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z715,Z3322,Z715,Z715⟩,⟨Z1341,Z3880,Z1341,Z1341⟩,Z1990⟩,⟨⟨(R u65 Z231 65),Z2876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z925,Z3489,Z925,Z925⟩,(R u25 Z1464 25),(R u41 Z2126 41)⟩,⟨⟨Z319,Z3088,Z319,Z319⟩,⟨Z1050,Z3619,Z1050,Z1050⟩,Z1598,(R u109 Z2363 109)⟩,⟨⟨Z532,Z3240,Z532,Z532⟩,⟨Z1187,Z3762,Z1187,Z1187⟩,Z1822,(R u49 Z2523 49)⟩⟩,⟨⟨⟨Z150,Z2752,Z150,Z150⟩,⟨Z764,Z3341,Z764,Z764⟩,⟨(R u89 Z1381 89),Z3907,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2011⟩,⟨⟨Z260,Z2965,Z260,Z260⟩,⟨Z954,Z3515,Z954,Z954⟩,Z1510,Z2231⟩,⟨⟨Z342,Z3133,Z342,Z342⟩,⟨(R Z1091 u81 81),Z3656,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1654 u94 94),Z2400⟩,⟨⟨Z575,Z3269,Z575,Z575⟩,⟨Z1232,Z3794,Z1232,Z1232⟩,Z1866,(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z617 u80 80),Z3294,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1252,Z3852,Z1252,Z1252⟩,(R u109 Z1912 109)⟩,⟨⟨Z177,Z2815,Z177,Z177⟩,⟨(R u16 Z788 16),Z3394,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1414,Z2062⟩,⟨⟨Z287,Z3018,Z287,Z287⟩,⟨Z993,Z3557,Z993,Z993⟩,Z1560,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z395,Z3180,Z395,Z395⟩,⟨Z1127,Z3688,Z1127,Z1127⟩,Z1754,(R u16 Z2442 16)⟩⟩,⟨⟨⟨Z87,(R u49 Z2688 49),Z87,Z87⟩,⟨Z671,Z3310,Z671,Z671⟩,⟨(R u25 Z1295 25),Z3868,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1949⟩,⟨⟨(R u1 Z200 1),Z2835,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z897,Z3446,Z897,Z897⟩,Z1437,Z2078⟩,⟨⟨Z304,Z3066,Z304,Z304⟩,⟨Z1023,Z3598,Z1023,Z1023⟩,Z1583,Z2341⟩,⟨⟨(R Z482 u9 9),Z3223,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1169 u24 24),Z3730,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1787 u33 33),(R Z2485 u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z3326,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u25 Z1352 25),Z3884,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1995⟩,⟨⟨(R u65 Z238 65),(R (R Z2889 u116 116) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z929,Z3496,Z929,Z929⟩,(R u89 Z1484 89),(R u41 Z2173 41)⟩,⟨⟨Z326,(R Z3100 u116 116),Z326,Z326⟩,⟨Z1058,Z3637,Z1058,Z1058⟩,Z1606,Z2370⟩,⟨⟨(R Z536 u9 9),Z3255,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1192,Z3767,Z1192,Z1192⟩,Z1832,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z154,Z2789,Z154,Z154⟩,⟨Z769,Z3351,Z769,Z769⟩,⟨Z1394,Z3911,Z1394,Z1394⟩,Z2017⟩,⟨⟨Z264,Z2983,Z264,Z264⟩,⟨(R Z960 u17 17),Z3524,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1514,Z2235⟩,⟨⟨Z346,(R u109 Z3141 109),Z346,Z346⟩,⟨Z1100,Z3663,Z1100,Z1100⟩,(R (R Z1658 u80 80) u94 94),(R Z2405 u45 45)⟩,⟨⟨(R u16 Z583 16),Z3273,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1236,Z3808,Z1236,Z1236⟩,(R Z1870 u116 116),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2643,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z641 u9 9) u45 45),Z3298,(R (R Z641 u9 9) u45 45),(R (R Z641 u9 9) u45 45)⟩,⟨(R u25 Z1261 25),Z3856,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1930⟩,⟨⟨Z181,Z2819,Z181,Z181⟩,⟨(R u16 Z792 16),Z3412,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1425,Z2066⟩,⟨⟨Z291,Z3032,Z291,Z291⟩,⟨Z1003,Z3566,Z1003,Z1003⟩,Z1567,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z402,Z3184,Z402,Z402⟩,⟨(R Z1144 u118 118),Z3703,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R (R Z1763 u97 97) u106 106),Z2463⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2698 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u16 Z685 16),Z3314,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1314,Z3872,Z1314,Z1314⟩,Z1972⟩,⟨⟨(R u1 Z211 1),(R Z2861 u40 40),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z902,Z3465,Z902,Z902⟩,Z1442,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z308,Z3073,Z308,Z308⟩,⟨(R Z1038 u116 116),Z3608,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1587,Z2345⟩,⟨⟨Z497,Z3228,Z497,Z497⟩,⟨(R Z1173 u24 24),Z3754,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1798,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2744,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u16 Z733 16),Z3330,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1366,Z3893,Z1366,Z1366⟩,(R Z2000 u40 40)⟩,⟨⟨Z249,Z2946,Z249,Z249⟩,⟨Z936,Z3503,Z936,Z936⟩,(R u89 Z1491 89),(R u41 Z2184 41)⟩,⟨⟨Z331,(R Z3104 u116 116),Z331,Z331⟩,⟨Z1071,Z3644,Z1071,Z1071⟩,(R u16 Z1618 16),Z2382⟩,⟨⟨Z546,Z3261,Z546,Z546⟩,⟨Z1197,Z3774,Z1197,Z1197⟩,(R Z1840 u40 40),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z158,Z2793,Z158,Z158⟩,⟨(R Z774 u80 80),Z3359,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1402,Z2022⟩,⟨⟨Z268,(R (R Z2993 u106 106) u121 121),Z268,Z268⟩,⟨Z969,Z3530,Z969,Z969⟩,Z1518,Z2239⟩,⟨⟨Z353,Z3163,Z353,Z353⟩,⟨Z1104,Z3670,Z1104,Z1104⟩,Z1725,(R u109 Z2412 109)⟩,⟨⟨Z594,Z3277,Z594,Z594⟩,⟨Z1240,Z3828,Z1240,Z1240⟩,Z1881,(R u113 Z2613 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700403 ok700403)

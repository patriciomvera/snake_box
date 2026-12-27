import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s650785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66527500738633) (lf 57349) (lf 57349)) (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 8781587041621250719886)) (node (node (lf 22541666230281) (lf 68727597867061) (lf 22541666230281) (lf 22541666230281)) (node (lf 86321998758028) (lf 3178857) (lf 86321998758028) (lf 86321998758028)) (lf 483355) (lf 14564384967)) (node (node (lf 81000833945388945089052676) (lf 8389566557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 127005875364007) (lf 140750441922736) (lf 14967070875)) (node (node (lf 1224988445433233416) (lf 3195157) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 61026049810471) (lf 1663051) (lf 1008928926708908190))) (node (node (node (lf 4630814725) (lf 1925323) (lf 4630814725) (lf 4630814725)) (node (lf 101715094462601) (lf 3424585) (lf 101715094462601) (lf 101715094462601)) (lf 12819292327) (lf 15101206729)) (node (node (lf 110512261111941) (lf 2023543) (lf 110512261111941) (lf 110512261111941)) (node (lf 105014032031895) (lf 3309943) (lf 105014032031895) (lf 105014032031895)) (lf 8389091357) (lf 53332287332425)) (node (node (lf 7527046280383705464964) (lf 1720439936224313406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 10920940888539839889416) (lf 125907571875973) (lf 51132995575837)) (node (node (lf 1220629) (lf 3293467) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 129206509461643) (lf 141302345474265))) (node (node (node (lf 2617319431) (lf 1135035764260307116) (lf 2617319431) (lf 2617319431)) (node (lf 50029859676187) (lf 3490127) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 5973385237)) (node (node (lf 1812062219) (lf 66528306077753) (lf 1812062219) (lf 1812062219)) (node (lf 24741763391493) (lf 3416479) (lf 24741763391493) (lf 24741763391493)) (lf 35738356244511) (lf 136903762043033)) (node (node (lf 43433863536651) (lf 3252619) (lf 43433863536651) (lf 43433863536651)) (lf 1400875) (lf 118211393167559) (lf 139103053652125)) (node (node (lf 99516071190661) (lf 3309863) (lf 99516071190661) (lf 99516071190661)) (lf 11879686313) (lf 13758980293) (lf 1876069))) (node (node (node (lf 11208417415) (lf 131407143362735) (lf 11208417415) (lf 11208417415)) (node (lf 981871590655615114) (lf 3408225) (lf 981871590655615114) (lf 981871590655615114)) (lf 106115288703129) (lf 14295802005)) (node (node (lf 7453250302387237781643) (lf 1153058410315055288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026919682362613892) (lf 1572928) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691372719) (lf 1794139)) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (lf 1053937981860438154) (lf 48933166948361) (lf 6510338079)) (node (node (lf 47830836371463) (lf 3506479) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 12322848423038629232654) (lf 7047274535)))) (node (node (node (node (lf 1106053) (lf 13282196222757368004648) (lf 1106053) (lf 1106053)) (node (lf 31337759301641) (lf 3522881) (lf 31337759301641) (lf 31337759301641)) (lf 7986421815) (lf 114912858317001)) (node (node (lf 79791760605869319544422404) (lf 13724936101521842143284) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 120956816359564) (lf 3457387) (lf 120956816359564) (lf 120956816359564)) (lf 12819325099) (lf 16577716439)) (node (node (lf 112709673787531) (lf 17249050869) (lf 112709673787531) (lf 112709673787531)) (lf 1035927981128999046) (lf 55530505183301) (lf 9224371956933029609626)) (node (node (lf 79724190736521) (lf 3326229) (lf 79724190736521) (lf 79724190736521)) (lf 61026049777679) (lf 58829979623499) (lf 1585320401457348696))) (node (node (node (lf 11074084997) (lf 2072811) (lf 11074084997) (lf 11074084997)) (node (lf 119307280490633) (lf 3260747) (lf 119307280490633) (lf 119307280490633)) (lf 16577388711) (lf 8265082710607389065360)) (node (node (lf 110512261243017) (lf 7986667575) (lf 110512261243017) (lf 110512261243017)) (node (lf 122608365592731) (lf 3449251) (lf 122608365592731) (lf 122608365592731)) (lf 4362444829) (lf 48933972287513)) (node (node (lf 1171471) (lf 17249050849) (lf 1171471) (lf 1171471)) (lf 92919941079177) (lf 1026937276696404100) (lf 123709890977949)) (node (node (lf 46730922074117) (lf 3522845) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959233624260750) (lf 1053962173398212746) (lf 1013431976714764496))) (node (node (node (lf 4764852231) (lf 61030076637231) (lf 4764852231) (lf 4764852231)) (node (lf 10404224882845128286218) (lf 3227987) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 35737953443865) (lf 7852433477)) (node (node (lf 5033517067) (lf 13872496543863466033208) (lf 5033517067) (lf 5033517067)) (node (lf 55528894275589) (lf 3408255) (lf 55528894275589) (lf 55528894275589)) (lf 4362592311) (lf 136903762026697)) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (lf 32438747488267) (lf 127007083520135) (lf 9298167940976811278492)) (node (node (lf 117108525670533) (lf 3457321) (lf 117108525670533) (lf 117108525670533)) (lf 12953460905) (lf 121510062301381) (lf 7852564549))) (node (node (node (lf 13745036271623) (lf 1958065) (lf 13745036271623) (lf 13745036271623)) (node (lf 15944730714125) (lf 3514795) (lf 15944730714125) (lf 15944730714125)) (lf 136901614280857) (lf 6376071255)) (node (node (lf 42332338626571) (lf 8389615707) (lf 42332338626571) (lf 42332338626571)) (node (lf 25841275035655) (lf 1835104) (lf 25841275035655) (lf 25841275035655)) (lf 105015642808479) (lf 6241869851)) (node (node (lf 113810124955783) (lf 3358987) (lf 113810124955783) (lf 113810124955783)) (lf 3020251173) (lf 12101532535098123534344) (lf 52232641437727)) (node (node (lf 10256777044239291965446) (lf 3227955) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 434197) (lf 131405666967755) (lf 7986798631)))) (node (node (node (node (lf 1089541) (lf 7449960523) (lf 1089541) (lf 1089541)) (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691307031) (lf 14027448521)) (node (node (lf 92919001325703) (lf 136905641205973) (lf 92919001325703) (lf 92919001325703)) (node (lf 34636696838159) (lf 3482023) (lf 34636696838159) (lf 34636696838159)) (lf 16845856939) (lf 9076798002144061472918)) (node (node (lf 95117487743109) (lf 8255365231) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 46734412128261) (lf 68725718605901)) (node (node (lf 114910844559503) (lf 3293463) (lf 114910844559503) (lf 114910844559503)) (lf 11142328850567594852366) (lf 50033081278475) (lf 193520556818520))) (node (node (node (lf 13221601413) (lf 2072805) (lf 13221601413) (lf 13221601413)) (node (lf 972861642219094152) (lf 3391821) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558569) (lf 185823505596500)) (node (node (lf 7379454317793297612932) (lf 136905775308983) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 122608365592719) (lf 3187075) (lf 122608365592719) (lf 122608365592719)) (lf 8389042221) (lf 66526963769369)) (node (node (lf 17043571204103) (lf 17249018049) (lf 17043571204103) (lf 17043571204103)) (lf 101716168319113) (lf 56630151028807) (lf 123709890928845)) (node (node (lf 10182836931263069331460) (lf 3490079) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11879702701) (lf 51132458688525) (lf 1153045214430691536))) (node (node (node (lf 79187223900077411688054791) (lf 7449731119) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (lf 94300641405253634983526424) (lf 14832836821)) (node (node (lf 11476770955) (lf 136905775554745) (lf 11476770955) (lf 11476770955)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (lf 34638576082975) (lf 123709622395033)) (node (node (lf 96216999387275) (lf 3391749) (lf 96216999387275) (lf 96216999387275)) (lf 10994736881380318601226) (lf 1035945575462789254) (lf 53332690034767)) (node (node (lf 1237015) (lf 3260715) (lf 1237015) (lf 1237015)) (lf 450613) (lf 14832738445) (lf 2007269))) (node (node (node (lf 40133852209159) (lf 2105553) (lf 40133852209159) (lf 40133852209159)) (node (lf 6241361947) (lf 3228003) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 6376054855)) (node (node (lf 24740152582149) (lf 139105067032763) (lf 24740152582149) (lf 24740152582149)) (lf 10847144912193109426215) (lf 4362592313) (lf 8255135771)) (node (node (lf 7600770206283894702214) (lf 3244303) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1351104630041640972) (lf 119310502109321) (lf 123710025195679)) (node (node (lf 100615582834823) (lf 3424567) (lf 100615582834823) (lf 100615582834823)) (lf 7852171285) (lf 131405532717255) (lf 16040911015)))) (node (node (node (node (lf 1409392645) (lf 7181262891) (lf 1409392645) (lf 1409392645)) (node (lf 10330573028832560971784) (lf 3293511) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12819308727) (lf 123709085556937)) (node (node (lf 92918464454789) (lf 1135043461982748884) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960982613777399830) (lf 3342709) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4362559517) (lf 53332287348761)) (node (node (lf 95118293049477) (lf 1720442135784570974) (lf 95118293049477) (lf 95118293049477)) (lf 31338833158153) (lf 125907840344261) (lf 68725987057741)) (node (node (lf 7674638247921714299016) (lf 3490073) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96218744414351) (lf 120410416455883) (lf 141302345490653))) (node (node (node (lf 7231862348606289805445) (lf 2072749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972878684850651272) (lf 3359055) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279136297) (lf 14631485652)) (node (node (lf 1006739467) (lf 2039929) (lf 1006739467) (lf 1006739467)) (node (lf 999903581552459918) (lf 3277179) (lf 999903581552459918) (lf 999903581552459918)) (lf 11658900736126495391772) (lf 136904298930391)) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (lf 792726454291169416) (lf 56630151012359) (lf 123709890863261)) (node (node (lf 10182981059645553156100) (lf 3309861) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 106114751783057) (lf 1495237412451287052) (lf 194620672491620))) (node (node (node (lf 13355786375) (lf 16040911055) (lf 13355786375) (lf 13355786375)) (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 14832804037)) (node (node (lf 13624270987) (lf 1153058410315284696) (lf 13624270987) (lf 13624270987)) (node (lf 125906229469349) (lf 1294366) (lf 125906229469349) (lf 125906229469349)) (lf 4228309023) (lf 8265118743802991411352)) (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (lf 102815948431499) (lf 40136939708425) (lf 6510338135)) (node (node (lf 30238247673863) (lf 3359023) (lf 30238247673863) (lf 30238247673863)) (lf 1499317) (lf 43435743043599) (lf 16443547813))) (node (node (node (lf 40133315338245) (lf 140753461969072) (lf 40133315338245) (lf 40133315338245)) (node (lf 86322065875085) (lf 3391845) (lf 86322065875085) (lf 86322065875085)) (lf 9150418326558640242840) (lf 5839052823)) (node (node (lf 42334217707533) (lf 2072701) (lf 42334217707533) (lf 42334217707533)) (lf 96218610196615) (lf 141300197695665) (lf 16846135515)) (node (node (lf 1187857) (lf 3457297) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 936859236700815496) (lf 122610245034143)) (node (node (lf 118209782210711) (lf 3178813) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 122609439662223) (lf 1108016365720617126))))) (node (node (node (node (node (lf 90117) (lf 66527500738601) (lf 90117) (lf 90117)) (node (lf 13745439023113) (lf 3440961) (lf 13745439023113) (lf 13745439023113)) (lf 4228325431) (lf 8781650092566125297806)) (node (node (lf 40133852274697) (lf 66528306045013) (lf 40133852274697) (lf 40133852274697)) (node (lf 990878240020267148) (lf 3211625) (lf 990878240020267148) (lf 990878240020267148)) (lf 1007675) (lf 16577667287)) (node (node (lf 81000834017453136196747268) (lf 1711436586065756252) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 127005338427527) (lf 140750441873584) (lf 16846119115)) (node (node (lf 149534722342924) (lf 3227925) (lf 149534722342924) (lf 149534722342924)) (lf 61026049810447) (lf 50033081294923) (lf 1008928926440472734))) (node (node (node (lf 78582687194285503361908741) (lf 1925291) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307280507017) (lf 3457353) (lf 119307280507017) (lf 119307280507017)) (lf 12819292311) (lf 123709085524113)) (node (node (lf 92919001391241) (lf 8121147495) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606218076311) (lf 3342711) (lf 122606218076311) (lf 122606218076311)) (lf 4362510381) (lf 66526963769429)) (node (node (lf 7527046286980976582794) (lf 17249050873) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 89464347826474012186542088) (lf 117111747289221) (lf 68725718491165)) (node (node (lf 15944596496389) (lf 3326235) (lf 15944596496389) (lf 15944596496389)) (lf 8781442908838841073806) (lf 1053962173398221003) (lf 141302345474257))) (node (node (node (lf 4764803079) (lf 1957999) (lf 4764803079) (lf 4764803079)) (node (lf 50029859659787) (lf 3539279) (lf 50029859659787) (lf 50029859659787)) (lf 31339638497305) (lf 6241820741)) (node (node (lf 5033287691) (lf 66528305946681) (lf 5033287691) (lf 5033287691)) (node (lf 55528357437477) (lf 3473789) (lf 55528357437477) (lf 55528357437477)) (lf 4362592315) (lf 123709622493385)) (node (node (lf 25840603750407) (lf 3260675) (lf 25840603750407) (lf 25840603750407)) (lf 32438747504683) (lf 127007486189767) (lf 9298167940976811344076)) (node (node (lf 117108257235077) (lf 3326247) (lf 117108257235077) (lf 117108257235077)) (lf 12953460909) (lf 112713566560397) (lf 7852597349))) (node (node (node (lf 13356032135) (lf 1076488969238724782) (lf 13356032135) (lf 13356032135)) (node (lf 981886983818403978) (lf 3440993) (lf 981886983818403978) (lf 981886983818403978)) (lf 136902151184565) (lf 16443416725)) (node (node (lf 1155085) (lf 1153058410180837560) (lf 1155085) (lf 1155085)) (node (lf 1026919682631049348) (lf 1638472) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691372703) (lf 6376104027)) (node (node (lf 113810124955787) (lf 3424519) (lf 113810124955787) (lf 113810124955787)) (lf 1053944578930204810) (lf 12101532535098123534404) (lf 6376087631)) (node (node (lf 47832447049751) (lf 3522863) (lf 47832447049751) (lf 47832447049751)) (lf 466997) (lf 12322920480632667160590) (lf 7986864231)))) (node (node (node (node (lf 1138821) (lf 13282128667113555558440) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 3547567) (lf 31337759285257) (lf 31337759285257)) (lf 4228309031) (lf 123709085573325)) (node (node (lf 84122371432583) (lf 139104933028069) (lf 84122371432583) (lf 84122371432583)) (node (lf 1302559) (lf 3506539) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 14967038103)) (node (node (lf 95118293049483) (lf 17249050845) (lf 95118293049483) (lf 95118293049483)) (lf 1035927981531652230) (lf 42336097181701) (lf 1810525)) (node (node (lf 114908697059469) (lf 3211543) (lf 114908697059469) (lf 114908697059469)) (lf 11142112669538808283150) (lf 50032947060747) (lf 1585320401457348696))) (node (node (node (lf 13221568645) (lf 1925325) (lf 13221568645) (lf 13221568645)) (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 16577388695) (lf 712789)) (node (node (lf 6198790635083801870468) (lf 13798705064517816729654) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105014031999119) (lf 3473785) (lf 105014031999119) (lf 105014031999119)) (lf 8389140525) (lf 66526426865689)) (node (node (lf 17043571204107) (lf 17249050817) (lf 17043571204107) (lf 17043571204107)) (lf 101716705222823) (lf 1026937276964839556) (lf 139103053766861)) (node (node (lf 46732801155093) (lf 3359007) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 1679437) (lf 1153045214564942040))) (node (node (node (lf 2617434119) (lf 7449927759) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 3277139) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 66524816023593) (lf 5704818709)) (node (node (lf 80396297311661228071944203) (lf 113643491687329514818043960) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10773132750418941878276) (lf 3441023) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 35738356146207) (lf 119311307448473)) (node (node (lf 81605370651179753903570950) (lf 3326211) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 58827026554891) (lf 127008023109831) (lf 9298154428528259072156)) (node (node (lf 117110136348821) (lf 3506473) (lf 117110136348821) (lf 117110136348821)) (lf 11879653521) (lf 14027432077) (lf 7852564517))) (node (node (node (lf 22541129293831) (lf 17248936145) (lf 22541129293831) (lf 22541129293831)) (node (lf 1946378261) (lf 3539297) (lf 1946378261) (lf 1946378261)) (lf 106115288604825) (lf 5973401671)) (node (node (lf 42333143932939) (lf 8389615675) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628003282983) (lf 2031736) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299327662) (lf 6376087627)) (node (node (lf 113811198697607) (lf 3178765) (lf 113811198697607) (lf 113811198697607)) (lf 24741897609229) (lf 12101532535098123517960) (lf 6376054815)) (node (node (lf 87421443301511) (lf 3277107) (lf 87421443301511) (lf 87421443301511)) (lf 958517) (lf 114912858267791) (lf 6912794663)))) (node (node (node (node (lf 872488965) (lf 7449960491) (lf 872488965) (lf 872488965)) (node (lf 10330573011789929414664) (lf 3211591) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7986405415) (lf 114912858284177)) (node (node (lf 110511187370119) (lf 136905641074869) (lf 110511187370119) (lf 110511187370119)) (node (lf 52228882882575) (lf 3178869) (lf 52228882882575) (lf 52228882882575)) (lf 16845856923) (lf 1777753)) (node (node (lf 112709673787525) (lf 8255365183) (lf 112709673787525) (lf 112709673787525)) (lf 31338833174537) (lf 11953940565910847266820) (lf 51133398229021)) (node (node (lf 114908697043081) (lf 3326231) (lf 114908697043081) (lf 114908697043081)) (lf 11142328850567594819598) (lf 58829979607051) (lf 193520556802136))) (node (node (node (lf 11074183301) (lf 1876173) (lf 11074183301) (lf 11074183301)) (node (lf 972878684850667668) (lf 3440973) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953558553) (lf 1761493)) (node (node (lf 7379454317793767399558) (lf 136356019617974) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 855771350710796430) (lf 3195259) (lf 855771350710796430) (lf 855771350710796430)) (lf 8389042205) (lf 66526426767385)) (node (node (lf 25839664226311) (lf 17248821441) (lf 25839664226311) (lf 25839664226311)) (lf 101716705222793) (lf 43435608825863) (lf 139103322218709)) (node (node (lf 10182981046451145187332) (lf 3522847) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 106114751783081) (lf 51132458639373) (lf 843877))) (node (node (node (lf 9597689991) (lf 13503516619794991923246) (lf 9597689991) (lf 9597689991)) (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 14564368581)) (node (node (lf 13624254603) (lf 136905775325369) (lf 13624254603) (lf 13624254603)) (node (lf 95119098552453) (lf 1179664) (lf 95119098552453) (lf 95119098552453)) (lf 4228341807) (lf 136904298930329)) (node (node (lf 113809185431691) (lf 3416479) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 1035945575865442438) (lf 6510338139)) (node (node (lf 17044108140551) (lf 3309867) (lf 17044108140551) (lf 17044108140551)) (lf 483381) (lf 8117504253868195217548) (lf 1876165))) (node (node (node (lf 40134925950983) (lf 2105521) (lf 40134925950983) (lf 40134925950983)) (node (lf 1946329101) (lf 3260771) (lf 1946329101) (lf 1946329101)) (lf 7084382990303170461848) (lf 7986733143)) (node (node (lf 42332338626565) (lf 138555311341786) (lf 42332338626565) (lf 42332338626565)) (lf 10847144912192706764806) (lf 175926223028280) (lf 104576584825608357357895706)) (node (node (lf 7600842263877932630150) (lf 3375377) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11611234469) (lf 119311039013001) (lf 123710025162959)) (node (node (lf 118207768879239) (lf 3473719) (lf 118207768879239) (lf 118207768879239)) (lf 12416622757) (lf 113813078204559) (lf 16577781959)))) (node (node (node (node (lf 4630618117) (lf 13355992209000575352874) (lf 4630618117) (lf 4630618117)) (node (lf 84122774184073) (lf 3342663) (lf 84122774184073) (lf 84122774184073)) (lf 12416639143) (lf 14027432137)) (node (node (lf 110510650499205) (lf 1135043461982748852) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960982613777399822) (lf 3211639) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8389140539) (lf 66526426882121)) (node (node (lf 112710479093893) (lf 1720442135784570942) (lf 112710479093893) (lf 112710479093893)) (lf 57727112224777) (lf 112713432342661) (lf 53332555702301)) (node (node (lf 936845489248256140) (lf 3522841) (lf 936845489248256140) (lf 936845489248256140)) (lf 131404458746023) (lf 113813212455051) (lf 123710025179345))) (node (node (node (lf 1105927) (lf 1679533) (lf 1105927) (lf 1105927)) (node (lf 1269787) (lf 3408207) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 1744981)) (node (node (lf 1812045835) (lf 66528440393833) (lf 1812045835) (lf 1812045835)) (node (lf 999903581552427150) (lf 3309947) (lf 999903581552427150) (lf 999903581552427150)) (lf 11658900732827557789724) (lf 123709622509721)) (node (node (lf 43433863553039) (lf 3195139) (lf 43433863553039) (lf 43433863553039)) (lf 828755251310133384) (lf 12027736550504854519879) (lf 139103322218653)) (node (node (lf 86321931657349) (lf 3211559) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 1495245658989871116) (lf 1892581))) (node (node (node (lf 10134610055) (lf 16040911023) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776331) (lf 3391835) (lf 102815008776331) (lf 102815008776331)) (lf 136901614297257) (lf 16443482325)) (node (node (lf 11476885643) (lf 1153058410315284664) (lf 11476885643) (lf 11476885643)) (node (lf 125905424130181) (lf 1376296) (lf 125905424130181) (lf 125905424130181)) (lf 4228243487) (lf 9150593986187843240088)) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (lf 102816082649227) (lf 57730333745223) (lf 53332690001951)) (node (node (lf 47830433718279) (lf 3408175) (lf 47830433718279) (lf 47830433718279)) (lf 1532085) (lf 61028197556239) (lf 15369543845))) (node (node (node (lf 22541666164741) (lf 2007157) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230805) (lf 3457381) (lf 121506572230805) (lf 121506572230805)) (lf 1531963) (lf 7986667543)) (node (node (lf 42333143932933) (lf 68727732084829) (lf 42333143932933) (lf 42333143932933)) (lf 127005338443943) (lf 106115624272048) (lf 14832853147)) (node (node (lf 9346855575561) (lf 3490065) (lf 9346855575561) (lf 9346855575561)) (lf 11611185293) (lf 972888033719779464) (lf 122609976598687)) (node (node (lf 963870386419859607) (lf 3244349) (lf 963870386419859607) (lf 963870386419859607)) (lf 16443154597) (lf 131405532684431) (lf 66527500755017))))) (node (node (node (node (node (lf 90119) (lf 57731139051561) (lf 90119) (lf 90119)) (node (lf 31337759301653) (lf 3473729) (lf 31337759301653) (lf 31337759301653)) (lf 3825655847) (lf 8781650092566125265038)) (node (node (lf 40134926016521) (lf 13724936103172250435636) (lf 40134926016521) (lf 40134926016521)) (node (lf 120956816408724) (lf 3359083) (lf 120956816408724) (lf 120956816408724)) (lf 3959775259) (lf 14564384919)) (node (node (lf 86321394720907) (lf 16980599029) (lf 86321394720907) (lf 86321394720907)) (lf 819750800968704134) (lf 1613893) (lf 14698504347)) (node (node (lf 149534722342920) (lf 3277077) (lf 149534722342920) (lf 149534722342920)) (lf 34637770711055) (lf 58829174317131) (lf 1004422578034032798))) (node (node (node (lf 9463472261) (lf 16040943819) (lf 9463472261) (lf 9463472261)) (node (lf 119309428007063) (lf 3539273) (lf 119309428007063) (lf 119309428007063)) (lf 16577454263) (lf 14027399313)) (node (node (lf 110511187435657) (lf 8121147479) (lf 110511187435657) (lf 110511187435657)) (node (lf 105014032031887) (lf 3408249) (lf 105014032031887) (lf 105014032031887)) (lf 4362510365) (lf 53332287332377)) (node (node (lf 7527046286980775231620) (lf 141304224751841) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 10920940896786378440712) (lf 1026937276964864197) (lf 123709890977997)) (node (node (lf 29139004497941) (lf 3391773) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651726) (lf 1053955576194228362) (lf 141302345441489))) (node (node (node (lf 1543626759) (lf 7449960527) (lf 1543626759) (lf 1543626759)) (node (lf 50031738740763) (lf 3162451) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 7852499029)) (node (node (lf 2885902347) (lf 13872496543863466164312) (lf 2885902347) (lf 2885902347)) (node (lf 29139809902597) (lf 3359103) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211759) (lf 136904298930389)) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (lf 25841543503883) (lf 113812943986823) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (lf 11879686289) (lf 14832738507) (lf 7047258181))) (node (node (node (lf 7305658333200028598407) (lf 2105583) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 981886983952621706) (lf 3473761) (lf 981886983952621706) (lf 981886983952621706)) (lf 101716973658265) (lf 9003002018649834291348)) (node (node (lf 15944059559947) (lf 2056315) (lf 15944059559947) (lf 15944059559947)) (node (lf 1368103) (lf 1671244) (lf 1368103) (lf 1368103)) (lf 106115691307167) (lf 6241869899)) (node (node (lf 113811198697611) (lf 3490055) (lf 113811198697611) (lf 113811198697611)) (lf 1053944579064422538) (lf 12101460469257547055112) (lf 6376087583)) (node (node (lf 10256777044239291973655) (lf 3162419) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 3825639445) (lf 12322920488879339945998) (lf 7449927719)))) (node (node (node (node (lf 1138823) (lf 1925227) (lf 1138823) (lf 1138823)) (node (lf 48929945329673) (lf 3178821) (lf 48929945329673) (lf 48929945329673)) (lf 4228309015) (lf 14027448525)) (node (node (lf 92918464454791) (lf 139104933028053) (lf 92918464454791) (lf 92918464454791)) (node (lf 17044242358287) (lf 3211631) (lf 17044242358287) (lf 17044242358287)) (lf 16845889723) (lf 14430036119)) (node (node (lf 112710479093899) (lf 16980549853) (lf 112710479093899) (lf 112710479093899)) (lf 1384489) (lf 46734143692805) (lf 53332555817037)) (node (node (lf 97316511015049) (lf 3227927) (lf 97316511015049) (lf 97316511015049)) (lf 11142328850567594852390) (lf 58829040082955) (lf 1585320401457348696))) (node (node (node (lf 10000375941) (lf 1925293) (lf 10000375941) (lf 10000375941)) (node (lf 119309428007049) (lf 3342667) (lf 119309428007049) (lf 119309428007049)) (lf 9076653869361651826838) (lf 745557)) (node (node (lf 7379382255801213173892) (lf 136905775440087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606218043535) (lf 3506553) (lf 122606218043535) (lf 122606218043535)) (lf 8389140509) (lf 66526963769417)) (node (node (lf 25839664226315) (lf 141304224555201) (lf 25839664226315) (lf 25839664226315)) (lf 101716168335497) (lf 1630279) (lf 121510733389981)) (node (node (lf 46731190509573) (lf 3440927) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783085) (lf 51132458688581) (lf 1153045214564942032))) (node (node (node (lf 4764917767) (lf 7449927727) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426501148682) (lf 3293523) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524816023577) (lf 7852433429)) (node (node (lf 9597722763) (lf 13872496543862660726840) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599102173188) (lf 3473791) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4362592303) (lf 136903762026649)) (node (node (lf 81605370723245044522893318) (lf 3350935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 10994520702001000833034) (lf 127007486173319) (lf 9298167940976408625308)) (node (node (lf 954862087250813060) (lf 3522857) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953460881) (lf 14832738501) (lf 6778560549))) (node (node (node (lf 40133315338247) (lf 17248936113) (lf 40133315338247) (lf 40133315338247)) (node (lf 51129237069845) (lf 3162467) (lf 51129237069845) (lf 51129237069845)) (lf 136902151184553) (lf 7986683991)) (node (node (lf 42334217674763) (lf 8255266907) (lf 42334217674763) (lf 42334217674763)) (node (lf 56627600613383) (lf 2064508) (lf 56627600613383) (lf 56627600613383)) (lf 860289795624386718) (lf 8255135819)) (node (node (lf 113811198828687) (lf 3244301) (lf 113811198828687) (lf 113811198828687)) (lf 3020251149) (lf 110514274869385) (lf 6375989279)) (node (node (lf 100615985504407) (lf 3309875) (lf 100615985504407) (lf 100615985504407)) (lf 3557072917) (lf 131405666967695) (lf 16577847527)))) (node (node (node (node (lf 1409359877) (lf 8255266891) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560988180) (lf 3227975) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7986405399) (lf 15101206735)) (node (node (lf 110512261111943) (lf 139104664461493) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551816850382935736334) (lf 3277173) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1126004372998013082) (lf 53332287348809)) (node (node (lf 95118293082253) (lf 7986733119) (lf 95118293082253) (lf 95118293082253)) (lf 57728185999399) (lf 11953940565911115702276) (lf 53332555767885)) (node (node (lf 792713258540826760) (lf 3424537) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524510351) (lf 12175328519691929477130) (lf 123710025212121))) (node (node (node (lf 13221666949) (lf 1876141) (lf 13221666949) (lf 13221666949)) (node (lf 7969822186296669536392) (lf 3457357) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 1794261)) (node (node (lf 7379454317793767399556) (lf 136356019486902) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 999886538786652302) (lf 3219847) (lf 999886538786652302) (lf 999886538786652302)) (lf 8388976669) (lf 103972048106303450790821912)) (node (node (lf 43431850270727) (lf 1157563659344150720) (lf 43431850270727) (lf 43431850270727)) (lf 6789194545579406164104) (lf 56629748359175) (lf 123709890928797)) (node (node (lf 10182981059645553180693) (lf 3178789) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 97318524493969) (lf 1495245658989871172) (lf 876645))) (node (node (node (lf 10134560903) (lf 16040943823) (lf 10134560903) (lf 10134560903)) (node (lf 102814874558603) (lf 3473751) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719513) (lf 16443449557)) (node (node (lf 10403045515) (lf 136905641107641) (lf 10403045515) (lf 10403045515)) (node (lf 125905692598437) (lf 1245208) (lf 125905692598437) (lf 125905692598437)) (lf 34638307647519) (lf 136903761928345)) (node (node (lf 87420906365063) (lf 3424517) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 1646665) (lf 53332690034719)) (node (node (lf 30238650343447) (lf 3391789) (lf 30238650343447) (lf 30238650343447)) (lf 483383) (lf 1695823) (lf 1876133))) (node (node (node (lf 13745036271621) (lf 1712305) (lf 13745036271621) (lf 13745036271621)) (node (lf 6241361941) (lf 3309923) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594024) (lf 6376054807)) (node (node (lf 24740957921293) (lf 138555311341754) (lf 24740957921293) (lf 24740957921293)) (lf 10847144912193109417990) (lf 106115691389105) (lf 14967087323)) (node (node (lf 7600842271574581174410) (lf 3408145) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11611234445) (lf 972891882211819716) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3178809) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 131405532717199) (lf 16577781927)))) (node (node (node (node (lf 2483200005) (lf 1958123) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462613) (lf 3375433) (lf 101715094462613) (lf 101715094462613)) (lf 12416639127) (lf 15101206733)) (node (node (lf 92919001325701) (lf 1117027413064843444) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960982613777367054) (lf 3252619) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3959791645) (lf 48934106505241)) (node (node (lf 112711552966797) (lf 1720442135784439870) (lf 112711552966797) (lf 112711552966797)) (lf 10920724715757726105608) (lf 125908377215173) (lf 68725987057693)) (node (node (lf 936845489248256136) (lf 3244315) (lf 936845489248256136) (lf 936845489248256136)) (lf 131403384938639) (lf 129207314800843) (lf 141302345490649))) (node (node (node (lf 1006706695) (lf 16980418733) (lf 1006706695) (lf 1006706695)) (node (lf 17044376608779) (lf 3440975) (lf 17044376608779) (lf 17044376608779)) (lf 35737953542185) (lf 6241853525)) (node (node (lf 2885787659) (lf 66528440295481) (lf 2885787659) (lf 2885787659)) (node (lf 1351717) (lf 3342715) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 136903762043081)) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (lf 828759099802173576) (lf 12027736550504451858438) (lf 121510330736797)) (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (lf 11879702673) (lf 12249052438445024641036) (lf 1925351))) (node (node (node (lf 11208351879) (lf 16040714415) (lf 11208351879) (lf 11208351879)) (node (lf 120407194820747) (lf 3318163) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297241) (lf 14832803989)) (node (node (lf 13624369291) (lf 9445854497302812229816) (lf 13624369291) (lf 13624369291)) (node (lf 1026919682631073957) (lf 1409068) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691405487) (lf 9150562459341049888920)) (node (node (lf 113810124972175) (lf 3547567) (lf 113810124972175) (lf 113810124972175)) (lf 129205167055019) (lf 48933166964745) (lf 6510338127)) (node (node (lf 47832447000599) (lf 3440943) (lf 47832447000599) (lf 47832447000599)) (lf 1532087) (lf 52232104501263) (lf 1892455))) (node (node (node (lf 40133852209157) (lf 68727597867109) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572230797) (lf 3506533) (lf 121506572230797) (lf 121506572230797)) (lf 516155) (lf 103367511432038939215052822)) (node (node (lf 42334217674757) (lf 8389615733) (lf 42334217674757) (lf 42334217674757)) (lf 127005875314855) (lf 1153027620231119024) (lf 14967070923)) (node (node (lf 1224988445433233416) (lf 3522833) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 792728653582860428) (lf 972891882211819656) (lf 1008928926708973774)) (node (node (lf 963870386017198214) (lf 3350935) (lf 963870386017198214) (lf 963870386017198214)) (lf 16443154581) (lf 8781650092566125297862) (lf 66527500754985))))) (node (node (node (node (node (lf 141837671120900) (lf 66527500509225) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346069) (lf 3506497) (lf 48929945346069) (lf 48929945346069)) (lf 3825655831) (lf 8781650092016033906830)) (node (node (lf 40134926082057) (lf 13724918087123332661300) (lf 40134926082057) (lf 40134926082057)) (node (lf 120956816408716) (lf 3391851) (lf 120956816408716) (lf 120956816408716)) (lf 8254873627) (lf 14967038151)) (node (node (lf 95117487743115) (lf 16980599005) (lf 95117487743115) (lf 95117487743115)) (lf 1035927981531660455) (lf 46734412161093) (lf 16846119067)) (node (node (lf 149534722326536) (lf 3293461) (lf 149534722326536) (lf 149534722326536)) (lf 61027123585063) (lf 43435877294091) (lf 1843297))) (node (node (node (lf 10000343173) (lf 16846250155) (lf 10000343173) (lf 10000343173)) (node (lf 101715094446217) (lf 3244363) (lf 101715094446217) (lf 101715094446217)) (lf 12282290327) (lf 15101206673)) (node (node (lf 110512261177481) (lf 8121147447) (lf 110512261177481) (lf 110512261177481)) (node (lf 122606218076303) (lf 3424633) (lf 122606218076303) (lf 122606218076303)) (lf 8389140533) (lf 66526426865737)) (node (node (lf 7527046286980976582788) (lf 141304224751809) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 10920940896786378424328) (lf 1026932878649892996) (lf 139103322218715)) (node (node (lf 46731190542357) (lf 3473693) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 1053962173263995018) (lf 9445746397716005191888))) (node (node (node (lf 2617368583) (lf 7449960495) (lf 2617368583) (lf 2617368583)) (node (lf 50031738707979) (lf 3195219) (lf 50031738707979) (lf 50031738707979)) (lf 66524279119897) (lf 6241820693)) (node (node (lf 5033385995) (lf 13872496543863466164280) (lf 5033385995) (lf 5033385995)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 123709622493337)) (node (node (lf 43433863536647) (lf 3293443) (lf 43433863536647) (lf 43433863536647)) (lf 58827026571307) (lf 127008023060679) (lf 9298167940976811344028)) (node (node (lf 99516339626117) (lf 3424553) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 13758980237) (lf 7047258149))) (node (node (node (lf 1122313) (lf 1958097) (lf 1122313) (lf 1122313)) (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 1761367)) (node (node (lf 24740152582155) (lf 8389615723) (lf 24740152582155) (lf 24740152582155)) (node (lf 30239724216359) (lf 1687630) (lf 30239724216359) (lf 30239724216359)) (lf 105015911243935) (lf 8255152219)) (node (node (lf 96217938911367) (lf 3178761) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 12101532526851584983048) (lf 6376054863)) (node (node (lf 10256777044238889312262) (lf 3195187) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 434213) (lf 12322920488879339913230) (lf 7986798663)))) (node (node (node (node (lf 9262121092) (lf 8255299691) (lf 9262121092) (lf 9262121092)) (node (lf 48932092846101) (lf 3260741) (lf 48932092846101) (lf 48932092846101)) (lf 7986470967) (lf 123709085573321)) (node (node (lf 110510650499207) (lf 139104933028021) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915351) (lf 3285391) (lf 52228882915351) (lf 52228882915351)) (lf 12550758555) (lf 16577650839)) (node (node (lf 86321394720901) (lf 1153060609606975708) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 55531042086981) (lf 68725987057755)) (node (node (lf 114908697059465) (lf 3277079) (lf 114908697059465) (lf 114908697059465)) (lf 11142328842320922066958) (lf 58829979639883) (lf 193520556818524))) (node (node (node (lf 11074117765) (lf 16980467885) (lf 11074117765) (lf 11074117765)) (node (lf 828746454143238280) (lf 3375437) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 745559)) (node (node (lf 7379454313395251101828) (lf 136905775440055) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365592727) (lf 3539321) (lf 122608365592727) (lf 122608365592727)) (lf 3557138461) (lf 53332287234073)) (node (node (lf 43431850270731) (lf 17249018081) (lf 43431850270731) (lf 43431850270731)) (lf 97318121808009) (lf 47834058006599) (lf 139103053766813)) (node (node (lf 46732801122309) (lf 3473695) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526737) (lf 42336231399437) (lf 1153045214564909264))) (node (node (node (lf 4765048839) (lf 61029808201775) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3342675) (lf 87421711769739) (lf 87421711769739)) (lf 66524279021593) (lf 102762974726248130400518164)) (node (node (lf 10403029131) (lf 13872496542763149099064) (lf 10403029131) (lf 10403029131)) (node (lf 10773348927599370608644) (lf 3506559) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4362592287) (lf 136904298930377)) (node (node (lf 87420906365067) (lf 3375365) (lf 87420906365067) (lf 87420906365067)) (lf 10994736881380184383498) (lf 963883583378350214) (lf 1826911)) (node (node (lf 954862087519248516) (lf 3244331) (lf 954862087519248516) (lf 954862087519248516)) (lf 7084346957107568115856) (lf 13758931085) (lf 13134604255219358924836))) (node (node (node (lf 22541666164743) (lf 16040730801) (lf 22541666164743) (lf 22541666164743)) (node (lf 1946378253) (lf 3195235) (lf 1946378253) (lf 1946378253)) (lf 136902151184537) (lf 5973401623)) (node (node (lf 15944059559941) (lf 13946297033705294348346) (lf 15944059559941) (lf 15944059559941)) (lf 30239724199943) (lf 1581121) (lf 6107521051)) (node (node (lf 6420178585566483398790) (lf 3211535) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3020201997) (lf 119310502125705) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3326259) (lf 118208171548823) (lf 118208171548823)) (lf 7852171301) (lf 122609439695047) (lf 16040911047)))) (node (node (node (node (lf 4630585349) (lf 8255266859) (lf 4630585349) (lf 4630585349)) (node (lf 10330573028832560988168) (lf 3260743) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 93696104730989123407757334) (lf 14027448465)) (node (node (lf 84122371432581) (lf 139104664330421) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960965571011592206) (lf 3309941) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4362559533) (lf 66526963769431)) (node (node (lf 112710479126669) (lf 7449862207) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241161) (lf 117111747322053) (lf 68725987057749)) (node (node (lf 936828446616682632) (lf 3473689) (lf 936828446616682632) (lf 936828446616682632)) (lf 131404458762415) (lf 12175328519692063694858) (lf 123710025212113))) (node (node (node (lf 13221798021) (lf 2072781) (lf 13221798021) (lf 13221798021)) (node (lf 972878684850667656) (lf 3539277) (lf 972878684850667656) (lf 972878684850667656)) (lf 31339772715033) (lf 1794263)) (node (node (lf 1138699) (lf 135805122822326) (lf 1138699) (lf 1138699)) (node (lf 999903581552459926) (lf 3244411) (lf 999903581552459926) (lf 999903581552459926)) (lf 11658630516849915559964) (lf 123709622509769)) (node (node (lf 25840603766799) (lf 3162371) (lf 25840603766799) (lf 25840603766799)) (lf 828759099802173604) (lf 47834057990151) (lf 139103322218701)) (node (node (lf 10182981059645284720644) (lf 3260709) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 11879702697) (lf 12249052438445024641036) (lf 876647))) (node (node (node (lf 11208302727) (lf 16040943791) (lf 11208302727) (lf 11208302727)) (node (lf 120407060603019) (lf 3211609) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184567) (lf 14564368533)) (node (node (lf 11476787339) (lf 141303956054201) (lf 11476787339) (lf 11476787339)) (node (lf 99517145063557) (lf 1277980) (lf 99517145063557) (lf 99517145063557)) (lf 4228309039) (lf 9150593986187843240136)) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (lf 129204361732267) (lf 57729259987013) (lf 53332690001999)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (lf 168229171806260) (lf 61028197556295) (lf 16443547845))) (node (node (node (lf 22541129293829) (lf 17248690353) (lf 22541129293829) (lf 22541129293829)) (node (lf 10478164980977407000588) (lf 3342691) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9150449853405433594008) (lf 7986667591)) (node (node (lf 42333143965709) (lf 138004414546106) (lf 42333143965709) (lf 42333143965709)) (lf 100617059377319) (lf 141300197744825) (lf 14832853195)) (node (node (lf 7600842271574514024582) (lf 3440913) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686309) (lf 7969930299079227113608) (lf 123710025097375)) (node (node (lf 100615985488007) (lf 3211577) (lf 100615985488007) (lf 100615985488007)) (lf 16443187381) (lf 131406606491847) (lf 15503777959)))) (node (node (node (node (lf 4630683653) (lf 2056427) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507029) (lf 3408201) (lf 119307280507029) (lf 119307280507029)) (lf 16577405111) (lf 14027432081)) (node (node (lf 110511187370117) (lf 1135041811574325428) (lf 110511187370117) (lf 110511187370117)) (node (lf 87421577519247) (lf 3277175) (lf 87421577519247) (lf 87421577519247)) (lf 8389091373) (lf 66526426882073)) (node (node (lf 7526974222789667537028) (lf 1720442135247568958) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 10920940896786378440740) (lf 117111478853765) (lf 68725718556749)) (node (node (lf 936845489248239752) (lf 3277083) (lf 936845489248239752) (lf 936845489248239752)) (lf 7010555477762724118670) (lf 120410416439435) (lf 123709890961617))) (node (node (node (lf 1543577607) (lf 16980222125) (lf 1543577607) (lf 1543577607)) (node (lf 32437673631771) (lf 3457359) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 5973385285)) (node (node (lf 5033271307) (lf 66528440164409) (lf 5033271307) (lf 5033271307)) (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 119311441666201)) (node (node (lf 43432789794827) (lf 3227907) (lf 43432789794827) (lf 43432789794827)) (lf 828759099802157192) (lf 12027736550504854511622) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3260711) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 1495245658989821964) (lf 15705358564))) (node (node (node (lf 13355835527) (lf 131407411798191) (lf 13355835527) (lf 13355835527)) (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703145) (lf 16443416773)) (node (node (lf 13624500363) (lf 1121531563521802424) (lf 13624500363) (lf 13624500363)) (node (lf 1026915284316102788) (lf 1425454) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691405471) (lf 9150593986187708924056)) (node (node (lf 113811198713999) (lf 3358983) (lf 113811198713999) (lf 113811198713999)) (lf 1053944579064430763) (lf 57729259986953) (lf 53332689936415)) (node (node (lf 30238650327047) (lf 3457327) (lf 30238650327047) (lf 30238650327047)) (lf 12483739828) (lf 12322920488879339946054) (lf 7047274567))) (node (node (node (lf 40134925950981) (lf 68727597867093) (lf 40134925950981) (lf 40134925950981)) (node (lf 121506572181645) (lf 3539301) (lf 121506572181645) (lf 121506572181645)) (lf 483371) (lf 14967054551)) (node (node (lf 42334217805837) (lf 8389615709) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774343) (lf 140750441922744) (lf 16846151899)) (node (node (lf 1224988445433233416) (lf 3178773) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1433647) (lf 972891882211803272) (lf 1008928926708973726)) (node (node (lf 963870386419851398) (lf 3375425) (lf 963870386419851398) (lf 963870386419851398)) (lf 1098979476296204436) (lf 8191291231262545068174) (lf 57731273269289))))))
set_option maxRecDepth 524288 in
private def p650785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a46ec761099e1e34080cb070531028e5698ad715aa2b840fc828b0342038c0518bf115aa10bc0d0810116a2194460a842b046504061f280190362260c4a0896d12fe24e44f28ad315aa10bc0d085c90d8208cc11c8b4f03e61a3c04b83d702022372051cae1085e2bac225822f15b6028c11c86510d0a18e45f8c6fb05012d4631c86c103ea08ca080c00f08f602dc1ef8101111e16ac5b94b4981162d422e4cc1116e110b66068ad483f32b4c56b8ad90e1610bc5748ae10342038c140824f0df6304c5758c0f15aa11241078adb16fa17245a4873f0c7207e4458879314be25844ec8bf10252056c0ae82a515be2b9c21684cd10a23026172839297e3038c1e5819496932b4c56b824f034210bc37d8c1315d6303c56a844915b62df4107870b15d2038c5768c090c7207e44588b490252056c0ae82a515be2b9c21684cd0eba2144172878d14be25844ec8392969306541df84ab15b91726140824f04a21bec1ef8c070c722fc42e448e182aa003a2e4c63907be2df45708aed0e8617240ca83b511c213ac33f86850575238660e868911c117265be8155001e0b5c01c85c9169130760ca83b509d60aec34788e096fb02345be4c1b924230665ad8a5e982f0d040704c158ca22382609c42f089a112c56a8adb045e028c0f782391823194431c4c0f981a18e43288233047207ac5a84c0d8d8207bc1194c0b8336067c0a78b50981310bc603c6510cb6238a419c82b106530160c2839116fe25ca601cadf175b2eb443c4c01905a1efa5e3c6470dd22f1c3184bff955a2666534899897fb29744d04bfb90762b725fcc13903092fde3108ae297eb2b1c4d54bf3825205240cd83bd15bd2fc64478b9e97df25844b94bed8e822b9407c8bb897d72a6c4554bc584962f143184be995b60bdc56f4be78f16297c531896112ae26ac4ca8bd097cb0eec1e48adf15b60ba418e4bab905a2eaa5f1c2e907152f8649f800697bf25645eec97903092f6e1c887e58fca0e2a5ecc56b0aca1f7c29f4bd7800e2f561258bc3978624fa5e9c85510b21efa5cdcb9b0f21268e4a689a297a3075414e8403042d2f3e4ce824a897727e425d4bcd953a29225e5c1db042d06ce0d9875b0f1d2f2651c8ac714392f1e3748647148a292449c894112fe26745e346258d5e1ac45718aeb0c4a029c4918b03162d20ce41987be978f092c1e981b892b7256c50384f2974b2e941258bc594922f0e54e899c978310bc226844915d62b6c49180a707962c5a5dfcb6f09e52ef63c78b6d96da13ca5ddc62515c52ee641c8adc976f24345cf464d93ca0f5a1f8c3f10c9a06e44bf893913ca29141eb82450c612ed64c28bb39622001a4d8c95b13612ec626381df053906ce3c9878f0c821d540d98baf8c6225fc5588a44975b216c42b8bab906a1efa20ec231083a08e25d4cab113c92e9e42d88570f7d02a60548ada974b1a64352863097472d9c0c24ba18d1e1a2415b4b9f91b61a0c4714b9d8f262e6e0c28b9994ca2e5e548897896cf2d9c4bc4b958e9e1e3a5c9c95d14112e464cb8b8f952227225c6c8e115d52e2e49c8a450c6109a60d080e304d22e2656b823b05012e1e46c8aea970b238c5754b8392c22b1448f4b8194be2dfe56389d896fb02640074b7b94121e3c5bcc95d14d52dde12583d7133a2a744f44b7594c21e3a5b9c6330c6e1d0a5b8c233047201540ff4b6f940e256c533879296db281c5b5ca6914cd2da6378824a96cf2a445024b6594062d8e554899496c30c945afc95d13992d7645888e096b72b1c56241ab91d61bc4125899d128227a452483d7035618c25acc6bb04652d5e5608abe8137026c5714b558dea19445a9c67f0c712d4604b800e845f10bc2258b4d045d1f8e48e891f0fc622aa5a7c42f086208e45a6c0a315b52d2e25e84cf15b2056c15d4b49813212b42558ad715ba043c1df819e88e70f6c1ee8472968f140428184df09c6118c1ef4b45968a1ebc3d6872716712d163b8877516722d0c3d8420786fa2b72101c203040e15aa5a1c7330e4e18e241ec83d15b92cde2548b37059e279455889b4968307440d08203167f08bc56a4b398d722ce259ec1a3034e2c4a59dc50b0a0e2c4e0038b130c612ce63628638966f129424c83d6966b055c0a8800e8f6f04a40af829b0eda2b9a149c3d713ce27a449e89411376273c3db838d07220bcc14987e912411ede1a787b7102e0bcc48f829307252cce59385790ca614aa598c0670102020c56d8ae3078221e4416883510762c9c3df87ef0fe215e419c8653006e14aa597c83110521efa596c87d119d2cae2bf857d0a32146c3df8549001d2ca613b87210e2618c2593c81d0afe15f43e98b258fde1efa591ca6116432b045184b1f85860dc258ec6170f161d7c573483795da20dc5724b1b94ea1ee258cc7250c711f963f282f2962f2c3c43c4b15800e25244a34b1394962c465478942961f207419f833d0faa1fc43df4b0d88a6117c1ef4b0b95822692584c791160f26ac5638a5e960b238c470888f115e0f7a581c46708b60f7a580c6b70d8618e257fc83315c92bf630d861115ca161c5734afb8d9e1b4c5718ad5010e0862322c64511112be633183fd11392bde17e82d107bd0bee56d82fb15bd0cee19d8ada95eb150428e863895e703642d44af18bfa181406c85a695df15ac2b180430a7d) (ReplayFast.packedGroup 6 0x2c31a8ccf160218846658cd101560f042b685750a860df416a8c008adb14742b68bd30c01334631086351602037406a887b037e1ec4332856d10ca1802667c00d001621ec05680af0d8e06fc11983c10cca109c29382d5066d333631383c50335332e127887b0c6a18cc3c28ccd0cca332c3d44ccd801a002c0df87a90c42189c0564ccb80161884664c8350a4d31ae4a28c6a964b21e44168b24998f305414d40b580b215d2059c0b5001202ca43dc87b0cc60a22662c1e9198718c44c58cc1956a291a65fcc870bca32744228c2897f71ee45fd8006997b1d8c3b38630997704e43b68cac997324cc570844d19331334653489b8d6620042b5487b90f60094085800f00b2045432a865f1136326265bc3fb05c1226e44d80250216003c02b837b07820cda44dc0250216003c02c805707ee195441a882d11361efc49788d10ff2219c3d849c3929215944a3850b000d25364a689c2996b0f5c0f48cb393ce2ad44c54cb1923e248447388e9195f22944518c28995b05fc4b989611472179c2f28531195714bc6434ca986a60e7a653c95b030d326605a86210ae921ee012810b001e045456980e30cc61954033809101262b8c64983f7085e2b6c007803b10f6329c499892f15c22bac23a880708023262653c6550f561ec430a8663050a0fdc65386350c6609443c24ca787be117444dc839106a226a652c8e71035328e6118aaa9943179464fc18117de28e264ec8e90e221bca64dc3d7069e27a454e89ce9933061c4bb897912ae25644e38aa7140a0c9419388c709e61fa426684c307ce325e17a8c9587ae26ec55a89e6992708cc11c8055192300940074c8f885e112c2268adb15aa08e4646c091013a003a645c23315a932263bb87a8990f160c2c28c298c621ee46148a4a990b24bc46c4c8397f23206267895b92b625ea63fc7eb0fc215a263ec2e709ae0e4a63dc71f0b7d31e61a184d3072131de1a2839098eb254c51885ba98e7160c2c38b3b0b7d31c62df8b2112e931be281850109be2c3254aca731112251454a4c6d92e625dc4b089571472271c51083270ad215ac16185310a6614bc59d86310b0e04bc52585e5128a2114635ca730f71317e1dd83c907862b7c56d8add0276214440380f9030225cc4bb896112ae28e451085e70bca317c2b54c6994e21ee2633c77715cd319629785e698c711841ef4c6189be094415b4c5f8a6614bc2c18587167531762968c5b85ca1fe262cc233004e06fc0e280af001a014c62a4c5789be13fa62ac26307be138c1594c538336067c0a78b7c98a31d84267829a989f024c04f800e989b25244c34c4b8a7e001c5098ab5127527be4f78631129a293a624c945188f27ac1eb496f800e053449d8ab512dd310628a81b91882283a622c49707ad310e60a8184988325144c24c3f826a14cc0c28565187b0bdc4bb4c3b82760612588cb1107ad30e656b81a1051130de5d781b891c3053c4704c3592ba26ca4a5c007129a252a619c5650ad21f1428a4c31927a284a617c4e907bd30b61eb8c2b8f7227ac614ca8f14e5309e43c883910622cbc3f887ed066e236c44782e29307260c4ec4c258a2a15aa611c9591445307605c84f105292c460038b1113d50e961d28ade982710ac0fe4c0d849e0a0a605c3b5107d2fee4a38a5d14e92ea6349879092d71b34446866492731b3444688e2841f2a4451f40a38146083a46ec15d032d20fe0ad8194841f09cc10743e594c60bde5548a20841f0684071820b85122b5a0d9c3ab074e0e9417b835307bd028e57080a30366082c107883f15ad083e217844d15d6301c46e420b8416099c07a8bfb0e91082e576842f089a2bac603820b041e10cc38583e515d22ea42d580190f26299424d895907ae25e44f28185127202e44b584ab02052ea65748aed0e160064572874301d21bd437b879314c6299460e849b12ae25640dc83d7144225e432589eb030a25140948943000e012409a81330aca2b9c56f8ae310ba184430141b395c2028c60581b3107e2ea25f8c06d17db04d40c2460d8c1a2b9a5d4cbed15ad20fe07a80f7107d06ce13981b296f31d7449049f788a20f5c5d489f483672ba4576870b15ae2fc439e872d036618e24c0c067030906ce1f28019036225fc49c89e504d206cc609440380da15a4024818483670f940d88981127a27dc1868ad5085e068445c8c0d08a22b6420384030ec20a644d98b7903652fc61f28019036225fc49c89e515da038c5f88c1395d610d46094bf195ae10bc0d08c0717e21d0a605c0a315c22b6c1398c0a907f2b9441f8adc9843061460fcb990f1d30764bf893913ca304a5dacbfb15c906de5da81b69827126c1eb4c0b88962bac2188ad515d20f9421782690032068456b81b112fe24e449b89e507ae304c39f87410e5e2b9431c80e9000e01ac6068ad9098204c43b08185181630565fa897298270f942188019036225fc49c89e507ae126c5764c118052196c1ff40a384e6028a607c3d7129a27ba605c299053601140038937127624e449e897f131606dc31581e68e9b19fc34582348e931d3431a8748976f2ebc0db4b51958e28e25a7c00712d62ac449b4983958e27fa080c761099e04043c7496d9816022c0cf48dd8e5e2edc31c420586ae2b7a0fcc8230f7d028e57081f901462ba4102820f04d21c2c46e49418bfe)) (q (ReplayFast.packedGroup 6 0x340c573856d0ae9340e0e5873515ae18cc5a18aed0cb219442ea8d05095a2b841e18d029a1318d431987af0f0a140426f82af09c60f7c23082329a0b34140e540a981522b52682c9331a09341e3c287ae9a0b2b84670c73515ae18cc5a18ce09a0721e45d585530ae934060a7819a99ff075c34f821690af25b456c41cb83962b5c42b892915da33f649985d899f70e8c0c34cf9820e054c0cd4c558016315267bc1a3004503ee07d80eb000d254e47388e91851215e42b8a1d15ce20ec4a94a1d8c2a33524a9c8570782175450e8ad30c4e2df40838952943b18d40e58ad710ae28745728ae30c7603dc1e0830d00ce20b441c88350f7e2bb43ee872305e22b6463785d892a71eb431a863318a61e1249ec4cd123d0e1e4a98975030d0bc609c817f12e625d44b0895312be26ac51885bb0b7e161c2c285090a161ee46438a6f14ea1da4297893d129232b44dd8947000e0784028829d08160e1c1784cf5804a315408f489191222baa679c5310ff615a2678c5090b7d33be2268ca698ab00340564a1d8782019c5808621014e21e466a8ad3175a2b9c41d882d107220d456f8ae515da1efc09d80f70e462eac0bf850518e1215e31a885715b6072c56b863b0c6a18cc0338ae318aa2b540598627078a1eb43d8874f0d262ce4575880710762b946698879175a2b9c421883915be2bb4391878501622f2467680e30336014c0a782b10bb312b457040b195c62b6c403874f01662b5403381290336038c0128ce70bb202c44b08055158a287465882a9099a337a50ec12903360acc0718ce70bb212f45ad8cb08bb3287451785690bb216ea676cce718e933ae3188a4b151e074c4a180069793179c5e4856898eb14c42978cab190e31d451d4ce9848208f459d4ce78a12226c2df8ce39642287a158c17705621402655c5e51956179a62cc5870b0614bc5894c558d8e1ec431381cb0c2a1eac6738ad918aa3164570490f921e2bb262ccce315ad31561ab86c70c6a0f0c28082b1055e137c62a846118b1339e319863519cb0a2c3c24ce3907233862568aec99bb014c0b84ccf8a5e19bc2b44ccb81ee329a664c0f7030d2eae3f7857492b30e9c56f487b926e001a3cdc00b001a02c22b6c54317550d5e005800d015d072e6658ccd06ae072c30a8cd5199e1ec20e5cccb199a2b4c0e5887b06ae15b4012800f00ae015431a806715ce33244ac82790cca1b1c6678ad5078233743cd8ad904ca123c245839f0a022b7c6728ae08f370f040718ccd15a6019c6378ae119c20aec3cd8ca7099a300a670c3c118de2b840718067097a329a4accce10ada072c012800f00aa332c15984bd199a2b4c4ac887b06ae038c31a8067050a06fc56a80b3078233746378ca715c130be56f84e7185d33861ab86350c660a1432b87850f5533264ac81cb023a00946644cdf8a022b8265cc45d08d20f7a4acc3570c6a215e58086210f610d5e2b681cb004a003c08e887b06ae1b1c0df8093199219923bbc181074725744be435792662b842b681cb004a003c02c805700aa04740718ccb199a2b4c43d863500ce2b5466c8cdf0c42215c57388250eee2b6426784f3140a25644bc817d026e2b7c1d8885d074618041ab85a690af18d45808ccd15a624cc5708cd9125e2bac0718c831972329c56c8adf097a0acc1d883a704f2215c42d86650a3a1efa66fcccb199a2b542b681cb004a003c02b80670166333456980e3125e2bac65c8adf06ea30ee1e088650745072e0e5887103961874310887b18762b5436381bf0cca00ac6644c3b999633340e58621040202cc1e086330c2a153c2b68c3b065a0cc4671837d105a20d443383530f7e337c5818ce099c70f041be882d06ca123c1434c3b83961884571863510f6332c66682010166338c57586b315a6337430a8ae70ada30ea672c4cb12b62fe261dc3c100ce0a240d081c90432003c4ca805712ae0cdc4bb886706e60e8c61d8ade99c72ce44714cdd878210bc2818ae119b6113459c8aea8397072c3d88657051133461e08878839715b46688c8d15aa335c5718cd90395335e0508095001d072e6658865125e335c668856d0c6615540e58cdd0a9e338c02b800f004e0a22671c3c1066e20b441a8cdf0f7e338645a87f88a9f01642a74cdf87b20f7420c81b306c933761e0837c89d30e8c56f41cb8ada334466b886510762b9457383c11996019c0148329001e00ec4978aeb0d663334569893315c224a457682890342072c66e821915be26541d183a712ae0d4c4bb83df080213a4253849b15b20f5c09c89eb02fe2514079894301d2001a66ec4cd16c9335e66b828899b710bc66d4cd799a2332c2b6863500ce06840df865703922b54007883b00b20254571882519ae33643d84cdb889a2e1266cc933125e2b842268aea99af1ddc56c8cd5126624bc5708aeb099e2d92412c5ff0c0a20942d34cd58782334e43c883517a52d96359821916ca13ca668cccb199a15b46678289037e072433080b3016a003a1d4c3a915bd333e31a8b010d8e02ca666c1151999332e2b68053001e009c012828898030a7414d81d317ad2f0e5e180068adb042c143810b04aa15b41ef81cb051115b6085883b01aa333406d800d001618d42b68c011602332c66880ab07820cc41be4c01801a002c0568459015d15b641d810b01aa333406e80db001a) (q (ReplayFast.packedGroup 6 0xb8216fc30d06ce0b7a57dcae915f62baa2e1c5c315c916862d08ae68b4b17542d585a48b4f16ac2d345a98baa16a22e0c5c115c9167e2cf8ae68b8f171c57245a38baa16ac2d1459b95ca166c57340af82f2155418680ae824b0d9c13385ab024904861b385ab02f204820b8c5d502f20a2c0b8416f86fe0a2c0bc816e82e70dfc2ea817902e505d61bf828b02f217540ba4195832a2b4a15cc2b915b10aee15d8ad8832f065c569419d833a2b4a301c60315cd14ae2d5852a839f099c0e741cd84020732294c5550a511b7e3c388b90402155436f46bd95c61af457546b995d21ae457541ef95b207bc56a411995ba046456b4115822a2b5a1dfcadd15b60efc56943ab95be2b741d58ada87872b741e18ae082232b4c0888adc875f2b7456983af15bd2d162ea8ce482ef0dfc2ea828b02ed0f3e1bf84ef061a05e41b383ce8337066c569419983322b4a0cfc19f15a52d0e5758ad9168e2b8208dcae502362b5a305cae515d2182c57345cb8b962b92084cae502122b4a089cae502262b4a30dcae30c362b9230ecae50c3a2ba230fcad30c3e2b9259ccaeb16722ba22e8c5d115c91d063a08ad68b8b171457245cd8b9a2b92399cae90e662bb239fcaed0e7e2b5a39dcad715da1cec5744b2995da2d0c574479f8f3e2ba2395cae50e562bb2392cae50e4a2ba239ecae50e7a2b5a398cae50e622ba23ccc79915d1242e4858aec8e6f2b94574873715d91d1613385ab0f0e1d123a3c78711f2099c3a3472f95da1cbc56b472d95ca1cb456b473995ca2b5c39c8ae88e8723e43c385ab0e851d2647c82670f0e16ac3a4477395ce1dcc57447958f2a2ba23cbc79715d117662ea8787051617623bec7870baa1df23bfc78705161dfa3bccad90ef22b9a3bdcad90ef62b9a156c2ad15b124d65748c6715b11dd656c877515d11dc656c877115d11ec63d88ae88f531ea457447a78f4e2ba23d7c7af15d11d2e47c82670b561d2a430c8f909de1e1c45c893490bf2b645758aed168a2ba21ddcadf07762b821d9c3b315c10ee65708ad307722b7a1e4cae107922b6a1e6cad3079a2b82146c947149a001c0d1821303ae0a3459442b390be21843df428985760acc380877c822b2b4c08a8adc846306f41ed86350e7e225c14282890cca033c28f8c4f001e09940f582309a7f23ac1eb4d3d8d6211343c98d3b919a34e65318d3795522a9a3a0caed0e822b9269ac7610f2134ce0c38183010204dc1d94d31830e060c040813b07672b6c1d98ade9a5f1b1c35d86389a5b02140408ae30da31b4456a4d2b8106061a694c60f0d9e1eba693c7af0f621dcc5a14d258d9e1b4c571808315a9348e09c81829a4304ec63c4c9f8dfe23da4a4cc9f0bcd2516231845707bd0eb609c813b15b22b7c27283ad09f523ee47d88eb118e22944538caf0c621f3c5258a4d128a25244a189ed000e0b241eb4cc1914a228c29e86311982284a68fc8e90e22160c3b186f29a3b11940de82389a3721fc43e8cae9a3324a45a187ac9a2f04ac68b4bff84322ffc4674d1781ca08f40be80cb12e62b1c4b44d1585d60ba45fd495d92ba278a686c4cf1a0f04e43b6829c8bff15042ff4d058342340e1188ad492f729a44bd4cfd90fe22044f74c91819a324258cc7311631186630c87ad0f5e1c945804cf999c201841594cf5833e044c470819c93df27bc1eb4ced8d621e42670c2b305721a2c0fe483b826e136c6024839907220ec5768ae518c71c643c74c07826e1d845cd496186a613741d0495794be298c4b089571356265414b826904251e8e02980d7001d1e16033833c8f070cf419b802905c51e0604086218d622e6a2ecc7810c6e1e0a1d3c7bd06020e841d380d706c515b622584f28a03019c38d8461983e061a1bec45518c508ce3c28ad8839712f426580b185662b6202ac1cb0ca2197405886210c4e17641ab80b30ada0df4014800f00aa3434119437d83961cc439a80b10c4e18842ec8357023e02cc3d18ad70c662d0c57684ad06fa2b84281845508c2140424483de823f009408f48d9980e2baa2ecc1cb0e6a2b5c3198b4315da2364670846b0bb133860e580b10f461cd456b83c10c662d0c57685030bb132a61ec846516e12eb60b0825b09ce0ae246cc1cb0e6a02c431086270e6233d456b863316862bb446c85d892db32a456f48d9839602c43d183c10a060cc4586850109120df23c2cb49020e25b2158cc75179102d64ae899a816334142b68879108633e46828adb1a0e2b546818ad30ada02d457181cb0e622b943198b4315da194432d870b0c7618d40338cd3175a2b9c56f882d10c61fb446c8aeb100e1acc6708ae10f5e1d3c3c280b1179233b4071819b1a02014c1584cf99a062b4c2b681cb0e6a2b5c3198b4315da194431a8b7d020e340467c878519f9238e49788e299fb345467e8cd09a2b21943d74d13847e08f45884ceb83ae33aa688ca4b0c61341e6818ad30ada072c39a8ad70c662d0c57686511692041c680819b02a633f431a86331a0d343e1be8d0d906a0fcc17042b5856a2b62685c1d1056f0adc56c4d039a0618cc0e58b4315da194439a8ad70bb2342649987ae9a07072c05a81790ada1974328879919c22b8466986350c6634243c28c6f0165338667081ca8adb072c39a8ad70c662d0c57683c30bb102d60e586590ca202d40e586510cb2) (ReplayFast.packedGroup 6 0x2c0e5758b0315b522e656a8b4d15a511b65758adb08da2b820f8c1f115a907ce0f98ad48a931524571454d8a9a2b9a047cae3011e2b4a049cae301262b52048cad501222b6a045cad501162b4a12ac25515ad096e12d8ad884bb097456c424f95ae093c56c45f38be62b9a153c2a715b117e62fc8ae682a32b7c0a88ad282af2b7c0ab8ad282b32b9c0ac8ad282a72b9c0a98ad28bdb17b4573416b95ce05ac56f416595be0594573414f95a6053c56c416195be058456c416795be059c56c415595a6055456c416995ce05a456c416395b2058c573415b95b22b7c0ad8ad28e6b2ba439a8ad6911b2bac4468aec8d972b8c3658ad48d9b2bac3668ad48d8f2b543638ae8916b22e445a454195ce1504571459d8b3a2b9a2f8c5f115cd17be2f78ae68beb17d457345e98bd22b9a57acae715ea2b8a2a2cae30a8a2b9a0afcae715be057c569485990b22b9a42ecae710ba2b7a0b6cae715be05b456c415d95ce2b4c0ae8ad8832306445694397872e2b7a199c33315b506360c68ad2876b2b7c56d83b515a50f1656e83c515a50ec656e83b115bd0ede56f83b715b50f2e56d83cb15a50ef656f83bd15a50f1e5708ad3078e2b6a1e0cadd07822b6a27cc4f915c11ca6574872915ad1666572859915cd1dbe573876f15d1095e12b8ad68ba7174c57247ab8f562ba23d6c7ad15d108ae1158ad4845308a456a46d195c61b44574421f843e2b52116c22d15a91afe56a86bf15c51b0656a86c115d51aee57486bb15a91ade57486b715c52c065718b0115d115ce2b98ae28ae315c4571456f8ade2b8a369caeb15d21b4c56a46c995d61b2457146c595d21b1457546c395d21b0c57146cf95c62ba43678aea8db31e1c10085550db11b6e100878711721b6a36bc7870aaa22e436b48d791ae2baa593cb2715c524364868aec920f241c5764905920a2bb2417cadd105e2bb2587cb0f15b50dce1b98adc86ef0ddc56e482b90562b92414c82915d920c64188aec906b20d456e482d905a2b7208ecad715ca047456e411795ae2b9408b8ad28317062c569437586ea2b721bdc37b15b90de61bc8adc82172b740858ad6820f2b740838ad284ff09fc56b427d84fa2b5a13cc27915ad043e56b810f15a5041656b810515a50436572810d15ad1c9e576872715d12ee65dc8aec8bd717ac573461395c62b4c3098ae68c1f2ba4573860f15c518265728ae30c122b9a58ecb1d15a5188e5748ae30c462b4a5a3cbf715d11846571861115cd18363068ae48c2b2ba430a8ae68c4f2ba43138ad2966b2eec569461795a6185c573479d8f3a2ba23d2c7a515d11e863d08ae8924b2bac576892515d124264848aec92632bac4988ae0925f2bac4978ae892472bac4918aec924f2bac576892715c124ae576892b15c124a6574892915d924b65708aed125a2ba2499cae112662ba257cc8b915f1226647c88b911311b7645c855504021b72171c36705c5049e1b3826702f216ac0934b2f95be2cd4569412384ce0d9c2d58179024515462aa85508aa717542a948b3917222ca595cb2f15d9210647c83670b56210244fc8f9113d0b76186836705b9149e2d585550a4d227645c889c8c03180457343a187422b7a579cae316562b92578c5ab15e22b9a479c8f911e5218e2ea8af286ff0dfc2ea886291eb23e447a426384ce098a130c28b04ce0982142c28515ad0a061408ad685070a0c56b4287850e2b5a1aec35d15bd0d8e1b3836286bf0dfc1b3835e840b081456e4395872a2b7a1aacadd06aa2b7a1adc35b15bd0d661ac8adc86c30dfc1b3836086cb0dfc1b2439d873a2b7a1cdc39b15bd0e661cc8ade86530ca456d432d865a2b6a17ccadf05f22b6a184c30d06110c0e1818ade95ef2b6c57b8adc85ff0bfc56d430b86fe0c2a180c30115bd0bf617e8ada86570cac56d44ed86fe0a2c2764307861a0dfc183430586fe0c3418241ff851607fa0fdc201051607ea0fec20103f911de45c820109de11da23cc8b9061a080423c447591720c34277847486a72b7c1a98adc91e323c4576425984b22b5a12fc25f15b10aa61548ad889eb13d457044dd95be137457044e195c2138456f42af855e2b62155c2ab15b10a961528ad889ef13dc57044eb86fe13bc27544e795b2139c56f44e595c22b642728ade89c72b842718ad889bf2b8426f8ad88bfb17f45734b3395c616ac59946058c0a2b9a303c60715cd1466572851915c5173e2e78ae48a2f2b9428b8ae28a47148c57245258aaa16ac292451f8a3e2b8a28dcae50a362b8a28ec51d15c514862908ae28f6f2b4c3db8ade867f0cfc56d423984722b5211ac23515a908de11b8ad4962f2c5c56d44fb89f62b8246fc8df15d5236e46d8aea8af715ec5714b0595d62c1457645798af22b8a2bfc57f15c515f62be8ae28aeb15d4571483d907a2bb2281c50315c113fe27f8ae089fb13f457046298f0e05e42d585550baa18a204acae3012a2b6a053cae315a6029c56d418983122b4a0c9c19315a5063e0c78ad286630cc456d409f95c6027c56a4227844e2b52111c22315a902965718ad3014a2b5204dc09b15a5025e569809715a9028657180a115b5027656d809d15a90cbe1978ada815302a4571409995b60264569408d95a6023456d40ab861a08040bc80aa81670c3410081790aaa02ca056c1790402155405642e1861a)))) (q (q (ReplayFast.packedGroup 6 0x238415d4d499242247c45288e5121e1c2c39d80ff19b12f965818be48c4b242c5958a09031e21e442c885b013222e46a283db0c4a34b26a2c42f089a2f926a1c4cd121234064188ba69413219448588b91252029c49186b3089a2df40338329121213cc5b28a07034229a453388370f261e4438d8761049e3402485c32919f1242625e84cd099e056c4ac4329831e0ca4196c8790fe22caa194c90b00ce029c45c8329065a248c2268b2b12120bec1ff84cd03422d92485c9291246063c5958bb910ca242c17f87f705f613346a28d4314d6282c50484f3089a12a40de8d479a5e082a6a2c75d0ec205746984d439a661e426a0c6370cfe2bc2699c6930d5a15f2698c74f0eba1812697c105021e003a49ec8511279071e17d8b2a831f34240c781c7020a043c0078cf905fe2caa696c75d099a2db2694c4650a4b06f459f41c7966a063c30f81c707ea0fe419f41c7832a0f6c140820b0df603541328cf907b22fcc0ca88e102aa0b5c0e380390616082c3dd873f0a492db65b687909a4f25741c94d0f87b6223c4918b0311b633e43fa8b2a831f189c59a861707b6019c5be88b90326063c3128d091a1e223c4918b03170a2d6436c873f1a4b195c1054d0f889a343c25e84f31406281c5548a69132a299c10c879303423476385820a9a1f11346878a0b14d633b43a7875f1a33093c15c4d0f9412266c279821903420a04267824e9a1312a45dc4d01820a0a0267cc33907e60cf267ac3f507f20cda672c355020e081a670c825067d3376451892099b316fc2838ae2952b2a543dc4cd7952228d2553caa715522b2a66acb9902fd334e3fd88cc999b038c0ca4cb3898613242678cb495db2ad44f383d695cf079c65983d695c716fc2dd8509190d2b7e16882fb066d2b6635e86c90c712b5e0c38ad592f22a4453287928f0f0ff433181cc8bab337c28184dd16190ace57382b315bd0a262ea878705122b62118cae315ae2b541188aec95c334cc5704cb99a622b82574cad51a5e2ba265bcd2d15d12bae5748aeb15ce34a45714ca995ce2bb46938ae895bb2bac6928ae8928b2bac4a28ae0875b2b741d68ae095b72b5c56a8d1d15b531865748d1915d90c361868cb680ab2b7402a8ae898bf317c5704c5599b22ba25d3cba715bd2f4e56a8cb915d5238e57588e315d12b4e5708d0915d120965718cd715b517fe56b8ae118c22b622d5cae915ae2b746668ad284cf2b9c2ff8ae282f32f4c573411f84ce05e42d5811e8aab2b9c2d588248a9f17542aa854e840308040bc855518a932165748c8515d5324e6498ad485172b541458ca915b533461008ce115b132361008cf915b130be6178ad892c32b7c570896115b925b64b68adc98772b7c56d8c3b15b92c965928adc8f0b1e1456d423395a62b541198adc99132b6c56e8cd515cd287656e8cd315cd20e656e8adb15ce287457443a790722b721b3cadf06ce0e9a637cadd19a22b6a633cadd061a343a5d6cadf175a2b6262bcad91a022b4a629cae115b231bc56d4c4f95c6313c56a478386ce1e0c56d4c2795c2315c56c4ae595b22b9467a8ad286fb2b541be8ae098272b546468ada981b2ba456c8c8915cd2eae5d58ae296332b9458c8ae88f370c342aa82010f350d5e186855502f20d5a605c1790516175466e461995ca2ba430c8ae28b932b5414585c892d72bac56a896b15d906ce56e8adf03662b6a5becad316fa2b6a5a4cad316922b523a6c74d15a9300e56c8c0d15ad13be5698adb18a62b62051c78709de028a49ccaeb15da24e456a485795aa215c5694bf78402304a46ecad315b223745734bf395b62b7c5698c0b15b120fe5698adf107e2b62216caeb085a2b625f2caeb15da309c56d48e195a6238456c4b7195aa0a2c5b8483390662b925e0cbf315a52eee5698aed17822b8a5d0cba115b12e7e5f28ae096e7300c56e441d883a2b525aecb5d15d5189656d8aed0c4a2b4a5accb9f15d52d3656a8b5915d111ce186820109de11ca5a5cadf16962b4a47cc7870b5623e45b9422f95aa08bc5694b3196622b7242dc85b15bd215642a8ae684f709ec56b41c7838e2b5a0e4c1c915ad22b64568aea915f22bc575425195ae094456c425395ae094c56c48d191a22baa44ac89515d9222e575888b15d90a7e14f8ad885470a8c56c42a185422b621cfc39f15bd22c64588aea83ef07dc56c488f95d6223c5764897912e2bb2449c89315d5099614582648387070c56a41bb95aa06ec56b41bf95aa06fc56b41bd95ae06f456a41c5838a2b520e0c1c115a907d60fa8ad483d72b540f58ad88437086c56a41ed95aa07b456c445995b6116456a45fb8bf62b9a2fbc5f715cd151e2a38ae28a872b8c2a18ae68a97152c57348d591aa2baa469c8d315d51156570845515a911ae56a8ae108d62b6a22dcaeb08b62b6a22ecaeb08ba2b52233caeb08ce2b6a232cad508ca2b6a234caeb08d22b52238caeb15b611c456a422184422b52231caeb08c62b8222bcaeb08ae2b8210ec21d15a908961128ad488df2bac56a846f15c12bf657e8ae28dab2b8c57586d515a90b5656e82d515b50b6e16d8ada85b30b6456d45778aee2b8a19bc33715b50ce619c8ada866b0cd456d42d195b60b4456e42d395ba0b4c56d433d867a2b6a16bc2d715b5117e56d845f15c1114e570845315b52c3656d8b0d15c1) (q (ReplayFast.packedGroup 6 0x2ee4482888d11aa234457080ff0e3636f46df8b4319be1d8426e8dc310ce20ec35780870f1629845358ac1141628c44cd897d0b7e085c695850703ae2b8c30b483b8ec22cd43088081026e348c4288977129220ec554852d06d2271c3fc82e50639370e3b08b2b106e20c443c884302f205246328b2717563706015852a98cb20dc59587dd0d5e1e2c5308a6515822a445188a3f18ca33626dfc47b085e0eec1e6887509ea020424a818706c225e4005800d01ae2a4429580ab19a2265c532857f0ec21abc3234dbd8fba08ec2458cdf077621a41e688750102061c4ba897915822a4451889af0b7616fc2c08505182a097c31c86671b5e33646ddc54b0ef617f26d7c5470ae930563b084db026e0a6a570cdad04760944245876119be0eec1e684db01f204dc14d8c1515c131764a2846f165624c46dd8db918ba36bc3d8890f10ea337c2458dac9b77235459c872711e2243a62ecb2b126231746dccb29121a36de4568b8698bb24c44a28daf08de20dc5dc80ff16561eac3d8890f0e9e219c3138875168e18544688d2b1686337c09c8973097a1374563885113b228e42f38c5d072536be483848d1b6935f64838d7d128a12344788daf167236d666f8db390ea1ec26d7cd7d128a124c246846f08ae11b42318907106e2ee466f8287050a0f3443a802d039a048432b8661001a03340558cd10afe1abc25c46478432085c3c5864703ae07543868631149a29744f683e907ad35f64838905165620a441b883117722d6446d8b85115e1fcc6d78db293f702040bf44b98ec20eec1e483cd01f2020426d813715c225e45488997135e299414d829d0f161ba40eb8715090218c45248a4d153a29744ce89fb13da12e46be83e9043136be27f848d11ee0f7c31a87071b5d36ce4828b8516b22ce428186ff1b6321d46304daf8a060a1c14283c9079a21d401681bd0a56048436c800d015615e26d6c287050a00b43c34dab826e1d840408b9a904f209c248835e9b53280c6d3caa9138d369617f833c93bf2a444ef4da3867a109c11a4da180ce020c22c833c9b3f133409d88510eba060c4bc8a91159a2814532892109e622fc3c84d9d92f22a445664d9b97721c645da4d998dfa18026cbc5ad0ac9365630286010dfa169a6c9c4e912b212241b14d918e0e09926c7c10b0232003a6c6c719177132460298c908fb31e0c3ec8336861b1f641864cc39986079a0fdc1fb00c9362e34886389b13020c0bf47a387421e8c4ac4d8780a6003a6c2c2fb12c22c346c1c33712c20b441b983df09c20e826c0c36309d135fe26e84e1161a0f7c19e833705ae20946098053015935f61f183d7080e0a7414c812b04e2092a6bdc3d711de27a454e8ab69af304e42f24d77810a020436a82369aeb019c04280810c22190636a857c836f005432081b69ae71fc41844d7188c6223c4938b849adf15142be4d6d964e21e26b5c5790afa194c2954d698e361e4a6b3c7f3116d359656089d49ac70d1468a4d6190620b7a6afc92310f1357645187fd1199356e34986ad0afd35663b88ae88d171a2c5944d558d261ec26a8c6d317092e8e28285be86532e8c2b6418f865221940c78b2a9a87046c0074b818f222e041c5418f906e354417d818f19f128263ae8c20831f019c0c783291252248c1f08bb91a8603e405481870d6225e45488a089aa3063c1948929106e248c2668d511772350c07c8d551aaf019c67780a89aab03e41f08cf90fee34cc2bc8a090a0a2a444bc8a35030616e4094813b1aa716043004d5190e20ca26a7ca0b1a1f25f40c1450192ba2b42194c18f07b20f6c194888f16062e146878b5911b622dc3de87ed0fea1fcc43c8cf5106e2ee407c8501121e23dc383857389520a12280c57311b22ca431c86d90c521cbc37a86f718261404303876102c5353635686b101512d9e10580cf0509232e127828484631b2c11843879112232a194c38706522d9c30a8851099a2ee40c786150276187407c8d4b12f225cc5488ac7140a2764279839309521134172873b037a33e41058285019e304a5b3c18f06520e1c2668bb91aa235345b38d4e9aa303e441b4d4f830e060c09d8137132a24d40418ca90d7631826a6c4f30952113439d81bd050a1eb43d8870115d1352e30a8d498276060a1c3cbb90652063c1ed88291656216c17d887919f233d441b8b4700ce03e46a4846501220cdc15e8d4b070e27526a5c37109520d0439d84e91922082a6a4c067040211341b18ca7097a0e82194c3291a8626526a2c0570615350e356818f07c20f641ed883716562ee407c8a09152225e40c181870252019c0418cf908ca0bec17f833f09d604dc1fc82d7001e12a412780b1050a07bc622c73f17cb1cbc31c4a09940a29943c887930eb21d4c38a8631149a29744f68a09098613241eb4a0989e610d462249958c22242e43c862590b22caa194c75d065218944bc8a9114ca1e4467686930152119419f83f9047118960c7883716562ee407c8183030e04ec03382fb19f10ca65dc818f0eba1ab43c88a6b141625f441b80f90c52061c033808308ca2c5a0c7c90b014e22e41ed818f013228245f286b31a8a0ca46a1806707b220dc5958bb90fba21e4421885b10b213ac31283fb09e628044ff8a0315822b1c5548a31158a26546a4821703a2352a1fdc3f707f60cda6a5c74f0eda) (ReplayFast.packedGroup 6 0x1de46eecd311bb704ec5cd4dd98f7624c423786d50d821b3431c872d1a16236c457850309fe0f241e68085179a0a140de83df180e137a5e6c48b1799342e44f83fd07b60f6414284ff179b13b41294b718af232442e949ab84ea1ef43dd88411b8624c45e68b711356227c1ed83d907ee2e3445686390e5a342c6b4c4ed09fd26ae4988b71112635a45c688af13560f7a6b4c93116e226ac4a24bef8c3635a24d5c65b0cc636b4105823b04a2038c08b8c15026e26ac5f78182979b2eac13a87bd0f7621046e18931170e2e143f688ad0fe6118c236894508de2f3404382590c6a1cf44798dd504a2122c3b08cdf079a375e09b8b9a9bab0a1c08685cb06c221e427a849484b318e4396825918870a1c142802d03992eae13a87bd0f7621046e189310d262eac5c38b85115a1fcc4a2846f0d5e2f3630d8bcd0aea18e42e685cf04b20a1a5d5c2751baa1a4c3dd893116e21abc30d8c43113e198c32d865f179a2eac2bf854910f20f24055811b0415310e1fb83fd11262e3445687f30c7215d42be872d0b9e019c6858283026e08ec6218c1496e31eec2378b8d115a22bc27f8b7107b606f444984ed0c72094c396828496e30f7c44f84df0cc62dc26eac6930f7624c41e6861f10f21fb43f78b87171a0fdc44f846f0d5e2f3263acc750bcd374e01281249ba329845328ac1152228c451185690a6214bc66c4dcf886e0c92326cab10c99373623785029683019c5a0487b956221ea6e5c5810e11370e25a827497cb282c033897d030d2f3628b8574921b2b642ba49078b2e23563188bcd144d191e3088b1684eb24c45dc88370c8e09d446a8907121a2e145f286d50a060f246e183cc9b9333ec53548d59262191c46a85029b7302140c34b05826e060a46ac9311656191c13a8939106e20c45dc83bb07920f3443a80f911aa32e40428dc3160a1ec40c38979152226bc6dc81d109fe309c25e81370ec20a726dcc939197236e46e1c08501f21a4c369871b15ad358e1c983471ac536e649c8d711b6f322c6bec1cf197b08dc0138c8a99731b5457087f317192f560b1860291ab20dc5dc83cd01f221d41e48869077624c4595864704ea24e44188d7d1b6e04dc26d84b90ec2060c4bc897312ee2a445638aa9135e29944ec8a21182a0a7411d81d1050e0a140168121001a02dc06680d311aa1a4c36a86c10f16021431c870d0e2a1c242ec86010a5a15942858bd50c622cec5248be3153a11fc5e74bd583c2001c2408bd491ab2e3411b87f3015e2b8225cc6d30f6109d64988647097209d439d8d7d17ca140c6d688750f5a1ec43808b3884eb20dc5dc80ff1b860eec1e483cd0102235438987211b7232e409d885112f225cc5488ac7132e276463c8c7d095e09d41eb89ed14ba29343188cbd129219e433582129b73370c43a84b912622cac3238db891ab370c43a84b90c8e2cac49888d51b7336e459c86b90ede31826dccb85171a36e43d3888d115a371e3b7863891ab370c1e683c9010221d41dd8837177203fc25c8647165624c465c8975158228c42df85051b8e1b3c46a8b8c9b8f20dc2df813b16561f7466c85070a121d9c6e2c851195935a65d5887885e304e4041817f05e225d43158c5d958228c466c44b99262191c25c83c90a0512e64988b2b0c8e20dc4188bb91b860f3443a80f90102061c62e8979152229946b484b89b8724c432385029a57137c6954dc18e161e2a41dcb35010e20ea6dfc5bb0f1616043a785fc897320dc5dc84b91b6d36f646d8b8d111a1b626dbc647126235f427f8c2709c60f7c4478be5921e2d6446c8be49a57138c1ef4d0b84a636b262ec6930d5e2e145c6888d0fe62b862ba8dc10af924162dd85bf190e0b0c468c7c5064d20ee3578b1d0c2e29845358ac1141628c44cd8cd903ae085a323cc5d08de2514236842f10522cac41b8831177224c441d870b121a23443578087120a03fc5708b870fda1fcc32383cd10ea061c4ba897915822a445188a650b761e2c2c0874f0eba17f2323cb2b105224c441d890d106e11bc62e88d1177220c4217846d128a24145708b870fda03fc385847b1686337c6af8761097a13743238617029221446324ae18ca21b6431b8744920b021c357870b0fba24c4397873f0c72199c4568b870cfe1a0434285ff0ec212e43c58cdf14c229ac2458ac1141628c44cd897d0432068414080e319b2061c0bc861715e12346595883b121a24c4468872f0e7e2b646db863891a320ec486870b18ba251423d846f08da10bc595883710622ee449888d1097a13d426e84df0ec203fc3238b3510f205e43f687ef02922e1c349878b14c229ac5608a0b146226cc4cd85bf05361414135857900ce0862323c76101fe02040c3813712f212bc5488997135e29943238c15053a1a9434c824103aa27ba468cc5d08de20dc5dc80ff10762434483870b128a11b42178829165624c466f83bb079a21d4040818712ea25e45608a911462265c53285bf0a0a234437d8ad912092346040849511a20d84349800b001a02ac2bf483b98ba2514237846d085e2cac41b8bb9126220ec4878d7d091a124c07f871b19be0f3443a8081030e25d44bc8ac1152228c44cb8a650b7e141446886930d5e24165c388d58fe615d2468c78b042e1d3c3b08d0a907725144988c5d08de115c236842f16561f7441488371062))) (q (ReplayFast.packedGroup 6 0xf0c13a8931026e383c2368945010211ec70b8769143a136c3b6885117f230144ba897912e62b045488ac712a226bc4ec8a391a0e0a6c63e8d790bce074c0eb80c70dde16141a789cf13a62a7452e8a71127e27a450a89a10f72001c1eb853d0496142416380ef19ed1da609b8931168e18540c2897512f225cc5608a91158e28c44d78a391c321c8c07b87689c3304dc66f84bd0eda341c428829b03a6075c6bc80c70dde370c6008b3b0e3e03cc2df4e179c1e11b404081fb02ea04dc70881849b8b1d841d34769826e2d1c30a808302fe25d45608a310b7e336428485070ed2371270ac75f1841384e6a78a6a95fb18443af8d9b026e2ed442883a714c229ac52f8ac114162b1c51889b312fa2b142dd8c1502fe247c3778afd00ea23ac6004e118ec22e641d34e0f926205d4706c3c30a05382e21788a11719382626e8cde993b16bc64e8b3a9a7f07540e981d7000e24ec4a18ab5151e2a6c4f58d3f0fc5377e532878e9a17216443c4bab90b621e24ebc4e519bd22be3af88ad82722e6a0fdc3bb126207ea398c61510ba21e2344c5070b7d05d64988175077607ea12cca0b13ad07ee66f84dd175505d6344883315fe115c30e827512621cc436786c50da62ce435c87250f5a1dc43b78259115a12d47048d0b021a046c08b88db02ea003c05987f5115e1fcc0fd48ad92620f2443c87ed0fe2236c1fd878284b312d412c47319066187413a89310f622c6439888ad1bbe3212704c7390f5a1ec436786c516722f3637e88d98e02234e2e98283006a14a2344c4570d12234c07c80ff17991a2622b846f1262236428186d310ea12e43d786891719236622b86d308de09d44988dcd10ea12e43d786f511b21d2a703c3c918a538160cf819d019a049400481769c071e6c6e9819b1c03014c0bb4d639ac60e42469c275096a234a6ffcdfb16721ca46fec7710f5937ee3d887af0e6a1ca46fcc7750c7137de428874f13b228e41c88ba5146e282c1b489cd064d234e22b88d3179b0f343138bcc9bc3352c59c8ddd8e521dbc3d64d4b8f621ebc39a87290ee618e25d2c70b0dea16fc31c85070a121dd40a48c7491a7115c4698d4b174935a65188acd1ad1352e22b8275126221d45a386151a9625d44bc8ac1152228c45668cdf0a06251426f876d1ad1370e2c18587178935a624f813b10a2252465085310a5e160c66c871f0c62293452e89ed09620f5c47f84d7123d2e9622b88d304ea24c45e683c91b861ec43d78ba50dea1cd46f0863907b60f642318d690ee9370e59c86e10e52061c3d6897912e61d3c3b8876f15222b1c09b84db10a226bc4ec8ca118fa0a6c63c84b10b0e2dda5e6c45704ea24c443c881d10821eec3e88ba516721ca43d6837f0edd2e963d887af170e1a2637a87350d1218e2469c2751262019c46987d31082207456e808301022d1c23683c9162d2b761e6862710f1234e03382751262234c1e68627033e067443c8d2f103a017402f88410af21f54043833891a7019c56e8083168e15fa35ec64b003e06e222bc27511a620cc6e189310d7a2f346ee846d128a115c5d24df593da0f5a6f8c5750afe01642a94ba588f610bc38c8df1097a13d426f848b0ec235dc6fa8df710a205243c78a6b14ca297c5058a91158e278c4d9899b147e2b141c88c7d053a0a6c2f2891f068a075c37781ab174a300403d82189bef185c6f9819d0336041469780591bed37d63bf86f51be937de4a085550dee37d631a89aa9be7054c0ac800f1a5e067c01382809be3337c1e680811bda1d3c3ae87610bfe09440fe8169057137766ee8dc311a620cc35e8931116e109427f4ddd926237743498b8c9bbb2f3413a88d310661c64498850307920f340408ddc9bdf0f342814bcd926211bc5e685029aef03e460f8b04979b11bc6e188d310661af413a893110d20f241e68875179a1b340df8b8d191610ac45b4bcd81f211bc38c8639179a37845c2869311b622dc212842b1aee379c60387791bd137b660f8dd89aef019c6bb4de984a60ada5e6c46f07b60f640de84ff179a1b540428de51bd222dc46d4deb83fe2cfa6f4c69301f21c643e88841104213b46f386030bfa05a42a84de782761d740c08b990f11379637a870105092f3623788b717191af613a89310c661af45e6846f170a2e343e8868f113e378e0de8c8a9bc31f4444f4bcd8d7a09d447c86330e3224c45e683c9079a21d404080f91bb225d44bc8ac1152228c453285bf0f1e1e4c282875d0d5e15042ba4ddf971a1f44231889e9bb303e40c346bd8d7a1b0434982750e3237641e483cd010e377607c8ad69bb309d436088f90c6624c45e6c9ab1757251428149ab87b6310c2458cde91a7370c13a89310f7a1eec4208bab135637644698bcd0d7a19fc34086851bba11b44a280870bfe1d846eb8117079a187c0cd819f10f21e6c029817710b1377631982750f7624c45ac889f07b2140c43483c9079a21d43fc8087060a01746ee8604979b2f3431a872d04b2342c46d425988c609644a24bcd95b218e432886550cae236c2368945010e082c1428117180e0942469c2751bb21ef449888d30d061fd43f688af0fe6140c27f83c9079a21d40408bcd15b218e405986510cae082c142810d0236122c132800f054a0a840324bcd8c6a1cb45e686d918860a1c1ed85cf0b8e23d42768b710e12) (q (ReplayFast.packedGroup 6 0x33240ed47858eb22cea0edc6b10f26299c5348aad14d6282c4be899b18a6113c14882170432076c0c342f182ea2ee43588bb51b361e4c5328a91147e29ac505899b14c22b04518817b105a20d43df83c310ca21c41788067010602046c2878501ee16fc28285790a5a150c3ae813b10a2179a3c2c4b7085e13dc58682510f0a0dec6c782ff06711e161408287034223e432e82150c72074437a8de8896f13ec19e833f09be2bda178c6b10f2629ac505897d05e2061c07b86b10f26299c5348aad14d6282c4cd87dd01c612dc2178217043206840ed82810522094458644b78d621e4c5358a0b12fa061427d84df09c60f7c1f080e901e6038c3ee8129027604cc0038937127e2ac454e897f144e12dc22782d1066e081c3fb836501be180225bc0e901e61ac43c98a6b1416266c5308ac11462085c10c81db0d7a06e43da85b50c5a165a178c6b10f26299c5348aad14d6282c4be8a61158228c43ee84e505e203dc2dd817f0b0204a406183a512b20d5417d83030fee113c148800f0c0200442c2813517f50bc627286b10f26299c5348aad14d6282c4be899b14c22b0451887dd09f610bc56e8217043207440d0829103b616ec0bf858102520e944ac82bb06ea1fdc6f2820b0c0223e43be41db83421ac43c98a6115822afc52d80e301e609a4140820b04a61d0c31d81db12a6240c44081b912fe2ac45368a450f7218c42c487530de5076e0ed84b68523200c596417b82ea2ee43c2817b11a22ed414880f70e4620b441a87bf0fba0f0c57e842f122204dc26d82f102fe2874592897512f225cc3b6885115822a445638a31159a265c4d78a390b7616fc4908cff1a0e179c2c1850519b2074c2ba8cc10d26192c10c491191a22dcc3988b47027205fc4ba897915822a44518899719fe3362468cb3101062d1a178c13702fe25d45608a310b7e2d1c30a8ce70a0e214465d42918f0a0f0c0bd850319be106441688350f7e1f745da81750522038c1bd83751b1e234427683db08f220e417f833900aa02544d5870b05e1234621783c316e62e9c56e873106062d1c040813909d21acc403817f00be25e43fc8a9111422aac466429188320f0c14884ed07b6122c2448479050e0a04103873505a60732148c41907862e9c56e84dd08f20fd41f982810416081c06d872904c905ee3c2882d106a1efc5da8bb902ea366c358879314c22b045188afd02f603dc2dd82910b7d214e0408186852303dc358879314be2b1c5628a6b141625f44cd89b30ec20a4409b84db182a05fc14e80c7047e01d403481d5000e250c2598c4885230f0c5b98ba7052105ee57e81751772366c1e186b10f26297c5638ac514d6282c4be899b136629845608abf146220b441a87bf176a1d8467b886702f616ec2df8291026e136c4fc4291885e1f741e18add0102085c67f821902fe074c00f864b027204ac14880070c2224ec2848b3b156a32c42c48a8d10a505ee217891111a22b740bd84db128933de57e842f02ea2ee46cd878507861ac43c98a6b141625f44cd8a6115822afc5da8b73166204dc468817e95fb1e147064945928a0a6a4fccd8915f92446040844f11a11e1641688350f7e2ed45dc83c302ea24cc43288711b361ac43b08dc514c229ac5328a671582282c5488a6914622afc4d9899b12fa28fc5118aad0f0a10bc27b8cf701ee16ec2df85810a0a27e409b84db182a05fc14e823f0482019c04181d503ae33f42bc8903119214b42a189110bcd27e656e808113f205fa67bc7610d6233dc09b84db182a25142dd817f018e1bbc0408075180211ec5864cf7885e2b7404088d10b7605fc2c089f9825204e44fc4b1d8fee256256ecb0d05f62582468c2170432074c25b47858ec2234409b84db182a1e1407b89448f0b16fc0bf850500ce020c04087850fee15e24a2c29d03a6075407980e9000e250c54789eb09020f5c60088810de2240a468c6b115ba02044a280f70b7605fc2c0812902722344300494595ba113c3588081042e074c10c84b702fe04e4231894493f325643fb8600896f03cc0748007126e2ac44bf89f907d206e425b887f0906240a56ec2fb1b05251635884fb09ba13841ef8adf0102113c10c81a1058e234629685430f9b201c2b4446386ea363c0b5830309d10b1e140820b11f21bec3bf8af082eb24c40ba83c304eb37340ba83c312622d0c16381fb02ea20b441a87bf0fba2ed41e182751262234456e8627108621643f681490eda136c281842f08c611b44a287cd19be1c8c24489a101c6041c088800f00762c7467b869317ce28dc5178a3114162b1c56089b3133628e450f829d05362bec0eb8ce9034e080c4028c7499ef1ec45c3865b113d2f9e2dd85bf0b0a161c284850b17f52c76367808f164d26860cf82070052319a468c2c703f605d41e189311c1e10bc236894508f61f346cd882d106a1efc3ee8bb511a2287426d87611b8a21440a48a6114d6299452f8ac114162a445638a31136628fc562829d0bca179c49081d503a6075c2c288ab15362a8455a8a5d14de24ec50c87b901f633c429e48d1966a185c41d86af010e05243af8b1d17ce29ac4ab8a0b03a6266c07d82191286069462447cd928a11b41e18931022a337c24584890502081c0198c66858f05d41e18931058e2d0a3b4c7cd11a10b1e0fd8175105a20d43df87dd176a) (ReplayFast.packedGroup 6 0x2df2101c6b1022a13ec0cd819f097a04a4033829b053a08ec0eb82811be6068466c8219089e029a0edc7610d621e345338a69155a29945488a23147e29ac505899b136629845608a5b0fba038c0ed842f0336067c094806712ae33fc10c82690536136c6c28b2f02be0a4404d8cbf100e141c10141db8ec21ac43c68a6714d22ab452f8ac7158a29ac505899b13661f740ed83ad089e0a443bb806f01f6250c4a38a8f14ba27ac53a85a50f72229c26c88e712391dde1398218875b1d84358878d14d6282c4d9899b03b6038c6c284db0eee019c0cc812907591dde26d87610d621e345358a0b13361ddc0a180fb12862a3c4f5893f8b4a10ec488c1d5042d1dde358878d14d6282c4d983ad84de0a6a0edc0e30d6213ec0cd819f097a04a40338053053608ec134828705020864013865d089e003c0e680d705a2081a0bdc3c302f6076c1d684b78a060df426f8cde875b05d45dc81db02f620b441a87bf176a0f0c499886510e21ddc07b8911030e019c25b8085075a0df427b8945030604a409d85430af215f430086050ca61afc49f494586a625841d283030fee05842bc800f006200dc10343ad830604a41d685430af215f430086050ca619fc49fc6fd0c7112de23584b69223366c41688350f7e2ed44ba897915822a445188a650b760e9c3c985810e9e1d7435685430bf923d669584fa8eef1ddc1bd83751b1e1f360f587cd06fa13dc12885ff092a1bfc47947cd89f6137c27183df037a0ffc645865511311dde3bb837d09ee0944143828111f206fc10e86390dea0ada3bbc4fb09be138c1ef81bd04160a0447c86fb054218e43288c8a86cb06ec14041db82f620b441a87bf0fba2ed45dc83c303b624cc163813706ca1f343918777168e18543b68851102202140c1894912ea14bc62e47778786076c499817b12221ddc0338cb7010a35b23bbc3c302f6076c49982c712221f345da8365177220b441a87bf0fba1c8c09b817d12ea2b0451885bb0b7e25cc56389d912f22a444d784db10f2287447a88430eda1ddc6838583080e2524287804d0cf2330a488c93311f70f0c408c46b0a051f360bd81db126620d41e1850319be11ac1be848b0b921f340338085168e2c942be47cd82f6076c49983c30a06337c1be848b0b920b1c235842f176a0d9426d813702ea2ee441688350f7e1f743e68b470c2a0604403876d10a225d44bc894919422b04548852f0a66161c2c18585146229e45668aab17ce2cec48f871f11f51f3609b89331a961ec43d7876d10a21c2c39a8181129225d44b9852d15822b1c5188a390b7e2e9428285748b932ba4115872905090d9649983c301c603dc2818cdf08d60df4245848906c90b1e2818e0906f9076e0bd8bb51b8a29ac505897d03b6172407b8b05176a37140bd8a6b141625f40ed85c901ee20b441a87bf07862e9c16388791b0a02146918610858f20d45d38bb51b8a29845608a311b3605ec5358a0b12fa076c2e480f70b7616042df8a5f158e2b145328a9114461d840ba8bb9105a1efc3ee83c302fe04e4098812b058e18446c286ad0a16142440380070ad224ec4a38ab514ba284c53a853f0f722294473881112310b1e1638c6e8b930f0c2818cdf08d60df426e848b091204dc0c180e306cb0a040dd8c6683b72ed46e28a5f158e2b145328a91144629ac505897d136629845608a310ec2366c0ba8bb902f620b441a87bf0fba0f0c432887103b603dc2dd85bf0a0a0d942358d85026e136c60a817f053a08f41208067002e00fc003833d127e1fdc54e8579144e2f9c28385090b2e118e4238cb086cb14142c080f7058e019c04285791a46150a163c17f025204e4300852d0a861ab43e641db90e221945da8dc514be2b1c5628a651522288c51f8a6b141625f44d98a61158229443b08d9b02f620b441a87bf17720f0c0ba81db026e136c60a829d030608ec26d876101c603a41408287037e1d0c37086f70dea0d942fe82c70fee150c033808508d60cf21b2c26909b604dc3b088511af2179c48f89210b5e161433c88eb1a36370c351864e858f1f742fe852d0a861ab42b285070a1232c442387b9195e29c448e8a9d11d62f3a0edc87110ca2ed46e28a61158228c46cd817b105a20d43df87dd17720f0c6c281db01c6042c6c784630b7e00ec2828be7189e0aa62a4857883b7076c27b84e109ba0f7c0de820b050223e437d85c883b70f0c27d837d12c20d4c18187f7074a319c00581bb02e20b1a0bdc17b105a20d43df87dd176a2ee41e1817503b624cc4688c53089e0aa41b288f581ee1c8c0c3897512e625dc5608ac7155228c44ec89c70b7616fc3b487770c2a28723bbc8510276161463e87b914e62a3c4f585a5894212cc1eb436592660f0c4eb42a9878624cc2818c53105a20d43df87dd176a2ee40ba8cdf09ca137c27188f507be0fcc1fa82a905e2038c0858d8f00760d945a3861517ce04ec3bb8a3686cb28746fd813b0b4a06044ba8ac114622f9c58087290ee2094c38442f1840e0a041278364855312f438587110e3e082c14280e31b1e0aa401d87ad0f562d1c30a8693100e214409d818112f225cc4bb8a91158e2aa455589d914420a4446683910ad62294657834b1675076e0bd83c305e2076c0408c5283b70bc40ba8bb90d622ed46cd879314d6282c4be817b105a20d43df87dd0786))))) (q (q (q (ReplayFast.packedGroup 6 0x162c31849b58d621d843c68be514d525863de87bb108102ce499817510ca24ac075883315fe20ac25a87610d6202cc4b088ad02721e445358a6514162a444f189b312fa28fc4d087811075268609c876109b6214460a8b050bca31e405d86ef01e230024b0c6b10106375c3c88a6b14ca299c5058a9114d227345118aad1076201c2278569119a0c9429689459142316a41dc2fb067a0ce467c84f7161a0b8c1d0811b006620ea456c5430af215f42e0851704e717f433f86da81671d843588067115a1d8413980b30a860fcc64880530156146c013857504161cf42e2872d128a18e21f9c6010c0a17042cc85750cfe1dfa139c06701f608046eb82fb04e635fc27d87a307422c34013848f06473244140427385f62564274817b89ba0d8a07dc8250a8604342cd86010bfa0354143873d0b9a1cb431c867f0ae903ae1e1817b01f603ac25b8871046708cc0ed40eb82f603ec4168bb517720f0c0ba827310e2189c59a861718a6366c3588807010e113c191879314c229ac5328dd11582282c54880eb14b6266c5118217043215a42b58ccf04d214cc68f8b3a8647140c629811519be139426f84e308f20fcc1fa82f084e705ec07d882d176a2ee41e1817512c2076c4c389a104e6015419189a58ee237e2191c7ad0f5e26943a54273878605ec07d81db130e2ed44168835064605d43598bb912c21c8c13943238f7e05e419149a182ea0f0c0bd80fb03b6261c3598bb9176a20b44b08723106a1efc4998865064609ce139879283b706740ed819e84e7080c2278a6b1416266c0338219130e201c1398dd0930f023c04d88e1001e041c0cd432382ba0c8c0cd8111001e15346ca4961822a067c0cd815b11c200a4013820705e220ee2478280840713bc1d681db8222238207dc17b105a20d43df83c302ea076c07d82c709b6080c4338627166a185c6cd87610d5a21440a487890b4b29ac5328a5f14162a4456389e3147e2b142f389210a5a228460487f889b30c8c5a4819d12c2067a198c111001d0c8e08381530335080e5dc8bb5078620d40bd80fb04061c8c19181db058e136c0ba882d0f7e1f7443c8a1d164a210c3b6833109b2201c41d819d033e038c083850302ee10bc1be803b08f62f9c51a8a91159a2aac490891f114a229c47485a519fa27b44678a5d0d4e23ee526863090770c8c0bd80fb0786076c5a481070336035c4d0850289b302943688b2686631db45dc8bb50e4620b441a87bf0fba13641d3819d033e2984071810702222b040bb8b33146200ec5f3432381f6076c47d40fb82f620b441a87bf0fba2ed45dc81750662219c3138b350c2e366c358879314d629945338a0b152229a44e6899b14462ab44f3844f100e021c148883b0ad215ac46688cf043200642968533114222043fc82e506460b3c4da89b91562297449b898701f61af24f3c175177205ec19886271b36185c59a8867105a20d43df87dd176a0f0c6c2828d82921ac43c98a5f158e2b145328a91147e29ac50589b314c22b04528875f10a2136c2f285e71242247c146829d0536161c2c185850a5e14cc20a88eb03562cec68d864f1b850cc60ba83c303b60cc44f38b7309db337c20c847907b613b24f3c1db1c19269631b86dc8663076c0bd882d106a1efc1e18c6f0fe2140c58683ad19be1224198819f0eef0dec19c433186620624103428d8e461db4358878914c229ac5328ac114162a4451889b3147e0a6c14e85e703aa074c0eb85a513ce09bc55a8be7142614f20edc17b105a20d43df8bb5078605d4499886510e2366c3b081db051a13640ce819f020e04440078b2f02b2017402f84db10a21fe43c788a1183513660338097169202943c781070d5a201c532819b152204a45978153147e288c4288dd10bca16bc2b5428d88d622e426c4203822a067c0cd88b9012e2d2406b80d5040e0a041fc82e083b724cc3b08d9b10e221940bd882d106a1efc3ee8bb517720f0c0ba86b10f1a29845358a671582282c5348a3114b62afc4d9899b155a076c101842f0eee0a34148826b00ce01bc03d819d033e24fc083896182220564007428d878605ec43889330ec205d43588d9b0f1a29ac50589b31336080c3bb882d106a1efc1468067033e0dec083811106720bfc0074777885e04540cf819b00ce04a410c81a104160a0437d823b01aa0a6c5be826509b60d4c4d0420382ea0f0c5dc8bb5105a20d43df817b126621944388d9b03b61d84358878d14ce29a45568a6b1416266c4d98a6115822afc52d8a310fba080c3bb844f052209ac033808700de01ec49f85430af215f428286530b7a1b6c2c089458cfe17f249fc5bb0b0e16145fd426b99fe086410b81a703aa254c2d2890313d612841358a8f19fa29cc37985890f711dde0ba83c3176a20b441a87bf0fba05ec49988711b361d84358878d14c22b045188a6b141626cc4cd8bb910ca076c101828d00ce136619f837b033d0a361e1882d106a1efc4328d8502ea2ee45da817b126621c46cd81db0ec21ac43c68a6b1416266c5308ac1134a13640a1813d051a29744f6893e89b30f0c41688350f7e21946c284db1266366c3b081750d621e345358a0b133626cc4f18a6115822afc3ee8bb917a20a6c14e85a5047e08f412081d303ae279c4f48cfd156a2a7448189bb139e239c179834f07150eb60ce819b020e) (ReplayFast.packedGroup 6 0x82a0b8c7f70a9225641d080d702e1317627d84bd09c2137468383df03a2378a615cd4b1bba2ba260dc6ad0f252c9e04280f90d5a061c546cb991a691d363568b9a85172a3405980eb051604dc26d874d01f2306c43c884302f221643e088310faa2c9c042818112e62b1c4ec849f096231f41c8839307ae0d1c1758c2a964f11ac58b84fd066e10846a2474d81d60a2c26d8137151a02cc0ba883315fe216443c89330ec21ab46eb8d3500ce0214535846b14160cfc4d9897d053a2c140e880f5167e34a4593428b951a02cc075817510ba21e4499892b0d5a34d45308a6b1582282c518897d051603e438c89610b7616046dc846b18b631742fe860102ca304c007833f067a00cc5f4874d1bd531762a886870d1a1a043018cbd02ca003a62dc09105f20cf2145c17510ba21e44998a8d0d5a34d45328a91144629ac505897d016603ac4198aff10560a2c0428807030a061c2b4812901c603d4296860102f6166c2e283031893003c618c1bb04150a2e23582fb066e0cf43c183f91826166c0b286010c06152c3bf828b161f18d436b4a8d816603ac546886502f2217441887d315fe2b7436887af0bee15d2546c0eb161e2a3443c8c1b926624ac56ec76115b92f9638c8bcf9c261e3a5d2c76115ef1c646f64a8d81d62c3c07c80b310f224cc49587610e3225843c78a6114d62b045058a3112fa16fc2dd85050b022e940c3818300ce04a42bf860315ee1b2c35f86390e021bd425a8a8d050a06ec0688120974b11ac054833f067a15fc3ea82f917d21afc0ff8b3f07f22c9e01982e2961f02cc0758175106e20cc43c854312660fcc033857d0af21b2c35f85cd0b9e170431c85fd0e022a3625a8286922701ac03b80e7000e34d44a38a6114ba2b0453a8a790f7221f416188030f9d0fce2a1891307e52a06161880306e20c8417283810ff222844904501868e239c423891f0a020e424d5c5790b36313a489c1290ec230845cd870b0e3a34cc6278c9101aa0a1a405c46b015226d419f857d0af20bf417f86bf0a3607fc17183f9167d0a5e1a385850b7623fc40d40b39226210c54680eb052e03e405981751016020c35989ab02721db40bf897512e625dc5608ac7155228c451c8a211af2179c67985870b0614bc2998cd916761c2c44d87ad0f6232ec33f863b0db926ae041884301f205e439887c110621f5409b84db160a30144bc897312ee0d1c1a18a91158e2aa44cb89d914420e4c63f87b914de29cc55a8a8f137627ac4d584b118fa0f5a4d5c2e5066e10bc10b81d503a60bca405c913103a210c075829701f205d454081390eda202c040844f10a62524650897912ee16145488aa9132e26bc55589c719fe26ac5d387bf09b630143ee8d0703a60da444e8803064d26ae2278cff0a5a1f043e985750d26085c0e98d5d113b1ee429e8c3114dd202e5408913103a2a3414b80b301d605d44058067161e2c9c586845f0d861adc58089ab06fe1eec4b0889d11e22ca448749ab974e216c3e987d50af20ce417c855290172a043b68139052e244c40e884301d603e40bf897912e62a4456389af13b228e42f3880b09b60dfc68383930fba07540e981d70a7a0bcc50c8a5d1381202e14b8a810eda04e4489884301d603e40bf8973158e28e42f3852d151a02cc5d388310fa615d43618b01096a140c39489ab16191f7e3ef880a9503244c54680b302f2216439887d30faa2a040338081161e15e419c84530a8a0c2a540c0eb01662a34489873109b604dc0bc87d510621f04421829701f205f44b98ac713b2127c1c88393068e2a042588c7d05d630b2540c2e501d60cdc58684b51a961b0c58087291355202e3dc880b14da2ac45404b3385d60b9c6164afd89b6214463b8d1495ef180427483a50a8a13841844a8d81d60a5c07c8175151a244a56ec7191aed2a3642186b10ec234d45358a6514162a444be8a3f160a2e9c42e87d3027205fc2f38067010629c6296857893f31c643c949a1951e283a14bc0b3052e20cc57f883701d605d44898843174e21643f784b5134126d62bc833919f2146c17149a18eda136c09b87390f5a1ec4349867f168a18d438086dd050e038c2e7810d0af2019c412817d089e25e44b98a91158e2b344cb89af13b2247c10c8cff05362f441c880c50355244e0598878852f2bfc07581750d6234d414b887914d603d45d38a0b12fa2c1214bc1750d622bfc41980eb1a6a29ac5328a0b1522278c4d9897d147e21e45d389a110b105ee300895909d2166c0bd40b381d605d4499892b10ca02cc25a80f90d621d8438c878d14d6282c4be896114c22b0451885bf0a0a26d414b813902fe020c2bc857f0d021b6c2a986570ca20024006812104150a5e3b087191aee03e4358878d14d6282c4be885314c22b0451885bb12c226d42c085bf136627e44208823052e020c0bf81290c02180c274868705f2154214bc0f90e321ac43b0878d14c22b0451885bb0b0216fc28285790a8215fc36d86350efe180c09486510cae299c5348aad14d6282c4d98abf052e0a1443e87c5047623144818913053527e607c88530f821f542c080f906720be414b808302fe04a430086030d0e154214bc5810a0a1d842bc857f0a821b6c31a863b0cae19443bf820b050a180c066823b0252048414b801103a6075c2898a0d156224dc52289e7800e)) (q (ReplayFast.packedGroup 6 0x207460488410eda35143e0870b0e6a1ca431c8cdf0cce12f451a8c7398e616ea51aca3514622a445608acd143e32c4283856a981305d42768730831302cc1f8818901c605d465f8db9100e1acc13580670a921d8438c878d18123744276885c87e332fc6dc879b02ea09ac2a480b301d6066c02983f1001e009c6eb81771a8a1ca466f828109ba09926ebc19b1b9b13b40af4db981d615244b0826b01662df404c810503362cbc6c1cabf02a532fe13580b302ea029c65f8b2b1abb21e4276885a93cf279c1eb4cbf8166023c65f8d1f1a5d32fe059809b02ea029c135819b09da2cba55fc87906ff20741bf44ed89da140a135c549016603ac0ba89331256219435887190ec21e345308a6b14be299c5608a0b158e29a452d8abf1366266c5628aad04d60fc40cd84b5181329845608a3101c616ec2c08067020a34bc5be8059100e374430043f1896a1ac438c87610f1a29ac50589b31336019c0948bd114c22b0452d8abf14be2b1c5628a6714d22ab41358a651522288c51f83f109b60a6c11d8df30e321ac4679828c87e304a40338b2f02be004404c8cf3089e201c148821919fe233c43f83f1197d09ae03380a7011e026c227800f0522085c10c8cff03aa30240cd8d2f1aba09aa604c0b7025205440a984db10a20a6c658891f034e06aa2b8c503044e0a022a4c0b30ae2152457f883701d6360c6048db89b0b229c4664c09969204240cd84b50e7230226c1c0b30ae205d441b854915fe03ac6c28d831b73067c6d7c4b5022d360e35687611b06136c45c8b49100e04240cd812902a614044288bef0e161c746044bef8f12299452f8a6715222b1c5348a3f158a2ab42f28921123e1bb468d8bee9b0b02cc2b8854902ea1ab43b08d8309b620dc41988651b0a06740cf81170226042438e800f0f1a056402e805f14be21443fc8d89958e228456289209b0b1d846c184db169204240cd812902a616943c84d838d06044c0848b2f1aff2d240ce4683833e066c0a88b488a9320cc052819f0d06044c0848549001d15c641b85711a3f12d40754683833e173c2bc457195fe02cc08b819f03361a0c49987390f5a1ec46048b010ade15c437e8b708d0702cc08b819f0336014c094806702ea20dc68f84db15fe20cc35887611afe029c04d8683089e003c42180b701aa0a1c385873d0e5a1e3431c8a6b14be199c5058ac713c626cc4cd8ac518fa0a6c10c81ab123d35fe3b086b1022e067c0cd812909b63024385873d0e5a1e3436f863914d6299452f8a0b15222b1c4d98a3f158a0a6c14e823b03a237cc6b6c76109b621442ec89210bce228429686909813014c604800f1ad3009c1054c0981b203542e988d30cc20a0a341c0530252045c04d800f02a6035442882870e161cf42e6872d0f1a18e45358daf0a8e1a0c50587f913c6302268fc0eb016605d441b84b51a3d35163d687b10cfe1b74691c6351689347e08b819f033605445978b7d004e082c140872d04ca0f6c1ee84dd08f213ea687c7611aed33de4188ba710f1279e4f589ed151e29744a18a4d13cd33263568ad684e71734139857499830bec19b833d0f060b5c3d142738e7a17141394c6781f206044ba897915822a446b44c5d8a1e3302405c4dd06fa140a145c1390ebe1d320b8c1390ebe2f92059c28b02e203ac07c813901661db44058b2b18ba21e4421881d10820dfc3e087d30faa319c5f28cbb010a31ee0c08949194225d4298852f0a66161c2c18ac11676321c5188c7a99771b443d78df118ef1a1c2ba4c6788d60cdc1cd84fc98bb202c595828b0eda05c407580f902722f94499480b85161db40b880eb01f204e405981750f76258449588791022210c5d387ef10162e24042880703022524650897512ee14bc29985870b062b045548b3b146228842df856b0e1635525c4c6d10f621ccc570480b89b61db407c8139030635dc4bc89730e2a1c6c5488ac7159a26bc4ec8a391242305463c85e5114a370a0b8c0eb02e220dc14580b302ea31744058811010a2e225f7c8cf085e140a5c4c76d0272136c2808851030a30144bc8973068a2a445638acd135e276451c8921123e341c63e83930bca229447482e90b2a079c513898d953a2632405c83318ba21e43f781710fba2bfc41b828b016603ac0ba880b17121b445f78c198b9a1ec25c4c76d0272136c2808b891832019c3c78d330af229ac2828a0b1226343a62ec17109b605d441b828b0eda03ac57f8833027202cc49988650b4a34d43c786ad1832202a2d2c8510b4930665c4806b00ce214426d876d02721c3c38b8c5d0bce14b46608d331242306469a4c5d90a2136c09c8a3914862b1c5058a5f13c626cc69a8c7d1a0e1a5c6614b8990a2136c3b68139030a2e6c610897912e61a5c351870f15222b1c4d789d91a0e31f41c982e91985202e23580a910161fdc19e417195fe20cc41b828b027202cc075817510b621e4499876102e21ab469a8a6b141626cc4be8b89010a2e6a5c4c46b05f60cdc19e878305ae019c67a87a302fe12f407180f517120a6a0b8c761027231740338c7718ce13dc0b8857d0af208ac2e685cf041531de07a871d183e348a633c76109f612f427084dd07be06f4292823903a21a4c14e8b07960e34d262ec761027206145cd8c2112f21a4c385871d152226bc62e84f702e215d469985cf044e) (q (ReplayFast.packedGroup 6 0x2f7c3a78997135e086413482c789b60a6a158c175024a0f241e683bb0d6236aa135c95901ae0d8a0c9c2bf064d062e0eb875b053906260f0829c824b062459587dd106e20c4092887110ce03ac0ba818b19be12f440581930c4e2cd430b87610d5a21440a4826b01fe1c6c3c88a6114be2b045638a31158a3364452892084d7337c40584bd0a060df4246848b0b4a37043ea41938312062c092887119be202c25e8b2b0fba20dc41880eb02ea03e40c98137160a25d44bc897315822a445638a31135e276451c826b168e18543b688511a0e0a6c2f38393009a1044120852f17ce1c84661426b8e36343a0c9c2c70a06337c1be848d09161f543858d0f0e75062e0c48b2b0fba20a441b8831024a21c443380eb02ea09ac3138b350c2e1ac43b0879114c2297c5608ac71462294c0c580ff0e3615c20c5c503085e337c15882970316064c0828d2f021e0c0c276845f05fe13761718338860713741818d808563337c25e86b10ec21e445338a69155a297c5638ac514ca2a445118a3f14d6282c4cd89b30bb21cfc39786df0c720ac42ea81491ada074414e42b1900e021c2b488cd042e14b445081d10d210a5e20c82870416122c1fa83de84d7062459587dd106e049443880eb02ea03e41358297168e1854359808302721db40bf897512f22b045488a3114aa0ac42b8ccd9114a075c297867c856325dc5548a2112e62b1c51c808301f21f743898721056217544288ca1195616b444d42b181061acc227880718d90a5e07c828d0e3629ac6878a0b12fa214c2ea426b831220dc07580f9024a21c40ba850319be10bc25e826b12f22a444cb89af14ca0a345a386150e761acc04181390eda086414d81a104760a12146c6b11a6909ae4298b050ba906260ba812510e209ac0c4828d052e189c30b8719058e1ab43b0878914be2b1c56284db0292214448f88e717de201c4084297851a0624135812510e203ac0ba82c7056204dc30a876d18ce0214408428d831209ac0ba812510e2219c30e88330c3e183435687611a6a04e416384db0b4909ae0ba812510e203ac0c482970ae2189c30b87610e3209ac1468a651522288c5358a0b133629845608a5b0d66175440380871ba203b455f428d84d6297c5638ac50e321d8426d885119ba0a3255fc6b30a0617542178807010e33fc10b82190ad6074c1348c9c8ae305d4075812503120a5c07c80830d6621c4158861502721db4633817f0a0625d44bc8977085e2b045488aa91462265c4d789c7144233fc10b8bd119e6074c66c87110e3e18c45238ab513760bd42ea880706490ac656e8b270ba90a5e30e861f0c1a020c1454189824a03ac30d8b47166a184407c8170824b152405980eb03120a5c55f8b2b024a319467b422d8f621eb43b78ae8824b2afc59587dd052e1524075818901fe0494059817500ce22e405288071a161db42b8822d103a141c2848cf702922144158422d8e161c6c3d8822d0a0515c640386ad1aaa1a6c2b8870b0e6633642818cdf145e10bc25e880b158e05246fb4abf81d612d40c445718d261ab43d7429781d6062413fc4b5125506260928549016605d40c482971062140c1be8cdf091612342b8819d033e038c697803b00b61f54385873f0e5e1cec13f86391a06199c6f987610d261afc6398b230f111f564878af9050915c60458d2f0ae10a5e0928189058e03ac059854912c20a5c0ce819f1a5e2afc0ac45118e161c641cec6d10f610a5e0458b491a5e360c0cd4189824a152405980eb02ea24cc49587610e3206241ce819d033e04a40718d2f0076055c0ac805f09b62144699878914c229ac5328a5f1582282c5488ac714622a1c4f18a3f158a16ec2df85e7052e24842c1850918b90e7638c876100ce022c5a480a51a5e201c356819b0d061e24094815309b629ac4288dd11416278c1b68390831322e40ce87d5033d04960598189033a067c2a480eb0a2204941ce8b2b181231967028d0a98130e745958189016606740cf851117550e7607584b5024b05d40928189016606740cf85111a5e13b40ab432d8d261ac43d84125831202cc0ce819f0a2203342a480eb18120494017839d065a0ce21cec0b30312067c0758549033a03346048125005e0024288896110f22c5c19c845306160e72604c189016606740cf87d501d514460718549016603ac0ba893312561ac43b087190f1a29845358a5f14ce2b045058ac714d228c454389e3158a2ab4604844f05220a5c25a8d2e852f1c643b0812902ae056426d8851052e0e4c65885bf0a222bf2604c4b50fab34bc087805d067233e43ea82e2946b14cc2b4481d8b7e338c2b5426b8ebe33b20c4c0670a9202cc075817504d632fc359818916561f7440e80ff1812201c3cd8dd3033604a46e68e030eda28d46e8878b1a8a2ca466f8667097a336451b8a3114162b044d98a1f0f6e0a742b581d319d1302640e854901d603fc0c48b2b0fba05d465f86b304d6019c0598b7d10f202dc421885910b61db40a48a3518ca351459485030cce10bc5868cd908f628dc05a83f0946b1c2c38d8d44903b0624595826b016605d42818cdf1aba2df404c8b0d08be0414245828705021cfc0e6418981d612d40c443f1842e08640ea81d3034a068c588418981d615240ba8cbf0d6609ac03380b31b72201c1f880e31a5e00ec0c488791086) (ReplayFast.packedGroup 6 0x1c619804d07e3085c109844703710c0e30186050b3616642a6854b001e18e40e4820a851713940b6827185f6256207dc0fb1159049609283c9079a21cc43a830304e2019c0428cb70afa15fc3d887af0d0e196437a863884e309c41818125079a03ac14580f9077604dc43a887302ea0fc44188b2b0fba0fcc0c08975158228c422f86930da21aec630874f18bd117e1f987b10f5e1c2c59486670d0e33645c443f3845a32a43938ae887e309c41818125079a03ac14580f9077604dc43a887310d205d44b083f1030225d45608a3107e6117c3b68c5e88bf14445d18cba87e706044ba8ac114621a4c3d887af0e161d3c2df85050c7e32ec34d850915c6213c63d43f1845a0fc43688ae90d761e5437b86030bfa017c2a843f1896a352a181c125079a03ac14580f9077604dc43a83c910d205d4582897512f225cc4bb8ac115222b1c55489d5146229e45328a39138e0fc4033808507e620c459587dd06061d7c69a86930d2e1a8c6ad8d3308be321c282852d10060b0c3e785e706e2230c1c0831e87e71c643c985bf0a0a356a1f8c0eb024a0f3414580f907762c144bc8a9114ca21d41e4817507e205c459587dd1a6a1d7c07c8b0512e62b1c51c8975158228c409b86930d5a1a5c351845f07e635da22fc5b90bc21414296857487e725dc55489c712ea2b0453c85ad190e200c16187cf11860c9a1f8c0eb024a0f3414580f907762c144bc8a9114ca25d45608a3110ea21a40ba8ba510622cac181cd350d261ab42a18ae11a6615d428286610cb216fc2dc871b0b021804648820a85630b9c192428b84e2049443a8873079a0f2443483bb01d605d441b883315fe0a2c158830300ce021465b8c190afd0c0e181813707e21a4c3688807030225d44bc897312ee136c428876d15822a445638aa90a0225244ea8acd13b2271c510852d15020e4c2b58cb10a1a2bf21f8c7b106d712d439c4303845a2c6435d82c78ee61eba158c0e301ea1ce43d887ad0da21b1c5e68ae8851720ac419883704e204941e683bb026e21d41e4886901d605d4158828b00ce0214163875f160a25e44b98a91158e299451c87910f1e1a4c69983f10e1e2bcc2968a49016e179c2f08a9d1092289c2ca42c780d601dc04280670fba04dc2a18d33065a15f42bc85fd0d961afc2e685cf0e9e18e438084db0a020b1c3c68a6b14ce282c53489b3155a305418180071286251c5478a5d13d629d422f82910f710c0e11e8286858f1c74143428b856205d441b8125079a20cc3ee83bb026e0f24075817d12e625dc5638aa91472271c163875f05160dac61086970d461c3c3188a471492293455a8a9d14ba284c5138a7513da0c0c1a383450f72165440182c30bc20c84027853c858f0ac409283cd07760b1c09b8a8d02f90c0e24f8973158e276425883d709aa0b9c1c542b182ea20dc09283cd10661f7413883bb026e21d41e4886901d603c407382b100ce021403580071276250c4a38ab5151e297450989eb149629d4181875f07e21e445358a6514ce282c5488a6913c628fc556845f05220fcc3dc853d1092179a22fc4450872127c1eb43f385221ee41a388490bce0e3c33b831711990fc634b86a31ab634cc31885170a8e1b8431c4303810a019c3ee81370a8634cc19685790bfa14143a784db0a02244a158c0eb024a0f3407380f102ea20dc1dd813707920ac4222843907e21d7c1b5818518421a5c35189730e1e0c0a1f8c125079a0eec09b82c7173a03ac09283cd058e0f240ba82b10872111441b83bb0e2e1c3c07380f1026e06145cd89730eb60c0e563863113b229345258a5d151e27b44a183d7000e0d0c2688be2856304941e683bb026e0ac41b5830317390dae3af8b9a860705d41588837024a0f241b58a9115560a44387871701d60f3407888330fba0eec09b8185173625cc4bb875b158e2aa4318895f13b2271c5108a4b06062a3c4038a0f18490dae09283cd077604dc5ee432d8b8226aa181c3cd01ce03c41dd8137079218c45238a4d14962ad452e8a8f142627b44a1853b000e2e7c174836b057e01445f1840d09a20f5a158c125079a0eec09b82b11c2a0b1e0ba86ad106620dc138812510ea0f3443483f2856305d4351869701d604941e680e701e220dc1dd81370e1e0614318897714962aa454789c71286001c1b78b9e84e304941e683bb026e21d443983c910d203ac0ba8081089e0ac41818837165603e44fd897512f22b045488a31132e26bc67f82c7093a09c410b821907e207540e981a5034e068c1a289e71a2d09c62278081026e03e44fd89791522265c67f89771552271c4d78975158228c43ee86930d661aac13889050a8615d42be8505005602ac2de80531aa509c624e870b0e261e9c318874f149a29744f6827109aa12bc1eb427184e20a6a163c1370e760cb41634303856204941e681750792113c04083bb026e21d443980eb060603e44fd897512f22b045488a31132e127c25884b519fe0cb410b821903aa0f5c4f289ed156229744bf8a4d0d7a117c2df44ed9a963774580445f8e221c7c318432d8d261acc19687af0e161cd439485bf0c72141463b4303856204941e681750792113c04083bb10ea21cc0758303096a04dc4fd8979152226bc4cb844f01021ce419682c78f5a08643a781a1050a08ec1634303826e03d439c832d0f5a)))) (q (q (ReplayFast.packedGroup 6 0x278c51f84d5155a0c9463c8c7d0bca233c67e85910b1e345208dc2830ba6094c431410d8c3e2b94419815d10b2066c08981090a1a153400740fb82ea20dc4158833024a03ac07d886710e221d430d860d0a4612dc3ae832d04e2188207dc1751066049407d810d10d2219442d875d0276188425b410d81f620dc14583bb0276043438e8a08821b03ec3ae8175106e20cc07d828b07920eec09d839901d62144086870b0b9a0fc439e410d85160eec07d83c910e605d40928837106620ac09d839915fe03ac08686330c6e2264479845509fe137c27183df037a082c1ff811b05bd1156092882b01d60df41288dd4821b214409d87dd0b5a038c086811b03022524007897512f225cc4bb852d15822a445638aa913aa2b344ec89c7093e31f425883d713d62a3c5398455097a140454087b888ab07ac27f828908aa017422fc8b50ff10e663ae8780851703ec41b80eb051603d438e818712f22a443ae8dde851703ac14580fb02ea20dc4158aff1066049443c875d065a117c38585cd0e5a1cf44798399027621441f8c3f10d5a201c6f38789179203c407385a50a66135c269800712862a3c2a3c4b1188d0fc62a383f0873307bc27284fb06fa09442ff80b1092a2e8434383990ff1117e3ae832d0b36117c086811b06c20b7c3e6800e88bf16f4143845f04a6093c2d445c783420a0a2dec2870b5a093c35f8c4f15e516b61058287037e18fa2cdc4e509f60df41288285050e06ec10e810d016215c60b3800e865b1e04094813b09ca0e944ac8301191a09441278362851703ec0ba883715fe20cc09280eb0eba09c414580f50e3a307c0bf428b84e21d74310846b0b7a1c2c2e6873d03de0a2c19683f10d5a1e242d284bd09f50fc635f8574865b1fdc3408de30f050a2e2728cc084e304a409d84e504e103ee57f8833106e0494075817510b203ec1dd83c905160fc42918543065a1e5430085cd0e8d0fc62d6828b07e2166c2b887948b37171c086811b0a9618022b8c3f10b36117a2a5c169001d14a62e7850d0af10fc62a1854d0a961cf41f8845f0a2f04346a1445f8416174c0df81bb0a510fc639e85c70b321762181c1bf0c710a2e25a85ad0a2e0c0c2b880f101ce117c094828b0ef21812181c5170fba22b4286844f0d620c0c28680f101ce0fc228bc6b10a5a150c40385170ad1148e07a871d199103ee07580fb106621640ba8837024a148c38585c50b9a36ec39e80f51992150c30087478af2058c627473d8e7a1cb431c45238e8e148c38e8cc90a861e5628d832d0c02173c5b845238a46171c086811b001e05a42a686008a47148c2cd86010bfa058c0b482a7001e1b7e0dd82828b37166c2cc87950dbe18123a3c0e301ea148c3a381630f2b05a4624474781ea038c30287790dbf1dec2ecc639037e082a291c54d0a9617640b185f3001e174c0dd8523050618fe12986388bb317642e986030ef218e40df85231806003a2ecc59b18911706272816d12b1146e2a1832d0c02174c0b181690a36003a2dec46b04e6043408d8c131b4a003a2d6c5c50e7a1cb46dd863884e709cc17f853b84160a1c0dd824f001d09ce2358783037a082a0bdc163001d03ee075817b01f620cc42c8837024a05d42b885430a7617142e682730bfa15d43bc86510e8d15c622786b1100e061c4bc897715222aa44cb8a651556271c10b879319da233419287170e1e1d64453804b198914ee25a88ad0a86143422786b106070c0c0be89791522265c61c82188a1b171c6488600860704a430286010ef21dec2e385c10c7234942ba417b81f605d4358883310b21f7441b812502f6061c4bc897715222aa45328a2119da1e4c3a786e30eb21c7438b8631148e292c55a8a8f1426283c286870b06051436358812902c605a4007801108be30cc002853e86070c0c2e3860282f722b42a1882502c6166c30040fb81d6039c07880f5106621644158aff106e04940ba80fb0a1a117c094817b0e7a171439686390ef6180a0bdc0f501e2039c22f80e302f60a2c31a82530b32234a22fc6b1173a1c5c387845e8517201c35885170ad214b42b5844f01ce03c407a812902660a2c302800718361dec49b8a650c722ac4548863b141a135428a4517889e1ac45108a251552282c4bb8a63139a266c0c28ced0f260c9410b81330dc61d6438b851185ce33120bdc4e502da2c740bd450d81ea039c07880e30fba22b42a1827307e205ea26aca7b139221f440182c30ed21f3a1f8c44f0d620fc45ce8793025204cc5308a670c02001c5608a690b02251c5438aad14ba0a4453a87b9068e211c65243f1889e1ac41458b9b1a6205a46b480aa85171c3c38b86b1025204cc69880070f2224dc4a18a6b14ce2ac45478a0b14d225fc525899b155a18c410c88a503722204464417b89ca05b40bd84fb04160c041fa847881f703d407d86b105161c2c39e85c50e5a2e7431c81290a961802145c28b01ea039c07880e30d621f7426a8b9d183604a40998a6b14ca0c0c0038a0b15221de43bd89371276266c511863915622ad431d897f141a284c61983f10a7d135635887170e1e117c09481330606001c3a7893712861e445588a8f14d629944bf8a0d1496282c54886311336288c61983f18cf20fc222fc6b1173606143ac897912ee18c45488aa9149629144cb8a21151e2ac44a18a0f12fe) (q (ReplayFast.packedGroup 6 0x1ab40848a67010a0d8c3ae8ced14d629945af80b518462a121b1ca8109ca04245338085100e172c2a4860d0d5a12dc435875d0f222e6c5358a65025204d40978b5f0746308c53d83a512b2061c679824f04a20d8c17280f1101a0c844a582c30f712a060848a67010a201c2a4860d0d5a04ec0c2897312ee2e5c5bf8b631b4e0bdc69b8a65150a15a42978a8094cf172c2a4860d0d5a04245448a669517139423584fa951304242a4860d0b962a24356813b149a019c041846b067a1d7442882e50f2229ac4ae836d071d2a263568a8914cf1d743c88a6b016a2a2c235808314cd2a2e27284fa95131ab409d8183172e299451f4a878ebe04e47098790950b201c227856b04320c9c3b4864b003e0afc62045cb8b961522540c80702761ab4536875d10a216b43c48c7d0e1e296467e8c0f14ff11144674a0f868e31aa2a4c109141e152453ec08501f529ee05881ef0e7a0a1a53cc1ef0ef60aea53bc1eb001d29d63bc877b0c7129ce058825114df0df427d4a6d925612da2a4c549176929a647588e71859299e2178b0d043209440d082808a93283c2a48109106e20cc07d8aff00ce020c235833d05fe299c25a827388d60cf417e827309f61cf426f81ef1a520f7a533c4b50a2d29761278c1294b721742e04a598e2e1c3c3184a578cae1b5a52ac92b18a517763ac86308a2b308c2b44021810a201c3568a03140a281c6d382f71a6e2e5c5b583270ad215ac2018791004219c42ee851494a70be40b3895894a31d643a989ee949f09441ef4a4d8eba376a525ca1317b1292615d8a0d89160ad23d9c0e716291456003887b1426283429f87b3114614544624a47800e26ea514c1bd07bd187e16a8178848b263c46688cf114e22944408d1b188e079c12282988aef04a40c1411b8256039c0c141098c3e28a408d8ae5011e026c08488e1033514662a2851888af24bc22b8b190d721dd43d744578f621eb43b88b3882372ed408d8daf106d046e22b861f14522ed45728c57033620dc470815d0aee009c25a87391056046a522c1e905ea27664aa898e88af27640ba8bb508ae29062548116947f1d743c844578c3e28a422b815b033528e63c9871d106d115e22b8bb494630cfc16988e088af276422b8a2b895620da4f4c48f06c527664ec861f14522b9403380fa93b3187c4ec8837106621845d549d98c3e28a44ec86ad106e20cc696885913d11ad652b86b49453283c0924a2390963372510c8eb123d28660cf819b01362cba50bc39915fe2e9a28cc51902f12856125853d12ca267a507c837141712ac5da4a09906e20cc4308859073127f6382828293f71dbc59c49f391f632bc6698b1a93e3233c68d88cc8347068c03e8218888f111c0d2c1a5043127b629885de93d7121c12549e990c221e24f3c44909e505de004800b02ed152641b8bb5095615224f2c44916d9278e5a4819e855320cc2e782a889bb33e426e4945864a251446649dd899615b24ecc44d089622e457249d5895612a43a04151833e066c0a88b7c93a31aec3d749cd8c6618d43298b450f5127264a58a2d0b2926ce3d887ad0dfa2ce2304c2fb067115de02989b2822718242a285768213044c084800e938f23ec55088aa937f019c0cf464987260c946d389dc82a705640a9800e8a2b192428a49bd830e061407380f102622eca4dbc3fb170926ce015800e9357066c0cf815902a626a604d800e9337066c0cf815316f9170e34f8599914a23322bbc6010b32170c35f85769327017419e46bf8d961afc31c45198a3215e24c4c9fd131126464fe899291f7297447d498794ba28aa4beca5d143125e652e899092d32a3c5144965951e285a4b1ca8f136d257e54789d092ab2a3c4df4951953a31a23ecca9d0fb10f5e54e83d6929f2a745f04947953a28524a1ca9d1379217e55a885e8f9b2ad43e64007956a001a49dcab51565213e558884e926f282c4d4405194d20142489ca691481234e54888d28f6f2aa43db479595521e52310caa90c41206e560881a8f9f2b043e746f395821bca327cac10c9d008e560802291872b1c461480b958e202a33ecac70cf9032e56380ca8e8f2b1c3a3481b950e206a482ca8b1035234e544881a91872a1440d47cf94f21f3a44cca7d0f9d218e53f87ce8f7329dc3dc485f94de1ee2427ca6d0f711bce52d86f290172964379467d94a619f2327ca510c9d18c652786308fb3292431847cd948e18c220bc9f3082d1ede4f8841687af27a41eb40cb92d2032a028c96500a11e564b180508e8f257c028402392a2008a31fc94f004518864aa8022800f24ec003429389b60a4a2ecc7bb197117562268b648ba71eec66045bd80da30fa2d6c8511a4116a63db815a8b371a4c57d41db930e076a2c8c3ab15bd163e0428da08a9b03e46664523966a2eea286c13917810fee1fd87d889db13345a5436787ba0d9a117c44d045d138e1f38b3687e724b41f944d58c1e13b21d6c3b30ba9080e1df8202841b0efc1d641b7841a06da22ac61114390fc6492885e8733186c43c432d87622dca16fc3af19c90a2e1368bc684e31a3c5fb410d89ca0e9207dc0fb1a3e20da07dc12501f60f34086861f15ca20ac41b80eb02ea045c42b819b09de1ac4094815b11c2113c008809b004e00ac08d870b100e1d744288bc90a5e1e245358a6514ce282c5488a69139a) (ReplayFast.packedGroup 6 0x5745e981ef141a29e22e2c5c501660f344ea83c498bf0b0c1934a4183de2d244d4c24f0569173604789a88b8b20dc520860d016620cc43485c50b9a32943568c5f14fb02cc53e83c8994b150c2fe8b550ae9317e2668c5e993b261c58d4c7b97a632f263bca750c05145628a8a64802712ac0094ba3900a2e8a636c1bb1a0531a621784f298cf1d8409b8c2098cb1d840b68d308043112c194856d025a008262fc0b30e161e4c5358b930ada27541e04c5d91c207ac15a4c5790a21d742668d9f02761794521895d17260e442b6836d0781312635880a51a65310647588e913dd30fe4a9891c9443135c173864889a7134c5104bef864e0c941748398979314bc34e856889a308fc268829a96b3228c45382f4820720dc0818a41941605d24a2c88d1349174603c8b148207040c41b41138d261e9a081c0b3176a040c52083cc8207282c61f8bef022618745ac85d11066038c05983c907760494042880715f6040c3d68693089e1d3c49a8851027606045e489770a5a369c69b8944987f17445da81130c3a2fbc3d687b116021dc461cc4ab024930ce15f8445064d30960998117825a2eca089c113022e02cc1e684a90789044e0898836983f13cc705891c822702cc0898c09877612ac1d84b5990d202ca563c279167d047636686388227044c5638a2b02392b1e08980b3158e12a41e04ac7822629660598529879e2ed2089c113106d0ac621c82b08a3324e45ac86c103de10b44478d7c822702cc1e48a7d0225145e6c48b8c8a231b343608a750c72094c15a4113822605d2049c0930c81044e09281128553340c20e81fe822702cc1e483c301c614a428b803b022604ec0c18977172e2d8c6d38a6505521ac4040844f19da1e4c10c82170eae1d4438b8a59198a14444c483d103710aa629485170c36024c154411381660f24294851702d230240498519022514a605983c30a5204ec3ae8ac6983303340b94c09810203ea5fbcd37119914a630d80b3106621a42a1852897df21cc0594be191ce211448f4bdf8126059c0f58bd105121afc617825317bb06f41424bd19a060a240de8c2e8b331a6c2cc4bcd90fe1a9c4674bc7985e02c25e0c52f114a179c4908913159d008e03c8022966f2cdc6fa4bbb99622eae4268b1a974b23ec55d88ee97470b0c3e7463f96b618fa5cfc2890cfe0aea5c4c07917652dce24b8c2c929b211c4a64b71954e24725b2cdc90f212d3e1cc8320969721fc3274b37868a2c52059c0b317690ca60428328965b1b44054857c8693001c1a48aec964f37f457441038c3a040c57d4afd926a1eb24edcd6513b507664a581d9181d285e4008b2c929b0d1c473881a8e4b0ce419f841b061502ce41b84ab0165042609d876d09b617942f383931a0e0a6c37780c70a6214cc208859505e62534516410395d21c946fe40b3820624cc50b861d021221e441b883302ea02cc42c885b15f6314c542c13b010a06144bb8b631b4e0bdc5424afb9266187456987b10eea2c62542c69306d61eb43b88ae9096a2a1250bca2b142d2bce4a78bb107ad2b8e3498b010da2086438285c69567239c48f4a47948e0bca3b9c7731b8d285e081861d021224cc05986198c321dd43b88b1916021ec24e4ca09139201ac03b894a9413039c09781829393061c0c280e701e204d44a5483b8d461e4a081c103106d20ae0de84748a8f1084184410382062ed21b1c00b001a02aa081c3630206285c2a384ab1261151e1b1861b0206285c4308109096a2724419882b15fe03ec05980670a8e020441d49c986c6040c4328a16936b019c53842738e9e1d840b68602820709cc5da401390a204ec3ae84cd0f1e30845358a6512ba0e8c1078393072212b40c185e7009e02f400981028a6f14dc4528ab3139122b66358953188e229c48e472d93622b3a2e7cc6b163634441218b1487330b0415f8b1084e709cc41b84ab02e909ce08483630c3620dc4198aff115a26d41cc886101f602cc13945478e5a15fc57985cf0b9a093c143427380ce04ec3ae8ac710a22b7c0c180e301ce03c4504827300d233b45d985a509a6135c2a34a0981e2039c428875d00d6252c5718ae4936b20dc25588330fe21fbc4328aff06c6186c08480fb0166019c25b8081136922b641983630c36042450488590a8603ec0598067115a15e42e785cd0a352be61c989df135d1cb635f872d04a60a140de822b11e92b963c787910d2e2962571c0e7176604ec535895d0b5a31f42a34adf92e62e5c5a88a650bce1e442968d32958f03d45634add844a08842bf4511858206a4288831c8a33186c0498518958f1c745e742678ef6099a562c6b115ad0d8e1b18bb4836730bc0d94ac188622afe26484f2956b04a409c8c2f12b12ace47389189563145c29d4aa99316079a0d2c44303492a76617816107490d8e41b84ab06c52a460de8280951f304c00781bb04710d8e0ba836317692a364bc81e69513001c58a898b1bea079c47588a512392a0621a84c509e5040e5a7810293b327640f34a7f864e29ee6d3897694cf003c60982d3067d28e621a84c709e50d8e51583628a9308e459f868503fd0d8e092810906c6020c07d436386c61394084854901f60214235887109f90d8e08485490c1a0d8c35680f50276060c5cb8a651471220627d828104a20df22e5c88114fd0d8e09285490c1a))) (q (ReplayFast.packedGroup 6 0x149405884bd185e214459b838d13b60dc2618c70b050d2e061438b419a5e043c62e4b3786862cda49bcb410e1610bc033808700fe01cc218843d010a112c49b81f51b4218e437081f10626004c38a8c311a5e04546be861702b206741de84cb01f62c5447d813d068a1d6c5c04d7d80261d7c3c88a65041e125c6fa8b1511f604fc6d24c31802607d46d086390dc207c4618875f0f2229ac5328c35041e35f426584c1077a37d40ca8b1511f604a46d2c5870a5e17826bec287047635f414d4c318c2e065c61881529683021c03f8073086210f40428b4083e31a540f84da1837e1b3411c41f18d261a8411b82390c6206f40dd894b181e02dc23d800f03e20f7a6c4c485018a2c426c1c115050d2d06009893700ce10bc5a08d818ec21e3c5308b21090237d458a80bb018e16ea5a0cb41046e1a4c3c98a6b186a1d8462881291afa185c0cb819d022a0ef424b8d809afb04a460e813f077a2c540ca8df5092e045260ec4cb02920a6a5a0c1d1020107d63608237047207cc0fa8d7c926f004c38d893700261c6c689842f1682040249bcc1d0e3613c468984991bea2c5449b8a6b0f261e3c334875511f524de49b8c3504ee02e414d82950eaa1d6c6614c1d9a2618ac3508d8303ce12643c98df514c229ac58a8b0b186a307413b4d83931612645764d81827a2c426bec1bd03760f7c007847b016e2c426bbc6e30c8618c26b9c013025604e40988455162a03cc03c81869adb1d8469a86970f1e1c343184c939196324a6b4c61518c135760958bb29aab04840094d5383de08946a5cb290f55350e487881f11ed34e612882851a6706ec10e8571016134c645384391199349603382369a4305b415d4cb58822012c65a4c97842e31fc208804b192d346e23784fe9a2f1b244468b849a1f1b244468b8686b70f741ed800d02c20d6c54e8d73073d33762278cdc9a17208c4f44ce580d201d458a4cdd81021ac40c3821716c625da669c0810d622d924f4c0db13d126d62278081136a0c92555c081030929ce4968cde936b272c4bd81869103133c2b645f989562caa27bc6ab037102ce47c896101f21c2c059875d10a204ec4da87890d2637c432c87d315c214ac004855281671d2447c870b01661ac463b8792816702cc27b86f514ea1afc32c865d0afe15d444085f909f6088453940b38dee208431c86bf0b4e197405980d3050113de2fe860317aa017c627800f0376334c55584f705562cfa669c1bb016615fc018828098ef03e43858a6114d62c841d185bb0e72060c2c08651025231da3bec6f50ef93336217846b100e2332660c6f70b4d2b9e3b08137182a0a742408ae6822f171407b8499022e061a65fc5c501f2376424b8117830601e408b8c46977f201c042856a971f1d4c3ac88fa95ff194436b4aab8d7e1bd46f4822509f515c60b085709353058c4d44a7f934603dc0c18187025a04cc4a5801504ee126409b824c94b31ac42268bbe93f7033460c8009024126d65308a6b14ca2c841d1820f0b7e06042f38505136926ce5c78aaa91b301dc1608a7f0301105e5c7841685231e2469c8290910313dc1578c8a8f6f0ac45f74095812a15f239cc0f91bb216fc03385050afd1cde10f861d9b1e0a021b5c3470f71042621c82e7114e1eda081c77914ea17dc35f851d0ae902ce13e827b04a222041be82a11915004e6608aff002618741b5892f021202cc39b83c5079a040c3d687b113661b1459c84a911b114a61cc831c88af11241934109816627ec52c89fb0e7202cc09d8851099a115c3b68cbf1982020c602818512e62fd45bf8b510bca206429481089983004c30e836b125e1cdc36787b0997f004c30e836b125e1cdc25c4457802618741b5845693f70dac0ba47398e6e004c1b5892f0c3a1eb44fd87b08e6f004c39c8737016612b4515c4b507850dae059836b079a28ac1e24cbb889a132c09d88510eda13cc4ff8bf516fe2d6c686829b18f20e4c1c8893d1446074c0ea83450de232e6179824b17fa2702657cdfb18af1eb4604c6c313492bee02d800e906f19d40f4436b86d602cc41b8a2b07812a163fb833a906f0dac059883714b328ac1d849d18eea274241bca5906d518664a0817b82d205ea1b5c12501660eec1b583c9002624cc1e1861d0c322bec542883686d70dac00989330c3a2ed60928afc95cb14040f3436b80261cdc059836b07852b7e0cb81bb02a529f626282e7072529362518c46941b1d5c3a8883294172f4c64548d583de0ad2419c6a111f51c5e0f582b68e1f029436a857e8c37238405281968c1b093c6278d028027004c41b45959582311a009c0b30026302229bc25117a5004e00988368a3702943204501828e0ba41c9418d831a31b4470401381661834009883681f7125c6fa40139416004c0ba4021913e2e12009c51b0166004c07d84ab00420f0207dc3c90d5a021452640138a3604ec3ae80b3176a20cc43480fb099a004c6cf8c570b4a140438b870f01ce1e442ca869711a903ee41987dd0166146c09d8bb50c3621441e480fb00ce01ac03b875d15be28244e48a0d1436299452f820f16b617942f3853d0c5e14da506c9c915c9146e05988370a3618361e684ab0789146e5da851b095629f22e2c06d0266061228dcbb50b8a12ac05988691066183408183c901f60494040851a8043133401049d58ef6) (q (ReplayFast.packedGroup 6 0x376407c8975172e2c845328dbe9a3b1c2c38d820a805715f4015857498d3150c302480f97f21b7e308832c85170494009829b1c060a7205dc12501762fd44ff89e7024a1d8405d8bf513fe297c14589af172e004c36f878f1a8e060c07c8d9a8dbf06ec0058009169234bc68e878d0d2631a411c428b80261c6c3c740c7901e23ba05dc013024a00443b0828b18a20a747018e0b017613cc21784491b06152205dc23b0ec200440098a01140e2c845b587910f1e1a4c385871b0dbe074c3578bb3166a026c06380bb0afe14142dc46df801234bc36f4e0b9c16281c5b587910f1e19bc38a870d1a21380e7018a6b07462e4c6b68e0b89e610c421e8481188d380e3c8878f0cde1c5438688fb1a2235b45cb8a0509e610c421e84811be935b60c1818501d201ac5d94a9f802604943b0856d140a281c5cb8b6b030606143c880e900d61a8c4a58d6c85171d84092801100260a2c54f8e030ada04c40958a0712962dac6b687150f1d380e0948761024a002c0048013169215b45038b6b0f221e3c356871b166a37ca54fc28b0ec2049454f8d478ec200240098c630f221e3c38587150e1a1c6c0dd8d470d2600440058d5d0272344434a8c4f1bef18447054a9f802229ac52f8b9316b613cc2178431087a37dc2a48d5d153e311c24084830532247433d87e28a9306ec0058009169234bc2a4820b05020f7437d82649bef04a4008800b095212646fa8c471aba2d241e281110332185c0a2813f162937ce697819685171d840928013089213cc5038b6b18c604942248df309e6281c5b58e03024a11242798a0316c6281c5b587610022004c14c80c10f221e3c35286990e1a0a2c3188df70421380e0088e029c1715f4704c5431655380e0eb80450ec2004c67687910f1e1a943868d1117663574418813d166a2e9c1de8d5e9be7049422487610d5e2db25f5c1d503ae2bb45f54b7b80e628d243bc5df0bca012429e467d911223ec3e485830b690c0618083a506a60f7a286cdf3024a143422584cf0ec215b44ff8a0717ea2dfc5ad8b6b0cfa0ef41e288771c062dec3c886930d621ab46248adf814a15142a082a91a5e2b7a5bdc761024a133c6968c1d127a052442886a30d2e1bc45e283908cfb2dec33e8e038952049233ec1250a1a133c2b68a0716d61d846f9867d0f212dee5bd8bb89bfb150c6fcc82d106a1efa6fbc06f12952dee09288610a1b004c49187190ec22dec2864d81895613661e284d88a1b1d8409284cf0026248c38c8df3095a13cc218843d0892126c25583c5022a13643c78a6b186a360462888710a1936066fa8bfd00261c6411d8287050219743a186e10496000c0028d809be704940098df312461c6426787610f1e29ac1d18c35172637ac2798431087a126c6238d5d18a230840358d809be7004c092844b099e1d8427989ff140a281c5fa8b9716d637ac3c78d350e2a1c3434b8d110c62357414e8183030a00fc074894a9be3129c6fa4def81d22c526f5c07701e6061a6efcbe90679244604083b8886f10dc4884ddd864a0c743e382bf18592f1606284851789376e1e184549bab2ecc4a5898f145a37540f34d5d8262357235ac7cd0d69375e315850717b1375663e88510b2d37263568bbe9b8f142c2b54023848208f407b8ce91a22008c5d947db80da05fa031c0130c6e18d403180370fb614aa031c57f0af618443fb80630aa537061e686930d621ab40528b35033e067457dc239046e03340168afa9a771ee4469c8e70b0a21144694d13833a066c0478d2e935726ac697808f02b206724dfc19b020a35fa33ec6b10d5a029459a819f033a1ab459a8d2f00be3122222c6b11a7633b221cc46f09f90ee609b8184863323e457f41f1885e019c043807f00e6021418c81f10cfa3704009892b079a24c438c84390d5a11146e4878914c229ac5328a5f1aca2c8461a820f16b6371c4df86171baa0ee425084fb188e12f42728bb31a2604fc14d4dd5893e311c5d9858701da16ea4dfc08500ce26fc0ce8b2f021e12d40884dc78026371c6e884d98c2e13626e8c85109a6311c5d981410b0e17926e4c7610eba185c270c15d03390ee61dc811509f6065441f84e1165e055c6e44dcd8dee180a57ccaf9053937260dd85489b8f2cdc1b8849f01da2c426e0c08503e210bc6f7467d810a07c421789331bdd12e649986270f5d07d634d852f114a19f20f8c087085e112c0f881f5097212b4492893884c3003c13081ea8973021c03386d3010a12e411b4d4b83de18e225cc6d30026189c4978db909721ebc37a874a8d1724946a544b98da6249425c868b0f5d36ee26784cd02b507d60438085085e07c4033844b0da601fc0398431087a07d46d086390e5236e6313892f0f6136be34a87570f2136ae1d7883e8663041c1984da583d60a7c0078111032928363c78a0d0f2524de0ad883f0162041c0888a7683e3019c043807f00e6021418c83130862112c21e893703e2360e2548b809afb248c49c4b81895a2ee24edcb3f046e195c360863883e310bc4ed81f51b4218e4370825303e22e0439786f5168212ac1e28c31832a0d944704b81885e094c6be82531b062e043a78a750f1229ac4ae84cd186135f61de815b107e34bc0f58525178d30c64288b370719276e009870b0e3607d46d0863904a6360c5c08a751862038c697815503d6) (ReplayFast.packedGroup 6 0x150c2fc8b01134315f402a8ae08bf318d43b78d990a5617f406c8d870af117ce1e280130786112404084cd09e6329c5028a0701e603a45cb8b6b030a04cc5d98d8d0102382c3c786a50d32026e3a98d10805700ac2a1809b1bf1108e2fb85fb084515de2f785f30845026e01585430c2232042fc809b03f22caa206c44d0102334c66e8ca7171e103407dc4a301f5148622684f288470ad421182b889eb0f2452a409b8012026c69788dc83f307e405d80130e32004407c84f50a42020442986a50d3237b44ba8d65164216fc2dd86eb1a2226844b485130f6a0b0c2cb80c906e1148627a8693002603e405d87190bf200ac2a1854100161844627857689eb13d40fc801301f202ec38c85f9190200ac2a18541001618443648c4f037614845b785778afe147c53a857696df004c38c80f90d92184435f877916de37a411284ab09f52dbe009871901f21b2435f82530daa12f441084b7050a2194059482196de15b2290c5f91902002c627802b0a861504004861110ba05b4290857f0d7e1de41298603056a0ae441084230612364a27ac4f509560eea27ac1f901760f3c27a869318ee342e358817498ef32042fc802b0a8615040058611189e06ec63b44f5990217e40fc801301f202ec38c802b0a86150400586110d92313c0dd84f518ef15fc63680310a422b5614f828089eb02ec009871915aa2c8453087890e9e32040fc80f90d9206ec0058c4f0bf20f3c30886bf10d2094c4398a8b1a5613d429282850556373256acc810176004c38c81f901f21b240058c4f0bf20f3c30885bf0b7614142c0857f0d7e1de4434860310e62a2c69582ab09ea1492545cde9044a13fa364cad510a507e601585430016002441281f910ba05e416d86c90e4907e600588250c2231dc2bf86930176004c38c85f90056150c0048a8b0e9e07e4071802f0d921c940b686030b0216ec5908a610f2507e600588250c2231dc2bf86930176004c38c86c903f21e4a63bc01301761c642fc802b0a861504308851f006229d46a780f90aed2a2e0058825017617e40158543001218442bf8c77005e1b2443c872506720cfc0b6841b11ae2184545810d09ca342c6464c7780162094308857f0d2602ec00987190f1207e4364c4ab079107e63088879002602ec38c8c810bf2353c07c8a61164216ec2c0800b104a15fc015854318ee002c412816d0c0629d40e486c90072218416d81f9021931de005882500121c9463b80330415353e1e584ee8bf300ac2a185f90249148630885210a3e05e43df863914ea16743014d41824a0f342704c81896a382401545778c22004c28285210a3e16fc0bc87bf0c7228dc2ce83a30aee180a5dacbb50f521ca431c4b53989e1b442bf4781970e2e1420f88b6817700ac2a185410c222cac05d87810c72147c2bf805516a624d42558ad2976b1cd43d44b538c2215fc61c80548f0302ec308876f15a600ac2a187811bf12b8e394825305051e06015816f8a8617e205dc6110056150c6fc8b01165612ac5da84b50e5100de2558932805718440158c81006e2c043b780bb0bfa167437b87bf176a2cac2558834817700dc308802b16021dbc36886cf1a8202ec640869300160024421885d02f221543e085210af2019c412809b089e2cac3c084cd0ada280c5b184ad0e522b8c141894102de094a3c0c76f0022002c0048611002624cc3d684d519821bec07b8941025205bc0be897312ee2dfc5b1821703a20adc25e8d631bb500de3088c8100561a4c0058013006e05e4290857900ce027c412809b0f022d4c0948185172e29944fc8b2a96a7004c34980110016155431b86350db620c438c8e0b02e91e063a7801316562bdc41a40378c2200ac3c0809b006e15e43028d990a3e2d4a3c0c6111a82002c00987811a8f18046cc88210b4d350601a80270af11e0630880bb190200ac34987810bfa35042bc806700262cac41087190f7e351c41a4d418c2202ec3c085fd1902148441087be817700940188578806f18440158c810016026c0af815d0af20494265803701760f2c43c8d411c251e060948c810c2200ac008800b00121e0462786410d7e1de4092816f099e2a7c1db88791a832184595478182521d3c308802b0d26002c6a0857900ce20946df8a750f021b226a0c67f0016002430880370a3e29d431c86db024a384c0b787010dea0ec468ec4a905053206308802b0016002400987bd10b232042bc8505006e147c01a80311a3a350431c8e151b32353c2fe8a75024a05bc26780bb0c11353e09480130f7a160466087050506004c38d80f70b6e353c51b4d999b32181270ac611190215e4018819f1a3a184464085790062237409284cf01760f2a709c8790a1a235c6704d1d8c2232042bc8031006a21643de802b0016004c580876f0bfa33043828bb50506383c3d64609876e1822640c8590f7a184401586930016004c033809f104a026c01380251a3a1b3c580844f0ede18142fe8cc10e0a2ed4640816d0506383c43c83cf1701383e25689289903002c004816f190224a42568282990304a46408012976b24cc5da4c81865a03e4640817c9a3b004c68e801100261e4c53583a31c1638366ec80ea9c171e4c5358b93016a0e8c2248219042e13cc5ce818707d2103423e80451c0703a45884dbf802604942868d1d1a8e0cb426580ba9a8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e451180f301d200fc5234379817621443b68b470026136c1dc8067196e15e41bc89330f621ebc3948b450d0e15f22bccb47125e15e21dcc137077230144b980bd17ea2dfc5a8829b053a14041c98d790bce121417585830cf228522bcc6cf00ce0204320839d0f5e1ca43438b4486f321443b6801309b604dc2b6844b122227fc6418bf516fe2d445ad806b00ee0a6c14e83911af22f5406288190b06375205dc4d5125202ec5ff82a98956040a05dc4d5125224bc5ff8b470026136c09b80bb055231542908a03140a2d8c5cb83790c3e1a4c58086c30f42171c2bc87d30a55171e033882502fa086412b80e30b8d187e5a384ab0be320d44d0437989b62ffc26a892f168e0aa42908a05172e27fc5bf80bb125204dc2a28541001e187c033817d0956038c1e0805506f218e442185fb0be2095c60b83908c3f12ac2a2854307820de430f872485531b440548b2d0a8a15041544911922211244ad4c0381f22ee25ffc93309a92f56452876b12410aa6669830305512ede0df823895530a54554829c96b327844bd818295ef13cc51c847f07c637d2575c6331a452aa63b2824a953b228448d4a7f992a0bca120c2410eca0a6a396c8a50e59259e2028411042106b60d6872104ed02f605e80c5198e060a39cc761099e1ce2132c48f01b60992478c9130bcd224622680830d662ffa42ac0f7002521061a983a0902723c431c4377867a0ddc19d408990f6259c044423583fe08d2396c76b03ae2484396829c815b0b4c01d80ac8faf369c69b832516b2231a3e5c38b0726204c1a744b38f960b3a250c4a1096637d23c0c499094a37d239ccc51053235743378d108d3f222c5c346658fd6013c625434987260e4417382e91b120d245548294803f192c00f8bb68ca7112c22486d28a3b14742bd461b85720aec1298d4a8bdf1a5c3c4459d8542311414242dd80160b7409180388a9b29d430186050b3a0d7e2a0863884e71c94030833881bb29d415781c5191502ce3bc859f04ba180c070885506bd02ae059887310ba00ac286817b0c2202ac13984e9074a108406e85450bdd037630280dd14e909ce055885d0c22004c30d802b0a1a05ec41185f9001e0d5406f854d0c02180c2a1877916561efc38c87d30afe1a4c36486be81572174308861b005614340bd80130156208c13985f9801a15146ca427380261844015850d10ba186c055806702f6003c1aa80df0c0209cc2a18af7165502ae033817b021a13a41d28057097a1084617800f015617e418485430c0a366453a82af0d7e07146458575085e196465380f7052d186e42e802b0a1a05ec30883bd033a1734047819b0bf303440698a9d09d218041ec85ef8a860c222d0c7190b7d03762be86530af102ce286802b0c22004c43280b3001e15140b48d4681672194439850d02061844006816301ba18042a18b2b016612d42bbcd2f033502ce28681630c22219406e86010a862cac05987790e9e040c00987191bda318c0408a6114d61afc1b1cb2107461ce206ec50d01661de453a816310e6040c30880130bde168406e80d306c613342bb86bf0aea19643308d1c8aef11242798a05172e066c07c885286c721cc009892b10821f4c2bc857506c61afa059c50d02c600344328873020600ac308801317aa18142d0859f01ba034c2a085430f7e18e459587d30fa212ac49882b50aee1afc30d857f0166086c33245778aee07f22fbc08115890d8e1b1819a820703ac0818611012628742f9c86506f10e9e0078c4f1add0de63088a1d177221842fc42c78d3e18c2081cdfd0c22024c50e8931125e1334081844909e6281c5b5801312460b1c34989f8858f18440498a1d126224bc2668103089213cc5038b6b002620d40bc8ae10c6a20b4578874f074d040e3088093143a24bc2868931124637f44328c02812717cc53f837902f221644368093020617dc57541038daa18442ba87d71aa2321422e82c7116d024e1bc886d10b205e41e18a7f0be61b5426683c50c22004c049888b170e2e14217845d09e622dc5028541172e36fa049ca7f0be61b541e183c506f221b442c8179099a00ac3088d190f02040c04986410aea003c25687d7170a08844d447818daa15142a085f1001e332c44887809997332c31c4d1980261c6409b876118ce318c03b8a6b186a0a2a665c25d095a363c6ed4c038daa00ac30880930aea003c0b186050c0229d406986610cb212b46014379878629fc2f986d5099a0f14015861100262ee46fc8873106a0de42fc87190a86024c6ba857515c2003c633865f0cc219645c28c03085e332a57ac1631a312a7e6cd879294ff0f0c22585f3078a00ac3088013099a361c2b68a05140e2e5c5b58deb153e29fc57a869313f22ee257ac4cd15ea15f42ba8dbf189e14ac33086590216300a57ac545001e363c57a824f1b9a15fc14086610a5529fe266856d140e2dac5028b9714022c2c38d878f10421d4c3ac86a314fe18c257ac10b1b9a093c2bf851d15ea167c6ed4a9f826e2a7a6edc16314ea03845ea82b906b2108c2754dcd80ce0ee412782870502086c32e8a75135136fe2be857500ce313c28e8ca7077229d407180f7049e26a46c6c21b0501361e43485f8934326840094cd38ede1ca43d44c77926a1eba2f9c8690be52dbe4528675124117ce2f985f9805618440098df9106a) (ReplayFast.packedGroup 6 0x14d4164c847163509b62df80128227004c385872304da24a40898212845b0a740ea81d70be637d20efc0010526008c30a85b1026e136c00980bb030a25cc5fa824112ee0bdc5bf897516422c2c42a82c90c3e0a6c14e823d03c6077c20885f316760e4c1c589d3108e0d3c2b185bf0e1608b230fc01309b609043b5861f0d860a3c13b801f0b7d1b0e00982f70592136c1208295047a16ec2df850719d2344417789690d130e4c42385968c3f1854009872312520fcc25488388593136c1208df5181e311c4c3897912aa0b243b585f391f61c8434442c989b6090414d829d047a0b241c98847109a165c3dc85d98a1216e2164c04b05e6079c3378c7e804704dc26d8001017606144b98bf504822dfc3b688511a0e0a6c1c9802308220b222d8c13709b6000405d818512e62fd412083d10b621db44288d070592008c14d45b189b600041498137030a2e5c50285d90b6220e22ecc92f1266110427945b1895e00022b1c4a912650b2605d8137030a25cc5a88b7f17ea136c3b688511a0e179c1c9804d0a620bcc29789d88003004c05d84db026e06144ba897312ee2e5c5908bf516fe0bdc50282c90002031430a892f024a322461580f90946158c3b58765092e162c6fa843309e5162e5fe897d11f6141c354856517b200140268aa88ac7136c14d829d03a607540eb8381138237d41a187e518f10e064be80cb048723ec3548dd68197090c37486ef162a142c2db40c5802602ec09b8185172e28144b98bf509b604943b08c0718ce3054279829d0d421a54386848107c6101c4f74001817604dc00087610e99000606280010b62213442382c9017604dc0c28b97140a136c30a858b002606145cb8a05074624a449984f3147212ac220849b181e311c3dc89630a12200443e82cb10c503161648137030a2e5c502897316fe2fd426d80cb07160e042b180bd068a03143b0876b10720a542f989328ac7032c1c0813709b606144b98b7f071616c442382c9172e28142ec87610c3e11fc2b1461f8c2a162a2ecc381026e136c05d818512e62dfc1c585b1108e0b245cb8a0517ea0a6c3a684850c2a158c2c5cc2b0a4204922b1c929126613cc255844119350e0609b8185172e28145408124819716c442688470592004c05d8137030a25dc17b897317ea136c065838107aa10442c58aa901e62f0a1c0c3810bb20bcc523876513762704285829d10be25e444d81e687031dac34d829d082219e4523850b0ac9032e1c0884d108e004c05d8137030a25dc17b897317ea136c07480cb0b161764179876b0d3626ec14e885f0cf2142440085628b17136c2028ca70249032e2c58243019516c61648013017604dc0c28b97140a25dc17b897316b62dfc5fa84db180a0e4c2d88005017a0d1406287610ed620e414a8933082217ce57b8521151916c62d8876b0eca187c14a85f3178a267428386a7128e15940278bd88c3f012c59d83b9082217622f9c295090a2aa22ecc2f3137627043e6897d0d4e375a2d8c29b053a12142d8899d0496171e378891e8b63012c2088943129e0bcc28583b98fc21fac2b342c9802602ec09b818512e62d445bf8bf509b61db44288d071af2179c14d8c050726161c2c185330a6212142088cb88047004c42a817f12e62d442f3852f0a6608f459d85311af216144bb82f716c625d40ea8b3d077216c42b586a9195a008c67588fb059237d22d8cb2110aa004c2d887c700461c845f345b190be2a0c40443b98d66226c2238c2c86f3345c2ec8b2a817704946c180ba8527215400981370ec21c6c5e740bb89b604dc05d81250ec20a4c4888379030625cc5cb8bf5140a2994145829d09e634d400084070cde10f4573437986f20a4c00980f902050de614980bb00261d8426d813710a20ee403b828b135e2fd45cb820f14be060c6bc85b10f1d0a4e05d80130ec2136c09b83790c222144149851703062a1c4b98b9717ea2d445328c15053a35e43c7866f0e2a12046e145179806004a1bcc0bb024a004c3b084db026e0de428b857901e603a407c8c891246366c6318c6714d630d45c9829d09e600fc10480888af30494009876109b604dc0c18be512e62e5c4918bf5140a2994644829d09e634d43c784a3092e101c33787150af1145e05d8379024a004c3b084db026e145c0c18973172e2fd45028a65182a0a7451c84f31a6a1e3c240866f08821a8c2bcc70d13dd145e00980f919120f042f94379824a004c3b084db026e21441bc85791b3e35e42f380f301d216c46338a59008602221bcc29312460de2149c851024a004c3b084db026e2f9463180e901f229ac5328a5f186a25741078b5b0936129c14e83930bce1044026829286f30de409280130a2e1a4c36a8a8701f22cc21bcc12500261d8409b8c6717361c6434989230a2d02ee5a380bb06f204942e3892f0d9e145e428876d0026136c09b851700ce15f429685e71486083c1d18c3512ba2e4c566818305360a741c8839309e603a407c8485082200fc1f182928a2f21443b684db026e06146418973085e145a2e3cb4706f2049405d88510eda004c26d81370af235e42f385870b0614b45968521197627fc5028bf516b62e5c2e388d10309171e428876d09b604dc4948c55190601d42698c008af321443b6801309b604dc521820f074630d44ae8b93159a06140c1829d0726)) (q (ReplayFast.packedGroup 6 0xcd416882d90566180c3cf8572866b14a419a860687f311940b682390ac60fe40e285290c72181c12e833505710e6e04181ef010a1194033839b0472158c0e2859f0c710e6e04181eb03de0214232816d126a019c574859f0e0a003c15c82d70a520cd430a8604872f0eac19f433587360e5c19a4563847208dc0e08a768a6b11940b689350a6a070410f83f907fa003c15d890f05f21e9419a83970c0514d6232816d167e07ac00782d707fe225415986070a53154417d833a89a330bc15d82b903da293a250c435157d121622080f1176511060c18187007a2e2221bc1bd037e30bc53a861a880f30d41d18131030a00fc14e43f38dca1bbc13b43818306061c03a8d5c859b0dc41f382cc86f31ee4162c8a7181d0a5600b85be823b1b0408e42938d2e1d6c3c8428f8eaa1e3a145c0671a9a2d9212ac3b309f509063768902836303cc03b8180835f1fac027889c8313095414041378e521cd431c40c58b7216ec3218512806f031428680371251044e473891a818b049424b84cf018a12ac08981af0c2206c2062c137092e031209bc0f912ea0622001c125000604da11fc5330b9d08f6160850b0c4104de09c876d099e03e40c1897317ea0a6c11d8d0703a22e5c50284a909e612ac39d842f0892194c3d88cbd046e0a1c5a383570241000e3b6813901f204940d78a87099e060c254856d09e61a4c4b984a308622fd45ad83d70516314460f899d00062da2062c0c50c2204942678137095606bc0d8c56d09e610bc2248378835f1d8407c89ff140a281c5fa8b9716d6060c6f5878f0f2204ac6ae87150e361c344cf824b0e7104de0628125099e03e409b8187172e28142b684ab0c221b3c6544137824a020409b41ad886237d20c4c853026f12a40ef40c581f2021408980c519f62892089c08501f204943b08b651bda133c65386a10d2a1c34251843113dd031609284cf01f202140008125030e2e5c50289771b4e2d8c062812b026212a430a812503be128c290844909561cec41481130d261e9c3b78773111a2e14487847311ed044e64b84370a51031607c80850c2a04940c3897716c625cc5fa8b21094612a425581df0e7603143a7876b0eca1e9c2c58693086e37d2062c29b053a07540e981d7070237d205ecc9d0b2d02ee28585071ac623ec0894001824a04dc26d80bb000202140628189017a004c0c28b97140a25cc5a88bf5095213cc48884a3092e10c40ef83d70eda21446bc899d05360a4c2c1824a831324bc1948932817b02f405d8001010a004c09b818512ee0bdc4b98b7f17ea25d45908b0b018a136c0d781df10aa06244e981b1035a00145f182e908fe1f2a0d8c1df0c2a136c3b5829d09a2078c14741ad89b6004c0ef818913a6090430a81b1047a06b411f828f9bea129425083f2835b0a540f38cc3131606b4003423d87aa0b9c3e541b189b60624120823d05360a543a781b1051e1f346618a1318fa2f64423884d0a122c6a147c5070e42375c2b585b714261ffc402858d10bd06c634987ae831309040c485f30ed60a6c14e823d0cde19e44e14189848217cc3b58188835f000426d8911024902f605d8001010a004c09b818512e62d445bf8bf512ee136c3b688511a0e14046bc85e7053630141498c7d0b061614297848516760d3c4e7898d0fb20f5c4a781e703520b1407986208047358c65587b90c4206bc60740018176000403680790026136c09b80bd024a1d840118a6b074630d45c9818305360a7427980e909020f8c2038b108047000401180bd0ec2004c05d828f036201b4041807918c61e3c3c887150e1a1a4c35686951a2211c45d98b8d170a03a42bc8dc510ea0fee59587f507f506c605e8125017606c424d8481124630543568b06836302f43b081250176000403680790026136c09b81b112461ab469a8a6b074630d45c98183053a13cc07480f90882158a0d8c0bd0ec2049405d800100da020c03c80670026136c09b8be518c6218425580e914d611c41e08b1512ba0cf44e982e50f9502f601180bb000201b404180790026136c09b822d017a1dac3b2876d03be24bc49484ab0936129c29a81b1030603a45d98563133e2aa20d8c975172e28145408df5189a23ec0d885070e3e1a9c5a540bd81760004041822d004601b403c801309b604dc14781df125e24a4255849b094e14d414e8563017a03a41498183109a25cc5cb8b7f140a0e2c5408a7e8ac72c544e98df508222a044c187ca8a6b26bc5fa8b9713fe060c5408e02851f02ec03680790026136c09b885105262c5414789d3135e2e5c10789df030635e41c880f90b0a11fc1a74293826e02f40748b5907210a3e05d806d00f22ecc4cf898f10a21db4041801309b604dc683829b051e092c317858303ce35e42088d2714850a3e1ea848503ce0e4429788f113c1077e30a8c2a804702ec000806d010601e426d813710aa0a4c0c1897317ea2dfc5a881df05360a7411e8b151382008c42885e7072614c420882f283bf1db4011c22d095a12a44948838800300040ef8022845b24cc1e4881083bf12640924113908e2eaa011c13709b6000400980bb030a25cc5fa824112ee0bdc5bf897516420a4c42a85b10046077c116876b02260a540e981d51bea090e4be824282271dac3a7861516c6004c26d828f0be637d4089826d0a1233a417787950726) (q (ReplayFast.packedGroup 6 0x1f1c15c85a306b20f7c5c284ad111d168e00980e10dfa20b42d147c784b609741ef863911262e123c5c0b101b6097408e84ad0f151e9e1278d8d01611e9643882fd0f4a08d417e835901b60f7c0f68425056a2e345aa822917020a0a3d2c3db07b213aa186c3c50466016c04b88e106b62d240ff835505be219c6fc887109d21fd446d42df861a0b7a3c5c235111e2e123b7c2e90f950d6e1e2835a8eb72494654435b83fe016c04b8b4917a611a40838359046907ce47080b080b707fc02d842f17a611bc00983c50ed607cc3b7878b0e361d743c78a6116161e546d584e706b624dc071823b04be36943ad4795899a2ef23c5c11504a230c23b7c05b08de07cc3b5875f099e2ee40098719085e2ef20f9c76b078a016c23486d30c4e24bc6dc86c304661ebc08a811106621bd457581f30c711dae1e281ff0c2e1ce411987658a1a24ba0f9c63303e6073c681475b84ee0474682474d8c262372265c4cb09e51a3e6358ab880b71a3c02d874b9702049239cc3c50c2e2872383c85b116d1c161ba84e88de3132c0a4829c8d870f14313819e8d1f016c1e28b8105f9109e256892285fb24c425b42e184a6276a12bc239046e06f413d81eb03de07b4007863907be1bdc1ac80e080b70f1408a81ff032a04a417088e102a62cbc09282570076016c11b89db0d261b0436986e105fa1d7c143823b1612307217ec75f09961c2c39e878b14d629945b68c35041e10c421e8c1d053a12046fa8bfd12f2092c0f385870cf2178212bc2e1022a0654007825701aa2a42170c115032a06ec59f81bb0a922b5212bc115032a003c06b81ff022a08d641a82e1040d07fe1df88b908e20cf419f82d305aa0b4411a81151b4206540cf88e1165e01740ff800f046e276c12b86c110e2109c17e8df8884f0c2c14387f5188a227c46d4235877e22e4238833f05a20b4c11a88e1032a1b0c0838a7685ff24bc3138b16846b22e423883bf067a1a3c31986cd05fe109c46f86631b4608d217fc47105fe0cf2347c8b908e20efc19e833f05a60b4416a81cf03fe2cfa17fc2ff1bf1109e3fa8df883ff018421381ff0d1e1b0446f8b8d113e248a372c3bf067e0b4c0a9861706f60662361cb3f046e1b340e746918fce19dc61445cf907a173a329cc45121d145628a87908c87057c1da819c86731fdc19c43c7878e266a027c04f0a7e19c433b8920809f013c02483928c430e4c1c882eb141d187e0af83af0331182e0e882148bf72a5c44345f5981e2af22f9caa7124117b61da85e9917206522e7c82f0f7d10ae2388da115b608dc5c6868f085622dc3dd80208ae713cc25284990ae516c620a81e68b170bac17388aa8af310c417384f31b520c7a2b9c431181d15461ea88a91749108621083068a97222447d8a9685b7113446f42bf8e1a160c2dd42738b0a21242f2426b8106376461e8568834b09ac1d04039857e110c0d28b91064d00ce041808505b600cc0418067007209ca29ac32b04a60ea2139c32b126a004c30a8c6104e62ba4256825284e70cac11c87a9176a197437d874a807300cc041808508b20f7c128825f15d200e2019c9350106019c139803303de1aec15a833598da05ea019c2730106185449a8bb5072e08ac01942738106021416d80390d7609ca16dc93308d634ac159c3c909f909ce49a8615095a318201cc615126a2b4c7078c76806724d40418067065600cc09b83a907f206ec0f681eb001e14a41ef403380ce020c19589351ad2020c49a8033043e09ca019c06701060cac01c8935010a08dc0f582db0c72073c01986150f521bdc2fe8a850aa100e6041806705660cac01c8ae90c7208e416dc65d0c2a303201cc067010602141598535066a24d401c86fb0c2a1eb425689328073019c0418085056614d419a8935007209ce15b84ad1a5500e631a806701060214159853504e608e40e780850106019c11c803303d607b401c82db06770c2c19d42db8fe20cea139c06701060acc19581eb0a9607b40428039126a09cc37b879f128205ec42c830b02f20b6c19d454b8fde1542139c08303da0f7c0f58067010a00e449a8529001e152c38485e90f5a05e442c886d05b609ca2a5c935091a0ae42f688650f5914a60b1859f0a520ae229ac32b126a04dc1d4825307f207b40f583df072e087c1298935181a2a3c2f48af50a53123438443f9967e26a415a81bb0a950ea65748bb70c710e6e4968c26866b020c49a806705660cac6b44117894a045a195c1ef0d7608da159c935010a020c033845908d611c41ef82b30bea17b42fd817b066a0cac11581bb181a12b459486910fda22ca195cd030d762ba412f82b7091a1c241958396866b24d40f78225181a2ed4195c4ad16510ace49a80831492089410e8083010a11ac49a80671a0607bc1958397066a0aca1cbc13705090cd6256846a865724d412884ad056724a46a94039926a020c042806702da00e46178a7905760ae40f681eb07be2eb4247825f001e2ba431c81c3047221741d2832b075100e60b689350106021403384650072149415a82bb046e139435d8ae90e0a1bec383825d095a14d201cc93502da020c033808503de07ac1cd83f90d8e11942b9800f05ae0cd430d85291282182c30382b3043e0e5c09187d3007115ce0418067010a24d40f781eb07360fe410f8ae908ca05b412e82b909ca) (ReplayFast.packedGroup 6 0x1252176c01f01de0a0407584df01a20ae40668121006200446488285056e07bc0e8812904561c6407c82fd085e11bc3ae83050a3e06044ba897312ee2e5c5908da714ca16fc2dd85ef0ed2321c28e82ed0a721d1a28fc75d0e3203e403580850bd61a5c28e851f0a5a15ea2f5c75d0e321e241488a6114c62c8469b8895057e24fc3fe89f0860b1d7438c80f90c7618b435186390f121be45308a6b14c612546b28b21074634dc1a08895030227c418d837081a308ac00f80eb01de137c181830509260a143be80d08a3f16ec28f85e08aa703e433b40d189be03ac00f822b0e321d3c0778303060a124c6f2855301a204842f58dec8cef0c946198bef064e04b41618181166625d42c6894c8ccb03e44e5897b09620604331cc25188d105e17388a709ae105c15845eb810a00aa068c0d104ff09fc24a451396422d5c2df890310fa144a249c1bf037618e409086ff01a21252182c30303de19fc3bd88f901620a144fd8d3305f908ae00f80eb01f203bc26f847b092609dc3a784f514da24ac1dd84ff049a17ac0df81bb0456089c53a8305050e1c2c62286670d0e2144331897512e62e5c5908b5116b6299444a85e70bca1e242c186ad0d4623ec55d857b11de14ac48c87c10d21198e0c0808510ea15f22f5c27705020a1462281ef0ef627ec058430593f6048405880d103de204c24a427785720adc0f78c45050a0a1c0dd80cd02410936094813b057229e453a8c45037e0a12072c6970d4623ea00fc71b01d603e400f84b501c904360b6885d0219039607580ef09be29b424984df125613fc21783bb0792002c00480e5190235240b98b97057229945ca401f89be347c49584ff085e29b41dd83c9092603ac38d80f901de11ec1ee80e5003e060c6a4812914f202c40f588b5060a2cac43485430ff1007e38d8975172e2c2c5908a65095e16fc2dd878f0f261d3c37586970d460ae43ec801f02f6267413b85870499154e23583c909f50c0e14382810dea23e4181451f96a228ba28ec5830b0e2c4a249c9271a350b760f7873d122109fe40f88f284c3363c1b240f58afe17ac2bd40ef84fe0f0c128898304a203d41ed825b04be03bc332827f09f211ac35f8c4f092608ec26f83bb04c218e40f78d03034209dc4d38b97030635240948a7884c31afc62782dd04c2340c32e8663096a243a16ec633002600240e1851f05ba1eec28e85531901199635f8c4f128e23dc11b86390386098213fc4df04a2337c13f80ea81df094426f896909f6337c235846f010a1ab438e879314d60e8c42a818681cb021435688070f262994611856914c634dc466867714d62d7c6648b9d064a0394077813b0cc91c7638e892a92d30f2426f8251131a02144b4498d89fe346c2358983010a332407a83c293071c6c0094969802624c41e1871b01f233224a3cc4f0d7e08e24a1c05302e523de31981ef1b6d236e49689a50ee2356439987b111b60df427ecd4311ee13fa159cd590eea269425a8137037e324c105428392660a0c11084fe85070a0c49989d1056e26946ac80550f6237ec25a8b2885072d1c27e82b7016226943cb8055050611ac159428380a632441ab80af02e6070c1dd8283126f12d453644fd9266088443a84fc856724cc159491183d62ac246dc92d09be236a478c9a50e6624b447884df04a2337c14286571b6523c64d287330ee224b46a188f111ef225c69548f1925a269439987711a8619546da48db90ea337a0d4c28516ce06a210ac215043200fc0f44343868612fc1c848d183de07ac6228d2f0a7522ce4458b84913b0bac3fe8324912b16142dd4439879a04946958438912734046af48718d9e20d459289a083b70f1459a81da90db281c5b58a05172e004c35286990d5e024c09d8d49030a03cc07480691766366c68888638ea21e3a049c45501260f0242fc3c31685212620e83de905f1dec0f78a4907be2f4c5ae48118d4220266128d108fdf185463b47ed826e26943d547eb90a22de23f2c251037e340c14081eb1b1d1f865f483de8ed730bc1d881b314a637e40b082fb001e0e8416983530ed51f1e21e8c8286030c044ac47a5824e05d23c5c35306e61dae5818336824f129c5dc41238246002c09340bb8a1202ea3a5c4a3197d1c163b38bc08dfb0ec43824613836235b22d1c053132508f603f823c886f19644e642ff87960bfa16dc42f05b5024e04983b083eb1d9c0fa410989ae0422213c75d18c90ed63568c4886b704ec55a418982160622186c16d086d0bf66488afa85bf184c4d54233801231720ffc3bb14b505461da81508353124c6c840198e72004c010832d166a189c04386af02ea2ee46fc8d9b08921f743c98a6114d629945908b57016a308c10c821700b6129c00c862b0a0e06a466c85b5017e161424d81d90f7100663ee81ff110e240c256823312fe1af40dc80190b7d08ce3ee88e7109d07fe5498a97109e31342c285b5095a1af202dc509100a15aa010c35b046607fc02d809716920f143b28021065a0d545978df910ce13a43fa82df11b500861e2876b06b600843698627171a21e43f6837e804308cc092805b1692041c3b5835b0ebe0bf45dc88351b361e3c5358c35183a08ec1408229037a06fc01042fd8e9608ce02d876b078a0d6c5a48107012e07fc11988e105fa0c343d287a7084e1e2c0f6822303de)))) (q (q (ReplayFast.packedGroup 6 0x2c3a115c975143e29840c085650f1204cc0968784819b1c6405b80cd0c0e14b405e8975143e29840c085650f1204cc3c240bd96422d5c2dd8cf11206205405e40ef81de05d20e0c1d1021105ce09b853a81eb2c9c3d840ef82e6139407780f482e7007c1be83cd09f503be00f837d1b820f3400980b301d603bc09084bd1a560f84023815d0c2e26fa023c7190eba21443c48a6114d6299452f8b2112ba083c5ad84d316f2247c02388a51146229c47385bf188e31042878c6a8243007c537404781fa21443ae8b79114e12c41b68dd10722011c1c640ef896a02ce49580b281a3205447740b3803e0df427f817501a2048425b8d2b01660ff4077890f0e061bfc0e083cd038a18d4272801307922cac434883110ea1c6c07b81730a56356c3c98a6b0746061c6a4808502f6150c30340ef9a5602cc0e080d1096e0f3409081c50c6a1394385872b0dee03dc1e48175165621a4418887502e614ac6ad879314d60e8c0c38d49010a3292059cd2b096e04840e283cd01a203bc395817501ee1c2c31b84e5003e0df40b98239167e1a4c57f81eb05561e4c53583a31a920f0c059825e82e703dc00f806703863324627816301670f0c3088123016503be09086350c6e034400f837d01de0a8412e8c8b167e098c62740ef803e0df4077822b047103be0688d2b024218d431b801f06fa08ac0778b3f03d60aac0b982638dae05d20b9c69301a212dc1e68d2b02420714272801307861c6c07b81230f2629ac1d18d4902e6097e640800e8457034425b83cd1a5604840e2863509ca019c0ba81cf189e004c1e1871b0246070c53a816302e5071612981bd0e5e0a12090cd2b003e0df40e281bd0322322c09086be832307bc2ce4121803e0df40688d2b096e071410e81bd079a1a4c08e8191045631143408c450cce1d0438580671a560f8427284bd07860f2407c8357004a0a041528121026606044b98977172e2dfc17b8a65177e1e243a980ba8243201c07c870b04be0e8c12c8b5f02420604423884d07120e0c0968321163e0b045fd425f900e28945358aaf177e15a402d87890a0e1d743a98d110a96259446288a30a7d048640380f90e160e8c5af895d03020ac409d812d0aaa21bc303858119822034090850b0a122cdc68a838c8243372467185b6804b0094090422b81a2007c1be84b71a56071410e81bd079a082c4658025002604841e142258276060210ec1bd0a4a08e40f782a1023a1afc57f8284838b12dc1e680d1038a047435f81cf010a0f220e7c0130e3603dc66441c5896e34ac00f837d039e18e40e2889704720ffc014832f1ac20f0a0e7c0d11a56007c1be863303de322c1fe8d430e8a004a0e1c75d027630820c8c67f16aa13f431c40ef855e1bfc0c840d1925a03440e189a50c4e03ba0e1c92d003e0df431a81c281a324b400f837d01a226943b881c38e6613f20c8cb3f07fa243a0b9c59f01c2209c38440ef93a22ca43d640d1925a381c068892d003e0df427f84b71a5613940778173038236c419589d100a602bc5a34173969a322c59f8d69044a1b42068c92d003e0df40688d2b096e03bc15a8db10c6e0cac5a689d1168e0d5c13181bc81df24b425b81ef165221d43d640d1803e0df427f401f89be007c07780d1125a0e6c46d8d530575034610e8a2b01a103d649983cd096d03be00f80ef04be0a9c57484b9003e24cc07782a7003e097c57487ab096e0a7c12d80d107b61fbc1dd894302e6340c004865d039d03be00f84df01ea269449a8d59055a064407782831a0503be00f80f5134a3564156819109be08ac27f846b11b6346c21784b7126a18ec3b8874f025203440e1865d0f6203bc007803b02ce21440098b47078603dc403808511b2328462c89488457007c4994191829e23845a481c31a0503d600f84df056e03d44998190844b0d5c4a1419189fe08943d540f581ea137c15b81ef0e2e04a4068801f08f62c640c880f7043a24cc27f8d1b085e11ac11287af0fde2d1c1e183bb100e02140b98181016e25dc6d387b6843b007c26f821c8323007c26f814f1692064410ec93319bd06460c8821d09fe08943d7421d89f21e8411c40f589be0adc00f821d126613fa077c0d704fd034600f84df04a200b42ff82b903de04dc1cb8287043a087c17e402d934a1dd40df8396803f137c00f802d04a200bc47081f3057207ac4688d2f06060b72017c10f06c900b600f84df08f60f6c00983cd005e1c6c53684fb085e11ac01680d10eba1e245308a5f14c60a445908d3701de076c4038bcd199a166446788a3114e321c4a98cfd101609bc15f40ef803e0f3449b40d189be007c1e684fb0c2e03bc068825b02ba35fa016c6930d5a029459a819d10ae2384016803115ba340a077c6171a81034604b822103e500be4988438803f004c07580ef09be11ec00f822b01a20ae415b871703a207bc176816d15ea05ec00881bb05020a146488031005e0cec182842f08de08941ca8361010a03d21cac80700550d8620b86650aa50cee1ee846b151e194431c86f9092a0d843de833a85db03bc26f80d1056e07bc38b82b9003e03ac176846b09f60ecc4fd8173050e0a0406b81bf092a1be431c42ed81de137c06882b705da0874182c4fb10e613fa176c0ef09be034415b81ef0e2e0ae400f8281050a306417682250ca213ec31c83950df2) (q (ReplayFast.packedGroup 6 0x342c35786b10d2618440b7857d0aea14141c1833308920e2c51b838901fe03e425586b10d5e1a4c308857d0aea0dac1de808f0b9a00ac0a980131a160df43a7860502f21d8434f827113510e2e30883a317263764279836b099a0ef21c4c6af0c221a4c2ba85050026168441886af0c221ac434985750a0a004c6858ae102f218cc31a865f1a2e20a457884730b7e327c38d8652866718442be85750a0a0e0c0538dd901f225d459085a1165620c442c8ae11abe0ccc68b4383924602ac38c80a71bb203e4638416f8d5e05bc685437d8a4600ac2ba84cd09e627fc5ad837d111a222c295437d92462e1c450837d11ca24721bec575121e20c432c8ae086d721e43e9817886cb019c68586af0d2612ac6fb436381861bac589436187d6221a006c00d029e334219dc70b1bda1d02197c2ab1be90c8e38d80f708c1039e19080e701e230945d9806903090c860c3818300ea309218dc75d18c509be0c9832704de0c9218ccdfb195e1adc09b430b8b0a239c46989051586244c48185e509361d8c67e430586460ad2181cc2f10820f7a177c13503010b5e03680790a390ace03685d0854f12ac25682d7056611c41538d8f03d6024411b86930da62a7c176cb991a910ace16b83c10276020c0c2897312ee2e5c5bf82f714ca0acc4978851099a1e946538393093610bc21982e515da0cf419b89bb00aa080416882d305aa003c44f803b19b60bcc3498c7e85bb068410842d781c60a9c09d8083030a2e5c53282b3125e28144b98b5b002603cc07487a505ae1a4c354869d10a21334279842f08662e346208a9c85af0f04056c13b010606145cb8a0512ee0bdc4b98b7f10a213341c984f305ca101463f842f067a0cdc0568a4685671abc54f42a7878204ec0098471054e366c42884cd03861d740338c63067a29ac1728d26854f11c41e0892f0da635445c6842b1826024402a824f054e0a0419b8cf505aa227a156c3cd05bd03b607e80ed16290aae352869911f50a9e21487f506150a86411820683fb15140fe427f8bca177c3f381470a79073606a80d7050e0a04103873505a207320c9c443032509be1618b3284c7043c0bb8196803f049400f425f99fa233c2e581f1181e15ac283863084bb20543768c2884b31a8c38a8788818f031c490422d921e1f443ea422b8306061c03b8d5c844704c40958b14835306a4329421d92b2035c1d041f9846e158c13f41c19ab237a457441b195d21aec129839680a7322c15d82b705fa014c13d853a82e707bc0f581728243356457486bb1bd2094c10f839681df259429f401f803e03aa023c1eb0542187200fc01f06fa011c27283bb09f5033609482ba808f06c4023822c816704cc3ed4047816612d400980b3036205d406680470452304c054824f06320a12023c013016605d4066869303620f2425b801f06fa04840e083e11a5213ec15784bd008e03ba0e0c01f06fa23d2090c3c9003e0df4090852511e904861e48175003e0df40f681eb07be13ec007821d05ae097467040ef82ea03bc059801f06fa2bd4695821d0c6a097443281f881bb088c4d48c12819b06c41e484b701de004c059817501f21c6424f801f06fa0a0c0338c13013a02a46a680b7049e379c0bd8121097a34ac06e83e1037a0a040e080d30ea6096443f85070b7e207459087fb04560334296886b128109663ac8753171e1f643e68df5144e284c12c813305de06044ba897316422dfc34485ba84b32cec2df8ce317b1070638c80f90f1229845358a5f16420e8c5ad85bf19e20604285850702662c540dbc463177506c6137826304b203bc00980b3003e0df40d8874f1bda019c25a8282836302cc077801302ea098c1378259003e0df40d886970d46097c07c849f036e1e3c3a9875d171e34441528977096a0a0c2588c4f1bea07044d442a583060a7e6f58c24836f03e45308a6b16162c841d184b10b76060c0c38deb026604b46128067036e34441f98282836302cc077801302ea098c137825f04b206c430889f914c20d8c5354283847208dc0de827f83da0f7a0d8c0f9027621443ae878914d6299452f83a312ba083c5ad84b1030206c463e806b1ba1097e356825e84df03bc00980b301f2098c24f825912661fbc09d885104de1ebc5a38085030225d44b98b2116fe2d4425885bf0b7633c463e85070b0631d46fa876711f509be059801f06fa0aca131c259002602cc38c8723126637ec43a84b684b3004c05982590e161c643918d5915d224cc1298a8b17ba34aa12cc0ef016605d424f8259126612c436880130d2603e465b8807103a141c2858ae90dc235641378a25146e15a42dd852d0b02098c0c08129027618544a04263900e25dc6d382b11bea23ec29784b503bd096600980f9093e1a4c13183a304b212c467d807700d6060c13f812d10060c6c3fe894b06d60dc213fc9f90306298c6128d371a62311a0fcca750c22004c13f81f902f6180c2fc859f001d09fe308854d005605ea131c0130d2629ac4fc425f81f2127c4038085103a142c12f8975138a06041588c330cc5097e07c8085100e20742858509093e2c8425885bb04be09bc53587890ea6098a137c3a316be0604158866284c7141c04288070eb22e3c59d8df502660ac453d818084bf03e409683450b1a06045998973172e2dfc532838b071e245c3c4425d8c6e) (ReplayFast.packedGroup 6 0x274459480f481c318dc36987710d15022626687ea80c3018400980f9030e35240338089010a112422586d51bed022600980f90306061c0948b051a9201842178089010603846be8a7509521d2c30d840109d6122c52481eb03de064431c8c45037614a400740e1886a1d2a044c0e1002603e40c1812d030e00f43c98a6116420224219843f0642125c623408980260a5404440e1802603e40c38067030604b401e8b051a92018421786930032039c5308b2101c2248c22586ad09521844044802b050615f42bf83a7002e08dc11c825b049a15042db8661055e123431c8c451b950386030801301f2061c6a480e714be2d6c5358b9314c22c84349806701c237dc349801301f2060c0968187007a158434a86a10d5a12142db8d110dda133460f40e78f1e0386349801301f2061c0338183025a35240308df70cd2004c07c8187030600f435084850135018600980410956010e020871907c6007c685804312621e4c21d849f14d6311c1d180e68087007c685804101f2010c6a48b9714ca27e2021c01f1a16010407c871900861b241e44043803e03e438c8175085e2b1422780670106191a020c04101d6006438c83e308661e4c53583a3093637d4623832101e611ac612806917390106030801f0e320f8c00084cd095a126c0708a6b14ca297c1d1895d041e2d6c02081ad1a921d7409d8851038603cc0748b790bce0e4c20480430fce0c4c52341ad803e0f8c0498163035a007c049816313a6000426683e3085e27dc202829f01c603a43e5812904ae143c2158b85151e14ec32d824f14ea363415a4257823a1b34288877904ae186a14fc183030e04a40338da1085629d430d851104af087c02341638b8a11ac0c18187025a0aca020c3a3089610d41e08df5188e257c020813b025a309422a80f30881038600f831b02c6112c1e082aa80c3007c00083e3093613c4292816314d60e8c0308df50c9a311c4fa895f08a20a7c0204061803e00042928163095a13c4217840108620f0407086d5023a0a9c3bc825301ba0cf41fc80610e6d03862878d8f0a762a3c005824f050206f40df83df0e860d6437b80e11bf22194094817b0eba16920b1c01f095a1c641f1842f0f261e3c18d86930cd21d3c3a985390862143c6c7853b151e002c12789a902c60a046c681bf04ad14e600f849b0852193431889f50d420ccc228452590c2007a020c3a312ba06140c180f301d22c5402087ca8a470eac62d8a668a3f2cbc2f6450f812207ac11b44ff802e022227ec16d10ba06ca27cc5090f9d12ee2508428897306044ba8b210b06328437185ba806f004c5dc8175124600dc2548dfe896f30bc69c44958026125c001423d8da636e207ec0fd0479120e24d84a70b2911be21884f2865f184401583a68557004c38c8c1b10c2115203ec07d1b8d091e31688891526213c43d864d11da164c12386f2818313cc5de89ff0dce2e0a047c4cd16f1006600c80c1011e342c358869312461d741558b85171a2284197844907f62144266813b0a2e24846ce818287f70edc1fd8bb8865f342c06086b11246004c00c808f065e133419c84f301f221b2197c6b10182248c34982ab171a2ee4595832f0fea0edc4db42ab9a16004c00c80c1011e1ac42178bb9165620c407c832f0672119c5d383b705f60d6c0c18975172e2c8450282bf0556044219cc4cd12b63522197c0190102342c00980f9065e1324653432f80320204685808f0eba004c6f6870d092e128c197400980120b4c19c872480330064009427f87be2c0c6ef4019811e1d7468580c10d5e1a9434c80190f1e1c3415587cd1576284c23784cd10a2148c27989ff16a22d6c490891f04fe120c068446f81821abc358824992462cd41de8cf6822305bc07d40199a1603043578a6b1726148c27984cd1b7600642548b35077a344a00ccd0b14d62e4c35886af0182148c27984cd1246006408840c1811e342c352869900261c64060824908de0444266875d06362ef452f84a708662d6c620893c88df023c0098d0b063629ac1d18b93082e0e2c221846b81e637ba124c4ab1a15030668584ab1a1611240098719011e1abc35286990eba0c6c5de8a6b14be133c26184c907462e4c1c584ad17fa23ec25388e90b06202c62382490182184c0ed44638b2237e2230c4670b2104463578b350221083621f8433181d04461068b2f02220542221c417030e060c03a8439825e2c52214c49b094e303a20bc06917d90ffe5908b570b6a1f2448143f38f8a1f0c12085b4871705bc1c4c49b1be10e0e17d85ce8613193425d4205874a256410283090852106c3df87d111bd0dae3c78c2114d601a403a83a3176603a40c143618b4e33044fe40959bfa15f2047c6af011e37f404a86af0d6200ac00780b70026023c04989230e32184434986a50d3215d4282836106d60e0c631874f0ec205ec43286048707298459085b486d700ac3088581120e1b8441a81790a5618042fe86330efe05ea1b0c6af0c221ac434985750a0a004c047809312461c6401586a50f6a239c1b585b50b0216241558a9706fa1e3c5308b5706c2240a1bec74f0ec218621b5c8e70f6a1c645908cd714c22b0c6318903171e0fac2fd4095811e1abc34985450c220ccc04a436581e6252a199c0ab012509c61d284e90c0a1fdc2a3416f88662afa047c3650026))) (q (ReplayFast.packedGroup 6 0xf5c23589cf0a660d3c2c285e28483004c25e80f701d20f040a6842f080613cc23d8489091605cc4ff8a05040e00b415a8b7f16b62e5c6fc82d30252058c2e287dd02f627044e988510f960e441798113869e104c08941b78782069420181b702760a840f682410382260411b42a1834a0f7c0b981211bc509064b98b7f099a21441c982e508a605cc090833d0e6a269402941b7880624d457a8c13024207e20d2c25102e600b415b40ad802605340d280e901e603dc0db84bd015906de0098083089a192c359852113fe280c5028b5b16c60bdc5cb82170432058c2e281851766252c09d898f130a286c6eb81b9036e0f4441b41a5889a020c64c814c819b0a8417840ad8782004c07980e90d66113404184cd015a148449a8a03140a2d8c5cb8217030a0744066414d813a0694024c175009213d205ec3b314a90126009801f010603e4359835b0e3227e46738a6114d629945908b57074602d461185a10b7605fc28580c3029a04d402480450ad2085c3fd88c1048202f20a6c0130b76030c4a78971029a33cc49f435b92660eb21a0cc8d073d0cee1d2895906ba1f82181cb1b109e25e454981e907a210541c341a5876e0692170c74f188a2d5419d81ef1a4907de29d840f050e07dc04882e0855f0ae452e82ae855709441b341a58556063c04e81a51a0208766178302834b0694155809d085e100c238847b06b61ab410e885d0eba2db43c884c914d60e8c05c8a4c843b004c04e82ab034a063c61780f916560bec1d08959043a0d040948c13030618244ba82bd0b9d0d9e699828086b7039c433835a86cb269415c435b831e30bc595882905f60e844f484a9060106960d282ab031e30bc04e8d010607174c59541a58556340400982ab031e30bc04e84a9165620a417d8367074225640d28477091e05b46af862906031cec14342ab8956027206fc0130106376204ecbb901d602741d580df065a37e443282fb0f160e842308c2e81bf037c04e8835174e218463740df813a037c0ecc92f0659037e009809d075620d44168df9174e0bec0ec893502da13f43018cf501be12b41b041d9906a2e9c6fc82fb0fba0eac0ec83d907c20b442ff859119ea019c103842f08ca0d0432582ab06ca117a0eccdf905f61f7441a8ba7075630bc180835b060608741d085710b1e0d041b98609066e304c013842f083e1fe42a786670556129c0ec42ab80261c2c391820a813b004c1d5861d00ce03ac6fc88670fba0bec31a809d0c521d2447c816d09fa256427483d907c2164425e878b085e119415588b50d5a192c24d8a6b14ca297c3fc80b518462d6c29682170432159435e897f109e193447388a703ba24743a981ac813b18d43858df905f6219c075861d00ce0eac3cf8615013a0f641f082d10b22081c217846708ca0d04323845f8a9e117a323c64b05f61f741d583658cce0764094812f026a256425e83650a4118f6009858511ce230a1b2c013140228145908d3b06ca33620ecc0130c961acc24d86470992229c31e80f303b2234c42288e7159a246a31ec63d02fd07660098b1b01d211ac29981d88c97004c3598509142e328c44d41d980261acc3dc81d9042e265c4cc820f18462ab42b285af0a0e17843b189f28c8f004c24d86b30852311c4b1830b0f72339c31b80f305950c2e1858012813b004c17d87dd075630bc3b5830306b61e8c10e83a108020044169809d004e323c1a083370d66107c3fc854f0cce129c24d8429188e258c16586370f720c2e422830a8c6f004c2848801142e21f43e78aa48c6b37e417d886701d618741d5863719ea18d231ec01312ea25dc5908b6319b22f2c5f346379bf20bec07583ab185e1e8c0138635895a082a30ec3ab0bfe30bc6fc88670c33182417d8373074117fe16885fb8c1237e22f7c4d7123517ae48a88cc8ba31a3c477454d8b9a15321bcc8a306f1173e6b28370893312642528aec845708ac68845bf8986303a2d2c2a31a0508564c78c4707d2085206fc0df02c213a20b5c16b000205a22cfc019089234b22cec01913c9101e258849f1be90e0600c84cf0ec234d42c484a3092e29ac2198c471bea0e8c203838101e21eca2cac4490b11164e2178589899e1d845b645638cd618f435a40f180ea03c40c3455398da06ec56a454d82ae06722a3c6370c6a1b74669411b892e128c1d18b931472311c6fa89bd02360aca29ec083089a14e62678ca68a4b006454342d988ce33e419f82fb05b21efa246c2fb09d101c60388a34877f0efc5188194890b0e8c5c98bf1162a0e2a240c2531a8511665b58c1a88a70a1c1278c1308b1003600f84e509022fcc586845316fa0944006448189ca0952237c6d30f550a56129829488b30a1c20784590a69114613c8d02888311c4369850e885730bc4b643eb87d20fac448440f850e082c1288a288807116423283de81732fc45048484803729ac53283a3184606140c384030ad602e400d8b148817087c1fc44058816103c19289b311990fb60ad8dab0f4e2d221d3c3af033e066c0138b2e82cf082c29d81bf037a059c4d284d086b3133c4f3432189021ba44f74313898e11ba045c53b050e022c129825117a6276a157c61b09a211a46d0429f84a6047214ac1a1072d096e49a8d20849b0b9c6e7401d87da007461b41ad8d7a192c5d740f585d201bc19240e79252) (q (ReplayFast.packedGroup 6 0xffc009446b88d6004a076c0ed002516862d0801286c30d8400940fd81fa004a27cc4f90025097e12f801284b30964009431b8636004a331ce05002501f603e801280b7016c0094025804a004a152c2a50025144e28980128a3b14740094661912a004a091c1230025124e249801284ef09dc00940cb8196004a15fc2bf0025090e12180128047008c00945d98bb2004a05dc0bb002509ce13980128cbf35ac00940c5818a004a135c26b0025000e00180128bf317e4009465b91a6004a32cc67d0025194669d80128c8f37ac009463593f2004a314ccf10025184e30980128c3b318c00945d39ba2004a08bc1170025173e66080128b8f374c00945bb9bb2004a2dccc73002516de6e180128b6b258400945b395c2004a2d7cc750025169e5f380128b1f37b4009458d903a004a0b8c1710025161e2d38012823f047c00945278a4e004a2c2c6290025160e47c80128acb336400945558aaa004a2acc5af002503e607c80128a9f16cc00945358e42004a295c71f0025141e28380128a331c54009450b8b06004a284c713002512e63888012891f1c3400944658b0e004a074c0e900251186284801288bf163400944598b0a004a079c0f30025114e285801281ff03fc009441f8e32004a1fcc5b500250f662dc801287671c8c00943878b76004a1bacb3b002508a629580128067004c1a78033024608a45dc435d8ec6171a16bcbe903da0ddc6488055134a0aea12dc0130d3614bc3b38374845312b4019421f86ee06ce17d8df881ef2d6c5b781f480bb0f040d983a508ca0d542914033802600cc39d8929069e038c12d84cd0382077c07b87ab15d2094c0d885c90452087c15a89fb183201741bb425b806624a41a783b7031e30bc16b825b01060d7212dc16d10ba096c49a86151ad21a34302435d869e00cc49483b7031e30bc16b844d0d66038c5dc81c101be11f426484a312ee37d45b182f7189a085c10c80ad0d7a16f465942d78e7603dc09087aa81ef1cec4d28d59037e00b407b8c92836f12e4009403386ba0d3c07184cd038206dc03382d7006606f41c342d7836e0d741a780e305ae004c266885102761c140368c73146e0e8c6a443ad8ec617921cfc6a710fe285c48188c911ce0de216bc013099a214409d87050e3e0b5c24d84a7058a2b245668b21041e16e42ac85e2836f0d7425581b684fb24d46068bb504fa23520dbc34f01c613340e081191b1e00ec0f5839f126a06dc0bd8a4908050e7e00984cd069e038c09d8851044a0d8c4ba89730936129c5908b5b18e60b1600987110e3e23fc31882c512350e1e0d88ada86eb365c2f043638a5e1d9c4a4435d89560edc1a781191b1e15c417c837509d220d45d3434f8136007c1a780830026007c68584f513f229ac1d18e0c869f026c180c3c903ef24cc629414d8106006410c409b813612a45c0809a824f006410c8217015a1af40f4804d0ac902b610c82170d7a19e42b2409b829a13340098127015a053404d80f90956058c2008301085e10cc0fb834b0e160b8436081ef0a1e08dc5478067038626a2180c4f3194e28045028a07010601b403c8b21172e2dac20781830e160c020b1c013092e128c3a5864d1bea25dc5cb897f16c60bdc5028a6509e627dc04180190f261e44386871511f619c433a85650d7a084a04dc0131b362ee402084f314022814503809b16422e5c5b58ca70b8a060c03c8300813728145038b9716d6171404d4127802602b40a686ad069e131425f84f1024e12ac251874b181e37d44bb8b97153234dc5328c1b0f221c3438a88fb0ce6233446488010c89049e0098d9b183629ac1d18163024e37d21a7c0ad029a0d740e0834f0946125c1b1806d00f20d9c2008a81081e281c385845886cf004c24b84a30e962bb46238b3712e626ec6128b7f17b50d8e00980ad0382329c664842f086a1c2c38687151bea14ec10588fb0a1e199c52b434f802605341a780ac86bb004c056814d01f20d3e6cd8c1b14d62e4c279804117710d2e622840e8603004c3c9878f0d2a1a842b083630b6d026e00980e901e603e45d98d9b0f261e3c34a86a101350bce09d801312e62d444ba8b210f72161413985b90b76178c3388d7681ef094420140ad815a12a407b40e181c224e428c863884830bcc47140ad848202b4180833584a2094c5818b3905e10bce3498013027621442d6839107262bb46238347137631fc63582f30a1216f2178c73b12521eac4a288e285431cec3d6424181ee12a400980ad0e7603dc07c814d099a114c0e0c08319dd03de5dc80ad829a02b4153892f095620e2059c92f0da61fba056c4ab095a02b4059805382e6014c41c8935036e26a42018297182629243d083348167004c0568053097a03dc0a6813b10a21c1405984530e1604dc1958067044a25d45908df90fba3362089c0130a12141c61440b3802604ec25e88510e0a10bc201829708f61c2c6fc87dd19b228dc5178a33074625745a88b5b1a6e089405983910726044c1a580c90bc617942af855d0ec627c2089c0790566291c4e98112836f24d44d48c130a6a0fe2029c1a508060a840f681c10506014c02a89a481ef004c07b80ad029a06dc25e8241069e019c6098055049e26946c689a910a20bc21a7c32b026e114a178c013027603a40c28c0512e62e5c5a88a051502126c27983e31bea) (ReplayFast.packedGroup 6 0x129c02e844b007e2d1c0c1897512e625dc5cb8b2116b62d8c69b8a05094212ec2b6864d097a25fc05e84b90a56240447f8631114a1d9c463816192321ff440188450f7102f61c3826d0a16141435e80bd0102086435582c6817b1b445a9857f02c2042c3d3405d899a214409d856d13fe28145bf8b9714fa184c623403f815612ac05584ad015621842ee86df063629ac61a8a611642107c02e81391a1a314424d84a7007e074c0ea83d71bea267423582bf070e1194125403f815621842ee86df0eba0c6c52f8b5b00ba133c511813914d630d46288d0d04622994530841f0936129c01f80e901e62bcc4ce89cf04960d34317862d11d2142c32d83ff115900fe055831b14d60e8c5308b21083e05fc01f838704da119427f405d815621842ee86df04620cb418d8a6b172601741f980bd026a11ac1c540bd81d202ac20f8a590936006420f84c9017a2e722fbc5e50bce142c22c87df13e10fce05588610bba0fcc36f405d815217fc4338c2f00b90fce253849b063629ac5c983a314c22c8420f84a10306061c623812f026a0fcc5d94231863629ac5c983a30ada191c25084c3094e08c462345dd8156218420f8041099a13cc5de8a05140e1d4c3ac875d172e2dac3088c89098e191c6888c250c25017602e80a90ae20b4c2fd440d859e0c720e1c09f189e15c43d340e598d237e2004c40d0afe15f43f28009045102f66728df081572ee405e80e500020d7c0e185f70bba0f3c05589948bef03e46a48339172e10d407d8a650bed17760e180e5099a03e46ab86708bb72e3c07d44c78a3220ea1eec17b05762bd453b439d891e14642ee435f8e7624a45a38cae81cb03945dc42318c2604bc09a8bb2838f071c4ac422b8c220edc48540e581ca0e740e182310eba08ac225856d16da2ef450286970d46123c5cb89c90c6108ae1ce82310eba08ac07c80e5038602f46ab83b7031e30bc13b8a05140e2e5c5b5818319da1e443c781290d261c2c268840d07ba09441af840e881b100c1414277985e03e4279852109461284217849718b60cf46fa8be90bee0f7c5358251074609dc0c182e1025214ec1afc285051702c40f78492846308ac07c80e5073a070c05e861110ba0a2c225840d194e0c34033835f0d961cfc11884c7096e08e21afc16d14ea134430281c506bd131e3658231109108ae07c80e5073a070c3b0822b051604e454381830d2e1a8c2518973172e2fd45028a6518a228e4190878e8457112c2b685890cee281434b86a3091e2e5c11540e581ca2ee2147c4590bbd03961ce81c3002a0a3a00bc019042d005625180f9098613246078df50bee29ac1d185bb0306282401e8b15002a005c27885f714c634dc52f8b5b14c22c8425184c101ca2c842608abd0eba119c28c864f0cc20fe4441837911de176c48c4467953218c445288cd08ce2322260c48f083b142c1fc428f851e05b407c84bd073a070c05e828b081a0c3453c8c4516ce0a1462782530d7e251c31c841d046211d2206c0f90032103428c86c8851f0e745dc81c30982131c07c81c3094637d41478a6b074616ec0c18067027219c21cec665017a2d1c39d8929073a02040e18caf089618942908ca7140a03e45cb880e8c4b02f45a3873b1252070c2678cae851f0a4c31286a311f6123c14746258f221e4c3aa8350819303243c845f78c1603942fb460b891e218a2fbc7910f261d443ab83518a3223ea166c16d09a103263c98519171d031616680c501920d422d2c79316460e1a1e1c259091e23ea1cac4a3166d00b64d2802d037e169219bc1a10c150b5e4018c5e838702f415282d7125619a400f8081066e03e41e18d9b0386115219bc0bd054a0b5c00f8d0b0cd2020422785f7030e1c2c247851912ee2e5c5b18da714ca086467681a10eb21d741058b67003a0c9c5dc83951aa90b5e4958b4700020c62152c12512560eea0d3c1a702fb1aac10c40bd817a215433a817d130617dc00f844b099a1e542b688210ea61d6450286a31a222e5c152417d817a19d400082d710aa112c19c84cd0ada28145cb860f01ce02040be8129126a189433542d78cea000405e801f125a0cdc5a38bb90cfa1c2c16b467d8102113c42a8d4912ee369c44e813b10a225cc5bf8c7d12ea2c8433085ad095e37741378803166519d668486748cef1d842678bbc8ceb02f433a898310aa007c68586c88ceb34244948673824a0eee1dd89d685af315c3d840bd90aa02f433482d713060ff43388d49172e28145328a810f261e3c34b86a30ea223ec3c046718c2200ac59588310a86197a16bc929168e02f433488550002039c226833905ad19ae5a38c69165519a609284f4817b342405e4665876e2d1c215c92919ed0a2e1db885d0c2200ac2158929165620c45dc82fb0a861374213828a817b049405e44678f862222215c85d0c2221e21fec067158a02a21f9c01704d90cde496860f05af24d457e87af0e4e2c0216ac033125e0d3c16a812310720a9c19680cf023e219c16c40cf925e11c43698d510a462e3417e80cf05ae1094617859107fa10b445b42d785ae2e84383805c85b30f043b5882d05b1047e100811e85ab00cc497834f1bfe185415384ab02330edc08c8d8f0ae20be437e8ba705aa0cdc233842b1605004e1f9801286470c8c00940418082004a1b5c36b0025010e021801287ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c5328a0512e62d44034800900ea07f4115813b0eba182c42887910f1e179c00c856284570b1c4918611012603240548e090c81032600c80c9022107f6491822b0eba1e44349801908e22e14096c3fb171901d603480090cca00041af8d0903f900f603480091246061c033803d0daa11c45c28b8d07f63524338403d80d2061c03382ef030600f406d8009124601d400c82671a9204b40498ce5129604445038b6b0f220e743c9426780d2061c03382ef0032060c09480db0012248c1db822b031e1494035875d04fe1e441338a6b17260442177c009168e1b3c332857d1a923822110c46904422f1a176cb9714ca28144bb8b630102112400c816f02e6329c10c87910a32130c1f48a5085a318e46228528855314643184267985e0eac1c1896c8087060c32380430871095627984c90f0107f6367892708da345c6b8839b171a26941ef88b10d1505c600c859481e30024367860f0eb501a603480f102e200040fe806304aa0bb418d4063801224c442f806304632d1c6ff41fd82e201a415480da82e301a4061817104aa0c6c0fe8a6a82e305c403480f10186002430881fb09560cca0fdc92f1bfd05c606181fb02e209520fdc06900121d9406184ab0125030e00481fa80d3099c118831b14d60e8c5308b2100120b1c20f826d070e11940c18187018601a2163c931079204946294267801203c45a3892f1bfe049412ac0f100122d1c4978dff000212ac0864231801218440ba80f1042a030c36a80a90956025210ac009125e13520fec3a31726010c0c18647025e07de5d9848282e7006436440c3883e00643c985a514d60e8c5c98183030e0e2c0618ce482d7184404a4161895a007a086cb4703b103c625680da81cb0edc39840db801205d206cc009005621746fc80c505f61e2c27440c582ca05ac00740ab871601ae20b806a80ef006431a406b88d6110a034c13509fd014e6c78172808701ac17740098012007c09280430c2200ac0bd8053126624d457e8ad316021adc37b86fb00ed014e0048125008601a4015817b0792007c029810d10ba13942e08a5317d2003c06d8cd080a7010c004812500d200ac0bd861100a603e400f8d0b0156107c2d2858104ce18d45308b210b42141453583a301e2060c1fe812d026615fc4a586db142228b431d851311ce23a42cb4043801201a41e4812503ee0024092804309ca01a41e480c5085e13ea062c00900a602ac07c831b14c22c842d08a631a6e007c685841f0b4a116428589f10f8a002409280ab063629ac1d18a611642359402980f9003e342c20f85a508ca116402184e500d2105c078844304aa252c4dc89d3161a284423d80c4808702ac18d8a631a6e297c5ad8a65041e29ac05a875d083e002400f8d0b00d2049402188510276134c2fb887d11922294453836b042901a600481250156014c034801f00c62ffc4998611126a2bf45698b010d6e1bdc37d8077190205ea03bc603056a250421181fc80d3014c004801f0156018c4998b470ce602ac0008319076619f2031c0f9003e342c20f86c880a703ac004c0ab0956002201fc5e1122e178a004c0ab095a00fc5a3800900a6000436f885d00d237e401580630f76150c580879d0cbe17f46cc80d9104901a602984cf001202ac253849b007e112c2b68a03140a2d8c5cb864700d20204653818501d235740b0898503aa0fca034c6d100c72d1c6fc87bb0a862682029c009007e2d1c49a8069099a018c015817b00a611342908a0316c601dc5da85410be101de3498b010d6e094c15a8337072d014e015817b168e1b4413e805280d324d45a3885d02da0392031c103001302ac253849b007e0024000806300d201da0b0cc470c9a2ecc4bf81d307e502f609c876d099e2fd45a88d0d053617840ea850b08ca2dda034c44d0272133c2908c8313fe28140348bf5172e34340c181d5014311ac6fa4077968e1b44054857f086e20d46fc822905a61822031c139099e112c2b68c8313fe28140338081196e2fd45cb8d0d0c26074462382371a061004415405d805a2ed43d481ef0656340c0de827b08ea106415b4009807e01741e0800900c630bc16885ff104a0d54085820680c72d1c18c80630142209402a8571049e0d92031c3c11bf2219430c400980ba0f0405584a7093600fc5a384cd10a204ec03180e9106a002429089ff140a2dfc5cb8393030a0b940338ce5067a33e46fa840108ed002636880a90011018e266803f0672355c217844d067a0cac19f86d100c60ea202ec03f168e0c6405584a70936112c02e8231025204bc09a80770ada280c5028b631b4e2e5c3238bb3162a261462389b9017a061c071816107e6104425d41618da20b1c0b38173185e1e6415a81bd0c1902f60338081196e00b45da84d103de06f46814077846204d409780ab0936129c02e844b007e2d1c25e84c90852311c3268df512aa2ecc4bf846b00ee191c4ba897312ee2c845ad8b63017a12e4295890111fe18c43eb88a50ece0582118c0ab0936129c02e803f168e0c6411880e301d203cc27b856d140a2e5c0c28067010232dc0b982c7046e340c1fa8c2e89ef112c05584a7093612f42648c470c9a258c3098bb312fe25dc0358b631b4e0b1c1f9804b09770c9418e8803059d0fce10884f7042d0b1e368816702e6070c3cc82bb18da15c2118c0ab0936) (ReplayFast.packedGroup 6 0x40e36381bf00aa340a029c1eb00a50256363873500aa00b43d54075934a186a02ec103007a01d407580330012025442e816d126a0c3430a86030362017413e8357105a0d8204ac10300ea00cc0758009100e021401e810d01c60254253849b022e37d42358bf10a6604d44b9897706522d4417b803f0ab2159a08bc0f3089600244038085114e13242508329140604d46d38d3708d60c9c46389b9096504362258009100e02140c38ca712ea25dc26484c31642369c69b83270b320f9c1848df5179a23ec28584b9070d040e07580090d6600f403a83b10066112c403810d12520fac24d80c50206036c6fa885d02da24d430a846b0c06151c416803b0b0e0d54138410d8152040e07580090d6600cc225880707d6031406d8bb901e603a4004849b090a37d4512807108d5036e00486b30896201c04289b5030e07044bb84c316c60bdc64b40c582de229c5fb8a0281530ec43984075970203aa019c03d001200cc180803d800200f2002c00500961f2a01ec075003e02a42258009100e021401e80f901e6133c4408329140604c41118da7138226e419387d707de12ca003c0f301d200240038375149502a601e80f9177202a403a801f00121ab469a8a6b17260e8c430803d01f20ec424d84a7018a35cc2508df4818b01d400f84a7093600243568d3514be2d6c5328c2314d630d45308b570ec2107c267803d10aa03cc0748c51053a2bcc4ce824b11d224744538df51512240c159804d117615a2054c075007a215407c80a9003e2ee406d84350189036e03a801f007a03e45dc84a7093603cc07480090852311c1eb895f12c626741a682cb1bf21f7406d89af13621944230880110fa226206dc009007a03a40798bb30a6603e44af834d0eda04e403a801f099e2154686829b03c2092c28584b911d217841858a3b07fe31aa062c76d027201d400f84cf007a215407c80f301d2002445380c5135a26c469b8acf1446039448e86a70d3623f44a98801118d031600f84a709361db4267829b15e62ec44e78bd712960d3428584b911d224745648acd07fe19443ee8df8807b01d400f800901b600f2061c453059d00f603a801f007a002406186ad1a6a29ac08d8bb8818701d400f84cf007a030c00489290e76036409c876d1772046c0c18a2515a225cc5cb8bf5140a343414d84a109e608ec07d8287050a08b44bc81bb11ca355448e80b7117a229445f82b30ad214cc0f3403d80120314356863514d60e8c5c98075003e060c0c3812b0079039648e88fd1191031603a80c3003e12ac0548139094e126c00484cf0eda03140bf897512e625dc5908bf516a22d6c17b8d0d14460394214810308c22004314856707b2333c2eb82c4820700243dc809f108a096c16240e58eda133c4538bb103c6247447f85b8818b0024036806700ea030c00f84ab01521db42678139094e126c1db8df90fba216c17d8609067a0af41bd8373085e0e8414b870b026e169c3338a37145e28cc66b8c3516a234dc561829b073e16dc2f08d790abe157442282450c6e31aa054c1df015203142018c13044e0622062cdf905f618241698373018a30ea06dc085030e2e5c50288808187030c03a8d09003d036649480e4818701d40b040a990ba0edc034cdf900d2148a03ac07501f22ee403a8125099e113407980e900121acc041864b01862d8c17b80a90432085c09c8cf30eda09a40e9829b08d6252c4d78b1b041e194440c88451af1030e2678a030a4102a6226885501e603a400486b301062d8c17b821919fe085c0e98bb3000e26145098bd9094e1af203ac0750249027e623866118d5025639d816681272a0408b800880eb14f4004403d947200241598388801300f407c8009177101a60b2806386aa1232004c03d10aa03e400480690002024c20f804100ea040c031875d0f2901d6034803d01f2002442a80010126010420f82c7099a01d43ae8bbc812724bc118407580d2002401e8855058e133407c8611042a01042798a0716d618d4349801901520252034c03d10aa03e40718009018604341d8806906660c6c53583a3172602ac36a80750102024c62781c3049e30bc6c68de281270a0c11c83db06a606ec11a408188d22f4c61782aa80eb0c6c5358b93074604e4309848280d300f407c83b1001201a423880a903660cf2034c009007a03e408683b101b20c6c5358b93074602ac0614045883e11240408019173a18d44b7804514d602d400b4035806a08a2021cd5d090500f601e80690012248c03a80db008625d44b98b9705da2c845fa8b5b14ca1b54049875d0c161e443c7870b0a32260c35a86670cde19b4686808904ce027c6278571049e08845c2888f185e0a2410d828484cf1b54491883104ce15ec5ef853b03fa00c468b822884cf248c59587f303fa2e32115c12f08ca1782049c0090daa248c3088093132a0cbc70483cf02ca15d442e85050c0216041ec4043807a036c03a80690012248c0c3818300ce020409486d51bee1d740218d4902722ee40788a0716d61e443c7860b0e1614644c186b50cce2f440f6840f03fa2e141418239111e139c128849309a107f623484b717a503c656080fa80eb00f4034800912462d1c078807503fa039c0008495021907f601e806900ea03c400480810892320c19c835f0952043203acb47001204941f8403d807a)) (q (ReplayFast.packedGroup 6 0x92c297822a808700b400d803d001202145fc8b97140a0d62016c001002a00f43b280a9008603cc5dc876100360024042841f0c3a30840168a6a8087005401e8765000202a400480851c22061a01ec01b002a002401e80490b0a000419689230936012400d803d0012161400a8001065a248c18d8a6b074604e40218471043e019c0bf841f0a4621542538df90fba03cc267875f186a0a6c532820f14c202dc579899d139e092c1a6862f0c5a23a4377865b07fe08fc2f04049802a24bc02184710da63544000812d078237e441a82fb0b220cf402a889e808700f409c80090106010c3af80190f22012466a4043802a24bc01e83c100020cb402187a510ce37e417d878b074213a4034805d06ed01a600482011815017642a80e30012020c00d8015085e2c0c23d848b00ba34344d6828116c60b7202ec1d503a60282021cbb90036133c01e876d02720024041817f12e62fd414e81d703a607545ad8975164200543d28043109616e429584b91882271c48e40438036133c3b6813917ea0a745ad8b51002a002448f85e7124223ac2988bea807b005401e84710782000442e8068807b005401e8043009303cc00c801b1a6a2ee45358b930092088c1c54049803600640048d3514be2d6c5358c35016a1d8426780f301d2020c00a8c5112ae09a469f83e30299010e00a803d003200240418bb9083e2b5a01ec92f107100b65c98042803705d400ac03d005a002400d80f9009200540c38b9714ca131c3568791140a2a042ed403d805a00243568049002a006c07c8187172e299431a89771a6e0bdc6d38975164200f400f805d100e113c44e805b177e3374126826b01ea141c33c8cc503d20c0c247898f0cc203ba02ec02d00121ab4024801b01f2061c5cb8a650c6a00f427a401b80920054016800901d601e4403844b003601742a78dc9144a0e8c5af8b93030a0c941c2856c80bb03ac03c844b0012201c00a802d00921ab43c98b9d104229ac1c28b60803703ac03c801b08960024403806d002a01240c38ca712ee12fc262805c80f300b4024803d00120d3c6cd80e3199101b60168049039e0022024c0090106007c0498435009201e40368085002a13c41b34093807a0024042834f01c60054041801f005a01e435684cd09e62db45028a070ea61d645cb8b6b0306131c4044049807a0024042834f01c60054041801f005a019c3568d9b0f2629ac1d18b931a92060c04981291b1e07ac01c842f080613cc12881ca807307ac2878b3f04f2195c53a82b4802b002401686ad0072012407c8015010a201c0c3844b16ca25dc6538d370bd5005604e8039009203e401680090d5a00f41a783b70246063c00a8187172e281453280c902061e4200ac039076e02740c78049007a00241a78123005a1ab4033808302061e445358b9301ce217400a827681cf012401c803d076e02740c780e7085e0872073c039076e02740c78049007a00241a78123005a1ab4081879101ce29aa081c74f0eba0b32073c03d009200241a7812300720edc04e818f185e03e401683a31726060c2798129002a21741868a79074a0cec62289e90509027601c84ab009300e4004803d0092038c04e8bb90037112c0048807010a00b4356841f0c6a208400d840507110126016803900121ab40248085100e112c0c38cc9194e25dc20f898308fa101402ecda706120f9c1934049977200f4004834f005a107c0248d8f199200f417c8009069e0ec403387768097118c27e4049895a00e6004802d0d5a00f400f808301d603e40248853100e25dc1358cdd136a0bdc33c804b18fe104452240338ea6091a016c03300ba03e40048807010a00b401c844b099a12a40e084ab1252077c09d8851044a23644b9897716fe369c16b8d628073007c01c8033089e00f4499802d00ba03e40048807010a039c47882a10c2a04ec428818112e625dc5bf8da718fa16b40c982d7113a303c17940e7803e00e400486b3005a00cc02e80f9100e021424f80e7027621440c08363036e25cc4bb8b7f05ee34dc63e825e81cf00cc00f844f007a24cc02e80f90012201c04289350c2a2bf456985470e1604dc340868513521554094818112ea25dc5908da7070e036e1588bef08be09ba01cc033089e0024359805d01f2201c042803d0b7625dc01c826b136a2d8c10b8679093a32d2016c02d00ba00cc07384a90e7600f449480f90946036c0128ae9024207146174025804a1eaa016c05d0956039a012c9a5037e00b40b38b670049039e01e893307750176019805d0012201c07580e702760214266844b10a21924174810308d60b9c1c48bb882070024403813b010a133422588510c920b9c382810d044a06dc4b9897716fe369c69b8391064e11fc1f38df506122f3447d40e7807a0024019808501d6112c02e84cd021a24d430a80e701c603cc08b805303be040c08d817b03762b8c574855300520c1412888730199045e266844b0012201c042803d0d6614840628329140604cc6128b631a6e263c10b859903d1039e30a803d001200cc04280eb08960174266810d0382014c0738103023604a40c0811712ed046e49a82bb14920ad4275825308322ba431c8b4d04f6303208bc49b094e112c0048807010a369c17b8d37064e0c94158889d0b320ba42148c471436258c29f856708c2030a086c855194d) (q (ReplayFast.packedGroup 6 0x540f6845d0a22322a01cc0070002010c186816d004a000c00a800904ae00e43a7810307b611a401b828303d6011c1ab8d8f0a76003c608861a8073001c000816d0086005412b8003083e21741d8830d004a0024042861d184229ac1d181870c8e038c0748081105a0a04105896f1916093c2e7803b008e0a8c1028b1d0c0d00b600180091306006c0428855030e2e5c53287930d421a5450283230ea62e3c318825509e215ca012c01b004a0024000809b01c600540038471000600b46a48b9714ca010c6c7850f0d2628fa016c015000e11c400d80090002026c0218d8f012205a401c4025802a001c238801b0012000404d8003004a148c3ae810b043e019c19140258002001c00a84710095008e31a8002800f000c00c80090106006c0168025099a008c224803d0b3e279c5b68a03140a1d4c3ac82f7172e171400340238006006c011802d8006006c00480df172e281453280c8804b00940168517007b000c00d800901060bb40c3402d8006006c011c02d0032002404180010136008c6c78977172e00ec5b182f7140a29940b787930f221464247875d0eb234446628965002e084c5ec843f035900b600180190012020c42a898315ad0096001801b003200240418001083e18d453583a31726008c0b980ab0c8e03a402240238002006c004809b01c6061a001c02d000200fc00a80b3125e002401e80850036000c07c8025099a089409d885112e625dc1b181b716fe2d4417b80bb0b5a29f4280839107260ee41a38345073212ac39d846f0e9e269465080230c7606fc4b5851d0f8200442934025802a0004016892f007e1b4c0018025002a000401681fb007e1b4c3cb813703de00dc02e403d8006006c00480010136048c00a803f08e21b4c01e82f0807f012401f8009000601ac06f40498002006c001800901be00fc26684a312e62dfc0168015007a0fc430a85ad01f22144041813b06c60e4c65a83350e7625dc17b8b631b5a0a140d08967042210bc120403f800200b400a801b0006002406f803f09561cec492897716c601543d589a50ee222346a18473170900fe000802d003600541db803d0e76063c19a803f0d8a310a01fc001076e006c01e818f185e00b400a83350e7624bc3d58049134a1dd422d8b03111a194c2488285068207242b8403d8002006c16a8008805b006c2548003802a01b4369892f0002010c5dc801b0936129c04a87ed0cce00fc059813b0012000c04284cd005a038c029803d071227844bc846b03ca0ba4299805080a7000400a806d0da6010c029803703f6000c20083df04a206941408489037621d411a402d807e000400a806d0166214400d84cd125e010c5dc849b094e02544d2846f0e16014c09d8003001200b44ba897316422dfc3148a7d07260bac04f406d80860004001803f002a07ec30a813b155601ae5cb8a05003613344f3403f802a24bc000803f0da6010c0298095006e269402ecc2f09a20adc2b8825118f500fe5dc8043002a24bc054800300da03cc074801b094e11240048085090a290c0358977172e28141c589e7189a11ac02e81350a6600fc2ac850b0b7a1aa447d406b8012006c2428a250936129c2248085082e02ac035894b1766280c50289d3071226145b18da7069a01d41928c9712ce1aa40dc40758ffe2014328406d8086005449780a90006006c0048085030e2e5c502897705ee369c4ba8b210936129c224838b189a05bc2148c4712c601740348629013e1ffc29884570186159a034c52b097218c202ec2f716c6002434e80ac80ab000400d8449002a2ce435c82950b35010e5c0801a805b005400086d3003600240428225030224d44d48129005a0ad4524825317a613ac0fc8cbd1916109405781bf00b2362a01bc4691bc500b600a86d3000201d405881bf04a2282a001c00100360054004809b000611c42208d8f125e02cc01682a701c100b60008003002a006c00480cf0135000e000801b002a00244978839006e00b40014037802a24bc41c801b0012000404d811f005a0054000801b00120b645d382d5107900b61538bb88007006c00480010136005408c4001800200dc01680f9001202140c38b9714ca2814001801b0ec234d4189878f092e128c34a86a1091e27ba01bc01b005a12ac00a803708e20edc016801b031e2cac41882fb0f0500de001801b070200b2001c00100aa005401b8043124a00b400d84a9092e000c0ef4055802a00dc369804308e20126492812d11c500de024801500862494016801b092e000c0218049002a185401b4049801200b400d80df12e62d6c5fa89751642010c07c80150952125c2518049086613c410680fb157a2a8c06c8d0d0eda02f409c81d303ae0a6c29888ab0fc6032c06340498012020c00d802d01f214e2021c01b095600b2002caed07ae262c4e7800503cd00f607483d71bea273c3b7846a805b006c01e8009010a133c016813917f21db44b98b9717ea2814532829b008622bc6108daf0f8e0c4c3508320808700b400a803d0092010c3698517003600240428bf912e62fd468681d1172e28146418313085e0e2411b8cbd08d600ec0574049805a00f40218bb9002a1b4c00d8009010a2fe44b98bf51a1a0744267876d02720a6c5cb8a0516a225d459084ad19060c4c24d842f071208dc65e8bfd12f202bc01d80cb03ce) (ReplayFast.packedGroup 6 0x762000c001001904ce00083be826300042f4412f80020922096c00104c504ae0008ade82470004156408b8002022a090c0010a3d047e000823c8237000433141198002190a08bc00105fd00860008020805f00040174115800207ca087c0010dc9043600088d08217000436141078002187a082c001078d040e0008d4e81f300042bb40f78002344a079c0010b9903be0008df281d300042a440e780021382072c0010a35038600089d481bf000452040dd80020ed206cc0010e1d035e0008db881ab000411940cf80020632066c0011b75032e0008b408193000426c40c78002054a061c00102a102f600086828177000410140b980020562059c00102ad02be00088dc815700040ae40a980020552053c00111c10296000810e814700045a440a180020452046c0010119027e00080a4813b0004053409b800234ba04cc0010c4d025e0008b34812b000430b4093800213ba048c0011211021600088b8810700045be408180020f2a03cc001032d01de000819a80eb0004597406d80020ef2035c0010b55018600083c480bb00041e640558002057a029c00102b50146000883e809700042764049800208ba023c00102950116000814e808700040824041800216a201fc001012d00f60008098805300040ca402780020672011c00103310016000819e800700040758003000a107c0ed86ad0046133401384d90eba21443c48a6114be298c5ad80f71a6e022401c893d09a6229c3ae8a2311d2044c59086ad10c2107c253803d188215940518b4a804f133420f8a588047000400280030036076c35680eb078a045420f815b032a066c30b875d0f12297c5ad802717c2008c20f86ad0f12298c69b8a5f16b611342538028805b0004052874c804717b45a4809706aa093c0114029893600f2013c001075e006c08a800302b60654033800501d612f426484c307da113400c807714d6299405a8c23042e074425380b10c9a2bb4127897f1316049c2e6402580021ce2003c00103b5001600080030036045400283c50b561b0c47080270052000408a828104a20332002c0010036001c001c00101d6133c0018761083e006c0168c1b14be2d6c012803914c634dc535895d186a1ab4253849b007a113421a8d810112052437888a5000900f650b837901c900e64238ab2804b0004012801b09b2000c20f80eb005a306c5318d3714be2d6c5358c350d5a1d8426784a7093600e42258807052203945e68379108a32c201cc001022a17b428f81570b5208ec13040258006107c01280ea805b000408a8861099e0f1422a831b14d62e4c2b68001078a115459a80a703320cb441a8177164a197a012c4cf14b1000e0008627078a006c08a85ab0d86000c4f188b9012e035c06a802380020454548823480070004001801b022a1b0c2d583c5004a008c70081770f360732011c00102a6009c01140258002006c08a86c30b560f1431383a7165e008e0148001022a081c140820b0e520992001c0010036045436180670b5604a41e280eb099e0b7c0528003014e17343b6844d10a2277405b872d13fe280c5fa8b7f16b62d8c60e8a7d072224f41ae8bc5035605f200dc4ad01d5005600080a702d5000e00083af0005003e0fa8bc90412170a001c0010c46000c083854d0661002621d8d84800f056c2d540038002188c50c4001805a003c00d802301f2001c00184ab004a10042648009008206f41ef80011a920ce44b9840916b60222000c00104a2001c02081bd0376008c0018571185e1344170828b050d002600d802301f2001c00a8009085e11c40428ca6804b006c01184a3092e003c001800901f6311c05c8b9714ca28343058daf06a1003e0048023003600e40428001000e00b407c8015007a133401f8ca7085e01040dd81bf02f629d41ee800f09d607b428889a91aaa0092007c00114ea05ec003802d04a229240f581ef05a2003a020c001000e00542168c450082082a01ec009007202140008007005a006c01180f9002a05b4186803d008a329c217842d00850116000816d005a001c186803d097a29e4021c001000e008c00d801509560d2c62281fd008100e6021870b0072006c266803f002a001c2388001005a008c001800902c610046be8a75008a047406e8046808700e4001801b099a010c3a7803f002a001c2388001005a008c004816308020114360811d01ba3114023c25308160a12022c0151246001c238801b0012000404d802d0a1e0bf44598b8d170a2a3c0bc888f01a620bc6b386068087006c01180030f1e2ef453583a300c100e600a800708e2006c0048001013600b418680390e160106142829f192500e60008007005a0054238830d085a05b400d8009013600e43a782af007e31140c88511192500fe00d84ab004500e6000816d005a001c186801b0046000c00a858f00ce368459f8a750c3612ac0c8402d8046006c0048001024600b404d402380462ee2012c001000e0a0c01281bb037e06f410d800f07ba0f7c15a8059084a094c6c540258002001c00a803d085a0d2a011c039003613340128009010a000c20f8041194e13cc3ca80f3140a281c3ac8753172e2dac0c28811004500e60018009007216140128015007e248c196403f80061d7400d8009010a107c18d8c2114d604d409783a31726191c0fb403980722ee201ec001000e)))) (q (q (ReplayFast.packedGroup 6 0x9c3d887ad01362ba438085c90b450156025808500e2020409280950952004a021c04b010a049400580710102000404b80550236010c07b80050136168c02f842f01ba34b202ac00100d5012e092800b00e2136c0008521140e2dac02586b3095234d404c89290e76351402a4075812a242a02ac0990102242a025c125001601c426d8521140e2dac0008069051a010e04b809d010224a44ca8879025a2cac41887f109b9010646684a300850046284853511f500363338dbc801700041db804b002201540c7800b00a630bc006808500a201d408680b1173e1142006c001076e01540c7800b185e014c03a800d0082219c4ac4041985e014c5f483df04a23232017cd0900a9002e03a8083001611c4017400b809600443ae80750106003404b86ad0f2229ac61a807100020edc02a84cf001500be1db80e918b6026c090400b801a02141db8b2b106220a443382fb09ba002c0178d9304760102041c0010096006403883b700aa063c595883105f6164c3c1407580e200041db84a900a901c60008bb880ab049452a4011876e000402a885d002229540c78c2f038d004604a8069002101ae04e867080d3360c09240638002303c23340618a160342025c3b7000202642154047892e128c0008921123e229c07d804708b223b42ef88fb0a66141c07683d8808f229c6078abd06f223bc23086e70839011623280468087228c6fa837912fa118457740038be62332000c0030956000201fc0a3007e093c08a82b903de086c3be88ca807b13242df400f9792328c2e1400d876e030c021809b010602cc013400180ba0034000893104e90036001805d0095000600680450eba107c00f8d0b0f12298c69b8a65184629845908a5f0002000c403800f0012172c038803c8097049404b84b5006101160018045001a026402e804a808b24cc339403181ee011405380f3014a0012000c001001a0f24030875d083e007c685878914ca083c092803114be2d6c5308b21000612c4629893100c60dbc034887d100213e2034c00d10a2000c3ae841f0f12297c5308b2114ca083c5ad84b100c60db431e84d314c634dc1bc891916f223f426b88c50ff629a2031c00d10a21d7420f85a10c52114c2838cb10b5e135c0a385d28003049400184e500a60f2425a8c530002010c04d808314a621ac0134031812e027404980270252014c0538851006229c42f3406187920034001835b0132012e49988790b6a0dfa01ec49f0079011e09f85e4807b101c60780ed00d216e201cc94f12e2011a00dc01b0079003600184ab0019008e04a806d017a039c02180a2801b025401c841f00460034001801f024a342c091805d02ea02ac043880700ee004c07c80e3014a015c02c858d03fe141c24f8061070e2c84258804a80c3113c2c0837d0f1229ac5af80da8097271453082b114a21e2201cc023001a000c01c84ab007b00a449a80ab0c2a007c091805d0a8e004c07c879b00b2155201ccc39000500a630a892f1bc1008e25a8002803724d40558615003e01745698077004e171c069879b0ade250200ac0950029004600880c2802b02040558013011a03e2009c005004e02e404d40118232023404d400d800612ac25a809507920414021809b010602e40134003801a0054001802101d60c6c52f8b5b14ca308c53580b50eba00442248013003212b425380a1000e021c10b821900b607440d0820b0502160c129877d0c72012c31d8be10036212c3dc8989085202b420a8c3e8037004c07584ad0142000c010800d003200442248015063629ac05a8007010e08640d0828104a6082c2c186390c76085c0e8877d0096129c52f8b5b0eba2de448f84150cf6310200ac0eb0026018404a80ab095a028403b40118006004c0308021001a0064075841f095a005405084cd0206001c04a86350eba21445308a6b14ca297c05a820f16b62f8449e808f11d223f4450801100ce020c01e824f05020a1c0d0865d0f0e160c10c86d905b50046050813300522c0c09480a704a2179c2f28011050214bc29987e70a3a0684089864e8027000c010800d01d605c40068013083e000c010801901d61d843c68a5f16b629941078a6b186a129c24d801502921bc4428808f0bce1f9c5f5401580c200541aa8353010617fc13f4015895a028403082071bf20b4c42d82fb00ea13a2009c003004a1d94006841f0042006407587610f1a297c5ad8a65184629ac5c98a6116ae2c8426784ad0142006c0358039109a00540338083013a02dc1c5816f0852261c3dc84610ad60fe40098596802b025400180250eca018403580eb095a028400d884d099e003420f802100321d843c68a5f16b600e424d84a714d630d45308b21021e008c03188d70252031c48e8015031600444748113180209b405f83f880d7000c012876501d612b4050801b0936129c04a800d083e008400c87610f1a297c5ad8a65184629ac61a80b5099e0184490891f11d2018c0338083013a02dc0358017020210cc1258bfd071101ae0ea81d303ae090c1c440638042008c09480b9018e0a741698beb0fba1c9200dc09500c2015442e81071bf2018c041400d80060084006809900c224bc012801b014201ac0fd810b1c0204dc3cd8870826f0284085809903f624bc012806b1c0205dc03081cd004104d649083930fd22faa006c0030132) (q (ReplayFast.packedGroup 6 0x308c0208aef0f6a141c444400b805a008c01380c9000a201c00a86ad0012003c266844b000218bc45280030016211c25184971af500b601180270192001440380150d5a002400784cd089600041ea82e7114e2334001800b155e2ab4423884d16be2dac18f87890586123c2e84027800a201c00a86ad0026002400784cd0896021c52c85d50ada2db428c848f14061d646d3801d064d008e04a80110156004c00780050002008c04f802d021a03bc2a28065004e108418380b108362b1a013c0950f7a21642fc4023802a00440038009001e133452c8015091e14640048005001e13342b68a031a6e00642258001094600bc45380c50212232440181dd0a95006e5568b6b00ea03ea007c00900da0054002844b0036003c3568011004e008c3ae8001021a00cc25e8b6c8067014c0588b9f007e1144028400f804e001400d8807002a1ab4004844b0002260c60d8a6114d629945318b2116be2e4c6118d37119e23342cc88a71146129412a856d007a12a424c8a99019226ec32c8b7b05ea220c0074027800a006c40380150d5a0044004844b010e00cc0628071004e1d7467684a301f629ac5328979189a02d46118126804f006c0198011002a002403686ad00a60014225809510ba009c07c805700b202442138b6c806700540048005010e201c356844b0002260c60d8d3d14c229ac5328a63114e228c45280b5184634dc0d18217034e111c02d8569119e152c02680328037004403680130061004600a8009000a00444ee8a0716d6006c3568d34803700140048015002227745038b6b13fe2d6c5bf8bf50036133c3b0844b0cee131c0b885890526123c31889910086022442886f1114e2b92021c693012e04ac06e402f800a002422584a3092e018a008c0150012133c002850d0ec2112c00080110d5a2db200dc015130600540048005089619da008c0970021005600080130e76006c04c8929054237ec4d286570caa0a141288014803f340c46580a280370004009873b013224a43d887ad0cfe006c00080130e76026449487b10f5a19fc3b986570caa06a200dcaeb0c721c0437f822c8027360c004401180da33da007c325063e01fc271400d87a623ba004c0050002007c2278071001a342c02e892b024a003c15285030062337c4038087097a34ac26f83e107ea0fdc0088009002a1c2c3978c4500261d744288789000629845358a6514c6228c5af8c231a6e03d416b807d0ad6233c28382470a95004e01880ab012a004c07c879b00b21dec2aa401589020a12004c005003e01740068125001e00c4043880700020a9468582b113660022008c05d000224ac0078503001a049466f8d2b07ee12f40028031100e007c685844f0cce1d64452865311ca002a007c00d024a007c6858071000a113c0008983001e201c0438c1b095e29845358a6514c602d46118d370346005c0d3856900b616644678009119a013466287e70065003e03880ff001a007c4c18125000224ac02e8d0b000a113c04b899510f233dc3ae884319da29845358a6514c6359459080b516be25741078d37095e1984007844501ea170c00488a300220b5c00b81a706050046033807b004e2cdc094838f163e06bc2f3400f80e20174000892b132a00344c180ff003e1d746768a61164219842578a5f16b6001404b8cf710f2210c68587fd100625446358ab7093a169415f8c4701a20de42f7400d803e0014000892d00ba0264006873b0a0629cc3d6841908f20f6c1fa83f71bca350a006c09900ba01c4002801f089e0004092801b001a201c043800f002a04a4029849d089e201c043885114421acc00884af1be9004607f801110a2021c017804311f6141c2c640438a160eb2017ca3b14862c845af866104dd005603b80270f36171a006c099125a003435b877515a5003604c8b2918c230243d8400b96e22332002c001000a00bc5dc8015010229540c7849700160214238810d167e0cfc0dd883105c5002e0008081000a2954005802f006200544918043008e1d7442884cd00322db43c8842f14ca297c1078b5b011224f4450800d0866083455e8aa3009301844f688aa808f02641f8401580aa0014040802f00621ab400a875d00022ee452a84a3092e012445388a51bea01d452f8b5b008d01d61e18788808f0004002802f1772020452a84a3009222940188055002a1d740058851099a29845328b21041e011a024c0050102000452a8055005e002c00a806b021a00c402486ad0eba2144266808900062b2c5668acf0ff6200469b820f16d623243c482590c8a123c549854b109e14bc1474049810a10bc02482370376295c053867f026209e40654031812e00c2035c44d003234b2017c001010200ba02ac081000a0264049805501360234054802680ab001400080990102295425480ba809723bc2a885f4800b002c00084db01020014491804310a21db40a4804b010a11c419e811705ca0e4c57c89e103a22dac5d482368097002c00080051246010c0a4876d10a204940388081031e136c034804b003216243c8843f14d6297c61a895d16b61bc41a181348097248c04c873b01ae1eb43628b390e02310a021c08100e90016092800b00e2136c000804b00860154428876d02921c1425480050d5a1e4402fca6114ca297c590820f16b6011a002c08501020264494873b000a) (ReplayFast.packedGroup 6 0xc5b680c109e62ef44ff851916b61ad43368b788017001c009800b0952003400380cd097a003c00480030002043401f80b1173e0052005c00b0026001c2648009001e1d740068005089200640438791095229ac53280b51726308c10c811107d225e46268126802b14dc11b4013800e130c26484cd0012003c3ae8003000a0004010844900321e445358a65016a2d7c611800b010e007c3d28309188e325c0d189630819002e0038003099a002a007c00d00060004023400d800e002400180050002133c3b6800f0026008400a8851108a212c0978017003628044ff8a0716b62dac3058d3502261a8447d8abb152e2a8458d8ba3110a0f44006401b800a002400384cf0eda003c001801300420054422884b00022144097801701e20c4c27984a3092e07c46078a990f7220141618461003e1a8447d88850c162dac44c40179b5e1a545328b6d184610f421881f100b62dca00ac069001e00243b68007099e005400b801b13fe281c5a88b5b16d6011448f860b1a6a1a8431889a313d60054004800f0036281c5b5860b002e34d435086311322001c26789ff16b62de45fa80130eda314414c81450b61006e00b8015000a001c00180130042003c00480f10036297c30588331a69006e00280070006004c010800f0626133c24b84a3181e2a8c55e8017002a00243b6800116a22d6c5bc8049123d005e00a80130012000c002800700421db42678001025e025c0a480e50a5a179c5218c3512ba2e4c3788a7d0a022a3407840158026003c0048003000a001c010876d099e0004315862f002a36bc297869514ca297c5b6820f16b610f42ef8b79123e125c22c804a802b04bc04b814901ca14b42f38a4316a230d452f86f10cde1e42009c00f000e05c4002400f800e000c000800f0042047c254873a801f000400180090eda001c26780050132003c0a489e713fe2fd45bf8b5b183a214437883910726248448f835d090e075c40b858b11de24ec54d400f80da224a004c0070006004c0008009004212a4086801b188a005a004c007002a1334001801300420024007800500021d8400e8847109a008c50089ff140e2d6c5b58d350f1e1a54350848f1a221f645c587cd022631ac55b8a93153620141618ba30af22214006c00d0fc5008e00a801d109a211c0048761000a001c00180130042003c00084cb01e20c4c251849703e2311c3268c6b15262014161801f0d2a1a8447d8885091e13e45ba401f8f220f9402d401d80121d840038015099a001400180130042003c00084a3092e00744ff8a0716fe2d6c5b58921123e34d43c786950d42123c47d804b15420d1c2c5838c803b001c00180130042125c251801d00121d8400a84cd000a003c26580f1062607c4626897d181e2a8c00f80230d2a1a8447d81b5091e1e3c5358a5f14c630d45af895d16b603f449083490b1604f40a18b4e8047001c00a84cd0012003c3c8851514d6297c4ae8b5b009e1f9c490401f954600243b08007002a133400280030026008400788050ffe0c543dc8347071a27844ef8b6b159a34d44908695115500760038003002612a4010401b81561444070877b01be08da00bc0ab0a22022c00f809b04f206fc53a80d4802700240078007000600140008449010e006400a84cd02e213cc5b6801313fe280c50387590ea62dfc5b18da705ee2dac10c805b0f2614644c18b8f003a0c9c3ff82c9004500560018001012a01b442e8d5e8027248c012400f8006000400786d5013e37da007c02b018e0004003800f099a00143088009089200642798a0316c6004400a801310862cac338854300ce03cc302821914ea068439f88ca80270014007800900e2001c266844909e628046b289ff16fe280c5b18da7002a004c3ac802301ea11242518497003632d4173801701f601ec18780ed072a0dc2011c4490946125c00d8317196a005a00dc38d07260d141b4831d00f601bc01c4013800a001c00784cd089213cc4ff8b5b0025005600280070012003c266844909e627fc5ad80030056031c00086110ec2004c4218b2b1062150c6cc860515b21dfc31985b28027000c01580c70002248c003800f099a184449088a11a1e20c40bc82291656150c6cc890c8023360c003400f8006002e000812e8013001c0018009095200a2004c00100062494012400782ea000e0388015000e1ab4004800f099a002c3ae8851000a112c4038003114a229c07d805f00e9001e009800100220024002800f002a002c035810d0062025c04f80070d26033c11b8d0300f20fd423a8279083202c2003c009001e133400a800b0eba2144002844b005e000c4518011000e008c013801b119e0004251849701f600b4607807511061f242338a6116421302017c011000e009c011800f0016214400a875d001200143fe8803005b128c24b80fb181e25f403a87b914ca11641078876804f008c0058009001e0054315862f114a02245658d37005d008e007800b10a200543ae8009099a0014225800107a20b9c453808900062b445658acf0ffa200c4ae8d3716d60e344648259068e2a52005c0110026003c0048001015602540118027021a002c3a789a90576292415a80a309d602bc20c8ac68017005401186ad000a00242258807004e0324016800b0036233445188cf0002128c24b80fb181e25f403a8a9914ca))) (q (ReplayFast.packedGroup 4 0x842518497002e03ec607802500462a8c00c82c10b160c7a00bc00b0012003c3ae802713fe2d6c48f8b79140e2dac5018da716a22dfc5008b2100220004001800d000a001c2ce8015003e008420988a90036005a013c007001613ca012c0fb072a2c540a0839080470004001800d000a001c00780090eba002c2ce8015003e303c55e8c4d188e043400980210cce18ac2978c45036a022c071809b0076008c2ef8a3b148628f4590895d01fa176431081411629008e0098003000a001c00780090eba002c2ce8021000211940308b15073224f403f84530c7d00660008003001a0014003800f00121d74005859d002a007c5518013004220143ff87b9068e116401188ab16f22b245668acf1642206c1078b6b0bbe00642ad87888047043401086670a5e31142ef808b1476290c0718d6512ba0dc4188838c803f0014003800f00121d74005859d00020034086806d003b30bc019401b8026001400780090eba01cc03f801b0f121a842b0851d07f1006e004800f0eba000428c848f1a2215445d9814104e50066086870b0a32022c12e80e30bbe155c1ec4017863a0da41c64015821a071408e80368027000c0008923000a001c00780090eba002c2ce8097013e1b5406c8013085e22cc49c80350471004e0028007001e00243ae800b0b3a) (q (ReplayFast.packedGroup 2 0x72009c00b0012003c3ae8005000e000c2ce80210026004400080170036247c5bc8431087a125c07d8019181e008c5328abd1546083c024401b886210f45678b6b0033125c6078daf0f1e182c15440178012002c002802713fe2dfc008800100060034003800f0eba167400a801f0a022d6c5bc8a031b4e) (ReplayFast.packedGroup 0 0x400280030012001c006800f0eba002c009885100da1674008810d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok650785 : (runProg 6 (evenMask 217) (s650785,get4 s650785 0) p650785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  intro h16 h24 h30 h40 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u127 := (R u63 Z3211 63)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u120 := (R Z3911 u56 56)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s650785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z565,Z3615,Z565,Z565⟩,Z1341,Z2026⟩,⟨⟨Z158,Z2959,Z158,Z158⟩,⟨(R (R Z718 u80 80) u94 94),Z3793,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u30 (R u25 Z1453 25) 30),(R u105 Z2198 105)⟩,⟨⟨Z269,(R u30 Z3177 30),Z269,Z269⟩,Z980,(R (R Z1656 u80 80) u94 94),(R u105 Z2315 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3413,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1161,Z1871,(R Z2432 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z599,Z3654,Z599,Z599⟩,(R u89 Z1378 89),(R u120 Z2073 120)⟩,⟨⟨Z183,Z2999,Z183,Z183⟩,⟨Z762,Z3856,Z762,Z762⟩,(R u30 Z1510 30),Z2234⟩,⟨⟨Z296,(R (R u63 Z3236 63) u64 64),Z296,Z296⟩,(R Z1012 u24 24),Z1754,Z2347⟩,⟨⟨Z459,Z3447,Z459,Z459⟩,Z1196,Z1913,Z2473⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u118 Z2785 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z622,Z3686,Z622,Z622⟩,Z1407,(R u41 Z2121 41)⟩,⟨⟨(R u1 Z205 1),Z3067,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z895,Z3875,Z895,Z895⟩,Z1556,Z2259⟩,⟨⟨Z316,Z3322,Z316,Z316⟩,Z1042,Z1796,Z2375⟩,⟨⟨Z499,Z3505,Z499,Z499⟩,(R u120 Z1240 120),(R u118 Z1956 118),Z2522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z666 u73 73),Z3759,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1432,(R u105 Z2152 105)⟩,⟨⟨Z244,(R Z3103 u116 116),Z244,Z244⟩,⟨(R Z933 u81 81),Z3904,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1584,Z2276⟩,⟨⟨Z340,Z3341,Z340,Z340⟩,(R Z1091 u81 81),Z1833,(R u63 Z2392 63)⟩,⟨⟨Z530,Z3542,Z530,Z530⟩,Z1288,(R Z1999 u40 40),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2650 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z573,Z3619,Z573,Z573⟩,(R u25 Z1345 25),Z2057⟩,⟨⟨Z165,(R Z2971 u57 57),Z165,Z165⟩,⟨(R (R Z723 u80 80) u94 94),Z3806,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u89 Z1484 89),(R u105 Z2208 105)⟩,⟨⟨Z277,(R u118 Z3195 118),Z277,Z277⟩,(R Z986 u81 81),Z1724,Z2326⟩,⟨⟨Z380,Z3420,Z380,Z380⟩,Z1167,Z1879,(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 (R u118 Z2762 118) 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z606,Z3666,Z606,Z606⟩,(R u89 Z1382 89),Z2078⟩,⟨⟨Z187,(R u63 Z3018 63),Z187,Z187⟩,⟨Z766,Z3861,Z766,Z766⟩,(R u30 Z1514 30),Z2238⟩,⟨⟨Z300,(R u120 Z3304 120),Z300,Z300⟩,Z1018,(R Z1762 u97 97),Z2359⟩,⟨⟨Z474,Z3458,Z474,Z474⟩,Z1200,(R Z1923 u97 97),(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2803,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z639 u9 9),Z3701,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1411,(R u41 Z2125 41)⟩,⟨⟨(R u1 Z213 1),(R Z3075 u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z903,Z3882,Z903,Z903⟩,(R u63 Z1560 63),Z2263⟩,⟨⟨Z320,Z3326,Z320,Z320⟩,Z1056,Z1801,Z2379⟩,⟨⟨Z503,Z3512,Z503,Z503⟩,(R u120 Z1245 120),Z1961,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z146,(R u120 (R u118 Z2870 118) 120),Z146,Z146⟩,⟨Z676,Z3763,Z676,Z676⟩,Z1436,(R u41 Z2171 41)⟩,⟨⟨Z251,(R u63 Z3108 63),Z251,Z251⟩,⟨Z942,Z3910,Z942,Z942⟩,Z1596,(R u41 Z2283 41)⟩,⟨⟨Z344,Z3361,Z344,Z344⟩,(R u30 Z1100 30),(R Z1843 u40 40),Z2400⟩,⟨⟨(R Z538 u9 9),Z3557,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u30 (R u25 Z1294 25) 30),Z2006,(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2693 49),Z35,Z35⟩,⟨(R Z586 u16 16),Z3641,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1355 25),(R u120 Z2062 120)⟩,⟨⟨Z175,Z2986,Z175,Z175⟩,⟨Z741,Z3830,Z741,Z741⟩,(R u89 Z1491 89),Z2221⟩,⟨⟨Z285,(R u63 Z3222 63),Z285,Z285⟩,Z993,Z1730,Z2337⟩,⟨⟨Z389,Z3428,Z389,Z389⟩,(R Z1172 u24 24),Z1886,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 (R u118 Z2771 118) 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z613 u80 80),Z3672,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1399,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z191,Z3035,Z191,Z191⟩,⟨Z770,Z3866,Z770,Z770⟩,(R u30 Z1518 30),Z2242⟩,⟨⟨Z305,(R u120 Z3308 120),Z305,Z305⟩,Z1029,Z1771,Z2366⟩,⟨⟨(R Z480 u9 9),Z3465,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u120 Z1231 120),Z1933,(R Z2487 u80 80)⟩⟩,⟨⟨⟨Z113,(R u63 Z2807 63),Z113,Z113⟩,⟨Z647,Z3708,Z647,Z647⟩,Z1418,(R u105 Z2144 105)⟩,⟨⟨(R u65 Z226 65),Z3082,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z920,Z3886,Z920,Z920⟩,Z1567,Z2267⟩,⟨⟨Z329,Z3330,Z329,Z329⟩,(R Z1068 u17 17),(R Z1815 u97 97),Z2384⟩,⟨⟨Z512,Z3522,Z512,Z512⟩,(R u25 Z1256 25),(R u118 Z1970 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨⟨Z150,(R u120 (R u118 Z2880 118) 120),Z150,Z150⟩,⟨(R u30 Z681 30),Z3769,(R u30 Z681 30),(R u30 Z681 30)⟩,Z1440,(R u41 Z2181 41)⟩,⟨⟨Z259,Z3141,Z259,Z259⟩,(R Z958 u17 17),(R u30 Z1607 30),(R u41 Z2295 41)⟩,⟨⟨Z348,Z3385,Z348,Z348⟩,(R (R Z1118 u24 24) u54 54),Z1859,Z2412⟩,⟨⟨Z546,Z3575,Z546,Z546⟩,(R u25 Z1298 25),Z2015,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2700 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z591 u16 16),Z3649,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1368 89),Z2067⟩,⟨⟨Z179,(R Z2993 u121 121),Z179,Z179⟩,⟨(R Z747 u16 16),Z3849,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u30 Z1503 30),Z2230⟩,⟨⟨Z290,(R (R u63 Z3232 63) u64 64),Z290,Z290⟩,Z1003,Z1750,Z2343⟩,⟨⟨Z402,Z3437,Z402,Z402⟩,Z1186,Z1899,Z2464⟩⟩,⟨⟨⟨Z87,(R u120 (R u118 Z2775 118) 120),Z87,Z87⟩,⟨(R Z617 u80 80),Z3680,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1403,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u1 Z195 1),Z3052,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z774 u80 80),Z3870,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u30 Z1523 30),Z2255⟩,⟨⟨Z309,Z3318,Z309,Z309⟩,(R Z1038 u116 116),Z1784,Z2370⟩,⟨⟨(R Z484 u9 9),Z3495,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1235,(R (R Z1947 u40 40) u54 54),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 Z2819 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z654,Z3733,Z654,Z654⟩,Z1428,(R u105 Z2148 105)⟩,⟨⟨(R u65 Z233 65),(R Z3099 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z924,Z3898,Z924,Z924⟩,(R u63 Z1572 63),Z2271⟩,⟨⟨Z333,Z3335,Z333,Z333⟩,Z1076,Z1822,(R u63 Z2388 63)⟩,⟨⟨Z520,Z3536,Z520,Z520⟩,(R u89 Z1272 89),Z1990,(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z154,(R u120 (R Z2891 u116 116) 120),Z154,Z154⟩,⟨Z702,Z3776,Z702,Z702⟩,Z1444,(R u41 Z2185 41)⟩,⟨⟨Z263,Z3158,Z263,Z263⟩,Z968,Z1650,(R u105 Z2308 105)⟩,⟨⟨Z353,Z3395,Z353,Z353⟩,(R u118 Z1137 118),(R Z1867 u116 116),Z2423⟩,⟨⟨Z557,Z3598,Z557,Z557⟩,(R u89 Z1322 89),Z2021,(R Z2626 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2643,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z567,Z3616,Z567,Z567⟩,(R u25 Z1342 25),Z2027⟩,⟨⟨Z159,Z2960,Z159,Z159⟩,⟨(R Z719 u80 80),Z3794,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u30 (R u25 Z1454 25) 30),(R u105 Z2199 105)⟩,⟨⟨Z272,(R (R Z3179 u54 54) u64 64),Z272,Z272⟩,Z981,(R (R Z1658 u80 80) u94 94),(R u105 Z2319 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3415,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1164,Z1873,(R Z2433 u127 127)⟩⟩,⟨⟨⟨Z61,(R u118 (R u113 Z2714 113) 118),Z61,Z61⟩,⟨Z600,Z3656,Z600,Z600⟩,(R u89 Z1379 89),Z2074⟩,⟨⟨Z184,(R u63 Z3004 63),Z184,Z184⟩,⟨Z763,Z3857,Z763,Z763⟩,(R u30 Z1511 30),Z2235⟩,⟨⟨Z297,(R u120 Z3301 120),Z297,Z297⟩,Z1013,Z1756,Z2349⟩,⟨⟨Z470,Z3449,Z470,Z470⟩,Z1197,(R Z1918 u97 97),Z2475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2787,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z633,Z3688,Z633,Z633⟩,Z1408,(R u41 Z2122 41)⟩,⟨⟨(R u1 Z207 1),Z3068,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z896,Z3877,Z896,Z896⟩,(R u63 Z1557 63),Z2260⟩,⟨⟨Z317,Z3323,Z317,Z317⟩,Z1044,Z1797,Z2376⟩,⟨⟨Z500,Z3506,Z500,Z500⟩,(R u120 Z1242 120),Z1957,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2839 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z669 u73 73),Z3760,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1433,(R u105 Z2153 105)⟩,⟨⟨Z247,(R Z3104 u116 116),Z247,Z247⟩,⟨(R Z934 u81 81),Z3907,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1585,(R u41 Z2277 41)⟩,⟨⟨Z341,Z3343,Z341,Z341⟩,(R Z1093 u81 81),(R Z1839 u40 40),(R u63 Z2396 63)⟩,⟨⟨Z531,Z3543,Z531,Z531⟩,(R u30 (R u25 Z1289 25) 30),(R Z2000 u40 40),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2651 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z3620,Z579,Z579⟩,(R u25 Z1352 25),Z2058⟩,⟨⟨Z172,Z2983,Z172,Z172⟩,⟨Z724,Z3808,Z724,Z724⟩,(R u89 Z1485 89),(R u105 Z2209 105)⟩,⟨⟨Z281,(R u118 Z3198 118),Z281,Z281⟩,(R Z988 u81 81),Z1725,Z2329⟩,⟨⟨Z383,Z3424,Z383,Z383⟩,(R Z1169 u24 24),Z1880,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 (R u118 Z2763 118) 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z607,Z3668,Z607,Z607⟩,(R u89 Z1383 89),(R u41 Z2085 41)⟩,⟨⟨Z188,(R Z3023 u57 57),Z188,Z188⟩,⟨Z767,Z3862,Z767,Z767⟩,(R u30 Z1515 30),Z2239⟩,⟨⟨Z302,(R u120 Z3305 120),Z302,Z302⟩,Z1020,(R Z1763 u97 97),Z2363⟩,⟨⟨Z475,Z3460,Z475,Z475⟩,Z1228,Z1924,(R Z2484 u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z2804 63),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3703,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1412,(R u41 Z2126 41)⟩,⟨⟨Z218,Z3076,Z218,Z218⟩,⟨(R Z904 u17 17),Z3883,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1561,Z2264⟩,⟨⟨Z322,Z3327,Z322,Z322⟩,Z1058,Z1808,Z2380⟩,⟨⟨Z504,Z3514,Z504,Z504⟩,(R u120 Z1246 120),(R u118 Z1966 118),(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z147,(R u120 Z2874 120),Z147,Z147⟩,⟨(R u30 Z677 30),Z3764,(R u30 Z677 30),(R u30 Z677 30)⟩,Z1437,(R u41 Z2172 41)⟩,⟨⟨Z256,(R u63 Z3109 63),Z256,Z256⟩,⟨Z943,Z3914,Z943,Z943⟩,(R Z1601 u127 127),(R u41 Z2287 41)⟩,⟨⟨Z345,Z3372,Z345,Z345⟩,Z1101,(R Z1844 u40 40),(R u63 Z2401 63)⟩,⟨⟨Z543,Z3559,Z543,Z543⟩,(R u30 (R u25 Z1295 25) 30),Z2010,(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2694 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z587 u16 16),Z3644,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1356 25),Z2063⟩,⟨⟨Z176,Z2988,Z176,Z176⟩,⟨Z742,Z3842,Z742,Z742⟩,(R u89 Z1492 89),Z2223⟩,⟨⟨Z286,(R u63 Z3224 63),Z286,Z286⟩,Z997,(R Z1736 u33 33),Z2338⟩,⟨⟨Z392,Z3430,Z392,Z392⟩,(R Z1173 u24 24),Z1891,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 (R u118 Z2772 118) 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z614 u80 80),Z3674,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1400,(R u105 Z2101 105)⟩,⟨⟨Z192,(R (R Z3047 u121 121) u127 127),Z192,Z192⟩,⟨(R Z771 u80 80),Z3867,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u30 Z1519 30),Z2243⟩,⟨⟨Z306,(R u120 Z3310 120),Z306,Z306⟩,Z1032,Z1772,Z2367⟩,⟨⟨(R Z481 u9 9),Z3467,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1232,Z1942,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2810 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z648,Z3716,Z648,Z648⟩,Z1425,(R u105 Z2145 105)⟩,⟨⟨(R u65 Z227 65),Z3088,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z921,Z3893,Z921,Z921⟩,(R u63 Z1568 63),Z2268⟩,⟨⟨Z330,Z3331,Z330,Z330⟩,Z1070,(R Z1817 u97 97),(R u63 Z2385 63)⟩,⟨⟨Z517,Z3524,Z517,Z517⟩,(R u25 Z1257 25),Z1972,(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨⟨Z151,(R u120 (R u118 Z2881 118) 120),Z151,Z151⟩,⟨(R u30 Z688 30),Z3771,(R u30 Z688 30),(R u30 Z688 30)⟩,Z1441,(R u41 Z2182 41)⟩,⟨⟨Z260,(R (R Z3152 u121 121) u127 127),Z260,Z260⟩,(R Z960 u17 17),(R (R (R Z1631 u16 16) u24 24) u64 64),Z2300⟩,⟨⟨Z349,Z3392,Z349,Z349⟩,(R u118 Z1128 118),Z1862,Z2413⟩,⟨⟨Z547,Z3577,Z547,Z547⟩,(R u89 Z1316 89),Z2016,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z2705 u54 54),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z593,Z3651,Z593,Z593⟩,(R u89 Z1369 89),(R u120 Z2068 120)⟩,⟨⟨Z180,(R Z2994 u121 121),Z180,Z180⟩,⟨(R Z748 u16 16),Z3852,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u30 Z1504 30),Z2231⟩,⟨⟨Z291,(R (R u63 Z3233 63) u64 64),Z291,Z291⟩,Z1005,Z1751,Z2344⟩,⟨⟨(R Z403 u80 80),Z3439,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1192,Z1901,Z2466⟩⟩,⟨⟨⟨Z88,(R u120 (R u118 Z2776 118) 120),Z88,Z88⟩,⟨Z618,Z3682,Z618,Z618⟩,Z1404,Z2117⟩,⟨⟨(R u1 Z199 1),Z3054,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z775 u80 80),Z3871,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u30 Z1525 30),Z2256⟩,⟨⟨Z310,Z3319,Z310,Z310⟩,(R Z1039 u116 116),(R Z1786 u33 33),Z2371⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,(R u120 Z1236 120),(R (R Z1948 u40 40) u54 54),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z2820 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z658,Z3735,Z658,Z658⟩,Z1429,(R u105 Z2149 105)⟩,⟨⟨(R u65 Z237 65),(R Z3100 u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z925,Z3901,Z925,Z925⟩,(R u63 Z1573 63),Z2272⟩,⟨⟨Z334,Z3337,Z334,Z334⟩,Z1082,Z1826,Z2389⟩,⟨⟨Z521,Z3538,Z521,Z521⟩,(R u89 Z1273 89),Z1993,(R u113 Z2558 113)⟩⟩,⟨⟨⟨Z155,Z2946,Z155,Z155⟩,⟨Z704,Z3780,Z704,Z704⟩,Z1447,(R u41 Z2186 41)⟩,⟨⟨Z265,Z3164,Z265,Z265⟩,Z969,(R (R Z1653 u80 80) u94 94),(R u105 Z2309 105)⟩,⟨⟨Z354,Z3397,Z354,Z354⟩,(R u118 Z1140 118),(R Z1868 u116 116),Z2426⟩,⟨⟨(R Z561 u73 73),Z3601,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u89 Z1323 89),Z2022,Z2636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z568,Z3617,Z568,Z568⟩,(R u25 Z1343 25),Z2028⟩,⟨⟨Z160,(R Z2969 u57 57),Z160,Z160⟩,⟨(R (R Z720 u80 80) u94 94),Z3801,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u25 Z1464 25),(R u105 Z2200 105)⟩,⟨⟨Z275,(R u118 Z3189 118),Z275,Z275⟩,(R Z983 u81 81),Z1712,(R u105 Z2320 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3417,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1165,Z1874,(R Z2434 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2719 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z601,Z3660,Z601,Z601⟩,(R u89 Z1380 89),(R u120 Z2075 120)⟩,⟨⟨Z185,(R u63 Z3005 63),Z185,Z185⟩,⟨Z764,Z3859,Z764,Z764⟩,(R u30 Z1512 30),Z2236⟩,⟨⟨Z298,Z3302,Z298,Z298⟩,(R Z1014 u24 24),(R Z1759 u97 97),Z2357⟩,⟨⟨Z471,Z3452,Z471,Z471⟩,Z1198,(R Z1920 u97 97),Z2478⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z2801 63),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z634,Z3697,Z634,Z634⟩,Z1409,(R u41 Z2123 41)⟩,⟨⟨(R u1 Z211 1),(R Z3073 u64 64),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z897,Z3880,Z897,Z897⟩,Z1558,Z2261⟩,⟨⟨Z318,Z3324,Z318,Z318⟩,Z1045,Z1798,Z2377⟩,⟨⟨Z501,Z3509,Z501,Z501⟩,(R u120 Z1243 120),(R u118 Z1958 118),(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z139,(R u120 (R u118 Z2868 118) 120),Z139,Z139⟩,⟨(R Z670 u73 73),Z3761,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1434,Z2169⟩,⟨⟨Z249,Z3105,Z249,Z249⟩,⟨Z936,Z3908,Z936,Z936⟩,Z1587,(R u41 Z2281 41)⟩,⟨⟨Z342,Z3347,Z342,Z342⟩,(R Z1094 u81 81),(R Z1840 u40 40),(R u63 Z2398 63)⟩,⟨⟨(R Z535 u9 9),Z3553,(R Z535 u9 9),(R Z535 u9 9)⟩,(R u25 Z1291 25),(R Z2001 u40 40),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2681,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z580,Z3632,Z580,Z580⟩,(R u25 Z1353 25),(R u120 Z2059 120)⟩,⟨⟨Z173,Z2984,Z173,Z173⟩,⟨Z735,Z3820,Z735,Z735⟩,(R u89 Z1486 89),(R u105 Z2211 105)⟩,⟨⟨Z282,(R u118 Z3201 118),Z282,Z282⟩,Z989,Z1727,Z2331⟩,⟨⟨Z385,Z3425,Z385,Z385⟩,(R Z1170 u24 24),Z1881,(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 (R u118 Z2764 118) 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z611,Z3670,Z611,Z611⟩,Z1392,(R u41 Z2086 41)⟩,⟨⟨Z189,Z3033,Z189,Z189⟩,⟨Z768,Z3863,Z768,Z768⟩,(R u30 Z1516 30),Z2240⟩,⟨⟨Z303,Z3306,Z303,Z303⟩,Z1023,Z1765,Z2364⟩,⟨⟨Z477,Z3463,Z477,Z477⟩,Z1229,Z1929,(R Z2485 u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z2805 63),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z644 u9 9),Z3704,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1413,(R u41 Z2127 41)⟩,⟨⟨(R u65 Z221 65),(R Z3077 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z907 u17 17),Z3884,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u63 Z1562 63),Z2265⟩,⟨⟨Z326,Z3328,Z326,Z326⟩,(R Z1063 u17 17),Z1810,Z2381⟩,⟨⟨(R Z509 u73 73),Z3515,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u120 Z1247 120),(R u118 Z1967 118),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z148,(R u120 Z2875 120),Z148,Z148⟩,⟨Z678,Z3765,Z678,Z678⟩,Z1438,(R u41 Z2173 41)⟩,⟨⟨Z257,(R u63 Z3119 63),Z257,Z257⟩,⟨Z946,Z3915,Z946,Z946⟩,(R Z1605 u127 127),(R u41 Z2293 41)⟩,⟨⟨Z346,Z3375,Z346,Z346⟩,(R u30 Z1103 30),Z1848,(R u63 Z2402 63)⟩,⟨⟨Z544,Z3560,Z544,Z544⟩,(R u25 Z1296 25),Z2013,(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2698 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z588 u16 16),Z3645,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1357 25),(R u120 Z2064 120)⟩,⟨⟨Z177,Z2990,Z177,Z177⟩,⟨(R Z745 u16 16),Z3847,(R Z745 u16 16),(R Z745 u16 16)⟩,(R Z1497 u94 94),Z2228⟩,⟨⟨Z287,(R u63 Z3230 63),Z287,Z287⟩,Z998,(R Z1737 u33 33),Z2340⟩,⟨⟨(R Z400 u80 80),Z3434,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1177,(R Z1896 u33 33),Z2462⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 (R u118 Z2773 118) 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z615,Z3675,Z615,Z615⟩,Z1401,(R u105 Z2102 105)⟩,⟨⟨Z193,(R (R Z3048 u121 121) u127 127),Z193,Z193⟩,⟨(R Z772 u80 80),Z3868,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u30 Z1520 30),Z2247⟩,⟨⟨Z307,(R Z3313 u127 127),Z307,Z307⟩,Z1036,Z1775,Z2368⟩,⟨⟨(R Z482 u9 9),Z3488,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1233,(R (R Z1945 u40 40) u54 54),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u120 Z2816 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z652,Z3721,Z652,Z652⟩,Z1426,(R u105 Z2146 105)⟩,⟨⟨(R u65 Z231 65),Z3094,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z922,Z3896,Z922,Z922⟩,Z1570,Z2269⟩,⟨⟨Z331,Z3332,Z331,Z331⟩,Z1071,Z1818,Z2386⟩,⟨⟨Z518,Z3528,Z518,Z518⟩,(R u25 Z1261 25),Z1977,(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨⟨Z152,(R u120 (R u118 Z2882 118) 120),Z152,Z152⟩,⟨(R u30 Z690 30),Z3773,(R u30 Z690 30),(R u30 Z690 30)⟩,Z1442,(R u41 Z2183 41)⟩,⟨⟨Z261,(R (R Z3153 u121 121) u127 127),Z261,Z261⟩,(R Z962 u17 17),Z1637,(R u105 Z2303 105)⟩,⟨⟨Z350,Z3393,Z350,Z350⟩,(R u118 Z1131 118),(R Z1865 u116 116),Z2415⟩,⟨⟨Z548,Z3581,Z548,Z548⟩,(R u89 Z1317 89),Z2019,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z594,Z3652,Z594,Z594⟩,(R u89 Z1370 89),(R u120 Z2070 120)⟩,⟨⟨Z181,(R Z2996 u121 121),Z181,Z181⟩,⟨(R Z749 u16 16),Z3854,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u30 Z1508 30),Z2232⟩,⟨⟨Z293,(R (R u63 Z3234 63) u64 64),Z293,Z293⟩,(R Z1010 u24 24),Z1752,Z2345⟩,⟨⟨(R Z404 u80 80),Z3445,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1193,Z1911,Z2467⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u118 Z2778 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z620,Z3683,Z620,Z620⟩,Z1405,(R u41 Z2118 41)⟩,⟨⟨(R u1 Z200 1),Z3061,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z883,Z3872,Z883,Z883⟩,Z1553,Z2257⟩,⟨⟨Z314,Z3320,Z314,Z314⟩,(R Z1040 u116 116),(R Z1789 u33 33),Z2373⟩,⟨⟨Z497,Z3501,Z497,Z497⟩,(R u120 Z1237 120),(R Z1949 u54 54),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z2823 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z659,Z3756,Z659,Z659⟩,Z1430,(R u105 Z2150 105)⟩,⟨⟨(R u65 Z238 65),Z3101,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z931 u81 81),Z3902,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1581,Z2273⟩,⟨⟨Z335,Z3339,Z335,Z335⟩,Z1083,Z1827,(R u63 Z2390 63)⟩,⟨⟨Z522,Z3539,Z522,Z522⟩,(R u89 Z1277 89),Z1995,Z2575⟩⟩,⟨⟨⟨Z156,Z2957,Z156,Z156⟩,⟨Z706,Z3782,Z706,Z706⟩,(R u30 (R u25 Z1448 25) 30),Z2195⟩,⟨⟨Z266,(R u30 Z3165 30),Z266,Z266⟩,Z971,(R Z1654 u94 94),(R u105 Z2313 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3399,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R Z1142 u94 94),(R Z1869 u116 116),(R Z2429 u127 127)⟩,⟨⟨(R Z562 u73 73),Z3613,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1324 89),Z2024,Z2637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2648,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z569,Z3618,Z569,Z569⟩,(R u25 Z1344 25),Z2029⟩,⟨⟨Z161,(R Z2970 u57 57),Z161,Z161⟩,⟨(R (R Z721 u80 80) u94 94),Z3803,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u25 Z1466 25),(R u105 Z2207 105)⟩,⟨⟨Z276,(R u118 Z3192 118),Z276,Z276⟩,(R Z984 u81 81),Z1723,(R u105 Z2321 105)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3418,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1166,Z1875,Z2435⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2725 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z605,Z3665,Z605,Z605⟩,(R u89 Z1381 89),(R u120 Z2076 120)⟩,⟨⟨Z186,(R u63 Z3006 63),Z186,Z186⟩,⟨Z765,Z3860,Z765,Z765⟩,(R u30 Z1513 30),Z2237⟩,⟨⟨Z299,Z3303,Z299,Z299⟩,(R Z1015 u24 24),(R Z1761 u97 97),Z2358⟩,⟨⟨Z472,Z3455,Z472,Z472⟩,Z1199,(R Z1922 u97 97),Z2482⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z2802 63),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z638,Z3699,Z638,Z638⟩,Z1410,(R u41 Z2124 41)⟩,⟨⟨(R u1 Z212 1),(R Z3074 u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z898,Z3881,Z898,Z898⟩,Z1559,Z2262⟩,⟨⟨Z319,Z3325,Z319,Z319⟩,Z1046,Z1799,Z2378⟩,⟨⟨Z502,Z3510,Z502,Z502⟩,Z1244,(R u118 Z1960 118),(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z141,(R u120 (R u118 Z2869 118) 120),Z141,Z141⟩,⟨Z671,Z3762,Z671,Z671⟩,Z1435,Z2170⟩,⟨⟨Z250,(R u63 Z3107 63),Z250,Z250⟩,⟨Z941,Z3909,Z941,Z941⟩,Z1593,(R u41 Z2282 41)⟩,⟨⟨Z343,Z3351,Z343,Z343⟩,Z1095,(R Z1841 u40 40),(R u63 Z2399 63)⟩,⟨⟨(R Z536 u9 9),Z3555,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u30 (R u25 Z1293 25) 30),(R Z2002 u40 40),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2692 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z581,Z3637,Z581,Z581⟩,(R u25 Z1354 25),Z2061⟩,⟨⟨Z174,Z2985,Z174,Z174⟩,⟨Z737,Z3823,Z737,Z737⟩,(R u89 Z1490 89),(R u105 Z2212 105)⟩,⟨⟨Z284,(R Z3207 u94 94),Z284,Z284⟩,Z992,Z1729,Z2332⟩,⟨⟨Z386,Z3427,Z386,Z386⟩,(R Z1171 u24 24),Z1885,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u118 Z2769 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z612 u80 80),Z3671,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1394,(R u41 Z2090 41)⟩,⟨⟨Z190,Z3034,Z190,Z190⟩,⟨Z769,Z3864,Z769,Z769⟩,(R u30 Z1517 30),Z2241⟩,⟨⟨Z304,(R u120 Z3307 120),Z304,Z304⟩,Z1027,Z1770,Z2365⟩,⟨⟨Z479,Z3464,Z479,Z479⟩,Z1230,Z1931,(R Z2486 u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2806,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3706,Z646,Z646⟩,Z1414,Z2143⟩,⟨⟨(R u65 Z225 65),(R Z3078 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z908 u17 17),Z3885,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u63 Z1563 63),Z2266⟩,⟨⟨Z328,Z3329,Z328,Z328⟩,(R Z1067 u17 17),(R Z1813 u97 97),Z2382⟩,⟨⟨(R Z510 u73 73),Z3521,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1248,(R u118 Z1969 118),(R Z2548 u54 54)⟩⟩,⟨⟨⟨Z149,(R u120 Z2876 120),Z149,Z149⟩,⟨(R u30 Z679 30),Z3767,(R u30 Z679 30),(R u30 Z679 30)⟩,Z1439,(R u41 Z2174 41)⟩,⟨⟨Z258,(R Z3130 u57 57),Z258,Z258⟩,Z953,Z1606,(R u41 Z2294 41)⟩,⟨⟨Z347,Z3384,Z347,Z347⟩,(R u30 Z1112 30),Z1853,Z2410⟩,⟨⟨Z545,Z3561,Z545,Z545⟩,(R u25 Z1297 25),Z2014,(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2699 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z590 u16 16),Z3647,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1366,(R u120 Z2066 120)⟩,⟨⟨Z178,Z2991,Z178,Z178⟩,⟨(R Z746 u16 16),Z3848,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u30 Z1502 30),Z2229⟩,⟨⟨Z288,(R u63 Z3231 63),Z288,Z288⟩,Z999,Z1749,Z2341⟩,⟨⟨(R Z401 u80 80),Z3436,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1183,(R Z1897 u33 33),Z2463⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 (R u118 Z2774 118) 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z616 u80 80),Z3679,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1402,(R u105 Z2106 105)⟩,⟨⟨Z194,(R (R Z3051 u121 121) u127 127),Z194,Z194⟩,⟨(R Z773 u80 80),Z3869,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u30 Z1521 30),Z2254⟩,⟨⟨Z308,Z3317,Z308,Z308⟩,(R Z1037 u116 116),Z1783,Z2369⟩,⟨⟨(R Z483 u9 9),Z3493,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u120 Z1234 120),(R Z1946 u40 40),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 Z2817 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z653,Z3726,Z653,Z653⟩,Z1427,(R u105 Z2147 105)⟩,⟨⟨(R u65 Z232 65),Z3097,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z923,Z3897,Z923,Z923⟩,(R u63 Z1571 63),Z2270⟩,⟨⟨Z332,Z3333,Z332,Z332⟩,Z1072,Z1821,Z2387⟩,⟨⟨Z519,Z3534,Z519,Z519⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1989,(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z153,(R u120 Z2886 120),Z153,Z153⟩,⟨(R Z693 u16 16),Z3774,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1443,(R u41 Z2184 41)⟩,⟨⟨Z262,(R (R Z3157 u121 121) u127 127),Z262,Z262⟩,Z967,Z1639,(R u105 Z2307 105)⟩,⟨⟨Z352,Z3394,Z352,Z352⟩,(R u118 Z1134 118),Z1866,Z2417⟩,⟨⟨Z555,Z3582,Z555,Z555⟩,(R u89 Z1318 89),Z2020,(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z595,Z3653,Z595,Z595⟩,(R u89 Z1371 89),(R u120 Z2072 120)⟩,⟨⟨Z182,(R Z2997 u121 121),Z182,Z182⟩,⟨Z761,Z3855,Z761,Z761⟩,(R u30 Z1509 30),Z2233⟩,⟨⟨Z295,(R (R u63 Z3235 63) u64 64),Z295,Z295⟩,(R Z1011 u24 24),Z1753,Z2346⟩,⟨⟨(R Z405 u80 80),Z3446,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1195,Z1912,Z2472⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u118 Z2780 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z621,Z3684,Z621,Z621⟩,Z1406,(R u41 Z2119 41)⟩,⟨⟨(R u1 Z201 1),Z3062,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z894,Z3874,Z894,Z894⟩,Z1555,Z2258⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,(R Z1041 u116 116),(R Z1791 u33 33),Z2374⟩,⟨⟨Z498,Z3503,Z498,Z498⟩,Z1239,(R (R Z1950 u40 40) u54 54),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z660,Z3758,Z660,Z660⟩,Z1431,(R u105 Z2151 105)⟩,⟨⟨(R u65 Z239 65),(R Z3102 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z932 u81 81),Z3903,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1582,Z2275⟩,⟨⟨Z336,Z3340,Z336,Z336⟩,(R Z1090 u81 81),Z1828,Z2391⟩,⟨⟨Z529,Z3540,Z529,Z529⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1998 u40 40),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z157,Z2958,Z157,Z157⟩,⟨Z715,Z3783,Z715,Z715⟩,(R u30 (R u25 Z1452 25) 30),(R u105 Z2197 105)⟩,⟨⟨Z267,(R u30 Z3168 30),Z267,Z267⟩,Z972,(R (R Z1655 u80 80) u94 94),(R u105 Z2314 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3412,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1148,(R Z1870 u116 116),(R Z2431 u127 127)⟩,⟨⟨(R Z564 u73 73),Z3614,(R Z564 u73 73),(R Z564 u73 73)⟩,(R Z1340 u94 94),Z2025,Z2638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p650785 ok650785)

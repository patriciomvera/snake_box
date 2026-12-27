import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204578791611) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 3211639) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12819341499) (lf 14967087323)) (node (node (lf 92919001325703) (lf 141303956119745) (lf 92919001325703) (lf 92919001325703)) (lf 97318121808009) (lf 106115691307167) (lf 23623114844)) (node (node (lf 25839664226311) (lf 3490077) (lf 25839664226311) (lf 25839664226311)) (lf 131404458762415) (lf 180324806475844) (lf 7315742795)) (node (node (lf 118208171532423) (lf 3211591) (lf 118208171532423) (lf 118208171532423)) (lf 4228325431) (lf 1794263) (lf 68727597867093))) (node (node (node (lf 4630683653) (lf 139105067245757) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 3309947) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570860077) (lf 68725987057749)) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (lf 129204227498123) (lf 1441187619047702584) (lf 7852630117)) (node (node (lf 96217938911371) (lf 3424553) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849709) (lf 15772377291) (lf 68726792478765)) (node (node (lf 119307280507017) (lf 3490125) (lf 119307280507017) (lf 119307280507017)) (lf 16577388711) (lf 16443416725) (lf 69827109511255))) (node (node (node (lf 4764852231) (lf 14093884496544902529086) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 1671244) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 1135030266232520908)) (node (node (lf 7453250302387237781643) (lf 3375377) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11068316684945203691532) (lf 1153027620231151792) (lf 6912794663)) (node (node (lf 9731956877) (lf 3506479) (lf 9731956877) (lf 9731956877)) (lf 450613) (lf 1827019) (lf 62129856929839)) (node (node (lf 50031738707979) (lf 3473761) (lf 50031738707979) (lf 50031738707979)) (lf 35737953443865) (lf 16577650839) (lf 1693419988264583224))) (node (node (node (lf 40133315338247) (lf 141304359002353) (lf 40133315338247) (lf 40133315338247)) (lf 1035927981128999046) (lf 69823350956079) (lf 17114603743)) (node (node (lf 81000834017446539126980612) (lf 3326231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 846773498580123788) (lf 117111747289221) (lf 16175112393)) (node (node (lf 116558434312324) (lf 3244349) (lf 116558434312324) (lf 116558434312324)) (lf 3557072917) (lf 1843345) (lf 17114718439)) (node (node (lf 1279072873453092876) (lf 3244399) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 136901614280857) (lf 136904298930329) (lf 2056315)))) (node (node (node (node (lf 1106053) (lf 1135045110511911098) (lf 1106053) (lf 1106053)) (node (lf 87421577519247) (lf 3309943) (lf 87421577519247) (lf 87421577519247)) (lf 12819325099) (lf 16846151899)) (node (node (lf 92918464454789) (lf 9482761497348356702400) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 140200551866543) (lf 17248821469)) (node (node (lf 9961376916589078724614) (lf 3490079) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 131403384971431) (lf 180324806459400) (lf 7449960491)) (node (node (lf 963870386419851398) (lf 3375433) (lf 963870386419851398) (lf 963870386419851398)) (lf 4228309031) (lf 7852499029) (lf 13724918087123332661300))) (node (node (node (lf 10000343173) (lf 1153060609606975676) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 3473789) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311925) (lf 8389402717)) (node (node (lf 2885902347) (lf 3449251) (lf 2885902347) (lf 2885902347)) (lf 837765199746654346) (lf 175926223011896) (lf 7852564517)) (node (node (lf 10671480967) (lf 3244331) (lf 10671480967) (lf 10671480967)) (lf 106114751783057) (lf 59928551710789) (lf 62129722662957)) (node (node (lf 972878684850667668) (lf 3227987) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953558569) (lf 7986733143) (lf 13798705064517816729654))) (node (node (node (lf 9597689991) (lf 141304358985951) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682362613892) (lf 2064508) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1135012671898730676) (lf 69825498701915)) (node (node (lf 42332338626571) (lf 3490065) (lf 42332338626571) (lf 42332338626571)) (lf 90673421238057828838834188) (lf 46734412161093) (lf 1892551)) (node (node (lf 9731940489) (lf 3227955) (lf 9731940489) (lf 9731940489)) (lf 1499317) (lf 1958111) (lf 13503584176538450182190)) (node (node (lf 120409073901723) (lf 3162467) (lf 120409073901723) (lf 120409073901723)) (lf 94300641405253634983526424) (lf 123709622509721) (lf 136905775554777))) (node (node (node (lf 13745036271621) (lf 141304358969569) (lf 13745036271621) (lf 13745036271621)) (lf 31338833158153) (lf 69823216705567) (lf 14967070879)) (node (node (lf 95117487743109) (lf 3490073) (lf 95117487743109) (lf 95117487743109)) (lf 34637770743847) (lf 1026937276696404100) (lf 15369576617)) (node (node (lf 30238650343447) (lf 3375425) (lf 30238650343447) (lf 30238650343447)) (lf 12685090997) (lf 15101173905) (lf 1974385)) (node (node (lf 1279072875734794252) (lf 3441009) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 136901614182553) (lf 9150593986187843240088) (lf 69827243630683)))) (node (node (node (node (lf 1089541) (lf 68727329366109) (lf 1089541) (lf 1089541)) (node (lf 105014031999119) (lf 3449251) (lf 105014031999119) (lf 105014031999119)) (lf 16845856939) (lf 16846119067)) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488267) (lf 140200551833759) (lf 876645)) (node (node (lf 96216999387275) (lf 3260709) (lf 96216999387275) (lf 96216999387275)) (lf 8781505959783715651750) (lf 50032947060747) (lf 16846282987)) (node (node (lf 31337759285257) (lf 3490121) (lf 31337759285257) (lf 31337759285257)) (lf 93696104730989123407757334) (lf 7852433429) (lf 139104933028021))) (node (node (node (lf 11074183301) (lf 1153060609204125884) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173188) (lf 1179664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094074925) (lf 123709890977997)) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 141300197744817) (lf 1876133)) (node (node (lf 1187857) (lf 3391789) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 12249052438445024641036) (lf 68726792429645)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 7986667543) (lf 140204444672183))) (node (node (node (lf 11208351879) (lf 140204578693311) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 1564735) (lf 69825498701855)) (node (node (lf 1140957189) (lf 3227925) (lf 1140957189) (lf 1140957189)) (lf 97318390292621) (lf 46734143692805) (lf 16577781927)) (node (node (lf 1677893637) (lf 3473717) (lf 1677893637) (lf 1677893637)) (lf 1482805) (lf 1679561) (lf 16175194343)) (node (node (lf 6241345557) (lf 3309923) (lf 6241345557) (lf 6241345557)) (lf 101717107875993) (lf 123709622493385) (lf 136905775325369))) (node (node (node (lf 40134925950981) (lf 141304224751857) (lf 40134925950981) (lf 40134925950981)) (lf 1333096278779002888) (lf 96114251527134608856891438) (lf 140202699579551)) (node (node (lf 918813498284261508) (lf 3244315) (lf 918813498284261508) (lf 918813498284261508)) (lf 61026049777679) (lf 56629748359175) (lf 16711753897)) (node (node (lf 10256777044238889312262) (lf 3506497) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12685058213) (lf 16175079569) (lf 202317723713644)) (node (node (lf 34636696870927) (lf 3539313) (lf 34636696870927) (lf 34636696870927)) (lf 4094124059) (lf 6241869851) (lf 13946306040904549089338)))) (node (node (node (node (lf 1409392645) (lf 14020088513050138345532) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 3187075) (lf 999886538786652302) (lf 999886538786652302)) (lf 35738222026797) (lf 68725987057755)) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 9371810785588751548574) (lf 1925349)) (node (node (lf 9731956871) (lf 3260711) (lf 9731956871) (lf 9731956871)) (lf 8781505959233624260750) (lf 1486246156249423882) (lf 68727060930667)) (node (node (lf 84122774184073) (lf 3293515) (lf 84122774184073) (lf 84122774184073)) (lf 12819292327) (lf 14564368533) (lf 1135043461982748884))) (node (node (node (lf 1543577607) (lf 69826975227967) (lf 1543577607) (lf 1543577607)) (node (lf 125905692598437) (lf 1409068) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899919687724) (lf 139103322218709)) (node (node (lf 11476787339) (lf 3244301) (lf 11476787339) (lf 11476787339)) (lf 59926403964941) (lf 141300197695665) (lf 7986864231)) (node (node (lf 1224988445433233416) (lf 3522861) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 106114751733905) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 6107127819) (lf 3318163) (lf 6107127819) (lf 6107127819)) (lf 66524816023605) (lf 16577667287) (lf 1144050110474928310))) (node (node (node (lf 7305658333200028598407) (lf 9445881521099197104318) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059377319) (lf 35738356211759) (lf 140202833862875)) (node (node (lf 5167521805) (lf 3162391) (lf 5167521805) (lf 5167521805)) (lf 103915460010125) (lf 11953940565911115702276) (lf 16711999689)) (node (node (lf 10182981059645284720644) (lf 3211577) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7852204085) (lf 1843401) (lf 16175194287)) (node (node (lf 6241296397) (lf 3178861) (lf 6241296397) (lf 6241296397)) (lf 106115288703129) (lf 119311307448473) (lf 136905641107641))) (node (node (node (lf 40134926082057) (lf 141304224686273) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222823) (lf 140200686117051) (lf 193520556818524)) (node (node (lf 1171471) (lf 3375389) (lf 1171471) (lf 1171471)) (lf 11142328842320922066958) (lf 15503909063) (lf 1117024664285675688)) (node (node (lf 118208171548823) (lf 3260741) (lf 118208171548823) (lf 118208171548823)) (lf 16443154597) (lf 745559) (lf 16175194289)) (node (node (lf 52228882882575) (lf 3277173) (lf 52228882882575) (lf 52228882882575)) (lf 8254906427) (lf 8255135819) (lf 139105067163867))))) (node (node (node (node (node (lf 90117) (lf 140204578660539) (lf 90117) (lf 90117)) (node (lf 10551960982613777399830) (lf 3228023) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12685107371) (lf 14832853195)) (node (node (lf 110511187370119) (lf 141303419248833) (lf 110511187370119) (lf 110511187370119)) (lf 11342749833) (lf 140200686117039) (lf 15101321437)) (node (node (lf 25840603766799) (lf 3522845) (lf 25840603766799) (lf 25840603766799)) (lf 131403519221903) (lf 1477220814650114056) (lf 7315742763)) (node (node (lf 118209782210711) (lf 3260743) (lf 118209782210711) (lf 118209782210711)) (lf 3825655847) (lf 14631485652) (lf 68727597867061))) (node (node (node (lf 4630814725) (lf 139105067049149) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 3342715) (lf 1351717) (lf 1351717)) (lf 8389107771) (lf 6510321749)) (node (node (lf 1812062219) (lf 3391749) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 1441187619047702584) (lf 7315693637)) (node (node (lf 10671480971) (lf 3457321) (lf 10671480971) (lf 10671480971)) (lf 106114751783081) (lf 14698504331) (lf 59930564993069)) (node (node (lf 119309428007063) (lf 3539277) (lf 119309428007063) (lf 119309428007063)) (lf 16577388695) (lf 9003002018649834291348) (lf 69827109511223))) (node (node (node (lf 2617434119) (lf 14093884496544902398014) (lf 2617434119) (lf 2617434119)) (node (lf 125905692565637) (lf 1835104) (lf 125905692565637) (lf 125905692565637)) (lf 139101174472885) (lf 1135028616763703500)) (node (node (lf 1155085) (lf 3408145) (lf 1155085) (lf 1155085)) (lf 11068532865973856059428) (lf 1153027620231119024) (lf 13208400242012120989734)) (node (node (lf 97316511015049) (lf 3522863) (lf 97316511015049) (lf 97316511015049)) (lf 483381) (lf 1958091) (lf 69826572574823)) (node (node (lf 10404369013426501148682) (lf 3490145) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 66524816023593) (lf 9076798002144061472918) (lf 206716307161144))) (node (node (node (lf 22541666164743) (lf 141304359002337) (lf 22541666164743) (lf 22541666164743)) (lf 1035927981531652230) (lf 69823350956063) (lf 15101321375)) (node (node (lf 95117487743115) (lf 3408153) (lf 95117487743115) (lf 95117487743115)) (lf 846771849111306380) (lf 125907840311429) (lf 16175112361)) (node (node (lf 116560313360516) (lf 3211583) (lf 116560313360516) (lf 116560313360516)) (lf 7852171301) (lf 1974417) (lf 140203773452463)) (node (node (lf 1279072875734843412) (lf 3285391) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 106115288604825) (lf 136903761928345) (lf 69827377979499)))) (node (node (node (node (lf 1138821) (lf 1144052309766652090) (lf 1138821) (lf 1138821)) (node (lf 105014032031895) (lf 3342711) (lf 105014032031895) (lf 105014032031895)) (lf 12819325083) (lf 14967070875)) (node (node (lf 92919001325701) (lf 3162371) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 140200551866527) (lf 17248821465)) (node (node (lf 9961448974183116652550) (lf 3522847) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 131403384971407) (lf 1777865) (lf 8255266891)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (lf 7986470967) (lf 6241820693) (lf 13724936101521842143284))) (node (node (node (lf 11074084997) (lf 9445872513900345000124) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902597) (lf 3506557) (lf 29139809902597) (lf 29139809902597)) (lf 4362575917) (lf 6241820749)) (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (lf 1053944579064430763) (lf 106115691421873) (lf 6778560549)) (node (node (lf 11745222791) (lf 3260715) (lf 11745222791) (lf 11745222791)) (lf 132504104607919) (lf 42336231399437) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 3277139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 6376054807) (lf 13798732086115580952630))) (node (node (node (lf 10134560903) (lf 141304358887647) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 2080894) (lf 1368103) (lf 1368103)) (lf 1135012671898730668) (lf 53332690034719)) (node (node (lf 3020005387) (lf 3522833) (lf 3020005387) (lf 3020005387)) (lf 11068532865973856010252) (lf 55530505183301) (lf 1892519)) (node (node (lf 11879456905) (lf 3277107) (lf 11879456905) (lf 11879456905)) (lf 1532085) (lf 1826959) (lf 140203907735787)) (node (node (lf 119857371897994) (lf 3195235) (lf 119857371897994) (lf 119857371897994)) (lf 106115288719529) (lf 136903762043081) (lf 136905775554745))) (node (node (node (lf 22541129293829) (lf 141304358969537) (lf 22541129293829) (lf 22541129293829)) (lf 1333096278779019300) (lf 69823216672815) (lf 140202699612319)) (node (node (lf 112709673787525) (lf 3522841) (lf 112709673787525) (lf 112709673787525)) (lf 61026049810447) (lf 1630279) (lf 16712081609)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (lf 12416622757) (lf 16174915729) (lf 202317723713644)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 1794139) (lf 69827243499579)))) (node (node (node (node (lf 1409359877) (lf 68727329366077) (lf 1409359877) (lf 1409359877)) (node (lf 122606218043535) (lf 3473785) (lf 122606218043535) (lf 122606218043535)) (lf 16845856923) (lf 9224371956933029609626)) (node (node (lf 110511187435657) (lf 3227907) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380184383498) (lf 140200551768223) (lf 876647)) (node (node (lf 9731956875) (lf 3309861) (lf 9731956875) (lf 9731956875)) (lf 8781442908838841073806) (lf 58829040082955) (lf 16040943787)) (node (node (lf 1261021641035644936) (lf 3539273) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819308727) (lf 14832836821) (lf 139104664461525))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 1245208) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 68723570810925) (lf 139103322218715)) (node (node (lf 10403029131) (lf 3178761) (lf 10403029131) (lf 10403029131)) (lf 24741897609229) (lf 106115557171377) (lf 16443547845)) (node (node (lf 9346855575561) (lf 3440941) (lf 9346855575561) (lf 9346855575561)) (lf 106114751766673) (lf 12249124496039062568972) (lf 68726792429613)) (node (node (lf 2080595979) (lf 3359067) (lf 2080595979) (lf 2080595979)) (lf 66524279136281) (lf 12618104422856248573974) (lf 136905775440055))) (node (node (node (lf 11208417415) (lf 9445881521099734106334) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 35738356244527) (lf 69825364451359)) (node (node (lf 24740152582149) (lf 3277077) (lf 24740152582149) (lf 24740152582149)) (lf 103915460059301) (lf 55530236715013) (lf 16712081639)) (node (node (lf 3556974613) (lf 3424567) (lf 3556974613) (lf 3556974613)) (lf 4094107701) (lf 1843405) (lf 132507192058031)) (node (node (lf 4093861901) (lf 3342691) (lf 4093861901) (lf 4093861901)) (lf 136901614297257) (lf 136904298930389) (lf 141303956283609))) (node (node (node (lf 22541666230281) (lf 141304224751841) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335525) (lf 96114251522628260181950494) (lf 17114587295)) (node (node (lf 918828891648401546) (lf 3277083) (lf 918828891648401546) (lf 918828891648401546)) (lf 61027123585039) (lf 56630687883271) (lf 1117024664420122824)) (node (node (lf 10256777044239291965446) (lf 3522881) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12685058197) (lf 1080987069563076752) (lf 24696987758)) (node (node (lf 52228882915343) (lf 3178869) (lf 52228882915343) (lf 52228882915343)) (lf 8254890043) (lf 6376087627) (lf 140204713140459)))) (node (node (node (node (lf 2483134469) (lf 114852565098911132447113276) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 3219847) (lf 999903581552459926) (lf 999903581552459926)) (lf 4362575931) (lf 6510321755)) (node (node (lf 1006739467) (lf 3293443) (lf 1006739467) (lf 1006739467)) (lf 129204361732267) (lf 9371806279240076607646) (lf 1925351)) (node (node (lf 96217938927759) (lf 3326247) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526761) (lf 1486246157188947978) (lf 62129722712141)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (lf 12819292311) (lf 14832804037) (lf 1117027413064843444))) (node (node (node (lf 4764803079) (lf 69826975096895) (lf 4764803079) (lf 4764803079)) (node (lf 99517145063557) (lf 1425454) (lf 99517145063557) (lf 99517145063557)) (lf 106115557187757) (lf 139103322218701)) (node (node (lf 13624270987) (lf 3211535) (lf 13624270987) (lf 13624270987)) (lf 59927477723173) (lf 869299194305118384) (lf 7449927751)) (node (node (lf 149534722342924) (lf 3359023) (lf 149534722342924) (lf 149534722342924)) (lf 132504104607913) (lf 14832738507) (lf 110016824868412175078228012)) (node (node (lf 6107389979) (lf 3375457) (lf 6107389979) (lf 6107389979)) (lf 31339638497305) (lf 14564384919) (lf 2039929))) (node (node (node (lf 1122313) (lf 9445881518900173848766) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 35738356211743) (lf 123710025195679)) (node (node (lf 42334217707533) (lf 3211543) (lf 42334217707533) (lf 42334217707533)) (lf 6936768500368374268044) (lf 117111747322053) (lf 16711999657)) (node (node (lf 99516071190661) (lf 3277113) (lf 99516071190661) (lf 99516071190661)) (lf 4094074917) (lf 1974473) (lf 17114718443)) (node (node (lf 6241624085) (lf 3244397) (lf 6241624085) (lf 6241624085)) (lf 136902151184565) (lf 136903762026649) (lf 17249018073))) (node (node (node (lf 79791760605869319544422404) (lf 141304224555201) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 101716168335497) (lf 106115691372719) (lf 193520556818524)) (node (node (lf 17043571204107) (lf 3391773) (lf 17043571204107) (lf 17043571204107)) (lf 11142328850567594852366) (lf 15503777927) (lf 1925227)) (node (node (lf 100615582834823) (lf 3293509) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 185823505596500) (lf 2105585)) (node (node (lf 52231030431767) (lf 3309941) (lf 52231030431767) (lf 52231030431767)) (lf 3959775259) (lf 6107521051) (lf 139105067163835))))) (node (node (node (node (node (lf 90119) (lf 1144052860663447770) (lf 90119) (lf 90119)) (node (lf 10551960982613777399822) (lf 3252619) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12685107355) (lf 16846135515)) (node (node (lf 110512261111943) (lf 9482770506747171700960) (lf 110512261111943) (lf 110512261111943)) (lf 11879653513) (lf 140200686117023) (lf 15101305049)) (node (node (lf 25840603750411) (lf 3359007) (lf 25840603750411) (lf 25840603750411)) (lf 105015105904807) (lf 1477220814650114056) (lf 8255299691)) (node (node (lf 963857191877664902) (lf 3293511) (lf 963857191877664902) (lf 963857191877664902)) (lf 3825655831) (lf 1744981) (lf 66528306045013))) (node (node (node (lf 78582687194285503361908741) (lf 139104664395965) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 68725987057741)) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 175926223028284) (lf 7315693605)) (node (node (lf 11745222795) (lf 3506473) (lf 11745222795) (lf 11745222795)) (lf 97318524493969) (lf 1679437) (lf 68727060930661)) (node (node (lf 828746454143238280) (lf 3162451) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076653869361651826838) (lf 1761367) (lf 66528440279095))) (node (node (node (lf 4764917767) (lf 14093884496544365527102) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631073957) (lf 1966192) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472877) (lf 1135030266232471756)) (node (node (lf 1140957195) (lf 3440913) (lf 1140957195) (lf 1140957195)) (lf 11068532857727317475340) (lf 1153027620096901296) (lf 1958119)) (node (node (lf 9731956873) (lf 3162419) (lf 9731956873) (lf 9731956873)) (lf 483383) (lf 1663119) (lf 62129856897071)) (node (node (lf 102815008776331) (lf 3514795) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023577) (lf 123709622509769) (lf 206716307144760))) (node (node (node (lf 40133852209159) (lf 141304359002305) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 34638576082975) (lf 140202833862815)) (node (node (lf 112709673787531) (lf 3424537) (lf 112709673787531) (lf 112709673787531)) (lf 846773498580074636) (lf 125908377182341) (lf 16711983305)) (node (node (lf 1237015) (lf 3244351) (lf 1237015) (lf 1237015)) (lf 7852171285) (lf 15101173961) (lf 16040911023)) (node (node (lf 1279072875734843404) (lf 3375473) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 136902151184553) (lf 9150593986187843240136) (lf 69827377979483)))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 1138823) (lf 1138823)) (node (lf 122606218076311) (lf 3408249) (lf 122606218076311) (lf 122606218076311)) (lf 16845889723) (lf 16846119115)) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 25841543503883) (lf 105015642808479) (lf 1153045214564942040)) (node (node (lf 9961448981879698046982) (lf 3178789) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 131404458746023) (lf 1646729) (lf 8255266859)) (node (node (lf 13745439023113) (lf 3424585) (lf 13745439023113) (lf 13745439023113)) (lf 3691307031) (lf 7852433477) (lf 139104933028069))) (node (node (node (lf 10000375941) (lf 1153060609606779068) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 3359103) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 8389369941)) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (lf 1053944578930204810) (lf 141300197744829) (lf 2007269)) (node (node (lf 11745353871) (lf 3309867) (lf 11745353871) (lf 11745353871)) (lf 106114751766697) (lf 59929625468997) (lf 68727060930605)) (node (node (lf 972878684850667656) (lf 3293523) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524816023607) (lf 7986667591) (lf 140204444672231))) (node (node (node (lf 11208302727) (lf 140204578889919) (lf 11208302727) (lf 11208302727)) (lf 30239724216359) (lf 1135011022429913260) (lf 69825498701911)) (node (node (lf 5167489035) (lf 3178773) (lf 5167489035) (lf 5167489035)) (lf 97318390292645) (lf 42336097181701) (lf 16577847527)) (node (node (lf 792713258540826760) (lf 3309875) (lf 792713258540826760) (lf 792713258540826760)) (lf 1532087) (lf 1958031) (lf 16175194347)) (node (node (lf 119859250946186) (lf 3228003) (lf 119859250946186) (lf 119859250946186)) (lf 106115288719513) (lf 119311441666201) (lf 141303956299993))) (node (node (node (lf 40133315338245) (lf 141304358904001) (lf 40133315338245) (lf 40133315338245)) (lf 1333088032240467976) (lf 69823216672799) (lf 17114587351)) (node (node (lf 112711552868493) (lf 3162395) (lf 112711552868493) (lf 112711552868493)) (lf 34637770711055) (lf 56630687899719) (lf 16712081577)) (node (node (lf 47830836371463) (lf 3440961) (lf 47830836371463) (lf 47830836371463)) (lf 12416622741) (lf 16175079625) (lf 202317723713644)) (node (node (lf 17044242358287) (lf 3482023) (lf 17044242358287) (lf 17044242358287)) (lf 1531963) (lf 6376104027) (lf 67627146502203)))) (node (node (node (node (lf 2483101701) (lf 14020088513050675347516) (lf 2483101701) (lf 2483101701)) (node (lf 122608365592727) (lf 3506553) (lf 122608365592727) (lf 122608365592727)) (lf 9224227824150619963546) (lf 1810525)) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318601226) (lf 7084410014100092207262) (lf 194620672491620)) (node (node (lf 87420906365063) (lf 3326245) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715651726) (lf 58829979607051) (lf 16846250155)) (node (node (lf 1261038683667218440) (lf 3244363) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12416639143) (lf 14564368581) (lf 139104664461493))) (node (node (node (lf 1105927) (lf 69827243663423) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 1294366) (lf 99517413531813) (lf 99517413531813)) (lf 8389107765) (lf 139103053766861)) (node (node (lf 11476770955) (lf 3358987) (lf 11476770955) (lf 11476770955)) (lf 59926403964965) (lf 141300197728441) (lf 16443547813)) (node (node (lf 1224988445433233416) (lf 3457325) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132504104607917) (lf 12249124504285601153036) (lf 59930162339885)) (node (node (lf 3959676955) (lf 3391835) (lf 3959676955) (lf 3959676955)) (lf 35737953542185) (lf 14967054551) (lf 140204310323383))) (node (node (node (lf 13355901063) (lf 9445881521099734106302) (lf 13355901063) (lf 13355901063)) (lf 10847144912192706764806) (lf 35738356244511) (lf 69825364418591)) (node (node (lf 42332338626565) (lf 3293461) (lf 42332338626565) (lf 42332338626565)) (lf 95119232770189) (lf 55530505150469) (lf 16175128777)) (node (node (lf 5704458261) (lf 3506487) (lf 5704458261) (lf 5704458261)) (lf 3825639461) (lf 1974477) (lf 17114734831)) (node (node (lf 6241345549) (lf 3359079) (lf 6241345549) (lf 6241345549)) (lf 136901614297241) (lf 123709622493337) (lf 16712114393))) (node (node (node (lf 40133852274697) (lf 141304224751809) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 106115691405487) (lf 1843297)) (node (node (lf 918828891447050372) (lf 3293467) (lf 918828891447050372) (lf 918828891447050372)) (lf 11142112669538808283150) (lf 1468220762355195910) (lf 1080990369708572840)) (node (node (lf 87421443301511) (lf 3547567) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 712789) (lf 24696987756)) (node (node (lf 52231030431771) (lf 3195253) (lf 52231030431771) (lf 52231030431771)) (lf 4228341803) (lf 8255168603) (lf 140204713140443)))) (node (node (node (node (lf 4630618117) (lf 14020088509751603462204) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459918) (lf 3244411) (lf 999903581552459918) (lf 999903581552459918)) (lf 68723839311931) (lf 8389369947)) (node (node (lf 1812045835) (lf 3318163) (lf 1812045835) (lf 1812045835)) (lf 102815948431499) (lf 1581121) (lf 15705358564)) (node (node (lf 10671497359) (lf 3375401) (lf 10671497359) (lf 10671497359)) (lf 106114751783085) (lf 14698520779) (lf 62129722712109)) (node (node (lf 119307280507029) (lf 3391821) (lf 119307280507029) (lf 119307280507029)) (lf 16577454263) (lf 16443482325) (lf 2023543))) (node (node (node (lf 1543626759) (lf 69826438225983) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 1572928) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 139103053717709)) (node (node (lf 11476885643) (lf 3244303) (lf 11476885643) (lf 11476885643)) (lf 59926403915789) (lf 9445602264933595545776) (lf 7449927719)) (node (node (lf 149534722342920) (lf 3408175) (lf 149534722342920) (lf 149534722342920)) (lf 132504104607889) (lf 13758980237) (lf 1957999)) (node (node (lf 50029859659787) (lf 3408225) (lf 50029859659787) (lf 50029859659787)) (lf 66524279119913) (lf 16577716439) (lf 206716307161204))) (node (node (node (lf 13745036271623) (lf 9408965512754617893054) (lf 13745036271623) (lf 13745036271623)) (lf 127005338443943) (lf 69823350956087) (lf 140202833862871)) (node (node (lf 3020005381) (lf 3277079) (lf 3020005381) (lf 3020005381)) (lf 846773498580123812) (lf 112713432342661) (lf 15503794345)) (node (node (lf 117108257235077) (lf 3473723) (lf 117108257235077) (lf 117108257235077)) (lf 4094074901) (lf 1646737) (lf 140203773485231)) (node (node (lf 6241624077) (lf 3260781) (lf 6241624077) (lf 6241624077)) (lf 101716973658265) (lf 136904298930377) (lf 16711884985))) (node (node (node (lf 84122371432583) (lf 141303956250849) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 106115691372703) (lf 193520556818524)) (node (node (lf 25839664226315) (lf 3440925) (lf 25839664226315) (lf 25839664226315)) (lf 11142328850567594819598) (lf 1035945575462789254) (lf 7449976939)) (node (node (lf 118207768879239) (lf 3342661) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 1761493) (lf 2007157)) (node (node (lf 52231030431759) (lf 3342709) (lf 52231030431759) (lf 52231030431759)) (lf 8254873627) (lf 8255135771) (lf 139105067032763))))) (node (node (node (node (node (lf 141837671120900) (lf 1144052860663447738) (lf 141837671120900) (lf 141837671120900)) (node (lf 10551960982613777367054) (lf 3277175) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 16845873339) (lf 14832853147)) (node (node (lf 84122371432581) (lf 9482770504547611443392) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 105015911243935) (lf 141302345474265)) (node (node (lf 25840603750407) (lf 3473695) (lf 25840603750407) (lf 25840603750407)) (lf 96218744414351) (lf 180324806475784) (lf 7449960523)) (node (node (lf 963870386017198214) (lf 3342663) (lf 963870386017198214) (lf 963870386017198214)) (lf 7986421815) (lf 6241820741) (lf 13724936103172250566740))) (node (node (node (lf 9463472261) (lf 1153060609606975708) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391493) (lf 3416479) (lf 24741763391493) (lf 24741763391493)) (lf 4362575925) (lf 6510321741)) (node (node (lf 5033287691) (lf 3424517) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 175926223028280) (lf 7852564549)) (node (node (lf 96217938911367) (lf 3522857) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 51132458688581) (lf 62129722662989)) (node (node (lf 972861642219094152) (lf 3195219) (lf 972861642219094152) (lf 972861642219094152)) (lf 1515577) (lf 6376054855) (lf 66528440148023))) (node (node (node (lf 4765048839) (lf 14093884494345342271550) (lf 4765048839) (lf 4765048839)) (node (lf 1026915284316102788) (lf 2031736) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139100905971885) (lf 1826911)) (node (node (lf 24740152582155) (lf 3457297) (lf 24740152582155) (lf 24740152582155)) (lf 11068532865973856059404) (lf 1613893) (lf 2023655)) (node (node (lf 11879456911) (lf 3195187) (lf 11879456911) (lf 11879456911)) (lf 168229171806260) (lf 1958087) (lf 69826572574767)) (node (node (lf 120407194820747) (lf 3539297) (lf 120407194820747) (lf 120407194820747)) (lf 66524279021593) (lf 136904298930391) (lf 16712130805))) (node (node (node (lf 40134925950983) (lf 141304358969585) (lf 40134925950983) (lf 40134925950983)) (lf 31338833174537) (lf 69823216705583) (lf 17114587355)) (node (node (lf 112711552835723) (lf 3473689) (lf 112711552835723) (lf 112711552835723)) (lf 1433647) (lf 1026937276964864197) (lf 16711983273)) (node (node (lf 17044108140551) (lf 3350935) (lf 17044108140551) (lf 17044108140551)) (lf 93091568025198314593222676) (lf 13758963857) (lf 17114718383)) (node (node (lf 10478164998019837231116) (lf 3408241) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 136902151184537) (lf 8265118743802991411352) (lf 69827377979451)))) (node (node (node (node (lf 9262121092) (lf 68727732019261) (lf 9262121092) (lf 9262121092)) (node (lf 122606218076303) (lf 3424633) (lf 122606218076303) (lf 122606218076303)) (lf 12550758555) (lf 14698504347)) (node (node (lf 110512261111941) (lf 3195139) (lf 110512261111941) (lf 110512261111941)) (lf 58827026571307) (lf 140200551833775) (lf 843877)) (node (node (lf 87420906365067) (lf 3227941) (lf 87420906365067) (lf 87420906365067)) (lf 7010555477762724118670) (lf 1663051) (lf 7181262891)) (node (node (lf 31337759301653) (lf 3457353) (lf 31337759301653) (lf 31337759301653)) (lf 7986405399) (lf 5704818709) (lf 139104933028053))) (node (node (node (lf 11074117765) (lf 1139548161054572732) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370633253) (lf 3383707) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 8389140541) (lf 8389369933)) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1053944579064422538) (lf 106115691389105) (lf 1876165)) (node (node (lf 6420178585566483398790) (lf 3326251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318390276241) (lf 59928551661581) (lf 62129722466349)) (node (node (lf 972878684850651272) (lf 3342675) (lf 972878684850651272) (lf 972878684850651272)) (lf 31339772715033) (lf 5839052823) (lf 140204444672215))) (node (node (node (lf 10134610055) (lf 140204578824383) (lf 10134610055) (lf 10134610055)) (lf 25841275035655) (lf 1135012671898681516) (lf 53332690001951)) (node (node (lf 42334217674763) (lf 3195157) (lf 42334217674763) (lf 42334217674763)) (lf 103915728511147) (lf 55531042054213) (lf 16040911015)) (node (node (lf 1220629) (lf 3326259) (lf 1220629) (lf 1220629)) (lf 12483739828) (lf 1071978770662473870) (lf 132507192090799)) (node (node (lf 1812111373) (lf 3260771) (lf 1812111373) (lf 1812111373)) (lf 136902151184567) (lf 136903762043033) (lf 16712130777))) (node (node (node (lf 40133852209157) (lf 141304358772929) (lf 40133852209157) (lf 40133852209157)) (lf 1333096278779019272) (lf 69823216607263) (lf 14967038111)) (node (node (lf 112711552835717) (lf 3195163) (lf 112711552835717) (lf 112711552835717)) (lf 61027123585063) (lf 47833655336967) (lf 16174882985)) (node (node (lf 10256632915856673923078) (lf 3473729) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 16443187381) (lf 16174882961) (lf 202317723713644)) (node (node (lf 52228882915351) (lf 3506545) (lf 52228882915351) (lf 52228882915351)) (lf 4228358203) (lf 6241869899) (lf 13946297033705294348346)))) (node (node (node (node (lf 4630585349) (lf 14020088513050675216444) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 3539321) (lf 855771350710796430) (lf 855771350710796430)) (lf 1548349) (lf 53332555817037)) (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 9371810785588751548590) (lf 1892581)) (node (node (lf 96216999387271) (lf 3211559) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 1486246157188956235) (lf 1126030764498567338)) (node (node (lf 1261038683667202056) (lf 3260747) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12416639127) (lf 16443449557) (lf 139104664330421))) (node (node (node (lf 1006706695) (lf 69827243532351) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552453) (lf 1376296) (lf 95119098552453) (lf 95119098552453)) (lf 8389107757) (lf 123709890928845)) (node (node (lf 10403045515) (lf 3391755) (lf 10403045515) (lf 10403045515)) (lf 59927477723179) (lf 141300197728433) (lf 1892455)) (node (node (lf 1224988445433233416) (lf 3506477) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132503030833297) (lf 12249124504285601103884) (lf 68726792233005)) (node (node (lf 6107160603) (lf 3244383) (lf 6107160603) (lf 6107160603)) (lf 35737953542169) (lf 14564384967) (lf 1117028512710705334))) (node (node (node (lf 13356032135) (lf 9445881521099733975230) (lf 13356032135) (lf 13356032135)) (lf 10847144912193109417990) (lf 69823350956091) (lf 12913288357382577635358)) (node (node (lf 3020038157) (lf 3326229) (lf 3020038157) (lf 3020038157)) (lf 103915460059277) (lf 11953940565910847266820) (lf 16175128745)) (node (node (lf 5704687637) (lf 3178809) (lf 5704687637) (lf 5704687637)) (lf 3825639445) (lf 1679505) (lf 140203907735727)) (node (node (lf 4093812749) (lf 3424615) (lf 4093812749) (lf 4093812749)) (lf 106115288703145) (lf 136903762026697) (lf 16712114361))) (node (node (node (lf 40134926016521) (lf 141304224686305) (lf 40134926016521) (lf 40134926016521)) (lf 11342766245) (lf 106115691405471) (lf 193520556818524)) (node (node (lf 918828891648401540) (lf 3326235) (lf 918828891648401540) (lf 918828891648401540)) (lf 11142328850567594852390) (lf 1468229559387742214) (lf 1117024664419893416)) (node (node (lf 100615985504407) (lf 3178821) (lf 100615985504407) (lf 100615985504407)) (lf 12148056213) (lf 745557) (lf 1974511)) (node (node (lf 34636696838159) (lf 3228021) (lf 34636696838159) (lf 34636696838159)) (lf 4228341787) (lf 6376087579) (lf 140204713140411)))) (node (node (node (node (lf 2483200005) (lf 139105067245789) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552427150) (lf 3277179) (lf 999903581552427150) (lf 999903581552427150)) (lf 4094124077) (lf 53332555767885)) (node (node (lf 2885787659) (lf 3326211) (lf 2885787659) (lf 2885787659)) (lf 129205167038635) (lf 35738356260921) (lf 1876069)) (node (node (lf 11745239183) (lf 3408169) (lf 11745239183) (lf 11745239183)) (lf 97318524526737) (lf 15772262603) (lf 68726792478797)) (node (node (lf 101715094462601) (lf 3457357) (lf 101715094462601) (lf 101715094462601)) (lf 12282290327) (lf 14832803989) (lf 69827109511271))) (node (node (node (lf 2617368583) (lf 14093884496544902529118) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 1638472) (lf 99517413499013) (lf 99517413499013)) (lf 139100906021037) (lf 1008927827197329612)) (node (node (lf 13624500363) (lf 3293455) (lf 13624500363) (lf 13624500363)) (lf 59927477723149) (lf 1153027620231151800) (lf 7986798663)) (node (node (lf 149534722326536) (lf 3440943) (lf 149534722326536) (lf 149534722326536)) (lf 8855234388183685070992) (lf 990904631520952460) (lf 69826572574827)) (node (node (lf 50031738740763) (lf 3440993) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 14967038103) (lf 1693419988264583224))) (node (node (node (lf 22541129293831) (lf 141304359002361) (lf 22541129293831) (lf 22541129293831)) (lf 1035923583082487942) (lf 35738356146207) (lf 123710025162911)) (node (node (lf 5167751181) (lf 3293463) (lf 5167751181) (lf 5167751181)) (lf 792728653582860428) (lf 117111478853765) (lf 16712081637)) (node (node (lf 117110136316053) (lf 3506491) (lf 117110136316053) (lf 117110136316053)) (lf 7852236853) (lf 1974497) (lf 16040943791)) (node (node (lf 1279055281267048460) (lf 3162479) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 136901614280873) (lf 123709622395033) (lf 9445854497302812229816))) (node (node (node (lf 92918464454791) (lf 141303956250817) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 140200686117047) (lf 23623114846)) (node (node (lf 17043571204103) (lf 3473693) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 1646665) (lf 8255283307)) (node (node (lf 118209782161559) (lf 3162439) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1794261) (lf 68727597867109)) (node (node (lf 10551816850382935736334) (lf 3162487) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 94905178124558541550600218) (lf 104576584825608357357895706) (lf 140204578791643))))))
set_option maxRecDepth 524288 in
private def p700171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28cc51883a7147a053c0708a4707862bac51b857f0b0202440d7850b0bc92bee3408af595f61dc2070ca331462075c30a8357074e290c51e814f0f762e8c0708265012206bc2c985830c02181c5a38451070208741e4811b12ae28ec446845316d9038651881d70c2a290c51e8a37075203845d286010c0e1a044e188ad12e212942288af4974b053c1d38a33174618541ab80190b062e942c285930b3a18f404c8159035206bc3ef8a41119a05dc02d80930d8e037c4468a3f1472222c4a289c9000e0d1c34083ed137e0d3c4548447131a0df428485070d62132c278869d0df61a52070ca3101c215fc2ab864491731dcc227cafb0d01112e227834b0895038651e8a370752053c1d38a3314622e8c1ab80190b062e942c285930b3a002c04c8159035223344688177111a22544a288b9068e0fb41a78019029e190429280e10562112c1be86b1048d2ee6522852f8d0226fc4e088a9115626344f5852e976f1b6c3ea869d0fe620a2297cae30a5e1dd25dac29b14752ece50c89c894cb29943404bb18dda29143968b3a975f1944231867b14ca080a576c07d15d92ea65d48b24975b2e8c5194089822a003a03fc07f01112eae373869c95d70e9c1e283c3146628dc575809102f206bc5d4c5930b052e9e08e814c974b2e8c2c18593035206bc0ba8aec8d9b215c42c86cd14b52e8e2e7817903512e864f38774927724ec51789e4973f0ca419e8a3b148a2e763a3876c95d31b4c5744b9b827a0bec59a88c0973301cc1384b97942a23a64e288e895532aa4522456d8ada28fa570c36908022b825caca2f12092e4e51b825914752e462978508971f1f7c41088549127224c0034b8d827a2c342504b8b88f211fc1a74b89946e08d41724b798dfe1fc23a8cb7911251d363a687510d392d365a6867e91ef228447b4b87940a26a2594cb290d012e1614d8b838dc61b5c34e4b818c9e19f25bbcb77147d2dfe5228b7d878a0f045524b7b947228dc11b82e496f328144784b778dd6291a5bacb1b094d2dce33e8b15962a129a5b8c9c512e12dbe2b78a3e95c71bc45714a8d951a28da5b6c945068d2dae3408a6d10392da64698b6794ee001a484c8ad12112a463708a9096cb15ec4668a1913492d8e50c894496c31d4c3a7869c91db28644764b5f812a28da5aecb0d09492d6e2548b59961e1dd25abc68116ab270c456897109512d4e2528b0d02792d462c88816969f1a045a6c13d169727045a4c9ed118d2c3658688c6968f2c843404b45894a2d0e45789729683018c1278195167f09bc473892393da248a59eca650cf52cee5968680967322344d2857a9527270c549881895fb2bf43b84b378c9619ea59aca2f12752cce45689c30cf50226044800e966323c4597ca0512912cb657d8774965727b44f54b29832a2c244df47558eaa2912593c36510392c960d481af00960622433c867148d2c8e33d8b21938622b44b884a4963f0f1458ec4a3163725c458cc8ad13861a0258bc67b162b25c4589c9c513852c4652984a5161f27ac586c9ed12dd2c2e4b68b0994222392583c96b0949249e4578926945b28bc5164b05915627ac3ba4b0393ce2c065138a2495ff1dd457ec67715f727ac4f689c095f3215c5254a6d94da289257bc64715eb047410e4af388fa05dc1e6821b03522bc6300859315df16d42c14aed810e003a575c3a707862b7c0d24ae98dbe1a72573c9bd0ced1ea642188450d721ea2572ca25144e25aa571c509147d2b861c9834e95bf024451b4add902e2064350878895b71cac3ba4ad991da28644664ad78fbe1b14356869c95ab10bc2524ad38982131423b847d07b60d3a568c23705ca0a1c2238259069d0b6e16d8a38959f1cf408f8314958b279c3b9448f8f621ebc3d6834f0b062b1434e44898912123a32cc7f50cb12b3631c86330b052b2e3d7885695931984563c76710b12b161b986af0b452b0e2158aaf0466251450c890c958312243fb88568cb3196442c418d82ca053c0c68abf834a28ca55ec75d0fe621522e9c5c70ba51b6636c86db157728fc03b8a369573214c42d87f7091f123c1a74ab78f1a20c255ac15102aa29e2559c4cd099229e60038a790af513f636484fc95631ebc2e145d38ba6160a557c42708360d1a556c1170222003a555c291020a0bea554c07300ea28fc377c6ef146d2a965528a36954f1b9436c869c8ec71d743b1869c954b1bb45234aa38efe1f12550c2c711fe24d64f68934953f00cc0074483890628ea54ec679153714dc54cc9bd152f289c4ce4a9594de0782549c9c514552a4636a869c951f274434a4a638c52298c52f89a5143227ca546c6f1147d18c63188582951707e433f4a89820604ea543c6a10d520b2a542c007113a226a541c6510cfd2a06340862714ff155c5204a7d819629ee531800714f326ac53bc9e3112d29d64298a4a94e70f2c1eb834e94e3078c537ca690d0129b651389bc94d71d3c51d4a69937a299e51388fa94cb241451789ba8ba30f7c1e9834e8b8b17142e8858294c7186c311857a94c318a43404a5f8b121e2a52ec0e305320b7a0dfc4550c9606fc1018205007a05c252dc3a302f21eda52cc5a106f61e6a12eca3704ba28ea52bca37147208e41724a558a8a14fa529c72f0ee929463b987750d721bf434a4a4f8f8a1ef41c387aa949b1424280803b09ed) (ReplayFast.packedGroup 6 0x6940b281d901be1a0451c89bb065e22c45bc814d120a28ec07c845f03fd215642a8a4a9723024406180df14720cbc5d34a51913626e44e8456b875228c41ab856b146a29442b58a350786291c51983a7039e053c0d781a50b9e176c3ea81650b06209c3fa8a4b03b22eba528ca331462016c0498aed147e02640e7801903b2075c3408ba3137e163c2b7c8a9131a14222b5c3c3148e29fc0a783a71466076406f8a390ad606bc0d287d502ee20c4223843f069d15ae519805b012628fc34089bf138222a4455898d13d62942285ca4516c628c404a8a3d0a1615ac520450b948a28c4521850b146a15bc51b8a4501be28e40ec80c3177e114422f8add95ba28ea2b7c3c3148e29140ec8ae9177e1144231845f149628ec3f98abd0f8e209a285ca33029e030c06f8a39066e15bc1d3850b035e06940a6817502f2043c0078b91148e17941e18595178628da5c8cae90bb61f545bfc5830ff2209a285c337010e02445768a370786291c57486df05420b7c28582e096c729242b18b6314612de608f814c96d3046c0a64b6383b2290c59d872b14fd158e5188563148922561ab880908c611544a28949111a22544668a1d02b215dc2c88681137a22945128b51902e2de440e4ae394222632404c38108aa0d1a322c45108be11843228a348de30c6c18b831504b20a5c1a740e18e7a1dc204aca43147a038404a819116fe185434089c11156231c09e809b13d626fc454898d078228dc1e28a47003203640aa86eb8de22b8c3ba8a3f0d46207c26c85b9800e2ef44bb41bf84721a7204aca43147a038430a8357074e00640a78a330dd616e44068809148a06fc52383ad01ae03640628a410c7a18d42c185a5177e02545918a3e812b02542e681ae96471a044df89c1115222ac4c68a0f118e27ac3b987750dfa207c003888b111e225c4468891113223344ec8a011296056439d83470b221a3c22b87ab0f7929465c88774837f030c06b80d903ae28e4520863d0c6a160c51985cf0c2a0e9c0a786db0dce1a7458d84a5177628d40bc81ab0102022c1418285037e003a404c61501ae03640eb8a39148218f431a858301861a044e188ad12e2129437186d70d3a114456e8a3b08be118451a8a4b0fe619c43a588588e731ebc52545b99486185400c8a4901ae03640eb8a390b721ce41d68a43149218541ab8681137e27044e188a9115622b450789eb12e21dcc3ba8ad50e4a20241a389451296223444c88cd139e056452885910f792026228873d07da11542298457146a28ec525831b0ce604b442c83150c0a1c544044739875a0d5c00c80c3148a28e437186d70d3a1bec34089bd138622944568a2512e212942288add1476114c2308347128a25244468895119a276450e81590e7215dc3f84add8dae1b8c34e83310e9e0a6c188827705bd16e65218a4904ca18542dc838116362b522dcc3570792255c4ac888d112225144fa85b9068d277e1e4834716c6255a39cc81710321a8439c481f80c2141c020813c8dd703845218a3d0032035c06c81d7018a207c51b83c3148e28cc520863d0c6a160c2e7880d075218541ab83a7029e2c8c51a81790356016c3758a450d0226fc4e089c3115222ac456898d118e27ac4b8813d0ee61dd425289df02b2163c284850d8a1a28fa4efc6fd05e62334468888d112a25144ef89db068e1cec22b8acb8d1e1d22563c13d134b2d2c33e481f946e0ea41e18a430c2a0d5c52489a50d0226f44e089c3114a22ac4568a2513d625c4252881f02b215dc2c8881d102e1bfc1fc83471292225450e87f1106a1dca40fc8cd11aa223444e894513f6207a4d2ca430786291c30a8357148a1bae3758a3f00ee1a044df89c1115222ac4c688c711b31424283813d0b1e010442bcb6902b1207e2ab83468ddb2e5446045b98d02155e20e89bd138622944568a2512e212941fc8b5115b9038651e8a3101c20f141e08191148e28dc2ab85b88c8b292c3388aca8b7318545218a410dda2ee211ec3471142253a0dfc2a105bd038651e80e1146228cc5638a37012228d430a83a7018619140df86010c0a18d452080df14720cbc11e845108c6117c5258a3b10b21d8c11c828706120b7a11ec1d7168e290a0dfc645146228cc5638a37012228d430a83a71486053c0df863d0ad6160c52285b9177e1144231845f149628ec227823c837f28dc5218a351466024430a8357074e073c00c814f148218fc066857d0b0a164c0ac81ab119a223444588d9128a2694003803503120dfc1a38a65037d16e62da85bf035508f611e81ab0b72216c39e8772847b17040bf885710b62b04411881f0ec60d3c11e837c974b18543404b238c2a173c5d28bbb164519163228640978708dc01946458aae28c2320c6450afe1902563cac714612f065b28158977f075c5a3403b807609b25deca1911152eee228846308be292c51d87af157a1f7c56b881f10a92e96323865114961ebc3ef881f10a61d6c56b4ba382b22334446888b11b225144d28007068e11540df890511622e920dfc455174606fc2bd4ba98b5605c25d2c96909492e8e327816d04052b1e51a81d70c2a290c5d186010c0a1a044e188ad12e21294228846308be292c5638a3a97470f0c5238a33074e053c5d185570c7d2e8e2be85930b3a2ea40d483a30fbd2bae3c884471051142e223824881c3)) (q (ReplayFast.packedGroup 6 0x4fa285c3cd0a153096228845f1847085c51a4c21887e190260fc02701e1307611a837c9837133442b4bef82420714243821c97a72f4c51d44c197de29cc21d847909812ffe2628bff098523ae45788ea98330f3c44a4c17836a06cc5e34c1582d62fe2609c9ab0af5086610c8a349823059410dc21b1469198e3318a3496bf2d7c5194c0f82d6065244cc73111311d3e263850885371d3c14d4c0d895225bc455c8ab118e04fa605cb5d027d3026246813e980f18740db81e48ea31d440e14c05933e27b45144b318fc61f945684991915a2642189c3471662070a14dc29b062530062718c009807117c2524c01912a2232271c3cb09c52ffe23e889497fb1cc45fdc4cb0a6d2fe62bd89ab13c6059c44b800697ef06dc0d98ab297eb142429b8a9713152fce4528a2510390c5e1098215062d2fc65f783cd07b222545c584c097df13142618441171520ae4158a4897db105c2524beb878612a25f4c3171475222e445800697cf002c0068096978b28ec2438bc497cb130451e4be387aa0f841a747538272123645788ca837f0cc4189874f0ea606fc16e408f891a28ea042c08f010a003a5f0c31314750c6618c8a3a8ea31d440034a5182d2059c5e348998efe20723d7c8990f5d246e0b9889d8af6236c50d89a68a531a5452880068a4f14a4293489b86f20922281c89d0a06226c26680069143228448d4bdf868e05cc4a38a1b11b52f7642288470fc61f945ecc7a10f3e2b425e9c297061d2f464ac813e9797117c1024bbf9776284a190c32114892ef612b8347122e286c4a341a9835206bc0258ba3804e003a5b8c0810116003a591c1a914652b462bd8695177a26aa293c4c70a4e168c3be881c95770184036800693ff199442c49cf90b2292a4c6c42f095125664648b71094d255e06180db05cb0b9451c49458d82141a219c73708660b2a46cc24d08d60bf2467c28d05f5225621d8441069d22464468443087a0d3c53984e2911b1314260847714e51ebe4e786948dd711f41e784c28aaf273434a450b87b20d3a271c47d09850fe621e8477097d0c5631e86350b0506ae328846304090236041808d001d025644e88d4803328f404a83c1146e0f1452381911796290c2858019177e29140ec80c502aa1a044df89c1115222ac4c688c713d61baa0d2c72d0ee904ce27b80071302286c44740958aae290c51e850b06ae0e9c0e78019029e28cc04a8a3503b2075c0628681168e06bc0d289bb08a20e0444a846308be05942dd88b1174629245258a3b0f5e24142c282010b061d9c32387f510b102562858bbf0aae2f2c04a80190186035c0ec81d7018a04cc51c8a3d148a290c520835703560eb434089bd137e27044e188a5115222ac4568a25141e231c4f58971027a12944488a3b09c615d42c88315068e252c44c8897000e01842a84315878628dc51c831b08a20eb41ab83a707da115c1fc8a4b102e292456888cf111a22cc18a800f006a2c8c03d431586360a6409082df062a08e43b148cf93fe2e42271ca3d078628dc1d6814f14820d5c0ac88cd111a04b4271489188c2114c1a38945128e223444888cd140205642ba8591172106ae5198357074e053c5238b4708a20e0434089bd138222944558a25118e04f44ab834707da115c1fc8453149628ec46781590b22205c5248bcf069e05dc3d881ab074a178c12c8aba919f2334467888d1122222c4ac88d892af25144a5888d1132255c44b88d98792017c00341338a1603140ec8a431796290400c813311b21a02271c31b08a2222c4a28007068e00d422b8a4b0ce61d9c42d86f1062a0c5c11a829905361b44007869d09c600ca46cc9c11156231c4df88a9131a23642a8c551147d23661ab88d8979f1e442238830977f2f2c2aac5551481202603b813c8aaf290c51e850b06ae073c02d8bcf031e155c51a87af027a2d3446088c70c9e192c45888ab120a27040ff86811012162c4a7c94f0af622844d747af86ae006404d80ff000e225c44c894b10122efa2abca3d1486142c5e58bcf078228dc1d583c50316016c52083570032035c0ec81d7018a28e434089bf1382270c45488ab115a26344638971027a129407c8bd11476155c1a3894b1132225c5e980068aaf0c6c2288681148e0d5c1d3814f07da115c52587af111a27cc2ab8a4916fa2f641a747af9116001c01a8673174e1d9c3d7885a97b7252c1a34bd984b21b9c3b1831697af001c5eac10d111e286c45d4bd3808215442838a3e97a304042298bc6979f031402d8357003207645e748d1940a23425e7c681137e270445488ab131a231c46c850c979b2b8c4624bcb81b2142a5e4c85b14952f1e53b8346977f07645df4b7d8f2208d4223837c94ff29fc518410f838a1052044c10f0111242e3af8a3a913f22bc485452f800e228444f450b946229fc51e8a430a162df42978a448ec31d84525452f878228dc1e28a470322076429747af8f5e15aa5e2c48d069d2f0e1a3869512962ef64f189ce977722ac4c74bb98136127c0ff4bb38f121a545d989f2974f124c339821e94ef001c53b894a96c70c5451d456b8746061a285c095147a2d8c2b5850a97232e443b9456b946215ac53f4b918f7a1ae4527409181222dfe1928b6896f31b6c37385db0faa2dfc34e456b9462290c2b58a371486053c1d38a33172228d404881cf0186) (ReplayFast.packedGroup 6 0x29145248879147921b65228a4b10da28f243bca45148621dc524487b947a292443d8a4290df28f452188831489203651e8a4310de292a3ccc7bb14b11da640687bb0f311bce3dd880d0ed2127433a8888856313fc3dd87690de503de15881310a4a03da078c525026203c2556ca3b155a28c2079c2b10a4a04c407947b990661ee237ac4ff0ed2099437a476394961d8c51d424584ca0ac4122479b8f761e6a32cca49149619645214311862228ea553ca47154e28fa247ca47091e292a402c80d10662012403c80d1066201a405c8331015217642e8a4a957b292c51d8ac914851126406849d0891072e0f581ca957329245258ab914750b9e51d8a49157a292a152c2a514750ab615882ac85570b9c15882aa853f0a7c51c4bb5976a28e2185c30b14750b361668a3885430a8451c429994720a6451d42a3854628ea153c2a714750a7614e8a3885530b9c15882a8855f0b9c157482f905e2922414c8291491209e4138a48861b0c3451d427d84fa28da183c30714750c261848a3a860b0c1451d427f84fe28da139c273146d09d613a8a3684f709ec51b425b9476096c51b426184ca098217fc2ff1475098e173826284bf0b9c132825e84f309e451b449b85ce07ac419849a8f6f1eec3db418983d606220c3c18b030d113640682b10899122652584891475112e406849d0562112a1f5c7bb04ca062c1f5443f949210fc51c443b947210ec51e429794760a5c51c443d949210f451e4ac1949629245608a3a9007200c52547fd8ffa29220e4c1c9146911fe51e847f149512be2578a3c895712ac51e4499893a20cc0f5849888f328f423c8a4a88eb28ec23a8a3c88f728f423d8a3a842b085451a4211842228d2258c4b11479125e173849d1066125a24ac2e7093a07ac24a4493949628d42498a3a811f023c51a448b9496122c51a4487946a121c51d4485947a28d42428a4a890728f42418a4a890328f451a8481147511f651e847d146911de51e84771469136e52084db147d13862708a4089cf13fc29284e689bf137c51f44dd9482137451f4885901a1eec33a88330ed22212443c7bb0ed219d4419849d110d2b3e5188acf14751f7e3ef8a46835f06bc51941ad835a28ca25dc4bb1479130e2618a3c85bb0b7451c42e385c628e2418c831149120b64168a4885c30b8451c4ab7948e2adc52444c5898a28f225fc4bf147912f625e8a3c8def13fc3dd876904ca1bda37cc2650f7613fc3b486f88ae719d43b484ff0a4a04c42b942df85be28e20a4c149146105160a28a30834306845194093947e28c40498a32810f28c40438a32811728dc0458a3285030a0451b4b5f96be28fa0a5c14b14610cfe173876902620994158833e84930994124424784ca0ac4123453d8a7a290229cc5391481025e09884ff04ca025a0c2c18b03d6061207ac2b10a4a03d2097c2e703d604c4097414d829a28c210ec21d146908861108a34843f087c51a416183160582274c4ff09d1172e51f85cb148d171e52185c7148d06060c08a348307060c51a4179946a05e451942d185a228e2222ca49147a111451c42cf859e28e2076ca41146203b451c42d785ae28e2197ca39146e0cbc518431b947628e418d8a36866b28e451e833514890cce51e8a31066628e218eca39147a0c7451d40ef947203bc52040e9946203a451c431f947228c418f8a3a95a7291c51a8ad31479154e52085531485039e52080e71471039652080e5146103ae52080eb1461159e51f8a310ace29022b4ca41148615a451845d3948e174c521453b8a76290231cca430c722922566ca49159a290a342c685148518d65208635149118f6520863d14911a263448a428c772904521863b149118fe29286750c7d190640686750a4a1902336c66d14951976525865d148519c6525867114691a0e3418a428cd319a451a466f8cde28d2339ca4b0ce628d2335ca4b0cd628d2109c213146919965218a4b0cca28d2331c6631485197e51a865f1485196e51a865b1485297651d8a3114ba28e2321c80d0a4a190a195ca3b147a0cac5224323864628f2194ca3d14620ca451d486b948e292c4358a3c910328f4523888114850cee51e8a45067628da19eca4514620cf451e475f8ebe1d9434e4c49878a1a04507c7c3137e21665088a0e90a721641ce8852988f04fc09d807302060c8e51b8323147531162ea85c90b052eae03b8073147e177e2ef8a3290b7216442d87f30f5a2eaa621c075027d31063f9875b10b130fe1b08158987b17742f08a3f00ea28ca5c7c43d08860d3c3d88b8e9877182440543db87b60f3c1a7425982ee09641e883a498671e043bf8bd8919303ec61948ad919209bc456892498731e040aa8b96986f23ec51388e2972f065c5cb87c4986b105c21b82e4986703140d98135015e230451788b498630b7c25b82e2928709441278528915f22bc4a146dd8dd21b72617c14f034f069c5194ba38ee6289609d894f93de22964e288c88edb1db44f388a5144a241640c881d0fce1f9431bc7810f062392318c0b1174516fe31b8630842f16fc029821691cb253c1a345bf842e08742df81869163189433e48a9852e11d418841cf937626fc45888a9120a239410081cf032530b612c83490de20c4402480b9001d1b7636e869c98570b1c165828b051e08941148bc298530f0c2534c27934a))) (q (q (ReplayFast.packedGroup 6 0x28ca0c5c18b042e28d25dbcbc514692ec651b8c1d1471043e0878a34915328ec51e88a914712eb65e98a38974f28dc51d8c2d147106fe5228a3b146e06fc51c4895947a225451c44c1947a292c51b84c114712e7e51c8a3d146a300451b49ff946a290c4ff8a4a8537291451c829b14750c5e51a831714752e2e51d8bef14692e2651c8a3d17fe28d2271ca3d146a138c51b488d947a28d44468a36811b28fc0468a3287f328f452483f91469142e519850b14792dc65198b71146d290651c8a3d14962fc451945bf948216fc52146758cea14946108a3889ff099427f813117cd2e165c48a388de328e451d86f1146d2df651b8a4714922df451c4b79948e29245e78a3895d329145748a4695bb291451b8add147128c65258a3b174e28d203fca3100fe28da576ca3115da28ca3ddca49146e291c5bc8a32893b291c5258a49176e28da00cc675093a0062322c645148d1b3652587bb14661b3451a44fd89fe13f25bfca371762291a2b5c18b0ad502465198a3b146e28c40488a3496ef28dc51d8a3116fe28d25b4ca3114762da451a4b6f948e2eb451a4aeb948e29245758a38964b28f45cf8a30862b290418a8a48811328c40448a3483d728cc0f58b2495e728d45198af314792bde5228a3914762e1451b4adf947a2e2c5254ad795ae291a564ca3115ee28d23b2c76514751d6e3ad8a4a8ebb28ec3ae8a4a94d729ac522474b94961d2c52248019002292a3ffc7ff14951fe63fc8a488ff71fec524484f909e292a3f9ca490fe6292a426c84d14951ed63da8a4a8f671ecc52347ad94961eb452347938f2629223e4c7c9148d1f1e3e38a468f971f2c52347958f2a29223c6ca470f1a2922410c821149108261048a34841b083451a420b841628d2187c30f14751ec652387b114951e46523879114911e5e3cb8a4882bb0574519415f82be28ca0adc15b146505fe0bf8a3294b728cc51a87bb14b505d65198175146906660cc8a3282ef28cc0bb8a3487a328dc1e88a328e731ce452347f594961fd4524476794761d9c525485190a2292a3fbca4b0fee2922248ca4b092228d23ecc7d9148d1f463e88a46879b28f41e68a3287c728cc51e83e3146d0f4e52383d3146d0f5652383d514650f7e52383df146d0f6651983d914790f7651983dd146d0f8652383e114650fa65238a3707d228ca0cfc19f14650f3e52383cf1479066e0cd8a328347068c51943e7948e28cc1f38a3c8f9f1f3c52347d58faa291a372ca470dca28fa374ca3f0dd228da36cc6d9148d1b6e52386db146d1f763ee8a468faf1f5c52346df948a1b7c52346e1948a1b8451f46d3948a1b4c52346d5948a1b5451f47778eee2912223ca49088e28e2220ca39088228f2221ca49088628f2411c823149120964128a48896712cc51e45e3947e291c2f18a3295632ddc5224243848628e211cca39047228da141c283146d09061208a3884ef09dc51b42d385a628e211fc23f14711b9e51b86e7148d2a365468a46850f0a1c51b4235946e08d451c4237947208dc51b423b847628da1ebca3707ae28f21e5ca3d079628da539ca3714e628f22e8ca470ba228da552ca3315be28c21f2ca47146e0f9451e46e3948a1b8c51b4a81954a2912377ca3f0dde291236bca370dae291229fc53f148105ee0bd8a3282fb05f45194083947e020c51940819466020451b407d946601f451841c5838a28d20e3c1c714690c0e1818a3a841f083c51a4111947604445184a5594aa290208bca3b022e28c208cc1191461044e0898a30825704ac51d4125824a28ea090ca3b024228d2093ca3b024e28d208aca31022a28d2094c1291469048e0918a34823728d451d811b14611e3e523878f1491176651f85d91465176e52385db1465175651985d51485198652186611495147e28f8a40823f28ec08f8a308eab1d545254759948a1d6451d412d947604b451a411d9462047451a4757949628ec3ab8a44828f051c5184301860228ea142c285146d050e0a18a30864b28ec51b832514610cde51c8a31066e2912196ca39147a0cb451b432194720c8451d4327947629141938a36867328f45188339146d0cc651c8a45066228da25cc4b9147912de25b8a3c8a3b147452046678cce292a52cca471562292a346c68d1485177e51f85df148506760ce8a328b9b28cc2e68a3e8b9f28cc2e78a468b93290c2e48a328b8b28fc2e28a428bc3291c52185e11465175e52385d7147d177651f8a430bba291a2f3c675031613fc2f345e9831619d43dd85e88bcb19d427f87bb0bc91f4e3e98a468f9b1f345234141828228c216ac2d514710b6616c8a3881c728e40718a308c6729243198a428ef31de4522455d947e157451845599486156451f45518aa229022b2ca411486159451f456d948615b45224889950228c22adca450ab628fa2aac5551489157e522855f148515c65228a430ae228c22b0ca430ac228c2441ca4516de28c2424c84914951f6e3ed8a46895b12b451e468b8d16290a3bdc77b14891a1e3438a42896b12d451e484b9096292a433ca4510ce292a434ca47148621a45254873948e29244398a4290c7292c5218863149121fe5238a4510fe28f243eca45148e21f45214871948a291c4388a4890bf292c523885f149121d65238a4910ea28f2432ca3d149621945244861948a292c4308a4890f3) (ReplayFast.packedGroup 6 0x2b7a679c195032e05a40b3815302a22f1a678c4c90a1133be3d187c299db088c0194c9d8ca23272675cc9f027d33a60d78abf180216ec12d818899cf11ec23a850b069e110c2624ce588060ab2671c07701b6338609f8cdf96962a0a66ec125001d336e2bf85e499b3189466bc67d169604ea66ac2511785334e128824d178533463128680999f120c188497993c625e22dcc5b909ad328607f8ca10a353336039813e994f196c6534ccb81d2003a664c9ad0af5331e0b38ab4998b05a40ca4cc39712142c21d847717c932e614b82e098a332dc285843b1971235662888d4998329cc12e88a8997f2e245c18ad2997b1aac1384cbb996e0f6c5c18cb988ea2f9265bc4c5098611ec44a4cb58902130a659ca67118523d60e1829511ea26e44964cb18b821f7a4d1c9a3127325d449c4caf80a20982656c2c71957263c4614ca984a209ba4b9c97305f5329e32f8582994b1084651c28b058d10ce1128432929b25341a34ca18a5e266a64fcb4b0d01327606d89a51511326e4d28c9894a3016c5284c9981b604fa64bc103169907ae2d081ea992b054c0aa878899270ebc1374b6d94322db20c6c05b0319222e50c888a9923143c3094b878a3615ec5c38994991f30244e3497385fa0a3c4b94c8b9646058c014c1ad00522c8a597c477191525861a38b2f12c1323626286eb07f2110c1a74c8b88fa0d3a608c679032a191c3288c109913194423781030409321e42a879115bd0aae38a8411055524865088920990b100c1574c838c4e1552640c6b1049131fe522821698fb0f1403a8bd098f711d423d834e98f32f845f48409055931de38a8411055d31d65da82e098c329cc630834e98e70a5c16a8a73050d18c6024863098e302c41874c6f94d61c541884c6d94e61312635ca7308f612f2634c1ad157e16640b148339066202c306854e98cf15fc3cd4c6581ce318e14c82e096f703bc5bd42658d6a099244ec89d02e1318623d8b930d8a1bc402786c70749317e02583a494a301dc03985e3035927b62a988fb8e561dc2463c1351186231c51389ed11f6241c0f481e5040e054c0a881b314a13176249831898b71b3c1304c5980e6315e09f8c55929e1dca629c605105131464dc8912959f1d1c5674c4f832a09bc0b2824b00b131361e08b5698971df43e24c478c9219ea622c2af05b931063a38772987b1f9440c4c3b8c4e113c5294c31862a209a5f8c46109492f56395872d01d92aee03c82710ee6248450889e894d327044f5c9ed13d61dca4e1c2cb126324c45138ba0935726f44c7ca27126125ce146894292af196c519477b82f2086a141c77b0505232e4ba88cb02750a0e1418a808a4b19cc5e442838abe0a0c2b186ef042e1ddc3f989570a4a20a430a877d0f2e1a044e189c5142a1ef43ce8a750c022fc24abc351082e111c1ba80d7104e185434089bd138e2704513897513da23ec4b988cb131e07a40f284a5095204fc09d8c43103e004c1fb80a3075a07c44ab48ab8f161f02292ca6910590a0e141855e89331e5452542838ac60d4437786e3042e14942aa82831356225c24c8c3b01b6016c45549ab86a2105c2238c3b01b6189c4f68681118e263c4de89c7027604fc40f8c43144e25d403688fb12e607a40f284a507ee07c4051845d12af215c2bb831289330d4444b8c3b01b627b4463898f0276207c07c849904ee0de45f087151051126644b80db06a230ec4f688c7027e01d41ee813b01f20d241a5828704b626ac5b1849912ae02645ea8aba92af0f74007815b12ae0df24d5c2a70e2a003c414815b12af1e5c273894b81e600ca44bc23518390a0e36b8555042e1bbc2b1835108c20a0c44b844712ad225e2308c3b01b627b4463813b027e03f455d889713c6252c4d58c3112e227144e1867f0d021934324861f0af5255e2aa8563069208d45c282dd016a1c544148c1904c60024078428386a2016c1418c3d12ae04fc5e888c7078a27b45b88c3b05420b7261ec417088e036c6054c3b92de270433f86810c9a192430f857b135a26e44a68c3108ae11741a34c31894e12941d68419068d30b607c8b629843053c1be4c1f8c2a19ea60ecbb505b930661b78379050d30061b48371050d2ffe11a82dc962b2c5433f4bf18cda160a5f7c64717912f9e14c80e305b52f8e12e82870d8a01fc088829917c12f4e1728a5d01d201fc007825b050d276e5da86dc939b1a544ed8a0513992abe3cf8846933b26f44e08a2713da26744f58bce94ef29dc5574bcf8e361dac3838534933f27b44cf4bc583162eae10f8b8f8c160732548cb4b026d29a63f98216949720a44188605101529262fd8312928f286c4a38346948f25c4521cb130cfd1be653481e88baf105c41445cb8b96175c2c146f78df21a5c37b4a3b97ca131423a8a728ebf1d7c51d485390a6292a51ecc47147928ce5198c45148528de5d58a4290b7292c51b8a4910b6291a522ca491882292a51fca47187a290a51aca491496291c5c78a3c906720cc61d43db948e0f6c51e4259946628dc51d8259146928e651c8c311479226e5228a91147d1b7651f86dd146d0996132889a970728f451c8c19148d2d865228b61147522465198be3148d1bae5238a350dd628f2042ca3f010a28da3a6ca3d146e29244488a348a4b1d345224217948a2e0c51b41318262149460f41a98352)) (q (ReplayFast.packedGroup 6 0x1a8c2844dd197b6373e1d6845b094d373625484a507720eb46e5c45517b537262c28582979b141c5e6813c9b8f06bc55f85bb0311366e6cd89c09b8b0af41364dc380ee0f0c6064dc1847a34ba6dfc9c7091a310a6dec7a3129936ee35882e49b732c644924db7839a308a6dac1790cde087a6d9c175001d36c6334866f0b0536be28584ba9b5b21e46d5cd051a3211f467e4da98f061f9c3f18bc29b4f0d5c3e249ab93561a026d2c98f0595368e3ac8d109b4316642f24d9f90f21d326cec6210c3219342bd4d9b9776141a6ccc01d1af9365e2d38d9589b225e46094d938536085a6c8cb43091a360409d80fd1509363e12d812717d1363625284a908ae11741dc8bda9b17087c20582189b130e9c2544d87818a04ea6c2cb131749360e5ed8911046132b607e80c7051a32b409d4d81894a12a41c08453077225326bfc6bb09ed35f6003888b130225dc27b868f0f3e28643de4d7b852e10526bcc0f9027535de11a82de9aeb25c46b9cb1314c135c6310864f135d35be07d80c702752c86541846316412c5e58b84a89adb05cc12b891911b935ae2d785069ad3037467b4d67881e0ab2623c61b188d35960aa862303d1358e3c587c49ac31f9c4214d5f8366081261ec61d187935763e28c330f85356e0a8806f032d356614680cb058d18b63c0862d1039355e3c584d91aab25ec4fd4d53880e202a6a8c97116262a0a6a5c4630ca2352a6a7c3bf1a9b054c0cb4d4b8c5219f44e38b4315a935264c28a089417115422d823d14161eaa6a3c45f1851321616f8c8505c91c1638288189a8b10ac6014d438e5a1dc26a0c07718ad24b64cc892c9a7f11144184d3d88ea2eb269dc4c114760f2c44a4d3980ea142269bc051009e0e9262fccfd0f62219456b8a34809b013462f4d3580ea315a274c78f0f1a13a2699ca73097534c63a28741151d34be311861b0af534b612d83e3010234ae35882869a5301cc67040eb94d219fa072c0eb01ca003a3c3c12b04b62fa21b3c9af13f625343c3822502a60eec1b38d27924609c2692c93913e1348e221843d069e1ec41ed8875144e1d6c3b08ad70f1a173c2ed88271a431fd42c14a27887a0f6c2218adf146a173c51347618ec21d6c34e467b8cf6271c44f8d1f840a081c0d981b502d22f1a67dc865088610f44118853069d332617e826f124224fa635c1190226003a545ca690cf928be3a4855713c1289e21e8443069e1ec41f38875146a176c67d8bc89437194433e4a198b1a1362508c7390cda29d2502c71d14071d043b849f7827e04f406380d301fe2d9a4fac86b04b113b659c84ed12a5278e3b9894f02792776111803104e20e9c0d749d78dce1b6c34e49d58f421f0a4e9c0e701de003a36cc6e70db21a722e6c5d90b9a160a4e5c4c317062f924e4c9b30de1271639680d7137304fc4dac8a513de1dd24d9c441170926c6475848d16260654545813c8f77173c3dd449d8dce12724b3c32318d5235e4b388d6922b259c48a492f92ce24ba470c96711c126be4dc8cc8933326e44cc4985937226124bdc9b912f522fe4dc88be91bf26e446f49a993c627724cbc9e3132d260e4f189829223278c488492b93c624aa48cc9e31231155e5028556929328144a44347940a0d1a449ca051125269e5028a02934328144fb490f940a243a4aaca1b12a922de50d88b6800f286c003497f943627d2477ca1b11dd254e50c895292eb28644bf490392ea240a2d9c9c50b65257e4e289a09203271448046c394221b0a453ca11114d223e508888e8bff289c2ff40af944e02ba012ca2700492576517895c92a328bc4a848a3945e228a361c9d70d8525764ea86c28d2b274c34a495593961a524a9c9c90d2917fe4da85fe92a326cc2ff45b3936216ca2bdc9af0af525264d4857a916f269c2bd43ff92be0ffa45ac95d07fd0e464aa8390914f254c1c8436792a20d9a1a3c949068d02be45b80ae914722d4057402591460092447c8a70049001e447800698db0cc4223834b050621e46364d1d84c60a1a4d6c52b135930163988c0490b7217c42d47bb862a1eea24ec85f093928d642f8a349a0f217c4134cf590be20b24f6c9ed0abd2e9e18d8ba699cf339c6824ca1814e3282660c31b1981323643a8c8c9593194456445d7885e175a44bc31b112d31ae1a68c6a97c70c945f14bcb82062f2a555c46515552b0e1ad8ac2997721946834cb790ca33d251dc3231475314618e8c5097cf0c7465d44c1863a32da12cc32d0981023e0478258973f0cb45cf4a31825a28c2454c31d11511966431865885370c8414d4b7d863e2f9a1efc3df16f9297618f8a5c987f007c61f456b8b8215aa68dc48116c51dee338877a9a332f9426284770a15345e093800e9a2b18a46754d1382ee087a688c481025a2fa2687c123001d34364d582c69a1709341374bf999be2a224e8cc0f17f206524d6c6270992132c26686790c96193c2bd89ad137227444898695051e144c38382c7058a2acc17c84311a15328e20f8ca29a17093c1184d0982d6193c1034d0799f234142218ade82db05b41034cf599ea110c21e8adf14e6130a682cbe5098610f42854d0387c61312680c7f514e933fe287853499fb110c21e834e99f7199c2c14cf9898a2f941ec8ade91f307941028b9511f130162658899180a14da67bc15103d133d62628be507ae) (q (ReplayFast.packedGroup 6 0x12fa568c0d700ee311c3b987751c661a0439f87430e5219343118ad09d6f0f9c25f4eb58dea1d8c3d688549d67120443a88290fae12fa758c87509022a9c25f83db0fae1fec41445bd914a27bc3b742218b7a0882755c78d105137961a6834b001a04841518de518b60c3a752c13b027e00dc0868069117b224c45e4e1f878e31ca6d7cb49138222b613e86808f3716743cd45498dd21d7a18bc8ad1999062e2a386cf090212ec1d3818b025a0c5c2a4821f02ca0e5c06b8c730a1605d42078d67861e316c68d4c7380e604fc0ca8c59961223122a4c317025a062c24084bb0d9e3aac2a380d70c8e1d94285840f0a92346a18bc12d0316120475586cf0a8e087406b8647062e36bc3b2c0731c650c5e240812d043a308c25d83970d9e151c06b818b17ca21d4755834b07d605d424083170e7a387c5f443178c8e2a2c6a0827d8c4e15420c5c12d09023aac25d83e307961d9413e821d0316191c18b873d01d509f6539848104f91d96539848118b11b3e240811b09761b3c539876518b309f4611476587960f8c539811b09021d9413ec40f04fa0c3a3b2c11b043a062c2a483168d9f120408d85470d9e1d945f48713178a0874240811b0a922fa23b2c6cf090212ec08d83950eca387a5e2c0bd1acd1d9600680531846087c2078b8e8d9f120425d811b061e346c1ca86cf04c2014c2a4821e8a8f04b418e85471a361cf42408c73061e1dcc4f889270496111425d83a704d6088c16e4547825a12042a3831d0eca1b2c5f445478902111418e82971b5e0a64639812d0a8e2fa462c826100a62f12735c6470cfd34ce1e380731d4a09ba62cc31d088a12041ca84ba975701cc6754547976a0a6414b8c73025a0c7424083090a8e2eac1a74b99874e2e642854bab888a12ec1cb8baa8a8f1cf434e844504820b9406184bb0a163164074800f1a66111425d8be5074e142c43d854700f201cc2ae454781861cf462c80ed0c4e151c3408059138e059447581949a67012c5d5cbab184531ce096831d088a120463982971a6531ce639831d088a12041878d1b1726097412d800f1d4e1a7438888971cd53a9e11c82dc98e70c74222823705ba120411b8eb1004e31cc5c98eaf005a111414b8bb506120d3c34e87951d4d31ce18e8c73061d3ac618e844505c93abe12e831d050e1b146604ead80ea1b72755c87b17c93aa61ed887509793a9e6fc8a7317613a9649288a5027d393e73480d9083604fc09d806d1c9e2f6a751c0770a113a8603a8cea9d3f192432689ae9d3b164c2f24e9b88a22d8a74cc02f01e1345e0908d169d2f0f145ba4e959246284a749c05f15093a464cd851b0a69397e6858e5e9d1f1e044d748a7876209343d188a69d1b088c1714cf781a233da745c0cb03660792744c04f001d37ae542845d1bd53a1e03a86ee844317041104d0f8252343a732c61d0ca63992724c4851c913a1660b894d09a226ba741c02110ad3a060a88b669cff105c4184e7d8f5a1a72736ce6d105939ee0bb8cfc9cdb1fdc73641b9978206e442b4e79937e1a0273bcae30e9d39d60ba821a9ce7173c39c8ad696ab0f145aa867e9ce3273c2de88549cdf01cc5a74c8f8c2a19f406b8c8e9c272d0c7094e6d8a1612fa735c10f069d354e4138d53106139a603081010279399e4cc8a8e9ccb1f940db85fe9cc710ac06b8b5c9cc302240ba82189abb21646ae4e5f84e209bc127877e9cbb1e3c2c14e5b8f1e20c272cc7391791395e3d78a069cab01b45424e53844a0ef41384e518202393e07e8b669c9b18d43fa88269897216462549d183ca06cc0db80731aca35a44e84e4b8bb6160a68fc20702ce347a724c6711791342e1d88d0a9c8f104c0e64e458f2220c2721c4d912ee390659c84ef111523e603b8e32918f23e40da88c69c7f1e043e24e3d80ee302a715ce2b129938ee0368b669c7319fc3268c129c6f2d244e08a609c6b1fc440b4721851e1c841634e33991e19fa718c229059538be03b8cea9c5b191c10d4e2b851a2a12714c63b1061389e0818b5c9c4b25b4711c92104dd388603986ee9c3f1b2c1304b5d96ba04ea70ec14f1645386e4bd84d89c331f8c40c49b78fca17c440c46578cae25244db4e17801a0a9c0588be116c60e641304b178c2a10ac58b4e1596c601441884cdd82563372709ca851bd938461e080731819383e5ec87be9c1b086410f840b0399382e1d387c29c13249c4e34e0788de211a598c7af16622f6c3d188429c0b2db4466815896672ccc4a0477f844e08945e347338efe1ccc40e4bb381ae18a416382cb03d2207414783630d5216445d94e038a5e34bc3404cd781ae18a466b4e0182ea098a6ffcd651ad229e26fec453094937ee1f284bc9bf32edc3784df788ba129a6fac0d1150937ce14482e09be31e443e38def89120b9a6f6c4a9094a0ed41d48deb88ae2532657c0d708563032637c6d315d2219c3ab8bc9139e1ec438a8c6f195e2d8a6f4c4a50952117422b83b5047935361dd8d4c9bcf23dc4cd4de5976e04845b14d9d8cfe36743404de3976e2b726f0c2df08060c1c60084489bbf08d457b82de9aef2edc1828d769bbb2dec632800e9bb70eb422c84a68923122c248834e98c326cc5bd8c6505c20b940078bb5052e08e4630869c9bb308d41434b518f062d426eac171076237526ebc921118937561c787c29ba7) (ReplayFast.packedGroup 6 0x2eec3b987750dfa26a422a8463093e253411e81e5012a288c00c815910be15dc2c88e349353129420d894d012a26140ac85750b1e35fc28048e18c46186c47081db1782056432788cd0cfe2db44e384551689238630d86230c52189c60b88e108aa127c4a68bdb150a26bc4d4864f0cfe26f44e389c114ce227c5958bbb03be1dcc3ba80cb01361bf439d82010d4616bc28048e18c36188c3148627182e2384215841b129a2f6c4d789a90c9e19fc4e389c1113e2cac5dd82030ee61dd42d786fd0e761a8c28048e18c36188c252896b12d225c45338b951626077c470889d14f3193c33f48e1840607fc327809b14f1236e46d88e1128e34bc20d84551d4b078c583ca67160d39c620d8455168d17b635d826d008e13da2c3c5ed0b0e15ea496c70f0a3624b414a4daf8c2e15ea5e2c48d168604fc09d8dcd00c201b451ac0fb16cd17a62318c0a8bb31144605458b93ce263c163454790aa39c43db44eb81f203641ecca250ee90c5e16f8303976a275a17fc483064612f2109c74702590386240854701c210f467e8317042621d443284b5096e0bfc08d8303073e308c10f86470c16073405e8acf01d50c0e5f4830f0e7a1c4c5e28ac901d50bfe24080d705fe162c0968b9317d20c3c39e890b1a6a36bc15680991d490bfe240817706062e4c096848105fd0c0e06b8ec70bb1084e0708cfd087a105c2a3848104260c0c2858177035a00a459188f900b6053c06b813f1186299c0ef81b11d9d0c0e109831701c2151c240830306460ca42598eb901ae162c62f875d14690c0e18b80e119fa151c18180d7060612041ec84c3072e3b12181c481023623e41ca839705ff2fa41878c230e262f12109c31701c233f410985810afe0bfc1948ce70bd21baa17fc0e119fa0c5c10984eb0afe160421e854705fe3af433483029d7b17a42f38eb915190c0e240850b02ee0c0c65a44eb8afe1604240866b0fea2be43d885e91d7a32ea17fc31701c2151c1098cfd05fe04b427542ff8afe038467e8481073e0e5465a82ff1b62087a275c48117d20c8c76b86110c16087c27588529daf0874611866b09d73ae40bb4213862e03842218cfd087a105c2a3848109d60e5c0c18177073e0e8c2c185930b2a23e41ec80d71d72333417388c3131e1d9c55c8ec304260c62761c2ad051202d405f82c70e5e14fa47cc4810ecb0ca426144eb81c233f421e848109d6038421e84810eca087c10d812103991d960708cfd07b20c5c2a380d70c8e1d9432388f90b99177602d8abe862f198c18b44eb82360ca461184c3039a0e5405e830e87d71e3c3ef43178a8e038467e887b07b2120418b8165072e060c0bb84c3159a0ca434680d700e6333446288a516122b8c4f78195078e17742e9850709d604b42a9821d0e5e183c3b7873d0a9d0f6619184e281c30f6433180e1062f1204761418793fe196472340e183160f64240887b097e0c8c18b839701c20024005866318220fac0c3834b0b02073476ac12d043930460bc81a303032b3434640e187b2198c1ec848110f612fc1cb818b06460c5c1948547030200340908b8b043a142c05e8073030e16ec346863b0e5e326460888a5063227bc0704181872e003c0938175030208741f58acd06960dbc0e6861110553b4e331821e9d9f345c6114c738242003a2ecc12d18450f662a3818b06460ca418b8c730902176425f850b01ae0f6430a8627025a20b4209821d0c8e23e42a84ec99d821a5275ec9cf0d9a0c0e181821e87b3151c0c5832306520c5c63984810bb212fc1e683d90a16035c0968db51d9e191c10f821d171605d40cf819b0826103c0e4800f0d9a160c45c8ec91d7a137c2a8826101e61a5c12280329d9f151c0c583230652035c47c867d13822cac3ba8ad18e5e15422ecc54703160ca4191831718e6035c2408865097204b4767821d0c8e36c447c85d91da62a2c33e873f0e8626f44e389c115a2299c2468b2b035e04fc09d8ec1029e017c0358a8f03c2028c5424ed391f209f2767cec702ee06c47678c570ee6350402d806b13ce27a44f78a6710b22c4c45c861b0c463b4c0ef841f086219fc74f894d0f460ec43e14ed3829e06bc2e6867f039219341a7835117813b4631386809d9f3b2461d85509d931d0c39f80771d9204fc54788a513de3b02766c90313e13b2e059802d001d3b2603b88f919d6188c74f4ad180b604fc5a488a5138227bc3ba872f15a21542763c1b1025a087c3238db111f217640d68b2300b602340a7813f18ae02f446188c5114a3af4533892113de092c0ef8775057609b2639c0d70b170f1c0398ccd1a6633ac3b28c73118a16ac2f6838d0086246c584858b032d3b1624087650c8e3b0e096821e9823092c06b8d32862f062c608824b06460ca424088751d6e01cc2a380d7097e0e9c18b4eb981ae01cc6668b49114a27044f78ebf1d763b047618a8f1d3e3ae2761c74318ad3b0639487749d7f188c3404eb981ae1d92759c66304393ac6331868c98233ac424088751d6e062c19483230a8e3acc75c83a707b61f5c3fb841108263af406b8077199a2314452892113de09bc608876f0e5e38a275ec73d025a0c6275dc73f0e3a1dba5efc38d00862f7a5dec195128a0e340218bbc982333345a489c1118a2b8c5848077182206542848e330bda161c1c680430b56246a75cc48110ea))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc2418a67131e2cd44908ae31382040c12888db13a22e64057cea3083e1dfc15d89ad015d1e6e56f834f193a11d21bcc829105a0de435a879a9b531bec10b4d258e6e10dc573418983620622658c1af035a02c40168e8899231e0c3e24ae7913220646d4881c941f283c33f4a6589961422398c7310e3e1a520c4c7e11921012e1f384c5164606bc0258ed9073606241ba8cb091b3107c0f2480f87ce130a134ca6715cd099e0f28eef03d1063607d80c9026d0466081813c81cb03643178c1703c9033e234894c812b0cd44368a4080e301dc2b18a651d720254133826900ee019c038818d01ca0ccc40789e713e227944c78b01115e28b408c886510d61cb41d883bd019e29fa08cc74711b204641de88db05ee0be42338bdb16ce026c77b8a7e82331d1c46c88751de61cb408c82c305ee0be41a983ef01362f1a08cc8db0c523b82072c18d14ca01dc04a826700b603940a680f91a4a24ec08c886b08de047208cc18d04ce349402d807900ee0254072814d01f23ae43b989f1115e0be449d8381074e04640338071077a236c77c4d25874e016c03c807704ce025475c8a65031a03940a6811904d2019c038874710ca21ac53f83b1077a1cac77c87751a4a033a08cc0f908a224ec3a38adf08fe046277cc4bb088a3ba644489c11dcf2cac634ce350ee903960c68a651d7201e403b809504ce09a402d83a701ca12ec77c80ed01d2038c634800f09763ba4773834b0976114439588650e8e126c3b9817513e22afc457837705ee0a2416e4ef99d7201dc7754ef78e5e0b12779c87510d61cb43a388d9058a0b2c1a988da81cb030c20b8edf1de6203c4f3898f05961cbc39680e502f633f2779cef31129063675c807900ee025402d83a706523bac0c68d7f0902038c5d784bb17823b7a0c6c3a700b601e403b80951d723bac194818d097622547798ef5823e0532779c0e901c63b7c0bd800e831b0e9c02d807900ee025403880671d722994775832908a2120c23d84750ca20d3c1a88d23029a030c0768627143626f44e389c114ce227c59587750e5621d41d88c1703c206341014d23955a045c69148d987020e1c46c4e738ee618a42274119823a31ac08c8d2382b6371a513ca271a461d6c73983149de30c544184e7b897e39ec10f4c6986920e6c63448d991b2211c17b80a50ca20422067c8db05860b1421080cf178d3b861ac835310393b6e3118c1294cb0e9c03b80951dc23b6c75c8eeb14c93bbe1ab8c169dc3299475c807900ee0254133805b074e3b84776c3331dd73b944074109800e22ec0844ee995be1d1c53488889dcf1dd4772c9ef1dc72c4c444480f901e1dd2581cb030ee93b8655f84c509863b7c1b984510802053456f834f01f211ec3a3893b85fa24ec3b94edf957e06b42cc8373005a058a76ec32919cd3b6e19984c508823b6626284c308023b5e1cd834e9d9f225425d4ec78d8e1ee2762c4c5097e126c1944095812a3ae275ec00f039605d275cc0770ac116467668774830321cc0c041bd8c5e1cac3ba8535022b257c4f7409f8cd6124410e409580ee02543138a7e812b29bc038806707520ed404f81bd036216441e1826704d201dc03c805b074e045404a841b093e253454280991d7203a400781751cc219a44704eb980e2019c54280a300ee016c6bf82f5163225026bfc31f16d102566bf81e9029e2dbc0d785db0d02160c4de89c70bd62d0c25283f7129a0c4c04a80ab177229fa6bfc1bd018602745428007129a22ec1fb8d7f094a0c7c4b48b3502120bd208ac1bd085604544d5c0df14fd04564d582c0813f29941e1806700e2027c2158a6f03ca078c0658019150a1a044e389c116862cac6f687750e5a217a04fca650b220ed41e183a904ce01dc033807100f2016c04f831f022a106c4a68bdb012a26145428eb911fe2cac3b987750dfa1d143d7872714fd3ae653f80cd03c205642ba858f0d0227045958bbb0ee61d145264115822a07940f180190d02271c4e08b43165612943ba846110be38d63958a7e822b23fc5338b2b12d61dcc3ba84a50dfa1d142298a7f17b61c9c3d7409f813e38d408a814d018639c653781e49c6b35fc665c0e31995027e1d3841b093e25345428099013e05d40078e2b81d235fe08e814c813f2afc0a78681137a271c53388af03c2030c04d809f05ea2da23e9c82d0fa620ba5e0c1750412003c074814c9773299c54b81e90a6213240ac4baf82362da461180e301d236ca538c11d0439299603b856291c32afc0d685990b9e160a46dc28b1c55164603c807100ce0ea41e183b50b21203e3978a7e837b0fec0548bc682e3118c328867d137a271c4dd8a97113e2d0c51684a507e2253411e88df150a288c04e80a3037a02ac103853502e216c442388430dfa203c3f7489d903224d451445918b2215543138b450aaa189c44e8a9714ce15543138c17074e0634470801914ca236a470cbaf10cd236e60b81e50836127c4a688df012a2a140ac85750b1e05c429880a703fd227646d8627182e22722c8cc1711c2164446d889d913a127c5384b45937a1a0244ecc171d4a106c4a68a85113a26a64e38680913b240c44f81e1013608140ff864b0c9e227246dcc170aea236c0b88e710d0225344de89c7150a299c44f81e11772078a2c8c8e1182e1a044de89c71382299c5808b431656) (ReplayFast.packedGroup 6 0x2cac5dd88590a02141c03087751116001c3518977140228645c84d5180ee046469dc8c519b32b8c2834b3996f22bac3c88315109a173c3ef49518e5238c2156c6650d1904463b186f51d6a1fb434d87f717d20c4408882ac8fdb1b2c37a40a18142008400e81e903be186c0da8e848143305c05086230c363652050c1e503c6055426c897716da222c59c895301421fb44a8489d8ca21d9a210c7e7084222746524245801609144a5449999fa1262662cdb1042a057c5914cb98c4a1cdc29b4c9d99660792644c0d9085e302a63bc3c1095131be1e284a6984f2c6c6144c1b88be389a5f5cd591946070a5dcc2231b492b966f3851a95472b9440c4a35885612924bfc3b5084e128a438c43f1971219e4bf8a0082e3158c0578555146a21c4433862508c6194433e89c7091a227c5a189ad094e12941d483b5078210745ed836f03562b1c02f8170946b02bc1e18a3510c2118c6a884a6946b02bc1e18555146a2a8c0fe84a712e22c4c6684aa38aaa2a8c4e38cd096cb10a44a64aa38aaa02bc2468b43135a04ec09e8c2917d6032402f845b08aa10a45e34a358aaa1894057867d138e12345a18c2917d6116c22a8429129a2f6c4d6836f158e04ec02f89d181922a124d6c06b01aa04fa4cdc073023124b664f8a8891b30ebc66248d799be04ea057c0af0ab5033e23680ce86df03fc51a40af815e0dbc32885630aaa03643138077184d23360f281e106ba215a0c8c0d90c4e309a057c36f0ca2155431385630cfa27045dd86ef032202bc036867b899a14220c8c5550ac6036433d836f0ca203ec66c40af8aaa158c31380d9015e19ec1b786510cfa26f45338a970dde271c24688c7042e1bec297899b032207940f0843510ae15dc264851b0a6106462b1855501b2189c1b786510cf619f44e3848d0dde231c29780af137a2a5c54082170df626fc42c81b7119a1cc43cf87bd10261e0c0c8813e919b06dc2978e90918f03fc3e0c061026d1e6e1bb81628cf72a041b78651015e158c2aa80d90c4e19f44de89bf14ce21643cd84170cf607a41b28da68f37158c2aa862701b20dbc328867d137a299c19d80af07c621e410b89c7091a1bbc37d87c1118e16c44e08bbb097a259c228879b06a223343cf87a10f4608f44c3869509962932466c9bf10b226ec51687bd10861f844d648c7888a12f444b896708ea0d3a3e0c55501b22a22376c6010c7d02b6056892c8c6f235c29781b303ca078421881588b6306d446c436f815e158c2aa80d90c4e231c2ad836f06760cac37688c3118a2d24533892115c6270433c8b810c963a8c2648b6511990dbe2ad85630aaa03641b78a8100ee04fc2ad856306de2a0403b88c7015e155431388c3118a2d24533892115c62704284867917021324323864b0af6235c466848318dd0dbe2ad85630aaa0364471836f00ee04fa1b7c8e310da1d5446380af0ac6155406c8627042e18dc33c89bf10b216c43f989ad0f821e741b78854935b26f4533855501b21df441484170cf61e961b281e88b63155431385630c6e19e44df8859138e227c4de8a97015e0f8c471886d0ab6231c06c87c30f8a1e0c33d8417102612f417f853708a2040c1038205026e00e42d88bf68c6f085c37d88e3118e02bc2b1855501b2189c323864b0c9e26b434089bf10b238fc55187c30f8a26bc3c18a8f0cf61e942118636935b21b41b78a4491c715543138c9e919b132403b80d904e209bc61f824f17ee0782463c5550c4e1a041d3886d015e158c2aa80d90c4e26f44e38a67091a1bb44638483097a105c0f483570cf5231e54485628ddb2a24195467b937a299c2aa80d903ca06dc0d981e90ab619ec03b8da9032119ee4e08bbb138e123409b850901fe132460d419181b201b4030888b112623344ca851b177102be2b1855501b2189c05783a7032219444368681138e123451e84c306df2a2424141f383c207bc0c941918ac6155406c86270322269451e419186de02bc2b1855501b2189c0f9805d032201a433c89bd14ce07a40f08353182e0ecc540436f815e0e9c2b1855501b2189c1e3807310fe1314261841708a20dbc64d8be686df01cc08188c6815f02bc0f9c563031b155406c862719d502be2b180af1c4103965da8b62815f158c2aa80d90c4e01d40728197032a356c057815302d2059c20b8c1703ca23fc5338b49137a04dc0fc867881cb01d406c862711c6239c5848a67169226fc0c681370cf22e0407f81f30c962ad40f040af8ac601d42aa80d90c4e065c0ca8d5b02a605a40b38c17015e21e434089bd138e299c246867b03c902be2b18075032e054c6ad819502d2059c60b85550c4e02bc072832b02062d3a072cbe5098a0f6c23c847502321bb464440af8ac601d40ca816702d2065c0a98d5b0aaa189c057836f0d0226f44e38a67091a039433dc18d084633ca057c56300ea065c0a98d5b032a05a40b38c170aaa0364313833b066a0cac51e810311b6230c46088c5169234cc533898f166a248457189c104a22744057827086df01d40ca8167032e054c0aa8d5b0c4e2f942628451135a0dbc3288a830cf627044df810301f62eec42c8d3b16ce3a8c4fc84cb1ac50dbe56f848306d70dac1b782dd05ca20a405a8c76935b0e4c03a819702a6356c0ca816902ce305c06c86270f360d2c1eb813f19c6230c46088c51692)) (q (ReplayFast.packedGroup 6 0x1a52756c7a307061f0a749c9f10ee53a464f78c409d1325bc5958c40930318ec43d8d3e91cb05540a988e492ab25142838955130213da5d1c4cf0e8e040c5d14e85873a3b1a73cc771129f253c09c4e658ee2045429b4e319d9a07a2329c1b70ca60812713c7471c4319440754a6994361d1c5344e198eea1c9c6984b97878a01d45cb47998f6e217235ac6b50f31380e02c800e88930b7c17282970891374e20b8d8891671a6434d86f480f7222c459807a9a4f1b7418d8bb505be08d413b84890621348622a845b17b5333e18d8b5510e20d3c5c983d1050d31865958b3d950a18763b987750e4a34c228cc2d306221b1415844719602155407f836f0a32304c30e8470964328a456bcb2b0ee12b2e3d88af917921c4456b4519912614bc4ca85190af52b1e34a89d98e861dca28cc5191cc9245611989150d2926ce11f800e92d3254c4a1890d1bcd250638c8528921322045f346ff936a04f236cc0d90aa513c618e83e3046a31ec25d44cf81b202142a9446f9a4e239a0e9c32d136506ae21184351299021606880d7018a036406184f1010a06ac20b81d3063621c46ee8b55069e00d41bf8a851596075620d84271299074e0d581d303ba133c2378b3d179506ae26781ab020611bc22f84a512d225c45ca8b13040a075433e446f820603642aa80d7010a13c426780c3065a11141708289196e1d1c23782fb128224245898c61040906ae06c80d7010a13c4061831b158e1b6439e8085099e03642aa80d101ae03140d580ff113a1d7c44584630d3e2764252896912de28b459588450ee21bfc39d41ab9642118c252897112122c4c0d58c6183aa286a590c6d909e2035c042831b018621c45aa834f1726133c3b1875d0472318466782871d5a0f4236cc0c301ae13c404280d906362d5456586d9164212225aac235088e0b9236cc0d90aaa030c06b84f1010a2b2c18d8871099e1bc41a780f917260c4414c8bb518c2333c36c83d316aa0f4236cc2870dba1b6411b82390562003c3638d36999f133c5a64c6180b62d32565c31b158f11146304085899e036404285550e4a27263148afe810b036406280d10aaa133c04286290cfa271c24689c91a622a14734855093932f342aa408581b215542678629010a2a2a238c7191c31073e38c876a810b13c406b831b01b2133c314867d138e227c4de8b0101a20314061873d15962b1c24189c901f226cc05088a9010a29cc1a786b708e21ed44b18d3712aa377420b870481430c6c12d8b93112a3772042c0c3063626cc39e8483139203e4314867d13822eec4e388eb137a299c4dd8ccf11520a645da8a73069e1a741bf8239050e30d402d808516e21b9c28485071a9e073c35d85af008a0282238c48319820974454834f06fe1ed41d281650402081c1fb847093930c6c4e44ac78c5219f44e38b43137a2c04533842f15aa12a422d8455158e2f6c6908357036e078a563c6290cfa271c246836f158e2d9a382c6fd0e09348650f8bdb06b23b8440b86fd0fe12b2e06c855501a2031439f87430d2a14bc07f80d9099e18a433e89c7091a2b1e563813c860f08dc143830705bd2b1e030855089e3133c06c855501a2035c06284f1159618a45e6867d138e2704246892716562b1c6d38dd31a42222c297890d1ac61cfc3a186949ac715546d38d6309060c7409e80f917d2092c6f3c26f04da0d541194dd39a623a4c08c4da78e4a1dd259cc86b09060c7425e8417112a1ec442a87df0fc21df440b4ac78c5219f44e38b43085e2b54254845b08aa0ed44a68bdb150a0dbc56349a58d821ce43368a1117921fdc56f848307b62de459c8615134a266a565c0d90aaa133c06880c51596154407587430e7e01dc5a680ff1b4d36a61da84a8959703642a880d9099e034406b80c500ee2b2c07f8b4c9597155403b80eb1116224c4ec89e10cfe271c4e0848d165604643ba86fd15961cea6d3c52f0d2a369633f89c116562eec6e987749ac701dc2a844f181b2133c2784d2181fe2b1e02f8ac6979b18a45454bc7887e0d3a50cc4a512f327ac4b7489d82061d9a360c445062a34fc416878f1a4113c639e80eb0aa9133e06c80d101ae03143278651099e1cf444e876102061a7c278855100ee354409e81331182231459a892105fa09b4137838108ca0d54119891117b513c632887610dd2155444e873d0c9e1dcc4f889ef091a2c4c7348e02899f036406b85510ca2193c325855501a20314278807700c2222c003852f13b226042bd8d2f0d02270459589791432155434089c117762cac28087750ee6133c37e873b1ac610bc5e344f181b215442aa80d1018a2f342788da71b4904ce36080470265369e328864f0c96191c06880d7018a1854311862903aa34bc609885f0a5e0dbc5bc8045027a23045ca81ff08a22f244e787b10fee0d3a6d2c64f0d022d3c4e080ff1656001c4c0897989ee1aec3b944f18ca2193c325855509e2188c6d28681169e14244e089bf06de16345958859140e2e42278cc1306de04f44628ae310b213c428446a7882e3772278cc13135e25e45b38a0909b213c43538a4e9ac719444fa4bcd81b203442a8864f0c962f343118d629b4b2b8c73c4bcd98260dbc5e64d639b361a025e3c681137a271c533848d16861294254845b08aa07f40fa813d03c601841ab8bc69433155434089c1137e) (ReplayFast.packedGroup 6 0x36cc1bb815f09fa160c2a781c7060208720dec07502f201dc1ee805b037a06bc6d9815f0a46160a0dec50f00ea05d403b83dd025a198c02d85e114660674291851d0c1a183c301800f043a08ec345855f061a0c6c143825d05621ab44138d77018606f2186c05b14a61cbc06d89e7152e14cc263894a86030c341808286900f016c03b807507ba02646d985c902ea003c11d84fd033a175451985e1069604b43318f0d06fa105c2a7876712161a142a988070192184c0d8873d0eb21dcc4f3855314ce18bc0f24f0d8d5a1da26d9c1af035a056c6d94f058cc63c141bd868b10553c161ee812d157e05d4007823b06fa1e543af84fd0a9d399e1d68df69c7736340698b669b1b04ec09f80371c7534a63a1873f085634a4340867f0c463a7c41e8a8f094a2c3c7604d298e861cfc4e389c116862cac6c68ec10f5d0b164e389c1091a2cac75d89d91d822a3c06b82c499c3227c24680ff027a00e410342c59a520b1409d813f034a00dc07d892b80d62a12162ce0f08c6338454189bd138e27044c7848d16862cac09d8dcf094a3aec07d8419084a2f6c11e892b06de0a5400a82c50e522b1a694c6511c1e34a433f8e67138e118c5a18c6e8adb02bc2b645ef8bde17ec0f04e31846a08e463d8e309e0304ec09f806906dd3bfe03a89b89ccf399c5308a83064632da733c9c7091a04ec07f80fb034a04fc034852f13822cac3ba872d0e3a1ca434a83230ee61d0c65b4e4b8e5a26d226acca10a36135473347998b02199c3cc4e318ebe1bc2696c6230c3628ea693c6950f4608f2678c009001a03c2674c89713ad323e314867c97671cb421b8bb30e8a1dc22e7c5cf1c952cde67e882883d707ac2c14a9195be12ac37cc7911051013e02a804f0a9d06960d28e0f1522203408186f907c62a244618a67131e2a5c59b855506761bbc65b84c3086e18bc39b8adf059607a429b8bfd06a2007c2c78ba78462235646a8158966f06940818e0f0df22a2445289ef1522294c2a94a91834a040c70786f9015e2a245a488a5138227bc53c8ebf1476192c30d867c947726bc3ba8729113b34c43b947538c322cda37cc13b1692270412c880d14c22192278c6cb04c506961f18323034a130451d86f900b62dc414c889d13ea34b42788323112a12b43148b9314360c3c4e380f90ea5227637c808b00b60f8c0d284c108e228ec6478895095a11145d3888514c222745484c8f8df206945b88299064613c237cca3b07c60694260847106462ffc37c8519172609dc44a830509751be60d283e3098228ec19189f51a5a1f6c4eb81af176a053c37c84f189e20b7237cc4170c521be450d4bff951a0f8c260832317fe12ec2788305050d2ffe1918895088a2e4c442828704720b643b18d2694770f8c0d284c108e20c8c7188a3b17fe159451d83e3034a130423883231c622ffc2ef81af029e21ec395862f191e12ec20b889503d22e4c47f828716560b4c3b5873d0621323e1f184c118f612b436ec8970db92ffe1f184c110f60c8c28c80a117261cac44a8cf109e20c1618282dc8a330c8c1f18287046a08e42788c7b0a3128ee1f181a509820c8c5b88299147612ec44a8b931e0128ee5b88299064631ec2568bfe8a0719ec5424471815e21ba0d2c50306460f8c51d84c3191e21ec238898f13ce069266bc34906e633a251dcc8f08e2263c4f38cd71476069443d4cd787c60c8c63d847b19fa0dcc1b8872d19ae3c1412d8dc69c6322042f084c50986012c1b98c7a991f11c44c789e7126e2c4c6474d2d90ea339a647c323034a2a0c65d447186460f8c2388483196e12ec261872d082e20341658f0504460a1c3148b9304b6371c3ba814f1c612f6653381e888e30c8c1f18bd90976130c20b8c8f110221ec39682cb058e088c1448cd71726096c7828dc7029e26e43ba801513ce27c44f28a671602123451681e903be18b409d862f014607c407c847116c61cf475c4cd787c63c141434c8f86460f8c5ec84c30976105c3288c8f110a3c4467e8b93050e088c160828919be35e41874c8f8646130c25d841710ea1cb4163828919ae03e45b18c799216275a5ecc32307c611ec63d8f0d0e521cbc396871d19fa339c43d88750ca23c445ec800d04b634b41438c1906ee06bc55f85bb009e0c543af882f17c21c5463c4bd98ca23c442288dc706f6056c007809917b2337c09d80ff0aa201b45428eff01d52f66328813f191e23045a4882f145a27043f08a1b1086186c3118bd89e23016c7194f0d86463c34673887b1e1f1944521c775148627ba786c47b06460f8c21b82cb044626e402d828704b6371c0a7877513ce299c785c1e91e1318a4783c62f0aa53c1602d89b89e07088c1434f01824a0c3a77fc743151d3bf639f8a8e99e33144437831d09760e9c1f1850b00ee0a5c3ba89f1091a249c09c826f01f2092c1874ce3936a04e232ac0770ab1194e5ac8c288a0702bc2af42058ab6338c2af416d8ca605b46788655040a081c0d985af0a0505b632980050e0219540b64d0390de0cec6814efb929a1c064cc89af0c56132429b85310e02146a707cba317f2157a116c22d06c6383a77cc3b7084a1282678ccf1135d3bde3178737103134963178d249de718bc0f44eef88620b2a766c58d0f792fe62678bf892b3266c1e089589d8f1cac29a4eb98f4219544234eb58e4e))) (q (q (ReplayFast.packedGroup 6 0x11e442a46458d96155442f86450fbe0f6c45987f7087a11e475588550d8a1a72365c85f0f621ce467e8ef08c8b217c1f287df0e72275c18a862a8c071ce42aa885f0d96180c3ef87930ba2275c3fb86450c56191c4148b17087d1e4e2d280790e22129c254845107de105c3c98bc90c8e19c433f845f138e270447589271776065c138826f06c22ef23c9c73d0ee627bc5898ba51061180e36585550e72169442f85b50c0601e438884a7095211441f78bc90e7a2aec3b980eb06b627c44758927032a09bc0fd8bde8e2301e44b6896f161224845718b2b032a09c413787730eea010c35286fd12a9191639c885f0fee2b0457c86450802129c4158d8512e1180e42f860313ae11443f9862b1052185420b8b1c8d971ce442f83a707821f7c30189d708a21fcc31588290c2a105c5a3462b8fe6209a301c85f0b6a1ce45e48af90e22275a2a2c5810afe179a205c7f519e90c3657a867e86031b2c143422d846a0d241a58441065a0a1c36582b104c61a640068c44837b06f403a807700c201b402d830d060206c420583e3165e201c40881c9069e0dfc0bb81ad157e17840a7855301b208b4395862f0eea279c53381e7082e1e4a116c5eb10f619645cf84bf0e8e1cbc20b877313ce27a4533898f10b2079c16382cb0c560a3c46d83550459102e180830d037a198c03a806100da016c20583190abe1514566887710220724308834f02ee06b4301868b0e8e214a408c3191466160c0d781ad02ba05dc75e87bf838a0d3a2a2c3010abe06c421785530e56036431784e58b220792205c55f00ea0c0403b83d1069e0724519841308160fa41d381bd03620c34331806100da016c272894b0a8a27fc42e81a710c61e740a7842f095225ac4b6896f14ce216459581e30f7e20443ba44e580ea01dc18083d1069e104c20583a7037a0c34331806100da03e407e821f150a13943a382f31a6227fc253886312de1c945824301837a198c03a807700c201b42af8301074e0f8c1f48a250a8a03e410e845109221e6674484a68a8b01d403b83e907c60e9c0de866300c201b44a58545169225bc254842f10c63042180c79900ea016c18081ae8f3306f42af830d0cc601d4030806d0b9217845198a2502ee068c1a78a3f043a03e43cc88cd14ee1d1c3b989e7131e2c0434589128a1f143c28e80d90c5e3b1a489c1bd00ee01840368553173e0364317872b086e3564602881d05962a141b18913046129de406880313fd1e664a5880310ba1b1c3cc494b88c2252a51fc66308a21244597840d0e8e1dcc4f8848d16862b542528ddb159a109c3098e4f0a39289610d821908a2124459780f912971d1c3b989f1091a2d0c09d84a51bb6031453b44f189e20a1a403c86f07c62cbc2a6c33b098515162a9854381b204ea180c05b00ea0c640de866300c201b42a1855f159a21dc2a980d90a8a1a3443d88630e8e1dcc18089f1075a0ee42468e4f1b21151603a866310ee06f4030806d033a086c2488b2f0e8e180a2a1c0750cc6150c0ce821b0432114459780f9085e1b645ae454380b601d418c814f061a06f403b81ad02ee0d3c2a185830cc6154c2af862f01b2153410e80f90a8a201c3028689139e1d1c51289ec900f154c2af872b0c5e184c3f0840710061d1c4f689e7160220642178793886e0cb425d454d965e252c2178bd912d5150e331815d1a1e08742af84910e8e1532186c66300ea016c39e830d06321e4c2a18a330b0606b40d7815d02ee05d4687834f001e071410e854d93da2c3c4a5454380b601d418687930e7a06f4331806100da150c0e4834f02ee06b42f0855301b215342af821f0ee62cbc4f8842f1b21150e33185430a9a08622a1c57f00b601d4186879302ee0d3c2a181af02c6154c03b807500b606bc018817502ee06f43628263050e1de439e86630e561dbc4f88b43100e252e2288ad508ed150e342807502ee0d3c331894b0a86184a4a5c663081a201e2a6821c8f27016c03a830d0632198c566880702ee0d3c43b8793119b21ec1fc4877947e21cc346480780ea183c02d830d035a17843c9c55f0e7a06f4030806d0c05183e3318b2f0a9a087a301c77313e212345a18ddb0aa603646c88533884e393a18cc1790b9206b2186c07700ea0f441a7854d0cc601d46c581a3033606f403a807707c61cf4331805b034e0c341f183a70e7a0c62272c3a70cc60c3418cc42f095225bc59589ec861b0e9c608830190c621dc23082798ee62c3c25341bd8cc601d403b805b025a06f45db8db5043e08740bb8175069e2e2c20781c9001e28cc2c1815d035e0e9c1f182790e7a1d643af84e50ee627c45a1898d159a1e4c2d1427996c609e418c41bd825a198c03a807700b60f740de8abf0432087c0d6814f06e606c422884810b9228cc30786070c22071c78285530c5e10bc75241bd80ea04b4331817902ea06f427e854f0e7a1d645628663025a01d402d807702f205d40de830d07ba14cc007823b060213f42a980d90bc2153c3ac8a33043a18440d8868b0d0a1d7c0ce806100da299c54b8b010c0631443568827100e1cac317842f0c5a2332301c0d901e61cbc01984c70d6614dc31788268a6701d402d80770cc605e40ba81bd061a28cc1ee812d00c201b404c81c7000e087445d8451090204341808e6304690c0627e83010a9d0c361ee812d035e) (ReplayFast.packedGroup 6 0x38a402a8451009a180c25383150b0625b473b85a28197015442f80cb0fbe2b8441440cb80ae2a9c026885f1c9a209c2e985cf0c060c5202bc055009a217c3f9862b1052393418a863b0e722b843ef85cb0c06173a02ac85f00ae021402a8107154d015642f8057010a1f7c0658891009a154c1d385550c060c5473f8054820f1fcc3ad885481bb0a6407382de8197217c02b80850fbe0e9c3fb8af90c8e1fdc026885f1052209c21f8b170c75021642f8739062a18ac7268831104e1fdc24740578f9e013442f805702261fd42e985cb0b9e180c778405790be04bc3158417009a155468387f50ba6173c0288055895225bc4b88b2b16261dcc33f873d17dd01461e089d6809b217c365804d0fe618ac414843d19fa0f6c23f812f0fbd0136365885f047e021467e847f025e209c3fa85cf10be1b2c042843d154e08fc67e847f13ae04bc41387f50ba6111420b8079009a01445a489351776142426387670aaa01546218ec30652041a028c55501c211144eb8aa700f2174c67e847f06fe10f41ed841711fe032c0b2816b074a1fb434f80551aca01440a88d6903be186c0da836680a335940b3816b00f2015c1bf8051182e24940f289910c36365428440cb90be10f467e844507b611fc55389d70196270448388e711fe01e40c9815502a201542aa80e1088a275c55380790ba6015c42f8cfd08fe04bc1bf843d082e037419481110d3e1abc0e8897709b214244c5898f1d8606120e8cb6d0b62186c720809919ca06163b38107823e2d8a06ec55500f2015c09f88c3118a263c57189510a121d9c26c8bc912ee191c5b68679036a186c10080fb1c81032e03c85071326123402a8c430ec901461bf816502d6059c1d28c17049609bc0c781df14fa078a026c85f0d96021421e83db154e275c03c8cfd08fe08fc09784450aaa0dfc20b8057009a01440008003044e03740a881f311fe239c6b48d6503be064c30d831312360a2c2d782c10a0e264449b405180a22d2402a810680a301e42aa847f11fe270402886790c8e2f2436286f50d3e01546b281e5036217dc538813f118a2b8c2838d970a11015606b8a7e80a3151423f80510d3a1b14292405191ce01e423f837f0d3e1a5c02a81b103a2064c0b283a504be014461140558c36188c2aa807900ae06144cc897b09b214244c589931312263c15b8a850196356438e805511b6145c45142b7891a39a453f41858c36188c2aa80791a6206143b789e713d2263c5718d590a0e390c28441858aaa34c430d862300f21c745478251030a13642848ae313d21dca0c2c5550e3a01e44bb84ed0a0e264c246892704da0af4083cc4314fd015607c8099039a19cc10e404d90be275c2aa8aa700f2015c41387e106fe0134311861b056e015434f8185020e253414581b508ca22d20c2c5551776244c28385090e3a1364276897680ab15541bf8079056e015c34e87ed0d8a0e945e481650b7606143238035182e0ae45a480548573241c083820308ca2532083c90711ce186c31189af02d6193c0c981d10402041c0828a84856f015c11380dd02a207cc47f88e703be064c0da816b1b8107ce49a892312a20b2c160826d0e3a0a2c66a404d93ae2a9c03c805706fe013411380dd02a235a447e88ff14ce223c49a89bd09a61344160867917020a2c325836680af0894237404d90be275c553855500ae01343f0882680af01e41bf869d0fda1b141d28bc902ca16ec0c28647006a19e460b82b8809b2a9c4eb807910be01345e486470cf2271c2468055823229fa026c6970d3e01e42aa837f0e7a07cc2f3858500ae0e940b28185006a013469b8055182e236c15d82b705da23fc4e081e503c619e4065864b15690bb62aa8bbb12261c744aa42bb9702193c15cc9c7113e080c176820080af1a5c34f80790aaa0dfc125825f00a2015c01a804d182e236c15b8b81137a271c4e08a67124e244c6e281e4856f00d415c846505760d9c17c864b166507ce1bf85a50b6e16ec1d2824b04be014401a804d11b60ae423282bb129a0adc17c8a8504de24f40658a6704cd04be18a88230b6a2be2042c23f0d96217c0f9808507b6393441888290d62173c2c983150b6e16d425f848509062b7c427837d025e14ea1d7c24d075e2cfc46c42ed85da0aea15bc91f123a24944908a67166a23a44f482f91a9a1dbc15b8d6911b50aee232810503fa1dfc33c8e0904d90ae601a854f020a0ae43b789f111d6249c4578d4d04da0bdc11388da857300d415d88fd127e26fc17b8679056e0ae43258dfe857700d458489211a9a313c136822705761dfc15a82bd182e099c48083fe8a9f0bf4664893d127e2cd4533892113ca09b43b7822705760af4133423f8c8a2a9a042c69d010a1b6a0f9c7f708f2044e415885d15f1021634e86b70d96155442f8aa70fba1b1436488770fea174c2e78079129615f42d285b51c922f24228848315be153c41886150a7603e408980851012269446188c5114a35443258a671612248457189ef03e614240a7858f06fa304c11f8223130617b211fcb9b0ede1c0c35187ae82270ccc0898c6b01da08fc642454f944a14ee2a7853b10612896512812f825e0582512c37d048e04be004800b025e29fa4a5c85f1de1244e2aa8b2b17761dbc2848e1b1a6111be1dd846f1a9921de53a882b10bb16d418a47938fee)) (q (ReplayFast.packedGroup 6 0x344c16c43079dd2111a16cc491069e101410e409f813e158a16ac87f1985098e0ad8abe813f03a46bf800b02fa06bc0d68db302ba05e40bb834f013e160a0f5c1e903c602740e1409f83923ba4772809e82fb173c774888913822cac04f86070c221f4a04fc7730e8e047442f87f515d6027a0bdce351675014e64082de80132a042b0839f020e098c183845f0012038c00783e9154a0cbc1c383a102c6014c0bd817d1a560a1c1a782d505b2275c400876107321c5c56a84a50a42217c24e81eb0bad058e55f81ad0bb6058a1d0c3e906960d2411a8495050e275c02981ad11c2199c3ed87cf0ffe2be21cfc00904c6038c00780ed07d22a94197808902ea3b7c55f81ad11c2176c2f0816306f619a43ed8e61043e2b4c30884510bae01521c1c93b0ee62c3c25384a506a60e0c20d89de87333b8c4b8426380122a941978c6b0299002618383e9154a0cbc00480e9046e0c04143824b04c60e841cc839f0e261d1c014814d0fb603e4261846112751c4e55283e9065e08dc4eb80e9005223843ed87ff05be1c4c42a430787d22a94197894b029a0c1c556494b87d22a9419780e301d2003c556825b050e275c16a890b17c113c60ba8177112a12ec597823509e1012e0258c8c927f20b441887f91cb924f63938bfa924b0e6413b82dd0802111c1a7467590522bac33a834e92471d8442f8bc9148a39f248ec451162124562cf837c89f31d845e48a7515721fcc3fa87f7092a1a742c1839b09f11f2642f87c91a02173a489c72f148508fe3978627085608fa2f7c43102a607a2112c2251ddd144611e8bdb0af617bc2888e80920f217c3c983db0fbd1c0e03c83c7181e19b64aa826e8b871554323866d0cce290c381858289f313e42e148fd88c6194458a83c307820e1a474c791009922d63368e58916319b43338e5d0099228e1ff8694911f01e4427415582aa065a0e7c741039d21de5038a4d149e1634609485d8d321a6c158484f9b3619fa3eec30d0ce51d960b381948e231cb41b647038e5a1b6e3c7804c8d973a7c33f46ab8b4e16b4423469f808e010417e469788c22b52322c3e711c118ae12b88a10d29007e137827104a20d8400f89148c0718a457d45ed8c8e03aa2f3c78d009916ee3b98501132227ba2dbc45f15a9164658581968ad31c343f8454f869a0ccc44a829d05b515164358adf139d14ee0b38b408a4b1d1c57e4517836e186c0f244ed8e5a2bf2269c31f1de9134631284c78e562cea24dc6470ec229d2247c85f10521f7c232c7f711210e1e7878651020e118c53f872b0e361c9c313846514362dcc3a189c713761ebc34a889f168628b450f895b094a0ffc1a9841b07920e1c1c28843040606dc3f7446f864a2a940a644658ca22a2a1ffcde9094e25fc20d83a904790aee57a88b0820f012c194833d020e21ac3a38875110219445e6410780960cf419981070e5e15a4025833d0576389c194430d8e8e03aa15dc04b067a0ccc083872d0e5e0f9c026879115be289c25f410780960f9c15d81070b9e0c343fa8a91097e33f43d883678cce2be2186c04b067a15841868328820f0aec025833d06720f9c08381ad00522c8c0498367088633f40b1857f0f1e167c3ef88b31aa61ec21b3c04b06720cf41f38107035a024c2b082bb065212fc17686510e8e1dc44f28a2d1c0e1e743ef87910f1e322a176cadf0f2222cc3ef812f909a04ba083c5610576012c194833d07ce0bb40838cfd06ce12fc1a587911d8a1f7c426882a820f0f9c025833d06520aec2b083a3073612fc53f862714d2041c62f436799fa0d3c25f8479061b19443a3830c85db18541768cfd097e0d9c56f874715ea286a1b3ccfd097e0d2c3c88ec50fbe213441442ed87460e6c3ef8825097d0aee2b0804b06da0cf2025c3e705da0aec2b18367101e131422083730e5a012a1b3c56305da0aec1f3888110d619441b384bb08820e4e3968a4286cf21ac1b3856305da0aec1a4834b07ce126c691814d17aa0bb443588810ca2158c4e482ba86cf158c17682bb06920d2c1f38aed06ce0e4c440886b0ca227221c9c56307ce0bb41a5834905762bb41b3880f098a0dcc025c04b0bc20db63148b3a86cf158c396872b112a12ec2628c65093621aa176c2ed08e221d471a82ed110221ac328887508e229fc3128afe868b1cb439580ed05c10bb64078c7b15be158c3a382ed1c421782176c80f18f60f9c262840115be126c1ce8ed900961f7c2d08c8a857b2bb40718c6285770d241a583e7197633f443a8ec485730b2c4d18536856f1e2c145c9af13f508fe06f823f0b2207a211fc0df047e0d1422d84a512d625bc533898f152e2cac0f282cb058e14dc29a8771036e06cc38486ab015a146c4cc8d30847f08fc12fca97174108fe06f85370b1e00845ac84a5095211541ab8e050782270c100c02106c21aac6c141f38c4e07cc13481e883e7163c54e41d183d207940e1831311e2055c4a4418590522bac5e3412f8f62217c59b885f009a1ec42288829082e10041a7844716222ba2088cb590949032e03a8d3b1931015e1d58bda80ab189c5a3404d90be01540268739109a30c2026c05700aa1144026855501961fd408885cb0b9e01444eb811380f2129c4b6871116122b8c6b581948223015406587f70fea015c42f87df074e0e4c57088910ba22a9c1a7807906da) (q (ReplayFast.packedGroup 6 0x1694566856d0c9e16c40f4867902a6271c5ed848d1e010f2e67e837f088a035c20b8615101e23fc5a4856d15120f2a2b6ca67137a23fc5a4844501ae286c51e8ccd196d0f2e67e837f088a035c221843d082e185431d86330c722b342d2817f101e208447f856d169224d43978a3d199a326416583cb1726016c781417f9466142c0bf8c8a9043035c40788ff1692310a407c5b103ca07a40db88e49003199c72e42b585660ad429b47ff867a041c597880e8fdb2e4c1a740f7976a31d416e802f190103ce079800b01ed170e2e186608fb700ac4ee449989320d3a3ebc8651cd91f4e22f89588d4f0c6c35347bf973229ca3ddc77510dd126e328849a8f6710dc77b46c190ea1b023cdc46b114d1b3e19486ce8f270c6c6ee471390be37c2382c69b1c2d1bd62318a0a8c031f6c3dd42d5866a0b522a7c0e30a9d13a64328792892f18c465843eb890e379219bc80d14810a861958da2810b0c7469e405380621e6a025c429164d0026042804b066e2bb4071808700120fac150805287d702fc150c2a115d10e8e5db80bf817e0b821cec29916c508ae457892704da0bdc111828905b505f644a84ad02ee308a0a5c64715161d1c339404b8ac23ba402540bf86e20b7a025c04b010a052c0048aed01c6021c382404b8ac202140a5822b00962bb414c829d017a02fc42f87470ee627bc589839d092e0d240be439d959219fa0bec085029608ac025800915da0a6405f885f08c21d1c3b989f116862fb40718087028b320417240bf810a2bb405e829d053208ac2b081450c020d3c05f817d0fbe1ec41ce83a31c4e308a0bec0bf010a2bb414e8601069e02f4150814b0456012c2b0814501c6021c004878f0f1a099434e87b30d8a0b9441083eb191623f41cd8854817f021457680bd017e0a642b0814b0456012c00481450126038c04381a1184a05f4274826505ca105c41280550a7d05f60428aed017a05140a5822b00960a640d08c250ac205f420b805514fd05f60428aed053215840a5822b009605f40044601810a2bb414c8561029608ac02580090126038c22387910dea05f60be88fd0c011bd622387910fbe1b1c6dd86f487d70d3c0bb8c2319160e741f5470580a6111c1704675843e2d8c187817718b50f5671284a6870f1dcc3ba87130e8a3ad20e7c1cf1b4e1dcc3a287ae845702140a5808515da2244071829d05c2105c1f38009010a021c576807d11220f541c3819f15c21014338845f074e12844b78b2b12da248421f83ed0132016c2b18da70ee6073c138826f0e8a334c11589688ce302246114387853a038c18f8aad070e2b841704387975a072e62d8b62810b02142b141858fae20a20b8c46316e5027e0b8887c810b158404f83e711220e9c3828671018603b407180e91996189c042808902ea362c3238b730cfa11444de8c2314ce06c40e481e10b9e30ba042c3e7112210fc1ea83e1070e217c3fb80850fb220a2042c7f710be10fc1d381cb094e2dcc4b88647162602143e981850911072e3fb885f087e114422f8085052e105430581ca8ce3027c4488705087e0f9c1ea83a70f7e35fc0be87ed0f321fdc24580850ce219ac2c1878f0db619d4415408599ea2be43e5867501091fb61f383a710be1e6623087988fab1f84209840d159221120c2c78d087e2adc0c286150fee104c206846115922dca3dfc3e7112210fc1ea83a7070e217c3fb87bf094e25c458987d30f1a06123e9c85f105a20a430a87cb093619f23dfc45f063e21c2389c71b14051c1604f83e7074e10bc2548ee712dd159e38c87050ee1027e04f85610ac60e1c2b38ee910bd159e2b08563013e041c1c38567085e18a453f872b0eea279c4f889ef16022d0c589881915aa16dc64787e108a21d9c32389ce8d5b2c0c40e45678012027c2b08563070e18043c8878d0f1e1f1c3ea83a509361ab43df86f50ace189c545873d0e251efe36287138cce29d2356c009013e15842b183870c021e3c2c1878d0f8e1e443ea83a5093629fc3138a8b0e7a28421d2c7f30fea1fdc553869d0b060d3c3f686c902fe296442883a48c03013431386010fe61fd43fb8aa70b9e1f7c36387390f621bd42c1834f0d62057c223837c8c0315043ef85cf0d02270459588270ee6180439e8a748a8301343d88675104d027e04f8560860f1ab43ef416392f22b52097c67510be20aa04fc09f01120c1c3398163025e06b455f8a3106e605f42b1412f813e0224183867302c605d40bc800f01c635fc0a68563092a071c291821d01820b3c150817d035e0dec774812f091d12562e784018b060e860af81ae82c712440b1821d02ea05dc3df800e860f29fc313809f01120024183816302ea05e40bb800f069e038c0e2829d1afe053406085630666148c3a384610b061dcc545858513e21924326857b16860ffa183ca7f0c4e027c044834b06920c1c0078db302ea173c55f8669029e398410f81b10742030c54a43a19afe053424b8332860f0d241a5809f060e29fc313808901c635fc0a6856306661d1c0be8497151606bc6da8ac902be071c2c1430781120c1c1a5834908820dcc0d78abf0b9e05d4334800f01c6071c6bf849704390c1e044816302ea05dc007834f01c6071414e84010182150410e409f81d235fc04f84170ac638ac199811d060e0e641cfc4610e8e28621ccc6730922) (ReplayFast.packedGroup 6 0x18a431388650e8e1dcc4f8848d04ca087407c88090aa1099643287470bd9091621d88fd087611dc1218415053a0b341688335097e0c740a584df043a086c73a877301f2067c0cd800f03a227c4019848d0a861372121c4770696104c0e281c9080a090c13284b30972091419a831d11fa052c45c84df8e7a1d1c4e74245869607140e4824309660f8c13282450c52189c28f8554848b035c0d881c50392090c132834b09660f8c122851f086e1cb4272424581ae0d2c0e281c9048612cc1f3826509720f8c2e6808d080a104c0d88477065609142c18179034e053c0f088ff169204ec07c8db4848b155406b85cd011a06c42c282451d7a003c0d38035029e167c2d081e1105623fc48084370e5a2d244cf8a2b113232b44d685b90a6d09162aa815d09be1b8412244b38b9a023445384b3035a160c0ae8ebc8e6f155443c882d1052167431f472d8e6e1cb42aa426588ee103c2028be509760f8c48781b104ca25644bf84371ce125fe65d8879031625e63a388b892b318a4311861b197621e40c5874718ae1dcc03589f113de1234589813b1ca238e2132c477080a12ec1f1840f0826256430a86290c4e0b8416e882f01de09924acc405038a103c0e48243011a243c2e681b10d0226f417082dd14ce00bc0f08ebd185d252e2aa82e11d320b72121c405081e11dc12184bb17ca0f8c03b894b0d02271c246890f027d254603b868113822eec28389bf10b21f0c2d689c7124e33ac13780c501a204ca4a5c629197621e40c587471a82243e06180d705c1090e20281c9082606c423b834d03a212e4121833b0c860c8c06b88e50c52188c30d88650e8e315c3b980eb00da27c4326848d1826394409d48e581ae1a044de89c714ce12340f081e5027639a409f843101f203f403688570d6f36d46e4424388ee104c20281d1081e07240e280770d6e165c472824283a312fc1d383e300ee23f467581d101ae31420e8c0770d022d3c67589c71382035c4938b2b03a20cd247ec6150c5220b2121c32d063a10140e481c5082611dc25c830d048618a443287470ee6350407589f1018a0344326848d1a5e39a4297424380ee1a045a789c701f2123410f8db5027e3af42c180c301b2090a472c05b16e21adc2cb831d061a009c3b6cb71011a3af404b8049043d0c36323814b0c520c3443246b78aaa0cd431380db19d5009e013876c8b2f271428fc33f01c1090e2aa807709c2057400881af0066164c2cb82430a7e20bc28f86290d021a746758b3b138e1adc06287250e32249c4b448a7811a17340d7476d805628e2259c57d02f2322a257ccc3066a31443a3868d0c2a0e9c28584af09661dcc4f889270eda030c06c85bf0aca05e403b821b04e2103c746476d8e8e0f9c3b989e910b22b8c4f88927091a142c1f683a70ab2154c03b89d50e5604e468582710eda03f4080850306b62532444c87b088a3144661833506661d1c33186ab095e304410f80f90ee621464f8848d104b195409c46ab8cc61d1c43d84bf08a2209451985df146e17ac3b989f113ca27a42468a2d15c604e4284850701fa04042a986ab1565209643d868d159a18cc0bc831900521564410cd0f09fe3832407c5d50c721a32292c8310a4a12fa3aac7710d1330244f8454d90de1532321c32d1d9d0e862c18a33074118de1a781c503922dc4408456d87c606b427885530abe1cbc33181af029e05dc2b686370d1a10dc317880d0f76279c533898f152e2c040f382c70a6a30f41fd8691015915b61f181ad09e2154c2af872f035e053c18c8615159a167c34486430ada17ac302869113ce1dbc387c73d0e8e12144ff4691886e299c4c78a9703ce1c846ac853515ca2faa337c0230a3608c4487899483131cdc21b862f0f66079c0c485348c6f21ec67e868d042a12fa278c17707c60cb444a84f1090212ea2b6c48106460f8c26145258f2e2cba1e5c68113822cac4e3892700e60f1c73781d18ee60bc4137418388fa0d340bb821b0c0e05fa0abc615082e111467e843d01ae0dfc0ab83cb03060c542b6852501c21cbc26a8747195a1924326877113ce299c4c78ca303a114962928cfd02ae11f422280d70c6e23fc5a4813b01f2344c06b8c430ab518de67e843d02ae0f2c22280d7082e18540f281e90362053c579844501ae33ac5d58e868adb14940c1831519fa055c1bf8445082e185467d873d0eaa035c070872f195a1dc44f38a67131e2a5c0f281e90596328c29a8361149114960ab86730c8e060c18a8cfd087a055c1e58445082e185426a86ed0b3e191c06b8615193619f44de8a6703ca06c45548af289ab03843978524830733f421e81570cde060c2c0847d02fd0f2e23e86330c722b34653818302ff086c10f80b70399055e221843d19fa0f2c0ab86330c7205fc566415789aa111406b83cb034a33f41bf84170c2a15b40f281e91d16145c64f813b027e03fc035852f182e055c2bd456d888a035c30a88ff14ce2d244de8a8914361d9c7358cfa89ab111406b83cb034a33f41bf84170c2a16942ba8579159a0c54057872f057223fc5a4899f126a04ec4d68535058e1c3c65042b981ae16c40f482b91186263c1658225044e381215cce8b01ae07a42d88c99027626b403b805f1c0a18dc3bf822512fa0ae449b84d712be1a3c34884d50a690f2e67e837f088a035c20b86150796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2423b81f3053e002c65d874705d21f5420a810f03922bb408e8a7f0aba36d40a686270b06030c33b8585127a191c74f8a8f043e0a3c5e040e981d20bdc135846b04a31f143e183630f4220ec11e82499a5e19da074c251049a03a44a6823d130a1f0c3d08d2f0cee3a7c53f855d09922932074c11d0f8a0d7c1b2836304e2016c0a680c3058203a466580ed02ea189c33881b103cd019e005811d00160aec19984370e5a31a44f3898f00ce0a2411340678c5211dc0f9800b05760ccc3968437053e0ce463489e7160220643f0881d0f0618b439989ef162627c4493898f14ce27a41f68415021e07245768067097e221433b86470bea087c0bc8ebd0b0605740d7859504920a3c66987f1143a25242ab83470f4e169c3a286c284930b1c16180c319d9019e00581f308ee043c576841503920ccc14f833907da0e9c25c8067044f26ac16340679ab2397c0d8828f19a609ac15982270492079c01c8067029e38142e6879b034e083436642bb8c520a7c23b81f300160fb425d8be5074e0f8c4428c6913ce27c4533898f1602249c15d834505a210dc6ac88190c5a397c3f0805b082a05340d880c30492019c2ae42d185c2332c0ba8673043d0aee144840f18460b440ba814d1996030c21b872d058d0a7e23b81f30016046c19486cf09762f941f183e7110a0fac5768b6901860a7c1448297086e1cb449882c6853f11dc1a68d1b061e212c62d8175043d07ce0058477069a101467e8403053e0aec1c981750732046c1948d1b061e087462d81f287330aec1a68cfd0c522254202800b08ee047410e86470ce61d1c2764393823a308a168c087033e19c215dc00b0ac50a7e005834b053e21fc3ff429f869a33f43148403112a101420b800b08ee0d2c08e8a7114fe308c1cc8db10c8205d42ed829f023a11dc1a683291a360c3c4858c5b13ad0a7e06f872d0e8e1dc44f38a97160214dc29a8c3d0a4e053c3484249859608940f3822710ad09164358eb6848711dc12241458e220382005c00b028a1554121847701ae09241f1829f05760fe443287470ee60b364f889ef091a2c4c09d80f91cd6087215dc629089e1cb406b87710e8e19cc10e80f91c9604ea14fc47701c204b4191872d043a12ec3238403191e346c4e0873d15ad092623b8243028a002c2aa829f043a191c339824907260382124c1450aaa002c06b8477067e09244f78b13191e19f421e89591a090a7e005814501ae155407c812d02760cfc45289ef0492392c65d4249828a31042aa4245887a13920e8ce5117b5051600580db048611dc31381d10e5e05144da813b01f2087432384d50ce5051600581d101b6090c23b834b028a244c323821d01f204ec16888c30e7a084c58085450fc21eca0a2c00b03a2036c1218477028a392c09d80f9043a191c0f986730e8e0aea0f9c3e308ee0c8c65a84bb110a100c4258d1a83a3189c005824308ee0fb40e88011048a07cc1f1833b0976130c201886d0492099214ec8f111a20562132c12d0eb2346a124c72d086e189c06d8cad1c6e326409d80f9006e394410e807b11e6191c334867f137a239458089b70385091623b843d1b5a139423b843d10f212fc1d3833b12a221e421e834b11361b843fd873718ce20a20e8c00b048611dc1f68249087a36b4272887906760cac25f83a703a2091439a87231a1e189c10e8c230c8e05940ba867d1936003c4e389bf00be01ac04c89270f36250c3bf826a83a311dc124843d10f236b4272834d0fee1de40e886d50a8d091623b8249087a002c079862701b6090c132813b01f20874122866908221cda132c6271692270433e86471a1e0872124c00b01e6189c06d824308ee1cb40f983e3067612ec2018d0f048b0874611864702ea19f400789bd01822a5c67f41f38016090c23b814483172b640e14145828a38dc21b80db0e5a0b2c1148227058e189c09f813b00be01dc07c80a5043a14bc323897d0cfe07cc26b8a9a828b35cc49b400b848611dc1a5843b048a12ec5f283a707c60f9c0c5855510f20254312800b028a33c4124400b8876002c4a5829f12a2226a124c34b001e0a74058841505ba087430482490d3220120c5c4770876091425d83e717ca062c44282430c52099410e84770876091425d83e3031618a407c8293059a1542149c0d90e560f62132c849029635ea0c5c4770876091425d83e3048632ec0c587470ee627c424685ed0a860872122c24308ee0cd4196831d048a099410e82930fee1d1c3b989f1091a150e07c84dd09c204ea272c8751d6d138606c855089bb315440442938486091423b8265043639d40bc821d01f210ec19a8411063a0cb4149873d0e8e200c687858309ba13844da880889c305e42c18d0f02ba048c45384b907ce2f243638a5a89bb0574314872b13a613841718a550056164c0d783a707ce25442a84293848611dc132821d01f20cd418e832d07da180c39287191d261234457813d0276017c03580c51286224c17c892905250b4606c872b0b7a04ea15dc72b05750996323831d0fba0cd2122c31d065a0cd421d824308ee1054168829d048a0994121847709ba052c10e80f9059a03e42a880d90c8204ec43288a51d21137612184770296087473a80f9001e137406c813b114a27bc3b987750e8e1cac43244dd81f2295426e82cd80ee2d3a132c24308ee) (ReplayFast.packedGroup 6 0x12ac0bb86d91916009c10d817f0bbe03e4308870f0aa606f43978e78806321ec005850b0062121465d84bf004e33f422281770a3e086c3bc80b7030d00c643d803119fa111423e8d050a3e157a018c87b0016142c25f84810db21aac2af40278016142c73d400b88ee002c018802710f623343318c11043d009e005806700e200e425c803108ee0d2c3318eb3043e07140e4840f1022009c75e4039817601c4033800b10de03bc01c83ed01ae10dc396833f0f76279c4c78a9716020b1c61e80ad0aa618bc29a40bb80e2019c25c800b006211dc1a6834b0175019e018800b08ee043c0338eb6821f00c4005847700ce002c3318477097e0f8c0778071007200c400583ed043e0874087816502f2067c0d1819b036207140e486150b7e12bc75e858301b203cc21b872d002216142cd803304460b2c4998937131e24d448089e71452079c40e87831c0a1e6c3ba832a81df00c40058477069a0d2c332880d05b2087c10e8eb708261b32038c031001611dc1a6834b01de01c4332880d05b233e2077c3e71102130a038c031001611dc038806717c901c6018800b08ee0d341a5807107c602ee31b8eb280e302ec0ba816500e2002c4378039006211dc1f6834b0cc63acc0e281c9081e10144088ebd146619d41d380110e8e1dcc4f389f113d2263c493879b01de035c21b872d058e35641128e5f00be236a077c7470ee627c449386550fb60b7205dc00b006211dc7694071801621bc018847700e2308c0e2808d0dee2dc2038c031001611dc0cf84bb00cf1014759403980161582018c11d001600e40e48a330412083c0e280f908ee019c437880d10f6084c0ae803107c6035c39680708063019c23b8039038a07241078209001628cc0ae84b910de2034109887b080a103c07c834d028602ec0b781a71a1e03bc01882da82df083c318876d00560b6a0aec0290eda06b20a1c3e30c8502ee39580d900e321443b84067801600e41048405082603e423b834b097e0f8c03880670176036414988890c1e27fa05dc00b0aa5019e23b8039080a12fc1f180710016346407c80d70a3e019c39685650eea01dc4a740718016157a033c039080a346423b84bf07c603e4149851e807303e40058477069a0d2c01c8417112a33f4203872d00ce255c51985e10b92177c73a821b02ca068c0d0819d023a035c03884c30d9a02ec0ae82130ee227c4246814282bb18bc00585e101ae177c396834b100e0cac51b813917ea230c46284cd131e2c04571879b058e089428388db1a4a13cc48240bb8aaa16fc10986130ee202ec29e853913ce003c5dc803280e3019c08e834d007222540058957146633f4396840710de1a1c30987bb13ce2a5c2874067823a002c2af800b00ce329c0388477043605e434685bf007203e41a6829319f901c6005834d0072225467e80f9069621bc40682131a8627c4246855302861562033c34d0072225406b8cfd01f2002c038886f096a20341098d4313e2123409c805b00ce06ba038c34d0072225406b840719fa03e4005834b0abe04b42ac870f037a05ba01cc00b0cc604740058477043601c4087886f101a084c01c80f902ba12ec1f1877313e2123436c882482bb002c437880d042621ec07c84b902ba06bc02d86d902df04e445289ef13d90576005868a828703640de8138821f12fc0d1868c80e311dc10d817901f2002c56685bf023a0a4c2af403988ee086c0bc800b033606740cc84bb097e2334437880d007216fc2cf872b0b06181420a828900e20ccc592843701be162a038c72b042603e400580d90ee221442b6403988ee086c0cd84bf097600e4033c15d1a1d00e60058477043621bc4068213033623340cc814f02f2160c2a9814701f2002c06c872b0ee2279c4f88a67152e2c04246818902721954278400b8016158c0f9800b08ee0a7c01c83e70012090c12284bb086e1cb431487470ee2279c4c78b0110321f8408e8067044e0a2420a810f0392083457688e080cf0f9c23b806702f205d40388087043a07242e7858302ba06ba033c477043e086c0a181c90c8900e614f8067007600e2074c11d043d01c6044800f038a087201dc4770e8e21943fb867309bd00e600580e906720ccc033829f08ee07cc3b989e913de2164589803910ca1fdc25f83a70f861f143ce877d15f220ac3238c1e80731dcc4f3898f07da00e412680eb023a29fc01d80df0e5e08944a640398ee627bc58989e910b227c4457892707da0acc1de83b1129a00e417c80f90cfe00ee5648e9f03921ada01cc3ed0ee627c449388af13d221644f78b1305660ec41de823d144625344c288df13ca28b44f38a97051e0a3415d824900720ba401d877f04da01c427a85790c9a1fbc41f403b85a200ea01cc16f05a200e413642498f4220ec12442e996261ef44ae86950f0a3a7c33b85b31a5d0b464fe885904521a543cf86c30f7a13cc3c58a6314fe163415a42bb851a0a241d3877313d22b8c4f28a2d13e2249c1f6834b0faa24ec20a810f039212cc038826d0a0e01043bf42b38f861f14137826b0f46005412883630d5225cc17b803711b503a6033829f08ee07cc00583ed197612ec3a383a707c61dcc4f389f113ca27a44f78a67131e2a5c49388af145a2b8c42c8b1301d21f143e1879f0f460acc137826b002a09441b1893b129a029401b8a848567)) (q (ReplayFast.packedGroup 6 0x160470640978e8e016c0498aed154a052404c877313e227a44f7822b15c62c4c28485070cee1334326813280cf1e2c3de403994fe00ae013887901c221943a38773007205e40058177069e00ac0af858302ea056c00781c706f60ddc0a78031004e019c258835119fa059443c886510ea025c0a180d70599025e4f38a6713d202642f580e10a3e1e6c04b862701b207840f483f10625025e0e3831501ce0b8c41780b90c120872015c03900ce05dc67e800b069e05d40bc802710f2038443287470a1602f42c1879706fa02dc0d7805b00560a0462b809701b2136c18a85a2816f002c01c8177069e142c67e8179017a160c3cb837d0062009c03384b110f203844328747016e1734186821d01f2343c26e823a817b02f40188039004e019c258817502f221e407088650e8e21d4005850b0afe043c0d785e509c219a43a3877301d627c44f7864d091a2c4c09d868101f2040407e8d2f043a14bc0e38011001d043e02d877318ae27a406c8ae3062a14742a8874f0a7d02f60188039004e019c258800b02f221e443288750a1602f4334810f092e06a40e3821c821f15fc07087470bca05ba05ec0310072009c03384b102ee33f4005834f02ea05e443c80e10a16160c3cb837d005e003c05980b1061a0872033c03902ee33f4005850b09761144013887901c221943a3803100ce123408780fd017a27bc589815d0d0203ac62386230c9a304c6c680d11ca10576033848d02ba016c270813e82bb0574013887901c200c44328747007205dc67e800b0a1612ec2288067021e02f44f78b1301fa040427880eb0d021934697895901a214ba0aec031004e21e4070815d10c906662e68400817b009c43c80e118822192033c02710f2038443287471d2500e6013887901c221943a3806708a212c42568039017a03e4749810f891a22bc09d82fb0186035c6f940bd804e019c25684b1165e21e407088650e8e002c2858219021e2c8c0d6837706f6016c0cc80b3017a0b6c06b8c568333086470686110c0e20ba087c031004e019c2568b2f10f2038443288750016142c05b85810afe184430381c70bca023455f837b105d02de3a381cd0b9a02643b980eb13e227bc324864d091a2c4c73486810c4634bc609852f01a23632033c039043e086c05b81b1004e21d4018800b0a1607342c0857f1a1e00a42f2808d157e053c2a8862701b22a5201cc647004e21e407088650e8e03ac01840278062002c2858dab0072019c25f8cfd088a05dc06b8199021e189c01386470c1619e461189c701f2232a013c0310016142c033810f0c4e36ac01c84bf088a035c67e8177082e009c10d80f90362327409d410f806206642c0800b0a16019c25f844319fa05dc2bf8c8b021e17942a841999b5600e4005850b00ce12fc22280d719fa05dc018817f0c8e3c4455f81ad0b322bba0c6c05b027d062659181ad029e016c0f48187996604fa087cdab0072002c2858067097e111406b8cfd02ee105c018810f0b9e2384591805b029e04fc14288c30a3e299c2aa862703d1043e005850b00ce12fc67e8177088a105c6d58039006203bc0c4810f0aaa147c0c3410f81ae189c087833b14a204fc4618b4914ce27040f28679036238b2087c0e10e5e043a0c4c7b10cd62be20c3c0670016142c25f8cfd02ee110c2bf8601191503be30886090435019e6d58b2f0956019c1bd80ef1061043e31380c081df2cbc033837b1b5612ac62980ee81831d1c57d4067965e36ac25580ef007200c403386350c0a1be430a858109021214005850b018206bc74e868113822cac620855a8183036402d8cea80cf03bc2bf85811b5600c4005850b00ce082c0e38b23157e02342f2814680cf002c2858067021e06ba033c0311b562cbc25580ef0afe1604005850b021e019c55f82110182179472240c1806236ac01c80ef0902121400580c10e8e05be3b989ef162622b20aec7470aa2048e313872f15f503062aa833501e60304154889b0ef21fe42908716821f00c46d5803901de15fc240848500b6051c087808d02ba155419a80f31b62048c060415d8e8e138462b41478956391459740ef890212146d58039006203bc2e785cd021e01dc0368b9f0676035c3a380eb0ee6192432689f113de1234589813b0d02394476d410f831a1214240874701d61dcc62b864d13e227a406b80d9018a03442468ae310b22e7c7348ea31afa141a077cdab007212ac2408b2f090a002c28580ef0b06057c3cb85250c7a06bc1be80d900b600ac140810f066a1d1c62b410f88fa12141238699093103be0188dab007203bc2558b2f0016142c2be8179164606b4014837b06ee016c418863f0aaa343c7068219016602f41718597050903be6d584ab165e002c2858cc50b6a2bc429285828113182c0a38c2280e30844131808880cf085430480ee807300c4019ceed067900c62b0866310f6019c005850b007212fc59780310e9a2e7c407855900e228cc3428553017600cc105861101df2afc1bd882a806728cc05d83230016142c10c8175033a03cc060800f047600cc1be86b309cd030629180c10556184a05dcb710342071c10c4071806221ec005850b0e9a1a3456682850631019e018887b0016142c01c84bf02460844597800b0a162dc455f815b1a1d00e643d80310e9a0c8c5cf833b101e002c2858cfd0886) (ReplayFast.packedGroup 6 0x1542049c007150a22ec698810c811318a45308b3b19d6271c4e087250e320314068848d16562eec40f87730126141a038c08900421bdc03840e98e8e036431780e917fa13342648e5117ba04262d38c1281d31cac06c8ce281771204005850b063a12ec628821f171e05f2044c0710042002c28580bb01120c8c07481090c862e4c28c810f96e2048414c830e8213008405d800b0a16022419184c3004e1cb43ba89ef1626298434540e98176002c2858089064612ec20b8021004e01c401885df16be18a45308bff137a1cb406b89c51c9611345338b010c5a04ec0f281e906a200dc051801310ad022605d80710062008401380890bbe17345af8a61137a271c4e08a67131e123459580e90e5a10dc06b8d43058e0bac09d40e9804e18a4010800b0a162e7c19684f1110a12ec55f866b082e053c10d81b103c5022605d8021004e01c4005850b01d218a4044814b0e2205fc07ac1770c8503a6074868b173d03a651985eb00e2008401380310e5a10dc06b877513ce27c44f48a67131e2c042468ae30596356431680f501ce224c5b388f111a62fac61f8f0703cd039e03680230a1102ee010802700e200c42428b2f09020d443a380bb0e5a10dc3b889e713de2c4c53085df01d2154a05dc47d09022cbc24280710042009c005850b112a2e7c1968235110a255c51985df045a2dc405d80b901620b6a038c021004e1784314868113822cac038848518821202038c021004e178431480310d0227045dd8b2b138e12342f1807100ee02cc6d385070eea1dcc40f80c501a21c64049c6bb0a5101c604980710042009c2f086290d02270459589f5173e1f34620808e816b03146fa40938042009c2f0862900621a044e08b2b137a2c044c78a67012501c601080270bc218a4018868113822cac4de8b01131e299c038809397660512038c00b0a16008444a84bb048a310418e40218aaa009c005850b00420cd45c4886f00620364038855519a2271c24680e7027d01c6005850b00420cd45c4886f0062155406c80270c4a01c425d8143082e05dc66889bd138e299c24681e9027e053c2ee4071965e120423e84ad03a608d467882dd016a0abc098869b1a3900862aa80270016142c049832b196a21bc312886d090212ec20b803101b61cb4038844d06a233444de8a67152e2c040f481e50a6e14d43168c3d0f6600840ac80ab0fce062a049c5550062036c013855f1a2a002c2858093090a21b4261833b0062039e03b855a812700c42aa80db004e01c4005850b01260cec0738d0310de1564403841709c60d4407488c3031a0dcc1b88c010602380455f40f582021f02074c0db0c5e3014396898f152e2c046ac82cb0e4214dc29a8c3d0cdd039e018855501b6009c39680710c4a10dc71b8cad0276040405e89bd19a102f65338a97160207a429b862d103a0d9474140b7827626b4728409782ee0d3a049c555004e18bc018802700e2157c2aa855b01b61cb4210807717ea133404988c3123e04e46858e5303a1024e06d872d00ee2fd426684cb0842263c54b84330a6a024c05b89c70cee192404b40b7891a249c09c8d0b03a1025e26480770c9a3a7c559894d0202342c6eb81388127036c07e828d0a2604e466988c116922cd44e082f505f220f433b40898b02336a038c5550062009c16a80db00e2178431280b3150101c616a803101122cbc242855501b621fc013800b0a16024c1bd84370c5e01c40bc8188812721fc005850b0112121416a8031004e2dbc0d7807100b61df42aa80db0e5a10dc317813f17e6230a044c55500620b5406d887f004e002c28584c3097e0cec04b834906e60dd4044862f16de024c059c5e11c5e178a04bc00b0a1621fc25f82d5089a009a049c7df0da61ee2044c031004e155443f800b0a1612fc3178351082e130c19582d501b61cb43bc808900b604fc4618a67131e2a5c0f481e5059614dc29a85fb17d6008c2c7829c81130dcc5b781af092a19ac3e78bc880e33a143ef40398b4e195a018c5610ac629fc2688026805723b45f540278016142c018802710f221d443280e10e8e00ac01c80970e5e1dc44f78b13012602dc55f8089165e12c4038815b029a189c07a80b30cee191c10c40b7816e00c4013887901c221943a3809700721cbc3b889e5145a27c445789e7152e263c0158875001605dc1a780df0c4e0d44651853501d2042405e8a1d143e0d1c4cb87a310821c2c28d40bd81d202f40738dbd1081042605388ce81d319242fc884481cf02f4422864d0e02157205ec70b0fdd02de018802710f221d443280e1005600e404b87470e5e1dc44f78b1313d221644f38a97131e002c285845108ce11ac044817719fa12ec05e8338811300c4013887910ea2194070802b0072025c049800b0a16022408e80b6817b037c31382250a6e253411e82490cee3b3474f4089957e06b42cc80890b0616d40bf4089811203a205bc031004e21e443a886501c200ac01c80970126002c28584bb029a33f40bb8ede81271d1c397877113de2c4c4f48ae313e222bc493805b01262bb45528e531a160264284850714ca133426480b708ce253411e8a851d3e13bc6d78676816f1a7c0848972812f00e4015802710f2038443288750062002c2858333088a12ec59784510c4e025c038814d1996038c0ba8db3157e16642ae8db10bca))) (q (q (ReplayFast.packedGroup 6 0x2e6010800b017202bc2b840b9817202ea087c92f144502e60058021020e00cc05c850b07da0e9c3288a7f0c4e157433e89bd137e389c5338a9710b2134c70587c501861e7c3d1899d127a1ebc5ed835f0f4902e600580b901ff02bc05d40b98066002c01080b9017700842b040b98ca202ca019c0211976158401080328167244c53f408b888a1b042c18e0f0ffa0c7463d8ea8810704ec09f806b06dd00860058021099e0694059813f00ee09f400584cf004202bc0d280b3027604fc035808d00ee022c041868113822cac3ba87730dfa02e4628886513b22a3c39385508173002c01080af099e0694059813f0d022704595877500ee2b42059c00b0042337c0108b4913821a040058021015e02cc45289ef0106022c65d831d1d821dcc3ba86fd1692270453c88c510b2186c3118c13135e1ebc4fd8a090d722e443e183590f1502ce045808307ce21d40598483097e33f43d882e718be173c3fa83668167020c045887518a2002c01080af099e069404a89f113de1234589813f143601dc13e40958ca2133c7608ebb13b22a3c04a808d00d638ca04ac4cf11ad023607f80fb1509022e041800b004202bc26781a50c52022c4de89c71382299c580848d165604ec09f8da701fe03ec02d806b150a1dcc39e808d07ce02cc0d7814f03d210dc59c89d91df902360058021015e133c0d2808b13822cac4e3848d027e01ac09d80ff01f61dcc39e888b121a249c04187750e5a1cac62888851ac5022e53080208107022c0058021010602bc2678a891692270470781a514c232ec19f8445097e142c3fb88fd0d01022e0058021010602bc2678a89114a27bc5a489c1118a21647078adf0116298434086150c4e186c31188e914f220c44d7877d14122e42045ce0f15be133c5448b491382298422140839c1e133c4328629125901c656f82ed0f222a9c3ef87f30a8101261628a82806323a456f402797d202e418840218016008426781a48043156400580211c1e009c43d8ce718a20cac2a984cf00ee00a639789b8804f002c2678077004e26e43958552804f002c0108e0f0aaa11c41028c50804301dc00585530042046445289ef0abe2b6c40686610052157c3468615004e2b7c1a884790a16114403b800b00420464462892111822e544618a9714ce040c2a98acd05da169468584cf006206d40d981b71df500c60ff81e102ca3872014c02708fe203451985c900521fd45668cfd105900a62a980770016008408c88c515c6178475184c9146617ac4908d0b114a27bc4618a6715b6025431784370e5a0ae2013c0770016008408c88a513de154c01385c900522b6c2af40299976157c566833f088a1f5a013c0770016008408c88a513de231449088c3152e299c40685530cc21a3430a855f15b632ec0ab833f099e12fc49e83a70a1609bc13883ed0fee137c3b7871b003e334c1ad81e8804320342a9807718a2036c09f88a513de294c2af400b8016142c018802100e2022c05d8027090a203433284bf0d1a130c0c1834f112a0dcc19f81af005213fc0968abd043a18440e64029804e1214005850b0176203425f866500e21a340c1834f06e614340d74027817600c404586550176022c03880310016142c041858102f20c6432f80291042009c05d8564804f01240108027011a00c2041c0210092009c05d8031011601c40a18083011b03643a3872b0ea9020e2df868d11021bdc2b240498176022c038800b0a161204024813100b60234041810f0532048418e86630ce904c60d68319012e05dc090834f0742071c32d821c821f009c396810f0eea0082087c03101ae1a22024c4810042009c05d8031011601c4005850b00ee01241a7810f0e5a10dc06b877513ce27c4533898f1602123416582c70272088c14480f9026205d40a1821d036205146b38373096e06bc34684ff0c0e07320a2cf07103a079c3be8c20828702ec33141319646087c0af8ca6821f0c747674049811601c4018800b0a1605dc02484ff03590126005850b00e2025c1a4847d02ee00a4645800f0afe01246db4097835a36cc04b40f581261dca05dc031004e18a404580710016142c34089bd138e299c24680bb027e04ec02d807700d6017c0d681af02f205dc0a7834f03d207840cc8423014617ac3a840bb804e0084018808b0c521a044e08b2b1b4e031406880f5017634c4542805f02022d3a05dc03101ae03d405d84850016142c18e84bb112a05dc51840bb8e7a0084005850b0e8e084c240831d09762d8c44a829902ee02ea07ac0271ce60082045c021004e043c0988b9f011627d444080e98c5225e2045c03102862d7c02d8021004e022407480c30286022c0988d0f0cc603d40e98b2e81d300840878131065a0cdc3a3814300b600c401385590ee6279c4f889e513d22a5c2468a2d15c604e407c86631e0e154c5fe80f50e5614d429b845101d103d6098800b0a1603d410f40e989921d1c5ee85f301d2141a0a1c13100e2002c28584f1035904c6018810f00e2002c28580d7026206bc0a7856d0062035c01384370e5a008431481e911fe2d2449a8b2b02760b1c1758770826300c40108131004d043e03880210062009c005850b09020c8c25d810f089a0dcc0d7813180b62712087c323090201c4005850b0c8605dc5c9810f035901c6010802700e2177c3148b3b0e56) (ReplayFast.packedGroup 6 0x7ec1488aab05ea1d14027825483df0384267865103de077c432841f098108b6311861b001608b407084cf01f6305409f8c59032508b631386230c36002c7288c13045a064c4738b09177626fc33f85a7043508b631385ab0b5e19fc4e08bbb0437141c2a8417f806204d645885e71245041e393872f0465041622f8b7480c7093c031826e809f01c42ac817b00e21584267804f001601cc08181351186299c4628b090aa618bc1128a970e8a1d045fe86951a9a236411e404f80e2154c0bd8747009e01c42b084cf00161d04082817f020e1ec439c8cfd159a102c72d858282ff01c42ac4105801601cc0818135118a2b8c4908b090e8e19843a0873d14ea2f243fa8adf020a05fc083855882ff1e44483410780e6040c09a88c515c62c241e38c0f1a66299429d8954820b1d042e985c5078e303c532853b0cd901c60388a7f0c4e131c038810708a23bac0388a7f0c4e002c0bd855d0d0201e43a28741138e270444f89271776069c532850712d234c40028105130a342427b410780e229fc313804f0e8e1cf4340821b1dd605fc222833309d212f43e88106843727045dd8b2b138e249c475807114fe002c0bd8741078e050c29d87030ab905fe77583db088a0ccc25e4071801605ec4cd8b491382298403988c5161223646a688a513de216457189210206133c02787450e8e2d345a78ebf0c96193c45b857b135e280411e8d3107da3b044dc844511fa1a9435186a10fea09c43df8509149e08b42e5807082f7013c0058747090a003201dc7470ce6121426f87f500761cf45e48139124622d41ed87b10b0633f41a784bd067e2adc1208914809f002c3a3880d10ca21ac31483cb02f500363a386730e7a137c5e480ef0ad6003402781290c1a391c10e40ef843603bc209817e845b002c1d383c710d612fa115c5a70a0d089e3a98b4d1ae22d3a112c423036a0792111cd31011a03f408080928423369c0a486950e821dca107c13b027e03f4080892a82bf0f0c1e083a710be083c3fa87f7041a0c1c3c686b10d5e1ce43d88583069e057c2d1882306f9083e1e1885f074e284410787ad0f6208443c6878f0f221a742c1834f0cce14844e784090e2d08461e183a7041e217c508804d042a0844215891d139d085642f854104272b34413421190be19cc330823f0a81083e42f8a110fbe200453a420d8fe61a74363885f0fbe0c1c3c787910749044e4e08bbb138e2d0c49388eb0782044c03c819718ee09bc1ae83ef05de2ef2084c72d13721dd459d8a43018e27c44f48621091a2b8c40f85071c760422105c42f0c5e2b543958aa2841310746fe419f9cd2067c103c13b027e03f405942058e8e0c9456741f388c60442076c0ed076a0ee4540835906a607ca0d6c08102ea06b20f9c72b0c5e1ab20f3c12d0eb237e2076c35506b20d4c1a18351074e002c1df83bb03ce03b454086250e562daa076cb2f1102130c5cf854d06460ce439680db059624dc4c78935114a257c4f38a29173a18bc06d872d001614d440d870b0bf21fc40768a1e83cf002c1dd83bf06a20e9c0f9888103ce31ec19184c283cf002c1dd83bf15020e9c00583bf03e622041dd81e70672130c1a88adf0c5e1cac3a38b211dc107ce31781f3015d079e1a9835500160efc1dd81e683e71cac3408a6d1dc1079e707886b0206096439680db059632ac09d418b9cce062c0e8c4a50952115c1dc823c8397211435c884283930ea425341c7806e24e45a182cb058e12a42528355002a02946f541c595a61bac67e41c181f204ec08f41a99e2201fa0d3c06f0cf506962bb878b13e6254c4458b6d0fd214540e085fe834729fc33f89bf10b227045dd89c7091a01d42838b4d103e34e409f809b1b3106863f98bb515d6122442a8e1506221eb43d88260833f03544e8419d876e0eac11e419b928e258c239419989121bc20c6c7251659062e20e84290479060e11b8c7282fb10745b2416f912e1a720aec31b14ae1d7a05dc34904c2225a05cc0b901aa032405d4159824a2f820abc75f17c105364ec8a8e829709bc35e877282931d143b941459882195a0a1c7270ee904e63c8878d0922248a098c6e5124504be1d58df6824329fc2aa876117461d7a087cbf917cd041e5c1887507b60f3c3fb81070f9604ba085c7470cad00a606d8028820f21d4643890681ff1d7c68840ed8172031c06980bb9ca22d9c02e813c817304fc09d80691ca102ce0308e54810f0ee401acd8d17b500ce17e83f505f1002e00580fe8043043c14a400b8042002c53f84d10ac1002e01a8033001602ec71380ae80fb1ad4029859f105d00d603e800b00423b742388035154a00cc43d8651020e29fc08f846f14861cbc665825b0a3101f6010855c806b00842ae807d00420ca404384bb08f631ec228800b1dba11c4083803310f61944059867f137a271c4dd89bf152e227c5168859057a348c0a680c301da189c4ce893d006a1d0c55740358f5e2a3c46e88bf09a6332c01a80b902ca375455f85a51b4206b205cc203040e06cc08540b380423b7443d800b1dd611c2043c00b00423b74238803310f61944059844480fb008428583e3079a02e40438aed00fa04841948475155a0a8c0e5830e8243008405c8aed0132002c08383e300b6142c1f683a7006603fc3a3877313e2249c72f82710446153a07fc0ff0015)) (q (ReplayFast.packedGroup 6 0x30a403b883d1cce09f2026c9cd0e7500160028a7e8037119410640058036001403b8555006207f44f887730e7a133c09f8b4912de07243a3845f0fa6013445884a70f92057a0e4c1c90aa507f624684cf027d072600d800500ee133c09f8b4913822a0c089c8e9091204d2011c45b0391006e00280770aaa00c400d84cf085e315c4dc8c0b181a1cb438c872508aa0ed42a9807717b624443d786bd0d76008c462880903fa213a00dc07708b60ea42538bd112da25bc4908b49165609c413788090eea369c0a5801b04a603ec4a0410d80f20f042178e1118ee0314068896d12de24845a48b2b04de20243b98da704c100ee4e0811313d5001653f803b000a154c0188555007e1d1c2308a190e8e25e40ee8d40807f23a42488134800b154c01d829100ee15540188005007e1dd44dc89f113d203142468ae3103e043201fc555006201dc148803f021a031471e8c57181a117422b883d076a09f201fc555007e1dcc4f889e9091a2b8c40f403f8aaa00c401f8077051e09b422b8292807f01dc1da8da912da25bc4908b4904de00fc404426d97b609b4116429380ee00c45a984a5008233644b6428f88ba0ea41298e250949043603b810d051e1dcc6a089f101a2384a147c45708ba01dc41e827d148e36a213ecbdb1b4a08b2086cb531816043406888bc800b155403b80051372077459d40058062109c20d855500ee0a441478005018a04fc62b88c5124209f422e83a917a109f63a18bdb123209f41164291892604d2147c077051e0a4422e83a904a60f52148c42708362f6c136822d0ee635044f781dd163109b603b86a30d4a14244c9848d124e202401f826c851f0a3c22e83a917a2129c13c80d112da1cfc3a18a8512422a3c3528270851f109c20d81d517b622fc5428919021a034409e8c57118a1d0c116892104fb095c352826c807700ec53f41a3814a026c16340958bc221a4156403b8aa601dc2aa862914c22d3c59d89c713821c942468b2b1776207c09f8773018a0344049402392422b8c6f3826d00461412018ca7f0076002c01883c700f2155404a853b13360ebc46088c5166a2c244908ae3032e09c469c80e706c232f42c784d912ee25ec4458b6d1a622aaa04ac0950aaa002c03c827d00620f1c01d81a3078e01e42678c431dfe231438e87291612248457187650e05068e4c084cf0efa04fc3e288591189025601d8555001600c41e3827d00f2068c3b3848310ca025414887c30f3a2f24323884f01d6290c35d871d0e520a3a148ca171362285204ac27d001600ec01883c70346219403c84cf1c5e04fc30a88c5189634fa01dca7f0076154a045cd550f1500ee13e855501c2002c0bd8290806329fc2aa809504fa21d4018833f05260712018c09504fa21d42aa8445007618ec4c08b79105a1e3c14a8ba3011600c43fb85c70cba0f6c565834e852b2cbc653868d0fb212fa01dc555012a09f401d8293974605fa01dc00b012a09f443a855500760a4603c80eb0ee613746a089e913de040407e8ae3162614242838681003a169c2978586812b29fc2a9855504fa03840058079099e04fc45289ef10ea2f9c04a84830bce170c491428f951e155c4f087490ca22d34719828d81a60232140c97509ed09f62a9800b04fa29fa0d1c65103461e84507424d849a324a13ec55500f20222084c72d0212186459d4269978a098e4f8877484c300fc049425586360c5a124c3c516b5091e6f082e4848b325440d4243886e10bc18e8c3484833aec4ec8ec8845b1cfc3a187ae84371d9c18d821b16e20a6413f8be084371d9c0cc83e9063607e44eb8bb516c6124c18d823506020a1c66b80ba83f3096c1818be083df09d45f041cf8e4e2cea085c5f7062502761c08629085e299c04e83f703c50276314842f14ce2c040f481e3013a042a0b1c5b7085e12a42a98629039e0d641ab81ef1602058c40e872d001107be3148b44839f15541048ad508b2154c3148bdb089e073a0b1c42f14ce2c040b141c390ea37ea07ac62901ea2d3a0c9c00b1c0a2b541c084a8830f028c09d416382c60e040c641638c5207a406c855503c603140c983431dc20d640c387190e4a205c3d785fd03d623dc51187f10e86058c41b8a8a82c715543a18162832718a408583f7031b35d456a410b8326061c18989630bee17f433e8819031a271c4e087190f5e2d0c595877313b212943a2847281eb18a408580f5001610bc34089bd138e27045338b0116862cac0f481e301a2133c06c80c50aaa12942b384a907ee0e040c98963030e39440e1847313b2062c0c68694830f23cc0c38bda8387002c21781e303d2133c06283f70702064c4b180d90aaa159c23981c3047a369c56341c3885e07a406b84cf01f20d441da81ab98f237e20c9c8ef128e061e0e183590bfa205a085cb09137e298207ac629032603d40fc826903dd03d60c9803d0216034406c80c50aaa29844e08b2b031a03d2085c193032e0e143148187007a07840f480a3084610d40d5831311be15e40b94033801600cc3408b4f137a271c4e08a67091a23ac5dd819703260e1408580e103df133c0f681e0821700f40818e51027e237406c81730b5e086a019c00b0c36188c1168b4d027a230c46088c514ce2cd4584819703260e9c1c285ab1a5e228411e81ef0482246c021810b006509060058167182a) (q (ReplayFast.packedGroup 6 0x188c4628b4915c6270428380390cfd029603685550062037406b8019014a1dcc07589e713e227a44f7898f1686216458984a90d020ee430d86230cae16a42d387bd02be16ea052c06d00c2155401880dd01ae006400281270d0219fc30d86230cae16a42d380a513ce27c44f4898f16862b8c42c84a90a021ef41dc815f950e355a052c555000a00c4030806d024e1a0431180d700323b04045848d0276024c05280a302bd022e4c98a170a021f0c3de84d90772022a0afc9031272077c1608361174d049e06b89bd138e2704533898f091a2d0c595813b09523b041dc8093030e0294051862305822e9c0ef40dd9a52057a047c0a90aaa0064002831b01ba124c04781c718ae1cf46c789d3024d071e00c80a901ba001418d80c3024f2d543b3812d0331023e24980050636155402d808f13a6096c0938d8f175a1d8c1308d2a811f016c18d8b5510e2333c1a78239011e1ed415840dd800a0c6c2aa8031110e04b40af873d1bf20d2c11a8447112e03743c98a4b16e2096c60c415f8ee603ac4f889ef0c9a2d0c58984a50952399c340845707723702054c01900620a4405481c701ae057a0e3c0751886303460588c316920eac1db845714ce27044a68d650d95057e002801902be03fe2238ce8815300641488555006200140ee80d701fe32bc09f8c0b0702230c452845714ce263c4f789df1d760d541ab82c103be07a42f880a911e903fe030806d01ae03fc0ed81c681ff1dcc075864d01fd076e38e872901ae1d0c1168695151e256c29781870c463a7c33f89bd138e299c4c7848d168604ec25484a5014602941c081df05820d841e441878d0226f44e38a67091a061c0f240ff81ae279c4f88a67131e12345a1813b095212941c0845713be0d541ab82c103d2029453d40198aaa00c4314801901fe076c56a82090952058c22c83b700ea29bc5ed8b4f19ee39420edc96f013b2d245958e69013a04f409f80fd01a22cf204ec06d0eea18743b987250166088c6c340198c5229843798b3b011226f44e389c10e4a01840368a67091a2d0c5958ad509521dcc1dc809d003204ec0f2818b8146024a07fc0ff0aaa0014388831b09261b9c3b18d8f13a60c6c0ed8183863637e40c1844881ff1554018809b073e03fa04dc62914c22cec4e389c10e4a2d0c595818b13b2026a07fc0ff0896077600286e7025a1d7c6fc86e70ebe0c6c0fc89d303b7275c5da80be81ff00142aa81db138a03fa0edc5550062001407f80d70e5a071e13181ab891a071c09d40ff825a0c6c373875f1bf207e44e980fe821301d4084409b81361a520bac3c50b2212a200ec77318ae27a400e856e82bf04b40d540ff86362e12018ca7f0aa600c400580750aaa03fc0af80e102ea06b4218841f01ae09f477f8d3519d6239c39481db041a065c1d9823c835b21940028b9e82eb25e43a381dd18ad057e2aa8031001601d404440ff8062002c07f815f007d03fe018800b082e00142aa80ff02be058406b8c43169222944e089ef0d0219fc3268d2c82c321d4005832d1bf62dec59783df16f218f40b0415f94c22d2c0af40ff806200142aa80e1064610dc05086e701fd057e03a80f503ae310a018c0310aa504ce1f485e1035900c60ba8075084e106c099855502be07f414981d5047a2f6c4c2803104da094c34081dd1a6907f60ba8075085e10ac0af8555082e0014353831b03fa030c69a8bd10e7a11446c74175884e106c099855502be05d414981d5047a2f6c4c2826d04a61dcc07589e913de216458987c30d0216a469742938f32376c22c896d162a2dd442c861b0c461f0c2d4865682eb10ac002812d0d4e05d418d825b07ba09845db8bac851f0d741af8b9684fb2d24595813f057e1dd2130c3d107ba0d3a099c15f000a10bc01f81330f3215520fec12d02ba07f20afc15f075a0f142aa8353074e106c0ea8175047a2f6c4c2826d04a61dcc4f889ef091a2c4c34081dd04c1094e3a28253041909b63ba8b3b13e2077424682619b1a03f409d42538d461a8412986810cfe34bc2d485a70f7a2efc2804253938226fc5dd88590a0229342d687bc82eb10ac0028555025a1a9c18d808102ea096c69580590d920ac2106c7410e8a1a520afc42f007e057c1d5807503aa00c433f8ebf1d3d07f618d8b551bf1057e217803f0aaa00140998747093e1dcc4f889ef091a2c4c07586810c9219341c1862303ba03f46c68c12826704b421586e706361a9c3af81f881371c646ce873f15e900c64e389c1091a2eec09e813f103e142404d801d1509001653f813314fe057c01880050786155403b81fd13e21dcc3ba86fd099e04fc5e888c508b61154490827102960d6c3528bc282bf29fc0188005078615540af820d04a301dc12884a8841b154c0af8077006200141e18555041a09464b6896f12422d24595826f10120bc43b9420d82be01dc0188005078615546148ddb12a207540ee820f18ae23141778e2282bf057c099c077006200141e185531b8612a44b6896f12e224845718b49162609c41378507026620220afc553000a01dc01883c302be25b44b7897112422b8c5a48b1304e209bc2838809027e04ce33f80e70b4e026c099415f800a00c42aa83c300ee30a40e483ef084e251c4b1847302be27c44f489ef124e2164589825104e107261c4838b04de3a543e1415f8ee6) (ReplayFast.packedGroup 6 0x1a740938a5682530c6c16f823704ee345c1d1830e824f1dd44f88b431ba6105c362831b04920ac411c82df05320c245b88286817f0c6c05f82e5046a08dc68b8df8817f0014090872b0eea27c45a1848d13ce2c04533831b082e049c1a880bf176a03643178ef313ae3bfc0f28819027e004c31683fd0325049e18d8bb71b1e060a090cde30636377a089c79f1a4d03fe07d8d5e81eb16040e6822081d7399c0e840c791b2031a069c3c3185212a41c583ef08e61eac4d3896481a3276c18840c7981e1eaa050c12b1c1e04a204ec4cf085e306a012c151004901365168b95140e2f6c0da87e7040605ac3d4403988da2f6a013c023094a36a46e5401995261a02002c5510aa6155401c809d004e002c00c804d000a29fc03a81030dfe278c64b81190e521c743a2864b0c9e231469887af15c621644c28876807300e404e802702fd027600c85551c4e001653f8553004e002c0028323007200642678c4319be32da01cc03914fd022e08186fe809b29fc0138005065a00642aa804d174632dc2aa8019009a2e8c01380050116203412c408b8aaa0064013800b00ea046445289ef1692270408182270c3901360028027007211143c9832d18ca006426780a1025638c40428a73050e154c0138019000a32dc32881a88073154c00c84cf004e02940054027804e29fa01ac32f16aa21c41a78b93074e0f145528ccf1a5608dc15886c5155a1b245f08be905320e6c7014027803200e40138035009a2d0c0758c02809b155400c8ba31326271c4f88a171d8228143b98d310aa61d144c28a790cfe1ebc3258876806b00640138035099e306a01ac5550032009c5d18039085e133c54488c5169222945718859138227bc3b987750e821d1402686a30d42154c53c8a4d1a922e42013c0270072006401a808b13e212345a18bc51b9a034c06380d08117155401c87750ee61bf40138ec1003200d4054809d145e1aec35c80f512da25bc4b88b4315c621645a48b1301fe04fc03685011d9a022a07fc039004e0274069855301161a042c487bc81eb155401c8773004e3b043ba86fd003200d40548a2f0d721aec04e8dcf1b9a12942548455077208f44a689fd01fe2f144e38a1701ea154a07fc019018e02cc69d89f68153118c0544035804e02742aa8039003210940758993138e27c450b8ec10ee61dd437e803501fd04265ed896f1b9d03fe00c8a2f0d761ae42a98a790cfe140407a864b1d9a0a2a07ac68114be1ef2075c419084a12345a18dcf17b625344fb8d6f016500d60138419084a155401c8019099e1ca438e80eb13e212345a1813b1b9e03ec01a40eb88c610642128241029a08f46e783ad12de2f445a4806d01bb023409d40278aaa00e400c84cf004e031603a83c51a6a04fc0628c0d17a223144c98a17051e2c2428387c3181e1aec37a4027813a006426780050636155401c80dd082e111c21f8bc5069e09844f88b930ee61cf407584890622009c1698b7105ae333a075c4170636118c2f48b5d00b603e414382d317c10376002855501021e4a06bc3dd1bb1020612d831b0256016413082971d4e055a02cc12b0102096c18d8d2b050e21743af869d046a1e1c5f084fb052e3b5c02c40d196ce01844fb40c5878a12344758b43027a06540fb8c6e813b154c21780390032133c5308bc5138d00e600c809d0aaa2e8c00280390db6179c474885f099e22c409a8c1b082e031424e84f8818b217c39c884d062a20b201cc09d085e00e204ec09d022603142aa801908c60344054c4a503e625bc394871d165602a40a640d18856031604e800501fe0c6c00c86e7024202d44e9879310e20d3c5c98255046e0b4c0ac800e816b0c6c09581f8815302a42f4828d16a502a603680b3011a031c5ae409d8aa6155404e81090aaa006404e80a90e5a00143ba872d085a279c4f889ef131e2c045a18b13095212943a9845b08aa277c1aa835905860b2c40a8569018e0086386802081531cb421681f2813b006404e84cf014b36fc530409d803200146a5831b043604ac09289d316e2003c11b8246806323cc4fc80308033006453f408f87162f6c4a387af12c61e7c23940898ee61dd43a3880d0e5a2e7a01fc48d168600cc6c040398aaa02744b78209094a12a40b18459076e06744a68033114a27bc10840339cd202d4103401d845a2f6a00cc5530aaa006400580750072007406b8c4319d623145a488a50c36188c57189c113de141c33f85a7147500762aa8019007200fc00e800b00ea02240d6401d801601d4044874712f234d43b9801d03b227c401988eb1a9d00fe2aa80390032002c047803f00ea18a453080f5169e27040a8810101fa3182047c0390aaa1d1c00c800b00ea00144bc8c570c52035c22281608073006400580750aaa02240704031992a07aa00cc0310aaa00e400c839f011e029408080fd0152034400e82f3181502a6542852f1b02261c4b6896f12e22b8c5958b130a0e1dcc33f86bb0b4e13da052c13d169e2d34462861b0c46195c571822a811f023c06280fd16ba04ec22c8453169222944b789ef1b0212a43b98775130a0ee411e8252811f018403680b30a5e36044c3896f16561dcc1298774803300e400c8031007e0e7c2aa4039806202a401c8075078a05d42548c0d03b22c6a01cc0a90aaa00c404780d701ba0294675813f0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x2d244528427083625bc4f78dcf054f08f4152c7730eea06b410642a3888e08d414a80d6853f2e4c1848ea7053b111c5e3429586360c120b7c25d01621ba40b740b197260c6c1a7887106360d3c378829701620b7411b80f08527111436e8c7a8523111419184bd14e60a5c16e823704e631c4078428f888a259c191848305fe29cc14b87f71d4e1d8c6608546800b399400241cf839e0012076c0ed000906460c880048287050c002420b84160012083c1070009069e0d38004805300a4002428d856a0012091c12300090a2e61d8004850b2994002427f927a001205bc0b7000909f62888004817b02f4002427792260012136ccf100090956376800481e703cc002425395b60012124c8fb000908fe11f800480ab0154002416d82da0012123c7010009090e3d9800484772c4400242318a060012065c0cb000908ae4d68004844f2ff4002422395ce0012110cc89000908462998004841313ac002420788660012078c0f1000907f65e7800483ef267400241f38ae600120f5cbf70009077e44c800483bb14ac00240d981b2001206dc0db0009076e296800483b3132400241d38c3e00120e8c6170009033606680048193032400241cd8996001206ac0d50009071e266800481bf037c00241bb8c4a00120d7c627000906b6393800483571c7c00241a98e3600120d1c72f0009067e2988004832714dc00241878a6a00120bbc72b0009058610e821f182205dc31b402f800a03cc19881611bf2345c10b802f1839058600280f306622d8457b8ea682530cc4695828715ee2d840944097800a18bc482871f0e622a3c11e87e703763a3c40b408986622bdc5b1402b800a014c005802b01b2189c750402b800a014c0058075012e03640158c43114a27bc0028029011221ec5cf402b800a0364029800b00ea025c19d886f0e9a2e7c317872d086e32644618a67131e2a5c67b81e903ca0b2c5fe853502a608c42fd802b1219014e002809700a605840b189c11da105fe03a819682c700145a48b2b160a067c393889c82c300140298627012e05845408681138e12345a18ddb0a65058600280530c4e025c540803f807e26a205fc6d7017d02e60028bdb12220b2c28481a7099608c2029c005012e157c0b080d9030e11642298057082e10ac217842700a62f6c11e807502fe02e202bc00508a6116423080d900ae0fa42f080950c2a06240bc81631599015e002845301b2001403a8135076e015a0c3c00501b205842af80970222105c215842f084e106c0c1805282eb08f40ba405390e60fa42f08eb10c722b345b7831900a60a141724183800a01d45e88057833a015c0bfc727041a315a088c00501b204420bac0050ede29941064111800a2d740888c0b094a03f4080872700da25bc2978173841a27aa0b1c0050e562c144b784a901da277c02bc057017300144da80b882c300142af809702c211642298173084e058a0b9c00501b200fc4f887750ee61c9c106823d06a20ee40de8c0c82c300142af809702b6109c20d8161075a058e299823d114a27bc1c34161800a129c13c896f16922cac0cf8e1882b7001406c803f18162d744f8806d0eea1dcc393822282b3185456681e503621dea05fca5705c20b9434e871506f1025e05f8097000a049c397800b01b63bfa093c3231b3e0014396800b00ea036c093862519a226f44e389c1152e12345dd8cb9026e13340ac80410a0d05660028535014e2f5a093c481064621bc44684c314e610140b14097800a02fc04b8c3b000a056c3738127012e02fc0a78a5313e210ac0b0414f892619943b1885a824f001404b80bf01b610b409e8a5302b2279c5338127050a056c0b980050bc2053c0d74127812e02fc0ad812713ad05ce3128b7e824f001439780db085a294c4f3898f058e0a244f88b43024e05843ae415b817e021c04bc327042e29ac04b8283176e04b40a8cb6317d20a943f64097800a085c5358327017e036c396842d012e18946688ceb137a271c4c7848d03560b1c09d8493051230b204bc00515020c9c05f82170df605cc0a8842d0e5a29ac37180db0c5e112c096809708a22b546448e6312d601844c781a30179025e6c78b6317d20a941538b9304fe09dc04b800f069e17540ad876906f905ce002807502420f1446280cb16122b8c42c81950a1201142d784cb099205d40b986bf0f8505ce547895311be27cc0b98341071e22aa0bac005078a036c2168134810f0014215872f01b6294c4f389f1131e12345a1813b094a12a416381a307ea0e0404341638cc63b520b0c0050e5e036c0d5802882bf17844398eb1159a04b46da4159800a02fc52989f1168610ac6c4415794a600120a8c005017e10b439680db04c2121c6c4896b12de263c5a482c7051205443ac8b6282a3001405f80db1af1053e0a78ef2827b1cb44da8120826b01d4606412986222f845db823b1a2d04860028075193102fe0028121017e038418d8b5510e20d3c5c9812905be0b9414c8bb501b2275c09a896f1692310c5b88cce826b105c6e984a9050e0f145b84129847208dc68b875f1bf102fe00280bf0902048439581d302522ed414b89d7069e2e4c06c862f026a1cf4362830b0ed6180c15889e70472299c12181e503623aca09ac31b1a21049e002872b15aa13ac74d40bf800a0484395831b017e1b140948bb513ae) (ReplayFast.packedGroup 6 0x224437287df00361ce410a85d7047503f65448c1b16922294213841b12de27bc01182a6816f02dc11f8673092604c205bc767016e217c55387130fe62bac10a8dee81bb0a7441440b78bc6217c50886e5003501ce1e08073175604fc5e881d303a223145a48b091382065433f85ab03f6195a051c03702160014005855902e201cc09f8b49114a27044f7867f0286191c0988483090a19fc3278101113900de0028037156101ee6368b2f038500de2ac80ff006d01ae4e08049835e1a0201bc1710ab20374035813b027e08ac01b80490e8e03f454280b6809300dc5eb81af163601ec0d481ad035e028c02481e51bd223fc34a8b2b13b1012603d81a9035a06bc20d8049093e0ffc107407b835e029c03d4049835e028c053814512d625bc4b88a67152e2cac58981e1033e061c4ec867d0b1e3a7c0244145835e129c254845d084e08f40a281ad0352083e34a844f13b105160d780f0816f02dc4f88b431bda097c25384a908ba075207bc1430f5e08b40d4877081bb01ac085800b01c215640b88bab00e6074c0e8813f169222944e089ef0cfe19340a2406b82e2001407b8463154e1bec03581ad041e03745a488a512de27bc1ff8ac681bb08ac06e420f80d6118c02489d90e8627c413c820f04bf0ea40ea406b8eea26e44f8806b091a2d0c107813b0046090e04681d481ef00140858ba3151a002c0398029000a2a34222831d154e242c5da80f705c20b7413687051365090621682ca810706ec4d4848d1686083c0418023031710742148bda821700145588177031605c412081770215090600581b78eea012e21781771e12279c4f88a67152e2c045a18f0b03ca061c40c8ad50952012c05583fd0bfa06da0c5c1770316002c217817104c6083e2468b430106009a0dbc3810625062e0bb810b02e3001454640398e8608b401c8b3082df04941ce40a1824a0284007414982ee2cea002c55b000a156408ac17706d9042e03989b880431cb47848a67131e2c046038e8b044a0b1c12180210ad1041e22884631b1d040633f86810c96074c4d740f18d022a640c340d386361d7c14f8d2a81a322944f7815680bf276402f40b793b201243b8405f8eea01260d681a9151d005e432828e800b156c0248005002e02dc4f881430ee6052402f40b7878603642468b43016e0ab202fc3c301b21d0469887af041e2c3415640178ab206bc6dc80d9000a005c2ac81af009203441e180d30d261a3c02f877304f227c44f48b4310b212a4155841b011e040202fc0d9000a005c2ac81af009203441e180f100d6017c07f813b01a61a3c5d586bd0d72024c13580a3014e04045068a1714ce2a5c5a181e1030e067c15581070b1e2352080c00500920f0c3e140d38786034c3e18a131656050c080877281a7034c0e7810081a71dcc54589f10b522d0c0694101945e06a4383807b80f61dd207fc1af193d03c609f89b918ae231445281ad035224844f7814b145d03461e181af01b2113c0a187750ee606a451786bd01a201ac34089c7124e2d0c13584a91b9e2b0a068c13f1bae052a034c00b00e60f1c06c804f027e23144528b09124227bc3b781ad034606a402ec01f032d005e00280d9002e15640d78bab001611846134017800a15640d7801700920f0c02e80d1025a01a2068c3c3017706bc5ab4069882e10ac190889b0daa0a6c63a80f704da02ea02ec65102e101260028559035e03645d5800a802f06bc06c8bab00160f0c00b8049027e08ac09d805f00ba12a44b5896f14ce2cac0f2814303161dca02ec0d9035e2eac0058049027e017c09d822b0786109c20d805d03aa2f6c54280a700d208b40d6814300f704540c340698ee62a2c13c89e713d220ec74f8a9710b23b340cf405d88ba309a024cb49114a25bc4e089ef185219f441e8772802f0f0c231865318522f4413c81ad035225bc0358743169203745474005800a1bba009ca571d4e0a6407840058ab206bc009805d163600140d6806901b206bc0248ddb05561294229823d041a1dcc54589e713e2299c24681e50276028c085400581b206bc02489b5027e04ec07e810116b236042528a8505e6005c002405d81b206bc024807b035a034422c805c81a303640d780490836109c11e820d117101ee06c81af009226d409f813b01fa04040688ddb08b225ac74b8a9700f6005c0c940d183aa2a1400b825f032501a606c81af0552012202ec3ad16e901260058ceb0d0201a402e89c713821234595813b01fa14bc1524013802601242ac81af01b2034421581a302de03fc4b5897114ce263c54b8b1303ca0b1c0c3867d0bee0fec05640ff88560aac25284a9075a066c1fb83f515420792068c5490636004c09680490ab2034407f8df916be0a8a0b7c42b034605bc533898f152e0794163818707f617ec056416f92d6279c0758240802701242ac823f0636004c3b380ff16be0344151848881ff0c6c0d780d91d2e1a0422889c7091a05bc0e08be8802706bc06c86511436118c5b98191137a271c74b83ad14ce2a5c44f8b4319c203fc252807b03aa004c00b899903c2064c0cf81b70352146a024c55901c20c8c65b80490646111414984bb14e60a5c753875f088a0c8c25d8a7302de22a2156cddb0556129c2298bda85570ee421384a881a30c6c068816f97260a740b7429f86360a7a154ca891836)) (q (ReplayFast.packedGroup 6 0x79454b82270066000402184930079010e0008033000a00dc2178043075a03b4036806100ea001c53089bf10b226ec51689bd160200f4228805f012e06e43cf87810f79017e2ba87a10c9a35847024043800e29844e38b43095200da01ec759025a022201bc005006600040058075006e036c0938ccd118a032c70f8d3315c616bc0218945071a35b201bc0d9000200cc240832b006e21e422284bd074e00f43ab812d0ce60994150816f17920a5c1ca86d101ea1eda01ec005000e06bc00580750d0226f44e389c1137e12344758bbb10b204dc6a781951ab6055414285070f8627543e2803d071e1afc15b803f8c92069201bc00b000a02940034033807e00cc02f800a8067001401b80770066046446289211ca6036c6858ae31612230c4c78a67078e069c0318c0f0a1232a446d81d9182e01cc0f281db185501ce06d841f04fa2324679403f8066001401b807702322d244b78d47007d017e01b8033000a01dc08c88c512420f0c137824f04e2040c22f8b8d06b6342c57188c1172a075446f805f01ce305a02fc45f02062f2c5d481fe807f00cc01b800500ee0464462892115c62c2400583c7034e018c14285071952303c0cb827106c208cc140890c806f00cc0008005006e001c0578c83007d00de01981031c1e000420b80370186032406a80db000e02bc6418681169e271c5a1810110c20cc405f40378066040c000800711c604ea019c0d9000a001c0d78e2f0066002c01b8007000a06bc34089c700e62f14000803300160c9c141848910c21d6402f854b18fd01ce00280070066002c0d78681138e123446389c117762d0c4de8a6708c601cc25183ad04ce01b40e3850880e7001c0008759006e06bc34089c7091a070402fc0010066002c215832705061bc402f8b931b25017e0008033001610ac20b832705060d3c14b8871081a0b740df826d00fa09d41398dc6806f00140038033001606bc34089c7091a231c5a189bd16022a5c533842f180e08940f281b3017a06ac01b805f094603b41d6826717b6071c4cb851b033d017e0d9842f000a231c22d81f1026e01b40598c1714422d4201bc033001610bc01b805f0bd101a600281d9038e002c217894d1c0a02347858cb3026d017e00583ad08c63c24217800500c201b45838266806f002c2318f09085e0014251896b12da25bc5338a9710b22d240f28c07118e06cc05e81ab13aa38fc0f58b87033d00ce06c8007000202bc1e2800500ea06bc34089bd138e299c24688eb026e06546ad81ed011a05a40ea81e4800f157c000c0d9000e00041e1800500ee370c4dc813f17a206b40d488c5114a0fbc49089ef029609bc138869507120d6c11e4001800e0004002816312de0aac6ed802d114a27bc152823d08a6106c0ad402d9bb6001401982111b0100060008007006e00b409f89b918ae23145a488a5035a06a439e885912de27bc155805f00ce124c023866510c6203c4ff8bc90cb203bc2e0858280cf0aac73389d9045a1a545ed841b01d5017e00283c5026a31f43e1841b011d00b60028007010e0c6c000802b04da00dc02d807500c201b402f81af039e1a044e389c1091a2cac09d877301f21cf40498df901320f742238235112e003c180869d005a1e545d8405f800a01d402d8001006e017c249812d10c6199410f816102f2304436687f50741017e0028001005609b40038087006e001403a805b063604b40de834b07ba111c11a889701a60c6418084fd0d3a20cc5668795105d012e59d8a430eea074c0e8864f13e2304c24680728003012c4dc81a9035a315c0008a2f000a04fc4628ae318ae000e35d85068003001409f88a513de2314571808b00be00040018230809700140368007014627c40458773142e264c03481a9035a012c03388c31692299c4b782ab1b9e28bc002806100da305c35d86b90a023b343e181db04ce078420d8e0480cf1cf403481a9035a00140038087006e01cc0e089f9145e066435d86b906a214047668066814700142468b43178a04ec6e782428117001c2318069035206b44ec805f0f5e023409d8b5d1692109c20d810880d3001c00282690eea109c20d89f1091a2d0c0398dd08097001c0628004802f001403a813f118a2294584892115c627bc0cb82850ede1d0400f4007806e001c0708005001601d4034802b01e611141968017008f06bc675401790f62232003c005001601d409f88c515c634e40e68507034e22944f78b09002e01a469988d9128a011c31582570352245c3b780070e121c1c4644017801600dc00b8e0f10ca012c0d182588097001403a808a802f00140058075027e23145718d39039a069c45289ef11822e544618a97006e0c8c4dc80290352076c00b814d19d6023443d804b08a205b2025c445052212f40ae8a7307ae02c4454403781b200dc0bb87750146012a01bc0d9000a00dc00540a382ee028c005877513e22d0c6e780fb0192035408086ff011a0dbc07f41019b9e001403080b316ce03fe0be8dcc81f7028c005800502ee1dd44f88b431b9e12341348073031502de01b8004814700140bb80d91dfd01ce002813b01f6363201bc1771dfd009e0f482010325008e16380ad030d001606c80048037008c046836f02fa009a002c0051562001401b8559014605c4039810b016e03f433981390262178c42f84510916) (ReplayFast.packedGroup 6 0x6c00283c100220944008801b002e0f04002807701b2310c213841b118a2294584892115c627bc01e824d02e9004600b801b0782001403b800301b2043462188c5124209bc125801f0022000c2498665000221cc3b3812d116a248c62e8be9159a0b3c55b401f800a005c03b80d91886231449083c104de2b8c584842708362ef200dc0011502005c002800300a6006c000813307d217840128017000a000c02980c302ee06da00dc0011502005c002800300a6030c00f801100ea04fc45289ef0002094c00d80570221004600b800500ea04fc45289ef169225bc60581350052115c1db8010803f005c002800300a6000400f85e107d204cc217802590e63ac400180010bc2125c566868316de05e47658218803f000454080170836109c002800300a6030c00f8017000a01d409f88a513de060c010c459054d007e18d8417002e00140018053085e109c20d801f050600ba00fc017000a000c02980c300ea04fc45289ef169225bc00d80290021006e00080030dce053a008c017025e2f6c11687728007007c00180db000a01dc09f8b491382230c5338011002e006c605867f035e07d40f2401f805a004400181a301b6012a008c00301b600445448b4912de351400b40118abe000c00880db000a01dc068813e802300040088a810006005c215801f13ae1c4c3f988730ece2844109401f8006005c05480048037000c2158016802707642844011802e000c06d842d1836004400b8003085a1cb406d8005002601dc09f88c31692299c4c78a9712de09041638207003e12841d4800301b63c24112801a803f004c008801708b6115400180db000a01dc09f88c3131e081c396842d058e090454b8f09003701a414640138002005c001842d01b6001454080a902ae00844f34011802e000c216872d01b6001403a8121118623145a4898f15c625bc008810308be32945c68ef907560f0405c4011800a000c09e80011502000c06d8005002e0484461898f040e2d244b7842d0782128422d845516da27cc228872d048208a409e807500222c04533800110fa2af43f080011e1209147854011802e000c21680db0bd1000e06c8017002600941da83a9000a01dc09f8b491382230c54b8a67003e06bc5c0800303ca145c0d981b5048e2532001c0110036000c0008ae90fe61b7c00f8013013e005c00280770bae06443e3849a804b004400d800300022ba43f9874b000a004c03b8017027e2d244b7809f004a117c00f84a1082e20b4414859d0f8e095453a402586421d5c0d08ae88023009406a801f002e06ec009800500ee1a040088b4e804b004c00f8083002d007e001855e8037000c009800500ee157c3288190802300444e34013805a000e06c800280232d0c00d40038026005c00880fd000a01dc4dc81a91a8200a409f88c515c6000c51740138026007c002816300d5007e0088025003e004c18d800110be0fa410d812b024a2dc400789d70e2608dc3f98bb50a820a1c49282e6804b007c0088177004a26d454440258002086c4da81c0803f004c0028075008d004e00880130002275c3f988690eb619844298a11053a2b3449f4013802e004c008809d02ee0004104821a8027001403a8029016e005c09f8b4912de315c009845f18360834253841b0339004e39e801700020044330885b08a212242538447112e0142008c01101b2001403b801708c617a45e880291a820d4c1d4822d08362f6a008c0d9003e383c18d801708c600040028025027e17a401488c3118223144528417152e2e5457189ef137206a40a6816d01f2023400880130ebe02d4007829900550096000802507d2007c707801708c6016c00089d7176a0c6c00b80d3005603e40508b5d046e105c16e402b86362f844928b62804b005c231800500ea04fc2f48bd111862304462835307562e545718029152e001403a801708c6106c0ea8bdb02da2444046822f038e0092014c1ad1371007e0bb801708c6001406c8f0915aa082c217822112d61f8c3f28b5d00da2a5c6508186802f005c06d8005001601d4023855f000a005c00580750051005e01581af01b2002c00f8bab066a00cc2228001002e01ea00fc033002e00ac00280e10d02058c4e04017805602bc005800500ea000406c81af002e0e9c0198875088a043c5f384bf18860964081807108a2230c46088c514ce2e5459a8ae30a12141c01b8d090d3e07aa00bc00b005606bc06c80af000a01d4000803310ea043c5f38c4304b2230c4628a971612248400b827f02fe06a400f403381b200ac00580a5000900ae0008881005632fc19a80d90066000401589090016001462188a513de23144908b09110201d40bd876f02ee11140e2803d074e12fc4668b2f090a051c57586331166202a01ec1a9035a0172015c00b006600ac4cd88a513de157c0278772806f07840c781fe80670004440802b173e383c12c402d80022a02015c001110200045f34007888231e43784001800e000406c80468003001401580750016001c0008c830d02271c2468b43005900ae0028007006600dc01e80db005601dc6e1813f078638cc20c8425118a2f4442c81c90f8620ec0cd402b807a001401980f3005500f606c8007000a00f403b8046807b00041908037006600f414181e6807b001c0dd8ceb000e06ec0028a61137a299c01b842f03d2))) (q (q (ReplayFast.packedGroup 6 0x33cc00789af019a145a003c039000e000c0d78b3b0d02073c0d489c713822d0c59580670ee5001e0018019015e002c00e8001078e00140d7802d00f21a0400389bd138e27044df88eb177621646ad819502aa141c14289d50f8a00943e1804512361afc01f402d8032156a013c28b0005001e6a68c37000d0076002803d088a006443c801d015e2e245f2848106d62cba00ec55f0033001400181af0d02270459580191882038200cc00100160f1c00181af0d0226fc42c87c30f3e00943e289d513822eec4e388eb137a0014328801b00f2356c1428d4d032a055415b81670349003e4b08438800300e40008747001d005e5dd88e6800300e40018001000a005c070842b035e037c0d1868100aa26f422e845714ce263c54b80270595005e00181af0002037c0d18043000a08fc50d800b003626f44e089bf01e2299c4c78a97165621642d8819304fe001c00c83e510ea005c25e841719fa145c0f4837f015a08041644017834608fc00581af1436270459580df137a299c54b827f000e064c0e389c7113e03c432884511a3e029c3b581f70e862a3c00b8a850082213a00cc76b004a0072003c0df0bdd00060008011005e00140218063008e0a6400380190539001e0238299005e010c0ae81ef006d00060038003006a01540018035035e1a044e08b2b00021dcc41c806d1892012a000c007000606bc01a800508c6286c58f89c71686128c00d83a700b201940004007800e04b420b8003035e00d4021800f0e7a37e411a8037008e01b400d8e97005a0204032406d8e7a010c08380650059003e00181af1171001e01a84270836105c00181af143626ec51689c117762cac01a846300061944021802f003601b439e873f000e02040328a5718ea1a7412e8be105320a5c0078261046e00ca003c9bf10b227045dd83c5004a31244ea800680db3ae442387a30ed606a40034069836a1fac1018cc703c500d60028035088a010c034802f18f638c41eb8037052a011c1434069888a010c39e806902de1e1c0178bb5008e01947188a571d5e1a7201ac003000a38840704019972631e45f040078f3e25340898985039a2932002c039000600d400d800b000e001439680df1e12000c00c868101e21f8c3f287e7137a26fc5338a97160221646b281e503d2089c40e80ab02a6146c4ca89a1068e00943c44007886e00160028007001201b41e0800314c2271c5a1898c80db001c5408005000600d60dd8177085e006453089c116561dac41a818c8003000401a406b800229c2034c001040901960008cca8013000400440638002134a030c00111f1017e0008bc080bb00046bf405b80022eba02bc0010239014e0008aec80a30004197404f80020c7a026c0010671012e0008aa4808f000403f404380020c9201ec001066500e60008562806f00045be403380022f8a018c001065100be000811e805b00045b4402b80020502014c00101c5007e0008a5c802f01bc0328a84802300046658117063e31e40fc4007800a000c0dd8681138e2d0c34b8001000600140dd8007085e004434089c71686005c58f84a3074e0f0c55280911996096c09440178002001c08d8003000a06ec21780110d0226fc42c89bd1602114422e8457002e0f0c3bb8088802f00a40ef89d50f86023c0d589048023000c04d8004800f00146a58002800b00040058003037600141998017003e32fc43f8177003229843f287e7137a27045338b0116562eec40e876b0e8e1574003807900220a14018401f8002007c2b1402981da324200fc0170006002c0dd800502ee22145308019173e26fc3f187e5078e357200bc003037602bc0bb80c1003600a400580030376001405781770032286c4e388eb0c0620d4003801f00f23532003c001002e047c44a847b000d00a600180af02ee00140dd800b143626f4580881d00321f9c3f287e3137e21644dd8a2d13822cac58986510c5a077c3c18c3304921d0c01c8835044605ac1d98ead072100160008563000603a40024025876633ba00dc0010ab9001600084170666001424084bb17ca006c48483db10fe0a5c0bb8a61159e2bd200dc001000a105c1998481097600941d38be5084610d4784800b00362214441868100f226f44e389c1137e30e453388eb177621640ca81970a0e27543e187c5071e01140eb881304fa03c200dc01b10dd0096000811b14e6021412d827b19962dda00fcf09143627045dd89c711d626ec328807900222364026401b80021bdc2ae401780020f94199811f1c622f4a008c17700f20a141168602800b3c240018149015d000e2b080018002000c00281af00ee0364675400180022a0400181f30009000e2af80030036004400b842b00560092001c0030022005c00280f300a5006e00b8011085600140908b4912de000c0798c7700a500462af801b0022007c014802b80021784001800500ee036409f88c3114a299c4f782531882199404a81810c2a05640bc849107c20622014c417003e000400885e10006001400d801700ee0364217813f10e6229475889ef159a1a0c62081390e72123a00fc0110036007c012c017000a01dc001800101b204fc45289ef04a617640af401f8022006c00085e10006001400b807701b210bc09f887302be230c5a488a51d6211442498a9712de27bc30a89d904fe07f44514011802e) (ReplayFast.packedGroup 5 0x6c03c80010006001c00883c7000a19cc009848500ae087c0b281af1651001e0018001002600e4002886b000e19cc0078485001a048a009c039000606bc3408035002300040028011090a01343398057002621b444684e309860da416c40138006004408a8018802300440108013000606bc20d84270d02271c4e08b43165600e46ed82a6804300842158012804300040218005025a124c0168013082e1d9c6c78be900ca097452b869c8027000c01e80118006004454081af0046106c21380030d022704595801300422dd2011c00300222a040d780550d02114c4e389c116862cac2548013833a0a92008c00100060014249812d008606bc3b3803115022d8c06f842b03460a246868680800b00e4001828b0036000c0088079000a0f1c01481af00261a044e389c1137e23ac5dd88591a9a141c14287c30f8a1afc011802a800b00e40148005000600440d78681006b00ec00d402b80020f1c0634029806a00e2008c0370032004401c800308be06bc02a8681020a106c4e081cf033a05ca008c003006e00441e281af0092271c4e08b43165600a46248b3b002e073c3b981a90d721eba014c00100a21d5c1418217091205440158adc80230004013805110be00a41e985d1053a0a5c00882da806f000c01b8035015d00de0018037085e00f61e280ba806f2a0401ac11500050056137826b002a08ca00bc2ab1a42129a009c155002e004a018c00100a2124c09689d7005b00043ae80e4805300040138043003e011c14389d717261fcc38980dc804f000411b8239046a33743b18198804b00a402f402390ce1e2a00cc001009a32da007c001090a00c4030812d17ca087c1b4839705b1001e01e8cbe800b00f443a89cb088a13141ed840d0309000600c8005000e0004001801d001e2fc200ec42b0011006600280070002002401c8157003227c45a18a35001100660028003000e000400480df085606bc22b81a302ae279c4c78a9704ee1924011400f92e22c4c02440018072000c0008005078206bc3408c4d16ea270420d842708ba2cac5ed89d901ed001601c8027003600e4001800100160014222800710ea00f45698651111e01e454189bd138e27040d78a6711d6227c5dd88d91a9a069c28481d900320e9c25e84511a3e010460b8203031e078c0f0800f019a07741f985ff18290066000800b00f20014222800710ea00f45698a8313822eec28481d9050a069c4e388eb1a9a23644dd8a2d1656227c4de8a9714ce06bc3288195032e05ac0b381eb003200740f280cd03ba33cc60a80690bfd00760038005001e075c1f981fd0396395c3d44019801606540b58469019e)) (q (ReplayFast.packedGroup 3 0xdcc54f40058006003c00589c713822d0c5958039007e004c008802500560a9a001c00b137a271c5a18003000a00ec533800901be079400981b108a201aa001c009000600e2003c017000d00160038005003901161558006800300045174043800a035a020c0010331002600280088007001c11f8002807f376c003403d80021d9a01dc0010ce500de0008492806b00141ee4031800a014a016c005009500ae20d80068053114c00340258772001a011c42b000d00861e18006803306bc0014013894a001a008c4a7000d003e22f8006801b00040028493025a0174027805b004a087a005c6810005001e00580058022) (q (ReplayFast.packedGroup 2 0x1601b803d0076013c006816f0061000e01c80030016271c4e08b431656011401f82a7005200ac00940018006001401c800b13822cac0ab89c11656271c00481430eea1dcc0d480010d7a00845a18927008a001c48880148013013c01e802f005a009c0208035008600cc12d806500360ac435782e5003e) (ReplayFast.packedGroup 0 0xc80010006001402b803b006e08740d8802301be079453389bd0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700171 : (runProg 6 (evenMask 217) (s700171,get4 s700171 0) p700171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  intro h14 h16 h24 h39 h40 h44 h64 h80 h104 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3146,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z3852,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1474 89),(R u105 Z2303 105)⟩,⟨⟨Z175,Z3309,Z175,Z175⟩,Z1027,Z1587,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z306,Z3456,Z306,Z306⟩,Z1183,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u49 Z2687 49)⟩,⟨⟨Z556,Z3644,Z556,Z556⟩,(R u25 Z1342 25),(R u105 Z2106 105),Z2958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3191,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,Z3871,Z776,Z776⟩,Z1509,Z2341⟩,⟨⟨(R u1 Z201 1),Z3328,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1078,(R (R Z1627 u16 16) u24 24),(R u49 Z2527 49)⟩,⟨⟨Z340,Z3510,Z340,Z340⟩,Z1231,(R u103 Z1911 103),Z2743⟩,⟨⟨Z600,Z3677,Z600,Z600⟩,(R u89 Z1382 89),(R u105 Z2153 105),Z3005⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3233 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z3908,Z927,Z927⟩,Z1537,(R Z2379 u78 78)⟩,⟨⟨Z244,Z3392,Z244,Z244⟩,(R Z1116 u24 24),(R Z1656 u80 80),(R u49 Z2591 49)⟩,⟨⟨(R u104 Z383 104),Z3542,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u25 Z1256 25),(R u104 (R u103 Z2005 103) 104),Z2791⟩,⟨⟨Z638,Z3761,Z638,Z638⟩,Z1411,(R u105 Z2212 105),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨Z148,Z3292,Z148,Z148⟩,(R Z986 u81 81),Z1562,(R u103 Z2416 103)⟩,⟨⟨Z270,Z3430,Z270,Z270⟩,(R Z1145 u118 118),Z1756,(R u116 Z2666 116)⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3601,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,(R u25 Z1296 25),(R u104 (R u103 Z2065 103) 104),(R u103 Z2830 103)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z3821,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1436,Z2268,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3156 u121 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z761,Z3856,Z761,Z761⟩,(R u89 Z1484 89),(R u105 Z2314 105)⟩,⟨⟨Z179,Z3316,Z179,Z179⟩,Z1042,Z1594,(R u104 Z2475 104)⟩,⟨⟨(R Z322 u39 39),Z3465,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1187,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u49 Z2694 49)⟩,⟨⟨(R Z564 u73 73),Z3652,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1352 25),(R u41 Z2123 41),(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3206 u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z896,Z3877,Z896,Z896⟩,Z1513,(R u14 Z2345 14)⟩,⟨⟨(R u1 Z211 1),Z3333,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1089 u81 81),(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2531 49)⟩,⟨⟨(R u103 Z344 103),Z3521,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1235,Z1930,Z2747⟩,⟨⟨(R Z614 u80 80),Z3701,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1399,(R u41 Z2182 41),(R Z3023 u57 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z933 u81 81),Z3915,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1549 u78 78),Z2385⟩,⟨⟨Z251,Z3397,Z251,Z251⟩,Z1120,Z1723,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨(R u104 Z392 104),Z3557,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u89 Z1272 89),(R u104 (R u103 Z2011 103) 104),(R Z2813 u39 39)⟩,⟨⟨Z660,Z3765,Z660,Z660⟩,Z1418,Z2256,Z3081⟩⟩,⟨⟨⟨Z152,Z3296,Z152,Z152⟩,Z1003,Z1569,(R u103 Z2423 103)⟩,⟨⟨Z285,Z3437,Z285,Z285⟩,Z1159,(R Z1762 u97 97),(R u116 Z2670 116)⟩,⟨⟨Z518,Z3614,Z518,Z518⟩,(R u89 Z1315 89),(R u104 Z2071 104),Z2840⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z3828,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,Z1440,Z2272,Z3119⟩⟩⟩,⟨⟨⟨⟨Z35,Z3175,Z35,Z35⟩,⟨Z767,Z3861,Z767,Z767⟩,(R u89 Z1491 89),(R u105 Z2321 105)⟩,⟨⟨Z184,Z3320,Z184,Z184⟩,Z1056,Z1598,(R u49 Z2491 49)⟩,⟨⟨Z329,Z3493,Z329,Z329⟩,Z1196,Z1880,(R u113 Z2718 113)⟩,⟨⟨Z579,Z3658,Z579,Z579⟩,Z1366,(R u41 Z2127 41),Z2985⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3210 u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u17 17),Z3893,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u14 Z1517 14),Z2357⟩,⟨⟨(R u65 Z221 65),Z3341,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1095,Z1641,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z353,Z3528,Z353,Z353⟩,Z1240,(R Z1946 u40 40),Z2751⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,Z1403,(R u41 Z2186 41),Z3032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3253,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,Z1553,Z2392⟩,⟨⟨(R u14 Z258 14),Z3415,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1124,Z1727,(R u113 Z2616 113)⟩,⟨⟨(R u14 Z470 14),Z3568,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1288,(R u104 (R u103 Z2057 103) 104),(R u103 Z2819 103)⟩,⟨⟨(R u14 Z678 14),Z3773,(R u14 Z678 14),(R u14 Z678 14)⟩,Z1428,Z2260,Z3088⟩⟩,⟨⟨⟨Z157,Z3301,Z157,Z157⟩,(R (R Z1015 u24 24) u52 52),Z1575,Z2427⟩,⟨⟨(R Z295 u78 78),Z3445,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1167,Z1775,(R u116 Z2674 116)⟩,⟨⟨(R Z536 u9 9),Z3618,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1319 89),(R u104 Z2076 104),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z738,Z3832,Z738,Z738⟩,(R u25 Z1453 25),(R u41 Z2283 41),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3182 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),Z3866,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1502,Z2332⟩,⟨⟨Z194,Z3324,Z194,Z194⟩,Z1071,Z1602,(R u113 Z2507 113)⟩,⟨⟨(R u103 Z333 103),Z3503,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1200,(R (R Z1894 u33 33) u39 39),Z2736⟩,⟨⟨Z593,Z3668,Z593,Z593⟩,(R u89 Z1378 89),(R u105 Z2147 105),(R Z2993 u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3229,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z922,Z3902,Z922,Z922⟩,Z1522,Z2367⟩,⟨⟨(R u65 Z232 65),Z3375,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1105,Z1650,(R u49 Z2586 49)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3534,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1244,(R u104 Z1951 104),Z2757⟩,⟨⟨(R u14 Z627 14),Z3756,(R u14 Z627 14),(R u14 Z627 14)⟩,Z1407,(R u105 Z2199 105),(R Z3051 u121 121)⟩⟩,⟨⟨⟨Z139,Z3261,Z139,Z139⟩,Z967,Z1558,Z2411⟩,⟨⟨(R u14 Z262 14),Z3422,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1138,(R Z1737 u33 33),(R u116 Z2662 116)⟩,⟨⟨(R Z483 u9 9),Z3582,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1292 25),(R u104 (R u103 Z2061 103) 104),(R u103 Z2823 103)⟩,⟨⟨(R u14 Z689 14),Z3810,(R u14 Z689 14),(R u14 Z689 14)⟩,Z1432,Z2264,Z3094⟩⟩,⟨⟨⟨Z161,Z3305,Z161,Z161⟩,Z1020,Z1583,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z300,Z3451,Z300,Z300⟩,(R Z1171 u24 24),(R u103 Z1808 103),(R u116 Z2680 116)⟩,⟨⟨Z545,Z3637,Z545,Z545⟩,(R u89 Z1323 89),(R u41 Z2090 41),(R u104 Z2876 104)⟩,⟨⟨Z742,Z3847,Z742,Z742⟩,(R u25 Z1460 25),(R u41 Z2293 41),Z3139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3147,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z3853,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1478 89),(R u105 Z2307 105)⟩,⟨⟨Z176,Z3310,Z176,Z176⟩,(R u116 Z1031 116),Z1588,(R u104 Z2463 104)⟩,⟨⟨Z308,Z3458,Z308,Z308⟩,Z1184,(R (R Z1840 u40 40) u44 44),(R u49 Z2688 49)⟩,⟨⟨Z557,Z3647,Z557,Z557⟩,(R u25 Z1343 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z3872,Z883,Z883⟩,(R u14 Z1510 14),(R u14 Z2342 14)⟩,⟨⟨(R u1 Z205 1),Z3330,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1082,(R (R Z1629 u16 16) u64 64),(R u49 Z2528 49)⟩,⟨⟨(R u103 Z341 103),Z3512,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1232,(R u103 Z1912 103),Z2744⟩,⟨⟨Z601,Z3679,Z601,Z601⟩,(R u89 Z1383 89),Z2169,Z3006⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3234 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z928,Z3910,Z928,Z928⟩,Z1539,(R Z2380 u78 78)⟩,⟨⟨Z247,Z3393,Z247,Z247⟩,(R Z1117 u24 24),(R Z1657 u80 80),(R Z2600 u52 52)⟩,⟨⟨Z385,Z3543,Z385,Z385⟩,(R u25 Z1257 25),(R u104 (R u103 Z2006 103) 104),Z2792⟩,⟨⟨(R Z644 u9 9),Z3762,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1412,Z2221,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨Z149,Z3293,Z149,Z149⟩,(R Z988 u81 81),Z1563,(R u103 Z2417 103)⟩,⟨⟨Z276,Z3433,Z276,Z276⟩,(R Z1146 u118 118),Z1757,(R u116 Z2667 116)⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3608,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,(R u25 Z1297 25),(R u104 (R u103 Z2066 103) 104),Z2831⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z3823,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1437,Z2269,Z3107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3157 u121 121),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,Z3857,Z762,Z762⟩,(R u89 Z1485 89),(R u105 Z2315 105)⟩,⟨⟨Z181,Z3317,Z181,Z181⟩,Z1044,Z1595,(R u104 Z2478 104)⟩,⟨⟨(R Z323 u39 39),Z3467,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1190,(R u116 (R u104 Z1861 104) 116),(R u49 Z2698 49)⟩,⟨⟨Z565,Z3653,Z565,Z565⟩,(R u25 Z1354 25),(R u41 Z2124 41),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3207,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z3878,Z897,Z897⟩,(R u14 Z1514 14),(R u14 Z2347 14)⟩,⟨⟨(R u1 Z212 1),Z3335,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1090 u81 81),Z1634,(R u49 Z2532 49)⟩,⟨⟨(R u103 Z345 103),Z3522,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1236,Z1931,Z2748⟩,⟨⟨Z615,Z3703,Z615,Z615⟩,Z1400,(R u41 Z2183 41),(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3245,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z3916,Z936,Z936⟩,(R Z1550 u78 78),Z2386⟩,⟨⟨(R u14 Z255 14),Z3399,(R u14 Z255 14),(R u14 Z255 14)⟩,(R Z1121 u24 24),Z1724,(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨(R u104 Z398 104),Z3559,(R u104 Z398 104),(R u104 Z398 104)⟩,(R u89 Z1273 89),(R u104 (R u103 Z2012 103) 104),Z2815⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3767,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,Z1425,Z2257,Z3082⟩⟩,⟨⟨⟨Z153,Z3297,Z153,Z153⟩,(R (R Z1011 u24 24) u52 52),Z1571,Z2424⟩,⟨⟨Z286,Z3439,Z286,Z286⟩,Z1164,Z1765,(R u116 Z2671 116)⟩,⟨⟨Z519,Z3615,Z519,Z519⟩,(R u89 Z1316 89),(R u104 Z2072 104),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩,⟨⟨Z724,Z3829,Z724,Z724⟩,Z1444,Z2276,Z3121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3176,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z768,Z3862,Z768,Z768⟩,(R u89 Z1492 89),Z2326⟩,⟨⟨Z185,Z3321,Z185,Z185⟩,(R Z1067 u17 17),Z1599,(R u49 Z2495 49)⟩,⟨⟨(R u103 Z330 103),Z3495,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1197,Z1881,(R u113 Z2720 113)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3660,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u89 Z1368 89),(R u105 Z2144 105),Z2989⟩⟩,⟨⟨⟨Z87,Z3211,Z87,Z87⟩,⟨(R Z908 u17 17),Z3896,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1518,Z2358⟩,⟨⟨(R u65 Z225 65),Z3351,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1101,Z1643,(R u113 Z2556 113)⟩,⟨⟨Z354,Z3530,Z354,Z354⟩,Z1241,(R Z1947 u40 40),Z2752⟩,⟨⟨(R u14 Z620 14),Z3733,(R u14 Z620 14),(R u14 Z620 14)⟩,Z1404,(R Z2195 u44 44),Z3034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3258,(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,Z1555,Z2398⟩,⟨⟨Z259,Z3417,Z259,Z259⟩,Z1126,Z1728,(R u116 Z2659 116)⟩,⟨⟨(R u14 Z471 14),Z3575,(R u14 Z471 14),(R u14 Z471 14)⟩,(R u25 Z1289 25),(R u104 (R u103 Z2058 103) 104),Z2820⟩,⟨⟨(R u14 Z679 14),Z3774,(R u14 Z679 14),(R u14 Z679 14)⟩,Z1429,Z2261,Z3090⟩⟩,⟨⟨⟨Z158,Z3302,Z158,Z158⟩,Z1017,Z1579,(R u103 Z2428 103)⟩,⟨⟨(R Z297 u78 78),Z3446,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1168,Z1785,(R u116 Z2675 116)⟩,⟨⟨(R Z538 u9 9),Z3619,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1320 89),(R u104 Z2082 104),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩,⟨⟨Z739,Z3842,Z739,Z739⟩,(R u25 Z1454 25),(R u41 Z2287 41),Z3133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3183,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z3868,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u14 Z1503 14),(R u14 Z2333 14)⟩,⟨⟨(R u1 Z195 1),Z3325,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1072,Z1605,(R u113 Z2511 113)⟩,⟨⟨Z334,Z3506,Z334,Z334⟩,Z1228,(R (R Z1897 u33 33) u39 39),Z2737⟩,⟨⟨Z594,Z3670,Z594,Z594⟩,(R u89 Z1379 89),(R u105 Z2148 105),(R Z2996 u121 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3230,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z923,Z3903,Z923,Z923⟩,Z1528,Z2369⟩,⟨⟨(R u65 Z233 65),Z3384,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1113,(R Z1653 u80 80),(R u49 Z2587 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3536,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1245,(R u104 Z1952 104),Z2759⟩,⟨⟨(R u14 Z628 14),Z3758,(R u14 Z628 14),(R u14 Z628 14)⟩,Z1408,(R u105 Z2200 105),Z3052⟩⟩,⟨⟨⟨Z141,Z3262,Z141,Z141⟩,Z968,Z1559,Z2412⟩,⟨⟨Z263,Z3424,Z263,Z263⟩,Z1142,Z1749,(R u116 Z2663 116)⟩,⟨⟨Z499,Z3585,Z499,Z499⟩,(R u25 Z1293 25),(R u104 (R u103 Z2062 103) 104),(R u103 Z2827 103)⟩,⟨⟨(R u14 Z690 14),Z3813,(R u14 Z690 14),(R u14 Z690 14)⟩,Z1433,Z2265,(R u116 Z3095 116)⟩⟩,⟨⟨⟨Z165,Z3306,Z165,Z165⟩,Z1023,Z1584,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z302,Z3452,Z302,Z302⟩,(R Z1172 u24 24),(R u103 Z1810 103),Z2681⟩,⟨⟨Z546,Z3639,Z546,Z546⟩,(R u89 Z1324 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u116 (R u104 Z2883 104) 116)⟩,⟨⟨Z743,Z3848,Z743,Z743⟩,(R u25 Z1464 25),(R u41 Z2294 41),Z3140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3152 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z3854,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u89 Z1479 89),(R u105 Z2308 105)⟩,⟨⟨Z177,Z3311,Z177,Z177⟩,(R u116 Z1034 116),Z1589,(R u104 Z2472 104)⟩,⟨⟨Z314,Z3460,Z314,Z314⟩,Z1185,(R (R Z1841 u40 40) u52 52),(R u49 Z2692 49)⟩,⟨⟨(R Z560 u73 73),Z3649,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u25 Z1344 25),Z2117,Z2960⟩⟩,⟨⟨⟨Z61,Z3203,Z61,Z61⟩,⟨Z894,Z3874,Z894,Z894⟩,Z1511,Z2343⟩,⟨⟨(R u1 Z206 1),Z3331,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1083,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2529 49)⟩,⟨⟨(R u103 Z342 103),Z3514,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1233,Z1924,Z2745⟩,⟨⟨(R Z612 u80 80),Z3697,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1392,Z2170,Z3008⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3235 u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z931 u81 81),Z3911,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1541,(R Z2381 u78 78)⟩,⟨⟨(R u14 Z249 14),Z3394,(R u14 Z249 14),(R u14 Z249 14)⟩,(R Z1118 u24 24),(R Z1658 u80 80),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R u104 Z386 104),Z3553,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u25 Z1261 25),(R u104 (R u103 Z2007 103) 104),Z2794⟩,⟨⟨Z658,Z3763,Z658,Z658⟩,Z1413,Z2254,(R (R (R Z3078 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨Z150,Z3294,Z150,Z150⟩,Z989,Z1567,Z2418⟩,⟨⟨Z277,Z3434,Z277,Z277⟩,(R Z1147 u118 118),Z1758,(R u116 Z2668 116)⟩,⟨⟨Z512,Z3609,Z512,Z512⟩,(R u25 Z1298 25),(R u104 Z2067 104),(R u103 Z2832 103)⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z3826,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,Z1438,Z2270,Z3108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z763,Z3859,Z763,Z763⟩,(R u89 Z1486 89),(R u105 Z2319 105)⟩,⟨⟨Z182,Z3318,Z182,Z182⟩,Z1045,Z1596,(R Z2484 u80 80)⟩,⟨⟨(R Z326 u39 39),Z3488,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1192,(R u116 (R u104 Z1863 104) 116),(R u49 Z2699 49)⟩,⟨⟨Z567,Z3654,Z567,Z567⟩,(R u25 Z1355 25),(R u41 Z2125 41),Z2983⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3208 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z3880,Z901,Z901⟩,Z1515,(R u14 Z2348 14)⟩,⟨⟨(R u1 Z213 1),Z3337,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1093 u81 81),Z1636,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨(R u103 Z346 103),Z3524,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1238,Z1941,Z2749⟩,⟨⟨(R Z616 u80 80),Z3704,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1401,(R u41 Z2184 41),Z3030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3250,(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,(R Z1551 u78 78),Z2388⟩,⟨⟨(R u14 Z256 14),Z3412,(R u14 Z256 14),(R u14 Z256 14)⟩,Z1122,Z1725,(R u113 Z2612 113)⟩,⟨⟨(R Z400 u80 80),Z3560,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u89 Z1277 89),(R u104 (R u103 Z2013 103) 104),(R u103 Z2816 103)⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3769,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,Z1426,Z2258,Z3084⟩⟩,⟨⟨⟨Z154,Z3299,Z154,Z154⟩,(R (R Z1012 u24 24) u52 52),Z1572,(R u103 Z2425 103)⟩,⟨⟨Z289,Z3441,Z289,Z289⟩,Z1165,Z1773,(R u116 Z2672 116)⟩,⟨⟨Z530,Z3616,Z530,Z530⟩,(R u89 Z1317 89),(R u104 Z2073 104),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1447,(R u41 Z2277 41),Z3125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3180 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z769,Z3863,Z769,Z769⟩,Z1497,Z2329⟩,⟨⟨Z187,Z3322,Z187,Z187⟩,(R Z1068 u17 17),Z1600,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z331,Z3496,Z331,Z331⟩,Z1198,Z1891,(R u113 Z2725 113)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3665,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u89 Z1369 89),(R u105 Z2145 105),Z2990⟩⟩,⟨⟨⟨Z88,Z3226,Z88,Z88⟩,⟨Z920,Z3898,Z920,Z920⟩,(R u14 Z1519 14),Z2363⟩,⟨⟨(R u65 Z226 65),Z3361,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1102,Z1645,(R u113 Z2557 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3531,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1242,(R Z1948 u40 40),Z2753⟩,⟨⟨(R u14 Z621 14),Z3735,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1405,(R u105 Z2197 105),Z3043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3259,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z960 u17 17),Z1556,Z2401⟩,⟨⟨Z260,Z3418,Z260,Z260⟩,Z1127,Z1731,(R u116 Z2660 116)⟩,⟨⟨(R u14 Z472 14),Z3578,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u25 Z1290 25),(R u104 (R u103 Z2059 103) 104),(R u103 Z2821 103)⟩,⟨⟨(R u14 Z680 14),Z3784,(R u14 Z680 14),(R u14 Z680 14)⟩,Z1430,Z2262,(R u116 Z3092 116)⟩⟩,⟨⟨⟨Z159,Z3303,Z159,Z159⟩,Z1018,Z1581,Z2435⟩,⟨⟨(R Z298 u78 78),Z3447,(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1169 u24 24),(R (R Z1787 u33 33) u39 39),(R u116 Z2677 116)⟩,⟨⟨Z543,Z3620,Z543,Z543⟩,(R u89 Z1321 89),(R u41 Z2085 41),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64)⟩,⟨⟨Z740,Z3843,Z740,Z740⟩,(R u25 Z1458 25),(R u41 Z2288 41),Z3134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3184 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z3869,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1504,(R u14 Z2339 14)⟩,⟨⟨(R u1 Z199 1),Z3326,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1076,Z1606,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R u103 Z335 103),Z3508,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1229,(R u103 Z1899 103),Z2738⟩,⟨⟨Z595,Z3672,Z595,Z595⟩,(R u89 Z1380 89),(R u105 Z2149 105),Z2999⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3231,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z3904,Z924,Z924⟩,Z1530,Z2372⟩,⟨⟨(R u65 Z237 65),Z3385,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1114,Z1654,(R u49 Z2588 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3538,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1247,(R u104 Z1954 104),Z2787⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,Z1409,(R u105 Z2208 105),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨Z146,Z3263,Z146,Z146⟩,Z969,Z1560,Z2414⟩,⟨⟨(R u14 Z264 14),Z3427,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1143 u118 118),Z1751,(R u116 Z2664 116)⟩,⟨⟨Z500,Z3594,Z500,Z500⟩,(R u25 Z1294 25),(R u104 (R u103 Z2063 103) 104),Z2828⟩,⟨⟨(R u14 Z691 14),Z3814,(R u14 Z691 14),(R u14 Z691 14)⟩,Z1434,Z2266,(R u116 Z3098 116)⟩⟩,⟨⟨⟨Z172,Z3307,Z172,Z172⟩,(R u116 Z1024 116),Z1585,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z303,Z3454,Z303,Z303⟩,(R Z1173 u24 24),(R Z1815 u97 97),(R u49 Z2682 49)⟩,⟨⟨Z547,Z3641,Z547,Z547⟩,Z1340,(R u105 Z2101 105),Z2946⟩,⟨⟨Z744,Z3849,Z744,Z744⟩,(R u25 Z1466 25),(R u41 Z2295 41),Z3141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z3153 u121 121),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z749 u16 16),Z3855,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1480 89),(R u105 Z2309 105)⟩,⟨⟨Z178,Z3315,Z178,Z178⟩,Z1036,Z1593,Z2473⟩,⟨⟨Z317,Z3464,Z317,Z317⟩,Z1186,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u49 Z2693 49)⟩,⟨⟨(R Z562 u73 73),Z3651,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1345 25),(R u41 Z2122 41),(R Z2967 u57 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3205 u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z3875,Z895,Z895⟩,(R u14 Z1512 14),(R u14 Z2344 14)⟩,⟨⟨(R u1 Z207 1),Z3332,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1084,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2530 49)⟩,⟨⟨Z343,Z3515,Z343,Z343⟩,Z1234,Z1929,Z2746⟩,⟨⟨(R Z613 u80 80),Z3699,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1394,(R u41 Z2181 41),Z3009⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3236 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z932 u81 81),Z3914,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1544,Z2382⟩,⟨⟨Z250,Z3395,Z250,Z250⟩,(R Z1119 u24 24),Z1712,(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R u104 Z389 104),Z3555,(R u104 Z389 104),(R u104 Z389 104)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u104 (R u103 Z2009 103) 104),Z2796⟩,⟨⟨Z659,Z3764,Z659,Z659⟩,Z1414,Z2255,(R u116 Z3080 116)⟩⟩,⟨⟨⟨Z151,Z3295,Z151,Z151⟩,Z997,Z1568,(R u103 Z2422 103)⟩,⟨⟨Z283,Z3436,Z283,Z283⟩,Z1148,(R Z1759 u97 97),(R u116 Z2669 116)⟩,⟨⟨Z517,Z3613,Z517,Z517⟩,Z1314,(R u104 Z2069 104),(R u103 Z2833 103)⟩,⟨⟨(R u14 Z696 14),Z3827,(R u14 Z696 14),(R u14 Z696 14)⟩,Z1439,Z2271,Z3109⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3167,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z765,Z3860,Z765,Z765⟩,(R u89 Z1490 89),(R u105 Z2320 105)⟩,⟨⟨Z183,Z3319,Z183,Z183⟩,Z1046,Z1597,(R u49 Z2490 49)⟩,⟨⟨Z328,Z3491,Z328,Z328⟩,Z1195,Z1871,(R u49 Z2700 49)⟩,⟨⟨Z568,Z3656,Z568,Z568⟩,(R u25 Z1357 25),(R u41 Z2126 41),Z2984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3209 u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z905 u17 17),Z3881,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u14 Z1516 14),(R u14 Z2349 14)⟩,⟨⟨Z218,Z3339,Z218,Z218⟩,(R Z1094 u81 81),Z1637,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z347,Z3525,Z347,Z347⟩,Z1239,Z1943,Z2750⟩,⟨⟨(R Z617 u80 80),Z3706,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1402,(R u41 Z2185 41),Z3031⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3252,(R u65 Z125 65),(R u65 Z125 65)⟩,Z942,(R Z1552 u78 78),Z2389⟩,⟨⟨Z257,Z3413,Z257,Z257⟩,Z1123,Z1726,(R u113 Z2614 113)⟩,⟨⟨Z459,Z3561,Z459,Z459⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u103 Z2029 103),Z2817⟩,⟨⟨(R u14 Z676 14),Z3771,(R u14 Z676 14),(R u14 Z676 14)⟩,Z1427,Z2259,(R u116 Z3086 116)⟩⟩,⟨⟨⟨Z156,Z3300,Z156,Z156⟩,(R (R Z1014 u24 24) u52 52),Z1573,(R u103 Z2426 103)⟩,⟨⟨Z292,Z3443,Z292,Z292⟩,Z1166,Z1774,(R u116 Z2673 116)⟩,⟨⟨(R Z533 u9 9),Z3617,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u89 Z1318 89),(R u104 Z2075 104),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩,⟨⟨Z737,Z3831,Z737,Z737⟩,(R u25 Z1448 25),(R u41 Z2281 41),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3181 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z3864,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1500,Z2331⟩,⟨⟨Z190,Z3323,Z190,Z190⟩,Z1070,Z1601,(R u113 Z2506 113)⟩,⟨⟨Z332,Z3500,Z332,Z332⟩,Z1199,(R (R Z1892 u33 33) u39 39),(R Z2731 u118 118)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3666,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u89 Z1370 89),(R u105 Z2146 105),Z2991⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3227,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z921,Z3901,Z921,Z921⟩,(R u14 Z1520 14),Z2366⟩,⟨⟨(R u65 Z231 65),Z3363,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1104,Z1647,Z2575⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3533,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1243,(R Z1950 u40 40),Z2754⟩,⟨⟨(R u14 Z622 14),Z3753,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1406,(R u105 Z2198 105),(R Z3049 u121 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3260,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z962 u17 17),Z1557,(R Z2408 u39 39)⟩,⟨⟨(R u14 Z261 14),Z3420,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1129,(R Z1736 u33 33),(R u116 Z2661 116)⟩,⟨⟨(R u14 Z478 14),Z3581,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u25 Z1291 25),(R u104 (R u103 Z2060 103) 104),Z2822⟩,⟨⟨(R u14 Z688 14),Z3787,(R u14 Z688 14),(R u14 Z688 14)⟩,Z1431,Z2263,(R u116 Z3093 116)⟩⟩,⟨⟨⟨Z160,Z3304,Z160,Z160⟩,(R u116 Z1019 116),Z1582,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨(R Z299 u78 78),Z3449,(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1170 u24 24),(R (R Z1791 u33 33) u39 39),(R u116 Z2679 116)⟩,⟨⟨Z544,Z3632,Z544,Z544⟩,(R u89 Z1322 89),(R u41 Z2086 41),(R u116 (R u104 Z2872 104) 116)⟩,⟨⟨Z741,Z3845,Z741,Z741⟩,(R u25 Z1459 25),(R u41 Z2289 41),Z3135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3190,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z775 u80 80),Z3870,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u14 Z1508 14),Z2340⟩,⟨⟨(R u1 Z200 1),Z3327,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1077,Z1607,Z2522⟩,⟨⟨(R u103 Z336 103),Z3509,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1230,(R u103 Z1900 103),Z2742⟩,⟨⟨Z599,Z3675,Z599,Z599⟩,(R u89 Z1381 89),(R u105 Z2150 105),Z3004⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3232 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z3907,Z926,Z926⟩,Z1535,(R Z2377 u78 78)⟩,⟨⟨(R u65 Z239 65),Z3388,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1115,(R Z1655 u80 80),(R u49 Z2589 49)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3539,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1250,(R Z1975 u118 118),Z2789⟩,⟨⟨Z634,Z3760,Z634,Z634⟩,Z1410,(R u105 Z2209 105),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨⟨Z147,Z3291,Z147,Z147⟩,(R Z985 u81 81),Z1561,Z2415⟩,⟨⟨(R u14 Z267 14),Z3428,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1144 u118 118),Z1753,(R u116 Z2665 116)⟩,⟨⟨Z501,Z3595,Z501,Z501⟩,(R u25 Z1295 25),(R u104 (R u103 Z2064 103) 104),(R u103 Z2829 103)⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z3818,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,Z1435,Z2267,Z3101⟩⟩,⟨⟨⟨Z173,Z3308,Z173,Z173⟩,(R u116 Z1025 116),Z1586,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z305,Z3455,Z305,Z305⟩,Z1180,Z1818,(R u49 Z2686 49)⟩,⟨⟨Z548,Z3642,Z548,Z548⟩,Z1341,(R u105 Z2102 105),Z2957⟩,⟨⟨(R Z745 u16 16),Z3850,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1471,Z2300,Z3145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700171 ok700171)
